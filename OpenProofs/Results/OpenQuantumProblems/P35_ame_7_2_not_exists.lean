import FormalConjectures.OpenQuantumProblems.«35»

/-!
# `OpenQuantumProblem35.ame_7_2_not_exists`

Upstream: `OpenQuantumProblem35.ame_7_2_not_exists` (category research solved), `FormalConjectures/OpenQuantumProblems/35.lean` line 744.
Proof idea: Huber–Gühne–Siewert (PRL 2017) Bloch-parity proof that no 7-qubit AME state exists.
Reshape a hypothetical `AME(7, 2)` state `ψ` across `{0,1,2,3,4} | {5,6}` as a `32 × 4` matrix
`M` and let `ρB = M * Mᴴ` be the 5-qubit reduced density matrix. Because every 2- and 3-qubit
marginal is maximally mixed, `Mᴴ * M = (1/4) I`, so `ρB² = (1/4) ρB` and `ρB * M = (1/4) M`,
while for each `k : Fin 5` the lifted 4-qubit marginal `ρA5 k = ame7_ptrace5 k ρB` satisfies
`ρA5 k * M = (1/8) M` and `ame7_ptrace5 j (ρA5 k) = (1/8) I` for `j ≠ k`. Setting
`P_k = 16 • ρA5 k - I`, `E = I + ∑ k, P_k`, and `O = 32 • ρB - E`, the single-qubit spin-flip
operator `ame7_theta5 j X = ame7_ptrace5 j X - X` satisfies `ame7_Theta5 = ∏_j ame7_theta5 j`,
which is an anti-automorphism (`ame7_Theta5 (X * Z) = ame7_Theta5 Z * ame7_Theta5 X`) with
`ame7_Theta5 E = E` and `ame7_Theta5 O = -O`. Applying `ame7_Theta5` to `(E + O)² = 8(E + O)`
yields `(E - O)² = 8(E - O)`, hence `E * O + O * E = 8 • O`. Since `E * M = 6 • M` and
`O * M = 2 • M`, multiplying on the right by `M` yields `24 • M = 16 • M`, so `M = 0` and
`ψ = 0`, contradicting `‖ψ‖ = 1`.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OpenProofs.OpenQuantumProblem35

/- ### Self-contained rectangular matrix algebra helpers -/

private lemma ame7_mat_mul_assoc {l m n p : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) (C : Matrix n p ℂ) :
    (A * B) * C = A * (B * C) := by
  ext i j
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring

private lemma ame7_mat_mul_smul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℂ) (c : ℂ) (B : Matrix m n ℂ) :
    A * (c • B) = c • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma ame7_mat_smul_mul {l m n : Type*} [Fintype m]
    (c : ℂ) (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    (c • A) * B = c • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma ame7_mat_mul_one {l m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix l m ℂ) : A * (1 : Matrix m m ℂ) = A := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma ame7_mat_one_mul {l m : Type*} [Fintype l] [DecidableEq l]
    (A : Matrix l m ℂ) : (1 : Matrix l l ℂ) * A = A := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma ame7_mat_add_mul {l m n : Type*} [Fintype m]
    (A B : Matrix l m ℂ) (C : Matrix m n ℂ) :
    (A + B) * C = A * C + B * C := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma ame7_mat_mul_add {l m n : Type*} [Fintype m]
    (A : Matrix l m ℂ) (B C : Matrix m n ℂ) :
    A * (B + C) = A * B + A * C := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma ame7_mat_sub_mul {l m n : Type*} [Fintype m]
    (A B : Matrix l m ℂ) (C : Matrix m n ℂ) :
    (A - B) * C = A * C - B * C := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma ame7_mat_mul_sub {l m n : Type*} [Fintype m]
    (A : Matrix l m ℂ) (B C : Matrix m n ℂ) :
    A * (B - C) = A * B - A * C := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma ame7_mat_sum_mul {ι l m n : Type*} [Fintype m]
    (s : Finset ι) (f : ι → Matrix l m ℂ) (C : Matrix m n ℂ) :
    (∑ i ∈ s, f i) * C = ∑ i ∈ s, f i * C := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/- ### 5-qubit partial trace and spin-flip anti-automorphism -/

private lemma ame7_fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private def ame7_flipBit (u : Fin 2) : Fin 2 :=
  if u = 0 then 1 else 0

private def ame7_sgnBit (u : Fin 2) : ℂ :=
  if u = 0 then 1 else -1

private lemma ame7_flipBit_flipBit (u : Fin 2) : ame7_flipBit (ame7_flipBit u) = u := by
  fin_cases u <;> rfl

private lemma ame7_sgnBit_mul_self (u : Fin 2) : ame7_sgnBit u * ame7_sgnBit u = 1 := by
  fin_cases u <;> simp [ame7_sgnBit]

private def ame7_flip5 (x : Config 5 2) : Config 5 2 :=
  fun k => ame7_flipBit (x k)

private def ame7_sgn5 (x : Config 5 2) : ℂ :=
  ame7_sgnBit (x 0) * ame7_sgnBit (x 1) * ame7_sgnBit (x 2) * ame7_sgnBit (x 3) * ame7_sgnBit (x 4)

private lemma ame7_flip5_flip5 (x : Config 5 2) : ame7_flip5 (ame7_flip5 x) = x := by
  funext k; exact ame7_flipBit_flipBit (x k)

private def ame7_flip5Equiv : Config 5 2 ≃ Config 5 2 where
  toFun := ame7_flip5
  invFun := ame7_flip5
  left_inv := ame7_flip5_flip5
  right_inv := ame7_flip5_flip5

private lemma ame7_sgn5_mul_self (x : Config 5 2) : ame7_sgn5 x * ame7_sgn5 x = 1 := by
  have h0 := ame7_sgnBit_mul_self (x 0)
  have h1 := ame7_sgnBit_mul_self (x 1)
  have h2 := ame7_sgnBit_mul_self (x 2)
  have h3 := ame7_sgnBit_mul_self (x 3)
  have h4 := ame7_sgnBit_mul_self (x 4)
  calc
    ame7_sgn5 x * ame7_sgn5 x
        = (ame7_sgnBit (x 0) * ame7_sgnBit (x 0)) * (ame7_sgnBit (x 1) * ame7_sgnBit (x 1)) *
          (ame7_sgnBit (x 2) * ame7_sgnBit (x 2)) * (ame7_sgnBit (x 3) * ame7_sgnBit (x 3)) *
          (ame7_sgnBit (x 4) * ame7_sgnBit (x 4)) := by simp only [ame7_sgn5]; ring
    _ = 1 := by rw [h0, h1, h2, h3, h4]; norm_num

private def ame7_ptrace5 (k : Fin 5) (X : Matrix (Config 5 2) (Config 5 2) ℂ) :
    Matrix (Config 5 2) (Config 5 2) ℂ :=
  fun x y =>
    if x k = y k then
      ∑ b : Fin 2, X (Function.update x k b) (Function.update y k b)
    else 0

private lemma ame7_ptrace5_add (k : Fin 5) (X Y : Matrix (Config 5 2) (Config 5 2) ℂ) :
    ame7_ptrace5 k (X + Y) = ame7_ptrace5 k X + ame7_ptrace5 k Y := by
  ext x y
  simp only [ame7_ptrace5, Matrix.add_apply]
  split_ifs
  · exact Finset.sum_add_distrib
  · simp

private lemma ame7_ptrace5_sub (k : Fin 5) (X Y : Matrix (Config 5 2) (Config 5 2) ℂ) :
    ame7_ptrace5 k (X - Y) = ame7_ptrace5 k X - ame7_ptrace5 k Y := by
  ext x y
  simp only [ame7_ptrace5, Matrix.sub_apply]
  split_ifs
  · simp [Finset.sum_sub_distrib]
  · simp

private lemma ame7_ptrace5_smul (k : Fin 5) (c : ℂ) (X : Matrix (Config 5 2) (Config 5 2) ℂ) :
    ame7_ptrace5 k (c • X) = c • ame7_ptrace5 k X := by
  ext x y
  simp only [ame7_ptrace5, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Finset.mul_sum]
  · simp

private lemma ame7_ptrace5_sum {ι : Type*} (s : Finset ι) (k : Fin 5)
    (f : ι → Matrix (Config 5 2) (Config 5 2) ℂ) :
    ame7_ptrace5 k (∑ i ∈ s, f i) = ∑ i ∈ s, ame7_ptrace5 k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x y
    simp [ame7_ptrace5]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ame7_ptrace5_add, ih, Finset.sum_insert ha]

private lemma ame7_ptrace5_one (k : Fin 5) :
    ame7_ptrace5 k (1 : Matrix (Config 5 2) (Config 5 2) ℂ) = (2 : ℂ) • 1 := by
  ext x y
  simp only [ame7_ptrace5, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp [Fin.sum_univ_two]
  · rw [if_neg hxy, mul_zero]
    split_ifs with hk
    · apply Finset.sum_eq_zero
      intro b _
      have hne : Function.update x k b ≠ Function.update y k b := by
        intro heq
        apply hxy
        funext i
        by_cases hik : i = k
        · subst hik; exact hk
        · simpa [hik] using congrFun heq i
      simp [hne]
    · rfl

private lemma ame7_ptrace5_idem (k : Fin 5) (X : Matrix (Config 5 2) (Config 5 2) ℂ) :
    ame7_ptrace5 k (ame7_ptrace5 k X) = (2 : ℂ) • ame7_ptrace5 k X := by
  ext x y
  simp only [ame7_ptrace5, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hk
  · simp only [Function.update_self, ↓reduceIte, Function.update_idem, Fin.sum_univ_two]
    ring
  · simp

private def ame7_theta5 (k : Fin 5) (X : Matrix (Config 5 2) (Config 5 2) ℂ) :
    Matrix (Config 5 2) (Config 5 2) ℂ :=
  ame7_ptrace5 k X - X

private lemma ame7_theta5_smul (k : Fin 5) (c : ℂ) (X : Matrix (Config 5 2) (Config 5 2) ℂ) :
    ame7_theta5 k (c • X) = c • ame7_theta5 k X := by
  simp only [ame7_theta5, ame7_ptrace5_smul, smul_sub]

private lemma ame7_theta5_apply (k : Fin 5) (X : Matrix (Config 5 2) (Config 5 2) ℂ)
    (x y : Config 5 2) :
    ame7_theta5 k X x y =
      ame7_sgnBit (x k) * ame7_sgnBit (y k) *
        X (Function.update x k (ame7_flipBit (y k)))
          (Function.update y k (ame7_flipBit (x k))) := by
  simp only [ame7_theta5, ame7_ptrace5, Matrix.sub_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases ame7_fin2_cases (x k) with hx | hx <;> rcases ame7_fin2_cases (y k) with hy | hy
  · have hxu : Function.update x k 0 = x := by rw [← hx, Function.update_eq_self]
    have hyu : Function.update y k 0 = y := by rw [← hy, Function.update_eq_self]
    simp only [hx, hy, ↓reduceIte, Fin.sum_univ_two, ame7_sgnBit, ame7_flipBit, hxu, hyu]
    ring
  · have hxu : Function.update x k 0 = x := by rw [← hx, Function.update_eq_self]
    have hyu : Function.update y k 1 = y := by rw [← hy, Function.update_eq_self]
    simp only [hx, hy, if_neg h01, if_neg h10, ↓reduceIte, ame7_sgnBit, ame7_flipBit, hxu, hyu]
    ring
  · have hxu : Function.update x k 1 = x := by rw [← hx, Function.update_eq_self]
    have hyu : Function.update y k 0 = y := by rw [← hy, Function.update_eq_self]
    simp only [hx, hy, if_neg h01, if_neg h10, ↓reduceIte, ame7_sgnBit, ame7_flipBit, hxu, hyu]
    ring
  · have hxu : Function.update x k 1 = x := by rw [← hx, Function.update_eq_self]
    have hyu : Function.update y k 1 = y := by rw [← hy, Function.update_eq_self]
    simp only [hx, hy, if_neg h10, ↓reduceIte, Fin.sum_univ_two, ame7_sgnBit, ame7_flipBit,
      hxu, hyu]
    ring

private def ame7_Theta5 (X : Matrix (Config 5 2) (Config 5 2) ℂ) :
    Matrix (Config 5 2) (Config 5 2) ℂ :=
  fun x y => ame7_sgn5 x * ame7_sgn5 y * X (ame7_flip5 y) (ame7_flip5 x)

private lemma ame7_Theta5_eq_comp (X : Matrix (Config 5 2) (Config 5 2) ℂ) :
    ame7_Theta5 X = ame7_theta5 0 (ame7_theta5 1 (ame7_theta5 2 (ame7_theta5 3 (ame7_theta5 4 X)))) := by
  ext x y
  simp only [ame7_theta5_apply]
  have hrow :
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update x 0 (ame7_flipBit (y 0))) 1 (ame7_flipBit (y 1)))
            2 (ame7_flipBit (y 2)))
          3 (ame7_flipBit (y 3)))
        4 (ame7_flipBit (y 4)) = ame7_flip5 y := by
    funext i
    fin_cases i <;> simp [ame7_flip5]
  have hcol :
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update y 0 (ame7_flipBit (x 0))) 1 (ame7_flipBit (x 1)))
            2 (ame7_flipBit (x 2)))
          3 (ame7_flipBit (x 3)))
        4 (ame7_flipBit (x 4)) = ame7_flip5 x := by
    funext i
    fin_cases i <;> simp [ame7_flip5]
  have hupd :
      ∀ (a b : Config 5 2),
        (Function.update a 0 (ame7_flipBit (b 0))) 1 = a 1 ∧
        (Function.update (Function.update a 0 (ame7_flipBit (b 0))) 1 (ame7_flipBit (b 1))) 2 = a 2 ∧
        (Function.update (Function.update (Function.update a 0 (ame7_flipBit (b 0)))
          1 (ame7_flipBit (b 1))) 2 (ame7_flipBit (b 2))) 3 = a 3 ∧
        (Function.update (Function.update (Function.update (Function.update a 0 (ame7_flipBit (b 0)))
          1 (ame7_flipBit (b 1))) 2 (ame7_flipBit (b 2))) 3 (ame7_flipBit (b 3))) 4 = a 4 := by
    intro a b
    refine ⟨by simp, by simp, by simp, by simp⟩
  rcases hupd x y with ⟨hx1, hx2, hx3, hx4⟩
  rcases hupd y x with ⟨hy1, hy2, hy3, hy4⟩
  rw [hx1, hy1, hx2, hy2, hx3, hy3, hx4, hy4, hrow, hcol]
  simp only [ame7_Theta5, ame7_sgn5]
  ring

private lemma ame7_Theta5_add (X Y : Matrix (Config 5 2) (Config 5 2) ℂ) :
    ame7_Theta5 (X + Y) = ame7_Theta5 X + ame7_Theta5 Y := by
  ext x y; simp only [ame7_Theta5, Matrix.add_apply]; ring

private lemma ame7_Theta5_smul (c : ℂ) (X : Matrix (Config 5 2) (Config 5 2) ℂ) :
    ame7_Theta5 (c • X) = c • ame7_Theta5 X := by
  ext x y; simp only [ame7_Theta5, Matrix.smul_apply, smul_eq_mul]; ring

private lemma ame7_Theta5_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Config 5 2) (Config 5 2) ℂ) :
    ame7_Theta5 (∑ i ∈ s, f i) = ∑ i ∈ s, ame7_Theta5 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x y; simp [ame7_Theta5]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ame7_Theta5_add, ih, Finset.sum_insert ha]

private lemma ame7_Theta5_mul (X Z : Matrix (Config 5 2) (Config 5 2) ℂ) :
    ame7_Theta5 (X * Z) = ame7_Theta5 Z * ame7_Theta5 X := by
  ext x y
  simp only [ame7_Theta5, Matrix.mul_apply]
  rw [← ame7_flip5Equiv.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : ame7_sgn5 w * ame7_sgn5 w = 1 := ame7_sgn5_mul_self w
  calc
    ame7_sgn5 x * ame7_sgn5 y * (X (ame7_flip5 y) (ame7_flip5 w) * Z (ame7_flip5 w) (ame7_flip5 x))
        = (ame7_sgn5 w * ame7_sgn5 w) *
            (ame7_sgn5 x * ame7_sgn5 y *
              (X (ame7_flip5 y) (ame7_flip5 w) * Z (ame7_flip5 w) (ame7_flip5 x))) := by
          rw [hw, one_mul]
    _ = ame7_sgn5 x * ame7_sgn5 w * Z (ame7_flip5 w) (ame7_flip5 x) *
          (ame7_sgn5 w * ame7_sgn5 y * X (ame7_flip5 y) (ame7_flip5 w)) := by ring

private lemma ame7_Theta5_of_eig (X : Matrix (Config 5 2) (Config 5 2) ℂ) (ε : Fin 5 → ℂ)
    (h : ∀ j : Fin 5, ame7_theta5 j X = ε j • X) :
    ame7_Theta5 X = (ε 0 * ε 1 * ε 2 * ε 3 * ε 4) • X := by
  rw [ame7_Theta5_eq_comp, h 4, ame7_theta5_smul, h 3, smul_smul, ame7_theta5_smul, h 2, smul_smul,
    ame7_theta5_smul, h 1, smul_smul, ame7_theta5_smul, h 0, smul_smul]
  congr 1
  ring

/- ### 7-qubit AME marginal identities -/

private def ame7_join52 (x : Config 5 2) (z : Config 2 2) : Config 7 2 :=
  combineFirst (n := 7) (d := 2) 5 (by decide) x z

private def ame7_e5 : Config 5 2 ≃ Fin 2 × Config 4 2 where
  toFun x := (x 0, fun j => x ⟨j.1 + 1, by omega⟩)
  invFun p i := if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
  left_inv x := by
    funext i
    by_cases h : i.1 = 0
    · simp only [dif_pos h]
      exact congrArg x (Fin.ext h.symm)
    · simp only [dif_neg h]
      exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨a, w⟩
    apply Prod.ext
    · rfl
    · funext j
      have hne : ¬ (j.1 + 1 = 0) := by omega
      simp only [dif_neg hne]
      exact congrArg w (Fin.ext rfl)

private def ame7_u3 (z : Config 2 2) (b : Fin 2) : Config 3 2 :=
  fun i => if h : i.1 < 2 then z ⟨i.1, h⟩ else b

private lemma ame7_u3_eq_iff (z₁ z₂ : Config 2 2) (b₁ b₂ : Fin 2) :
    ame7_u3 z₁ b₁ = ame7_u3 z₂ b₂ ↔ z₁ = z₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      have hi := congrFun h ⟨i.1, by omega⟩
      simpa [ame7_u3, i.2] using hi
    · have h2 := congrFun h 2
      simpa [ame7_u3] using h2
  · rintro ⟨rfl, rfl⟩
    rfl

private def ame7_embed5 (i : Fin 5) : Fin 7 := ⟨i.1, by omega⟩

private def ame7_swapFin5 (k : Fin 5) : Equiv.Perm (Fin 5) := Equiv.swap k 0

private def ame7_swap5in7 (k : Fin 5) : Equiv.Perm (Fin 7) := Equiv.swap (ame7_embed5 k) (0 : Fin 7)

private def ame7_piOfK (k : Fin 5) : Equiv.Perm (Fin 7) :=
  (ame7_swap5in7 k).trans (Equiv.addRight (2 : Fin 7))

private def ame7_eK (k : Fin 5) : Config 5 2 ≃ Fin 2 × Config 4 2 where
  toFun y := ame7_e5 (fun i => y (ame7_swapFin5 k i))
  invFun p i := ame7_e5.symm p (ame7_swapFin5 k i)
  left_inv y := by
    funext i
    have h1 := congrFun (ame7_e5.left_inv (fun j => y (ame7_swapFin5 k j))) (ame7_swapFin5 k i)
    simpa [ame7_swapFin5] using h1
  right_inv p := by
    have h1 : (fun i => ame7_e5.symm p (ame7_swapFin5 k (ame7_swapFin5 k i))) = ame7_e5.symm p := by
      funext i; simp [ame7_swapFin5]
    simpa [h1] using ame7_e5.right_inv p

private lemma ame7_eK_symm_at_k (k : Fin 5) (a : Fin 2) (w : Config 4 2) :
    (ame7_eK k).symm (a, w) k = a := by
  simp [ame7_eK, ame7_swapFin5, ame7_e5]

private lemma ame7_update_eK_symm (k : Fin 5) (a b : Fin 2) (w : Config 4 2) :
    Function.update ((ame7_eK k).symm (a, w)) k b = (ame7_eK k).symm (b, w) := by
  funext i
  by_cases hik : i = k
  · subst hik
    simp [ame7_eK_symm_at_k]
  · have hne0 : (ame7_swapFin5 k i).1 ≠ 0 := by
      intro h0
      have h0' : ame7_swapFin5 k i = 0 := Fin.ext h0
      have : i = k := by
        simpa [ame7_swapFin5] using congrArg (ame7_swapFin5 k) h0'
      exact hik this
    rw [Function.update_of_ne hik]
    change (if h : (ame7_swapFin5 k i).1 = 0 then a
              else w ⟨(ame7_swapFin5 k i).1 - 1, by omega⟩) =
           (if h : (ame7_swapFin5 k i).1 = 0 then b
              else w ⟨(ame7_swapFin5 k i).1 - 1, by omega⟩)
    rw [dif_neg hne0, dif_neg hne0]

private lemma ame7_swap5in7_embed5 (k i : Fin 5) :
    ame7_swap5in7 k (ame7_embed5 i) = ame7_embed5 (ame7_swapFin5 k i) := by
  by_cases hik : i = k
  · subst hik
    simp [ame7_swap5in7, ame7_swapFin5, ame7_embed5]
  · by_cases hi0 : i = 0
    · subst hi0
      simp [ame7_swap5in7, ame7_swapFin5, ame7_embed5, Equiv.swap_apply_right]
    · have hne1 : ame7_embed5 i ≠ ame7_embed5 k := fun h => by
        have hval : (ame7_embed5 i).1 = (ame7_embed5 k).1 := congrArg Fin.val h
        exact hik (Fin.ext hval)
      have hne2 : ame7_embed5 i ≠ (0 : Fin 7) := fun h => by
        have hval : (ame7_embed5 i).1 = (0 : Fin 7).1 := congrArg Fin.val h
        exact hi0 (Fin.ext hval)
      simp [ame7_swap5in7, ame7_swapFin5, Equiv.swap_apply_of_ne_of_ne, hne1, hne2, hik, hi0]

private lemma ame7_join52_eK_eq (k : Fin 5) (b : Fin 2) (w : Config 4 2) (z : Config 2 2) :
    ame7_join52 ((ame7_eK k).symm (b, w)) z =
      permuteConfig (ame7_piOfK k)
        (combineFirst (n := 7) (d := 2) 3 (by decide) (ame7_u3 z b) w) := by
  funext i
  by_cases hi : i.1 < 5
  · let i5 : Fin 5 := ⟨i.1, hi⟩
    have hi_eq : i = ame7_embed5 i5 := Fin.ext rfl
    let j : Fin 5 := ame7_swapFin5 k i5
    have hsw : ame7_swap5in7 k i = ame7_embed5 j := by
      rw [hi_eq]; exact ame7_swap5in7_embed5 k i5
    have hpi : (ame7_piOfK k i).1 = j.1 + 2 := by
      change (ame7_swap5in7 k i + (2 : Fin 7)).1 = j.1 + 2
      rw [hsw]
      change (j.1 + 2) % 7 = j.1 + 2
      have hj5 : j.1 < 5 := j.isLt
      exact Nat.mod_eq_of_lt (by omega)
    have hlhs : ame7_join52 ((ame7_eK k).symm (b, w)) z i = ame7_e5.symm (b, w) j := by
      simp [ame7_join52, combineFirst, hi, ame7_eK, i5, j]
    rw [hlhs]
    by_cases hj0 : j.1 = 0
    · have hlt3 : (ame7_piOfK k i).1 < 3 := by omega
      have hnot2 : ¬ (ame7_piOfK k i).1 < 2 := by omega
      change (if h : j.1 = 0 then b else w ⟨j.1 - 1, by omega⟩) =
        combineFirst (n := 7) (d := 2) 3 (by decide) (ame7_u3 z b) w (ame7_piOfK k i)
      rw [dif_pos hj0]
      simp only [combineFirst, dif_pos hlt3, ame7_u3, dif_neg hnot2]
    · have hge3 : ¬ (ame7_piOfK k i).1 < 3 := by omega
      change (if h : j.1 = 0 then b else w ⟨j.1 - 1, by omega⟩) =
        combineFirst (n := 7) (d := 2) 3 (by decide) (ame7_u3 z b) w (ame7_piOfK k i)
      rw [dif_neg hj0]
      simp only [combineFirst, dif_neg hge3]
      exact congrArg w (Fin.ext (by dsimp only; omega))
  · have hne1 : i ≠ ame7_embed5 k := fun h => by
      have hval : i.1 = (ame7_embed5 k).1 := congrArg Fin.val h
      have := k.isLt
      change i.1 = k.1 at hval
      omega
    have hne2 : i ≠ (0 : Fin 7) := fun h => by
      have hval : i.1 = (0 : Fin 7).1 := congrArg Fin.val h
      change i.1 = 0 at hval
      omega
    have hsw : ame7_swap5in7 k i = i := Equiv.swap_apply_of_ne_of_ne hne1 hne2
    have hi56 : i.1 = 5 ∨ i.1 = 6 := by have := i.isLt; omega
    rcases hi56 with h5 | h6
    · have hpi : (ame7_piOfK k i).1 = 0 := by
        change (ame7_swap5in7 k i + (2 : Fin 7)).1 = 0
        rw [hsw, Fin.val_add, h5]
        decide
      have hlt3 : (ame7_piOfK k i).1 < 3 := by omega
      have hlt2 : (ame7_piOfK k i).1 < 2 := by omega
      simp only [ame7_join52, combineFirst, dif_neg hi, permuteConfig, dif_pos hlt3, ame7_u3,
        dif_pos hlt2]
      exact congrArg z (Fin.ext (by dsimp only; omega))
    · have hpi : (ame7_piOfK k i).1 = 1 := by
        change (ame7_swap5in7 k i + (2 : Fin 7)).1 = 1
        rw [hsw, Fin.val_add, h6]
        decide
      have hlt3 : (ame7_piOfK k i).1 < 3 := by omega
      have hlt2 : (ame7_piOfK k i).1 < 2 := by omega
      simp only [ame7_join52, combineFirst, dif_neg hi, permuteConfig, dif_pos hlt3, ame7_u3,
        dif_pos hlt2]
      exact congrArg z (Fin.ext (by dsimp only; omega))

private lemma ame7_red3 {ψ : StateVector 7 2} (hψ : IsAME ψ) (π : Equiv.Perm (Fin 7))
    (u v : Config 3 2) :
    (∑ w : Config 4 2,
      ψ (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) u w)) *
        star (ψ (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) v w)))) =
      if u = v then (8 : ℂ)⁻¹ else 0 := by
  have hred : reducedDensityFirst (n := 7) (d := 2) 3 (by decide) (permuteState π ψ) =
      maximallyMixed 3 2 := by
    simpa [HasMaximallyMixedFirstReduction] using hψ.2 π
  have huv := congrArg (fun A : Matrix (Config 3 2) (Config 3 2) ℂ => A u v) hred
  rw [reducedDensityFirst, maximallyMixed_apply, card_config] at huv
  norm_num at huv
  simpa [permuteState_apply] using huv

private def ame7_matM (ψ : StateVector 7 2) : Matrix (Config 5 2) (Config 2 2) ℂ :=
  fun x z => ψ (ame7_join52 x z)

private lemma ame7_matM_conjTranspose_mul {ψ : StateVector 7 2} (hψ : IsAME ψ) :
    (ame7_matM ψ).conjTranspose * ame7_matM ψ = ((4 : ℂ)⁻¹) • 1 := by
  ext z₁ z₂
  have hsum :
      (∑ x : Config 5 2, ame7_matM ψ x z₁ * star (ame7_matM ψ x z₂)) =
        if z₁ = z₂ then (4 : ℂ)⁻¹ else 0 := by
    rw [← (ame7_eK 0).symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ b : Fin 2,
        (∑ w : Config 4 2,
          ame7_matM ψ ((ame7_eK 0).symm (b, w)) z₁ *
            star (ame7_matM ψ ((ame7_eK 0).symm (b, w)) z₂)) =
        if z₁ = z₂ then (8 : ℂ)⁻¹ else 0 := by
      intro b
      have h3 := ame7_red3 hψ (ame7_piOfK 0) (ame7_u3 z₁ b) (ame7_u3 z₂ b)
      have hterm : ∀ w : Config 4 2,
          ame7_matM ψ ((ame7_eK 0).symm (b, w)) z₁ *
            star (ame7_matM ψ ((ame7_eK 0).symm (b, w)) z₂) =
            ψ (permuteConfig (ame7_piOfK 0)
              (combineFirst (n := 7) (d := 2) 3 (by decide) (ame7_u3 z₁ b) w)) *
              star (ψ (permuteConfig (ame7_piOfK 0)
                (combineFirst (n := 7) (d := 2) 3 (by decide) (ame7_u3 z₂ b) w))) := by
        intro w
        simp only [ame7_matM, ame7_join52_eK_eq]
      simp_rw [hterm]
      rw [h3]
      simp [ame7_u3_eq_iff]
    simp_rw [hinner]
    simp only [Fin.sum_univ_two]
    split_ifs <;> norm_num
  have hstar := congrArg star hsum
  simp only [star_sum, star_mul', star_star] at hstar
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [hstar]
  split_ifs <;> norm_num

private lemma ame7_ptrace5_rhoB_mul_M {ψ : StateVector 7 2} (hψ : IsAME ψ) (k : Fin 5) :
    ame7_ptrace5 k (ame7_matM ψ * (ame7_matM ψ).conjTranspose) * ame7_matM ψ =
      ((8 : ℂ)⁻¹) • ame7_matM ψ := by
  ext x z
  simp only [Matrix.mul_apply, ame7_ptrace5, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [← (ame7_eK k).symm.sum_comp, Fintype.sum_prod_type]
  have hfilt :
      (∑ a : Fin 2, ∑ w : Config 4 2,
        (if x k = (ame7_eK k).symm (a, w) k then
          ∑ b : Fin 2, ∑ z' : Config 2 2,
            ame7_matM ψ (Function.update x k b) z' *
              star (ame7_matM ψ (Function.update ((ame7_eK k).symm (a, w)) k b) z')
        else 0) * ame7_matM ψ ((ame7_eK k).symm (a, w)) z) =
      ∑ w : Config 4 2,
        (∑ b : Fin 2, ∑ z' : Config 2 2,
          ame7_matM ψ (Function.update x k b) z' *
            star (ame7_matM ψ ((ame7_eK k).symm (b, w)) z')) *
          ame7_matM ψ ((ame7_eK k).symm (x k, w)) z := by
    rw [Finset.sum_eq_single (x k)]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp only [ame7_eK_symm_at_k, ↓reduceIte, ame7_update_eK_symm]
    · intro a _ ha
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [ame7_eK_symm_at_k, Ne.symm ha]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hfilt]
  have hcomm :
      (∑ w : Config 4 2,
        (∑ b : Fin 2, ∑ z' : Config 2 2,
          ame7_matM ψ (Function.update x k b) z' *
            star (ame7_matM ψ ((ame7_eK k).symm (b, w)) z')) *
          ame7_matM ψ ((ame7_eK k).symm (x k, w)) z) =
      ∑ b : Fin 2, ∑ z' : Config 2 2,
        ame7_matM ψ (Function.update x k b) z' *
          (∑ w : Config 4 2,
            star (ame7_matM ψ ((ame7_eK k).symm (b, w)) z') *
              ame7_matM ψ ((ame7_eK k).symm (x k, w)) z) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [hcomm]
  have hinner : ∀ (b : Fin 2) (z' : Config 2 2),
      (∑ w : Config 4 2,
        star (ame7_matM ψ ((ame7_eK k).symm (b, w)) z') *
          ame7_matM ψ ((ame7_eK k).symm (x k, w)) z) =
      if z' = z ∧ b = x k then (8 : ℂ)⁻¹ else 0 := by
    intro b z'
    have h3 := ame7_red3 hψ (ame7_piOfK k) (ame7_u3 z' b) (ame7_u3 z (x k))
    have hterm : ∀ w : Config 4 2,
        ame7_matM ψ ((ame7_eK k).symm (b, w)) z' *
          star (ame7_matM ψ ((ame7_eK k).symm (x k, w)) z) =
          ψ (permuteConfig (ame7_piOfK k)
            (combineFirst (n := 7) (d := 2) 3 (by decide) (ame7_u3 z' b) w)) *
            star (ψ (permuteConfig (ame7_piOfK k)
              (combineFirst (n := 7) (d := 2) 3 (by decide) (ame7_u3 z (x k)) w))) := by
      intro w
      simp only [ame7_matM, ame7_join52_eK_eq]
    have hsum :
        (∑ w : Config 4 2,
          ame7_matM ψ ((ame7_eK k).symm (b, w)) z' *
            star (ame7_matM ψ ((ame7_eK k).symm (x k, w)) z)) =
        if z' = z ∧ b = x k then (8 : ℂ)⁻¹ else 0 := by
      simp_rw [hterm]
      rw [h3]
      simp [ame7_u3_eq_iff]
    have hstar := congrArg star hsum
    simp only [star_sum, star_mul', star_star] at hstar
    rw [hstar]
    split_ifs <;> norm_num
  simp_rw [hinner]
  rw [Finset.sum_eq_single (x k)]
  · rw [Finset.sum_eq_single z]
    · simp only [and_self, ↓reduceIte, Function.update_eq_self]
      ring
    · intro z' _ hz'; simp [hz']
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro b _ hb
    exact Finset.sum_eq_zero fun z' _ => by simp [hb]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private def ame7_e4 : (Fin 2 × Fin 2) × Config 2 2 ≃ Config 4 2 where
  toFun p r :=
    match r.1 with
    | 0 => p.1.1
    | 1 => p.1.2
    | 2 => p.2 0
    | _ => p.2 1
  invFun w := ((w 0, w 1), fun i => if i = 0 then w 2 else w 3)
  left_inv p := by
    rcases p with ⟨⟨b₁, b₂⟩, z⟩
    apply Prod.ext
    · rfl
    · funext i; fin_cases i <;> rfl
  right_inv w := by
    funext r; fin_cases r <;> rfl

private lemma ame7_ptrace5_ptrace5_rhoB {ψ : StateVector 7 2} (hψ : IsAME ψ) {j k : Fin 5}
    (hjk : j ≠ k) :
    ame7_ptrace5 j (ame7_ptrace5 k (ame7_matM ψ * (ame7_matM ψ).conjTranspose)) = ((8 : ℂ)⁻¹) • 1 := by
  let τ₁ : Equiv.Perm (Fin 5) := Equiv.swap j (3 : Fin 5)
  let τ : Equiv.Perm (Fin 5) := τ₁.trans (Equiv.swap (τ₁ k) (4 : Fin 5))
  have hτk : τ k = 4 := by simp [τ]
  have hτj : τ j = 3 := by
    have h1 : τ₁ j = 3 := by simp [τ₁]
    have hne : τ₁ k ≠ 3 := by
      intro heq
      exact hjk.symm (τ₁.injective (heq.trans h1.symm))
    have h34 : (3 : Fin 5) ≠ 4 := by decide
    simp only [τ, Equiv.trans_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm h34
  let π : Equiv.Perm (Fin 7) :=
    { toFun := fun i => if h : i.1 < 5 then ⟨(τ ⟨i.1, h⟩).1, by omega⟩ else i
      invFun := fun i => if h : i.1 < 5 then ⟨(τ.symm ⟨i.1, h⟩).1, by omega⟩ else i
      left_inv := fun i => by
        by_cases h : i.1 < 5
        · simp [h, (τ ⟨i.1, h⟩).isLt]
        · simp [h]
      right_inv := fun i => by
        by_cases h : i.1 < 5
        · simp [h, (τ.symm ⟨i.1, h⟩).isLt]
        · simp [h] }
  let u3' : Config 5 2 → Config 3 2 := fun x r => x (τ.symm ⟨r.1, by omega⟩)
  have hjoin : ∀ (x : Config 5 2) (b₁ b₂ : Fin 2) (z : Config 2 2),
      ame7_join52 (Function.update (Function.update x j b₁) k b₂) z =
        permuteConfig π
          (combineFirst (n := 7) (d := 2) 3 (by decide) (u3' x) (ame7_e4 ((b₁, b₂), z))) := by
    intro x b₁ b₂ z
    funext i
    by_cases hi : i.1 < 5
    · let i5 : Fin 5 := ⟨i.1, hi⟩
      have hpi : π i = ⟨(τ i5).1, by omega⟩ := by simp [π, hi, i5]
      by_cases hik : i5 = k
      · have hτi : (τ i5).1 = 4 := by rw [hik, hτk]; rfl
        have hge3 : ¬ (π i).1 < 3 := by rw [hpi]; dsimp; omega
        have hidx : (⟨(π i).1 - 3, by omega⟩ : Fin 4) = 1 :=
          Fin.ext (by dsimp only; rw [hpi]; dsimp only; omega)
        simp only [ame7_join52, combineFirst, dif_pos hi, permuteConfig, dif_neg hge3]
        change Function.update (Function.update x j b₁) k b₂ i5 = ame7_e4 ((b₁, b₂), z) _
        rw [hik, Function.update_self, hidx]
        rfl
      · by_cases hij : i5 = j
        · have hτi : (τ i5).1 = 3 := by rw [hij, hτj]; rfl
          have hge3 : ¬ (π i).1 < 3 := by rw [hpi]; dsimp; omega
          have hidx : (⟨(π i).1 - 3, by omega⟩ : Fin 4) = 0 :=
            Fin.ext (by dsimp only; rw [hpi]; dsimp only; omega)
          simp only [ame7_join52, combineFirst, dif_pos hi, permuteConfig, dif_neg hge3]
          change Function.update (Function.update x j b₁) k b₂ i5 = ame7_e4 ((b₁, b₂), z) _
          rw [Function.update_of_ne hik, hij, Function.update_self, hidx]
          rfl
        · have hne3 : τ i5 ≠ 3 := fun h => hij (τ.injective (h.trans hτj.symm))
          have hne4 : τ i5 ≠ 4 := fun h => hik (τ.injective (h.trans hτk.symm))
          have hlt3 : (τ i5).1 < 3 := by
            have hlt5 := (τ i5).isLt
            have h3 : (τ i5).1 ≠ 3 := fun h => hne3 (Fin.ext h)
            have h4 : (τ i5).1 ≠ 4 := fun h => hne4 (Fin.ext h)
            omega
          have hpi_lt : (π i).1 < 3 := by rw [hpi]; exact hlt3
          simp only [ame7_join52, combineFirst, dif_pos hi, permuteConfig, dif_pos hpi_lt, u3']
          change Function.update (Function.update x j b₁) k b₂ i5 =
            x (τ.symm ⟨(π i).1, by omega⟩)
          rw [Function.update_of_ne hik, Function.update_of_ne hij]
          have harg : (⟨(π i).1, by omega⟩ : Fin 5) = τ i5 :=
            Fin.ext (by dsimp only; rw [hpi])
          rw [harg, Equiv.symm_apply_apply]
    · have hpi : π i = i := by simp [π, hi]
      have hge3 : ¬ (π i).1 < 3 := by rw [hpi]; omega
      have hi56 : i.1 = 5 ∨ i.1 = 6 := by have := i.isLt; omega
      rcases hi56 with h5 | h6
      · have hidx : (⟨(π i).1 - 3, by omega⟩ : Fin 4) = 2 :=
          Fin.ext (by dsimp only; rw [hpi]; omega)
        have hzidx : (⟨i.1 - 5, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp only; omega)
        simp only [ame7_join52, combineFirst, dif_neg hi, permuteConfig, dif_neg hge3, hidx, hzidx]
        rfl
      · have hidx : (⟨(π i).1 - 3, by omega⟩ : Fin 4) = 3 :=
          Fin.ext (by dsimp only; rw [hpi]; omega)
        have hzidx : (⟨i.1 - 5, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp only; omega)
        simp only [ame7_join52, combineFirst, dif_neg hi, permuteConfig, dif_neg hge3, hidx, hzidx]
        rfl
  ext x y
  simp only [ame7_ptrace5, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hxj : x j = y j
  · rw [if_pos hxj]
    have hupd_k : ∀ b₁ : Fin 2,
        Function.update x j b₁ k = x k ∧ Function.update y j b₁ k = y k := fun b₁ =>
      ⟨Function.update_of_ne hjk.symm _ _, Function.update_of_ne hjk.symm _ _⟩
    by_cases hxk : x k = y k
    · have hsum_eq :
          (∑ b₁ : Fin 2,
            if Function.update x j b₁ k = Function.update y j b₁ k then
              ∑ b₂ : Fin 2, ∑ z : Config 2 2,
                ame7_matM ψ (Function.update (Function.update x j b₁) k b₂) z *
                  star (ame7_matM ψ (Function.update (Function.update y j b₁) k b₂) z)
            else 0) =
          ∑ w : Config 4 2,
            ψ (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) (u3' x) w)) *
              star (ψ (permuteConfig π
                (combineFirst (n := 7) (d := 2) 3 (by decide) (u3' y) w))) := by
        rw [← ame7_e4.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [(hupd_k b₁).1, (hupd_k b₁).2, if_pos hxk]
        refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun z _ => ?_
        simp only [ame7_matM, hjoin]
      rw [hsum_eq, ame7_red3 hψ π (u3' x) (u3' y)]
      have hiff : u3' x = u3' y ↔ x = y := by
        constructor
        · intro hu
          funext i
          by_cases hik : i = k
          · subst hik; exact hxk
          · by_cases hij : i = j
            · subst hij; exact hxj
            · have hne3 : τ i ≠ 3 := fun h => hij (τ.injective (h.trans hτj.symm))
              have hne4 : τ i ≠ 4 := fun h => hik (τ.injective (h.trans hτk.symm))
              have hlt3 : (τ i).1 < 3 := by
                have hlt5 := (τ i).isLt
                have h3 : (τ i).1 ≠ 3 := fun h => hne3 (Fin.ext h)
                have h4 : (τ i).1 ≠ 4 := fun h => hne4 (Fin.ext h)
                omega
              have hval := congrFun hu ⟨(τ i).1, hlt3⟩
              dsimp only [u3'] at hval
              have harg : (⟨(τ i).1, by omega⟩ : Fin 5) = τ i := Fin.ext rfl
              rw [harg, Equiv.symm_apply_apply] at hval
              exact hval
        · rintro rfl; rfl
      by_cases hxy : x = y
      · simp [hxy, hiff]
      · simp [hxy, hiff]
    · have hne : x ≠ y := fun h => hxk (congrFun h k)
      rw [if_neg hne, mul_zero]
      refine Finset.sum_eq_zero fun b₁ _ => ?_
      rw [(hupd_k b₁).1, (hupd_k b₁).2, if_neg hxk]
  · have hne : x ≠ y := fun h => hxj (congrFun h j)
    rw [if_neg hxj, if_neg hne, mul_zero]

/- ### Main nonexistence proof -/

theorem ame_7_2_not_exists : ¬ ExistsAME 7 2 := by
  rintro ⟨ψ, hψ⟩
  let M : Matrix (Config 5 2) (Config 2 2) ℂ := ame7_matM ψ
  let ρB : Matrix (Config 5 2) (Config 5 2) ℂ := M * M.conjTranspose
  have hMtM : M.conjTranspose * M = ((4 : ℂ)⁻¹) • (1 : Matrix (Config 2 2) (Config 2 2) ℂ) :=
    ame7_matM_conjTranspose_mul hψ
  have hρBM : ρB * M = ((4 : ℂ)⁻¹) • M := by
    calc
      ρB * M = M * (M.conjTranspose * M) := ame7_mat_mul_assoc M M.conjTranspose M
      _ = M * (((4 : ℂ)⁻¹) • (1 : Matrix (Config 2 2) (Config 2 2) ℂ)) := by rw [hMtM]
      _ = ((4 : ℂ)⁻¹) • M := by rw [ame7_mat_mul_smul, ame7_mat_mul_one]
  have hρB_sq : ρB * ρB = ((4 : ℂ)⁻¹) • ρB := by
    calc
      ρB * ρB = (ρB * M) * M.conjTranspose := (ame7_mat_mul_assoc ρB M M.conjTranspose).symm
      _ = (((4 : ℂ)⁻¹) • M) * M.conjTranspose := by rw [hρBM]
      _ = ((4 : ℂ)⁻¹) • ρB := ame7_mat_smul_mul _ M M.conjTranspose
  let P : Fin 5 → Matrix (Config 5 2) (Config 5 2) ℂ := fun k => (16 : ℂ) • ame7_ptrace5 k ρB - 1
  let E : Matrix (Config 5 2) (Config 5 2) ℂ := 1 + ∑ k : Fin 5, P k
  let O : Matrix (Config 5 2) (Config 5 2) ℂ := (32 : ℂ) • ρB - E
  have hEO : E + O = (32 : ℂ) • ρB := by
    ext x y
    simp only [O, Matrix.add_apply, Matrix.sub_apply]
    ring
  have hptr_P_self : ∀ k : Fin 5, ame7_ptrace5 k (P k) = (2 : ℂ) • P k := by
    intro k
    dsimp only [P]
    rw [ame7_ptrace5_sub, ame7_ptrace5_smul, ame7_ptrace5_idem, ame7_ptrace5_one]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hptr_P_ne : ∀ {j k : Fin 5}, j ≠ k → ame7_ptrace5 j (P k) = 0 := by
    intro j k hjk
    have hpp : ame7_ptrace5 j (ame7_ptrace5 k ρB) = ((8 : ℂ)⁻¹) • 1 :=
      ame7_ptrace5_ptrace5_rhoB hψ hjk
    dsimp only [P]
    rw [ame7_ptrace5_sub, ame7_ptrace5_smul, ame7_ptrace5_one, hpp]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have htheta_one : ∀ j : Fin 5, ame7_theta5 j 1 = (1 : ℂ) • 1 := by
    intro j
    rw [ame7_theta5, ame7_ptrace5_one, one_smul]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hTheta_one : ame7_Theta5 1 = 1 := by
    have h := ame7_Theta5_of_eig 1 (fun _ => 1) htheta_one
    simpa using h
  have hTheta_P : ∀ k : Fin 5, ame7_Theta5 (P k) = P k := by
    intro k
    let ε : Fin 5 → ℂ := fun j => if j = k then 1 else -1
    have heig : ∀ j : Fin 5, ame7_theta5 j (P k) = ε j • P k := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        rw [ame7_theta5, hptr_P_self j]
        simp only [ε, ↓reduceIte, one_smul]
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      · rw [ame7_theta5, hptr_P_ne hjk]
        simp only [ε, if_neg hjk, neg_smul, one_smul, zero_sub]
    have h := ame7_Theta5_of_eig (P k) ε heig
    have hprod : ε 0 * ε 1 * ε 2 * ε 3 * ε 4 = 1 := by
      fin_cases k <;> (simp only [ε, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl]; norm_num)
    rw [h, hprod, one_smul]
  have hTheta_E : ame7_Theta5 E = E := by
    simp only [E, ame7_Theta5_add, ame7_Theta5_sum, hTheta_one, hTheta_P]
  have hptr_O : ∀ j : Fin 5, ame7_ptrace5 j O = 0 := by
    intro j
    simp only [O, E, ame7_ptrace5_sub, ame7_ptrace5_add, ame7_ptrace5_smul, ame7_ptrace5_one,
      ame7_ptrace5_sum]
    rw [Finset.sum_eq_single j]
    · rw [hptr_P_self j]
      simp only [P, smul_sub, smul_smul]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    · intro k _ hkj
      exact hptr_P_ne (Ne.symm hkj)
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hTheta_O : ame7_Theta5 O = -O := by
    have heig : ∀ j : Fin 5, ame7_theta5 j O = (-1 : ℂ) • O := by
      intro j
      rw [ame7_theta5, hptr_O j, zero_sub, neg_smul, one_smul]
    have h := ame7_Theta5_of_eig O (fun _ => -1) heig
    simpa using h
  have hsq_plus : (E + O) * (E + O) = (8 : ℂ) • (E + O) := by
    rw [hEO, ame7_mat_smul_mul, ame7_mat_mul_smul, hρB_sq, smul_smul, smul_smul, smul_smul]
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hsq_minus : (E - O) * (E - O) = (8 : ℂ) • (E - O) := by
    have h := congrArg ame7_Theta5 hsq_plus
    rw [ame7_Theta5_mul, ame7_Theta5_smul, ame7_Theta5_add, hTheta_E, hTheta_O] at h
    simpa [sub_eq_add_neg] using h
  have hanti : E * O + O * E = (8 : ℂ) • O := by
    have hdiff : (E + O) * (E + O) - (E - O) * (E - O) =
        (8 : ℂ) • (E + O) - (8 : ℂ) • (E - O) := by
      rw [hsq_plus, hsq_minus]
    have hlhs : (E + O) * (E + O) - (E - O) * (E - O) = (2 : ℂ) • (E * O + O * E) := by
      rw [ame7_mat_add_mul E O (E + O), ame7_mat_mul_add E E O, ame7_mat_mul_add O E O,
        ame7_mat_sub_mul E O (E - O), ame7_mat_mul_sub E E O, ame7_mat_mul_sub O E O]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hrhs : (8 : ℂ) • (E + O) - (8 : ℂ) • (E - O) = (16 : ℂ) • O := by
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hlhs, hrhs] at hdiff
    ext x y
    have hxy := congrArg (fun A : Matrix (Config 5 2) (Config 5 2) ℂ => A x y) hdiff
    simp only [Matrix.smul_apply, smul_eq_mul] at hxy ⊢
    linear_combination (2 : ℂ)⁻¹ * hxy
  have hptrM : ∀ k : Fin 5, ame7_ptrace5 k ρB * M = ((8 : ℂ)⁻¹) • M :=
    fun k => ame7_ptrace5_rhoB_mul_M hψ k
  have hPM : ∀ k : Fin 5, P k * M = M := by
    intro k
    dsimp only [P]
    rw [ame7_mat_sub_mul, ame7_mat_smul_mul, ame7_mat_one_mul, hptrM k, smul_smul]
    ext x z
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hEM : E * M = (6 : ℂ) • M := by
    dsimp only [E]
    rw [ame7_mat_add_mul, ame7_mat_one_mul, ame7_mat_sum_mul]
    simp only [hPM, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext x z
    simp only [Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hOM : O * M = (2 : ℂ) • M := by
    have hsumM : (E + O) * M = (8 : ℂ) • M := by
      rw [hEO, ame7_mat_smul_mul, hρBM, smul_smul]
      ext x z
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    rw [ame7_mat_add_mul, hEM] at hsumM
    ext x z
    have hxz := congrArg (fun A : Matrix (Config 5 2) (Config 2 2) ℂ => A x z) hsumM
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hxz ⊢
    linear_combination hxz
  have hcontra : (24 : ℂ) • M = (16 : ℂ) • M := by
    have h1 := congrArg (· * M) hanti
    rw [ame7_mat_add_mul, ame7_mat_mul_assoc, ame7_mat_mul_assoc, hOM, hEM,
      ame7_mat_mul_smul, ame7_mat_mul_smul, hEM, hOM, ame7_mat_smul_mul, hOM,
      smul_smul, smul_smul, smul_smul] at h1
    ext x z
    have hxz := congrArg (fun A : Matrix (Config 5 2) (Config 2 2) ℂ => A x z) h1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hxz ⊢
    linear_combination hxz
  have hM_zero : M = 0 := by
    ext x z
    have hxz := congrArg (fun A : Matrix (Config 5 2) (Config 2 2) ℂ => A x z) hcontra
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hxz ⊢
    linear_combination (8 : ℂ)⁻¹ * hxz
  have hzero : ψ = 0 := by
    ext w
    let x : Config 5 2 := fun i => w ⟨i.1, by omega⟩
    let z : Config 2 2 := fun j => w ⟨j.1 + 5, by omega⟩
    have hw : ame7_join52 x z = w := by
      funext i
      by_cases hi : i.1 < 5
      · simp [ame7_join52, combineFirst, x, hi]
      · simp only [ame7_join52, combineFirst, hi, ↓reduceDIte, z]
        exact congrArg w (Fin.ext (by dsimp only; omega))
    have hM0 : M x z = 0 := congrArg (fun A => A x z) hM_zero
    change ψ w = 0
    rw [← hw]
    exact hM0
  have h1 : (0 : ℝ) = 1 := by
    simpa [IsNormalized, hzero] using hψ.1
  norm_num at h1

end OpenProofs.OpenQuantumProblem35
