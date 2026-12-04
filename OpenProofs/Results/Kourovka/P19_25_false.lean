import FormalConjectures.Kourovka.«19_25»

/-!
# Disproof of `Kourovka.«19.25».kourovka_19_25` (tier b)

Reference: `OpenProofs.Statements.Kourovka19_25Neg.kourovka_19_25_false`, the negation of the open
Kourovka Notebook problem 19.25 (Curtin–Pourgholi).

Proof idea: Exhibit two finite groups of order `6048` with identical totient-order sum `23984`:
- `K1925SU33 = SU(3, 3) ≅ PSU(3, 3)` over `𝔽_9 = 𝔽_3[i]` (`i^2 = -1`): cardinality `252 * 24 = 6048`
  via the Hermitian cross-product bijection; 14 explicit conjugacy-class representatives separated
  by `(orderOf g, trace g, (g - 1)^2 = 0)`; upper bounds on all 14 centralizers (block-diagonal
  `U(2, 3)` for `2A, 4A, 4B`, explicit 3-parameter reconstruction for `3A`, and cyclic-matrix
  polynomials `a I + b g + c g^2` for the remaining 9 classes); Orbit-Stabilizer forces exact
  class sizes summing to `6048`, giving `∑ φ (orderOf g) = 23984` and simplicity (only index-2
  subset sums divide `6048`, killed by 9 explicit squares forcing `≥ 3150 > 3024` elements into
  any index-2 normal subgroup).
- `K1925H = C_6 × S_4 × AGL(1, 7)`: order `6 * 24 * 42 = 6048`, non-simple via `ker Prod.fst`,
  and `∑ φ (orderOf h) = 23984` via factored order distributions of the three factors.
-/

open scoped Nat Group Matrix

namespace OpenProofs.Kourovka19_25

/- ### Part 1: Non-recursive computable element order helper -/

private def k1925_ordStep {G : Type*} [Monoid G] [DecidableEq G] (g : G)
    (st : ℕ × G × ℕ) : ℕ × G × ℕ :=
  if st.2.2 ≠ 0 then st
  else if st.2.1 = 1 then (st.1, st.2.1, st.1)
  else (st.1 + 1, st.2.1 * g, 0)

private def k1925_findOrd {G : Type*} [Monoid G] [DecidableEq G] (g : G) (bound : ℕ) : ℕ :=
  (Nat.iterate (k1925_ordStep g) bound (1, g, 0)).2.2

private lemma k1925_findOrd_inv {G : Type*} [Monoid G] [DecidableEq G] (g : G) (n : ℕ) :
    ((Nat.iterate (k1925_ordStep g) n (1, g, 0)).2.2 ≠ 0 →
      orderOf g = (Nat.iterate (k1925_ordStep g) n (1, g, 0)).2.2) ∧
    ((Nat.iterate (k1925_ordStep g) n (1, g, 0)).2.2 = 0 →
      (Nat.iterate (k1925_ordStep g) n (1, g, 0)).1 = n + 1 ∧
      (Nat.iterate (k1925_ordStep g) n (1, g, 0)).2.1 = g ^ (n + 1) ∧
      ∀ m, 0 < m → m ≤ n → g ^ m ≠ 1) := by
  induction n with
  | zero =>
      exact ⟨fun h => absurd rfl h, fun _ => ⟨rfl, (pow_one g).symm, fun m h1 h2 => by omega⟩⟩
  | succ n ih =>
      have hstep : Nat.iterate (k1925_ordStep g) (n + 1) (1, g, 0) =
          k1925_ordStep g (Nat.iterate (k1925_ordStep g) n (1, g, 0)) :=
        Function.iterate_succ_apply' (k1925_ordStep g) n (1, g, 0)
      rw [hstep]
      generalize Nat.iterate (k1925_ordStep g) n (1, g, 0) = st at ih ⊢
      unfold k1925_ordStep
      split_ifs with hdone h1
      · exact ⟨fun _ => ih.1 hdone, fun h0 => (hdone h0).elim⟩
      · have hd0 : st.2.2 = 0 := not_not.mp hdone
        obtain ⟨hk, hpow, hmin⟩ := ih.2 hd0
        refine ⟨fun _ => ?_, fun h0 => absurd (hk.symm.trans h0) (Nat.succ_ne_zero n)⟩
        dsimp only
        rw [hk]
        exact (orderOf_eq_iff (Nat.succ_pos n)).mpr ⟨hpow ▸ h1, fun m hm hpos =>
          hmin m hpos (Nat.le_of_lt_succ hm)⟩
      · have hd0 : st.2.2 = 0 := not_not.mp hdone
        obtain ⟨hk, hpow, hmin⟩ := ih.2 hd0
        refine ⟨fun h => absurd rfl h, fun _ => ⟨by dsimp only; rw [hk], ?_, fun m hpos hm => ?_⟩⟩
        · dsimp only; rw [hpow, ← pow_succ]
        · rcases Nat.lt_or_eq_of_le hm with hlt | rfl
          · exact hmin m hpos (Nat.le_of_lt_succ hlt)
          · exact hpow ▸ h1

private lemma k1925_orderOf_eq_findOrd {G : Type*} [Monoid G] [DecidableEq G] (g : G) (bound : ℕ)
    (h : k1925_findOrd g bound ≠ 0) : orderOf g = k1925_findOrd g bound :=
  (k1925_findOrd_inv g bound).1 h

private lemma k1925_orderOf_prod {A B : Type*} [Group A] [Group B] [Fintype A] [Fintype B]
    (a : A) (b : B) : orderOf (a, b) = Nat.lcm (orderOf a) (orderOf b) := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one]
    exact Prod.ext
      (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _))
      (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _))
  · refine Nat.lcm_dvd ?_ ?_
    · rw [orderOf_dvd_iff_pow_eq_one]
      exact congrArg Prod.fst (pow_orderOf_eq_one (a, b))
    · rw [orderOf_dvd_iff_pow_eq_one]
      exact congrArg Prod.snd (pow_orderOf_eq_one (a, b))

/- ### Part 2: The finite field `K1925F9 = 𝔽_3[i]` (`i^2 = -1`) and low-depth triple counting -/

private abbrev K1925F9 := QuadraticAlgebra (ZMod 3) (-1) 0

private def k1925_normSq (x : K1925F9) : ZMod 3 :=
  x.re * x.re + x.im * x.im

private def k1925_inv (x : K1925F9) : K1925F9 :=
  ⟨x.re * k1925_normSq x, -x.im * k1925_normSq x⟩

private instance k1925F9_fintype : Fintype K1925F9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3) (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0).symm

private def k1925_f9List : List K1925F9 :=
  [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩]

private lemma k1925_f9List_nodup : k1925_f9List.Nodup := by decide
private lemma k1925_f9List_mem (x : K1925F9) : x ∈ k1925_f9List := by revert x; decide

private def k1925_countTriples (P : K1925F9 → K1925F9 → K1925F9 → Bool) : ℕ :=
  (k1925_f9List.map fun a =>
    (k1925_f9List.map fun b =>
      (k1925_f9List.map fun c => if P a b c = true then 1 else 0).sum).sum).sum

private lemma k1925_list_sum_eq_finset {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (f : α → ℕ) : (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
      have hxm : x ∉ xs.toFinset := by simpa using hx
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hxm, ih hxs]

private lemma k1925_f9List_sum (f : K1925F9 → ℕ) :
    (k1925_f9List.map f).sum = ∑ x : K1925F9, f x := by
  have hu : k1925_f9List.toFinset = Finset.univ := by ext x; simp [k1925_f9List_mem x]
  rw [k1925_list_sum_eq_finset _ k1925_f9List_nodup, hu]

private lemma k1925_countTriples_eq (P : K1925F9 → K1925F9 → K1925F9 → Bool) :
    k1925_countTriples P =
      (Finset.univ.filter fun p : K1925F9 × K1925F9 × K1925F9 => P p.1 p.2.1 p.2.2 = true).card := by
  unfold k1925_countTriples
  simp_rw [k1925_f9List_sum]
  symm
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]

private lemma k1925_mul_inv_cancel (x : K1925F9) (hx : x ≠ 0) : x * k1925_inv x = 1 := by
  revert x hx; decide

private lemma k1925_inv_mul_cancel (x : K1925F9) (hx : x ≠ 0) : k1925_inv x * x = 1 := by
  rw [mul_comm]; exact k1925_mul_inv_cancel x hx

private lemma k1925_mul_eq_zero {x y : K1925F9} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  revert x y h; decide

private lemma k1925_unit_norm_cases_list :
    ∀ a ∈ k1925_f9List, ∀ b ∈ k1925_f9List, ∀ c ∈ k1925_f9List,
      star a * a + star b * b + star c * c = 1 →
        a = 0 ∨ b = 0 ∨ c = 0 ∨
          (star a * a = 1 ∧ star b * b = 1) ∨
          (star a * a = 1 ∧ star c * c = 1) ∨
          (star b * b = 1 ∧ star c * c = 1) := by decide

private lemma k1925_unit_norm_cases (a b c : K1925F9)
    (h : star a * a + star b * b + star c * c = 1) :
    a = 0 ∨ b = 0 ∨ c = 0 ∨
      (star a * a = 1 ∧ star b * b = 1) ∨
      (star a * a = 1 ∧ star c * c = 1) ∨
      (star b * b = 1 ∧ star c * c = 1) :=
  k1925_unit_norm_cases_list a (k1925_f9List_mem a) b (k1925_f9List_mem b) c (k1925_f9List_mem c) h

/- ### Part 3: `K1925SU33 = SU(3, 3)` and its cardinality `6048` -/

private abbrev K1925Mat3 := Matrix (Fin 3) (Fin 3) K1925F9
private abbrev K1925Vec3 := Fin 3 → K1925F9

private def k1925_v3 (a b c : K1925F9) : K1925Vec3 :=
  fun i => match i.1 with | 0 => a | 1 => b | _ => c

private lemma k1925_v3_0 (a b c : K1925F9) : k1925_v3 a b c 0 = a := rfl
private lemma k1925_v3_1 (a b c : K1925F9) : k1925_v3 a b c 1 = b := rfl
private lemma k1925_v3_2 (a b c : K1925F9) : k1925_v3 a b c 2 = c := rfl

private def k1925_m3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : K1925F9) : K1925Mat3 :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | _, 0 => a20 | _, 1 => a21 | _, _ => a22

private def k1925_ofCols (u v w : K1925Vec3) : K1925Mat3 :=
  Matrix.of fun i j => match j.1 with | 0 => u i | 1 => v i | _ => w i

private lemma k1925_ofCols_0 (u v w : K1925Vec3) (i : Fin 3) : k1925_ofCols u v w i 0 = u i := rfl
private lemma k1925_ofCols_1 (u v w : K1925Vec3) (i : Fin 3) : k1925_ofCols u v w i 1 = v i := rfl
private lemma k1925_ofCols_2 (u v w : K1925Vec3) (i : Fin 3) : k1925_ofCols u v w i 2 = w i := rfl

private def k1925_isSU33 (A : K1925Mat3) : Prop :=
  A.conjTranspose * A = 1 ∧ A.det = 1

private lemma k1925_mul_conjTranspose_eq_one {A : K1925Mat3} (hA : k1925_isSU33 A) :
    A * A.conjTranspose = 1 := by
  have h1 : A * A.adjugate = 1 := by rw [Matrix.mul_adjugate, hA.2, one_smul]
  have h2 : A.conjTranspose = A.adjugate := by
    calc A.conjTranspose = A.conjTranspose * (A * A.adjugate) := by rw [h1, Matrix.mul_one]
      _ = (A.conjTranspose * A) * A.adjugate := by rw [Matrix.mul_assoc]
      _ = A.adjugate := by rw [hA.1, Matrix.one_mul]
  rw [h2, h1]

private def k1925_isSU33_9 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : K1925F9) : Bool :=
  decide (star a00 * a00 + star a10 * a10 + star a20 * a20 = 1) &&
  decide (star a01 * a01 + star a11 * a11 + star a21 * a21 = 1) &&
  decide (star a02 * a02 + star a12 * a12 + star a22 * a22 = 1) &&
  decide (star a00 * a01 + star a10 * a11 + star a20 * a21 = 0) &&
  decide (star a00 * a02 + star a10 * a12 + star a20 * a22 = 0) &&
  decide (star a01 * a02 + star a11 * a12 + star a21 * a22 = 0) &&
  decide (a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 + a01 * a12 * a20 +
    a02 * a10 * a21 - a02 * a11 * a20 = 1)

private def k1925_isSU33Bool (A : K1925Mat3) : Bool :=
  k1925_isSU33_9 (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)

private lemma k1925_isSU33_iff_bool (A : K1925Mat3) :
    k1925_isSU33 A ↔ k1925_isSU33Bool A = true := by
  simp only [k1925_isSU33, k1925_isSU33Bool, k1925_isSU33_9, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, hd⟩
    have entry := fun i j => congrFun (congrFun hu i) j
    have h00 := entry 0 0; have h11 := entry 1 1; have h22 := entry 2 2
    have h01 := entry 0 1; have h02 := entry 0 2; have h12 := entry 1 2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq] at h00 h11 h22
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at h01
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2)] at h02
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2)] at h12
    simp only [Matrix.det_fin_three] at hd
    exact ⟨⟨⟨⟨⟨⟨h00, h11⟩, h22⟩, h01⟩, h02⟩, h12⟩, by linear_combination hd⟩
  · rintro ⟨⟨⟨⟨⟨⟨h00, h11⟩, h22⟩, h01⟩, h02⟩, h12⟩, hd⟩
    have hsym : ∀ a b c d e f : K1925F9,
        star a * d + star b * e + star c * f = 0 →
        star d * a + star e * b + star f * c = 0 := by
      intro a b c d e f h
      have hst := congrArg star h
      simp only [star_add, star_mul, star_star, star_zero] at hst
      linear_combination hst
    refine ⟨?_, ?_⟩
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
      · rw [Matrix.one_apply_eq]; exact h00
      · rw [Matrix.one_apply_ne (by decide)]; exact h01
      · rw [Matrix.one_apply_ne (by decide)]; exact h02
      · rw [Matrix.one_apply_ne (by decide)]; exact hsym _ _ _ _ _ _ h01
      · rw [Matrix.one_apply_eq]; exact h11
      · rw [Matrix.one_apply_ne (by decide)]; exact h12
      · rw [Matrix.one_apply_ne (by decide)]; exact hsym _ _ _ _ _ _ h02
      · rw [Matrix.one_apply_ne (by decide)]; exact hsym _ _ _ _ _ _ h12
      · rw [Matrix.one_apply_eq]; exact h22
    · simp only [Matrix.det_fin_three]; linear_combination hd

private abbrev K1925SU33 := { A : K1925Mat3 // k1925_isSU33 A }

private instance k1925_groupSU33 : Group K1925SU33 where
  mul A B := ⟨A.1 * B.1, by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.1.conjTranspose,
        A.2.1, Matrix.one_mul, B.2.1]
    · rw [Matrix.det_mul, A.2.2, B.2.2, mul_one]⟩
  one := ⟨1, by simp [k1925_isSU33]⟩
  inv A := ⟨A.1.conjTranspose, by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_conjTranspose]
      exact k1925_mul_conjTranspose_eq_one A.2
    · rw [Matrix.det_conjTranspose, A.2.2, star_one]⟩
  mul_assoc A B C := Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1)
  one_mul A := Subtype.ext (Matrix.one_mul A.1)
  mul_one A := Subtype.ext (Matrix.mul_one A.1)
  inv_mul_cancel A := Subtype.ext A.2.1

private lemma k1925_su33_mul_val (A B : K1925SU33) : (A * B).1 = A.1 * B.1 := rfl
private lemma k1925_su33_one_val : (1 : K1925SU33).1 = 1 := rfl

private lemma k1925_su33_pow_val (A : K1925SU33) (n : ℕ) : (A ^ n).1 = A.1 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, k1925_su33_mul_val, ih]

private def k1925_hdot3 (u v : K1925Vec3) : K1925F9 :=
  star (u 0) * v 0 + star (u 1) * v 1 + star (u 2) * v 2

private lemma k1925_hdot3_conj_symm (u v : K1925Vec3) :
    k1925_hdot3 v u = star (k1925_hdot3 u v) := by
  simp only [k1925_hdot3, star_add, star_mul, star_star]

private def k1925_hcross (u v : K1925Vec3) : K1925Vec3 :=
  k1925_v3
    (star (u 1 * v 2 - u 2 * v 1))
    (star (u 2 * v 0 - u 0 * v 2))
    (star (u 0 * v 1 - u 1 * v 0))

private lemma k1925_hdot3_u_hcross (u v : K1925Vec3) : k1925_hdot3 u (k1925_hcross u v) = 0 := by
  simp only [k1925_hdot3, k1925_hcross, k1925_v3_0, k1925_v3_1, k1925_v3_2,
    star_sub, star_mul]; ring

private lemma k1925_hdot3_v_hcross (u v : K1925Vec3) : k1925_hdot3 v (k1925_hcross u v) = 0 := by
  simp only [k1925_hdot3, k1925_hcross, k1925_v3_0, k1925_v3_1, k1925_v3_2,
    star_sub, star_mul]; ring

private lemma k1925_hdot3_hcross_self (u v : K1925Vec3) :
    k1925_hdot3 (k1925_hcross u v) (k1925_hcross u v) =
      k1925_hdot3 u u * k1925_hdot3 v v - k1925_hdot3 u v * star (k1925_hdot3 u v) := by
  simp only [k1925_hdot3, k1925_hcross, k1925_v3_0, k1925_v3_1, k1925_v3_2,
    star_sub, star_add, star_mul, star_star]; ring

private lemma k1925_det_ofCols_hcross (u v : K1925Vec3) :
    (k1925_ofCols u v (k1925_hcross u v)).det =
      k1925_hdot3 (k1925_hcross u v) (k1925_hcross u v) := by
  simp only [Matrix.det_fin_three, k1925_ofCols_0, k1925_ofCols_1, k1925_ofCols_2,
    k1925_hdot3, k1925_hcross, k1925_v3_0, k1925_v3_1, k1925_v3_2,
    star_sub, star_mul, star_star]; ring

private lemma k1925_isSU33_ofCols_hcross {u v : K1925Vec3}
    (hu : k1925_hdot3 u u = 1) (hv : k1925_hdot3 v v = 1) (huv : k1925_hdot3 u v = 0) :
    k1925_isSU33 (k1925_ofCols u v (k1925_hcross u v)) := by
  set w := k1925_hcross u v
  have hwu : k1925_hdot3 u w = 0 := k1925_hdot3_u_hcross u v
  have hwv : k1925_hdot3 v w = 0 := k1925_hdot3_v_hcross u v
  have hww : k1925_hdot3 w w = 1 := by
    rw [k1925_hdot3_hcross_self, hu, hv, huv, zero_mul, sub_zero, one_mul]
  have hvu : k1925_hdot3 v u = 0 := by rw [k1925_hdot3_conj_symm, huv, star_zero]
  have huw' : k1925_hdot3 w u = 0 := by rw [k1925_hdot3_conj_symm, hwu, star_zero]
  have hvw' : k1925_hdot3 w v = 0 := by rw [k1925_hdot3_conj_symm, hwv, star_zero]
  refine ⟨?_, ?_⟩
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        k1925_ofCols_0, k1925_ofCols_1, k1925_ofCols_2]
    · rw [Matrix.one_apply_eq]; exact hu
    · rw [Matrix.one_apply_ne (by decide)]; exact huv
    · rw [Matrix.one_apply_ne (by decide)]; exact hwu
    · rw [Matrix.one_apply_ne (by decide)]; exact hvu
    · rw [Matrix.one_apply_eq]; exact hv
    · rw [Matrix.one_apply_ne (by decide)]; exact hwv
    · rw [Matrix.one_apply_ne (by decide)]; exact huw'
    · rw [Matrix.one_apply_ne (by decide)]; exact hvw'
    · rw [Matrix.one_apply_eq]; exact hww
  · rw [k1925_det_ofCols_hcross, hww]

private abbrev K1925UnitVec3 := { v : K1925Vec3 // k1925_hdot3 v v = 1 }
private abbrev K1925OrthUnit (u : K1925UnitVec3) :=
  { v : K1925Vec3 // k1925_hdot3 v v = 1 ∧ k1925_hdot3 u.1 v = 0 }

private def k1925_colOf (A : K1925Mat3) (j : Fin 3) : K1925Vec3 := fun i => A i j

private lemma k1925_hdot3_cols {A : K1925Mat3} (hA : k1925_isSU33 A) (j k : Fin 3) :
    k1925_hdot3 (k1925_colOf A j) (k1925_colOf A k) = if j = k then 1 else 0 := by
  have h := congrFun (congrFun hA.1 j) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
    Matrix.one_apply] at h
  exact h

private def k1925_su33Equiv : K1925SU33 ≃ Σ u : K1925UnitVec3, K1925OrthUnit u where
  toFun A :=
    ⟨⟨k1925_colOf A.1 0, by simpa using k1925_hdot3_cols A.2 0 0⟩,
     ⟨k1925_colOf A.1 1, by simpa using k1925_hdot3_cols A.2 1 1,
                         by simpa using k1925_hdot3_cols A.2 0 1⟩⟩
  invFun p := ⟨k1925_ofCols p.1.1 p.2.1 (k1925_hcross p.1.1 p.2.1),
    k1925_isSU33_ofCols_hcross p.1.2 p.2.2.1 p.2.2.2⟩
  right_inv p := by rcases p with ⟨⟨u, hu⟩, ⟨v, hv, huv⟩⟩; rfl
  left_inv A := by
    apply Subtype.ext
    set u := k1925_colOf A.1 0; set v := k1925_colOf A.1 1
    set c := k1925_colOf A.1 2; set w := k1925_hcross u v
    have hu : k1925_hdot3 u u = 1 := by simpa using k1925_hdot3_cols A.2 0 0
    have hv : k1925_hdot3 v v = 1 := by simpa using k1925_hdot3_cols A.2 1 1
    have huv : k1925_hdot3 u v = 0 := by simpa using k1925_hdot3_cols A.2 0 1
    have huc : k1925_hdot3 u c = 0 := by simpa using k1925_hdot3_cols A.2 0 2
    have hvc : k1925_hdot3 v c = 0 := by simpa using k1925_hdot3_cols A.2 1 2
    have hvu : k1925_hdot3 v u = 0 := by rw [k1925_hdot3_conj_symm, huv, star_zero]
    have hwu : k1925_hdot3 w u = 0 := by
      rw [k1925_hdot3_conj_symm, k1925_hdot3_u_hcross, star_zero]
    have hwv : k1925_hdot3 w v = 0 := by
      rw [k1925_hdot3_conj_symm, k1925_hdot3_v_hcross, star_zero]
    have hM : k1925_isSU33 (k1925_ofCols u v w) := k1925_isSU33_ofCols_hcross hu hv huv
    set M := k1925_ofCols u v w
    set B := M.conjTranspose * A.1
    have hB : B = Matrix.diagonal (k1925_v3 1 1 (k1925_hdot3 w c)) := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp only [B, M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          k1925_ofCols_0, k1925_ofCols_1, k1925_ofCols_2]
      · simp only [Matrix.diagonal_apply, ↓reduceIte, k1925_v3_0]; exact hu
      · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact huv
      · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact huc
      · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact hvu
      · simp only [Matrix.diagonal_apply, ↓reduceIte, k1925_v3_1]; exact hv
      · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact hvc
      · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact hwu
      · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact hwv
      · simp only [Matrix.diagonal_apply, ↓reduceIte, k1925_v3_2]; rfl
    have hdetB : B.det = 1 := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose, hM.2, A.2.2, star_one, one_mul]
    rw [hB, Matrix.det_diagonal] at hdetB
    simp only [Fin.prod_univ_three, k1925_v3_0, k1925_v3_1, k1925_v3_2, one_mul] at hdetB
    have hB1 : B = 1 := by
      rw [hB, hdetB]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_apply, Matrix.one_apply, k1925_v3_0, k1925_v3_1, k1925_v3_2]
    have h1 : M * B = A.1 := by
      rw [← Matrix.mul_assoc, k1925_mul_conjTranspose_eq_one hM, Matrix.one_mul]
    rw [hB1, Matrix.mul_one] at h1; exact h1

private lemma k1925_exists_orthUnit (u : K1925UnitVec3) : Nonempty (K1925OrthUnit u) := by
  have h := k1925_unit_norm_cases (u.1 0) (u.1 1) (u.1 2) u.2
  have hα : star (⟨1, 1⟩ : K1925F9) * ⟨1, 1⟩ = ⟨2, 0⟩ := by decide
  have h22 : (⟨2, 0⟩ : K1925F9) * (1 + 1) = 1 := by decide
  rcases h with h0 | h1 | h2 | ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · exact ⟨⟨k1925_v3 1 0 0, by simp [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2],
      by simp [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2, h0]⟩⟩
  · exact ⟨⟨k1925_v3 0 1 0, by simp [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2],
      by simp [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2, h1]⟩⟩
  · exact ⟨⟨k1925_v3 0 0 1, by simp [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2],
      by simp [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2, h2]⟩⟩
  · refine ⟨⟨k1925_v3 (⟨1, 1⟩ * star (u.1 1)) (-(⟨1, 1⟩ * star (u.1 0))) 0, ?_, ?_⟩⟩
    · simp only [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2,
        star_zero, mul_zero, add_zero, star_neg, star_mul, star_star]
      linear_combination (star (u.1 1) * u.1 1 + star (u.1 0) * u.1 0) * hα +
        (⟨2, 0⟩ : K1925F9) * ha + (⟨2, 0⟩ : K1925F9) * hb + h22
    · simp only [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2, mul_zero, add_zero]; ring
  · refine ⟨⟨k1925_v3 (⟨1, 1⟩ * star (u.1 2)) 0 (-(⟨1, 1⟩ * star (u.1 0))), ?_, ?_⟩⟩
    · simp only [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2,
        star_zero, mul_zero, add_zero, star_neg, star_mul, star_star]
      linear_combination (star (u.1 2) * u.1 2 + star (u.1 0) * u.1 0) * hα +
        (⟨2, 0⟩ : K1925F9) * ha + (⟨2, 0⟩ : K1925F9) * hc + h22
    · simp only [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2, mul_zero, add_zero]; ring
  · refine ⟨⟨k1925_v3 0 (⟨1, 1⟩ * star (u.1 2)) (-(⟨1, 1⟩ * star (u.1 1))), ?_, ?_⟩⟩
    · simp only [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2,
        star_zero, mul_zero, zero_add, star_neg, star_mul, star_star]
      linear_combination (star (u.1 2) * u.1 2 + star (u.1 1) * u.1 1) * hα +
        (⟨2, 0⟩ : K1925F9) * hb + (⟨2, 0⟩ : K1925F9) * hc + h22
    · simp only [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2, mul_zero, zero_add]; ring

private lemma k1925_hdot3_mulVec {M : K1925Mat3} (hM : k1925_isSU33 M) (x y : K1925Vec3) :
    k1925_hdot3 (M.mulVec x) (M.mulVec y) = k1925_hdot3 x y := by
  have h1 : k1925_hdot3 (M.mulVec x) (M.mulVec y) =
      dotProduct (star (M.mulVec x)) (M.mulVec y) := by
    simp [k1925_hdot3, dotProduct, Fin.sum_univ_three]
  have h2 : k1925_hdot3 x y = dotProduct (star x) y := by
    simp [k1925_hdot3, dotProduct, Fin.sum_univ_three]
  rw [h1, h2]
  calc
    dotProduct (star (M.mulVec x)) (M.mulVec y)
        = dotProduct (Matrix.vecMul (star x) M.conjTranspose) (M.mulVec y) := by
            congr 1; funext i
            simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
              star_sum, star_mul, mul_comm]
    _ = dotProduct (star x) ((M.conjTranspose * M).mulVec y) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]; simp [Matrix.dotProduct_mulVec]
    _ = dotProduct (star x) y := by rw [hM.1, Matrix.one_mulVec]

private def k1925_e0Unit : K1925UnitVec3 :=
  ⟨k1925_v3 1 0 0, by simp [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2]⟩

private lemma k1925_card_orthUnit_e0 : Fintype.card (K1925OrthUnit k1925_e0Unit) = 24 := by
  let e : K1925OrthUnit k1925_e0Unit ≃
      { p : K1925F9 × K1925F9 // star p.1 * p.1 + star p.2 * p.2 = 1 } :=
    { toFun := fun v => ⟨(v.1 1, v.1 2), by
        have h0 : v.1 0 = 0 := by
          simpa [k1925_e0Unit, k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2] using v.2.2
        simpa [k1925_hdot3, h0] using v.2.1⟩
      invFun := fun p => ⟨k1925_v3 0 p.1.1 p.1.2,
        by simp [k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2, p.2],
        by simp [k1925_e0Unit, k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2]⟩
      left_inv := fun v => by
        apply Subtype.ext; funext i
        have h0 : v.1 0 = 0 := by
          simpa [k1925_e0Unit, k1925_hdot3, k1925_v3_0, k1925_v3_1, k1925_v3_2] using v.2.2
        fin_cases i
        · exact h0.symm
        · rfl
        · rfl
      right_inv := fun p => by rcases p with ⟨⟨a, b⟩, h⟩; rfl }
  rw [Fintype.card_congr e]; decide

private lemma k1925_card_orthUnit (u : K1925UnitVec3) : Fintype.card (K1925OrthUnit u) = 24 := by
  obtain ⟨v0⟩ := k1925_exists_orthUnit u
  set M : K1925Mat3 := k1925_ofCols u.1 v0.1 (k1925_hcross u.1 v0.1)
  have hM : k1925_isSU33 M := k1925_isSU33_ofCols_hcross u.2 v0.2.1 v0.2.2
  have hMinv : k1925_isSU33 M.conjTranspose := (⟨M, hM⟩ : K1925SU33)⁻¹.2
  have hMe0 : M.mulVec k1925_e0Unit.1 = u.1 := by
    funext i
    simp [M, k1925_e0Unit, k1925_ofCols_0, k1925_ofCols_1, k1925_ofCols_2,
      k1925_v3_0, k1925_v3_1, k1925_v3_2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hM'u : M.conjTranspose.mulVec u.1 = k1925_e0Unit.1 := by
    rw [← hMe0, Matrix.mulVec_mulVec, hM.1, Matrix.one_mulVec]
  let e : K1925OrthUnit k1925_e0Unit ≃ K1925OrthUnit u :=
    { toFun := fun v => ⟨M.mulVec v.1, by rw [k1925_hdot3_mulVec hM]; exact v.2.1,
        by rw [← hMe0, k1925_hdot3_mulVec hM]; exact v.2.2⟩
      invFun := fun v => ⟨M.conjTranspose.mulVec v.1,
        by rw [k1925_hdot3_mulVec hMinv]; exact v.2.1,
        by rw [← hM'u, k1925_hdot3_mulVec hMinv]; exact v.2.2⟩
      left_inv := fun v => by
        apply Subtype.ext; dsimp only; rw [Matrix.mulVec_mulVec, hM.1, Matrix.one_mulVec]
      right_inv := fun v => by
        apply Subtype.ext; dsimp only
        rw [Matrix.mulVec_mulVec, k1925_mul_conjTranspose_eq_one hM, Matrix.one_mulVec] }
  rw [← Fintype.card_congr e]; exact k1925_card_orthUnit_e0

private lemma k1925_card_unitVec3 : Fintype.card K1925UnitVec3 = 252 := by
  let P : K1925F9 → K1925F9 → K1925F9 → Bool :=
    fun a b c => decide (star a * a + star b * b + star c * c = 1)
  let e : K1925UnitVec3 ≃ { p : K1925F9 × K1925F9 × K1925F9 // P p.1 p.2.1 p.2.2 = true } :=
    { toFun := fun v => ⟨(v.1 0, v.1 1, v.1 2), decide_eq_true v.2⟩
      invFun := fun p => ⟨k1925_v3 p.1.1 p.1.2.1 p.1.2.2, of_decide_eq_true p.2⟩
      left_inv := fun v => by apply Subtype.ext; funext i; fin_cases i <;> rfl
      right_inv := fun p => by rcases p with ⟨⟨a, b, c⟩, h⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype, ← k1925_countTriples_eq P]
  decide

private lemma k1925_finiteSU33 : Finite K1925SU33 :=
  let _ : Finite (Σ u : K1925UnitVec3, K1925OrthUnit u) := Finite.of_fintype _
  Finite.of_equiv (Σ u : K1925UnitVec3, K1925OrthUnit u) k1925_su33Equiv.symm

private noncomputable instance k1925_fintypeSU33 : Fintype K1925SU33 :=
  @Fintype.ofFinite K1925SU33 k1925_finiteSU33

private lemma k1925_card_SU33 : Fintype.card K1925SU33 = 6048 := by
  rw [Fintype.card_congr k1925_su33Equiv, Fintype.card_sigma]
  simp only [k1925_card_orthUnit, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    k1925_card_unitVec3]

/- ### Part 4: The 14 conjugacy-class representatives and their precomputed squares -/

private def k1925_repMat : Fin 14 → K1925Mat3
  | 0  => 1
  | 1  => Matrix.diagonal (k1925_v3 ⟨2, 0⟩ ⟨2, 0⟩ ⟨1, 0⟩)
  | 2  => k1925_m3 ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩  ⟨0, 0⟩ ⟨1, 1⟩ ⟨1, 1⟩  ⟨0, 0⟩ ⟨2, 1⟩ ⟨1, 2⟩
  | 3  => k1925_m3 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩  ⟨0, 1⟩ ⟨0, 0⟩ ⟨0, 0⟩  ⟨0, 0⟩ ⟨2, 0⟩ ⟨0, 0⟩
  | 4  => Matrix.diagonal (k1925_v3 ⟨0, 2⟩ ⟨0, 2⟩ ⟨2, 0⟩)
  | 5  => Matrix.diagonal (k1925_v3 ⟨0, 1⟩ ⟨0, 1⟩ ⟨2, 0⟩)
  | 6  => k1925_m3 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩  ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩  ⟨0, 1⟩ ⟨0, 0⟩ ⟨0, 0⟩
  | 7  => k1925_m3 ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩  ⟨0, 0⟩ ⟨2, 1⟩ ⟨1, 1⟩  ⟨0, 0⟩ ⟨2, 1⟩ ⟨2, 2⟩
  | 8  => k1925_m3 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩  ⟨1, 1⟩ ⟨1, 1⟩ ⟨0, 0⟩  ⟨1, 1⟩ ⟨2, 2⟩ ⟨0, 0⟩
  | 9  => k1925_m3 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩  ⟨1, 1⟩ ⟨1, 2⟩ ⟨0, 0⟩  ⟨2, 1⟩ ⟨2, 2⟩ ⟨0, 0⟩
  | 10 => k1925_m3 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩  ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 0⟩  ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
  | 11 => k1925_m3 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩  ⟨0, 0⟩ ⟨0, 2⟩ ⟨0, 0⟩  ⟨2, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
  | 12 => k1925_m3 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩  ⟨1, 1⟩ ⟨2, 1⟩ ⟨0, 0⟩  ⟨1, 2⟩ ⟨2, 2⟩ ⟨0, 0⟩
  | 13 => k1925_m3 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩  ⟨1, 1⟩ ⟨2, 2⟩ ⟨0, 0⟩  ⟨2, 2⟩ ⟨2, 2⟩ ⟨0, 0⟩

private def k1925_repSq : Fin 14 → K1925Mat3
  | 0  => 1
  | 1  => 1
  | 2  => k1925_m3 ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩  ⟨0, 0⟩ ⟨1, 2⟩ ⟨2, 2⟩  ⟨0, 0⟩ ⟨1, 2⟩ ⟨1, 1⟩
  | 3  => k1925_m3 ⟨0, 0⟩ ⟨0, 2⟩ ⟨0, 0⟩  ⟨0, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩  ⟨0, 2⟩ ⟨0, 0⟩ ⟨0, 0⟩
  | 4  => Matrix.diagonal (k1925_v3 ⟨2, 0⟩ ⟨2, 0⟩ ⟨1, 0⟩)
  | 5  => Matrix.diagonal (k1925_v3 ⟨2, 0⟩ ⟨2, 0⟩ ⟨1, 0⟩)
  | 6  => k1925_m3 ⟨2, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩  ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩  ⟨0, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩
  | 7  => k1925_m3 ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩  ⟨0, 0⟩ ⟨1, 1⟩ ⟨1, 1⟩  ⟨0, 0⟩ ⟨2, 1⟩ ⟨1, 2⟩
  | 8  => k1925_m3 ⟨2, 1⟩ ⟨1, 2⟩ ⟨0, 0⟩  ⟨0, 2⟩ ⟨0, 2⟩ ⟨2, 1⟩  ⟨0, 1⟩ ⟨0, 1⟩ ⟨2, 1⟩
  | 9  => k1925_m3 ⟨2, 2⟩ ⟨1, 2⟩ ⟨0, 0⟩  ⟨2, 0⟩ ⟨0, 1⟩ ⟨2, 1⟩  ⟨0, 1⟩ ⟨1, 0⟩ ⟨2, 2⟩
  | 10 => k1925_m3 ⟨0, 1⟩ ⟨0, 0⟩ ⟨0, 0⟩  ⟨0, 0⟩ ⟨2, 0⟩ ⟨0, 0⟩  ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩
  | 11 => k1925_m3 ⟨0, 2⟩ ⟨0, 0⟩ ⟨0, 0⟩  ⟨0, 0⟩ ⟨2, 0⟩ ⟨0, 0⟩  ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 2⟩
  | 12 => k1925_m3 ⟨1, 1⟩ ⟨1, 2⟩ ⟨0, 0⟩  ⟨1, 0⟩ ⟨0, 1⟩ ⟨2, 1⟩  ⟨0, 1⟩ ⟨2, 0⟩ ⟨1, 1⟩
  | 13 => k1925_m3 ⟨1, 2⟩ ⟨1, 2⟩ ⟨0, 0⟩  ⟨0, 1⟩ ⟨0, 2⟩ ⟨2, 1⟩  ⟨0, 1⟩ ⟨0, 2⟩ ⟨1, 2⟩

private lemma k1925_repMat_sq (i : Fin 14) :
    k1925_repMat i * k1925_repMat i = k1925_repSq i := by revert i; decide

private lemma k1925_repMat_isSU33 (i : Fin 14) : k1925_isSU33 (k1925_repMat i) :=
  (k1925_isSU33_iff_bool _).mpr ((by decide : ∀ j : Fin 14, k1925_isSU33Bool (k1925_repMat j) = true) i)

private def k1925_rep (i : Fin 14) : K1925SU33 := ⟨k1925_repMat i, k1925_repMat_isSU33 i⟩

private def k1925_repOrd : Fin 14 → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 4 | 5 => 4 | 6 => 4
  | 7 => 6 | 8 => 7 | 9 => 7 | 10 => 8 | 11 => 8 | 12 => 12 | 13 => 12

private def k1925_repCentBound : Fin 14 → ℕ
  | 0 => 6048 | 1 => 96 | 2 => 108 | 3 => 9 | 4 => 96 | 5 => 96 | 6 => 16
  | 7 => 12 | 8 => 7 | 9 => 7 | 10 => 8 | 11 => 8 | 12 => 12 | 13 => 12

private def k1925_repClassSize : Fin 14 → ℕ
  | 0 => 1 | 1 => 63 | 2 => 56 | 3 => 672 | 4 => 63 | 5 => 63 | 6 => 378
  | 7 => 504 | 8 => 864 | 9 => 864 | 10 => 756 | 11 => 756 | 12 => 504 | 13 => 504

private lemma k1925_findOrd_repMat :
    ∀ i : Fin 14, k1925_findOrd (k1925_repMat i) 12 = k1925_repOrd i := by decide

private lemma k1925_orderOf_rep (i : Fin 14) : orderOf (k1925_rep i) = k1925_repOrd i := by
  have h1 : k1925_findOrd (k1925_repMat i) 12 ≠ 0 := by
    rw [k1925_findOrd_repMat]; fin_cases i <;> decide
  have h2 : orderOf (k1925_repMat i) = k1925_repOrd i := by
    rw [k1925_orderOf_eq_findOrd (k1925_repMat i) 12 h1, k1925_findOrd_repMat]
  have h3 : orderOf (k1925_rep i) = orderOf (k1925_repMat i) := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one]; apply Subtype.ext
      rw [k1925_su33_pow_val, k1925_su33_one_val]; exact pow_orderOf_eq_one (k1925_repMat i)
    · rw [orderOf_dvd_iff_pow_eq_one]
      have hp := congrArg Subtype.val (pow_orderOf_eq_one (k1925_rep i))
      rwa [k1925_su33_pow_val, k1925_su33_one_val] at hp
  exact h3.trans h2

private noncomputable def k1925_invKey (g : K1925SU33) : ℕ × K1925F9 × Bool :=
  (orderOf g, Matrix.trace g.1, decide ((g.1 - 1) * (g.1 - 1) = 0))

private def k1925_repKey (i : Fin 14) : ℕ × K1925F9 × Bool :=
  (k1925_repOrd i, Matrix.trace (k1925_repMat i),
    decide ((k1925_repMat i - 1) * (k1925_repMat i - 1) = 0))

private lemma k1925_invKey_rep (i : Fin 14) : k1925_invKey (k1925_rep i) = k1925_repKey i := by
  unfold k1925_invKey k1925_repKey
  rw [k1925_orderOf_rep]
  rfl

private lemma k1925_repKey_injective : Function.Injective k1925_repKey := by
  intro i j h; revert i j h; decide

private lemma k1925_invKey_conj (x g : K1925SU33) :
    k1925_invKey (x * g * x⁻¹) = k1925_invKey g := by
  have hord : orderOf (x * g * x⁻¹) = orderOf g := by
    simpa [MulAut.conj_apply] using
      orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective g
  have htr : Matrix.trace (x * g * x⁻¹).1 = Matrix.trace g.1 := by
    rw [k1925_su33_mul_val, k1925_su33_mul_val, Matrix.trace_mul_cycle,
      ← k1925_su33_mul_val, inv_mul_cancel, k1925_su33_one_val, Matrix.one_mul]
  have hnilp : ((x * g * x⁻¹).1 - 1) * ((x * g * x⁻¹).1 - 1) = 0 ↔
      (g.1 - 1) * (g.1 - 1) = 0 := by
    have hmul : (x * g * x⁻¹).1 - 1 = x.1 * (g.1 - 1) * x⁻¹.1 := by
      have hxx : x.1 * x⁻¹.1 = 1 := by
        rw [← k1925_su33_mul_val, mul_inv_cancel, k1925_su33_one_val]
      rw [k1925_su33_mul_val, k1925_su33_mul_val, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        hxx]
    have hsq : ((x * g * x⁻¹).1 - 1) * ((x * g * x⁻¹).1 - 1) =
        x.1 * ((g.1 - 1) * (g.1 - 1)) * x⁻¹.1 := by
      rw [hmul]
      calc
        x.1 * (g.1 - 1) * x⁻¹.1 * (x.1 * (g.1 - 1) * x⁻¹.1)
            = x.1 * (g.1 - 1) * (x⁻¹.1 * x.1) * (g.1 - 1) * x⁻¹.1 := by
                simp only [Matrix.mul_assoc]
        _ = x.1 * ((g.1 - 1) * (g.1 - 1)) * x⁻¹.1 := by
                rw [← k1925_su33_mul_val, inv_mul_cancel, k1925_su33_one_val, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
    rw [hsq]
    constructor
    · intro h0
      have h1 := congrArg (fun M => x⁻¹.1 * M * x.1) h0
      simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
      calc
        (g.1 - 1) * (g.1 - 1)
            = (x⁻¹.1 * x.1) * ((g.1 - 1) * (g.1 - 1)) * (x⁻¹.1 * x.1) := by
                rw [← k1925_su33_mul_val, inv_mul_cancel, k1925_su33_one_val,
                  Matrix.one_mul, Matrix.mul_one]
        _ = x⁻¹.1 * (x.1 * ((g.1 - 1) * (g.1 - 1)) * x⁻¹.1) * x.1 := by
                simp only [Matrix.mul_assoc]
        _ = 0 := h1
    · intro h0; rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  simp only [k1925_invKey, hord, htr, decide_eq_decide.mpr hnilp]

/- ### Part 5: Centralizer upper bounds for all 14 representatives -/

private abbrev K1925Cent (g : K1925SU33) := { x : K1925SU33 // x * g = g * x }

private lemma k1925_card_cent_diag_le (α β : K1925F9) (hαβ : α ≠ β) (g : K1925SU33)
    (hg : g.1 = Matrix.diagonal (k1925_v3 α α β)) : Fintype.card (K1925Cent g) ≤ 96 := by
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
  have hsub' : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  let S1 := { p : K1925F9 × K1925F9 // star p.1 * p.1 + star p.2 * p.2 = 1 }
  let S2 := { z : K1925F9 // star z * z = 1 }
  have hcard1 : Fintype.card S1 = 24 := by decide
  have hcard2 : Fintype.card S2 = 4 := by decide
  have hzeros : ∀ x : K1925Cent g,
      x.1.1 0 2 = 0 ∧ x.1.1 1 2 = 0 ∧ x.1.1 2 0 = 0 ∧ x.1.1 2 1 = 0 := by
    intro ⟨x, hx⟩
    have hmat : x.1 * Matrix.diagonal (k1925_v3 α α β) =
        Matrix.diagonal (k1925_v3 α α β) * x.1 := by
      simpa [hg, k1925_su33_mul_val] using congrArg Subtype.val hx
    have e02 : (β - α) * x.1 0 2 = 0 := by
      have h := congrFun (congrFun hmat 0) 2
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul,
        k1925_v3_0, k1925_v3_2] at h; linear_combination h
    have e12 : (β - α) * x.1 1 2 = 0 := by
      have h := congrFun (congrFun hmat 1) 2
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul,
        k1925_v3_1, k1925_v3_2] at h; linear_combination h
    have e20 : (α - β) * x.1 2 0 = 0 := by
      have h := congrFun (congrFun hmat 2) 0
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul,
        k1925_v3_0, k1925_v3_2] at h; linear_combination h
    have e21 : (α - β) * x.1 2 1 = 0 := by
      have h := congrFun (congrFun hmat 2) 1
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul,
        k1925_v3_1, k1925_v3_2] at h; linear_combination h
    exact ⟨(k1925_mul_eq_zero e02).resolve_left hsub,
           (k1925_mul_eq_zero e12).resolve_left hsub,
           (k1925_mul_eq_zero e20).resolve_left hsub',
           (k1925_mul_eq_zero e21).resolve_left hsub'⟩
  let f : K1925Cent g → S1 × S2 := fun x =>
    let hz := hzeros x
    (⟨(x.1.1 0 0, x.1.1 1 0), by
        have h := congrFun (congrFun x.1.2.1 0) 0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          Matrix.one_apply_eq, hz.2.2.1, star_zero, mul_zero, add_zero] at h; exact h⟩,
     ⟨x.1.1 2 2, by
        have h := congrFun (congrFun x.1.2.1 2) 2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          Matrix.one_apply_eq, hz.1, hz.2.1, star_zero, mul_zero, zero_add] at h; exact h⟩)
  have hrecon : ∀ x : K1925Cent g,
      x.1.1 0 1 = -(star (x.1.1 1 0) * star (x.1.1 2 2)) ∧
      x.1.1 1 1 = star (x.1.1 0 0) * star (x.1.1 2 2) := by
    intro x
    obtain ⟨h02, h12, h20, h21⟩ := hzeros x
    have h00 : star (x.1.1 0 0) * x.1.1 0 0 + star (x.1.1 1 0) * x.1.1 1 0 = 1 := by
      have h := congrFun (congrFun x.1.2.1 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Matrix.one_apply_eq, h20, star_zero, mul_zero, add_zero] at h; exact h
    have h01 : star (x.1.1 0 0) * x.1.1 0 1 + star (x.1.1 1 0) * x.1.1 1 1 = 0 := by
      have h := congrFun (congrFun x.1.2.1 0) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), h20, h21,
        star_zero, mul_zero, add_zero] at h; exact h
    have h22 : star (x.1.1 2 2) * x.1.1 2 2 = 1 := by
      have h := congrFun (congrFun x.1.2.1 2) 2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Matrix.one_apply_eq, h02, h12, star_zero, mul_zero, zero_add] at h; exact h
    have hdet : (x.1.1 0 0 * x.1.1 1 1 - x.1.1 0 1 * x.1.1 1 0) * x.1.1 2 2 = 1 := by
      have h := x.1.2.2
      simp only [Matrix.det_fin_three, h02, h12, h20, h21] at h; linear_combination h
    have hdet2 : x.1.1 0 0 * x.1.1 1 1 - x.1.1 0 1 * x.1.1 1 0 = star (x.1.1 2 2) := by
      linear_combination star (x.1.1 2 2) * hdet -
        (x.1.1 0 0 * x.1.1 1 1 - x.1.1 0 1 * x.1.1 1 0) * h22
    exact ⟨by linear_combination -x.1.1 0 1 * h00 + x.1.1 0 0 * h01 - star (x.1.1 1 0) * hdet2,
           by linear_combination -x.1.1 1 1 * h00 + x.1.1 1 0 * h01 + star (x.1.1 0 0) * hdet2⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have h00 : x.1.1 0 0 = y.1.1 0 0 := congrArg (fun p => p.1.1.1) hxy
    have h10 : x.1.1 1 0 = y.1.1 1 0 := congrArg (fun p => p.1.1.2) hxy
    have h22 : x.1.1 2 2 = y.1.1 2 2 := congrArg (fun p => p.2.1) hxy
    obtain ⟨hx02, hx12, hx20, hx21⟩ := hzeros x
    obtain ⟨hy02, hy12, hy20, hy21⟩ := hzeros y
    obtain ⟨hx01, hx11⟩ := hrecon x; obtain ⟨hy01, hy11⟩ := hrecon y
    apply Subtype.ext; apply Subtype.ext; refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact h00
    · exact hx01.trans ((by rw [h10, h22] : -(star (x.1.1 1 0) * star (x.1.1 2 2)) =
        -(star (y.1.1 1 0) * star (y.1.1 2 2))).trans hy01.symm)
    · exact hx02.trans hy02.symm
    · exact h10
    · exact hx11.trans ((by rw [h00, h22] : star (x.1.1 0 0) * star (x.1.1 2 2) =
        star (y.1.1 0 0) * star (y.1.1 2 2)).trans hy11.symm)
    · exact hx12.trans hy12.symm
    · exact hx20.trans hy20.symm
    · exact hx21.trans hy21.symm
    · exact h22
  calc Fintype.card (K1925Cent g) ≤ Fintype.card (S1 × S2) := Fintype.card_le_of_injective f hinj
    _ = 96 := by rw [Fintype.card_prod, hcard1, hcard2]

private def k1925_recon3ABool (lam a01 t : K1925F9) : Bool :=
  let a00 := k1925_inv (lam * lam)
  let a02 := ⟨1, 2⟩ * a01
  let a20 := star (-(star a00 * a01 * ⟨1, 2⟩ * k1925_inv lam))
  let a10 := ⟨2, 1⟩ * a20
  let a11 := lam + ⟨2, 1⟩ * t
  let a12 := ⟨0, 2⟩ * t
  let a22 := lam + ⟨1, 2⟩ * t
  k1925_isSU33_9 a00 a01 a02 a10 a11 a12 a20 t a22

private def k1925_recon3A (lam a01 t : K1925F9) : K1925Mat3 :=
  let a00 := k1925_inv (lam * lam)
  let a02 := ⟨1, 2⟩ * a01
  let a20 := star (-(star a00 * a01 * ⟨1, 2⟩ * k1925_inv lam))
  let a10 := ⟨2, 1⟩ * a20
  let a11 := lam + ⟨2, 1⟩ * t
  let a12 := ⟨0, 2⟩ * t
  let a22 := lam + ⟨1, 2⟩ * t
  k1925_m3 a00 a01 a02 a10 a11 a12 a20 t a22

private lemma k1925_count3A : k1925_countTriples k1925_recon3ABool = 108 := by decide

private lemma k1925_card_cent_3A_le : Fintype.card (K1925Cent (k1925_rep 2)) ≤ 108 := by
  let S := { p : K1925F9 × K1925F9 × K1925F9 // k1925_recon3ABool p.1 p.2.1 p.2.2 = true }
  have hcardS : Fintype.card S = 108 := by
    rw [Fintype.card_subtype, ← k1925_countTriples_eq k1925_recon3ABool, k1925_count3A]
  have hrecon : ∀ x : K1925Cent (k1925_rep 2),
      k1925_recon3A (x.1.1 1 1 + ⟨1, 2⟩ * x.1.1 2 1) (x.1.1 0 1) (x.1.1 2 1) = x.1.1 := by
    intro ⟨x, hx⟩
    set a00 := x.1 0 0; set a01 := x.1 0 1; set a02 := x.1 0 2
    set a10 := x.1 1 0; set a11 := x.1 1 1; set a12 := x.1 1 2
    set a20 := x.1 2 0; set a21 := x.1 2 1; set a22 := x.1 2 2
    set N : K1925Mat3 := k1925_repMat 2 - 1
    have hcomm : x.1 * N = N * x.1 := by
      have h := congrArg Subtype.val hx
      simp only [k1925_su33_mul_val, k1925_rep] at h
      simp only [N, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, h]
    have hN00 : N 0 0 = 0 := by decide
    have hN01 : N 0 1 = 0 := by decide
    have hN02 : N 0 2 = 0 := by decide
    have hN10 : N 1 0 = 0 := by decide
    have hN11 : N 1 1 = ⟨0, 1⟩ := by decide
    have hN12 : N 1 2 = ⟨1, 1⟩ := by decide
    have hN20 : N 2 0 = 0 := by decide
    have hN21 : N 2 1 = ⟨2, 1⟩ := by decide
    have hN22 : N 2 2 = ⟨0, 2⟩ := by decide
    have h01c : a01 * ⟨0, 1⟩ + a02 * ⟨2, 1⟩ = 0 := by
      have h := congrFun (congrFun hcomm 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_three,
        hN00, hN01, hN02, hN10, hN11, hN12, hN20, hN21, hN22,
        zero_mul, mul_zero, zero_add, add_zero] at h
      exact h
    have ha02 : a02 = ⟨1, 2⟩ * a01 := by
      have h1 : (⟨2, 1⟩ : K1925F9) * ⟨1, 1⟩ = 1 := by decide
      have h2 : (⟨0, 1⟩ : K1925F9) * ⟨1, 1⟩ = -⟨1, 2⟩ := by decide
      linear_combination ⟨1, 1⟩ * h01c - a02 * h1 - a01 * h2
    have h10c : ⟨0, 1⟩ * a10 + ⟨1, 1⟩ * a20 = 0 := by
      have h := congrFun (congrFun hcomm 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three,
        hN00, hN01, hN02, hN10, hN11, hN12, hN20, hN21, hN22,
        zero_mul, mul_zero, zero_add, add_zero] at h
      exact h.symm
    have ha10 : a10 = ⟨2, 1⟩ * a20 := by
      have h1 : (⟨0, 1⟩ : K1925F9) * ⟨0, 2⟩ = 1 := by decide
      have h2 : (⟨1, 1⟩ : K1925F9) * ⟨0, 2⟩ = -⟨2, 1⟩ := by decide
      linear_combination ⟨0, 2⟩ * h10c - a10 * h1 - a20 * h2
    have h11c : a12 * ⟨2, 1⟩ = ⟨1, 1⟩ * a21 := by
      have h := congrFun (congrFun hcomm 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_three,
        hN00, hN01, hN02, hN10, hN11, hN12, hN20, hN21, hN22,
        zero_mul, mul_zero, zero_add, add_zero] at h
      linear_combination h
    have ha12 : a12 = ⟨0, 2⟩ * a21 := by
      have h1 : (⟨2, 1⟩ : K1925F9) * ⟨1, 1⟩ = 1 := by decide
      have h2 : (⟨1, 1⟩ : K1925F9) * ⟨1, 1⟩ = ⟨0, 2⟩ := by decide
      linear_combination ⟨1, 1⟩ * h11c - a12 * h1 + a21 * h2
    have h21c : a21 * ⟨0, 1⟩ + a22 * ⟨2, 1⟩ = ⟨2, 1⟩ * a11 + ⟨0, 2⟩ * a21 := by
      have h := congrFun (congrFun hcomm 2) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_three,
        hN00, hN01, hN02, hN10, hN11, hN12, hN20, hN21, hN22,
        zero_mul, mul_zero, zero_add, add_zero] at h
      exact h
    set lam := a11 + ⟨1, 2⟩ * a21 with hlam
    have hsum12 : (⟨1, 2⟩ : K1925F9) + ⟨2, 1⟩ = 0 := by decide
    have ha11 : a11 = lam + ⟨2, 1⟩ * a21 := by
      linear_combination -hlam - a21 * hsum12
    have ha22 : a22 = lam + ⟨1, 2⟩ * a21 := by
      have h1 : (⟨2, 1⟩ : K1925F9) * ⟨1, 1⟩ = 1 := by decide
      have h2 : ((⟨0, 2⟩ : K1925F9) - ⟨0, 1⟩) * ⟨1, 1⟩ = ⟨2, 1⟩ := by decide
      have h3 : (⟨2, 1⟩ : K1925F9) + ⟨2, 1⟩ = ⟨1, 2⟩ := by decide
      linear_combination ⟨1, 1⟩ * h21c - (a22 - a11) * h1 + a21 * h2 + ha11 + a21 * h3
    have hdet : a00 * (lam * lam) = 1 := by
      have hd := x.2.2; simp only [Matrix.det_fin_three] at hd
      have hprod : (⟨2, 1⟩ : K1925F9) * ⟨1, 2⟩ = ⟨0, 2⟩ := by decide
      change a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 + a01 * a12 * a20 +
          a02 * a10 * a21 - a02 * a11 * a20 = 1 at hd
      rw [ha02, ha10, ha11, ha12, ha22] at hd
      linear_combination hd - (a00 * lam * a21 - a01 * a20 * lam) * hsum12 -
        (a00 * a21 * a21 - a01 * a20 * a21) * hprod
    have hlam_ne : lam ≠ 0 := by
      intro hl; rw [hl, mul_zero, mul_zero] at hdet
      exact (by decide : (0 : K1925F9) ≠ 1) hdet
    have hlam2_ne : lam * lam ≠ 0 := fun h0 => (k1925_mul_eq_zero h0).elim hlam_ne hlam_ne
    have ha00 : a00 = k1925_inv (lam * lam) := by
      calc a00 = a00 * ((lam * lam) * k1925_inv (lam * lam)) := by
                rw [k1925_mul_inv_cancel _ hlam2_ne, mul_one]
        _ = (a00 * (lam * lam)) * k1925_inv (lam * lam) := by ring
        _ = k1925_inv (lam * lam) := by rw [hdet, one_mul]
    have horth : star a00 * a01 + star a20 * (⟨2, 2⟩ * lam) = 0 := by
      have h := congrFun (congrFun x.2.1 0) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at h
      change star a00 * a01 + star a10 * a11 + star a20 * a21 = 0 at h
      rw [ha10, ha11, star_mul] at h
      have hst : star (⟨2, 1⟩ : K1925F9) = ⟨2, 2⟩ := by decide
      have hm : (⟨2, 2⟩ : K1925F9) * ⟨2, 1⟩ + 1 = 0 := by decide
      rw [hst] at h; linear_combination h - (star a20 * a21) * hm
    have hstar_a20 : star a20 = -(star a00 * a01 * ⟨1, 2⟩ * k1925_inv lam) := by
      have hc : (⟨2, 2⟩ : K1925F9) * ⟨1, 2⟩ = 1 := by decide
      have hl : lam * k1925_inv lam = 1 := k1925_mul_inv_cancel lam hlam_ne
      linear_combination (⟨1, 2⟩ * k1925_inv lam) * horth -
        (star a20 * lam * k1925_inv lam) * hc - star a20 * hl
    have ha20 : a20 = star (-(star a00 * a01 * ⟨1, 2⟩ * k1925_inv lam)) := by
      rw [← hstar_a20, star_star]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      dsimp only [k1925_recon3A, k1925_m3, Matrix.of_apply]
    · exact ha00.symm
    · rfl
    · exact ha02.symm
    · change ⟨2, 1⟩ * star (-(star (k1925_inv (lam * lam)) * a01 * ⟨1, 2⟩ * k1925_inv lam)) = a10
      rw [← ha00, ← ha20, ← ha10]
    · exact ha11.symm
    · exact ha12.symm
    · change star (-(star (k1925_inv (lam * lam)) * a01 * ⟨1, 2⟩ * k1925_inv lam)) = a20
      rw [← ha00, ← ha20]
    · rfl
    · exact ha22.symm
  let f : K1925Cent (k1925_rep 2) → S := fun x =>
    ⟨(x.1.1 1 1 + ⟨1, 2⟩ * x.1.1 2 1, x.1.1 0 1, x.1.1 2 1), by
      have h := (k1925_isSU33_iff_bool x.1.1).mp x.1.2
      rw [← hrecon x] at h
      exact h⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hp := congrArg Subtype.val hxy
    dsimp only [f] at hp
    have h0 := congrArg Prod.fst hp
    have h1 := congrArg (fun p => p.2.1) hp
    have h2 := congrArg (fun p => p.2.2) hp
    dsimp only at h0 h1 h2
    apply Subtype.ext; apply Subtype.ext
    rw [← hrecon x, ← hrecon y, h0, h1, h2]
  calc Fintype.card (K1925Cent (k1925_rep 2)) ≤ Fintype.card S := Fintype.card_le_of_injective f hinj
    _ = 108 := hcardS

private def k1925_polyCheck (g1 g2 : K1925Mat3) (a b c : K1925F9) : Bool :=
  k1925_isSU33_9
    (a + b * g1 0 0 + c * g2 0 0) (b * g1 0 1 + c * g2 0 1) (b * g1 0 2 + c * g2 0 2)
    (b * g1 1 0 + c * g2 1 0) (a + b * g1 1 1 + c * g2 1 1) (b * g1 1 2 + c * g2 1 2)
    (b * g1 2 0 + c * g2 2 0) (b * g1 2 1 + c * g2 2 1) (a + b * g1 2 2 + c * g2 2 2)

private lemma k1925_polyCheck_of_isSU33 (g1 g2 : K1925Mat3) (a b c : K1925F9)
    (h : k1925_isSU33 (a • (1 : K1925Mat3) + b • g1 + c • g2)) :
    k1925_polyCheck g1 g2 a b c = true := by
  have hb := (k1925_isSU33_iff_bool _).mp h
  simpa [k1925_isSU33Bool, k1925_polyCheck, Matrix.one_apply] using hb

private lemma k1925_card_cent_cyclic_le (g : K1925SU33) (g2 : K1925Mat3) (hg2 : g.1 * g.1 = g2)
    (v : K1925Vec3) (hdet : (k1925_ofCols v (g.1.mulVec v) (g2.mulVec v)).det ≠ 0) :
    Fintype.card (K1925Cent g) ≤ k1925_countTriples (k1925_polyCheck g.1 g2) := by
  set P := k1925_ofCols v (g.1.mulVec v) (g2.mulVec v)
  set Pinv := k1925_inv P.det • P.adjugate
  have hPPinv : P * Pinv = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, k1925_inv_mul_cancel _ hdet, one_smul]
  let S := Finset.univ.filter fun p : K1925F9 × K1925F9 × K1925F9 =>
    k1925_polyCheck g.1 g2 p.1 p.2.1 p.2.2 = true
  have hpoly : ∀ x : K1925Cent g,
      (Pinv.mulVec (x.1.1.mulVec v)) 0 • (1 : K1925Mat3) +
        (Pinv.mulVec (x.1.1.mulVec v)) 1 • g.1 +
        (Pinv.mulVec (x.1.1.mulVec v)) 2 • g2 = x.1.1 := by
    intro ⟨x, hx⟩
    set c := Pinv.mulVec (x.1.mulVec v)
    set Q := c 0 • (1 : K1925Mat3) + c 1 • g.1 + c 2 • g2
    have hcomm_x : x.1 * g.1 = g.1 * x.1 := by
      simpa [k1925_su33_mul_val] using congrArg Subtype.val hx
    have hcomm_Q : Q * g.1 = g.1 * Q := by
      simp only [Q, ← hg2, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    have hQv : Q.mulVec v = x.1.mulVec v := by
      have hPc : P.mulVec c = c 0 • v + c 1 • (g.1.mulVec v) + c 2 • (g2.mulVec v) := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, P,
          k1925_ofCols_0, k1925_ofCols_1, k1925_ofCols_2,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      calc Q.mulVec v = c 0 • v + c 1 • (g.1.mulVec v) + c 2 • (g2.mulVec v) := by
              simp only [Q, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = P.mulVec c := hPc.symm
        _ = (P * Pinv).mulVec (x.1.mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = x.1.mulVec v := by rw [hPPinv, Matrix.one_mulVec]
    have hQgv : Q.mulVec (g.1.mulVec v) = x.1.mulVec (g.1.mulVec v) := by
      rw [Matrix.mulVec_mulVec, hcomm_Q, ← Matrix.mulVec_mulVec, hQv,
        Matrix.mulVec_mulVec, ← hcomm_x, ← Matrix.mulVec_mulVec]
    have hQg2v : Q.mulVec (g2.mulVec v) = x.1.mulVec (g2.mulVec v) := by
      rw [← hg2]
      calc Q.mulVec ((g.1 * g.1).mulVec v)
          = Q.mulVec (g.1.mulVec (g.1.mulVec v)) := by rw [← Matrix.mulVec_mulVec]
        _ = (Q * g.1).mulVec (g.1.mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = (g.1 * Q).mulVec (g.1.mulVec v) := by rw [hcomm_Q]
        _ = g.1.mulVec (Q.mulVec (g.1.mulVec v)) := by rw [← Matrix.mulVec_mulVec]
        _ = g.1.mulVec (x.1.mulVec (g.1.mulVec v)) := by rw [hQgv]
        _ = (g.1 * x.1).mulVec (g.1.mulVec v) := by rw [Matrix.mulVec_mulVec]
        _ = (x.1 * g.1).mulVec (g.1.mulVec v) := by rw [← hcomm_x]
        _ = x.1.mulVec ((g.1 * g.1).mulVec v) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hQP : Q * P = x.1 * P := by
      refine Matrix.ext fun i j => ?_
      fin_cases j
      · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, k1925_ofCols_0] using
          congrFun hQv i
      · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, k1925_ofCols_1] using
          congrFun hQgv i
      · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, k1925_ofCols_2] using
          congrFun hQg2v i
    calc Q = Q * (P * Pinv) := by rw [hPPinv, Matrix.mul_one]
      _ = (Q * P) * Pinv := by rw [Matrix.mul_assoc]
      _ = (x.1 * P) * Pinv := by rw [hQP]
      _ = x.1 * (P * Pinv) := by rw [Matrix.mul_assoc]
      _ = x.1 := by rw [hPPinv, Matrix.mul_one]
  let f : K1925Cent g → S := fun x =>
    let c := Pinv.mulVec (x.1.1.mulVec v)
    ⟨(c 0, c 1, c 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      k1925_polyCheck_of_isSU33 g.1 g2 (c 0) (c 1) (c 2) (by rw [hpoly x]; exact x.1.2)⟩⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hp := congrArg Subtype.val hxy
    dsimp only [f] at hp
    have h0 := congrArg Prod.fst hp; have h1 := congrArg (fun p => p.2.1) hp
    have h2 := congrArg (fun p => p.2.2) hp
    dsimp only at h0 h1 h2
    apply Subtype.ext; apply Subtype.ext; rw [← hpoly x, ← hpoly y, h0, h1, h2]
  calc Fintype.card (K1925Cent g) ≤ Fintype.card S := Fintype.card_le_of_injective f hinj
    _ = S.card := Fintype.card_coe S
    _ = k1925_countTriples (k1925_polyCheck g.1 g2) :=
          (k1925_countTriples_eq (k1925_polyCheck g.1 g2)).symm

private lemma k1925_det_ne_zero_of_fast (A : K1925Mat3)
    (h : A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 ≠ 0) :
    A.det ≠ 0 := by
  rw [Matrix.det_fin_three]; intro hd; apply h; linear_combination hd

private lemma k1925_cp3 : k1925_countTriples (k1925_polyCheck (k1925_repMat 3) (k1925_repSq 3)) = 9 := by decide
private lemma k1925_cp6 : k1925_countTriples (k1925_polyCheck (k1925_repMat 6) (k1925_repSq 6)) = 16 := by decide
private lemma k1925_cp7 : k1925_countTriples (k1925_polyCheck (k1925_repMat 7) (k1925_repSq 7)) = 12 := by decide
private lemma k1925_cp8 : k1925_countTriples (k1925_polyCheck (k1925_repMat 8) (k1925_repSq 8)) = 7 := by decide
private lemma k1925_cp9 : k1925_countTriples (k1925_polyCheck (k1925_repMat 9) (k1925_repSq 9)) = 7 := by decide
private lemma k1925_cp10 : k1925_countTriples (k1925_polyCheck (k1925_repMat 10) (k1925_repSq 10)) = 8 := by decide
private lemma k1925_cp11 : k1925_countTriples (k1925_polyCheck (k1925_repMat 11) (k1925_repSq 11)) = 8 := by decide
private lemma k1925_cp12 : k1925_countTriples (k1925_polyCheck (k1925_repMat 12) (k1925_repSq 12)) = 12 := by decide
private lemma k1925_cp13 : k1925_countTriples (k1925_polyCheck (k1925_repMat 13) (k1925_repSq 13)) = 12 := by decide

private lemma k1925_card_cent_le (i : Fin 14) :
    Fintype.card (K1925Cent (k1925_rep i)) ≤ k1925_repCentBound i := by
  fin_cases i
  · calc Fintype.card (K1925Cent (k1925_rep 0)) ≤ Fintype.card K1925SU33 :=
          Fintype.card_subtype_le _
      _ = 6048 := k1925_card_SU33
  · exact k1925_card_cent_diag_le ⟨2, 0⟩ ⟨1, 0⟩ (by decide) (k1925_rep 1) rfl
  · exact k1925_card_cent_3A_le
  · exact (k1925_card_cent_cyclic_le (k1925_rep 3) (k1925_repSq 3) (k1925_repMat_sq 3)
      (k1925_v3 ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩) (k1925_det_ne_zero_of_fast _ (by decide))).trans
      (le_of_eq k1925_cp3)
  · exact k1925_card_cent_diag_le ⟨0, 2⟩ ⟨2, 0⟩ (by decide) (k1925_rep 4) rfl
  · exact k1925_card_cent_diag_le ⟨0, 1⟩ ⟨2, 0⟩ (by decide) (k1925_rep 5) rfl
  · exact (k1925_card_cent_cyclic_le (k1925_rep 6) (k1925_repSq 6) (k1925_repMat_sq 6)
      (k1925_v3 ⟨1, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩) (k1925_det_ne_zero_of_fast _ (by decide))).trans
      (le_of_eq k1925_cp6)
  · exact (k1925_card_cent_cyclic_le (k1925_rep 7) (k1925_repSq 7) (k1925_repMat_sq 7)
      (k1925_v3 ⟨1, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩) (k1925_det_ne_zero_of_fast _ (by decide))).trans
      (le_of_eq k1925_cp7)
  · exact (k1925_card_cent_cyclic_le (k1925_rep 8) (k1925_repSq 8) (k1925_repMat_sq 8)
      (k1925_v3 ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩) (k1925_det_ne_zero_of_fast _ (by decide))).trans
      (le_of_eq k1925_cp8)
  · exact (k1925_card_cent_cyclic_le (k1925_rep 9) (k1925_repSq 9) (k1925_repMat_sq 9)
      (k1925_v3 ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩) (k1925_det_ne_zero_of_fast _ (by decide))).trans
      (le_of_eq k1925_cp9)
  · exact (k1925_card_cent_cyclic_le (k1925_rep 10) (k1925_repSq 10) (k1925_repMat_sq 10)
      (k1925_v3 ⟨1, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩) (k1925_det_ne_zero_of_fast _ (by decide))).trans
      (le_of_eq k1925_cp10)
  · exact (k1925_card_cent_cyclic_le (k1925_rep 11) (k1925_repSq 11) (k1925_repMat_sq 11)
      (k1925_v3 ⟨1, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩) (k1925_det_ne_zero_of_fast _ (by decide))).trans
      (le_of_eq k1925_cp11)
  · exact (k1925_card_cent_cyclic_le (k1925_rep 12) (k1925_repSq 12) (k1925_repMat_sq 12)
      (k1925_v3 ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩) (k1925_det_ne_zero_of_fast _ (by decide))).trans
      (le_of_eq k1925_cp12)
  · exact (k1925_card_cent_cyclic_le (k1925_rep 13) (k1925_repSq 13) (k1925_repMat_sq 13)
      (k1925_v3 ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩) (k1925_det_ne_zero_of_fast _ (by decide))).trans
      (le_of_eq k1925_cp13)

/- ### Part 6: Orbit-Stabilizer partition, totient sum `23984`, and simplicity of `K1925SU33` -/

private noncomputable def k1925_classOf (i : Fin 14) : Finset K1925SU33 :=
  Finset.univ.image (fun x : K1925SU33 => x * k1925_rep i * x⁻¹)

private lemma k1925_invKey_of_mem_classOf {i : Fin 14} {y : K1925SU33} (hy : y ∈ k1925_classOf i) :
    k1925_invKey y = k1925_repKey i := by
  rcases Finset.mem_image.mp hy with ⟨x, -, rfl⟩; rw [k1925_invKey_conj, k1925_invKey_rep]

private lemma k1925_classOf_disjoint :
    Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 14)) : Set (Fin 14)) k1925_classOf := by
  intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hyi hyj
  exact hij (k1925_repKey_injective (by
    rw [← k1925_invKey_of_mem_classOf hyi, k1925_invKey_of_mem_classOf hyj]))

private lemma k1925_orbit_stab (i : Fin 14) :
    (k1925_classOf i).card * Fintype.card (K1925Cent (k1925_rep i)) = 6048 := by
  let f : K1925SU33 → K1925SU33 := fun x => x * k1925_rep i * x⁻¹
  have hfib : ∀ y ∈ k1925_classOf i,
      (Finset.univ.filter (fun x => f x = y)).card = Fintype.card (K1925Cent (k1925_rep i)) := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x0, -, rfl⟩
    let e : { x : K1925SU33 // f x = f x0 } ≃ K1925Cent (k1925_rep i) :=
      { toFun := fun x => ⟨x0⁻¹ * x.1, by
          have h := x.2; simp only [f] at h
          have h1 : x.1 * k1925_rep i = x0 * k1925_rep i * x0⁻¹ * x.1 := by
            calc x.1 * k1925_rep i = x.1 * k1925_rep i * x.1⁻¹ * x.1 := by group
              _ = x0 * k1925_rep i * x0⁻¹ * x.1 := by rw [h]
          calc (x0⁻¹ * x.1) * k1925_rep i = x0⁻¹ * (x.1 * k1925_rep i) := by group
            _ = x0⁻¹ * (x0 * k1925_rep i * x0⁻¹ * x.1) := by rw [h1]
            _ = k1925_rep i * (x0⁻¹ * x.1) := by group⟩
        invFun := fun z => ⟨x0 * z.1, by
          simp only [f]
          calc x0 * z.1 * k1925_rep i * (x0 * z.1)⁻¹
              = x0 * (z.1 * k1925_rep i) * z.1⁻¹ * x0⁻¹ := by group
            _ = x0 * (k1925_rep i * z.1) * z.1⁻¹ * x0⁻¹ := by rw [z.2]
            _ = x0 * k1925_rep i * x0⁻¹ := by group⟩
        left_inv := fun x => by apply Subtype.ext; group
        right_inv := fun z => by apply Subtype.ext; group }
    rw [← Fintype.card_subtype, Fintype.card_congr e]
  calc (k1925_classOf i).card * Fintype.card (K1925Cent (k1925_rep i))
        = ∑ y ∈ k1925_classOf i, (Finset.univ.filter (fun x => f x = y)).card := by
            rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    _ = (Finset.univ : Finset K1925SU33).card := by
            symm; exact Finset.card_eq_sum_card_fiberwise (fun x _ =>
              Finset.mem_image_of_mem f (Finset.mem_univ x))
    _ = 6048 := k1925_card_SU33

private lemma k1925_classSize_le (i : Fin 14) : k1925_repClassSize i ≤ (k1925_classOf i).card := by
  have hprod : k1925_repClassSize i * k1925_repCentBound i = 6048 := by revert i; decide
  have hpos : 0 < k1925_repCentBound i := by revert i; decide
  have h1 : (k1925_classOf i).card * Fintype.card (K1925Cent (k1925_rep i)) =
      k1925_repClassSize i * k1925_repCentBound i := by rw [k1925_orbit_stab, hprod]
  have h2 : (k1925_classOf i).card * Fintype.card (K1925Cent (k1925_rep i)) ≤
      (k1925_classOf i).card * k1925_repCentBound i :=
    Nat.mul_le_mul_left _ (k1925_card_cent_le i)
  rw [h1] at h2; exact Nat.le_of_mul_le_mul_right h2 hpos

private lemma k1925_sum_classSize : ∑ i : Fin 14, k1925_repClassSize i = 6048 := by decide

private lemma k1925_card_classOf (i : Fin 14) : (k1925_classOf i).card = k1925_repClassSize i := by
  have hsum_le : ∑ i : Fin 14, (k1925_classOf i).card ≤ 6048 := by
    calc ∑ i : Fin 14, (k1925_classOf i).card
        = (Finset.univ.biUnion k1925_classOf).card :=
            (Finset.card_biUnion k1925_classOf_disjoint).symm
      _ ≤ (Finset.univ : Finset K1925SU33).card := Finset.card_le_univ _
      _ = 6048 := k1925_card_SU33
  have hsum_eq : ∑ i : Fin 14, k1925_repClassSize i = ∑ i : Fin 14, (k1925_classOf i).card :=
    le_antisymm (Finset.sum_le_sum fun j _ => k1925_classSize_le j)
      (by rw [k1925_sum_classSize]; exact hsum_le)
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => k1925_classSize_le j)).mp hsum_eq
    i (Finset.mem_univ i)).symm

private lemma k1925_biUnion_eq_univ :
    Finset.univ.biUnion k1925_classOf = (Finset.univ : Finset K1925SU33) := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_biUnion k1925_classOf_disjoint]
  simp only [k1925_card_classOf, k1925_sum_classSize, Finset.card_univ, k1925_card_SU33, le_refl]

private lemma k1925_sum_totient_SU33 : ∑ g : K1925SU33, φ (orderOf g) = 23984 := by
  have h1 : (∑ g : K1925SU33, φ (orderOf g)) =
      ∑ g ∈ Finset.univ.biUnion k1925_classOf, φ (orderOf g) := by rw [k1925_biUnion_eq_univ]
  rw [h1, Finset.sum_biUnion k1925_classOf_disjoint]
  have hterm : ∀ i : Fin 14,
      ∑ g ∈ k1925_classOf i, φ (orderOf g) = k1925_repClassSize i * φ (k1925_repOrd i) := by
    intro i
    have hconst : ∀ g ∈ k1925_classOf i, φ (orderOf g) = φ (k1925_repOrd i) := by
      intro g hg
      have hk := congrArg Prod.fst (k1925_invKey_of_mem_classOf hg)
      dsimp [k1925_invKey, k1925_repKey] at hk; rw [hk]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, k1925_card_classOf]
  simp only [hterm]; decide

private def k1925_grpSum (a : Fin 4) (b c d : Fin 2) (e : Fin 4) (f g : Fin 3) : ℕ :=
  1 + 63 * a.1 + 56 * b.1 + 672 * c.1 + 378 * d.1 + 504 * e.1 + 756 * f.1 + 864 * g.1

private lemma k1925_grpSum_dvd_cases :
    ∀ (a : Fin 4) (b c d : Fin 2) (e : Fin 4) (f g : Fin 3),
      6048 % k1925_grpSum a b c d e f g = 0 →
        k1925_grpSum a b c d e f g = 1 ∨
        k1925_grpSum a b c d e f g = 3024 ∨
        k1925_grpSum a b c d e f g = 6048 := by
  decide

private lemma k1925_sum_fin14 (f : Fin 14 → ℕ) :
    ∑ i : Fin 14, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
      f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  have h : ∑ i : Fin 14, f i =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 +
        (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + f 13)))))))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  rw [h]; ring

private lemma k1925_invKey_rep_sq_eq (k j : Fin 14)
    (h : (k1925_findOrd (k1925_repSq k) 12,
          Matrix.trace (k1925_repSq k),
          decide ((k1925_repSq k - 1) * (k1925_repSq k - 1) = 0)) = k1925_repKey j)
    (hord : k1925_findOrd (k1925_repSq k) 12 ≠ 0) :
    k1925_invKey (k1925_rep k * k1925_rep k) = k1925_repKey j := by
  have hsq : (k1925_rep k * k1925_rep k).1 = k1925_repSq k := k1925_repMat_sq k
  have h1 : orderOf (k1925_rep k * k1925_rep k) = k1925_findOrd (k1925_repSq k) 12 := by
    have hm : orderOf (k1925_repSq k) = k1925_findOrd (k1925_repSq k) 12 :=
      k1925_orderOf_eq_findOrd _ 12 hord
    rw [← hm]; apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one]; apply Subtype.ext
      rw [k1925_su33_pow_val, hsq, k1925_su33_one_val]
      exact pow_orderOf_eq_one (k1925_repSq k)
    · rw [orderOf_dvd_iff_pow_eq_one]
      have hp := congrArg Subtype.val (pow_orderOf_eq_one (k1925_rep k * k1925_rep k))
      rwa [k1925_su33_pow_val, hsq, k1925_su33_one_val] at hp
  simpa [k1925_invKey, hsq, h1] using h

private lemma k1925_isSimpleGroup_SU33 : IsSimpleGroup K1925SU33 := by
  haveI : Nontrivial K1925SU33 := ⟨⟨k1925_rep 0, k1925_rep 1, fun h => by
    have hk := congrArg k1925_invKey h
    rw [k1925_invKey_rep, k1925_invKey_rep] at hk
    exact (by decide : (0 : Fin 14) ≠ 1) (k1925_repKey_injective hk)⟩⟩
  refine ⟨fun N hN => ?_⟩
  letI : DecidablePred (· ∈ N) := Classical.decPred (· ∈ N)
  let S : Finset (Fin 14) := Finset.univ.filter (fun i => k1925_rep i ∈ N)
  have h0S : (0 : Fin 14) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.one_mem⟩
  have hmemN : ∀ g : K1925SU33, g ∈ N ↔ g ∈ S.biUnion k1925_classOf := by
    intro g
    have hgU : g ∈ Finset.univ.biUnion k1925_classOf := by
      rw [k1925_biUnion_eq_univ]; exact Finset.mem_univ g
    rcases Finset.mem_biUnion.mp hgU with ⟨i, -, hgi⟩
    rcases Finset.mem_image.mp hgi with ⟨x, -, rfl⟩
    constructor
    · intro hmem
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hgi⟩
      have hconj := hN.conj_mem _ hmem x⁻¹
      have hsimp : x⁻¹ * (x * k1925_rep i * x⁻¹) * x⁻¹⁻¹ = k1925_rep i := by group
      rwa [hsimp] at hconj
    · intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨j, hjS, hgj⟩
      have hij : i = j := k1925_repKey_injective (by
        rw [← k1925_invKey_of_mem_classOf hgi, k1925_invKey_of_mem_classOf hgj])
      subst hij; exact hN.conj_mem _ (Finset.mem_filter.mp hjS).2 x
  have hcardN : Fintype.card N = ∑ i ∈ S, k1925_repClassSize i := by
    have h1 : Fintype.card N = (S.biUnion k1925_classOf).card := by
      change Fintype.card { g : K1925SU33 // g ∈ N } = _
      rw [Fintype.card_subtype]; congr 1; ext g; simp [hmemN g]
    rw [h1, Finset.card_biUnion (fun i _ j _ hij => k1925_classOf_disjoint (by simp) (by simp) hij)]
    exact Finset.sum_congr rfl fun i _ => k1925_card_classOf i
  have hdvd : (∑ i ∈ S, k1925_repClassSize i) ∣ 6048 := by
    have h := Subgroup.card_subgroup_dvd_card N
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardN, k1925_card_SU33] at h
    exact h
  let ind : Fin 14 → ℕ := fun i => if i ∈ S then 1 else 0
  have hind : ∀ i : Fin 14, ind i ≤ 1 := fun i => by dsimp [ind]; split_ifs <;> omega
  let a : Fin 4 := ⟨ind 1 + ind 4 + ind 5, by have := hind 1; have := hind 4; have := hind 5; omega⟩
  let b : Fin 2 := ⟨ind 2, by have := hind 2; omega⟩
  let c : Fin 2 := ⟨ind 3, by have := hind 3; omega⟩
  let d : Fin 2 := ⟨ind 6, by have := hind 6; omega⟩
  let e : Fin 4 := ⟨ind 7 + ind 12 + ind 13, by
    have := hind 7; have := hind 12; have := hind 13; omega⟩
  let f : Fin 3 := ⟨ind 10 + ind 11, by have := hind 10; have := hind 11; omega⟩
  let g : Fin 3 := ⟨ind 8 + ind 9, by have := hind 8; have := hind 9; omega⟩
  have hsum_grp : k1925_grpSum a b c d e f g = ∑ i ∈ S, k1925_repClassSize i := by
    have h1 : ∑ i ∈ S, k1925_repClassSize i =
        ∑ i : Fin 14, k1925_repClassSize i * ind i := by
      have : S = Finset.univ.filter (fun i : Fin 14 => i ∈ S) := by ext i; simp
      rw [this, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by dsimp [ind]; split_ifs <;> simp
    rw [h1, k1925_sum_fin14]
    have h0 : ind 0 = 1 := if_pos h0S
    change 1 + 63 * (ind 1 + ind 4 + ind 5) + 56 * ind 2 + 672 * ind 3 + 378 * ind 6 +
        504 * (ind 7 + ind 12 + ind 13) + 756 * (ind 10 + ind 11) + 864 * (ind 8 + ind 9) =
      1 * ind 0 + 63 * ind 1 + 56 * ind 2 + 672 * ind 3 + 63 * ind 4 + 63 * ind 5 +
        378 * ind 6 + 504 * ind 7 + 864 * ind 8 + 864 * ind 9 + 756 * ind 10 +
        756 * ind 11 + 504 * ind 12 + 504 * ind 13
    rw [h0]; ring
  have hmod : 6048 % k1925_grpSum a b c d e f g = 0 := by
    rw [hsum_grp]; exact Nat.mod_eq_zero_of_dvd hdvd
  rcases k1925_grpSum_dvd_cases a b c d e f g hmod with h1 | h3024 | h6048
  · left
    rw [hsum_grp, ← hcardN] at h1
    rw [Subgroup.eq_bot_iff_forall]; intro x hx
    have hss : Subsingleton N := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact congrArg Subtype.val (hss.elim ⟨x, hx⟩ ⟨1, N.one_mem⟩)
  · exfalso
    rw [hsum_grp] at h3024
    have hidx : N.index = 2 := by
      have hm := N.card_mul_index
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, k1925_card_SU33, hcardN, h3024] at hm
      omega
    have hsq_mem : ∀ x : K1925SU33, x * x ∈ N := Subgroup.mul_self_mem_of_index_two hidx
    have hmem_of_sq : ∀ k j : Fin 14,
        k1925_invKey (k1925_rep k * k1925_rep k) = k1925_repKey j → j ∈ S := by
      intro k j hk
      have hxU := (hmemN (k1925_rep k * k1925_rep k)).mp (hsq_mem (k1925_rep k))
      rcases Finset.mem_biUnion.mp hxU with ⟨j', hj'S, hmem⟩
      have hjj' : j' = j := k1925_repKey_injective (by
        rw [← k1925_invKey_of_mem_classOf hmem, hk])
      exact hjj' ▸ hj'S
    have hJ : ({0, 1, 2, 3, 4, 5, 7, 8, 9} : Finset (Fin 14)) ⊆ S := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0S
      · exact hmem_of_sq 4 1 (k1925_invKey_rep_sq_eq 4 1 (by decide) (by decide))
      · exact hmem_of_sq 2 2 (k1925_invKey_rep_sq_eq 2 2 (by decide) (by decide))
      · exact hmem_of_sq 3 3 (k1925_invKey_rep_sq_eq 3 3 (by decide) (by decide))
      · exact hmem_of_sq 11 4 (k1925_invKey_rep_sq_eq 11 4 (by decide) (by decide))
      · exact hmem_of_sq 10 5 (k1925_invKey_rep_sq_eq 10 5 (by decide) (by decide))
      · exact hmem_of_sq 12 7 (k1925_invKey_rep_sq_eq 12 7 (by decide) (by decide))
      · exact hmem_of_sq 8 8 (k1925_invKey_rep_sq_eq 8 8 (by decide) (by decide))
      · exact hmem_of_sq 9 9 (k1925_invKey_rep_sq_eq 9 9 (by decide) (by decide))
    have hsumJ :
        ∑ j ∈ ({0, 1, 2, 3, 4, 5, 7, 8, 9} : Finset (Fin 14)), k1925_repClassSize j = 3150 := by
      decide
    have hle : 3150 ≤ 3024 := by
      calc 3150 = ∑ j ∈ ({0, 1, 2, 3, 4, 5, 7, 8, 9} : Finset (Fin 14)), k1925_repClassSize j :=
            hsumJ.symm
        _ ≤ ∑ i ∈ S, k1925_repClassSize i := Finset.sum_le_sum_of_subset hJ
        _ = 3024 := h3024
    omega
  · right
    rw [hsum_grp, ← hcardN] at h6048
    have hfin : (Finset.univ.filter (fun x : K1925SU33 => x ∈ N)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      rw [← Fintype.card_subtype, Finset.card_univ, k1925_card_SU33]
      exact le_of_eq h6048.symm
    ext x
    simp only [Subgroup.mem_top, iff_true]
    have hx : x ∈ Finset.univ.filter (fun x : K1925SU33 => x ∈ N) := by
      rw [hfin]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2

/- ### Part 7: Non-simple group `K1925H = C_6 × S_4 × AGL(1, 7)` -/

private instance k1925_prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

private structure K1925AGL where
  k1925_a : ZMod 7
  k1925_ha : k1925_a ≠ 0
  k1925_b : ZMod 7

private lemma k1925AGL_ext {x y : K1925AGL}
    (h1 : x.k1925_a = y.k1925_a) (h2 : x.k1925_b = y.k1925_b) : x = y := by
  cases x; cases y; simp_all

private instance k1925AGL_decEq : DecidableEq K1925AGL := fun x y =>
  decidable_of_iff (x.k1925_a = y.k1925_a ∧ x.k1925_b = y.k1925_b)
    ⟨fun ⟨h1, h2⟩ => k1925AGL_ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

private instance k1925AGL_fintype : Fintype K1925AGL :=
  Fintype.ofEquiv ({ a : ZMod 7 // a ≠ 0 } × ZMod 7)
    ⟨fun p => ⟨p.1.1, p.1.2, p.2⟩, fun x => (⟨x.k1925_a, x.k1925_ha⟩, x.k1925_b),
     fun _ => rfl, fun _ => rfl⟩

private instance k1925AGL_group : Group K1925AGL where
  mul x y := ⟨x.k1925_a * y.k1925_a, mul_ne_zero x.k1925_ha y.k1925_ha,
    x.k1925_b + x.k1925_a * y.k1925_b⟩
  one := ⟨1, one_ne_zero, 0⟩
  inv x := ⟨x.k1925_a⁻¹, inv_ne_zero x.k1925_ha, -(x.k1925_a⁻¹ * x.k1925_b)⟩
  mul_assoc x y z := k1925AGL_ext (mul_assoc _ _ _)
    (by change (x.k1925_b + x.k1925_a * y.k1925_b) + (x.k1925_a * y.k1925_a) * z.k1925_b =
          x.k1925_b + x.k1925_a * (y.k1925_b + y.k1925_a * z.k1925_b); ring)
  one_mul x := k1925AGL_ext (one_mul _) (by change (0 : ZMod 7) + 1 * x.k1925_b = x.k1925_b; ring)
  mul_one x := k1925AGL_ext (mul_one _) (by change x.k1925_b + x.k1925_a * (0 : ZMod 7) = x.k1925_b; ring)
  inv_mul_cancel x := k1925AGL_ext (inv_mul_cancel₀ x.k1925_ha)
    (by change -(x.k1925_a⁻¹ * x.k1925_b) + x.k1925_a⁻¹ * x.k1925_b = 0; ring)

private abbrev K1925H := Multiplicative (ZMod 6) × Equiv.Perm (Fin 4) × K1925AGL

private lemma k1925_card_AGL : Fintype.card K1925AGL = 42 := by decide

private lemma k1925_card_H : Fintype.card K1925H = 6048 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card,
    Fintype.card_perm, Fintype.card_fin, k1925_card_AGL]
  decide

private lemma k1925_not_simple_H : ¬ IsSimpleGroup K1925H := by
  intro hsim
  let N : Subgroup K1925H :=
    MonoidHom.ker (MonoidHom.fst (Multiplicative (ZMod 6)) (Equiv.Perm (Fin 4) × K1925AGL))
  rcases hsim.eq_bot_or_eq_top_of_normal N inferInstance with hbot | htop
  · have hmem : ((1 : Multiplicative (ZMod 6)), (Equiv.swap (0 : Fin 4) 1, (1 : K1925AGL))) ∈ N :=
      rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    have hsw : Equiv.swap (0 : Fin 4) 1 = 1 := congrArg (fun p => p.2.1) hmem
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 4) => σ 0) hsw
    exact (by decide : (1 : Fin 4) ≠ 0) h0
  · have hmem :
        (Multiplicative.ofAdd (1 : ZMod 6), (1 : Equiv.Perm (Fin 4)), (1 : K1925AGL)) ∈ N := by
      rw [htop]; trivial
    have h1 : Multiplicative.ofAdd (1 : ZMod 6) = 1 := hmem
    have h1' : (1 : ZMod 6) = 0 := Multiplicative.ofAdd.injective h1
    exact (by decide : (1 : ZMod 6) ≠ 0) h1'

private abbrev K1925T4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def k1925_eval4 (t : K1925T4) (i : Fin 4) : Fin 4 :=
  match i.1 with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | _ => t.2.2.2

private def k1925_comp4 (f g : K1925T4) : K1925T4 :=
  (k1925_eval4 f g.1, k1925_eval4 f g.2.1, k1925_eval4 f g.2.2.1, k1925_eval4 f g.2.2.2)

private def k1925_id4 : K1925T4 := (0, 1, 2, 3)

private def k1925_ord4 (t : K1925T4) : ℕ :=
  if t = k1925_id4 then 1
  else if k1925_comp4 t t = k1925_id4 then 2
  else if k1925_comp4 (k1925_comp4 t t) t = k1925_id4 then 3
  else 4

private def k1925_s4Tuples : List K1925T4 :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
   (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
   (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
   (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

private lemma k1925_s4Tuples_nodup : k1925_s4Tuples.Nodup := by decide
private lemma k1925_s4Tuples_len : k1925_s4Tuples.length = 24 := rfl

private lemma k1925_s4Tuples_complete :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (a, b, c, d) ∈ k1925_s4Tuples := by decide

private def k1925_ord4Ok (t : K1925T4) : Bool :=
  (decide (k1925_ord4 t ≠ 1) || decide (t = k1925_id4)) &&
  (decide (k1925_ord4 t ≠ 2) || (decide (t ≠ k1925_id4) && decide (k1925_comp4 t t = k1925_id4))) &&
  (decide (k1925_ord4 t ≠ 3) || (decide (t ≠ k1925_id4) && decide (k1925_comp4 t t ≠ k1925_id4) &&
    decide (k1925_comp4 (k1925_comp4 t t) t = k1925_id4))) &&
  (decide (k1925_ord4 t ≠ 4) || (decide (t ≠ k1925_id4) && decide (k1925_comp4 t t ≠ k1925_id4) &&
    decide (k1925_comp4 (k1925_comp4 t t) t ≠ k1925_id4) &&
    decide (k1925_comp4 (k1925_comp4 (k1925_comp4 t t) t) t = k1925_id4))) &&
  (decide (k1925_ord4 t = 1) || decide (k1925_ord4 t = 2) ||
    decide (k1925_ord4 t = 3) || decide (k1925_ord4 t = 4))

private lemma k1925_s4Tuples_ord4_all : k1925_s4Tuples.all k1925_ord4Ok = true := by decide

private lemma k1925_s4Tuples_ord4_spec :
    ∀ t ∈ k1925_s4Tuples,
      (k1925_ord4 t = 1 → t = k1925_id4) ∧
      (k1925_ord4 t = 2 → t ≠ k1925_id4 ∧ k1925_comp4 t t = k1925_id4) ∧
      (k1925_ord4 t = 3 → t ≠ k1925_id4 ∧ k1925_comp4 t t ≠ k1925_id4 ∧
        k1925_comp4 (k1925_comp4 t t) t = k1925_id4) ∧
      (k1925_ord4 t = 4 → t ≠ k1925_id4 ∧ k1925_comp4 t t ≠ k1925_id4 ∧
        k1925_comp4 (k1925_comp4 t t) t ≠ k1925_id4 ∧
        k1925_comp4 (k1925_comp4 (k1925_comp4 t t) t) t = k1925_id4) ∧
      (k1925_ord4 t = 1 ∨ k1925_ord4 t = 2 ∨ k1925_ord4 t = 3 ∨ k1925_ord4 t = 4) := by
  intro t ht
  have h := List.all_eq_true.mp k1925_s4Tuples_ord4_all t ht
  simp only [k1925_ord4Ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨fun he => h1.resolve_left (not_not.mpr he),
    fun he => h2.resolve_left (not_not.mpr he),
    fun he => ?_, fun he => ?_, ?_⟩
  · rcases h3.resolve_left (not_not.mpr he) with ⟨⟨a, b⟩, c⟩
    exact ⟨a, b, c⟩
  · rcases h4.resolve_left (not_not.mpr he) with ⟨⟨⟨a, b⟩, c⟩, d⟩
    exact ⟨a, b, c, d⟩
  · rcases h5 with ((a | b) | c) | d
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr d))

private def k1925_toT4 (σ : Equiv.Perm (Fin 4)) : K1925T4 := (σ 0, σ 1, σ 2, σ 3)

private lemma k1925_toT4_inj : Function.Injective k1925_toT4 := by
  intro σ τ h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun p => p.2.1) h
  have h2 := congrArg (fun p => p.2.2.1) h
  have h3 := congrArg (fun p => p.2.2.2) h
  dsimp only [k1925_toT4] at h0 h1 h2 h3
  exact Equiv.ext fun i => by fin_cases i <;> assumption

private lemma k1925_toT4_one : k1925_toT4 1 = k1925_id4 := rfl

private lemma k1925_toT4_mul (σ τ : Equiv.Perm (Fin 4)) :
    k1925_toT4 (σ * τ) = k1925_comp4 (k1925_toT4 σ) (k1925_toT4 τ) := by
  have heval : ∀ i : Fin 4, k1925_eval4 (k1925_toT4 σ) i = σ i := by
    intro i; fin_cases i <;> rfl
  rw [k1925_comp4, heval, heval, heval, heval]
  rfl

private lemma k1925_toT4_mem (σ : Equiv.Perm (Fin 4)) : k1925_toT4 σ ∈ k1925_s4Tuples :=
  k1925_s4Tuples_complete (σ 0) (σ 1) (σ 2) (σ 3)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))

private lemma k1925_orderOf_S4 (σ : Equiv.Perm (Fin 4)) :
    orderOf σ = k1925_ord4 (k1925_toT4 σ) := by
  have hspec := k1925_s4Tuples_ord4_spec (k1925_toT4 σ) (k1925_toT4_mem σ)
  have hpow2 : k1925_toT4 (σ ^ 2) = k1925_comp4 (k1925_toT4 σ) (k1925_toT4 σ) := by
    rw [pow_two, k1925_toT4_mul]
  have hpow3 : k1925_toT4 (σ ^ 3) =
      k1925_comp4 (k1925_comp4 (k1925_toT4 σ) (k1925_toT4 σ)) (k1925_toT4 σ) := by
    rw [pow_succ, k1925_toT4_mul, hpow2]
  have hpow4 : k1925_toT4 (σ ^ 4) =
      k1925_comp4 (k1925_comp4 (k1925_comp4 (k1925_toT4 σ) (k1925_toT4 σ)) (k1925_toT4 σ))
        (k1925_toT4 σ) := by
    rw [pow_succ, k1925_toT4_mul, hpow3]
  have heq1 : ∀ k : ℕ, σ ^ k = 1 ↔ k1925_toT4 (σ ^ k) = k1925_id4 := fun k => by
    rw [← k1925_toT4_one]; exact k1925_toT4_inj.eq_iff.symm
  rcases hspec.2.2.2.2 with h1 | h2 | h3 | h4
  · rw [h1, orderOf_eq_iff (by omega)]
    exact ⟨by rw [pow_one]; exact k1925_toT4_inj ((hspec.1 h1).trans k1925_toT4_one.symm),
      fun m hm1 hm0 => by omega⟩
  · obtain ⟨hn1, he2⟩ := hspec.2.1 h2
    rw [h2, orderOf_eq_iff (by omega)]
    refine ⟨(heq1 2).mpr (hpow2.trans he2), fun m hm2 hm0 => ?_⟩
    have hm : m = 1 := by omega
    subst hm; rw [pow_one]; intro h; exact hn1 (h ▸ k1925_toT4_one)
  · obtain ⟨hn1, hn2, he3⟩ := hspec.2.2.1 h3
    rw [h3, orderOf_eq_iff (by omega)]
    refine ⟨(heq1 3).mpr (hpow3.trans he3), fun m hm3 hm0 => ?_⟩
    have hm : m = 1 ∨ m = 2 := by omega
    rcases hm with rfl | rfl
    · rw [pow_one]; intro h; exact hn1 (h ▸ k1925_toT4_one)
    · intro h; exact hn2 (hpow2.symm.trans ((heq1 2).mp h))
  · obtain ⟨hn1, hn2, hn3, he4⟩ := hspec.2.2.2.1 h4
    rw [h4, orderOf_eq_iff (by omega)]
    refine ⟨(heq1 4).mpr (hpow4.trans he4), fun m hm4 hm0 => ?_⟩
    have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm with rfl | rfl | rfl
    · rw [pow_one]; intro h; exact hn1 (h ▸ k1925_toT4_one)
    · intro h; exact hn2 (hpow2.symm.trans ((heq1 2).mp h))
    · intro h; exact hn3 (hpow3.symm.trans ((heq1 3).mp h))

private lemma k1925_sum_S4 (f : ℕ → ℕ) :
    ∑ σ : Equiv.Perm (Fin 4), f (orderOf σ) =
      (k1925_s4Tuples.map fun t => f (k1925_ord4 t)).sum := by
  have himg : (Finset.univ : Finset (Equiv.Perm (Fin 4))).image k1925_toT4 =
      k1925_s4Tuples.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨σ, -, rfl⟩
      exact List.mem_toFinset.mpr (k1925_toT4_mem σ)
    · rw [Finset.card_image_of_injective _ k1925_toT4_inj, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, List.toFinset_card_of_nodup k1925_s4Tuples_nodup,
        k1925_s4Tuples_len]
      decide
  rw [k1925_list_sum_eq_finset _ k1925_s4Tuples_nodup, ← himg,
    Finset.sum_image (fun x _ y _ h => k1925_toT4_inj h)]
  exact Finset.sum_congr rfl fun σ _ => by rw [k1925_orderOf_S4]

private lemma k1925_sum_S4_grouped (F : ℕ → ℕ) :
    ∑ σ : Equiv.Perm (Fin 4), F (orderOf σ) =
      ∑ d ∈ ({1, 2, 3, 4} : Finset ℕ),
        (match d with | 1 => 1 | 2 => 9 | 3 => 8 | 4 => 6 | _ => 0) * F d := by
  rw [k1925_sum_S4, k1925_list_sum_eq_finset _ k1925_s4Tuples_nodup]
  have hmap : ∀ t ∈ k1925_s4Tuples.toFinset, k1925_ord4 t ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (k1925_s4Tuples_ord4_spec t (List.mem_toFinset.mp ht)).2.2.2.2
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hc : ∀ d ∈ ({1, 2, 3, 4} : Finset ℕ),
      (k1925_s4Tuples.toFinset.filter fun t => k1925_ord4 t = d).card =
        match d with | 1 => 1 | 2 => 9 | 3 => 8 | 4 => 6 | _ => 0 := by
    have hcnt : ∀ d : ℕ, (k1925_s4Tuples.toFinset.filter fun t => k1925_ord4 t = d).card =
        (k1925_s4Tuples.filter fun t => decide (k1925_ord4 t = d)).length := by
      intro d
      have heq : k1925_s4Tuples.toFinset.filter (fun t => k1925_ord4 t = d) =
          (k1925_s4Tuples.filter (fun t => decide (k1925_ord4 t = d))).toFinset := by
        ext t; simp [List.mem_filter, List.mem_toFinset]
      rw [heq, List.toFinset_card_of_nodup (k1925_s4Tuples_nodup.filter _)]
    intro d hd
    rw [hcnt d]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
    Finset.sum_const, smul_eq_mul, hc d hd]

private lemma k1925_orderOf_C6 (x : Multiplicative (ZMod 6)) : orderOf x = k1925_findOrd x 6 :=
  k1925_orderOf_eq_findOrd x 6 (by revert x; decide)

private lemma k1925_orderOf_AGL (z : K1925AGL) : orderOf z = k1925_findOrd z 7 :=
  k1925_orderOf_eq_findOrd z 7 (by revert z; decide)

private def k1925_cntC6 (d : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Multiplicative (ZMod 6) => k1925_findOrd x 6 = d).card

private def k1925_cntAGL (d : ℕ) : ℕ :=
  (Finset.univ.filter fun z : K1925AGL => k1925_findOrd z 7 = d).card

private lemma k1925_sum_totient_H : ∑ h : K1925H, φ (orderOf h) = 23984 := by
  have h1 : ∀ h : K1925H, φ (orderOf h) =
      φ (Nat.lcm (k1925_findOrd h.1 6)
        (Nat.lcm (orderOf h.2.1) (k1925_findOrd h.2.2 7))) := by
    rintro ⟨a, b, c⟩
    rw [k1925_orderOf_prod, k1925_orderOf_prod, k1925_orderOf_C6, k1925_orderOf_AGL]
  simp_rw [h1, Fintype.sum_prod_type]
  have hmC6 : ∀ a ∈ (Finset.univ : Finset (Multiplicative (ZMod 6))),
      k1925_findOrd a 6 ∈ ({1, 2, 3, 6} : Finset ℕ) := by decide
  have hmAGL : ∀ c ∈ (Finset.univ : Finset K1925AGL),
      k1925_findOrd c 7 ∈ ({1, 2, 3, 6, 7} : Finset ℕ) := by decide
  have hstep3 : ∀ (a : Multiplicative (ZMod 6)) (b : Equiv.Perm (Fin 4)),
      ∑ c : K1925AGL,
        φ (Nat.lcm (k1925_findOrd a 6) (Nat.lcm (orderOf b) (k1925_findOrd c 7))) =
      ∑ d3 ∈ ({1, 2, 3, 6, 7} : Finset ℕ),
        k1925_cntAGL d3 * φ (Nat.lcm (k1925_findOrd a 6) (Nat.lcm (orderOf b) d3)) := by
    intro a b
    rw [← Finset.sum_fiberwise_of_maps_to hmAGL]
    refine Finset.sum_congr rfl fun d3 _ => ?_
    rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2]),
      Finset.sum_const, smul_eq_mul, k1925_cntAGL]
  simp_rw [hstep3]
  have hstep2 : ∀ (a : Multiplicative (ZMod 6)),
      ∑ b : Equiv.Perm (Fin 4), ∑ d3 ∈ ({1, 2, 3, 6, 7} : Finset ℕ),
        k1925_cntAGL d3 * φ (Nat.lcm (k1925_findOrd a 6) (Nat.lcm (orderOf b) d3)) =
      ∑ d2 ∈ ({1, 2, 3, 4} : Finset ℕ),
        (match d2 with | 1 => 1 | 2 => 9 | 3 => 8 | 4 => 6 | _ => 0) *
          ∑ d3 ∈ ({1, 2, 3, 6, 7} : Finset ℕ),
            k1925_cntAGL d3 * φ (Nat.lcm (k1925_findOrd a 6) (Nat.lcm d2 d3)) := fun a =>
    k1925_sum_S4_grouped fun d2 => ∑ d3 ∈ ({1, 2, 3, 6, 7} : Finset ℕ),
      k1925_cntAGL d3 * φ (Nat.lcm (k1925_findOrd a 6) (Nat.lcm d2 d3))
  simp_rw [hstep2]
  rw [← Finset.sum_fiberwise_of_maps_to hmC6]
  have hstep1 :
      ∑ d1 ∈ ({1, 2, 3, 6} : Finset ℕ),
        ∑ a ∈ Finset.univ.filter (fun a : Multiplicative (ZMod 6) => k1925_findOrd a 6 = d1),
          ∑ d2 ∈ ({1, 2, 3, 4} : Finset ℕ),
            (match d2 with | 1 => 1 | 2 => 9 | 3 => 8 | 4 => 6 | _ => 0) *
              ∑ d3 ∈ ({1, 2, 3, 6, 7} : Finset ℕ),
                k1925_cntAGL d3 * φ (Nat.lcm (k1925_findOrd a 6) (Nat.lcm d2 d3)) =
      ∑ d1 ∈ ({1, 2, 3, 6} : Finset ℕ),
        k1925_cntC6 d1 * ∑ d2 ∈ ({1, 2, 3, 4} : Finset ℕ),
          (match d2 with | 1 => 1 | 2 => 9 | 3 => 8 | 4 => 6 | _ => 0) *
            ∑ d3 ∈ ({1, 2, 3, 6, 7} : Finset ℕ),
              k1925_cntAGL d3 * φ (Nat.lcm d1 (Nat.lcm d2 d3)) := by
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2]),
      Finset.sum_const, smul_eq_mul, k1925_cntC6]
  rw [hstep1]
  have hcC6 : ∀ d ∈ ({1, 2, 3, 6} : Finset ℕ),
      k1925_cntC6 d = match d with | 1 => 1 | 2 => 1 | 3 => 2 | 6 => 2 | _ => 0 := by decide
  have hcAGL : ∀ d ∈ ({1, 2, 3, 6, 7} : Finset ℕ),
      k1925_cntAGL d = match d with | 1 => 1 | 2 => 7 | 3 => 14 | 6 => 14 | 7 => 6 | _ => 0 := by
    decide
  have hrew :
      (∑ d1 ∈ ({1, 2, 3, 6} : Finset ℕ),
        k1925_cntC6 d1 * ∑ d2 ∈ ({1, 2, 3, 4} : Finset ℕ),
          (match d2 with | 1 => 1 | 2 => 9 | 3 => 8 | 4 => 6 | _ => 0) *
            ∑ d3 ∈ ({1, 2, 3, 6, 7} : Finset ℕ),
              k1925_cntAGL d3 * φ (Nat.lcm d1 (Nat.lcm d2 d3))) =
      ∑ d1 ∈ ({1, 2, 3, 6} : Finset ℕ),
        (match d1 with | 1 => 1 | 2 => 1 | 3 => 2 | 6 => 2 | _ => 0) *
        ∑ d2 ∈ ({1, 2, 3, 4} : Finset ℕ),
          (match d2 with | 1 => 1 | 2 => 9 | 3 => 8 | 4 => 6 | _ => 0) *
          ∑ d3 ∈ ({1, 2, 3, 6, 7} : Finset ℕ),
            (match d3 with | 1 => 1 | 2 => 7 | 3 => 14 | 6 => 14 | 7 => 6 | _ => 0) *
            φ (Nat.lcm d1 (Nat.lcm d2 d3)) := by
    refine Finset.sum_congr rfl fun d1 hd1 => ?_
    rw [hcC6 d1 hd1]
    apply congrArg (_ * ·)
    refine Finset.sum_congr rfl fun d2 _ => ?_
    apply congrArg (_ * ·)
    refine Finset.sum_congr rfl fun d3 hd3 => ?_
    rw [hcAGL d3 hd3]
  rw [hrew]; decide

/- ### Part 8: Main theorem -/

theorem kourovka_19_25_false :
    ¬ (∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H],
        Fintype.card G = Fintype.card H →
        ∑ g : G, φ (orderOf g) = ∑ h : H, φ (orderOf h) →
        IsSimpleGroup G → IsSimpleGroup H) := by
  intro h
  have hcard : Fintype.card K1925SU33 = Fintype.card K1925H := by
    rw [k1925_card_SU33, k1925_card_H]
  have hsum : ∑ g : K1925SU33, φ (orderOf g) = ∑ h : K1925H, φ (orderOf h) := by
    rw [k1925_sum_totient_SU33, k1925_sum_totient_H]
  exact k1925_not_simple_H (h K1925SU33 K1925H hcard hsum k1925_isSimpleGroup_SU33)

end OpenProofs.Kourovka19_25
