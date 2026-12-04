import Mathlib

/-! Natural polynomial certificates from evaluation in a carry-free base. -/

open Polynomial

namespace OpenProofs.Lib.DigitPolynomial

noncomputable def dpc_poly (w : List ℕ) : ℕ[X] := Nat.ofDigits X w

theorem dpc_poly_nil : dpc_poly [] = 0 := rfl

theorem dpc_poly_cons (a : ℕ) (w : List ℕ) :
    dpc_poly (a :: w) = C a + X * dpc_poly w := by
  change (a : ℕ[X]) + X * dpc_poly w = C a + X * dpc_poly w
  exact congrArg (fun z : ℕ[X] => z + X * dpc_poly w) (C_eq_natCast a).symm

theorem dpc_eval (w : List ℕ) (b : ℕ) : (dpc_poly w).eval b = Nat.ofDigits b w := by
  induction w with
  | nil => simp [dpc_poly, Nat.ofDigits]
  | cons a w ih =>
    rw [dpc_poly_cons, eval_add, eval_mul, eval_C, eval_X, ih]
    rfl

theorem dpc_eval_one (w : List ℕ) : (dpc_poly w).eval 1 = w.sum := by
  rw [dpc_eval, Nat.ofDigits_one]

theorem dpc_coeff_le_eval_one (p : ℕ[X]) (k : ℕ) : p.coeff k ≤ p.eval 1 := by
  rw [eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
  · simp only [notMem_support_iff.mp hk, Nat.zero_le]

theorem dpc_eval_injective_aux (b n : ℕ) (hb : 0 < b) (p q : ℕ[X])
    (hpz : ∀ k, n ≤ k → p.coeff k = 0) (hqz : ∀ k, n ≤ k → q.coeff k = 0)
    (hpb : ∀ k, p.coeff k < b) (hqb : ∀ k, q.coeff k < b)
    (he : p.eval b = q.eval b) : p = q := by
  induction n generalizing p q with
  | zero =>
    ext k
    rw [hpz k (Nat.zero_le _), hqz k (Nat.zero_le _)]
  | succ n ih =>
    have ep : p.eval b = p.coeff 0 + b * p.divX.eval b := by
      conv_lhs => rw [← X_mul_divX_add p]
      simp only [eval_add, eval_mul, eval_X, eval_C]
      omega
    have eq : q.eval b = q.coeff 0 + b * q.divX.eval b := by
      conv_lhs => rw [← X_mul_divX_add q]
      simp only [eval_add, eval_mul, eval_X, eval_C]
      omega
    have h0 : p.coeff 0 = q.coeff 0 := by
      have h := congrArg (fun z : ℕ => z % b) he
      simpa only [ep, eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hpb 0),
        Nat.mod_eq_of_lt (hqb 0)] using h
    have ht : p.divX.eval b = q.divX.eval b := by
      rw [ep, eq, h0] at he
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he)
    have hd : p.divX = q.divX := ih _ _
      (fun k hk => by rw [coeff_divX]; exact hpz _ (by omega))
      (fun k hk => by rw [coeff_divX]; exact hqz _ (by omega))
      (fun k => by rw [coeff_divX]; exact hpb _)
      (fun k => by rw [coeff_divX]; exact hqb _) ht
    calc
      p = X * p.divX + C (p.coeff 0) := (X_mul_divX_add p).symm
      _ = X * q.divX + C (q.coeff 0) := by rw [hd, h0]
      _ = q := X_mul_divX_add q

theorem dpc_eval_injective (b : ℕ) (hb : 0 < b) (p q : ℕ[X])
    (hpb : ∀ k, p.coeff k < b) (hqb : ∀ k, q.coeff k < b)
    (he : p.eval b = q.eval b) : p = q := by
  apply dpc_eval_injective_aux b (max p.natDegree q.natDegree + 1) hb p q
  · intro k hk
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro k hk
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · exact hpb
  · exact hqb
  · exact he

theorem dpc_square_certificate (w r : List ℕ) (b : ℕ) (hb : 0 < b)
    (hw : w.sum ^ 2 < b) (hr : r.sum < b)
    (he : Nat.ofDigits b w ^ 2 = Nat.ofDigits b r) :
    dpc_poly w * dpc_poly w = dpc_poly r := by
  apply dpc_eval_injective b hb
  · intro k
    have h := dpc_coeff_le_eval_one (dpc_poly w * dpc_poly w) k
    rw [eval_mul, dpc_eval_one] at h
    exact h.trans_lt (by simpa only [pow_two] using hw)
  · intro k
    have h := dpc_coeff_le_eval_one (dpc_poly r) k
    rw [dpc_eval_one] at h
    exact h.trans_lt hr
  · rw [eval_mul, dpc_eval, dpc_eval]
    simpa only [pow_two] using he

theorem dpc_coeff_le (w : List ℕ) (M : ℕ) (hw : ∀ a ∈ w, a ≤ M) (k : ℕ) :
    (dpc_poly w).coeff k ≤ M := by
  induction w generalizing k with
  | nil => simp [dpc_poly_nil]
  | cons a w ih =>
    cases k with
    | zero =>
      simpa only [dpc_poly_cons, coeff_add, coeff_C_zero, mul_coeff_zero, coeff_X_zero,
        zero_mul, add_zero] using hw a (by simp)
    | succ k =>
      rw [dpc_poly_cons, coeff_add, coeff_C, if_neg (by omega), zero_add, coeff_X_mul]
      exact ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)) k

theorem dpc_coeff_zero_of_length_le (w : List ℕ) (k : ℕ) (hk : w.length ≤ k) :
    (dpc_poly w).coeff k = 0 := by
  induction w generalizing k with
  | nil => simp [dpc_poly_nil]
  | cons a w ih =>
    cases k with
    | zero => simp only [List.length_cons] at hk; omega
    | succ k =>
      rw [dpc_poly_cons, coeff_add, coeff_C, if_neg (by omega), zero_add, coeff_X_mul]
      exact ih k (by simpa only [List.length_cons, Nat.add_le_add_iff_right] using hk)

inductive DpcTree where
  | leaf (digits : List ℕ)
  | node (left right : DpcTree)

noncomputable def dpc_digits (t : DpcTree) : List ℕ :=
  DpcTree.rec (fun w => w) (fun _ _ l r => l ++ r) t

noncomputable def dpc_count (t : DpcTree) : ℕ :=
  DpcTree.rec (fun w => w.length) (fun _ _ l r => l + r) t

noncomputable def dpc_sum (t : DpcTree) : ℕ :=
  DpcTree.rec (fun w => w.sum) (fun _ _ l r => l + r) t

noncomputable def dpc_allLE (M : ℕ) (t : DpcTree) : Bool :=
  DpcTree.rec (fun w => w.all (fun a => decide (a ≤ M))) (fun _ _ l r => l && r) t

noncomputable def dpc_summary (b : ℕ) (t : DpcTree) : ℕ × ℕ :=
  DpcTree.rec (fun w => (b ^ w.length, Nat.ofDigits b w))
    (fun _ _ left right =>
      (left.1 * right.1, left.2 + left.1 * right.2)) t

theorem dpc_digits_node (l r : DpcTree) :
    dpc_digits (.node l r) = dpc_digits l ++ dpc_digits r := rfl

theorem dpc_count_node (l r : DpcTree) :
    dpc_count (.node l r) = dpc_count l + dpc_count r := rfl

theorem dpc_sum_node (l r : DpcTree) :
    dpc_sum (.node l r) = dpc_sum l + dpc_sum r := rfl

theorem dpc_allLE_node (M : ℕ) (l r : DpcTree) :
    dpc_allLE M (.node l r) = (dpc_allLE M l && dpc_allLE M r) := rfl

theorem dpc_summary_node (b : ℕ) (l r : DpcTree) :
    dpc_summary b (.node l r) =
      ((dpc_summary b l).1 * (dpc_summary b r).1,
        (dpc_summary b l).2 + (dpc_summary b l).1 * (dpc_summary b r).2) := rfl

theorem dpc_count_eq (t : DpcTree) : dpc_count t = (dpc_digits t).length := by
  induction t with
  | leaf w => rfl
  | node l r hl hr => simp only [dpc_count_node, dpc_digits_node, List.length_append, hl, hr]

theorem dpc_sum_eq (t : DpcTree) : dpc_sum t = (dpc_digits t).sum := by
  induction t with
  | leaf w => rfl
  | node l r hl hr => simp only [dpc_sum_node, dpc_digits_node, List.sum_append, hl, hr]

theorem dpc_allLE_sound (t : DpcTree) (M : ℕ) (h : dpc_allLE M t = true) :
    ∀ a ∈ dpc_digits t, a ≤ M := by
  induction t with
  | leaf w => simpa only [dpc_allLE, List.all_eq_true, decide_eq_true_eq, dpc_digits] using h
  | node l r hl hr =>
    simp only [dpc_allLE_node, Bool.and_eq_true] at h
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hl h.1 a ha
    · exact hr h.2 a ha

theorem dpc_summary_spec (t : DpcTree) (b : ℕ) :
    dpc_summary b t = (b ^ (dpc_digits t).length, Nat.ofDigits b (dpc_digits t)) := by
  induction t with
  | leaf w => rfl
  | node l r hl hr =>
    simp only [dpc_summary_node, dpc_digits_node, hl, hr, List.length_append, Nat.pow_add,
      Nat.ofDigits_append]

theorem dpc_tree_square (w r : DpcTree) (b : ℕ) (hb : 0 < b)
    (hw : dpc_sum w ^ 2 < b) (hr : dpc_sum r < b)
    (he : (dpc_summary b w).2 ^ 2 = (dpc_summary b r).2) :
    dpc_poly (dpc_digits w) * dpc_poly (dpc_digits w) = dpc_poly (dpc_digits r) := by
  apply dpc_square_certificate _ _ b hb
  · simpa only [dpc_sum_eq] using hw
  · simpa only [dpc_sum_eq] using hr
  · simpa only [dpc_summary_spec] using he

theorem dpc_node_certificate (b M : ℕ) (l r : DpcTree) (nl nr sl sr : ℕ)
    (vl vr : ℕ × ℕ)
    (hl : dpc_count l = nl ∧ dpc_sum l = sl ∧ dpc_allLE M l = true ∧ dpc_summary b l = vl)
    (hr : dpc_count r = nr ∧ dpc_sum r = sr ∧ dpc_allLE M r = true ∧ dpc_summary b r = vr) :
    dpc_count (.node l r) = nl + nr ∧ dpc_sum (.node l r) = sl + sr ∧
      dpc_allLE M (.node l r) = true ∧
      dpc_summary b (.node l r) = (vl.1 * vr.1, vl.2 + vl.1 * vr.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [dpc_count_node, hl.1, hr.1]
  · simp only [dpc_sum_node, hl.2.1, hr.2.1]
  · simp only [dpc_allLE_node, hl.2.2.1, hr.2.2.1, Bool.and_self]
  · simp only [dpc_summary_node, hl.2.2.2, hr.2.2.2]

end OpenProofs.Lib.DigitPolynomial
