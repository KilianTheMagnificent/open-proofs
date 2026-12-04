import OpenProofs.Lib.HadamardPanel
import OpenProofs.Lib.HadamardOrthogonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Soundness of the integer panel certificates, including boundaries between panels. -/

namespace OpenProofs.Lib.Hadamard

theorem evalAt_sum {d : ℕ} {ι : Type*} [Fintype ι] (b : ℤ) (v : ι → Fin d → ℤ) :
    evalAt b (fun i => ∑ k, v k i) = ∑ k, evalAt b (v k) := by
  simp only [evalAt, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem evalAt_left {d : ℕ} (b a : ℤ) (v : Fin d → ℤ) :
    evalAt b (fun i => a*v i) = a*evalAt b v := by
  simp [evalAt, Finset.mul_sum, mul_assoc]

theorem evalAt_right {d : ℕ} (b a : ℤ) (v : Fin d → ℤ) :
    evalAt b (fun i => v i*a) = evalAt b v*a := by
  simpa only [mul_comm _ a] using evalAt_left b a v

theorem evalAt_sub {d : ℕ} (b : ℤ) (u v : Fin d → ℤ) :
    evalAt b (fun i => u i - v i) = evalAt b u - evalAt b v := by
  simp [evalAt, sub_mul, Finset.sum_sub_distrib]

theorem diag_value {n h s : ℕ} (hs : s+h ≤ n) :
    evalAt ((2048:ℤ)^n) (fun i : Fin h =>
      evalAt 2048 (fun j : Fin n => if (j:ℕ) = s+i then (n:ℤ) else 0)) =
      ((n * 2^(11*s) * pickMask (11*(n+1)) h : ℕ) : ℤ) := by
  have inner (i : Fin h) : evalAt 2048 (fun j : Fin n =>
      if (j:ℕ) = s+i then (n:ℤ) else 0) = n * (2048:ℤ)^(s+i) := by
    let j : Fin n := ⟨s+i, by omega⟩
    have he (k : Fin n) : (k:ℕ) = s+i ↔ k = j :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [evalAt, he, ite_mul, j]
  simp_rw [inner]
  have hpow : ((2:ℤ)^(11*(n+1))) = 2048 * 2048^n := by
    rw [pow_mul, pow_succ', show (2:ℤ)^11 = 2048 by norm_num]
  rw [pickMask_eq _ _ (by omega)]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range, pow_mul, show (2:ℤ)^11 = 2048 by norm_num, hpow]
  simp only [evalAt, Finset.mul_sum, pow_add, mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem panel_sound {n h s : ℕ} (w : Fin n → ℕ) (hh : h+1 ≤ n) (hs : s+h ≤ n)
    (hn : n ≤ 1000) (hp : panelCheck n h s (List.ofFn w) = true) (i : Fin h) (j : Fin n) :
    (∑ k, coord (w k) j * coord (w k) (s+i)) =
      if (j:ℕ) = s+i then (n:ℤ) else 0 := by
  let m (i : Fin h) (j : Fin n) := ∑ k, coord (w k) j * coord (w k) (s+i)
  let d (i : Fin h) (j : Fin n) := if (j:ℕ) = s+i then (n:ℤ) else 0
  have mb (i : Fin h) (j : Fin n) : |m i j| ≤ n := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp [coord, apply_ite abs]
  have db (i : Fin h) (j : Fin n) : |d i j| ≤ n := by
    dsimp [d]
    split <;> simp
  have bound (i : Fin h) (j : Fin n) : |m i j - d i j| < 2048 := by
    have hh' := abs_sub (m i j) (d i j)
    have := mb i j
    have := db i j
    omega
  have actual : evalAt ((2048:ℤ)^n) (fun i => evalAt 2048 (m i)) =
      panelSum (pickMask 11 n) (2^(11*h)) (pickMask (11*n-11) h)
        (pickMask (11*n) h) (11*s) (List.ofFn w) := by
    rw [panelSum_eq, List.map_ofFn, List.sum_ofFn]
    simp only [m]
    simp_rw [evalAt_sum, evalAt_right, evalAt_left]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Function.comp_apply]
    rw [wideCode_eq 11 n (w k) (by decide), wideCode_eq (11*n) h _ (by omega)]
    simp only [panel_bit hh, coord, Nat.cast_pow, Nat.cast_ofNat,
      pow_mul, show (2:ℤ)^11 = 2048 by norm_num]
  have hz : evalAt ((2048:ℤ)^n) (fun i => evalAt 2048 (fun j => m i j-d i j)) = 0 := by
    simp_rw [evalAt_sub, actual]
    exact sub_eq_zero.mpr ((beq_iff_eq.mp hp).trans (diag_value hs).symm)
  have hinner := evalAt_unique (by positivity : 0 < (2048:ℤ)^n) _
    (fun r => evalAt_bound (by decide) _ (bound r)) hz i
  exact sub_eq_zero.mp (evalAt_unique (by decide : (0:ℤ) < 2048) _ (bound i) hinner j)

theorem PanelCover.lookup {n m : ℕ} {ws : List ℕ} (c : PanelCover n ws m) (x : ℕ)
    (hx : x < m) : ∃ s h, s ≤ x ∧ x < s+h ∧ s+h ≤ m ∧ h+1 ≤ n ∧ panelCheck n h s ws = true := by
  induction c with
  | empty => omega
  | @next s h _ hsz hp ih =>
    by_cases hs : x < s
    · obtain ⟨a,b,ha,hb,hc,hd,he⟩ := ih hs
      exact ⟨a,b,ha,hb,by omega,hd,he⟩
    · exact ⟨s,h,by omega,hx,le_rfl,hsz,hp⟩

theorem of_panel_cover {n : ℕ} (ws : List ℕ) (hlen : ws.length = n) (hn : n ≤ 1000)
    (c : PanelCover n ws n) : OrthogonalSigns n := by
  let w (i : Fin n) := ws[i.val]'(hlen ▸ i.isLt)
  have hw : List.ofFn w = ws := by
    apply List.ext_getElem <;> simp [w, hlen]
  let M : Matrix (Fin n) (Fin n) ℝ := fun k j => (coord (w k) j : ℤ)
  refine ⟨M, ?_, ?_⟩
  · intro k j
    cases hb : (w k).testBit (11*j) <;> simp [M, coord, hb]
  · ext i j
    obtain ⟨s,h,ha,hb,hc,hd,hp⟩ := c.lookup j j.isLt
    let r : Fin h := ⟨j-s, by omega⟩
    have hr : s + (r : ℕ) = j.val := by dsimp [r]; omega
    rw [← hw] at hp
    have he := panel_sound w hd hc hn hp r i
    rw [hr] at he
    change (∑ k : Fin n, ((coord (w k) i : ℤ) : ℝ) * ((coord (w k) j : ℤ) : ℝ)) =
      ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_cast
    simpa [Fin.ext_iff, mul_ite] using he

end OpenProofs.Lib.Hadamard
