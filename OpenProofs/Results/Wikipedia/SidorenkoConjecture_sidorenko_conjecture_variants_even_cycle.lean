import FormalConjectures.Wikipedia.SidorenkoConjecture
import Mathlib.Analysis.Matrix.Spectrum

/-!
# `SidorenkoConjecture.sidorenko_conjecture.variants.even_cycle`

Upstream: `SidorenkoConjecture.sidorenko_conjecture.variants.even_cycle` (category research solved), `FormalConjectures/Wikipedia/SidorenkoConjecture.lean` line 794.
Proof idea: Let `A : Matrix W W ℝ` be the symmetric `0`-`1` adjacency matrix of `G`. By induction on walk length, `(A ^ m) u v` counts `m`-step walks from `u` to `v`, so `Matrix.trace (A ^ (2 * k)) = homCount (cycleGraph (2 * k)) G`, while `(cycleGraph (2 * k)).edgeFinset.card = 2 * k`. By the spectral theorem (`Matrix.IsHermitian.spectral_theorem`), `A` is orthogonally diagonalizable with real eigenvalues `λ : W → ℝ`, giving `Matrix.trace (A ^ (2 * k)) = ∑ i, (λ i) ^ (2 * k)` and `∑ v, G.degree v = 1ᵀ A 1 = ∑ i, λ i * (y i)^2` where `y = Uᵀ 1` has `∑ i, (y i)^2 = |W|`. Choosing `i₀` maximizing `|λ i|` yields `∑ v, G.degree v ≤ |λ i₀| * |W|`, and raising to the even power `2 * k` gives `(∑ v, G.degree v)^(2 * k) ≤ (λ i₀)^(2 * k) * |W|^(2 * k) ≤ Matrix.trace (A ^ (2 * k)) * |W|^(2 * k)`. Dividing by `|W|^(4 * k)` proves `homDensity K_2 G ^ (2 * k) ≤ homDensity (cycleGraph (2 * k)) G`.
-/

open Finset SimpleGraph
open LimitObjects
open SidorenkoConjecture

namespace OpenProofs.SidorenkoConjecture

section EvenCycleHelpers

private lemma card_edgeFinset_cycleGraph_even (k : ℕ) (hk : 2 ≤ k) :
    (cycleGraph (2 * k)).edgeFinset.card = 2 * k := by
  have hge3 : 3 ≤ 2 * k := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * k = m + 3 := ⟨2 * k - 3, by omega⟩
  rw [hm]
  let C := cycleGraph (m + 3)
  have hdeg : ∀ v : Fin (m + 3), C.degree v = 2 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    have hset : C.neighborFinset v = {v - 1, v + 1} := by
      ext w
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      have hns : w ∈ C.neighborSet v ↔ w ∈ ({v - 1, v + 1} : Set (Fin (m + 3))) := by
        rw [show C = cycleGraph ((m + 1) + 2) from rfl, SimpleGraph.cycleGraph_neighborSet]
      simpa [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] using hns
    rw [hset, Finset.card_pair]
    intro heq
    have h2 : (2 : Fin (m + 3)) = 0 := by
      have hsub : (v + 1) - (v - 1) = 0 := sub_eq_zero.mpr heq.symm
      have h1 : (v + 1) - (v - 1) = (1 : Fin (m + 3)) + 1 := by
        rw [sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left]
      have h11 : ((1 : Fin (m + 3)) + 1) = (2 : Fin (m + 3)) := rfl
      rw [← h11, ← h1]
      exact hsub
    have hval := congrArg Fin.val h2
    have h2val : (2 : Fin (m + 3)).val = 2 := by
      change 2 % (m + 3) = 2
      exact Nat.mod_eq_of_lt (by omega)
    rw [h2val] at hval
    simp at hval
  have hsum := C.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  change C.edgeFinset.card = m + 3
  omega

private def adjMat {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] : Matrix W W ℝ :=
  fun u v => if G.Adj u v then 1 else 0

private lemma adjMat_isHermitian {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] :
    (adjMat G).IsHermitian := by
  ext u v
  simp [adjMat, G.adj_comm]

private lemma adjMat_pow_apply {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (m : ℕ) (u v : W) :
    ((adjMat G) ^ m) u v =
      ((Finset.univ.filter (fun w : Fin (m + 1) → W =>
        w 0 = u ∧ w (Fin.last m) = v ∧
          ∀ i : Fin m, G.Adj (w i.castSucc) (w i.succ))).card : ℝ) := by
  induction m generalizing u v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv
      rw [Matrix.one_apply_eq]
      have hcard :
          (Finset.univ.filter (fun w : Fin 1 → W =>
            w 0 = u ∧ w (Fin.last 0) = u ∧ ∀ i : Fin 0, G.Adj (w i.castSucc) (w i.succ))).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨fun _ => u, ?_⟩
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.last_zero]
        constructor
        · rintro ⟨h0, -, -⟩
          ext i
          rw [Fin.fin_one_eq_zero i]
          exact h0
        · rintro rfl
          exact ⟨rfl, rfl, fun i => Fin.elim0 i⟩
      rw [hcard, Nat.cast_one]
    · rw [Matrix.one_apply_ne huv]
      have hcard :
          (Finset.univ.filter (fun w : Fin 1 → W =>
            w 0 = u ∧ w (Fin.last 0) = v ∧ ∀ i : Fin 0, G.Adj (w i.castSucc) (w i.succ))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ ⟨h0, h1, _⟩
        rw [Fin.last_zero] at h1
        exact huv (h0.symm.trans h1)
      rw [hcard, Nat.cast_zero]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    have hterm : ∀ x : W,
        ((Finset.univ.filter (fun w : Fin (m + 1) → W =>
            w 0 = u ∧ w (Fin.last m) = x ∧
              ∀ i : Fin m, G.Adj (w i.castSucc) (w i.succ))).card : ℝ) * adjMat G x v =
          ((Finset.univ.filter (fun w : Fin (m + 1) → W =>
            w 0 = u ∧ w (Fin.last m) = x ∧ G.Adj x v ∧
              ∀ i : Fin m, G.Adj (w i.castSucc) (w i.succ))).card : ℝ) := by
      intro x
      unfold adjMat
      by_cases hxv : G.Adj x v
      · rw [if_pos hxv, mul_one]
        congr 2
        ext w
        simp [hxv]
      · rw [if_neg hxv, mul_zero]
        have hempty :
            (Finset.univ.filter (fun w : Fin (m + 1) → W =>
              w 0 = u ∧ w (Fin.last m) = x ∧ G.Adj x v ∧
                ∀ i : Fin m, G.Adj (w i.castSucc) (w i.succ))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ h
          exact hxv h.2.2.1
        rw [hempty, Nat.cast_zero]
    simp_rw [hterm]
    rw [← Nat.cast_sum]
    congr 1
    let S := Finset.univ.filter (fun w : Fin (m + 2) → W =>
      w 0 = u ∧ w (Fin.last (m + 1)) = v ∧
        ∀ i : Fin (m + 1), G.Adj (w i.castSucc) (w i.succ))
    let T := (Finset.univ : Finset W).sigma (fun x =>
      Finset.univ.filter (fun w : Fin (m + 1) → W =>
        w 0 = u ∧ w (Fin.last m) = x ∧ G.Adj x v ∧
          ∀ i : Fin m, G.Adj (w i.castSucc) (w i.succ)))
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => Fin.snoc p.2 v) ?_ ?_ ?_
    · rintro ⟨x, w⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      obtain ⟨h0, hlast, hxv, hadj⟩ := hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · simpa using h0
      · simp
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
          rwa [hlast]
        · have h1 : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
          rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hadj j
    · rintro ⟨x₁, w₁⟩ h₁ ⟨x₂, w₂⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at h₁ h₂
      have hw : w₁ = w₂ := by
        ext j
        have := congrFun heq j.castSucc
        simpa [Fin.snoc_castSucc] using this
      have hx : x₁ = x₂ := by
        rw [← h₁.2.1, ← h₂.2.1, hw]
      subst hx
      subst hw
      rfl
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨h0, hlast, hadj⟩ := hw
      let w' : Fin (m + 1) → W := fun j => w j.castSucc
      refine ⟨⟨w (Fin.last m).castSucc, w'⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
        refine ⟨?_, rfl, ?_, fun j => ?_⟩
        · exact h0
        · have hstep := hadj (Fin.last m)
          rw [Fin.succ_last, hlast] at hstep
          exact hstep
        · exact hadj j.castSucc
      · ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [hlast]
        · simp [w', Fin.snoc_castSucc]

private lemma trace_adjMat_pow_eq_homCount_cycleGraph {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (m : ℕ) (hm : 3 ≤ m) :
    Matrix.trace ((adjMat G) ^ m) = (homCount (cycleGraph m) G : ℝ) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, adjMat_pow_apply]
  rw [← Nat.cast_sum]
  congr 1
  unfold homCount
  rw [← Finset.card_univ, ← Finset.card_sigma]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
  refine Finset.card_bij (fun p hp =>
      { toFun := fun i => p.2 i.castSucc
        map_rel' := by
          rcases p with ⟨u, w⟩
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
          obtain ⟨h0, hlast, hadj⟩ := hp
          intro a b hab
          have hcycle : a - b = 1 ∨ b - a = 1 :=
            (SimpleGraph.cycleGraph_adj (n := m' + 1)).mp hab
          have hstep : ∀ x : Fin (m' + 3), G.Adj (w x.castSucc) (w (x + 1).castSucc) := by
            intro x
            by_cases hx : x.val + 1 < m' + 3
            · have hsucc : (x + 1).castSucc = x.succ := by
                apply Fin.ext
                simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_add_one]
                split_ifs with hlastx
                · rw [hlastx, Fin.val_last] at hx
                  omega
                · rfl
              rw [hsucc]
              exact hadj x
            · have hxlast : x = Fin.last (m' + 2) := by
                apply Fin.ext
                simp only [Fin.val_last]
                omega
              have hx1 : x + 1 = 0 := by
                apply Fin.ext
                rw [hxlast]
                change (m' + 2 + 1) % (m' + 3) = 0
                simp
              rw [hx1, hxlast]
              have hstep_last := hadj (Fin.last (m' + 2))
              rw [Fin.succ_last, hlast, ← h0] at hstep_last
              exact hstep_last
          rcases hcycle with h1 | h1
          · have ha : a = b + 1 := (eq_add_of_sub_eq h1).trans (add_comm 1 b)
            rw [ha]
            exact (hstep b).symm
          · have hb : b = a + 1 := (eq_add_of_sub_eq h1).trans (add_comm 1 a)
            rw [hb]
            exact hstep a }) ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at h₁ h₂
    have hfun : ∀ i : Fin (m' + 3), w₁ i.castSucc = w₂ i.castSucc := fun i =>
      congrFun (congrArg DFunLike.coe heq) i
    have hu : u₁ = u₂ := by
      have := hfun 0
      simpa [h₁.1, h₂.1] using this
    have hw : w₁ = w₂ := by
      ext j
      refine Fin.lastCases ?_ (fun i => hfun i) j
      rw [h₁.2.1, h₂.2.1, hu]
    subst hu
    subst hw
    rfl
  · intro φ _
    let w : Fin (m' + 4) → W := Fin.snoc (fun i : Fin (m' + 3) => φ i) (φ 0)
    refine ⟨⟨φ 0, w⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨?_, ?_, ?_⟩
      · simp [w]
      · simp [w]
      · intro i
        by_cases hi : i.val + 1 < m' + 3
        · have hsucc_eq : i.succ = (i + 1).castSucc := by
            apply Fin.ext
            simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_add_one]
            split_ifs with hlasti
            · rw [hlasti, Fin.val_last] at hi
              omega
            · rfl
          rw [hsucc_eq]
          simp only [w, Fin.snoc_castSucc]
          exact φ.map_adj ((SimpleGraph.cycleGraph_adj (n := m' + 1)).mpr (Or.inr (by simp)))
        · have hilast : i = Fin.last (m' + 2) := by
            apply Fin.ext
            simp only [Fin.val_last]
            omega
          rw [hilast, Fin.succ_last]
          simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
          have hsub : (0 : Fin (m' + 3)) - Fin.last (m' + 2) = 1 := by
            have hadd : Fin.last (m' + 2) + 1 = (0 : Fin (m' + 3)) := by
              apply Fin.ext
              change (m' + 2 + 1) % (m' + 3) = 0
              simp
            calc (0 : Fin (m' + 3)) - Fin.last (m' + 2)
                = (Fin.last (m' + 2) + 1) - Fin.last (m' + 2) := by rw [hadd]
              _ = 1 := add_sub_cancel_left _ _
          exact φ.map_adj ((SimpleGraph.cycleGraph_adj (n := m' + 1)).mpr (Or.inr hsub))
    · ext i
      simp [w, Fin.snoc_castSucc]

private lemma spectral_even_power_bound {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ) :
    (∑ v : W, (G.degree v : ℝ)) ^ (2 * k) ≤
      Matrix.trace ((adjMat G) ^ (2 * k)) * (Fintype.card W : ℝ) ^ (2 * k) := by
  let A : Matrix W W ℝ := adjMat G
  have hA : A.IsHermitian := adjMat_isHermitian G
  let U : Matrix W W ℝ := hA.eigenvectorUnitary
  let lam : W → ℝ := hA.eigenvalues
  have hspec : A = U * Matrix.diagonal lam * star U := by
    have h := hA.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def] using h
  have hUstar : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hpow : ∀ m : ℕ, A ^ m = U * Matrix.diagonal (fun i => lam i ^ m) * star U := by
    intro m
    induction m with
    | zero =>
      simp [hUUstar]
    | succ m ih =>
      rw [pow_succ, ih, hspec]
      calc (U * Matrix.diagonal (fun i => lam i ^ m) * star U) * (U * Matrix.diagonal lam * star U)
          = U * Matrix.diagonal (fun i => lam i ^ m) * (star U * U) * Matrix.diagonal lam * star U := by
            simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => lam i ^ m) * Matrix.diagonal lam) * star U := by
            rw [hUstar, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lam i ^ (m + 1)) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            simp_rw [pow_succ]
  have htrace : Matrix.trace (A ^ (2 * k)) = ∑ i : W, lam i ^ (2 * k) := by
    rw [hpow (2 * k), Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUstar, Matrix.one_mul,
      Matrix.trace_diagonal]
  let oneVec : W → ℝ := fun _ => 1
  let y : W → ℝ := (star U).mulVec oneVec
  have hy_vecMul : y = Matrix.vecMul oneVec U := by
    ext i
    simp [y, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.star_eq_conjTranspose, oneVec]
  have hnorm_y : ∑ i : W, y i ^ 2 = (Fintype.card W : ℝ) := by
    have hdot : dotProduct y y = dotProduct oneVec oneVec := by
      calc dotProduct y y
          = dotProduct (Matrix.vecMul oneVec U) ((star U).mulVec oneVec) :=
            congrArg (fun v => dotProduct v y) hy_vecMul
        _ = dotProduct oneVec (U.mulVec ((star U).mulVec oneVec)) :=
            (Matrix.dotProduct_mulVec oneVec U _).symm
        _ = dotProduct oneVec ((U * star U).mulVec oneVec) := by
            rw [Matrix.mulVec_mulVec]
        _ = dotProduct oneVec oneVec := by rw [hUUstar, Matrix.one_mulVec]
    have h1 : dotProduct y y = ∑ i : W, y i ^ 2 := by
      simp [dotProduct, sq]
    have h2 : dotProduct oneVec oneVec = (Fintype.card W : ℝ) := by
      simp [dotProduct, oneVec]
    rw [← h1, hdot, h2]
  have hquad : ∑ v : W, (G.degree v : ℝ) = ∑ i : W, lam i * y i ^ 2 := by
    have hdeg_dot : ∑ v : W, (G.degree v : ℝ) = dotProduct oneVec (A.mulVec oneVec) := by
      simp only [dotProduct, Matrix.mulVec, oneVec, one_mul, mul_one]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold A adjMat
      split_ifs <;> simp
    rw [hdeg_dot, hspec]
    calc dotProduct oneVec ((U * Matrix.diagonal lam * star U).mulVec oneVec)
        = dotProduct oneVec (U.mulVec ((Matrix.diagonal lam).mulVec y)) := by
          simp [y, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = dotProduct (Matrix.vecMul oneVec U) ((Matrix.diagonal lam).mulVec y) :=
          Matrix.dotProduct_mulVec oneVec U _
      _ = dotProduct y ((Matrix.diagonal lam).mulVec y) := by rw [← hy_vecMul]
      _ = ∑ i : W, lam i * y i ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : W => |lam i|)
    Finset.univ_nonempty
  have hsum_le : ∑ v : W, (G.degree v : ℝ) ≤ |lam i₀| * (Fintype.card W : ℝ) := by
    rw [hquad, ← hnorm_y, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : lam i ≤ |lam i| := le_abs_self _
    have h2 : |lam i| ≤ |lam i₀| := hi₀ i (Finset.mem_univ i)
    have h3 : lam i ≤ |lam i₀| := le_trans h1 h2
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have hpow_le : (∑ v : W, (G.degree v : ℝ)) ^ (2 * k) ≤
      (|lam i₀| * (Fintype.card W : ℝ)) ^ (2 * k) :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hsum_le (2 * k)
  have habs_pow : |lam i₀| ^ (2 * k) = lam i₀ ^ (2 * k) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  have hsingle_le : lam i₀ ^ (2 * k) ≤ ∑ i : W, lam i ^ (2 * k) := by
    refine Finset.single_le_sum (f := fun i : W => lam i ^ (2 * k)) (fun i _ => ?_)
      (Finset.mem_univ i₀)
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) k
  rw [htrace]
  calc (∑ v : W, (G.degree v : ℝ)) ^ (2 * k)
      ≤ (|lam i₀| * (Fintype.card W : ℝ)) ^ (2 * k) := hpow_le
    _ = |lam i₀| ^ (2 * k) * (Fintype.card W : ℝ) ^ (2 * k) := mul_pow _ _ _
    _ = lam i₀ ^ (2 * k) * (Fintype.card W : ℝ) ^ (2 * k) := by rw [habs_pow]
    _ ≤ (∑ i : W, lam i ^ (2 * k)) * (Fintype.card W : ℝ) ^ (2 * k) :=
        mul_le_mul_of_nonneg_right hsingle_le (by positivity)

end EvenCycleHelpers

variable {V W : Type*}

theorem sidorenko_conjecture.variants.even_cycle (k : ℕ) (hk : 2 ≤ k)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^
        ((cycleGraph (2 * k)).edgeFinset.card) ≤
      homDensity (cycleGraph (2 * k)) G := by
  change ((homCount (completeGraph (Fin 2)) G : ℝ) /
      (Fintype.card W : ℝ) ^ (Fintype.card (Fin 2))) ^
        ((cycleGraph (2 * k)).edgeFinset.card) ≤
      (homCount (cycleGraph (2 * k)) G : ℝ) /
        (Fintype.card W : ℝ) ^ (Fintype.card (Fin (2 * k)))
  rw [card_edgeFinset_cycleGraph_even k hk]
  set N : ℕ := Fintype.card W with hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hLbase : (homCount (completeGraph (Fin 2)) G : ℝ) /
      (N : ℝ) ^ (Fintype.card (Fin 2)) =
      (∑ v : W, (G.degree v : ℝ)) / (N : ℝ) ^ 2 := by
    rw [homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset,
      ← G.sum_degrees_eq_twice_card_edges]
    simp only [Fintype.card_fin]
    push_cast
    ring
  have hR : (homCount (cycleGraph (2 * k)) G : ℝ) /
      (N : ℝ) ^ (Fintype.card (Fin (2 * k))) =
      Matrix.trace ((adjMat G) ^ (2 * k)) / (N : ℝ) ^ (2 * k) := by
    rw [trace_adjMat_pow_eq_homCount_cycleGraph G (2 * k) (by omega), Fintype.card_fin]
  rw [hLbase, hR, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hspec := spectral_even_power_bound G k
  rw [← hN] at hspec
  calc (∑ v : W, (G.degree v : ℝ)) ^ (2 * k) * (N : ℝ) ^ (2 * k)
      ≤ (Matrix.trace ((adjMat G) ^ (2 * k)) * (N : ℝ) ^ (2 * k)) * (N : ℝ) ^ (2 * k) :=
        mul_le_mul_of_nonneg_right hspec (by positivity)
    _ = Matrix.trace ((adjMat G) ^ (2 * k)) * ((N : ℝ) ^ 2) ^ (2 * k) := by
        rw [mul_assoc, ← pow_add, ← pow_mul]
        congr 2
        ring

end OpenProofs.SidorenkoConjecture
