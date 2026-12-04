import OpenProofs.Lib.Erdos123Inverse
import OpenProofs.Lib.Erdos123Budget

/-! Positivity of the Fourier count gives an interval of consecutive subset sums. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset Filter

theorem at_scale {ε η : ℝ} {G S N n : ℕ} (hε : ε ≤ 1)
    (hG : 0 < G) (hη : 0 < η) (hη' : η ≤ 1/100)
    (inv : ∀ α : ℝ, energy ε (2^(G*N)) α < (G:ℝ)*N →
      ∃ Q : ℚ, Q.den ≤ S ∧ |α-(Q:ℝ)| * (2^(G*N):ℕ) < η ∧
      (Q.den ≠ 1 → (N:ℝ)/8*η^2 ≤ energy ε (2^(G*N)) α))
    (budget : let K := (G*N+2)^3
      (((2*S+1)*(S+1)*(4*K+5):ℕ):ℝ)*Real.exp (-(η^2/4)*N) +
        (((2*K+1)*2^(G*N):ℕ):ℝ)*Real.exp (-2*G*N) < 1)
    (hn : n ≤ (band ε (2^(G*N))).sum id)
    (hcentre : |(((band ε (2^(G*N))).sum id : ℕ):ℝ)-2*n| ≤ 15*(2^(G*N):ℕ)) :
    rep ε (2^(G*N)) n := by
  classical
  let Y := 2^(G*N)
  let K := (G*N+2)^3
  let B := band ε Y
  let M := B.sum id + 1
  let _ : NeZero M := ⟨Nat.succ_ne_zero _⟩
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hK : B.card ≤ K := band_card (G*N)
  have hx (x : ℕ) (hx : x ∈ B) : x ≤ 2*Y := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)
  have hM : M ≤ (2*K+1)*Y := by
    have ht := B.sum_le_card_nsmul id (2*Y) hx
    change B.sum id ≤ B.card*(2*Y) at ht
    have := Nat.mul_le_mul_right (2*Y) hK
    dsimp [M]; nlinarith
  let main := (univ : Finset (ZMod M)).filter (fun k => |freq k| * Y ≤ 1/100)
  let sec := arcs M K S
  let e := Real.exp (-(η^2/4)*N)
  let g := Real.exp (-2*G*N)
  have hge : g ≤ e := by
    have hη2 := mul_self_le_mul_self hη.le hη'
    have h1 : (1:ℝ) ≤ G := by exact_mod_cast hG
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg (α:=ℝ) N)
    nlinarith
  have hh (k : ZMod M) (hk : k ∉ main) :
      |term B n (freq k)| ≤ g ∨ (k ∈ sec ∧ |term B n (freq k)| ≤ e) := by
    by_cases hbig : (G:ℝ)*N ≤ energy ε Y (freq k)
    · left
      apply (term_decay B n _).trans (Real.exp_le_exp.mpr ?_)
      change -2*energy ε Y (freq k) ≤ -2*G*N
      linarith
    · obtain ⟨Q,hden,hnear,hdec⟩ := inv (freq k) (lt_of_not_ge hbig)
      have hQ : Q.den ≠ 1 := by
        intro hd
        have hz := (close_centre hY hη' hnear).2 hd
        rw [hz,Rat.cast_zero,sub_zero] at hnear
        exact hk (mem_filter.mpr ⟨mem_univ _,hnear.le.trans hη'⟩)
      refine Or.inr ⟨mem_arcs hY hη' hnear hden hM,?_⟩
      apply (term_decay B n _).trans (Real.exp_le_exp.mpr ?_)
      change -2*energy ε Y (freq k) ≤ -(η^2/4)*N
      linarith [hdec hQ]
  have hpos : 0 < ∑ k : ZMod M, term B n (freq k) := by
    refine positive_of_errors (e:=e) (g:=g) main sec (0 : ZMod M) ?_ ?_ ?_ (Real.exp_pos _).le
      (Real.exp_pos _).le ?_ ?_ ?_
    · simp [main,freq]
    · simp [freq,term_zero]
    · intro k hk
      exact term_near_zero hx hcentre (mem_filter.mp hk).2
    · intro i _ hi
      exact (hh i hi).elim (fun h => h.trans hge) And.right
    · intro i hsec hi
      exact (hh i hi).resolve_right (fun h => hsec h.1)
    · rw [ZMod.card]
      apply lt_of_le_of_lt _ budget
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast arcs_card (M:=M) K S) (Real.exp_pos _).le
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (Real.exp_pos _).le
  obtain ⟨D,hD,hs⟩ := represent_of_positive (Nat.lt_succ_self _) (Nat.lt_succ_of_le hn) hpos
  exact ⟨D,fun x hx => (band_mem hε).mp (hD hx), hs⟩

theorem initial_intervals : baseIntervals := by
  intro ε hε he Ymin
  have he' : ε ≤ 1 := by linarith
  obtain ⟨G,S,η,hG,hη,hη',hinv⟩ := inverse_estimate hε he'
  have hc : 0 < η^2/4 := by positivity
  have hc' : η^2/4 ≤ 1 := by nlinarith [mul_self_le_mul_self hη.le hη']
  have hbudget := exponential_budget G S hG hc hc'
  obtain ⟨T,hT⟩ := eventually_atTop.mp (abundant_eventually hε)
  obtain ⟨N,hI,hB,hN⟩ := (hinv.and (hbudget.and (eventually_ge_atTop (max T Ymin)))).exists
  let Y := 2^(G*N)
  let B := band ε Y
  have hNY : N ≤ Y := by
    exact (Nat.le_mul_of_pos_left N hG).trans (show G*N < 2^(G*N) from Nat.lt_two_pow_self).le
  have hpos : 0 < Y := by dsimp [Y]; positivity
  obtain ⟨F,hF,hs⟩ := hT Y (by omega)
  have hsub : F ⊆ B := fun x hx => (band_mem he').mpr ⟨(hs x hx).1,(hs x hx).2.1,(hs x hx).2.2.1⟩
  have hsum : 30*Y ≤ B.sum id := by
    apply (Nat.mul_le_mul_right Y (hF.trans (card_le_card hsub))).trans
    exact B.card_nsmul_le_sum id Y (fun x hx => ((band_mem he').mp hx).2.1)
  refine ⟨Y,by omega,B.sum id/2-7*Y,?_⟩
  intro n hn1 hn2
  apply at_scale he' hG hη hη' hI hB
  · change n ≤ B.sum id
    omega
  · change |((B.sum id:ℕ):ℝ)-2*n| ≤ 15*Y
    rw [abs_le]
    constructor
    · exact_mod_cast (show -(15*(Y:ℤ)) ≤ ((B.sum id:ℕ):ℤ)-2*n by omega)
    · exact_mod_cast (show ((B.sum id:ℕ):ℤ)-2*n ≤ 15*(Y:ℤ) by omega)

end OpenProofs.Lib.Erdos123Snug
