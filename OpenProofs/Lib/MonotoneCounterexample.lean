import FormalConjectures.ErdosProblems.«1026»
/-!
# Sharp examples for weighted monotone subsequences

Reverse the order within each of k consecutive blocks of length k. Increasing
subsequences inject into the block indices; decreasing subsequences inject into
the positions within blocks. Assigning distinct weights in [1, 1 + delta] makes
every monotone sum at most k(1 + delta), while the total is at least k squared.
This implements the classical block-reversal construction independently.
-/
open Finset Filter Erdos1026
namespace OpenProofs.Lib.MonotoneCounterexample

def reverseBlocks (k : ℕ) (i : Fin (k * k)) : Fin (k * k) :=
  finProdFinEquiv (i.divNat, i.modNat.rev)

theorem reverseBlocks_injective (k : ℕ) : Function.Injective (reverseBlocks k) := by
  intro i j hij
  have h := finProdFinEquiv.injective hij
  have hdiv : i.divNat = j.divNat := congrArg Prod.fst h
  have hmod : i.modNat = j.modNat := Fin.rev_injective (congrArg Prod.snd h)
  exact finProdFinEquiv.symm.injective (Prod.ext hdiv hmod)

theorem index_decomposition {k : ℕ} (i : Fin (k * k)) :
    i.val = i.modNat.val + k * i.divNat.val := by
  exact (congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)).symm

theorem monotone_card_bound {k : ℕ} (I : Finset (Fin (k * k)))
    (hI : MonotoneOn (fun i => (reverseBlocks k i).val) (I : Set (Fin (k * k)))) :
    I.card ≤ k := by
  have hinj : Set.InjOn (fun i : Fin (k * k) => i.divNat) I := by
    intro a ha b hb hab
    wlog hle : a ≤ b generalizing a b
    · exact (this hb ha hab.symm (le_of_not_ge hle)).symm
    have hr := hI ha hb hle
    have hd := congrArg (fun i : Fin k => k * i.val) hab
    have haeq := index_decomposition a
    have hbeq := index_decomposition b
    have har := a.modNat.is_lt
    have hbr := b.modNat.is_lt
    have hab' : a.val ≤ b.val := hle
    change a.modNat.rev.val + k * a.divNat.val ≤ b.modNat.rev.val + k * b.divNat.val at hr
    simp only [Fin.val_rev] at hr
    dsimp only at hd
    apply Fin.ext
    omega
  simpa using card_le_card_of_injOn (fun i : Fin (k * k) => i.divNat)
    (t := univ) (fun _ _ => mem_univ _) hinj

theorem antitone_card_bound {k : ℕ} (I : Finset (Fin (k * k)))
    (hI : AntitoneOn (fun i => (reverseBlocks k i).val) (I : Set (Fin (k * k)))) :
    I.card ≤ k := by
  have hinj : Set.InjOn (fun i : Fin (k * k) => i.modNat) I := by
    intro a ha b hb hab
    wlog hle : a ≤ b generalizing a b
    · exact (this hb ha hab.symm (le_of_not_ge hle)).symm
    have hr := hI ha hb hle
    have hd := congrArg Fin.val hab
    have haeq := index_decomposition a
    have hbeq := index_decomposition b
    have har := a.modNat.is_lt
    have hbr := b.modNat.is_lt
    have hab' : a.val ≤ b.val := hle
    change b.modNat.rev.val + k * b.divNat.val ≤ a.modNat.rev.val + k * a.divNat.val at hr
    simp only [Fin.val_rev] at hr
    dsimp only at hd
    apply Fin.ext
    omega
  simpa using card_le_card_of_injOn (fun i : Fin (k * k) => i.modNat)
    (t := univ) (fun _ _ => mem_univ _) hinj


theorem upper_example (k : ℕ) (hk : 0 < k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x : Fin (k * k) → ℝ, Function.Injective x ∧ (∀ i, 0 < x i) ∧
      ((k * k : ℕ) : ℝ) ≤ (∑ i, x i) ∧
      ∀ S ∈ monotonicSubsequenceSums x, S ≤ (k : ℝ) * (1 + δ) := by
  classical
  let a : ℝ := δ / ((k * k : ℕ) : ℝ)
  have hK : 0 < ((k * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hk
  have ha : 0 < a := div_pos hδ hK
  let x (i : Fin (k * k)) : ℝ := 1 + a * ((reverseBlocks k i).val : ℝ)
  have horder : ∀ i j, x i ≤ x j ↔ (reverseBlocks k i).val ≤ (reverseBlocks k j).val := by
    intro i j
    simp only [x, add_le_add_iff_left, mul_le_mul_iff_right₀ ha, Nat.cast_le]
  have hlow : ∀ i, 1 ≤ x i := by
    intro i
    have := mul_nonneg ha.le (Nat.cast_nonneg (reverseBlocks k i).val : (0 : ℝ) ≤ _)
    dsimp [x]
    linarith
  have hupp : ∀ i, x i ≤ 1 + δ := by
    intro i
    have hr : ((reverseBlocks k i).val : ℝ) ≤ ((k * k : ℕ) : ℝ) := by
      exact_mod_cast (reverseBlocks k i).is_lt.le
    have hm := mul_le_mul_of_nonneg_left hr ha.le
    have hmul : a * ((k * k : ℕ) : ℝ) = δ := div_mul_cancel₀ δ hK.ne'
    dsimp [x]
    linarith
  refine ⟨x, ?_, (fun i => lt_of_lt_of_le zero_lt_one (hlow i)), ?_, ?_⟩
  · intro i j hij
    apply reverseBlocks_injective k
    apply Fin.ext
    exact le_antisymm ((horder i j).mp hij.le) ((horder j i).mp hij.ge)
  · calc
      _ = ∑ _ : Fin (k * k), (1 : ℝ) := by simp
      _ ≤ ∑ i, x i := sum_le_sum (fun i _ => hlow i)
  · intro S hS
    obtain ⟨I, hI, rfl⟩ := hS
    have hcard : I.card ≤ k := by
      rcases hI with hI | hI
      · exact monotone_card_bound I (fun i hi j hj hij => (horder i j).mp (hI hi hj hij))
      · exact antitone_card_bound I (fun i hi j hj hij => (horder j i).mp (hI hi hj hij))
    calc
      _ ≤ ∑ _ ∈ I, (1 + δ) := sum_le_sum (fun i _ => hupp i)
      _ = (I.card : ℝ) * (1 + δ) := by simp [mul_add]
      _ ≤ (k : ℝ) * (1 + δ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)


theorem admissible_le_one : 1 ∈ upperBounds admissibleConstants := by
  intro c hc
  by_contra! hlarge
  let δ := (c - 1) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc δ hδ)
  let k := N + 1
  have hk : 0 < k := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hNk : N ≤ k * k := by dsimp [k]; nlinarith
  obtain ⟨x, hx, hpos, htotal, hupper⟩ := upper_example k hk δ hδ
  obtain ⟨S, hS, hbound⟩ := hN (k * k) hNk x hx hpos
  have hsqrt : Real.sqrt ((k * k : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_mul, ← pow_two, Real.sqrt_sq hkR.le]
  rw [hsqrt] at hbound
  have hcoef : 0 ≤ (c - δ) / (k : ℝ) := by
    apply div_nonneg _ hkR.le
    dsimp [δ]
    linarith
  have hscale : (c - δ) / (k : ℝ) * ((k * k : ℕ) : ℝ) = (c - δ) * (k : ℝ) := by
    rw [Nat.cast_mul]
    field_simp
  have hlower : (c - δ) * (k : ℝ) ≤ S := by
    rw [← hscale]
    exact (mul_le_mul_of_nonneg_left htotal hcoef).trans hbound
  have hu := hupper S hS
  have hc' : c - δ ≤ 1 + δ := by nlinarith
  dsimp [δ] at hc'
  linarith

end OpenProofs.Lib.MonotoneCounterexample


