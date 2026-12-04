import OpenProofs.Lib.Erdos123Peeling

/-! Propagation from one interval at a single scale to all large integers. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset Filter Submonoid
open scoped Pointwise

def abundant (ε : ℝ) (X : ℕ) : Prop :=
  ∃ T : Finset ℕ, 30 ≤ T.card ∧ ∀ x ∈ T, smooth x ∧ X ≤ x ∧
    (x : ℝ) < (1+ε)*X ∧ ¬5 ∣ x

theorem next_window {ε : ℝ} {W L H n : ℕ} (hw : 0 < W)
    (he : ε ≤ 1/10) (hT : abundant ε W) (hLH : L+7*W ≤ H)
    (hl : L+5*W ≤ n) (hh : n ≤ H+26*W) :
    ∃ D : Finset ℕ, (∀ x ∈ D, smooth x ∧ W ≤ x ∧ (x : ℝ) < (1+ε)*W ∧ ¬5 ∣ x) ∧
    ∃ m : ℕ, L ≤ 5*m ∧ 5*m ≤ H ∧ n = 5*m + D.sum id := by
  classical
  obtain ⟨T,hc,ht⟩ := hT
  obtain ⟨R,hRT,hR⟩ := exists_subset_card_eq (s := T) (n := 4) (by omega)
  let F := T \ R
  have hF : 26 ≤ F.card := by dsimp [F]; rw [card_sdiff_of_subset hRT,hR]; omega
  have hsmall (x : ℕ) (hx : x ∈ T) : 10*x ≤ 11*W := by
    have hr := (ht x hx).2.2.1
    have hε := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg W : 0 ≤ (W:ℝ))
    exact_mod_cast (show (10:ℝ)*x ≤ 11*W by linarith)
  have hFT : F ⊆ T := sdiff_subset
  obtain ⟨C,hCF,hlC,hhC⟩ := greedy hw (fun x hx => ⟨(ht x (hFT hx)).2.1,
    by have := hsmall x (hFT hx); omega⟩) hF hLH hl hh
  obtain ⟨D,hDR,hmod⟩ := pick_residue (le_of_eq hR.symm) (fun x hx => by
    simpa [ZMod.natCast_eq_zero_iff] using (ht x (hRT hx)).2.2.2) (n-C.sum id)
  have hcard : D.card ≤ 4 := (card_le_card hDR).trans hR.le
  have hbound : D.sum id ≤ 5*W := by
    have h := D.sum_le_card_nsmul (fun x => 10*x) (11*W) (fun x hx => hsmall x (hRT (hDR hx)))
    rw [← Finset.mul_sum] at h
    change 10 * D.sum id ≤ D.card * (11*W) at h
    have h' := Nat.mul_le_mul_right (11*W) hcard
    omega
  have hdis : Disjoint C D := disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp (hCF hx)).2 (hDR hy))
  refine ⟨C ∪ D, fun x hx => ht x (by
    rcases mem_union.mp hx with h|h
    · exact hFT (hCF h)
    · exact hRT (hDR h)), (n-C.sum id-D.sum id)/5, ?_⟩
  rw [sum_union hdis]
  change L ≤ 5*((n-C.sum id-D.sum id)/5) ∧ 5*((n-C.sum id-D.sum id)/5) ≤ H ∧
    n = 5*((n-C.sum id-D.sum id)/5) + (C.sum id + D.sum id)
  omega

def lo (U Y j : ℕ) := 5^j*(U+5*j*Y)
def hi (U Y j : ℕ) := 5^j*(U+(26*j+7)*Y)

theorem windows {ε : ℝ} {Y U : ℕ} (hY : 0 < Y) (he : ε ≤ 1/10)
    (hbase : ∀ n, U ≤ n → n ≤ U+7*Y → rep ε Y n)
    (hunits : ∀ j : ℕ, abundant ε (5^(j+1)*Y))
    (j n : ℕ) (hl : lo U Y j ≤ n) (hh : n ≤ hi U Y j) : rep ε (5^j*Y) n := by
  induction j generalizing n with
  | zero => simpa [lo,hi] using hbase n (by simpa [lo] using hl) (by simpa [hi] using hh)
  | succ j ih =>
    let W := 5^(j+1)*Y
    have hW : 0 < W := by dsimp [W]; positivity
    have hgap : 5*lo U Y j+7*W ≤ 5*hi U Y j := by
      dsimp [lo,hi,W]; rw [pow_succ]; ring_nf; omega
    have hlow : 5*lo U Y j+5*W ≤ n := by
      convert hl using 1; dsimp [lo,W]; rw [pow_succ]; ring
    have hhigh : n ≤ 5*hi U Y j+26*W := by
      convert hh using 1; dsimp [hi,W]; rw [pow_succ]; ring
    obtain ⟨D,hD,m,hm1,hm2,hn⟩ := next_window hW he (hunits j) hgap hlow hhigh
    rw [hn, show 5^(j+1)*Y = 5*(5^j*Y) by ring]
    apply combine (ih m (by omega) (by omega))
    intro x hx
    simpa [W, pow_succ, Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm, mul_assoc,mul_left_comm,mul_comm] using hD x hx

theorem window_cover (U Y : ℕ) (hY : 0 < Y) :
    ∀ᶠ n : ℕ in atTop, ∃ j, lo U Y j ≤ n ∧ n ≤ hi U Y j := by
  let J := 4*U+18
  have hOv (j : ℕ) (hj : J ≤ j) : lo U Y (j+1) ≤ hi U Y j := by
    dsimp [lo,hi]; rw [pow_succ, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h1 : 4*U+18 ≤ j := hj
    have hy : 4*U ≤ (j-18)*Y := by
      have h2 := Nat.mul_le_mul_left (j-18) (show 1 ≤ Y by omega)
      omega
    have h3 : 18 ≤ j := by omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h3
    simp at hy
    nlinarith
  have hbound (j : ℕ) : j ≤ lo U Y j := by
    have hp : 0 < 5^j := by positivity
    dsimp [lo]
    calc
      j ≤ 5*j*Y := by nlinarith [Nat.mul_le_mul_left (5*j) (show 1 ≤ Y by omega)]
      _ ≤ U+5*j*Y := Nat.le_add_left _ _
      _ ≤ _ := Nat.le_mul_of_pos_left _ hp
  apply eventually_atTop.2 ⟨lo U Y J, ?_⟩
  intro n hn
  let P := fun j => lo U Y j ≤ n
  let k := Nat.findGreatest P n
  have hk : lo U Y k ≤ n := Nat.findGreatest_spec (P := P) ((hbound J).trans hn) hn
  have hkJ : J ≤ k := Nat.le_findGreatest ((hbound J).trans hn) hn
  refine ⟨k,hk,?_⟩
  have hx : n < lo U Y (k+1) := by
    by_contra! hc
    have h := Nat.le_findGreatest (P := P) ((hbound (k+1)).trans hc) hc
    change k+1 ≤ k at h
    omega
  exact hx.le.trans (hOv k hkJ)

theorem conclude {ε : ℝ} (he : 0 < ε) (hh : ε ≤ 1/10) {U Y : ℕ}
    (hY : 0 < Y) (hbase : ∀ n, U ≤ n → n ≤ U+7*Y → rep ε Y n)
    (hunits : ∀ j : ℕ, abundant ε (5^(j+1)*Y)) :
    ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℕ, (A : Set ℕ) ⊆ ↑(powers 2)*↑(powers 3)*↑(powers 5) ∧
      Erdos123.IsSnug ε A ∧ A.sum id = n := by
  filter_upwards [window_cover U Y hY, eventually_ge_atTop 1] with n hn hp
  obtain ⟨j,hl,hr⟩ := hn
  obtain ⟨A,hA,hs⟩ := windows hY hh hbase hunits j n hl hr
  have hnA : A.Nonempty := by
    by_contra! h
    subst A
    simp only [sum_empty] at hs
    omega
  refine ⟨A,?_,⟨hnA,?_⟩,hs⟩
  · intro x hx
    obtain ⟨i,j,k,rfl⟩ := (hA x hx).1
    exact Set.mem_mul.mpr ⟨_,Set.mem_mul.mpr ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩,_,⟨k,rfl⟩,rfl⟩
  · intro x hx
    apply (hA x hx).2.2.trans_le
    gcongr
    exact_mod_cast (hA _ (min'_mem _ _)).2.1

end OpenProofs.Lib.Erdos123Snug
