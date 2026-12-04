import OpenProofs.Lib.Erdos123Counting

/-! Counting the frequencies near the finitely many rational centres. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset

theorem freq_bound {M : ℕ} [NeZero M] (k : ZMod M) : |freq k| ≤ 1/2 := by
  have h := k.valMinAbs_mem_Ioc
  have hp : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  rw [freq,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor
  · have h1 : -(M:ℝ) < (k.valMinAbs:ℝ)*2 := by exact_mod_cast h.1
    linarith
  · have h2 : (k.valMinAbs:ℝ)*2 ≤ M := by exact_mod_cast h.2
    linarith

noncomputable def box (M K : ℕ) (c : ℤ) : Finset (ZMod M) := by
  classical
  exact if h : M = 0 then ∅ else
    letI : NeZero M := ⟨h⟩
    univ.filter (fun k => k.valMinAbs ∈ Icc (c-(2*K+2:ℕ)) (c+(2*K+2:ℕ)))

theorem box_card {M : ℕ} [NeZero M] (K : ℕ) (c : ℤ) : (box M K c).card ≤ 4*K+5 := by
  classical
  let L : ℤ := (2*K+2:ℕ)
  have hh : (box M K c).card ≤ (Icc (c-L) (c+L)).card :=
    card_le_card_of_injOn ZMod.valMinAbs (by
      intro k hk; simpa [box,NeZero.ne M,L] using hk) ZMod.injective_valMinAbs.injOn
  rw [Int.card_Icc] at hh
  dsimp [L] at hh; omega

noncomputable def arcs (M K S : ℕ) : Finset (ZMod M) := by
  classical exact (Icc (-(S:ℤ)) S ×ˢ range (S+1)).biUnion (fun a =>
    box M K ⌊((a.1:ℝ)/a.2)*M⌋)

theorem arcs_card {M : ℕ} [NeZero M] (K S : ℕ) :
    (arcs M K S).card ≤ (2*S+1)*(S+1)*(4*K+5) := by
  classical
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun a _ => box_card (M:=M) K ⌊((a.1:ℝ)/a.2)*M⌋)).trans
  simp only [sum_const,card_product,Int.card_Icc,card_range,nsmul_eq_mul]
  have h : ((S:ℤ)+1- -S).toNat = 2*S+1 := by omega
  rw [h]
  exact le_rfl

theorem close_centre {M Y : ℕ} [NeZero M] {Q : ℚ} {η : ℝ} {k : ZMod M}
    (hY : 0 < Y) (hη : η ≤ 1/100) (hnear : |freq k-(Q:ℝ)| * Y < η) :
    |(Q.num:ℝ)| ≤ Q.den ∧ (Q.den = 1 → Q = 0) := by
  have h1 : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hclose : |freq k-(Q:ℝ)| < 1/100 := by
    linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (freq k-(Q:ℝ)))]
  have hQ : |(Q:ℝ)| < 1 := by
    have hh := abs_add_le ((Q:ℝ)-freq k) (freq k)
    rw [sub_add_cancel,abs_sub_comm] at hh
    linarith [freq_bound k]
  have hd : (0:ℝ) < Q.den := by exact_mod_cast Q.den_pos
  rw [Rat.cast_def,abs_div,abs_of_pos hd,div_lt_iff₀ hd,one_mul] at hQ
  refine ⟨hQ.le,fun hone => ?_⟩
  rw [hone,Nat.cast_one,abs_lt] at hQ
  have hlo : -1 < Q.num := by exact_mod_cast hQ.1
  have hhi : Q.num < 1 := by exact_mod_cast hQ.2
  have hnum : Q.num=0 := by omega
  rw [← Q.num_div_den,hnum]; simp

theorem mem_arcs {M K Y S : ℕ} [NeZero M] {Q : ℚ} {η : ℝ} {k : ZMod M}
    (hY : 0 < Y) (hη : η ≤ 1/100) (hnear : |freq k-(Q:ℝ)| * Y < η)
    (hden : Q.den ≤ S) (hM : M ≤ (2*K+1)*Y) : k ∈ arcs M K S := by
  classical
  have hnum := (close_centre hY hη hnear).1
  have hs : |Q.num| ≤ (S:ℤ) := by
    exact_mod_cast hnum.trans (show (Q.den:ℝ) ≤ S by exact_mod_cast hden)
  have hden' : Q.den ∈ range (S+1) := mem_range.mpr (by omega)
  apply mem_biUnion.mpr
  refine ⟨(Q.num,Q.den),mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hs),hden'⟩,?_⟩
  let a : ℝ := Q
  let c := ⌊a*M⌋
  change k ∈ box M K ⌊((Q.num:ℝ)/Q.den)*M⌋
  rw [← Rat.cast_def]
  have hM' : (M:ℝ) ≤ (2*(K:ℝ)+1)*Y := by exact_mod_cast hM
  have hprox : |freq k-a| *(M:ℝ) ≤ 2*K+1 := by
    calc
      _ ≤ |freq k-a| *((2*(K:ℝ)+1)*Y) := by gcongr
      _ = (|freq k-a| *Y)*(2*K+1) := by ring
      _ ≤ 1*(2*K+1) := by gcongr; linarith
      _ = _ := one_mul _
  have hp : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  have he : (freq k-a)*(M:ℝ) = k.valMinAbs-a*M := by unfold freq; field_simp
  have heabs : |freq k-a| * (M:ℝ) = |(k.valMinAbs:ℝ)-a*M| := by rw [← he,abs_mul,abs_of_pos hp]
  rw [heabs,abs_le] at hprox
  have hl := Int.floor_le (a*M)
  have hu := Int.lt_floor_add_one (a*M)
  have hlow : c-(2*K+2:ℕ) ≤ k.valMinAbs := by
    exact_mod_cast (show (c:ℝ)-(2*(K:ℝ)+2) ≤ k.valMinAbs by dsimp [c]; linarith [hprox.1])
  have hhigh : k.valMinAbs ≤ c+(2*K+2:ℕ) := by
    exact_mod_cast (show (k.valMinAbs:ℝ) ≤ (c:ℝ)+(2*(K:ℝ)+2) by dsimp [c]; linarith [hprox.2])
  simpa [box,NeZero.ne M,c,a] using And.intro hlow hhigh

end OpenProofs.Lib.Erdos123Snug
