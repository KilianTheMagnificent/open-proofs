import FormalConjectures.ErdosProblems.«290»

/-! Common-denominator obstructions and strict denominator reduction. -/
namespace OpenProofs.Lib.HarmonicDenominatorDrop
open Finset

noncomputable def hd_lcm (S : Finset ℕ) : ℕ := S.lcm id
noncomputable def hd_num (S : Finset ℕ) : ℕ := ∑ i ∈ S, hd_lcm S / i

lemma hd_lcm_pos (S : Finset ℕ) (hpos : ∀ i ∈ S, 0 < i) : 0 < hd_lcm S := by
  apply Nat.pos_of_ne_zero
  rw [hd_lcm,Finset.lcm_ne_zero_iff]
  intro i hi
  exact (hpos i hi).ne'

lemma hd_prime_power (S : Finset ℕ) (p e : ℕ) (hp : p.Prime)
    (hpos : ∀ i ∈ S, 0 < i) (hq : p^e ∈ S)
    (hbound : ∀ i ∈ S, i < 2*p^e) :
    (hd_lcm S).factorization p = e ∧
    (¬p ∣ hd_lcm S / p^e) ∧
    (∀ i ∈ S, i ≠ p^e → p ∣ hd_lcm S / i) ∧
    ¬p ∣ hd_num S := by
  let L := hd_lcm S
  have hLpos : 0 < L := hd_lcm_pos S hpos
  have hiD : ∀ i ∈ S, i ∣ L := fun i hi => Finset.dvd_lcm hi
  have hqpos : 0 < p^e := pow_pos hp.pos _
  have hifac : ∀ i ∈ S, i.factorization p ≤ e := by
    intro i hi
    by_contra hh
    have hd : p^(e+1) ∣ i :=
      (hp.pow_dvd_iff_le_factorization (hpos i hi).ne').mpr (by omega)
    have hlo := Nat.le_of_dvd (hpos i hi) hd
    have hhi := hbound i hi
    have htwo := Nat.mul_le_mul_right (p^e) hp.two_le
    rw [pow_succ] at hlo
    nlinarith
  have hfac : L.factorization p = e := by
    change (S.lcm id).factorization p = e
    rw [Finset.factorization_lcm (f := id) (s := S) (fun i hi => (hpos i hi).ne') p]
    apply Nat.le_antisymm
    · exact Finset.sup_le hifac
    · have hh := Finset.le_sup (f := fun i => i.factorization p) hq
      simpa [hp.factorization_pow] using hh
  have hqD : p^e ∣ L := hiD _ hq
  have hqnd : ¬p ∣ L/p^e := by
    rw [hp.dvd_iff_one_le_factorization
      ((Nat.div_pos (Nat.le_of_dvd hLpos hqD) hqpos).ne'),
      Nat.factorization_div hqD,Finsupp.tsub_apply,hfac]
    simp [hp.factorization_pow]
  have hrest : ∀ i ∈ S, i ≠ p^e → p ∣ L/i := by
    intro i hi hneq
    have hi0 := (hpos i hi).ne'
    have hnot : ¬p^e ∣ i := by
      rintro ⟨j,hj⟩
      have hmin := hpos i hi
      have hmax := hbound i hi
      have hj1 : j = 1 := by nlinarith
      simp only [hj1,mul_one] at hj
      exact hneq hj
    have hif : i.factorization p < e := by
      rw [hp.pow_dvd_iff_le_factorization hi0] at hnot
      omega
    rw [hp.dvd_iff_one_le_factorization
      ((Nat.div_pos (Nat.le_of_dvd hLpos (hiD i hi)) (hpos i hi)).ne'),
      Nat.factorization_div (hiD i hi),Finsupp.tsub_apply,hfac]
    omega
  refine ⟨hfac,hqnd,hrest,?_⟩
  intro hA
  change p ∣ ∑ i ∈ S, L/i at hA
  have hs : p ∣ ∑ i ∈ S.erase (p^e), L/i := by
    apply dvd_sum
    intro i hi
    obtain ⟨hne,hiS⟩ := mem_erase.mp hi
    exact hrest i hiS hne
  rw [←Finset.add_sum_erase S (fun i => L/i) hq] at hA
  exact hqnd ((Nat.dvd_add_left hs).mp hA)

lemma hd_ratio_den (A L : ℕ) (hL : 0 < L) :
    ((A : ℚ)/L).den = L / Nat.gcd A L := by
  rw [Rat.natCast_div_eq_divInt,Rat.den_divInt]
  simp [hL.ne',Nat.gcd_comm]

lemma hd_sum_ratio (S : Finset ℕ) (hpos : ∀ i ∈ S, 0 < i) :
    (∑ i ∈ S, (1 : ℚ)/i) = (hd_num S : ℚ)/hd_lcm S := by
  have hL0 : (hd_lcm S : ℚ) ≠ 0 := by exact_mod_cast (hd_lcm_pos S hpos).ne'
  rw [hd_num,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i hi
  have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (hpos i hi).ne'
  rw [Nat.cast_div (show i ∣ hd_lcm S from Finset.dvd_lcm hi) hi0]
  field_simp

lemma hd_strict_drop (A L B : ℕ) (hL : 0 < L) (hB : B ∣ L)
    (hcop : (Nat.gcd A L).Coprime B)
    (h3A : ¬3 ∣ A) (h3L : 3 ∣ L) (h3new : 3 ∣ A+L/B) :
    (((A+L/B : ℕ) : ℚ)/L).den < ((A : ℚ)/L).den := by
  let g := Nat.gcd A L
  let G := Nat.gcd (A+L/B) L
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right A hL
  have hGpos : 0 < G := Nat.gcd_pos_of_pos_right (A+L/B) hL
  have hgA : g ∣ A := Nat.gcd_dvd_left _ _
  have hgL : g ∣ L := Nat.gcd_dvd_right _ _
  have hGL : G ∣ L := Nat.gcd_dvd_right _ _
  have hgd : g ∣ L/B := by
    apply hcop.dvd_of_dvd_mul_left
    rwa [mul_comm B, Nat.div_mul_cancel hB]
  have hgG : g ∣ G := Nat.dvd_gcd (dvd_add hgA hgd) hgL
  have h3G : 3 ∣ G := Nat.dvd_gcd h3new h3L
  have h3g : Nat.Coprime 3 g := by
    apply (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
    exact fun hh => h3A (hh.trans hgA)
  have hbig : 3*g ≤ G := Nat.le_of_dvd hGpos
    (h3g.mul_dvd_of_dvd_of_dvd h3G hgG)
  have hgGlt : g < G := by omega
  rw [hd_ratio_den _ _ hL,hd_ratio_den _ _ hL]
  change L/G < L/g
  have hquotpos : 0 < L/G := Nat.div_pos (Nat.le_of_dvd hL hGL) hGpos
  have he1 := Nat.div_mul_cancel hgL
  have he2 := Nat.div_mul_cancel hGL
  by_contra hh
  have hle : L/g ≤ L/G := by omega
  have hm1 := Nat.mul_le_mul_right g hle
  have hm2 := Nat.mul_lt_mul_of_pos_left hgGlt hquotpos
  nlinarith

end OpenProofs.Lib.HarmonicDenominatorDrop

namespace OpenProofs.Lib.HarmonicDenominatorDrop
open Finset

lemma hd_main (a : ℕ) (ha : 1 ≤ a) :
    ∃ b : ℕ, a < b ∧ Erdos290.harmonicDen a (b+1) < Erdos290.harmonicDen a b := by
  let K := Nat.log 3 a + 1
  let Q := 3^K
  let B := 2*Q
  let S := Icc a (B-1)
  let L := hd_lcm S
  let A := hd_num S
  have hK : 0 < K := by dsimp [K]; omega
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hQa : a < Q := Nat.lt_pow_succ_log_self (by decide) a
  have hQ3 : 3 ≤ Q := by
    have hh : 1 ≤ 3^(Nat.log 3 a) := Nat.one_le_pow _ _ (by decide)
    dsimp [Q,K]
    rw [pow_succ]
    omega
  have hB6 : 6 ≤ B := by dsimp [B]; omega
  have hBpos : 0 < B := by omega
  have h3Q : 3 ∣ Q := dvd_pow_self 3 (by omega)
  have h3B : 3 ∣ B := dvd_mul_of_dvd_right h3Q 2
  have hSpos : ∀ i ∈ S, 0 < i := by
    intro i hi
    have hh := mem_Icc.mp hi
    omega
  have hLpos : 0 < L := hd_lcm_pos S hSpos
  have hQS : Q ∈ S := mem_Icc.mpr ⟨by omega,by dsimp [B]; omega⟩
  have h3bound : ∀ i ∈ S, i < 2*Q := by
    intro i hi
    have hh := mem_Icc.mp hi
    dsimp [B] at hh
    omega
  have hthree := hd_prime_power S 3 K (by decide) hSpos hQS h3bound
  let l := Nat.log 2 B
  let q := 2^l
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hlpos : 0 < l := Nat.log_pos (by decide) (by omega)
  have hqle : q ≤ B := Nat.pow_log_le_self 2 hBpos.ne'
  have hBlt : B < 2*q := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
    simpa only [pow_succ,mul_comm] using hh
  have hqne : q ≠ B := by
    intro he
    have hd : 3 ∣ 2^l := by change 3 ∣ q; rwa [he]
    have hh := (by decide : Nat.Prime 3).dvd_of_dvd_pow hd
    norm_num at hh
  have hqS : q ∈ S := mem_Icc.mpr ⟨by dsimp [B] at hBlt; omega,by omega⟩
  have h2bound : ∀ i ∈ S, i < 2*q := by
    intro i hi
    have hh := mem_Icc.mp hi
    omega
  have htwo := hd_prime_power S 2 l Nat.prime_two hSpos hqS h2bound
  have h2L : 2 ∣ L := by
    rw [Nat.prime_two.dvd_iff_one_le_factorization hLpos.ne',htwo.1]
    omega
  have hQL : Q ∣ L := Finset.dvd_lcm hQS
  have h2Qcop : Nat.Coprime 2 Q :=
    (by decide : Nat.Prime 3).coprime_pow_of_not_dvd (by decide)
  have hBL : B ∣ L := h2Qcop.mul_dvd_of_dvd_of_dvd h2L hQL
  have h3L : 3 ∣ L := h3Q.trans hQL
  have h2A : ¬2 ∣ A := htwo.2.2.2
  have h3A : ¬3 ∣ A := hthree.2.2.2
  have hcop : (Nat.gcd A L).Coprime B := by
    have hg2 : ¬2 ∣ Nat.gcd A L := fun hh => h2A (hh.trans (Nat.gcd_dvd_left _ _))
    have hg3 : ¬3 ∣ Nat.gcd A L := fun hh => h3A (hh.trans (Nat.gcd_dvd_left _ _))
    apply Nat.Coprime.mul_right
    · exact (Nat.prime_two.coprime_iff_not_dvd.mpr hg2).symm
    · exact (by decide : Nat.Prime 3).coprime_pow_of_not_dvd hg3
  have h3new : 3 ∣ A+L/B := by
    have hrest : 3 ∣ ∑ i ∈ S.erase Q, L/i := by
      apply dvd_sum
      intro i hi
      obtain ⟨hne,hiS⟩ := mem_erase.mp hi
      exact hthree.2.2.1 i hiS hne
    have hsplit : L/Q+(∑ i ∈ S.erase Q, L/i) = A :=
      Finset.add_sum_erase S (fun i => L/i) hQS
    obtain ⟨d,hd⟩ := hBL
    have hdB : L/B = d := by rw [hd]; exact Nat.mul_div_right _ hBpos
    have hdQ : L/Q = 2*d := by
      rw [hd]
      change (2*Q*d)/Q = 2*d
      rw [show 2*Q*d = Q*(2*d) by ring,Nat.mul_div_right _ hQpos]
    rw [hdQ] at hsplit
    have he : A+L/B = (∑ i ∈ S.erase Q, L/i)+3*d := by rw [hdB]; omega
    rw [he]
    exact dvd_add hrest (dvd_mul_right 3 d)
  have hold : harmonicBlock a (B-1) = (A : ℚ)/L := by
    change (∑ i ∈ S, (i : ℚ)⁻¹) = (A : ℚ)/L
    simpa only [one_div] using hd_sum_ratio S hSpos
  have hnext : harmonicBlock a B = harmonicBlock a (B-1)+(B : ℚ)⁻¹ := by
    have hn : B-1+1 = B := by omega
    have hc : ((B-1 : ℕ) : ℚ)+1 = (B : ℚ) := by exact_mod_cast hn
    simpa only [hn,hc] using harmonicBlock_succ_top a (B-1) (by omega)
  have hnew : harmonicBlock a B = ((A+L/B : ℕ) : ℚ)/L := by
    rw [hnext,hold]
    have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast hBpos.ne'
    have hL0 : (L : ℚ) ≠ 0 := by exact_mod_cast hLpos.ne'
    rw [Nat.cast_add,Nat.cast_div hBL hB0]
    field_simp
  refine ⟨B-1,by dsimp [B]; omega,?_⟩
  change (harmonicBlock a (B-1+1)).den < (harmonicBlock a (B-1)).den
  rw [show B-1+1 = B by omega,hnew,hold]
  exact hd_strict_drop A L B hLpos hBL hcop h3A h3L h3new

end OpenProofs.Lib.HarmonicDenominatorDrop
