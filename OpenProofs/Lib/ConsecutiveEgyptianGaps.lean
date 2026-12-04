import FormalConjectures.ErdosProblems.«287»

/-! A prime occurring exactly once obstructs a consecutive unit-fraction partition. -/
namespace OpenProofs.Lib.ConsecutiveEgyptianGaps
open Finset

lemma eg_unique_prime_obstruction (S : Finset ℕ) (p b : ℕ)
    (hp : p.Prime) (hpS : p ∈ S) (hb : b < 2*p)
    (hpos : ∀ n ∈ S, 0 < n) (hle : ∀ n ∈ S, n ≤ b)
    (hsum : ∑ n ∈ S, (1 : ℝ)/n = 1) : False := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let T := S.erase p
  have hTpos : ∀ n ∈ T, 0 < n := fun n hn => hpos n (mem_of_mem_erase hn)
  have hTprime : ∀ n ∈ T, ¬ p ∣ n := by
    intro n hn hd
    obtain ⟨hneq,hnS⟩ := mem_erase.mp hn
    obtain ⟨j,hj⟩ := hd
    have hn0 := hpos n hnS
    have hnb := hle n hnS
    have hpp := hp.pos
    have hj1 : j = 1 := by nlinarith
    simp only [hj1,mul_one] at hj
    exact hneq hj
  let B := ∏ n ∈ T, n
  let A := ∑ n ∈ T, B/n
  have hBpos : 0 < B := Finset.prod_pos hTpos
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
  have hBnd : ¬ p ∣ B := by
    intro hh
    obtain ⟨n,hn,hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hh
    exact hTprime n hn hd
  have hTsum : (∑ n ∈ T, (1 : ℝ)/n) = (A : ℝ)/B := by
    dsimp only [A]
    rw [Nat.cast_sum,Finset.sum_div]
    apply sum_congr rfl
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (hTpos n hn).ne'
    rw [Nat.cast_div (show n ∣ B from Finset.dvd_prod_of_mem _ hn) hn0]
    field_simp
  have hsplit : (1 : ℝ)/p + (A : ℝ)/B = 1 := by
    rw [←hTsum]
    exact (Finset.add_sum_erase S (fun n => (1 : ℝ)/n) hpS).trans hsum
  have heR : (B : ℝ) + p*A = p*B := by
    field_simp at hsplit
    nlinarith
  have he : B+p*A = p*B := by exact_mod_cast heR
  have hdiv : p ∣ B+p*A := by rw [he]; exact dvd_mul_right p B
  exact hBnd ((Nat.dvd_add_left (dvd_mul_right p A)).mp hdiv)

lemma eg_consecutive (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (hg : Erdos287.max_gap k s ≤ 1) :
    ∀ j (hj : j < k), s ⟨j,hj⟩ = s ⟨0,by omega⟩ + j := by
  intro j
  induction j with
  | zero => intro hj; simp
  | succ j ih =>
    intro hj
    have hi := ih (by omega)
    have hlt : s ⟨j,by omega⟩ < s ⟨j+1,hj⟩ := hs (by simp)
    have hstep : s ⟨j+1,hj⟩ - s ⟨j,by omega⟩ ≤ Erdos287.max_gap k s :=
      Finset.le_sup (f := fun i : Fin (k-1) =>
        s ⟨i.val+1,by omega⟩ - s ⟨i.val,by omega⟩) (Finset.mem_univ ⟨j,by omega⟩)
    omega

lemma eg_gap_two (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (hfirst : 1 < s ⟨0,by omega⟩)
    (hsum : ∑ i : Fin k, 1/(s i : ℝ) = 1) : 2 ≤ Erdos287.max_gap k s := by
  by_contra hgap
  have hg : Erdos287.max_gap k s ≤ 1 := by omega
  let a := s ⟨0,by omega⟩
  let b := s ⟨k-1,by omega⟩
  have ha : 2 ≤ a := hfirst
  have hform := eg_consecutive k hk s hs hg
  have hbform : b = a+(k-1) := hform (k-1) (by omega)
  have haR : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hwide : 2*a ≤ b := by
    by_contra hsmall
    have hka : k ≤ a := by omega
    have hslt : (∑ i : Fin k, (1 : ℝ)/s i) < ∑ _i : Fin k, (1 : ℝ)/a := by
      apply Finset.sum_lt_sum
      · intro i hi
        apply one_div_le_one_div_of_le haR
        exact_mod_cast (show a ≤ s i from by have hh := hform i.val i.isLt; change s i = a+i.val at hh; omega)
      · refine ⟨⟨1,by omega⟩,mem_univ _,?_⟩
        apply one_div_lt_one_div_of_lt haR
        exact_mod_cast (show a < s ⟨1,by omega⟩ from by have hh := hform 1 (by omega); omega)
    have hsle : (∑ _i : Fin k, (1 : ℝ)/a) ≤ 1 := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [←div_eq_mul_one_div]
      exact (div_le_one haR).mpr (by exact_mod_cast hka)
    linarith
  obtain ⟨p,hp,hnp,hpn⟩ := Nat.exists_prime_lt_and_le_two_mul (b/2) (by omega)
  have hpa : a ≤ p := by omega
  have hpb : p ≤ b := by omega
  have hbp : b < 2*p := by omega
  let S := Finset.univ.image s
  have hpS : p ∈ S := by
    apply mem_image.mpr
    refine ⟨⟨p-a,by omega⟩,mem_univ _,?_⟩
    have hh := hform (p-a) (by omega)
    omega
  apply eg_unique_prime_obstruction S p b hp hpS hbp
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have hh := hform i.val i.isLt; change s i = a+i.val at hh
    omega
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have hh := hform i.val i.isLt; change s i = a+i.val at hh
    omega
  · dsimp only [S]
    rw [sum_image (fun x _ y _ hxy => hs.injective hxy)]
    exact hsum

end OpenProofs.Lib.ConsecutiveEgyptianGaps
