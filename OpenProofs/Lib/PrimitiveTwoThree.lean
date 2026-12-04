import FormalConjectures.ErdosProblems.«123»
/-! An induction for primitive sums of powers of two and three. -/
namespace OpenProofs.Lib.PrimitiveTwoThree
open Finset Erdos123 Filter Submonoid
open scoped Pointwise

def pc23_smooth (n : ℕ) : Prop := ∃ i j : ℕ, n=2^i*3^j

def pc23_rep (n : ℕ) : Prop := ∃ s : Finset ℕ,
  (∀ x∈s,pc23_smooth x) ∧ IsAntichain (· ∣ ·) (s:Set ℕ) ∧ s.sum id=n

theorem pc23_positive {n : ℕ} (h : pc23_smooth n) : 0<n := by
  obtain ⟨i,j,rfl⟩ := h
  positivity

theorem pc23_double_smooth {n : ℕ} (h : pc23_smooth n) : pc23_smooth (2*n) := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨i+1,j,by rw [pow_succ]; ring⟩

theorem pc23_double_antichain (s : Finset ℕ) (hs : IsAntichain (· ∣ ·) (s:Set ℕ)) :
    IsAntichain (· ∣ ·) ((s.image (fun x => 2*x)):Set ℕ) := by
  rw [Finset.coe_image]
  exact hs.image _ (fun {_ _} h => (Nat.mul_dvd_mul_iff_left (by omega : 0<2)).mp h)

theorem pc23_double_sum (s : Finset ℕ) : (s.image (fun x => 2*x)).sum id=2*s.sum id := by
  rw [sum_image (by intro a ha b hb hab; change 2*a=2*b at hab; omega)]
  simp only [id_eq]
  rw [Finset.mul_sum]

theorem pc23_double {m : ℕ} (h : pc23_rep m) : pc23_rep (2*m) := by
  obtain ⟨s,hs,ha,hm⟩ := h
  refine ⟨s.image (fun x => 2*x),?_,pc23_double_antichain s ha,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact pc23_double_smooth (hs x hx)
  · rw [pc23_double_sum,hm]

theorem pc23_all (n : ℕ) : pc23_rep n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · subst n
      exact ⟨∅,by simp,by simp,by simp⟩
    by_cases he : n%2=0
    · have hm : n/2<n := by omega
      have hsum : 2*(n/2)=n := by omega
      rw [← hsum]
      exact pc23_double (ih (n/2) hm)
    have hnodd : n%2=1 := by omega
    let j := Nat.log 3 n
    let p := 3^j
    have hple : p≤n := Nat.pow_log_le_self 3 hz
    have hnlt : n<3*p := by
      have hh := Nat.lt_pow_succ_log_self (by omega : 1<3) n
      simpa [p,j,pow_succ,Nat.mul_comm] using hh
    have hpodd : p%2=1 := by simp [p,Nat.pow_mod]
    have hppos : 0<p := by dsimp [p]; positivity
    let m := (n-p)/2
    have heq : n=p+2*m := by dsimp [m]; omega
    have hmlt : m<n := by omega
    have hmp : m<p := by omega
    obtain ⟨s,hs,ha,hsm⟩ := ih m hmlt
    let t := s.image (fun x => 2*x)
    have hant : IsAntichain (· ∣ ·) (t:Set ℕ) := pc23_double_antichain s ha
    have hnot : p∉t := by
      intro hp
      obtain ⟨x,_,hh⟩ := mem_image.mp hp
      omega
    refine ⟨insert p t,?_,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨0,j,by simp [p]⟩
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact pc23_double_smooth (hs y hy)
    · rw [coe_insert]
      apply hant.insert
      · intro z hz _ hdiv
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        have htwo : 2∣p := dvd_trans (dvd_mul_right 2 x) hdiv
        omega
      · intro z hz _ hdiv
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        have hcop : Nat.Coprime p 2 := (by decide : Nat.Coprime 3 2).pow_left j
        have hpx : p∣x := hcop.dvd_of_dvd_mul_left hdiv
        have hxpos := pc23_positive (hs x hx)
        have hpxle := Nat.le_of_dvd hxpos hpx
        have hxle : x ≤ m := by
          rw [← hsm]
          exact single_le_sum (fun y hy => Nat.zero_le y) hx
        omega
    · rw [sum_insert hnot]
      change p+(s.image (fun x => 2*x)).sum id=n
      rw [pc23_double_sum,hsm]
      simpa using heq.symm


theorem pc23_two_three_complete : IsDComplete (↑(powers 2)*↑(powers 3)) := by
  apply Eventually.of_forall
  intro n
  obtain ⟨s,hs,ha,hn⟩ := pc23_all n
  refine ⟨s,?_,ha,hn⟩
  intro x hx
  obtain ⟨i,j,rfl⟩ := hs x hx
  exact Set.mem_mul.mpr ⟨2^i,⟨i,rfl⟩,3^j,⟨j,rfl⟩,rfl⟩

end OpenProofs.Lib.PrimitiveTwoThree
