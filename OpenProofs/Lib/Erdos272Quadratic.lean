import FormalConjectures.ErdosProblems.«272»
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The independent quadratic bound and the incidence, progression and divisor estimates used in the strong theorem. -/

section

/- Exact rational coefficients and finite telescoping tails for the two sieves. -/

open Finset

namespace OpenProofs.Lib.Erdos272Sieve

def middleSum272 : ℚ :=
  1/11^2+1/13^2+1/17^2+1/19^2+1/23^2+1/29^2+1/31^2

def badCoeff272 : ℚ := 1-768/1225 + 2/3*middleSum272 + 1/90
def oddBadCoeff272 : ℚ := 1-1024/1225 + 8/9*middleSum272 + 1/90

/-- An integer division loses less than one point at the upper end of a row. -/
theorem floorError272 (a k : Nat) (hk : 0< k) :
    (↑(a/k) : ℚ) ≤ (a:ℚ)/k ∧ (a:ℚ)/k < (↑(a/k):ℚ)+1 := by
  refine ⟨Nat.cast_div_le, (div_lt_iff₀ (by exact_mod_cast hk)).mpr ?_⟩
  exact_mod_cast (show a < (a/k+1)*k by
    have := Nat.mod_lt a hk
    have := Nat.mod_add_div a k
    rw [Nat.add_mul,one_mul,Nat.mul_comm (a/k) k]
    omega)

/-- The boundary error for one inclusion-exclusion term in an unshifted rectangle. -/
theorem floorProductError272 (a b k : Nat) (hk : 0< k) :
    let gap := (a:ℚ)/k*((b:ℚ)/k)-(↑(a/k):ℚ)*(↑(b/k):ℚ)
    0 ≤ gap ∧ gap ≤ ((a:ℚ)+b)/k := by
  obtain ⟨ha,ha'⟩ := floorError272 a k hk
  obtain ⟨hb,hb'⟩ := floorError272 b k hk
  have zA : 0≤(↑(a/k):ℚ) := Nat.cast_nonneg _
  have zB : 0≤(b:ℚ)/k := by positivity
  constructor
  · exact sub_nonneg.mpr (mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity))
  · rw [add_div]
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr ha'.le) zB,
      mul_nonneg zA (sub_nonneg.mpr hb'.le)]

theorem sieveRounding272 :
    badCoeff272 < 4007/10000 ∧ (1-badCoeff272)/2 ≥ 2995/10000 + 23/100000 ∧
    ((768:ℚ)/1225)/2 < 3136/10000 ∧ (768:ℚ)/1225 < 6271/10000 ∧
    oddBadCoeff272 < 1972/10000 ∧ (1024:ℚ)/1225 < 8362/10000 ∧
    (4/3:ℚ)*(1-badCoeff272)/2 > 3992/10000 ∧ (4/3:ℚ)*(384/1225) < 4182/10000 := by
  norm_num [badCoeff272,oddBadCoeff272,middleSum272]

/-- Each successive pair of denominators can be paid for by the drop in a reciprocal. -/
theorem primeTailStep272 {m : ℚ} (hm : 6 ≤ m) :
    1/(6*m-1)^2 + 1/(6*m+1)^2 ≤ (1/(m-1)-1/m)/18 := by
  have h₀ : 0 < 36*m*(m-1) := by nlinarith
  have h₁ : 36*m*(m-1) ≤ (6*m-1)^2 := by nlinarith
  have h₂ : 36*m*(m-1) ≤ (6*m+1)^2 := by nlinarith
  have h₃ := one_div_le_one_div_of_le h₀ h₁
  have h₄ := one_div_le_one_div_of_le h₀ h₂
  have he : (1/(m-1) - 1/m)/18 = 2/(36*m*(m-1)) := by
    field_simp [show m ≠ 0 by linarith,show m-1 ≠ 0 by linarith]
    ring
  rw [he, show (2:ℚ) = 1+1 by norm_num, add_div]
  exact add_le_add h₃ h₄

theorem finitePrimeTail272 (n : Nat) :
    (∑ i ∈ range n, (1 / (6*((i:ℚ)+6)-1)^2 + 1 / (6*((i:ℚ)+6)+1)^2)) ≤
      1/90 - 1/(18*((n:ℚ)+5)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hx := primeTailStep272 (m := (n:ℚ)+6) (by linarith [Nat.cast_nonneg (α := ℚ) n])
    have he : (1/((n:ℚ)+6-1)-1/((n:ℚ)+6))/18 =
        1/(18*((n:ℚ)+5))-1/(18*((n:ℚ)+1+5)) := by
      rw [show (n:ℚ)+6-1=n+5 by ring, show (n:ℚ)+1+5=n+6 by ring]
      field_simp [show (n:ℚ)+5 ≠ 0 by positivity,show (n:ℚ)+6 ≠ 0 by positivity]
    rw [he] at hx
    linarith

theorem reciprocalTail272 (k n : Nat) (hk : 0 < k) :
    (∑ i ∈ range n, (1:ℚ) / ((k:ℚ)+i+1)^2) ≤ 1/(k:ℚ)-1/((k:ℚ)+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    let m := (k:ℚ)+n
    have hp : 0 < m := by dsimp [m]; positivity
    have ht : 1/(m+1)^2 ≤ 1/(m*(m+1)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have he : 1/(m*(m+1)) = 1/m-1/(m+1) := by
      field_simp [hp.ne',show m+1 ≠ 0 by linarith]
      ring
    rw [he] at ht
    dsimp [m] at ht
    change _ + 1/(m+1)^2 ≤ 1/(k:ℚ)-1/((k:ℚ)+(n+1))
    rw [← add_assoc]
    linarith

theorem quartConstant272 :
    ((∑ i ∈ range 20, (1:ℚ)/((i:ℚ)+1)^2) + 1/20)/4 =
      17841899491456177/43353900793082880 := by norm_num [sum_range_succ]

end OpenProofs.Lib.Erdos272Sieve

end

section

/- A fourth-power bound for the divisor count in the two-anchor argument. -/

open Finset

namespace OpenProofs.Lib.Erdos272Divisors

def primeLoss272 (p : Nat) : Nat :=
  if p=2 then 41 else if p=3 then 10 else if p=5 then 4 else if p=7 then 3
  else if p=11 ∨ p=13 then 2 else 1

theorem primeLossPositive272 (p : Nat) : 1 ≤ primeLoss272 p := by
  simp only [primeLoss272]
  split_ifs <;> decide

theorem smallLocal272 : ∀ p : Fin 17, ∀ e : Fin 6, p.val.Prime →
    (e.val+1)^4 ≤ primeLoss272 p.val * p.val^e.val := by decide +kernel

theorem fourthStep272 {e : Nat} (h : 5 ≤ e) : (e+2)^4 ≤ 2*(e+1)^4 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have he : 2*(5+k+1)^4 = (5+k+2)^4+(k^4+20*k^3+138*k^2+356*k+191) := by ring
  omega

theorem localDivisor272 {p : Nat} (hp : p.Prime) (e : Nat) :
    (e+1)^4 ≤ primeLoss272 p*p^e := by
  by_cases big : 17 ≤ p
  · have h : e+1 ≤ 2^e := Nat.lt_two_pow_self
    calc
      (e+1)^4 ≤ (2^e)^4 := Nat.pow_le_pow_left h _
      _ = (2^4)^e := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ p^e := Nat.pow_le_pow_left (by omega) _
      _ ≤ primeLoss272 p*p^e := Nat.le_mul_of_pos_left _ (primeLossPositive272 p)
  · induction e with
    | zero => simpa using primeLossPositive272 p
    | succ e ih =>
      by_cases h : e < 5
      · exact smallLocal272 ⟨p,by omega⟩ ⟨e+1,by omega⟩ hp
      · calc
          (e+2)^4 ≤ 2*(e+1)^4 := fourthStep272 (by omega)
          _ ≤ p*(primeLoss272 p*p^e) := Nat.mul_le_mul hp.two_le ih
          _ = primeLoss272 p*p^(e+1) := by ring

theorem totalPrimeLoss272 (s : Finset Nat) : ∏ p ∈ s, primeLoss272 p ≤ 19680 := by
  let t := s ∩ range 17
  have he : ∏ p ∈ t, primeLoss272 p = ∏ p ∈ s, primeLoss272 p := by
    apply prod_subset inter_subset_left
    intro p hp hn
    have h : 17 ≤ p := by
      by_contra! small
      exact hn (mem_inter.mpr ⟨hp,mem_range.mpr small⟩)
    unfold primeLoss272
    split_ifs <;> omega
  rw [← he]
  exact (prod_le_prod_of_subset_of_one_le' (show t ⊆ range 17 from inter_subset_right)
    (fun p _ _ => primeLossPositive272 p)).trans (by decide +kernel)

theorem divisorFourth272 {n : Nat} (hn : n ≠ 0) : n.divisors.card^4 ≤ 20736*n := by
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (primeLoss272 p * p^(n.factorization p)) :=
      prod_le_prod' (fun p hp => localDivisor272 (Nat.prime_of_mem_primeFactors hp) _)
    _ = (∏ p ∈ n.primeFactors, primeLoss272 p)*n := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ 20736*n := Nat.mul_le_mul_right _ ((totalPrimeLoss272 _).trans (by decide))

end OpenProofs.Lib.Erdos272Divisors

end

section

/- Finite maxima and the family of triples through the first point. -/

open Finset
open Erdos272

namespace OpenProofs.Lib.Erdos272AP

theorem cardinalitiesBounded272 (N : ℕ) :
    BddAbove {#A | (A : Finset (Finset ℕ)) (_ : IsArithInterSet N A)} := by
  refine ⟨((Icc 1 N).powerset).card, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact card_le_card hA.1

theorem maximalFamily272 (N : ℕ) :
    ∃ A : Finset (Finset ℕ), IsArithInterSet N A ∧ #A = maxArithInterCard N := by
  have h : (0 : ℕ) ∈ {#A | (A : Finset (Finset ℕ)) (_ : IsArithInterSet N A)} :=
    ⟨∅, by simp [IsArithInterSet], rfl⟩
  obtain ⟨A, ha, he⟩ := Nat.sSup_mem ⟨_, h⟩ (cardinalitiesBounded272 N)
  exact ⟨A, ha, he⟩

theorem smallIntersectionAP272 {s : Finset ℕ} (hp : 0 < #s) (hu : #s ≤ 2) :
    ∃ l > 0, (s : Set ℕ).IsAPOfLength l := by
  rcases (show #s = 1 ∨ #s = 2 by omega) with h | h
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h
    exact ⟨1, by decide, Set.IsAPOfLength.one.mpr ⟨a, coe_singleton a⟩⟩
  · obtain ⟨x, y, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨2, by decide, by simpa using Nat.isAPOfLength_pair h⟩
    · exact ⟨2, by decide, by simpa [Set.pair_comm] using Nat.isAPOfLength_pair h⟩

def tripleFamily272 (N : ℕ) : Finset (Finset ℕ) :=
  ((Icc 2 N).powersetCard 2).image (insert 1)

theorem tripleFamilyMember272 {N : ℕ} {s : Finset ℕ} (hs : s ∈ tripleFamily272 N) :
    1 ∈ s ∧ #s = 3 ∧ s ⊆ Icc 1 (max 1 N) := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
  have h1 : 1 ∉ t := fun h => by have := (mem_Icc.mp (hsub h)).1; omega
  refine ⟨mem_insert_self .., by simp [h1, hcard], ?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · simp
  · have := mem_Icc.mp (hsub hx)
    exact mem_Icc.mpr (by omega)

theorem tripleFamilyAdmissible272 {N : ℕ} (hn : 1 ≤ N) :
    IsArithInterSet N (tripleFamily272 N) := by
  constructor
  · intro s hs
    exact mem_powerset.mpr (by simpa [max_eq_right hn] using (tripleFamilyMember272 hs).2.2)
  · intro s hs t ht hne
    obtain ⟨h1, hcard, _⟩ := tripleFamilyMember272 hs
    obtain ⟨h2, hcard', _⟩ := tripleFamilyMember272 ht
    apply smallIntersectionAP272 (card_pos.mpr ⟨1, mem_inter.mpr ⟨h1,h2⟩⟩)
    by_contra! h
    have hge : 3 ≤ #(s ∩ t) := by omega
    exact hne ((eq_of_subset_of_card_le inter_subset_left (hcard ▸ hge)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (hcard' ▸ hge)))

theorem tripleFamilySize272 (N : ℕ) : #(tripleFamily272 N) = (N - 1).choose 2 := by
  unfold tripleFamily272
  rw [card_image_of_injOn, card_powersetCard, Nat.card_Icc]
  · congr 1
  · intro a ha b hb he
    have h (s : Finset ℕ) (hs : s ∈ (Icc 2 N).powersetCard 2) : 1 ∉ s := by
      intro h1
      have := (mem_Icc.mp ((mem_powersetCard.mp hs).1 h1)).1
      omega
    simpa [h a ha, h b hb] using congrArg (fun s : Finset ℕ => s.erase 1) he

theorem chooseLower272 {N : ℕ} (hn : 1 ≤ N) :
    (N - 1).choose 2 ≤ maxArithInterCard N := by
  rw [← tripleFamilySize272]
  exact le_csSup (cardinalitiesBounded272 N) ⟨_, tripleFamilyAdmissible272 hn, rfl⟩

end OpenProofs.Lib.Erdos272AP

end

section

/- Arithmetic hulls inside a progression, and uniqueness of a witness to a missing hull point. -/

open Finset Erdos272

namespace OpenProofs.Lib.Erdos272Hull

def hullStep272 (T : Finset ℕ) (h : T.Nonempty) :=
  T.gcd (fun x => x - T.min' h)

def arithHull272 (T : Finset ℕ) (h : T.Nonempty) : Finset ℕ :=
  (Icc (T.min' h) (T.max' h)).filter (fun x => hullStep272 T h ∣ x - T.min' h)

theorem subsetHull272 (T : Finset ℕ) (h : T.Nonempty) : T ⊆ arithHull272 T h := by
  intro x hx
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨T.min'_le _ hx,T.le_max' _ hx⟩,gcd_dvd hx⟩

theorem positiveHullStep272 {T : Finset ℕ} (h : T.Nonempty) (h₂ : 2 ≤ #T) :
    0 < hullStep272 T h := by
  by_contra! hz
  have hz' : hullStep272 T h = 0 := by omega
  have sub : T ⊆ {T.min' h} := by
    intro x hx
    have hd : hullStep272 T h ∣ x - T.min' h := gcd_dvd hx
    rw [hz', zero_dvd_iff] at hd
    simpa only [mem_singleton] using le_antisymm (Nat.le_of_sub_eq_zero hd) (T.min'_le x hx)
  have hcard := card_le_card sub
  simp at hcard
  omega

theorem stepDividesDiff272 {P : Set ℕ} {l : ℕ∞} {a d x y : ℕ}
    (hp : P.IsAPOfLengthWith l a d) (hx : x ∈ P) (hy : y ∈ P) : d ∣ y-x := by
  rw [hp.eq] at hx hy
  obtain ⟨i, _, rfl⟩ := hx
  obtain ⟨j, _, rfl⟩ := hy
  simp only [nsmul_eq_mul, Nat.cast_id, Nat.add_sub_add_left]
  exact ⟨j-i, by rw [Nat.mul_sub, Nat.mul_comm d j, Nat.mul_comm d i]⟩

theorem intermediatePoint272 {P : Set ℕ} {l : ℕ∞} {a d x y z : ℕ}
    (hp : P.IsAPOfLengthWith l a d) (hx : x ∈ P) (hy : y ∈ P)
    (hxz : x ≤ z) (hzy : z ≤ y) (hd : d ∣ z-x) : z ∈ P := by
  obtain ⟨k, hk⟩ := hd
  have he : z = x + d*k := by omega
  by_cases h0 : d = 0
  · simpa [he, h0] using hx
  rw [hp.eq] at hx hy ⊢
  obtain ⟨i, _, hxi⟩ := hx
  obtain ⟨j, hj, hyj⟩ := hy
  simp only [nsmul_eq_mul, Nat.cast_id] at hxi hyj
  have he' : a + (i+k)*d = z := by rw [Nat.add_mul, ← Nat.add_assoc, hxi, Nat.mul_comm k d, ← he]
  have him : (i+k)*d ≤ j*d := by omega
  have hij : i+k ≤ j := Nat.le_of_mul_le_mul_right him (by omega)
  exact ⟨i+k, lt_of_le_of_lt (by exact_mod_cast hij) hj, by simpa only [nsmul_eq_mul, Nat.cast_id] using he'⟩

theorem hullInProgression272 {T : Finset ℕ} (h : T.Nonempty) {P : Set ℕ} {l : ℕ∞}
    (hp : P.IsAPOfLength l) (hs : (T : Set ℕ) ⊆ P) : (arithHull272 T h : Set ℕ) ⊆ P := by
  obtain ⟨a,d,had⟩ := hp
  have hlo := hs (T.min'_mem h)
  have hhi := hs (T.max'_mem h)
  have hd : d ∣ hullStep272 T h := dvd_gcd (fun x hx => stepDividesDiff272 had hlo (hs hx))
  intro z hz
  obtain ⟨hi,hdiv⟩ := mem_filter.mp hz
  exact intermediatePoint272 had hlo hhi (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (hd.trans hdiv)

theorem privateWitness272 {N : ℕ} {F : Finset (Finset ℕ)} (hf : IsArithInterSet N F)
    {S S' T : Finset ℕ} (h : T.Nonempty) (hS : S ∈ F) (hS' : S' ∈ F)
    (ht : T ⊆ S) (ht' : T ⊆ S') (bad : ¬ arithHull272 T h ⊆ S) : S = S' := by
  by_contra hn
  obtain ⟨_,_,hp⟩ := hf.2 hS hS' hn
  have hsub : (T : Set ℕ) ⊆ ↑(S ∩ S') := fun x hx => mem_inter.mpr ⟨ht hx,ht' hx⟩
  exact bad (fun _ hx => (mem_inter.mp (hullInProgression272 h hp hsub hx)).1)

end OpenProofs.Lib.Erdos272Hull

end

section

/- The explicit finite grid corresponding to the arithmetic hull. -/

open Finset OpenProofs.Lib.Erdos272Hull

namespace OpenProofs.Lib.Erdos272Grid

def natGrid272 (a d k : ℕ) : Finset ℕ := (range k).image (fun i => a+i*d)

theorem gridCard272 {a d k : ℕ} (hd : 0 < d) : #(natGrid272 a d k) = k := by
  have hi : Function.Injective (fun i : ℕ => a+i*d) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  simp [natGrid272, card_image_of_injective _ hi]

theorem gridIsAP272 {a d k : ℕ} (hd : 0 < d) :
    (natGrid272 a d k : Set ℕ).IsAPOfLengthWith k a d := by
  constructor
  · simp [gridCard272 hd]
  · ext z
    simp [natGrid272]

theorem hullGrid272 {T : Finset ℕ} (hn : T.Nonempty) (h : 2 ≤ #T) :
    arithHull272 T hn = natGrid272 (T.min' hn) (hullStep272 T hn)
      ((T.max' hn - T.min' hn) / hullStep272 T hn + 1) := by
  let a := T.min' hn
  let b := T.max' hn
  let d := hullStep272 T hn
  have hd : 0 < d := positiveHullStep272 hn h
  have hab : a ≤ b := T.min'_le_max' hn
  ext z
  change z ∈ (Icc a b).filter (fun x => d ∣ x-a) ↔ z ∈ (range ((b-a)/d+1)).image (fun i => a+i*d)
  simp only [mem_filter, mem_Icc, mem_image, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,q,hq⟩
    have he : q*d = z-a := by rw [hq,Nat.mul_comm]
    exact ⟨q,(Nat.le_div_iff_mul_le hd).mpr (by omega),by omega⟩
  · rintro ⟨q,hq,rfl⟩
    have := (Nat.le_div_iff_mul_le hd).mp hq
    refine ⟨⟨by omega, by omega⟩,q,?_⟩
    simp [Nat.mul_comm]

theorem hullIsAP272 {T : Finset ℕ} (hn : T.Nonempty) (h : 2 ≤ #T) :
    ∃ l > 0, (arithHull272 T hn : Set ℕ).IsAPOfLength l := by
  rw [hullGrid272 hn h]
  exact ⟨_, by exact_mod_cast (Nat.zero_lt_succ _), _, _, gridIsAP272 (positiveHullStep272 hn h)⟩

theorem setIsAPIffHull272 {T : Finset ℕ} (hn : T.Nonempty) (h : 2 ≤ #T) :
    (∃ l > 0, (T : Set ℕ).IsAPOfLength l) ↔ arithHull272 T hn ⊆ T := by
  constructor
  · rintro ⟨_,_,hp⟩
    exact hullInProgression272 hn hp (fun _ hx => hx)
  · intro hs
    have he : arithHull272 T hn = T := Subset.antisymm hs (subsetHull272 T hn)
    simpa [he] using hullIsAP272 hn h

end OpenProofs.Lib.Erdos272Grid

end

section

/- Injection for the first class of anchored witnesses and the cross-intersection count. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Hull

namespace OpenProofs.Lib.Erdos272Pairs

def missingTriple272 (S : Finset ℕ) (a b w : ℕ) : Prop :=
  ¬ arithHull272 {a,b,w} ⟨a,by simp⟩ ⊆ S

def typeAPair272 (S : Finset ℕ) (a b : ℕ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∃ w ∈ S, w ≠ a ∧ w ≠ b ∧ missingTriple272 S a b w

theorem anchoredWitnessCount272 {N a b : ℕ} (ha : a ∈ Icc 1 N) (hb : b ∈ Icc 1 N) (hn : a≠b)
    {F : Finset (Finset ℕ)} (hf : IsArithInterSet N F) {A : Finset (Finset ℕ)}
    (hA : A ⊆ F) (hw : ∀ S ∈ A, typeAPair272 S a b) : #A ≤ N-2 := by
  classical
  let E := ((Icc 1 N).erase a).erase b
  let w (S : A) := (hw S.val S.property).2.2.choose
  have spec (S : A) : w S ∈ S.val ∧ w S ≠ a ∧ w S ≠ b ∧ missingTriple272 S.val a b (w S) :=
    (hw S.val S.property).2.2.choose_spec
  have hmap (S : A) : w S ∈ E := by
    obtain ⟨hm,h₁,h₂,_⟩ := spec S
    exact mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,mem_powerset.mp (hf.1 (hA S.property)) hm⟩⟩
  let f (S : A) : E := ⟨w S,hmap S⟩
  have hi : Function.Injective f := by
    intro S T he
    have he' : w S = w T := congrArg Subtype.val he
    have sub (X : A) : ({a,b,w X} : Finset ℕ) ⊆ X.val := by
      simpa only [insert_subset_iff,singleton_subset_iff] using And.intro (hw X.val X.property).1
        (And.intro (hw X.val X.property).2.1 (spec X).1)
    apply Subtype.ext
    exact privateWitness272 hf _ (hA S.property) (hA T.property) (sub S) (he' ▸ sub T)
      (spec S).2.2.2
  have hsize := card_le_card_of_injective hi
  have hbin : b ∈ (Icc 1 N).erase a := mem_erase.mpr ⟨hn.symm,hb⟩
  simpa [E,card_erase_of_mem hbin,card_erase_of_mem ha,Nat.card_Icc,Nat.sub_sub] using hsize

theorem crossIncidence272 {U : Finset ℕ} (A B : Finset (Finset ℕ))
    (cross : ∀ S ∈ A, ∀ T ∈ B, ∃ x ∈ U, x ∈ S ∧ x ∈ T) :
    #A * #B ≤ ∑ x ∈ U, #(A.filter (x ∈ ·)) * #(B.filter (x ∈ ·)) := by
  classical
  let pts (S T : Finset ℕ) := U.filter (fun x => x ∈ S ∧ x ∈ T)
  have hone (S) (hs : S∈A) (T) (ht : T∈B) : 1 ≤ #(pts S T) := by
    obtain ⟨x,hx,hw⟩ := cross S hs T ht
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
  calc
    _ = ∑ S ∈ A, ∑ T ∈ B, 1 := by simp
    _ ≤ ∑ S ∈ A, ∑ T ∈ B, #(pts S T) := sum_le_sum fun S hs => sum_le_sum (hone S hs)
    _ = ∑ x ∈ U, ∑ S ∈ A, ∑ T ∈ B, (if x∈S ∧ x∈T then 1 else 0) := by
      simp only [pts,card_filter]
      simp_rw [sum_comm (s := B) (t := U)]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro x _
      simp only [card_filter]
      rw [sum_mul]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro T _
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [hs,ht]

end OpenProofs.Lib.Erdos272Pairs

end

section

/- Every non-progression through a center contains a triple whose hull leaves the set. -/

open Finset OpenProofs.Lib.Erdos272AP OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid

namespace OpenProofs.Lib.Erdos272Witness

theorem progressionResidue272 {P : Set ℕ} {a d x y : ℕ} {l : ℕ∞}
    (h : P.IsAPOfLengthWith l a d) (hx : x∈P) (hy : y∈P) : x ≡ y [MOD d] := by
  rcases le_total x y with hxy | hxy
  · exact (Nat.modEq_iff_dvd' hxy).mpr (stepDividesDiff272 h hx hy)
  · exact ((Nat.modEq_iff_dvd' hxy).mpr (stepDividesDiff272 h hy hx)).symm

theorem nearestStep272 {S P : Finset ℕ} {a d c u : ℕ} {l : ℕ∞} (hne : c≠u)
    (hu : ∀ x ∈ S, x ≠ c → Nat.dist c u ≤ Nat.dist c x)
    (hps : P⊆S) (hc : c∈P) (hp : u∈P) (ha : (P : Set ℕ).IsAPOfLengthWith l a d) :
    d = Nat.dist c u := by
  rcases lt_or_gt_of_ne hne with hcu | huc
  · rw [Nat.dist_eq_sub_of_le hcu.le]
    have hdvd := stepDividesDiff272 ha hc hp
    have hpos := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hle := Nat.le_of_dvd (by omega : 0 < u-c) hdvd
    have hx : c+d∈P := intermediatePoint272 ha hc hp (by omega) (by omega) (by simp)
    have hh := hu (c+d) (hps hx) (by omega)
    simp [Nat.dist] at hh
    omega
  · rw [Nat.dist_eq_sub_of_le_right huc.le]
    have hdvd := stepDividesDiff272 ha hp hc
    have hpos := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hle := Nat.le_of_dvd (by omega : 0 < c-u) hdvd
    have hdiv : d ∣ c-d-u := by
      rw [show c-d-u = (c-u)-d by omega]
      exact Nat.dvd_sub hdvd dvd_rfl
    have hx : c-d∈P := intermediatePoint272 ha hp hc (by omega) (by omega) hdiv
    have hh := hu (c-d) (hps hx) (by omega)
    simp [Nat.dist] at hh
    omega

theorem commonStepForcesAP272 {S : Finset ℕ} {c d : ℕ} (hc : c∈S) (hd : 0< d)
    (segments : ∀ x∈S, ∃ (P : Finset ℕ) (l : ℕ∞) (a : ℕ),
      (P : Set ℕ).IsAPOfLengthWith l a d ∧ P ⊆ S ∧ c∈P ∧ x∈P) :
    ∃ l > 0, (S : Set ℕ).IsAPOfLength l := by
  let h : S.Nonempty := ⟨c,hc⟩
  let lo := S.min' h
  let hi := S.max' h
  let k := (hi-lo)/d+1
  have hlo : lo∈S := min'_mem _ _
  have hhi : hi∈S := max'_mem _ _
  have span : lo ≤ hi := S.min'_le_max' h
  obtain ⟨L,_,_,pL,subL,cL,loL⟩ := segments lo hlo
  obtain ⟨R,_,_,pR,subR,cR,hiR⟩ := segments hi hhi
  have congrLeft := progressionResidue272 pL loL cL
  have he : S = natGrid272 lo d k := by
    ext x
    constructor
    · intro hx
      obtain ⟨P,_,_,hP,_,hPc,hPx⟩ := segments x hx
      have h₁ : lo≤ x := S.min'_le _ hx
      have h₂ : x≤ hi := S.le_max' _ hx
      obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' h₁).mp (congrLeft.trans (progressionResidue272 hP hPc hPx))
      refine mem_image.mpr ⟨q,mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr ?_)),?_⟩
      · rw [Nat.mul_comm]; omega
      · rw [Nat.mul_comm]; omega
    · intro hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      have hq' : q ≤ (hi-lo)/d := Nat.le_of_lt_succ (mem_range.mp hq)
      have upper := (Nat.le_div_iff_mul_le hd).mp hq'
      have hdiv : d ∣ (lo+q*d)-lo := by simp
      rcases le_total (lo+q*d) c with hle | hle
      · exact subL (intermediatePoint272 pL loL cL (by omega) hle hdiv)
      · have heq := (Nat.modEq_iff_dvd' (show lo ≤ lo+q*d by omega)).mpr hdiv
        exact subR (intermediatePoint272 pR cR hiR hle (by omega)
          ((Nat.modEq_iff_dvd' hle).mp (congrLeft.symm.trans heq)))
  rw [he]
  exact ⟨k,by exact_mod_cast (Nat.zero_lt_succ _),lo,d,gridIsAP272 hd⟩

theorem badTripleThroughCenter272 {S : Finset ℕ} {c : ℕ} (hc : c∈S) (h₂ : 2≤#S)
    (bad : ¬ ∃ l>0, (S : Set ℕ).IsAPOfLength l) :
    ∃ u∈S, ∃ v∈S, u≠c ∧ ¬ arithHull272 {c,u,v} ⟨c,by simp⟩ ⊆ S := by
  classical
  have hpos : 0 < #(S.erase c) := by rw [card_erase_of_mem hc]; omega
  obtain ⟨u,hu,hmin⟩ := (S.erase c).exists_min_image (Nat.dist c) (card_pos.mp hpos)
  obtain ⟨hne,huS⟩ := mem_erase.mp hu
  by_contra! hn
  apply bad
  apply commonStepForcesAP272 hc (Nat.dist_pos_of_ne hne.symm)
  intro x hx
  let T : Finset ℕ := {c,u,x}
  have cT : c∈T := by simp [T]
  have uT : u∈T := by simp [T]
  let hT : T.Nonempty := ⟨c,cT⟩
  have hpair : ({c,u} : Finset ℕ) ⊆ T := by
    exact insert_subset_iff.mpr ⟨cT,singleton_subset_iff.mpr uT⟩
  have two : 2 ≤ #T := by simpa [hne.symm] using card_le_card hpair
  let P := arithHull272 T hT
  obtain ⟨l,_,a,e,hap⟩ := hullIsAP272 hT two
  have cP : c∈P := subsetHull272 T hT cT
  have uP : u∈P := subsetHull272 T hT uT
  have subP : P⊆S := hn u huS x hx hne
  have ed := nearestStep272 hne.symm (fun y hy hn => hmin y (mem_erase.mpr ⟨hn,hy⟩)) subP cP uP hap
  exact ⟨P,l,a,ed ▸ hap,subP,cP,subsetHull272 T hT (by simp [T])⟩

end OpenProofs.Lib.Erdos272Witness

end

section

/- Elementary double counts used for the unconditional quadratic estimate. -/

open Finset OpenProofs.Lib.Erdos272Pairs

namespace OpenProofs.Lib.Erdos272Incidence

def through272 (C : Finset (Finset Nat)) (x : Nat) := C.filter (x ∈ ·)

def jointly272 (C : Finset (Finset Nat)) (x y : Nat) := C.filter fun S => x∈S ∧ y∈S

theorem countHits272 (U : Finset Nat) (C : Finset (Finset Nat))
    (h : ∀ S∈C, ∃ x∈U, x∈S) : #C ≤ ∑ x∈U, #(through272 C x) := by
  calc
    _ = ∑ S∈C, 1 := by simp
    _ ≤ ∑ S∈C, #({x ∈ U | x∈S}) := by
      apply sum_le_sum
      intro S hs
      obtain ⟨x,hU,hx⟩ := h S hs
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hU,hx⟩⟩
    _ = _ := by simp only [through272,card_filter]; exact sum_comm

theorem secondMoment272 {U : Finset Nat} {C : Finset (Finset Nat)} (sub : ∀ S∈C, S⊆U) :
    (∑ S∈C, #S^2) = ∑ x∈U, ∑ y∈U, #(jointly272 C x y) := by
  classical
  let bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0
  have row (S : Finset Nat) (hS : S∈C) : #S = ∑ x∈U, bit (x∈S) := by
    have he : U.filter (· ∈ S) = S := by ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub S hS h,h⟩⟩
    simpa only [bit,← card_filter] using (congrArg Finset.card he).symm
  calc
    _ = ∑ S∈C, ∑ x∈U, ∑ y∈U, bit (x∈S ∧ y∈S) := by
      apply sum_congr rfl
      intro S hs
      rw [pow_two,row S hs,sum_mul]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases hx : x∈S <;> by_cases hy : y∈S <;> simp [bit,hx,hy]
    _ = _ := by
      simp only [jointly272,card_filter,bit]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      exact sum_comm

theorem secondMomentUpper272 {U : Finset Nat} {C : Finset (Finset Nat)} (K : Nat)
    (sub : ∀ S∈C, S⊆U) (deg : ∀ x∈U, #(through272 C x) ≤ U.card^2)
    (co : ∀ x∈U, ∀ y∈U, x≠y → #(jointly272 C x y) ≤ K*U.card) :
    (∑ S∈C, #S^2) ≤ (K+1)*U.card^3 := by
  rw [secondMoment272 sub]
  have bound (x : Nat) (hx : x∈U) :
      (∑ y∈U, #(jointly272 C x y)) ≤ #U^2+#U*(K*#U) := by
    rw [← add_sum_erase _ _ hx]
    have he : jointly272 C x x = through272 C x := by simp [jointly272,through272]
    rw [he]
    apply Nat.add_le_add (deg x hx)
    calc
      _ ≤ ∑ _y∈U.erase x, K*#U := sum_le_sum fun y hy =>
        co x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
      _ ≤ _ := by simp only [sum_const,Nat.nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
  calc
    _ ≤ ∑ _x∈U, (#U^2+#U*(K*#U)) := sum_le_sum bound
    _ = _ := by simp only [sum_const,Nat.nsmul_eq_mul]; ring

end OpenProofs.Lib.Erdos272Incidence

end

section

/- Encoding intersecting arithmetic progressions by their step and endpoint quotients. -/

open Finset OpenProofs.Lib.Erdos272Grid OpenProofs.Lib.Erdos272Hull
open OpenProofs.Lib.Erdos272Sieve OpenProofs.Lib.Erdos272Witness

namespace OpenProofs.Lib.Erdos272Progressions

def start272 (S : Finset Nat) : Nat := if h : S.Nonempty then S.min' h else 0
def endPoint272 (S : Finset Nat) : Nat := if h : S.Nonempty then S.max' h else 0
def stride272 (S : Finset Nat) : Nat := if h : S.Nonempty then hullStep272 S h else 0

theorem sumRecipSquares272 (n : Nat) : (∑ i∈range n, (1:ℚ)/((i:ℚ)+1)^2) ≤ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    have h := reciprocalTail272 1 n (by decide)
    simp only [Nat.cast_one,one_div_one] at h
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,one_pow,div_one]
    have e (i : Nat) : (↑i+1+1:ℚ) = 1+↑i+1 := by ring
    simp only [e] at *
    have hp : 0 ≤ 1/(1+(n:ℚ)) := by positivity
    linarith

theorem quotientCount272 (N : Nat) :
    (∑ d∈Icc 1 N, (N/d+1)^2) ≤ 8*N^2 := by
  have elem (d : Nat) (hd : d∈Icc 1 N) :
      ((↑(N/d):ℚ)+1)^2 ≤ 4*(N:ℚ)^2*(1/(d:ℚ)^2) := by
    obtain ⟨hp,hle⟩ := mem_Icc.mp hd
    have hpos : (0:ℚ)< d := by exact_mod_cast hp
    have he : (↑(N/d):ℚ) ≤ (N:ℚ)/d := Nat.cast_div_le
    have hh : (1:ℚ) ≤ (N:ℚ)/d := (le_div_iff₀ hpos).mpr (by simpa using (show (d:ℚ) ≤ N by exact_mod_cast hle))
    have hs : (↑(N/d):ℚ)+1 ≤ 2*((N:ℚ)/d) := by linarith
    have hsq := pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ ↑(N/d)+1) hs 2
    calc
      _ ≤ _ := hsq
      _ = _ := by ring
  have hc : (∑ d∈Icc 1 N, ((↑(N/d):ℚ)+1)^2) ≤ 8*(N:ℚ)^2 := by
    calc
      _ ≤ ∑ d∈Icc 1 N, 4*(N:ℚ)^2*(1/(d:ℚ)^2) := sum_le_sum elem
      _ = (4*(N:ℚ)^2)*(∑ i∈range N, 1/((i:ℚ)+1)^2) := by
        rw [← mul_sum]
        congr 1
        rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
        simp [add_comm]
      _ ≤ (4*(N:ℚ)^2)*2 := mul_le_mul_of_nonneg_left (sumRecipSquares272 N) (by positivity)
      _ = _ := by ring
  exact_mod_cast hc

theorem largeProgressions272 {N : Nat} {C : Finset (Finset Nat)}
    (sub : ∀ S∈C, S⊆Icc 1 N) (meet : ∀ S∈C, ∀ T∈C, ∃ x, x∈S ∧ x∈T)
    (big : ∀ S∈C, 2≤#S) (aps : ∀ S∈C, ∃ l>0,(S : Set Nat).IsAPOfLength l) :
    #C ≤ 8*N^2 := by
  classical
  have ne (S) (hS : S∈C) : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (big S hS))
  have ids (S) (hS : S∈C) : start272 S = S.min' (ne S hS) ∧ endPoint272 S = S.max' (ne S hS) ∧
      stride272 S = hullStep272 S (ne S hS) := by simp [start272,endPoint272,stride272,ne S hS]
  have bounds (S) (hs : S∈C) : endPoint272 S ≤ N ∧ start272 S ≤ endPoint272 S := by
    obtain ⟨a,b,_⟩ := ids _ hs
    rw [a,b]
    exact ⟨(mem_Icc.mp (sub _ hs (S.max'_mem _))).2,S.min'_le_max' _⟩
  have grid (S) (hS : S∈C) : S = natGrid272 (start272 S) (stride272 S)
      ((endPoint272 S - start272 S) / stride272 S + 1) := by
    obtain ⟨a,b,d⟩ := ids S hS
    rw [a,b,d,← hullGrid272 _ (big S hS)]
    exact Subset.antisymm (subsetHull272 ..) ((setIsAPIffHull272 _ (big S hS)).mp (aps S hS))
  have pos (S) (hS : S∈C) : 0< stride272 S := (ids _ hS).2.2 ▸ positiveHullStep272 _ (big S hS)
  have strideBound (S) (hS : S∈C) : stride272 S∈Icc 1 N := by
    have hsize := congrArg Finset.card (grid S hS)
    rw [gridCard272 (pos S hS)] at hsize
    have hs' := big S hS
    have dpos := pos S hS
    have hlo : 1≤(endPoint272 S-start272 S)/stride272 S := by omega
    have hmult := (Nat.le_div_iff_mul_le dpos).mp hlo
    rw [one_mul] at hmult
    have := bounds S hS
    exact mem_Icc.mpr ⟨dpos,by omega⟩
  have residue (S) (hS : S∈C) {x : Nat} (hx : x∈S) : start272 S ≡ x [MOD stride272 S] := by
    obtain ⟨a,_,d⟩ := ids _ hS
    rw [a,d]
    exact (Nat.modEq_iff_dvd' (S.min'_le _ hx)).mpr (gcd_dvd hx)
  have cardFiber (d : Nat) (hd : d∈Icc 1 N) :
      #(C.filter fun S => stride272 S=d) ≤ (N/d+1)^2 := by
    let F := C.filter fun S => stride272 S=d
    let R := range (N/d+1)
    have prop (S : F) : S.val∈C ∧ stride272 S.val=d := mem_filter.mp S.property
    let f (S : F) : R ×ˢ R := ⟨(start272 S.val/d,endPoint272 S.val/d),by
      obtain ⟨hm,hl⟩ := bounds _ (prop S).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hl.trans hm))),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hm))⟩⟩
    have inj : Function.Injective f := by
      intro S T h
      obtain ⟨sC,sD⟩ := prop S
      obtain ⟨tC,tD⟩ := prop T
      have he := congrArg Subtype.val h
      have he₁ : start272 S.val/d = start272 T.val/d := congrArg Prod.fst he
      have he₂ : endPoint272 S.val/d = endPoint272 T.val/d := congrArg Prod.snd he
      obtain ⟨x,xS,xT⟩ := meet _ sC _ tC
      have r₁ := residue _ sC xS
      have r₂ := residue _ tC xT
      have last (S) (hS : S∈C) : endPoint272 S∈S := (ids _ hS).2.1 ▸ S.max'_mem _
      have l₁ := residue _ sC (last _ sC)
      have l₂ := residue _ tC (last _ tC)
      rw [sD] at r₁ l₁
      rw [tD] at r₂ l₂
      have recon (a b : Nat) (hq : a/d=b/d) (hr : a ≡ b [MOD d]) : a=b := by
        calc
          a = a%d+d*(a/d) := (Nat.mod_add_div _ _).symm
          _ = b%d+d*(b/d) := by rw [hq,show a%d=b%d from hr]
          _ = b := Nat.mod_add_div _ _
      have a := recon _ _ he₁ (r₁.trans r₂.symm)
      have b := recon _ _ he₂ (l₁.symm.trans ((r₁.trans r₂.symm).trans l₂))
      apply Subtype.ext
      exact (grid _ sC).trans (by rw [a,b,sD,←tD,←grid _ tC])
    simpa [R,F,pow_two,card_product] using card_le_card_of_injective inj
  rw [card_eq_sum_card_fiberwise (f:=stride272) (t:=Icc 1 N) (fun S hs => strideBound S hs)]
  exact (sum_le_sum cardFiber).trans (quotientCount272 N)

end OpenProofs.Lib.Erdos272Progressions

end

section

/- A centered family of non-progressions injects into the pairs unused by its centered progressions. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272AP OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Witness

namespace OpenProofs.Lib.Erdos272Star

def progressionMember272 (S : Finset ℕ) : Prop := ∃ l>0, (S : Set ℕ).IsAPOfLength l

noncomputable def availablePairs272 (N c : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact (((Icc 1 N).erase c).powersetCard 2).filter fun q =>
    ∀ P∈F, c∈P → progressionMember272 P → ¬ q ⊆ P

theorem centeredUnusedCount272 {N c : Nat} {F C : Finset (Finset ℕ)} (hf : IsArithInterSet N F)
    (hC : C ⊆ F) (center : ∀ S∈C, c∈S) (crooked : ∀ S∈C, ¬progressionMember272 S) :
    #C ≤ #(availablePairs272 N c F) := by
  classical
  have witness (S : C) : ∃ q : Finset ℕ, q⊆S.val ∧ c∉q ∧ #q=2 ∧
      ¬arithHull272 (insert c q) ⟨c,mem_insert_self ..⟩ ⊆ S.val := by
    have hc := center S.val S.property
    have hbad := crooked S.val S.property
    have h₂ : 2 ≤ #S.val := by
      by_contra! h
      exact hbad (smallIntersectionAP272 (card_pos.mpr ⟨c,hc⟩) (by omega))
    obtain ⟨u,hu,v,hv,hn,hb⟩ := badTripleThroughCenter272 hc h₂ hbad
    have pairAP : progressionMember272 ({c,u} : Finset ℕ) := by
      apply smallIntersectionAP272 <;> simp [hn.symm]
    obtain ⟨_,_,hp⟩ := pairAP
    have ht : ({c,u} : Finset ℕ) ⊆ S.val := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hc hu
    have noBad (h : ({c,u,v} : Finset ℕ) ⊆ {c,u}) : False := by
      exact hb (fun _ hx => ht (hullInProgression272 _ hp (show (_ : Set ℕ) ⊆ ↑({c,u} : Finset ℕ) from h) hx))
    have hdiff : v≠c ∧ v≠u := by
      constructor <;> intro e <;> apply noBad <;> simp [e,insert_subset_iff,singleton_subset_iff]
    exact ⟨{u,v},by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hu hv,
      by simp [hn.symm,hdiff.1.symm],by simp [hdiff.2.symm],hb⟩
  let q (S : C) := (witness S).choose
  have spec (S : C) := (witness S).choose_spec
  have hmap (S : C) : q S ∈ availablePairs272 N c F := by
    obtain ⟨hs,hc,hn,hb⟩ := spec S
    apply mem_filter.mpr
    constructor
    · refine mem_powersetCard.mpr ⟨?_,hn⟩
      intro y hy
      have hyn : y≠c := by
        intro heq
        subst y
        exact hc hy
      exact mem_erase.mpr ⟨hyn,mem_powerset.mp (hf.1 (hC S.property)) (hs hy)⟩
    · intro P hP hpc hp hsub
      have h1 : insert c (q S) ⊆ S.val := insert_subset_iff.mpr ⟨center S.val S.property,hs⟩
      have h2 : insert c (q S) ⊆ P := insert_subset_iff.mpr ⟨hpc,hsub⟩
      have he := privateWitness272 hf _ (hC S.property) hP h1 h2 hb
      exact crooked S.val S.property (he ▸ hp)
  let f (S : C) : availablePairs272 N c F := ⟨q S,hmap S⟩
  apply card_le_card_of_injective (f := f)
  intro S T e
  have he : q S = q T := congrArg Subtype.val e
  apply Subtype.ext
  have hsub (X : C) : insert c (q X) ⊆ X.val := insert_subset_iff.mpr ⟨center X.val X.property,(spec X).1⟩
  exact privateWitness272 hf _ (hC S.property) (hC T.property) (hsub S) (he ▸ hsub T) (spec S).2.2.2

end OpenProofs.Lib.Erdos272Star

end

section

/- Two-divisor labels for anchored sets. A label is shared only if the
    intersection fills a point missing from one of the original sets. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid
open OpenProofs.Lib.Erdos272Witness

namespace OpenProofs.Lib.Erdos272Anchors

/-- Membership in the residue interval through the two anchors. -/
def fillsGrid272 (S : Finset ℕ) (a b d : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → d ∣ x-a → x∈S

theorem anchorStepWitness272 {a b d : ℕ} (hab : a < b) (hd : d ∣ b-a)
    {S : Finset ℕ} (h : fillsGrid272 S a b d) : a+d ∈ S :=
  h _ (by omega) (by have := Nat.le_of_dvd (by omega : 0< b-a) hd; omega) (by simp)

theorem privateInteriorLabel272 {N a b d e : ℕ} (hab : a< b)
    (hd : d ∣ b-a) (he : e ∣ b-a) {F : Finset (Finset ℕ)} (hf : IsArithInterSet N F)
    {S T : Finset ℕ} (hs : S∈F) (ht : T∈F) (ha : a∈S) (ha' : a∈T) (hb : b∈S) (hb' : b∈T)
    (sd : fillsGrid272 S a b d) (se : fillsGrid272 S a b e)
    (td : fillsGrid272 T a b d) (te : fillsGrid272 T a b e)
    (missing : ¬ fillsGrid272 S a b (d.gcd e)) : S=T := by
  by_contra hh
  obtain ⟨_,_,_,f,hp⟩ := hf.2 hs ht hh
  have haP : a ∈ S∩T := mem_inter.mpr ⟨ha,ha'⟩
  have hbP : b ∈ S∩T := mem_inter.mpr ⟨hb,hb'⟩
  have hstep (g : ℕ) (hg : g ∣ b-a) (hS : fillsGrid272 S a b g) (hT : fillsGrid272 T a b g) :
      f ∣ g := by
    have hmem : a+g ∈ S∩T := mem_inter.mpr ⟨anchorStepWitness272 hab hg hS,anchorStepWitness272 hab hg hT⟩
    simpa using stepDividesDiff272 hp haP hmem
  have hfg := Nat.dvd_gcd (hstep d hd sd td) (hstep e he se te)
  apply missing
  intro x hl hu hx
  exact (mem_inter.mp (intermediatePoint272 hp haP hbP hl hu (hfg.trans hx))).1

/-- The end point farther along the same residue supplies the nearer witness in both sets. -/
theorem privateRightLabel272 {N a d e u v y : ℕ} {F : Finset (Finset ℕ)}
    (hf : IsArithInterSet N F) {S T : Finset ℕ} (hs : S∈F) (ht : T∈F)
    (ha : a∈S) (ha' : a∈T) (hd : a+d∈S) (hd' : a+d∈T) (hu : u∈S)
    (hau : a≤ u) (huv : u≤ v) (hay : a≤ y) (hyu : y≤ u) (hy : d ∣ y-a) (hmiss : y∉S)
    (align : e ∣ u-a) (q : fillsGrid272 T a v e) : S=T := by
  by_contra hh
  obtain ⟨_,_,_,f,hp⟩ := hf.2 hs ht hh
  have haP : a∈S∩T := mem_inter.mpr ⟨ha,ha'⟩
  have hdP : a+d∈S∩T := mem_inter.mpr ⟨hd,hd'⟩
  have huP : u∈S∩T := mem_inter.mpr ⟨hu,q _ hau huv align⟩
  have fd : f ∣ d := by simpa using stepDividesDiff272 hp haP hdP
  exact hmiss (mem_inter.mp (intermediatePoint272 hp haP huP hay hyu (fd.trans hy))).1

theorem privateLeftLabel272 {N a d e u v y : ℕ} {F : Finset (Finset ℕ)}
    (hf : IsArithInterSet N F) {S T : Finset ℕ} (hs : S∈F) (ht : T∈F)
    (ha : a∈S) (ha' : a∈T) (hd : a+d∈S) (hd' : a+d∈T) (hu : u∈S)
    (hvu : v≤ u) (hua : u≤ a) (huy : u≤ y) (hya : y≤ a) (hy : a ≡ y [MOD d]) (hmiss : y∉S)
    (align : e ∣ u-v) (q : fillsGrid272 T v a e) : S=T := by
  by_contra hh
  obtain ⟨_,_,_,f,hp⟩ := hf.2 hs ht hh
  have haP : a∈S∩T := mem_inter.mpr ⟨ha,ha'⟩
  have hdP : a+d∈S∩T := mem_inter.mpr ⟨hd,hd'⟩
  have huP : u∈S∩T := mem_inter.mpr ⟨hu,q _ hvu hua align⟩
  have fd : f ∣ d := by simpa using stepDividesDiff272 hp haP hdP
  have hy' := (progressionResidue272 hp huP haP).trans (hy.of_dvd fd)
  exact hmiss (mem_inter.mp (intermediatePoint272 hp huP haP huy hya ((Nat.modEq_iff_dvd' huy).mp hy'))).1

end OpenProofs.Lib.Erdos272Anchors

end

section

/- A degree and pair-degree estimate for intersecting families of finite sets. -/

open Finset OpenProofs.Lib.Erdos272Incidence OpenProofs.Lib.Erdos272Pairs

namespace OpenProofs.Lib.Erdos272Cross

theorem crossStars272 {U : Finset Nat} {C : Finset (Finset Nat)} (K : Nat)
    (meet : ∀ S∈C, ∀ T∈C, ∃ x∈U, x∈S ∧ x∈T)
    (co : ∀ x∈U, ∀ y∈U, x≠y → #(jointly272 C x y) ≤ K*U.card)
    {b c : Nat} (hb : b∈U) (hc : c∈U) :
    #(through272 C c \ through272 C b) * #(through272 C b \ through272 C c) ≤
      U.card * (K*U.card)^2 := by
  let A := through272 C c \ through272 C b
  let B := through272 C b \ through272 C c
  have sub (x y : Nat) {S : Finset Nat} (h : S∈through272 C x \ through272 C y) :
      S∈C ∧ x∈S ∧ y∉S := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    obtain ⟨hC,hx⟩ := mem_filter.mp h₁
    exact ⟨hC,hx,fun hy => h₂ (mem_filter.mpr ⟨hC,hy⟩)⟩
  have cross := crossIncidence272 (U:=U) A B fun S hs T ht => meet S (sub c b hs).1 T (sub b c ht).1
  apply cross.trans
  calc
    _ ≤ ∑ _x∈U, (K*U.card)^2 := by
      apply sum_le_sum
      intro x hx
      by_cases hxb : x=b
      · subst x
        have he : A.filter (b ∈ ·) = ∅ := eq_empty_iff_forall_notMem.mpr fun S h =>
          (sub c b (mem_filter.mp h).1).2.2 (mem_filter.mp h).2
        simp [he]
      by_cases hxc : x=c
      · subst x
        have he : B.filter (c ∈ ·) = ∅ := eq_empty_iff_forall_notMem.mpr fun S h =>
          (sub b c (mem_filter.mp h).1).2.2 (mem_filter.mp h).2
        simp [he]
      have bounded (i j : Nat) (hi : i∈U) (hne : i≠x) :
          #((through272 C i \ through272 C j).filter (x∈·)) ≤ K*U.card := by
        apply le_trans _ (co i hi x hx hne)
        apply card_le_card
        intro S h
        obtain ⟨h₁,h₂⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨(sub i j h₁).1,(sub i j h₁).2.1,h₂⟩
      rw [pow_two]
      exact Nat.mul_le_mul (bounded c b hc (Ne.symm hxc)) (bounded b c hb (Ne.symm hxb))
    _ = _ := by simp

theorem crookedSize272 {U : Finset Nat} {C : Finset (Finset Nat)} (K : Nat)
    (sub : ∀ S∈C, S⊆U) (meet : ∀ S∈C, ∀ T∈C, ∃ x∈U, x∈S ∧ x∈T)
    (deg : ∀ x∈U, #(through272 C x) ≤ U.card^2)
    (co : ∀ x∈U, ∀ y∈U, x≠y → #(jointly272 C x y) ≤ K*U.card) :
    #C ≤ (K+1)^2 * U.card^2 := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨S,hs,hmin⟩ := C.exists_min_image Finset.card hn
  obtain ⟨t,ht,htS,_⟩ := meet S hs S hs
  have uPos := card_pos.mpr (show U.Nonempty from ⟨t,ht⟩)
  have sPos := card_pos.mpr (show S.Nonempty from ⟨t,htS⟩)
  have widen : (K+1)*U.card^2 ≤ (K+1)^2*U.card^2 :=
    Nat.mul_le_mul_right _ (by nlinarith only [Nat.zero_le (K^2),Nat.zero_le K])
  by_cases large : U.card ≤ S.card^2
  · apply le_trans _ widen
    apply Nat.le_of_mul_le_mul_right _ uPos
    calc
      #C*#U = ∑ _T∈C, #U := by simp
      _ ≤ ∑ T∈C, #T^2 := sum_le_sum fun T hT => large.trans (Nat.pow_le_pow_left (hmin T hT) _)
      _ ≤ (K+1)*U.card^3 := secondMomentUpper272 K sub deg co
      _ = _ := by ring
  obtain ⟨c,hc,maxD⟩ := S.exists_max_image (fun x => #(through272 C x)) ⟨t,htS⟩
  have hits := countHits272 S C fun T hT => by
    obtain ⟨x,_,hx,hx'⟩ := meet S hs T hT
    exact ⟨x,hx,hx'⟩
  by_cases small : #(through272 C c) ≤ (K+1)*#U*#S
  · apply le_trans _ widen
    calc
      _ ≤ ∑ x∈S, #(through272 C x) := hits
      _ ≤ ∑ _x∈S, (K+1)*#U*#S := sum_le_sum fun x hx => (maxD x hx).trans small
      _ = (K+1)*#U*#S^2 := by simp only [sum_const,Nat.nsmul_eq_mul]; ring
      _ ≤ (K+1)*#U*#U := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have per (b : Nat) (hb : b∈S) : #S*#(through272 C b \ through272 C c) ≤ (K*#U)^2 := by
    by_cases eq : b=c
    · simp [eq]
    have hint : through272 C c ∩ through272 C b = jointly272 C c b := by
      ext T
      simp [through272,jointly272,and_assoc,and_left_comm,and_comm]
    have hco := co c (sub S hs hc) b (sub S hs hb) (Ne.symm eq)
    have balance := card_sdiff_add_card_inter (through272 C c) (through272 C b)
    rw [hint] at balance
    have cost : K*#U ≤ K*#U*#S := Nat.le_mul_of_pos_right _ sPos
    have enough : #U*#S ≤ #(through272 C c \ through272 C b) := by
      rw [Nat.add_mul,one_mul,Nat.add_mul] at small
      omega
    have cross := crossStars272 K meet co (sub S hs hb) (sub S hs hc)
    have bound := (Nat.mul_le_mul_right (#(through272 C b \ through272 C c)) enough).trans cross
    rw [Nat.mul_assoc] at bound
    exact Nat.le_of_mul_le_mul_left bound uPos
  let outside := C \ through272 C c
  have ohits := countHits272 S outside fun T ht => by
    obtain ⟨x,_,hx,hx'⟩ := meet S hs T (mem_sdiff.mp ht).1
    exact ⟨x,hx,hx'⟩
  have oe (x : Nat) : through272 outside x = through272 C x \ through272 C c := by
    ext T
    simp [outside,through272,and_assoc,and_comm]
  have outBound : #outside ≤ (K*#U)^2 := by
    apply Nat.le_of_mul_le_mul_left _ sPos
    calc
      #S*#outside ≤ #S*(∑ x∈S, #(through272 outside x)) := Nat.mul_le_mul_left _ ohits
      _ = ∑ x∈S, #S*#(through272 C x \ through272 C c) := by simp only [oe,mul_sum]
      _ ≤ ∑ _x∈S, (K*#U)^2 := sum_le_sum per
      _ = _ := by simp
  have sc := card_sdiff_add_card_eq_card (show through272 C c ⊆ C from filter_subset ..)
  have hcD := deg c (sub S hs hc)
  change #(C \ through272 C c) ≤ _ at outBound
  calc
    _ ≤ (K*#U)^2 + #U^2 := by omega
    _ ≤ _ := by nlinarith only [Nat.zero_le (2*K*#U^2)]

end OpenProofs.Lib.Erdos272Cross

end

section

/- Nonempty intersections and uniform single-vertex bounds for the finite family. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Incidence

namespace OpenProofs.Lib.Erdos272Family

theorem meetDistinct272 {N : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    {S T : Finset Nat} (hs : S∈F) (ht : T∈F) (hn : S≠T) :
    ∃ x∈Icc 1 N, x∈S ∧ x∈T := by
  obtain ⟨l,hl,a,d,hp⟩ := hf.2 hs ht hn
  have ha : a∈(S∩T : Finset Nat) := by
    change a∈(↑(S∩T : Finset Nat) : Set Nat)
    rw [hp.eq]
    exact ⟨0,by simpa using hl,by simp⟩
  exact ⟨a,mem_powerset.mp (hf.1 hs) (mem_inter.mp ha).1,mem_inter.mp ha⟩

theorem meetsFamily272 {N : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hsize : 2≤#F) {S T : Finset Nat} (hs : S∈F) (ht : T∈F) :
    ∃ x∈Icc 1 N, x∈S ∧ x∈T := by
  by_cases e : S=T
  · subst T
    have other : ∃ T∈F, S≠T := by
      by_contra! h
      have sub : F ⊆ {S} := fun T ht => mem_singleton.mpr (h T ht).symm
      have hsmall := card_le_card sub
      simp at hsmall
      omega
    obtain ⟨T,ht,hn⟩ := other
    obtain ⟨x,hx,hxs,_⟩ := meetDistinct272 hf hs ht hn
    exact ⟨x,hx,hxs,hxs⟩
  exact meetDistinct272 hf hs ht e

theorem centerSquare272 {N x : Nat} {F C : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sub : C⊆F) (bad : ∀ S∈C, ¬progressionMember272 S) : #(through272 C x) ≤ N^2 := by
  classical
  have h := centeredUnusedCount272 (F:=F) (C:=through272 C x) hf
    (fun _ hs => sub (mem_filter.mp hs).1) (fun _ hs => (mem_filter.mp hs).2)
    (fun S hs => bad S (mem_filter.mp hs).1)
  apply h.trans
  unfold availablePairs272
  apply (card_le_card (filter_subset ..)).trans
  rw [card_powersetCard,Nat.choose_two_right,pow_two]
  apply (Nat.div_le_self _ _).trans
  have bound : #((Icc 1 N).erase x) ≤ N := by simpa [Nat.card_Icc] using card_le_card (erase_subset x (Icc 1 N))
  exact Nat.mul_le_mul bound (by omega)

theorem smallSetsBound272 {N : Nat} {C : Finset (Finset Nat)}
    (sub : ∀ S∈C, S⊆Icc 1 N) (one : ∀ S∈C, #S=1) : #C≤ N := by
  classical
  have h : C ⊆ (Icc 1 N).powersetCard 1 := fun S hs => mem_powersetCard.mpr ⟨sub S hs,one S hs⟩
  simpa [card_powersetCard,Nat.card_Icc] using card_le_card h

end OpenProofs.Lib.Erdos272Family

end

section

/- Classification of sets in which every third point lies in an internal
    progression through a fixed pair. The label records at most two divisors. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid
open OpenProofs.Lib.Erdos272Witness OpenProofs.Lib.Erdos272Anchors

namespace OpenProofs.Lib.Erdos272AnchorClasses

def anchoredGood272 (S : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ z∈S, ∃ (P : Finset ℕ) (l : ℕ∞) (s d : ℕ), (P : Set ℕ).IsAPOfLengthWith l s d ∧
    P⊆S ∧ a∈P ∧ b∈P ∧ z∈P

def tagDescribes272 (S : Finset ℕ) (a b j d e : Nat) : Prop :=
  if j=0 then fillsGrid272 S a b d ∧ fillsGrid272 S a b e ∧ ¬ fillsGrid272 S a b (d.gcd e)
  else if j=1 then
    a+d∈S ∧ ∃ u∈S, ∃ y, a≤ y ∧ y≤ u ∧ d ∣ y-a ∧ y∉S ∧ a≤ u ∧
      a ≡ u [MOD e] ∧ fillsGrid272 S a u e
  else
    a+d∈S ∧ ∃ u∈S, ∃ y, u≤ y ∧ y≤ a ∧ a ≡ y [MOD d] ∧ y∉S ∧ u≤ a ∧
      a ≡ u [MOD e] ∧ fillsGrid272 S u a e

theorem endpointGrid272 {a b : ℕ} (hab : a< b) {S : Finset ℕ} (ha : a∈S) (hb : b∈S) :
    fillsGrid272 S a b (b-a) := by
  intro x h₁ h₂ hdiv
  by_cases e : a=x
  · simpa [← e] using ha
  · have hx := Nat.le_of_dvd (by omega : 0< x-a) hdiv
    have : x=b := by omega
    simpa [this] using hb

theorem anchoredGridTag272 {a b : ℕ} (hab : a< b) {S : Finset ℕ} (ha : a∈S) (hb : b∈S)
    (good : anchoredGood272 S a b) (crooked : ¬∃ l>0,(S : Set ℕ).IsAPOfLength l) :
    ∃ j<3, ∃ d∈(b-a).divisors, ∃ e∈(b-a).divisors, tagDescribes272 S a b j d e := by
  classical
  let D := b-a
  have hD : D≠0 := by dsimp [D]; omega
  let G := D.divisors.filter (fillsGrid272 S a b)
  have hGD : D∈G := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl,hD⟩,endpointGrid272 hab ha hb⟩
  have hspec (e : ℕ) (he : e∈G) : e∈D.divisors ∧ fillsGrid272 S a b e := mem_filter.mp he
  by_cases closed : ∀ d∈G, ∀ e∈G, d.gcd e ∈ G
  · let d := G.min' ⟨_,hGD⟩
    have hgd : d∈G := G.min'_mem _
    have hdd := (hspec d hgd).1
    have hd := Nat.pos_of_mem_divisors hdd
    have hdD := Nat.dvd_of_mem_divisors hdd
    have base := (hspec d hgd).2
    have less (e : Nat) (he : e∈G) : d ∣ e := by
      have hmin : d ≤ d.gcd e := G.min'_le _ (closed d hgd e he)
      have eq := le_antisymm (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) hmin
      exact eq ▸ Nat.gcd_dvd_right d e
    have extract (z : Nat) (hz : z∈S) :
        ∃ e∈G, a ≡ z [MOD e] ∧ ∃ (P : Finset ℕ) (l : ℕ∞) (s : ℕ),
          (P : Set ℕ).IsAPOfLengthWith l s e ∧ P⊆S ∧ a∈P ∧ z∈P := by
      obtain ⟨P,l,s,e,hp,hs,ap,bp,zp⟩ := good z hz
      have ed := stepDividesDiff272 hp ap bp
      exact ⟨e,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ed,hD⟩,fun y h₁ h₂ hyv =>
        hs (intermediatePoint272 hp ap bp h₁ h₂ hyv)⟩,progressionResidue272 hp ap zp,
        P,l,s,hp,hs,ap,zp⟩
    have aligned (z : Nat) (hz : z∈S) : a ≡ z [MOD d] := by
      obtain ⟨e,he,hm,_⟩ := extract z hz
      exact hm.of_dvd (less e he)
    let lo := S.min' ⟨a,ha⟩
    let hi := S.max' ⟨a,ha⟩
    have hlo : lo∈S := S.min'_mem _
    have hhi : hi∈S := S.max'_mem _
    let k := (hi-lo)/d+1
    have ssub : S⊆natGrid272 lo d k := by
      intro z hz
      have hl : lo≤ z := S.min'_le _ hz
      have hu : z≤ hi := S.le_max' _ hz
      obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hl).mp ((aligned lo hlo).symm.trans (aligned z hz))
      refine mem_image.mpr ⟨q,mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr ?_)),?_⟩
      · rw [Nat.mul_comm]; omega
      · rw [Nat.mul_comm]; omega
    have gap : ¬natGrid272 lo d k ⊆ S := by
      intro h
      have he := Subset.antisymm ssub h
      apply crooked
      rw [he]
      exact ⟨k,by exact_mod_cast (Nat.zero_lt_succ _),lo,d,gridIsAP272 hd⟩
    obtain ⟨y,hy,missing⟩ := not_subset.mp gap
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    let y := lo+q*d
    have qle := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ (mem_range.mp hq))
    have ly : lo≤ y := Nat.le_add_right _ _
    have yh : y≤ hi := by have hh : lo≤ hi := S.min'_le_max' _; dsimp [y]; omega
    have congrY : a ≡ y [MOD d] := (aligned lo hlo).trans ((Nat.modEq_iff_dvd' ly).mpr (by simp [y]))
    have start := anchorStepWitness272 hab hdD base
    by_cases right : a≤ y
    · obtain ⟨e,he,align,P,l,s,hp,subP,ap,zp⟩ := extract hi hhi
      exact ⟨1,by decide,d,hdd,e,(hspec e he).1,start,hi,hhi,y,right,yh,
        (Nat.modEq_iff_dvd' right).mp congrY,missing,right.trans yh,align,
        fun z h₁ h₂ hz => subP (intermediatePoint272 hp ap zp h₁ h₂ hz)⟩
    · obtain ⟨e,he,align,P,l,s,hp,subP,ap,zp⟩ := extract lo hlo
      have ya : y≤ a := by omega
      exact ⟨2,by decide,d,hdd,e,(hspec e he).1,start,lo,hlo,y,ly,ya,congrY,missing,
        ly.trans ya,align,fun z h₁ h₂ hz => subP (intermediatePoint272 hp zp ap h₁ h₂ hz)⟩
  · push Not at closed
    obtain ⟨d,hd,e,he,hgap⟩ := closed
    obtain ⟨h₁,f₁⟩ := hspec d hd
    obtain ⟨h₂,f₂⟩ := hspec e he
    have gd : d.gcd e ∣ D := (Nat.gcd_dvd_left _ _).trans (Nat.dvd_of_mem_divisors h₁)
    exact ⟨0,by decide,d,h₁,e,h₂,f₁,f₂,fun h => hgap (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨gd,hD⟩,h⟩)⟩

end OpenProofs.Lib.Erdos272AnchorClasses

end

section

/- The number of non-progressions through a specified pair of vertices. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid
open OpenProofs.Lib.Erdos272Anchors OpenProofs.Lib.Erdos272AnchorClasses OpenProofs.Lib.Erdos272Divisors

namespace OpenProofs.Lib.Erdos272Codegree

theorem tagUnique272 {N a b j d e : Nat} (hab : a< b) (hd : d∈(b-a).divisors) (he : e∈(b-a).divisors)
    {F : Finset (Finset ℕ)} (hf : IsArithInterSet N F) {S T : Finset ℕ} (hs : S∈F) (ht : T∈F)
    (ha : a∈S) (ha' : a∈T) (hb : b∈S) (hb' : b∈T)
    (hS : tagDescribes272 S a b j d e) (hT : tagDescribes272 T a b j d e) : S=T := by
  unfold tagDescribes272 at hS hT
  split_ifs at hS hT with h0 h1
  · exact privateInteriorLabel272 hab (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)
      hf hs ht ha ha' hb hb' hS.1 hS.2.1 hT.1 hT.2.1 hS.2.2
  · obtain ⟨sd,u,hu,y,ay,yu,dy,miss,au,eu,gu⟩ := hS
    obtain ⟨td,v,hv,z,az,zv,dz,miss',av,ev,gv⟩ := hT
    rcases le_total u v with huv | hvu
    · exact privateRightLabel272 hf hs ht ha ha' sd td hu au huv ay yu dy miss
        ((Nat.modEq_iff_dvd' au).mp eu) gv
    · exact (privateRightLabel272 hf ht hs ha' ha td sd hv av hvu az zv dz miss'
        ((Nat.modEq_iff_dvd' av).mp ev) gu).symm
  · obtain ⟨sd,u,hu,y,uy,ya,dy,miss,ua,eu,gu⟩ := hS
    obtain ⟨td,v,hv,z,vz,za,dz,miss',va,ev,gv⟩ := hT
    rcases le_total v u with hvu | huv
    · exact privateLeftLabel272 hf hs ht ha ha' sd td hu hvu ua uy ya dy miss
        ((Nat.modEq_iff_dvd' hvu).mp (ev.symm.trans eu)) gv
    · exact (privateLeftLabel272 hf ht hs ha' ha td sd hv huv va vz za dz miss'
        ((Nat.modEq_iff_dvd' huv).mp (eu.symm.trans ev)) gu).symm

theorem pairCensus272 {N a b : Nat} (hab : a< b) {F C : Finset (Finset Nat)}
    (hf : IsArithInterSet N F) (subC : C⊆F) (ha : ∀ S∈C, a∈S) (hb : ∀ S∈C, b∈S)
    (bad : ∀ S∈C, ¬∃ l>0, (S : Set Nat).IsAPOfLength l) :
    #C ≤ N + 3*(b-a).divisors.card^2 := by
  classical
  let G := C.filter fun S => anchoredGood272 S a b
  let B := C.filter fun S => ¬anchoredGood272 S a b
  have sumC : #G+#B = #C := card_filter_add_card_filter_not _
  let D := (b-a).divisors
  let L := range 3 ×ˢ (D ×ˢ D)
  have tags (S : G) : ∃ q∈L, tagDescribes272 S.val a b q.1 q.2.1 q.2.2 := by
    obtain ⟨hc,hg⟩ := mem_filter.mp S.property
    obtain ⟨j,hj,d,hd,e,he,ok⟩ := anchoredGridTag272 hab (ha _ hc) (hb _ hc) hg (bad _ hc)
    exact ⟨(j,d,e),mem_product.mpr ⟨mem_range.mpr hj,mem_product.mpr ⟨hd,he⟩⟩,ok⟩
  let f (S : G) : L := ⟨(tags S).choose,(tags S).choose_spec.1⟩
  have hf' : Function.Injective f := by
    intro S T he
    have hsc := (mem_filter.mp S.property).1
    have htc := (mem_filter.mp T.property).1
    have he' : (tags S).choose = (tags T).choose := congrArg Subtype.val he
    have hq := mem_product.mp (show (tags S).choose ∈ L from (tags S).choose_spec.1)
    obtain ⟨hd,he⟩ := mem_product.mp hq.2
    apply Subtype.ext
    apply tagUnique272 hab hd he hf (subC hsc) (subC htc) (ha _ hsc) (ha _ htc) (hb _ hsc) (hb _ htc)
      (tags S).choose_spec.2
    rw [he']
    exact (tags T).choose_spec.2
  have hgcard : #G ≤ 3*D.card^2 := by
    simpa [L,card_product,pow_two] using card_le_card_of_injective hf'
  have wit (S : B) : ∃ z∈S.val, ¬arithHull272 {a,b,z} ⟨a,by simp⟩ ⊆ S.val := by
    obtain ⟨hc,hn⟩ := mem_filter.mp S.property
    by_contra! all
    apply hn
    intro z hz
    let T : Finset ℕ := {a,b,z}
    have hT : T.Nonempty := ⟨a,by simp [T]⟩
    have h₂ : 2 ≤ #T := by
      have hsub : ({a,b} : Finset Nat) ⊆ T := by simp [T,insert_subset_iff,singleton_subset_iff]
      simpa [hab.ne] using card_le_card hsub
    obtain ⟨l,_,i,d,hp⟩ := hullIsAP272 hT h₂
    exact ⟨_,l,i,d,hp,all z hz,subsetHull272 T hT (by simp [T]),
      subsetHull272 T hT (by simp [T]),subsetHull272 T hT (by simp [T])⟩
  let w (S : B) : Icc 1 N := ⟨(wit S).choose,
    mem_powerset.mp (hf.1 (subC (mem_filter.mp S.property).1)) (wit S).choose_spec.1⟩
  have hw : Function.Injective w := by
    intro S T he
    have e : (wit S).choose = (wit T).choose := congrArg Subtype.val he
    have sub (X : B) : ({a,b,(wit X).choose} : Finset Nat) ⊆ X.val := by
      have hxc := (mem_filter.mp X.property).1
      exact insert_subset_iff.mpr ⟨ha _ hxc,insert_subset_iff.mpr ⟨hb _ hxc,singleton_subset_iff.mpr (wit X).choose_spec.1⟩⟩
    exact Subtype.ext (privateWitness272 hf _ (subC (mem_filter.mp S.property).1)
      (subC (mem_filter.mp T.property).1) (sub S) (e ▸ sub T) (wit S).choose_spec.2)
  have hbcard : #B ≤ N := by simpa [Nat.card_Icc] using card_le_card_of_injective hw
  dsimp [D] at hgcard
  omega

theorem pairLinear272 {N a b : Nat} (hab : a< b) (hbN : b ≤ N) {F C : Finset (Finset Nat)}
    (hf : IsArithInterSet N F) (subC : C⊆F) (ha : ∀ S∈C, a∈S) (hb : ∀ S∈C, b∈S)
    (bad : ∀ S∈C, ¬∃ l>0, (S : Set Nat).IsAPOfLength l) : #C ≤ 62209*N := by
  have hc := pairCensus272 hab hf subC ha hb bad
  have hd := divisorFourth272 (n := b-a) (by omega)
  have le₁ : (b-a).divisors.card^2 ≤ (b-a).divisors.card^4 := by
    rcases Nat.eq_zero_or_pos (b-a).divisors.card with h | h
    · simp [h]
    · exact Nat.pow_le_pow_right h (by decide)
  omega

end OpenProofs.Lib.Erdos272Codegree

end

section

/- The quadratic estimate for the maximum of the admissible family sizes. -/

open Finset Erdos272 Filter Asymptotics
open OpenProofs.Lib.Erdos272AP OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Codegree
open OpenProofs.Lib.Erdos272Incidence OpenProofs.Lib.Erdos272Cross
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272Family

namespace OpenProofs.Lib.Erdos272Quadratic

theorem familyQuadratic272 {N : Nat} (hn : 1≤ N) {F : Finset (Finset Nat)} (hf : IsArithInterSet N F) :
    #F ≤ (62210^2+9)*N^2 := by
  classical
  have nle : N≤ N^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right N hn
  by_cases size : 2≤#F
  · let C := F.filter fun S => ¬progressionMember272 S
    let P := F.filter progressionMember272
    let A := P.filter fun S => 2≤#S
    let I := P.filter fun S => ¬2≤#S
    have subC : C⊆F := filter_subset ..
    have bad (S : Finset Nat) (hs : S∈C) : ¬progressionMember272 S := (mem_filter.mp hs).2
    have subA : A⊆F := (filter_subset ..).trans (filter_subset ..)
    have subI : I⊆F := (filter_subset ..).trans (filter_subset ..)
    have ground (S : Finset Nat) (hs : S∈F) : S⊆Icc 1 N := mem_powerset.mp (hf.1 hs)
    have cc (x y : Nat) (hxy : x< y) (hy : y∈Icc 1 N) : #(jointly272 C x y) ≤ 62209*N := by
      apply pairLinear272 hxy (mem_Icc.mp hy).2 hf ((filter_subset ..).trans subC)
      · intro S hs; exact (mem_filter.mp hs).2.1
      · intro S hs; exact (mem_filter.mp hs).2.2
      · intro S hs; exact bad S (mem_filter.mp hs).1
    have bC : #C ≤ 62210^2*N^2 := by
      have hU : #(Icc 1 N) = N := by simp [Nat.card_Icc]
      have h := crookedSize272 (U:=Icc 1 N) (C:=C) 62209
        (fun S hs => ground S (subC hs))
        (fun _ hs _ ht => meetsFamily272 hf size (subC hs) (subC ht))
        (fun x _ => by rw [hU]; exact centerSquare272 (x:=x) hf subC bad) (by
          intro x hx y hy he
          rw [hU]
          rcases lt_or_gt_of_ne he with h | h
          · exact cc x y h hy
          · have e : jointly272 C x y = jointly272 C y x := by simp [jointly272,and_comm]
            rw [e]
            exact cc y x h hx)
      simpa [hU] using h
    have bA : #A ≤ 8*N^2 := largeProgressions272 (fun S hs => ground S (subA hs))
      (fun _ hs _ ht => by obtain ⟨x,_,hm⟩ := meetsFamily272 hf size (subA hs) (subA ht); exact ⟨x,hm⟩)
      (fun _ hs => (mem_filter.mp hs).2) (fun _ hs => (mem_filter.mp (mem_filter.mp hs).1).2)
    have bI : #I≤ N := smallSetsBound272 (fun S hs => ground S (subI hs)) (by
      intro S hs
      obtain ⟨x,_,hx,_⟩ := meetsFamily272 hf size (subI hs) (subI hs)
      have hp := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
      have h₂ : ¬2≤#S := (mem_filter.mp hs).2
      omega)
    have hF : #P+#C = #F := card_filter_add_card_filter_not _
    have hP : #A+#I = #P := card_filter_add_card_filter_not _
    norm_num at bC ⊢
    omega
  · have hpos : 0<(62210^2+9)*N^2 := by positivity
    omega

theorem quadraticMaximum272 :
    (fun N ↦ (maxArithInterCard N : ℝ)) =O[atTop] fun N ↦ (N : ℝ)^2 := by
  refine isBigO_iff.mpr ⟨62210^2+9,?_⟩
  filter_upwards [eventually_ge_atTop (1:Nat)] with N hN
  obtain ⟨F,hf,he⟩ := maximalFamily272 N
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (maxArithInterCard N) : (0:ℝ) ≤ _),
    abs_of_nonneg (sq_nonneg (N:ℝ))]
  rw [← he]
  exact_mod_cast familyQuadratic272 hN hf

end OpenProofs.Lib.Erdos272Quadratic

end
