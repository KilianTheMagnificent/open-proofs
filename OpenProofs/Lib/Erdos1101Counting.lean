import OpenProofs.Lib.Erdos1101Sieve
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import OpenProofs.Lib.Erdos1101Blocks
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! Counting selections that cover a fixed set using permutations and a generating product. -/

namespace OpenProofs.Lib.Erdos1101

open Finset

/-- Number of block selections meeting every one of a specified family of disjoint divisor sets. -/
noncomputable def coverChoices {I : Type*} [Fintype I] (B : Finset ℕ) (b : ℕ)
    (D : I → Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact (B.powersetCard b).filter (fun S => ∀ i, ∃ p ∈ D i, p ∈ S)

theorem single_block_cover {I : Type*} [Fintype I] (B : Finset ℕ) (b : ℕ)
    (D : I → Finset ℕ) (hsub : ∀ i, D i ⊆ B)
    (hdis : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hcap : 2*b ≤ B.card) (hd : Fintype.card I ≤ b) :
    (coverChoices B b D).card * ((B.card+1)/2)^Fintype.card I ≤
      (∏ i, (D i).card) * (B.powersetCard b).card * b.descFactorial (Fintype.card I) := by
  classical
  let E := Fintype.piFinset D
  let T (f : I → ℕ) := univ.image f
  let forced (f : I → ℕ) := (B.powersetCard b).filter (T f ⊆ ·)
  have hu : coverChoices B b D ⊆ E.biUnion forced := by
    intro S hS
    obtain ⟨hbs, hs⟩ := mem_filter.mp hS
    choose f hfD hfS using hs
    refine mem_biUnion.mpr ⟨f, Fintype.mem_piFinset.mpr hfD, mem_filter.mpr ⟨hbs, ?_⟩⟩
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact hfS i
  have hf (f : I → ℕ) (h : f ∈ E) :
      (forced f).card * ((B.card+1)/2)^Fintype.card I ≤
        (B.powersetCard b).card * b.descFactorial (Fintype.card I) := by
    have hm := Fintype.mem_piFinset.mp h
    have inj : Function.Injective f := by
      intro i j heq
      by_contra hn
      exact disjoint_left.mp (hdis hn) (hm i) (heq ▸ hm j)
    have hc : (T f).card = Fintype.card I := by simp [T, card_image_of_injective _ inj]
    have hs : T f ⊆ B := by
      rintro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact hsub i (hm i)
    simpa only [forced, hc] using forced_choice_bound hs (hc.trans_le hd) hcap
  calc
    _ ≤ (∑ f ∈ E, (forced f).card) * ((B.card+1)/2)^Fintype.card I :=
      Nat.mul_le_mul_right _ ((card_le_card hu).trans card_biUnion_le)
    _ = ∑ f ∈ E, ((forced f).card * _) := sum_mul ..
    _ ≤ ∑ _f ∈ E, ((B.powersetCard b).card * b.descFactorial (Fintype.card I)) := sum_le_sum hf
    _ = _ := by simp [E, Fintype.card_piFinset, Nat.mul_assoc]

theorem cover_impossible {I : Type*} [Fintype I] (B : Finset ℕ) (b : ℕ)
    (D : I → Finset ℕ) (hdis : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hd : b < Fintype.card I) : coverChoices B b D = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  obtain ⟨hS, hchoose⟩ := mem_filter.mp hs
  choose f hf hm using hchoose
  have hinj : Function.Injective (fun i => (⟨f i, hm i⟩ : ↥S)) := by
    intro i j hij
    have he : f i = f j := congrArg Subtype.val hij
    by_contra hn
    exact disjoint_left.mp (hdis hn) (hf i) (he ▸ hf j)
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe, (mem_powersetCard.mp hS).2] at hc
  omega

/-- A positive evaluation of a polynomial bounds any single coefficient. -/
theorem allocation_coefficient {I : Type*} [Fintype I] [DecidableEq I] (b : I → ℕ)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) {M : ℕ} {z : ℝ} (hz : 0 < z) :
    z^M * (∑ d ∈ (Fintype.piFinset fun i => range (b i+1)).filter (fun d => ∑ i, d i = M),
      ∏ i, ((b i).choose (d i) : ℝ) * a i ^ d i) ≤
      ∏ i, (1+z*a i)^b i := by
  classical
  let U := Fintype.piFinset fun i => range (b i+1)
  let V := U.filter fun d => ∑ i, d i = M
  let term (i : I) (k : ℕ) := ((b i).choose k : ℝ) * (z*a i)^k
  change z^M * (∑ d ∈ V, _) ≤ _
  rw [mul_sum]
  calc
    _ = ∑ d ∈ V, ∏ i, term i (d i) := by
      apply sum_congr rfl
      intro d hd
      rw [← (mem_filter.mp hd).2, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      simp only [term, mul_pow]
      ring
    _ ≤ ∑ d ∈ U, ∏ i, term i (d i) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun d _ _ => prod_nonneg (fun i _ => by have := ha i; dsimp [term]; positivity))
    _ = _ := by
      rw [← prod_univ_sum]
      apply prod_congr rfl
      intro i _
      rw [add_comm 1, add_pow]
      apply sum_congr rfl
      intro k _
      simp [term, mul_comm]

end OpenProofs.Lib.Erdos1101

namespace OpenProofs.Lib.Erdos1101

open Finset

/-- A fixed family of targets assigned to one large block. -/
theorem large_block_fraction {I : Type*} [Fintype I] (R b : ℕ) (hb : 20 ≤ b)
    (D : I → Finset ℕ) (hB : ∀ i, D i ⊆ primeBlock b)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hcard : ∀ i, b * (D i).card ≤ R+2) :
    ((coverChoices (primeBlock b) b D).card : ℝ) ≤
      ((primeBlock b).powersetCard b).card * (b.descFactorial (Fintype.card I) : ℝ) *
        (8*(R+2 : ℝ)/2^b)^(Fintype.card I) := by
  classical
  let B := primeBlock b
  let K := (B.card+1)/2
  let n := Fintype.card I
  let C := (B.powersetCard b).card
  let W := (coverChoices B b D).card
  change (W:ℝ) ≤ (C:ℝ)*(b.descFactorial n : ℝ)*(8*(R+2 : ℝ)/2^b)^n
  by_cases hd : n ≤ b
  · have hp := primeBlock_card b hb
    have h1 : W * K^n ≤ (∏ i, (D i).card) * C * b.descFactorial n :=
      single_block_cover B b D hB hdis hp.2 hd
    have hk : B.card ≤ 2*K := by dsimp [K]; omega
    have hbK : 2^b ≤ 8*b*K := by
      have hh := Nat.mul_le_mul_left (4*b) hk
      have hp1 : 2^b < 4*b*B.card := hp.1
      nlinarith
    have h0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hk0 : 0 < (K:ℝ) := by
      have : 0 < K := by
        by_contra! h
        rw [show K=0 by omega, Nat.mul_zero] at hbK
        have : 0 < (2:ℕ)^b := by positivity
        omega
      exact_mod_cast this
    have hD (i : I) : ((D i).card : ℝ) ≤ (R+2 : ℝ)/(b:ℝ) := by
      apply (le_div_iff₀ h0).mpr
      exact_mod_cast (Nat.mul_comm _ _ ▸ hcard i : (D i).card*b ≤ R+2)
    have hfrac : (R+2 : ℝ)/(b:ℝ) ≤ 8*(R+2 : ℝ)/2^b * K := by
      apply (div_le_iff₀ h0).mpr
      have hbr : (2:ℝ)^b ≤ 8*(b:ℝ)*K := by exact_mod_cast hbK
      have hpow : 0 < (2:ℝ)^b := by positivity
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hbr (show 0 ≤ (R:ℝ)+2 by positivity)]
    have hh : (∏ i, ((D i).card : ℝ)) ≤ (8*(R+2 : ℝ)/2^b*K)^n := by
      calc
        _ ≤ ∏ _i : I, (8*(R+2 : ℝ)/2^b*K) := prod_le_prod (by intros; positivity)
          (fun i _ => (hD i).trans hfrac)
        _ = _ := by simp [n]
    apply (mul_le_mul_iff_left₀ (pow_pos hk0 n)).mp
    calc
      _ ≤ (∏ i, ((D i).card : ℝ)) * C * (b.descFactorial n : ℝ) := by exact_mod_cast h1
      _ ≤ (8*(R+2 : ℝ)/2^b*K)^n*C*(b.descFactorial n : ℝ) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · have he := cover_impossible B b D hdis (lt_of_not_ge hd)
    simp only [W, he, card_empty, Nat.cast_zero]
    positivity

/-- The choices for a fixed assignment of targets to blocks form a Cartesian product. -/
noncomputable def fullCovers {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] (B : I → Finset ℕ)
    (b : I → ℕ) (D : I → J → Finset ℕ) : Finset (I → Finset ℕ) := by
  classical
  exact (Fintype.piFinset fun i => (B i).powersetCard (b i)).filter
    (fun v => ∀ j, ∃ i, ∃ p ∈ D i j, p ∈ v i)

theorem full_cover_union {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (B : I → Finset ℕ) (b : I → ℕ) (D : I → J → Finset ℕ) :
    (fullCovers B b D).card ≤ ∑ β : J → I, ∏ i,
      (coverChoices (B i) (b i) (fun j : {j // β j = i} => D i j)).card := by
  classical
  let choices (β : J → I) (i : I) := coverChoices (B i) (b i) (fun j : {j // β j = i} => D i j)
  have hsub : fullCovers B b D ⊆ univ.biUnion (fun β : J → I => Fintype.piFinset (choices β)) := by
    intro v hv
    obtain ⟨hvB, hD⟩ := mem_filter.mp hv
    choose β f hf hf' using hD
    refine mem_biUnion.mpr ⟨β, mem_univ _, Fintype.mem_piFinset.mpr (fun i => ?_)⟩
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mp hvB i, ?_⟩
    intro j
    obtain ⟨j, rfl⟩ := j
    exact ⟨f j, hf j, hf' j⟩
  exact (card_le_card hsub).trans (by simpa only [Fintype.card_piFinset] using
    (card_biUnion_le (s := univ) (t := fun β : J → I => Fintype.piFinset (choices β))))

end OpenProofs.Lib.Erdos1101

namespace OpenProofs.Lib.Erdos1101

open Finset

def occupancy {I J : Type*} [Fintype J] [DecidableEq I] (β : J → I) (i : I) :=
  Fintype.card {j // β j = i}

private theorem labels_per_profile {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (d : I → ℕ) :
    (univ.filter (fun β : J → I => occupancy β = d)).card *
      (∏ i, (d i).factorial) ≤ (Fintype.card J).factorial := by
  classical
  let A := {β : J → I // occupancy β = d}
  let P := (i : I) → Equiv.Perm (Fin (d i))
  let V := (Σ i, Fin (d i))
  let rank (β : A) (i : I) : {j // β.val j = i} ≃ Fin (d i) :=
    Fintype.equivFinOfCardEq (congrFun β.2 i)
  let index (β : A) (p : P) : V ≃ J :=
    (Equiv.sigmaCongrRight fun i => (p i).trans (rank β i).symm).trans (Equiv.sigmaFiberEquiv β.val)
  have proj (β : A) (p : P) (v : V) : β.val (index β p v) = v.1 :=
    ((rank β v.1).symm (p v.1 v.2)).2
  let enc (u : A × P) : J ≃ V := (index u.1 u.2).symm
  have inj : Function.Injective enc := by
    rintro ⟨u,p⟩ ⟨v,q⟩ hh
    have he : index u p = index v q := by simpa [enc] using congrArg Equiv.symm hh
    have hβ : u = v := by
      apply Subtype.ext
      funext j
      obtain ⟨x,rfl⟩ := (index u p).surjective j
      exact (proj u p x).trans ((he ▸ proj v q x).symm)
    subst v
    have hpq : p = q := by
      funext i
      apply Equiv.ext
      intro x
      apply (rank u i).symm.injective
      apply Subtype.ext
      exact DFunLike.congr_fun he ⟨i,x⟩
    subst q
    rfl
  by_cases ha : Nonempty A
  · have hh := Fintype.card_le_of_injective enc inj
    rw [Fintype.card_prod, Fintype.card_equiv (index ha.some (fun _ => Equiv.refl _)).symm] at hh
    simpa [A,P,Fintype.card_subtype, Fintype.card_pi, Fintype.card_perm] using hh
  · have he : (univ.filter (fun β : J → I => occupancy β = d)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun β h => ha ⟨⟨β,(mem_filter.mp h).2⟩⟩
    simp [he]

theorem sharp_allocation {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (b : I → ℕ) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ β : J → I, ∏ i, ((b i).descFactorial (occupancy β i) : ℝ) * a i ^ occupancy β i) ≤
      (Fintype.card J).factorial *
        (∑ d ∈ (Fintype.piFinset fun i => range (b i+1)).filter (fun d => ∑ i, d i = Fintype.card J),
          ∏ i, ((b i).choose (d i) : ℝ) * a i ^ d i) := by
  classical
  let M := Fintype.card J
  let U := (Fintype.piFinset fun i => range (b i+1)).filter (fun d => ∑ i, d i = M)
  let K (d : I → ℕ) := ∏ i, ((b i).choose (d i) : ℝ) * a i ^ d i
  let W (β : J → I) := ∏ i, ((b i).descFactorial (occupancy β i) : ℝ) * a i ^ occupancy β i
  have hsum (β : J → I) : ∑ i, occupancy β i = M := by
    simpa [M,occupancy] using Fintype.card_congr (Equiv.sigmaFiberEquiv β)
  have ht (β : J → I) : W β ≠ 0 → occupancy β ∈ U := by
    intro h
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_), hsum β⟩
    by_contra! hlt
    apply h
    apply prod_eq_zero (mem_univ i)
    simp [(Nat.descFactorial_eq_zero_iff_lt.mpr (show b i < occupancy β i by omega))]
  have hW (β : J → I) (d : I → ℕ) (hd : occupancy β = d) : W β = (∏ i, ((d i).factorial : ℝ)) * K d := by
    simp only [W,K,hd,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← prod_mul_distrib]
    apply prod_congr rfl
    intros; ring
  calc
    _ = ∑ β : J → I, W β := rfl
    _ = ∑ d ∈ U, ∑ β ∈ univ.filter (fun β : J → I => occupancy β = d), W β := by
      rw [sum_fiberwise_eq_sum_filter]
      exact (sum_filter_of_ne (fun β _ => ht β)).symm
    _ ≤ ∑ d ∈ U, (M.factorial : ℝ)*K d := by
      apply sum_le_sum
      intro d _
      let F := univ.filter (fun β : J → I => occupancy β = d)
      change ∑ β ∈ F, W β ≤ _
      calc
        _ = ∑ _β ∈ F, (∏ i, ((d i).factorial : ℝ))*K d :=
          sum_congr rfl (fun β h => hW β d (mem_filter.mp h).2)
        _ = ((F.card : ℝ)*(∏ i, ((d i).factorial : ℝ)))*K d := by simp [mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (labels_per_profile (J := J) d)) (by
          apply prod_nonneg
          intro i _
          have := ha i
          positivity)
    _ = _ := (mul_sum ..).symm



noncomputable def sharpCost (R M : ℕ) : ℝ :=
  M.factorial * (8*(R+2:ℝ))^M * Real.exp (3*(weight M:ℝ)+2)

theorem sharp_full_cover {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (R : ℕ) (o : I → ℕ) (hinj : Function.Injective o) (hmax : ∀ i, 20+o i ≤ R+2)
    (D : I → J → Finset ℕ) (hB : ∀ i j, D i j ⊆ primeBlock (20+o i))
    (hdis : ∀ i, Pairwise fun j k => Disjoint (D i j) (D i k))
    (hcard : ∀ i j, (20+o i)*(D i j).card ≤ R+2) :
    ((fullCovers (fun i => primeBlock (20+o i)) (fun i => 20+o i) D).card : ℝ) *
        2^mass (Fintype.card J) ≤
      (∏ i, (((primeBlock (20+o i)).powersetCard (20+o i)).card : ℝ)) * sharpCost R (Fintype.card J) := by
  classical
  let b (i : I) := 20+o i
  let B (i : I) := primeBlock (b i)
  let M := Fintype.card J
  let c : ℝ := 8*(R+2:ℝ)
  let a (i : I) := c/2^b i
  let z := (2:ℝ)^(weight M)/c
  let C (i : I) : ℝ := ((B i).powersetCard (b i)).card
  let F := fullCovers B b D
  let X (β : J → I) (i : I) := coverChoices (B i) (b i) (fun j : {j // β j = i} => D i j)
  let V := (Fintype.piFinset fun i => range (b i+1)).filter (fun d => ∑ i, d i = M)
  let G := ∑ d ∈ V, ∏ i, ((b i).choose (d i) : ℝ)*a i ^ d i
  have hp : 0 < c := by dsimp [c]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have ha (i : I) : 0 ≤ a i := by dsimp [a]; positivity
  have hC : 0 ≤ ∏ i, C i := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have fixed (β : J → I) : (∏ i, ((X β i).card : ℝ)) ≤
      (∏ i, C i) * ∏ i, ((b i).descFactorial (occupancy β i) : ℝ) * a i ^ occupancy β i := by
    rw [← prod_mul_distrib]
    apply prod_le_prod (by intros; positivity)
    intro i _
    have hd : Pairwise (fun j k : {j // β j = i} => Disjoint (D i j) (D i k)) :=
      fun j k h => hdis i (Subtype.val_injective.ne h)
    simpa only [X,C,B,a,c,occupancy,mul_assoc] using large_block_fraction R (b i) (by dsimp [b]; omega)
      (fun j : {j // β j = i} => D i j) (fun j => hB i j) hd (fun j => hcard i j)
  have hf : (F.card : ℝ) ≤ (∏ i, C i)*M.factorial*G := by
    calc
      _ ≤ ∑ β : J → I, ∏ i, ((X β i).card : ℝ) := by exact_mod_cast full_cover_union B b D
      _ ≤ _ := sum_le_sum (fun β _ => fixed β)
      _ = (∏ i, C i) * (∑ β : J → I, ∏ i, ((b i).descFactorial (occupancy β i) : ℝ)*a i ^ occupancy β i) :=
        (mul_sum ..).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left (sharp_allocation (J := J) b a ha) hC).trans_eq (mul_assoc ..).symm
  let N := max (R+2) (blockIndex M)
  let factor (j : ℕ) := (1+(2:ℝ)^(weight M)/2^(20+j))^(20+j)
  have hpoly : (z^M * G) * 2^(mass M) ≤ 2^(M*weight M)*Real.exp (3*(weight M : ℝ)+2) := by
    refine (mul_le_mul_of_nonneg_right (allocation_coefficient (M := M) b a ha hz) (by positivity)).trans ?_
    have he (i : I) : (1+z*a i)^b i = factor (o i) := by
      dsimp [z,a,b,factor]; field_simp
    simp_rw [he]
    have hsub : univ.image o ⊆ range N := by
      intro j hj
      rcases mem_image.mp hj with ⟨i,_,rfl⟩
      have := hmax i
      exact mem_range.mpr (lt_of_lt_of_le (by omega : o i < R+2) (le_max_left ..))
    have hf1 (j : ℕ) : 1 ≤ factor j := by
      apply one_le_pow₀
      have hx : 0 ≤ (2:ℝ)^weight M / 2^(20+j) := by positivity
      linarith
    rw [← prod_image hinj.injOn]
    exact (mul_le_mul_of_nonneg_right (prod_le_prod_of_subset_of_one_le hsub
      (fun j _ => zero_le_one.trans (hf1 j)) (fun j _ _ => hf1 j)) (by positivity)).trans
      (dyadic_polynomial M N (le_max_right ..))
  have heq : 2^(M*weight M) = z^M*c^M := by
    rw [← mul_pow, show z*c = (2:ℝ)^weight M from div_mul_cancel₀ _ hp.ne', Nat.mul_comm M, pow_mul]
  rw [heq] at hpoly
  have hs : G*2^mass M ≤ c^M*Real.exp (3*(weight M:ℝ)+2) := by
    apply (mul_le_mul_iff_right₀ (pow_pos hz M)).mp
    simpa only [mul_assoc] using hpoly
  change (F.card:ℝ)*2^mass M ≤ (∏ i, C i)*(M.factorial*c^M*Real.exp _)
  calc
    _ ≤ ((∏ i, C i)*M.factorial*G)*2^mass M := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = ((∏ i, C i)*M.factorial)*(G*2^mass M) := by ring
    _ ≤ ((∏ i, C i)*M.factorial)*(c^M*Real.exp (3*(weight M:ℝ)+2)) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hC (Nat.cast_nonneg _))
    _ = _ := by ring

end OpenProofs.Lib.Erdos1101
