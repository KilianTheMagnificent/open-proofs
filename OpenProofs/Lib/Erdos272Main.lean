import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OpenProofs.Lib.Erdos272CertDefs
import OpenProofs.Lib.Erdos272CertTreesAC
import OpenProofs.Lib.Erdos272CertTreesB3
import OpenProofs.Lib.Erdos272Quadratic

/-! The uniform upper bound for families with arithmetic-progression intersections. Each named namespace supplies one step of the argument. -/

section

/- Many pairs in a middle block have short span, by a uniform subdivision. -/

open Finset

namespace OpenProofs.Lib.Erdos272ShortPairs

theorem shortPairs272 {Y : Finset Nat} {a b m : Nat} (hm : 0< m) (ab : a≤ b)
    (inside : ∀ y∈Y,a≤ y ∧ y≤ b) :
    ∃ P : Finset (Finset Nat), #Y^2≤ m*(2*#P+#Y) ∧ P⊆Y.powersetCard 2 ∧
      ∀ q∈P,∀ u∈q,∀ v∈q,m*(v-u)≤ b-a := by
  let D := b-a+1
  let f (x : Nat) := ((x-a)*m)/D
  let V (i : Nat) := Y.filter (fun y => f y=i)
  let R := range m
  let P := R.biUnion (fun i => (V i).powersetCard 2)
  have dp : 0< D := Nat.zero_lt_succ _
  have fit (x) (hx : x∈Y) : f x∈R := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    have h := inside x hx
    have : x-a< D := by dsimp [D]; omega
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right this hm
  have total : #Y = ∑ i∈R,#(V i) := card_eq_sum_card_fiberwise fit
  have dis : (R : Set Nat).PairwiseDisjoint (fun i => (V i).powersetCard 2) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro q qi qj
    obtain ⟨inc,card⟩ := mem_powersetCard.mp qi
    obtain ⟨x,hx⟩ := (show q.Nonempty from card_pos.mp (by omega))
    exact ne ((mem_filter.mp (inc hx)).2.symm.trans (mem_filter.mp ((mem_powersetCard.mp qj).1 hx)).2)
  have count : #P=∑ i∈R,(#(V i)).choose 2 := by simp only [P,card_biUnion dis,card_powersetCard]
  have pair (n : Nat) : 2*n.choose 2+n=n^2 := by
    exact_mod_cast (show (2:ℚ)*(n.choose 2:ℚ)+n=(n:ℚ)^2 by rw [Nat.cast_choose_two]; ring)
  have bal : 2*#P+#Y = ∑ i∈R,#(V i)^2 := by
    rw [count,total,mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun i _ => pair _)
  have sq := sq_sum_le_card_mul_sum_sq (s:=R) (f:=fun i => #(V i))
  rw [←total,←bal,show #R=m from card_range _] at sq
  refine ⟨P,sq,?_,?_⟩
  · intro q h
    obtain ⟨i,_,inc⟩ := mem_biUnion.mp h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp inc
    exact mem_powersetCard.mpr ⟨sub.trans (filter_subset ..),sz⟩
  · intro q h u hu v hv
    obtain ⟨i,_,inc⟩ := mem_biUnion.mp h
    have pu := mem_filter.mp ((mem_powersetCard.mp inc).1 hu)
    have pv := mem_filter.mp ((mem_powersetCard.mp inc).1 hv)
    have low := inside _ pu.1
    have high := inside _ pv.1
    have lu := Nat.div_mul_le_self ((u-a)*m) D
    have lv := Nat.mod_lt ((v-a)*m) dp
    have ev := Nat.mod_add_div ((v-a)*m) D
    change f u*D≤_ at lu
    change _+D*(f v)=_ at ev
    rw [pu.2] at lu
    rw [pv.2,Nat.mul_comm D i] at ev
    rw [Nat.mul_comm m (v-u)]
    by_cases ord : u≤ v
    · rw [show v-u=(v-a)-(u-a) by omega,Nat.sub_mul]
      have bound : (v-a)*m-(u-a)*m≤((v-a)*m)%D := by omega
      exact bound.trans ((Nat.le_sub_one_of_lt lv).trans_eq (show D-1=b-a by simp [D]))
    · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge ord)]

end OpenProofs.Lib.Erdos272ShortPairs

end

section

/- Three separated blocks of equal size among the ordered elements of a finite set. -/

open Finset

namespace OpenProofs.Lib.Erdos272Quantiles

theorem threeBlocks272 (S : Finset Nat) {k : Nat} (hk : 0< k) (fits : 3*k≤#S) :
    ∃ X Y Z : Finset Nat, ∃ a b, X⊆S ∧ Y⊆S ∧ Z⊆S ∧ #X=k ∧ #Y=k ∧ #Z=k ∧ a≤ b ∧
      (∀ x∈X,x< a) ∧ (∀ y∈Y,a≤ y ∧ y≤ b) ∧ (∀ z∈Z,b< z) := by
  let f := S.orderEmbOfFin rfl
  let g (o : Nat) (ho : o+k≤#S) (i : Fin k) : Fin S.card := ⟨o+i.val,by have := i.isLt; omega⟩
  let block (o : Nat) (ho : o+k≤#S) := (univ : Finset (Fin k)).image (fun i => f (g o ho i))
  have card (o) (ho : o+k≤#S) : #(block o ho)=k := by
    have inj : Function.Injective (fun i => f (g o ho i)) := by
      intro i j e
      have n := congrArg Fin.val (f.injective e)
      exact Fin.ext (Nat.add_left_cancel n)
    simp [block,card_image_of_injective _ inj]
  have sub (o) (ho : o+k≤#S) : block o ho⊆S := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact S.orderEmbOfFin_mem rfl _
  let i : Fin S.card := ⟨k,by omega⟩
  let j : Fin S.card := ⟨2*k-1,by omega⟩
  refine ⟨block 0 (by omega),block k (by omega),block (2*k) (by omega),f i,f j,
    sub 0 (by omega),sub k (by omega),sub (2*k) (by omega),card 0 (by omega),card k (by omega),card (2*k) (by omega),f.monotone (show i≤ j from (by change k≤2*k-1; omega)),?_,?_,?_⟩
  · intro x h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    apply f.strictMono
    change 0+t.val< k
    simp
  · intro y h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact ⟨f.monotone (show i≤ g k (by omega) t from (by change k≤ k+t.val; omega)),
      f.monotone (show g k (by omega) t≤ j from (by have := t.isLt; change k+t.val≤2*k-1; omega))⟩
  · intro z h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    apply f.strictMono
    change 2*k-1<2*k+t.val
    omega

end OpenProofs.Lib.Erdos272Quantiles

end

section

/- Quadratic estimates for the surplus and interpolation arguments. -/

namespace OpenProofs.Lib.Erdos272Killing

/-- The determinant condition controls the mixed term uniformly on a rectangle. -/
theorem surplusQuadratic272 {a b c x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c^2 ≤ 4*a*b) : c*x*y ≤ a*x^2+b*y^2 := by
  by_cases hz : a=0
  · subst a
    have : c=0 := by nlinarith [sq_nonneg c]
    subst c
    simpa using mul_nonneg hb (sq_nonneg y)
  have hp : 0 < 4*a := mul_pos (by norm_num) (lt_of_le_of_ne ha (Ne.symm hz))
  have h := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg y)
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith only [h,sq_nonneg (2*a*x-c*y)]

/-- For a killed class, an element already counted in the surplus contributes its
    surplus weight; all other elements contribute their killing weight. -/
theorem singleClassLoss272 {k u w l : ℝ} (hu : 0 ≤ u) (hk : u ≤ k) :
    min w l*k ≤ w*(k-u)+l*u := by
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left w l) (sub_nonneg.mpr hk)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right w l) hu
  linarith

theorem mixedClassLoss272 {all special ua us tau l : ℝ}
    (hs : 0 ≤ us) (hs' : us ≤ special) (ha : 0 ≤ ua) (ha' : ua ≤ all-special) :
    min (tau/2) l*all + (min (1-tau/2) l-min (tau/2) l)*special ≤
      tau/2*(all-special-ua)+(1-tau/2)*(special-us)+l*(ua+us) := by
  have x := singleClassLoss272 (w := tau/2) (l := l) ha ha'
  have y := singleClassLoss272 (w := 1-tau/2) (l := l) hs hs'
  linarith

/-- The area bound can be substituted after forming the combined score. -/
theorem combinedScoreMono272 {a b q Q fixed shift special w : ℝ}
    (hq : q ≤ Q) (hb : a ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    fixed+q-w*max (a*q+b) special+shift ≤ fixed+Q-w*max (a*Q+b) special+shift := by
  have hδ := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hq)
  have hmax : max (a*Q+b) special ≤ max (a*q+b) special+(Q-q) := by
    apply max_le
    · linarith [le_max_left (a*q+b) special]
    · linarith [le_max_right (a*q+b) special]
  have hww := mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hq)
  have hstep := mul_le_mul_of_nonneg_left hmax hw
  linarith

theorem intervalSurplus272 {x y m q err : ℝ}
    (h : q ≤ x*y-(x+y-m)^2/2+err) :
    (1/4:ℝ)*(x-y)^2+((x+y)/2-(52/100:ℝ)*m)^2+(96/10000:ℝ)*m^2-(52/100:ℝ)*err ≤
      (48/100:ℝ)*((x^2+y^2)/2+q)+(4/100:ℝ)*m^2/2-q := by
  linarith

theorem intervalSaving272 {x y m q err : ℝ} (h : q ≤ x*y-(x+y-m)^2/2+err) :
    (96/10000:ℝ)*m^2-(52/100:ℝ)*err ≤
      (48/100:ℝ)*((x^2+y^2)/2+q)+(4/100:ℝ)*m^2/2-q := by
  linarith [intervalSurplus272 h,sq_nonneg (x-y),sq_nonneg ((x+y)/2-(52/100:ℝ)*m)]

end OpenProofs.Lib.Erdos272Killing

end

section

/- Exact lattice points in an endpoint rectangle cut by a fixed length constraint. -/

open Finset

namespace OpenProofs.Lib.Erdos272Rectangle

def endpointPairs272 (x y m : Nat) : Finset (Nat × Nat) :=
  ((range (x+1)) ×ˢ (range (y+1))).filter fun p => p.1+p.2 ≤ m

theorem clipEndpoints272 (x y m : Nat) :
    endpointPairs272 x y m = endpointPairs272 (min x m) (min y m) m := by
  ext p
  simp only [endpointPairs272,mem_filter,mem_product,mem_range, Nat.lt_succ_iff,le_min_iff]
  omega

theorem endpointRows272 (x y m : Nat) (h : x ≤ m) :
    #(endpointPairs272 x y m) = ∑ i ∈ range (x+1), min (y+1) (m-i+1) := by
  classical
  simp only [endpointPairs272,card_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  have hi' : i≤ x := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [← card_filter]
  have e : (range (y+1)).filter (fun j => i+j ≤ m) = range (min (y+1) (m-i+1)) := by
    ext j
    simp only [mem_filter,mem_range,lt_min_iff]
    omega
  rw [e,card_range]

theorem rowTriangle272 {x y m : Nat} (hx : x ≤ m) (hy : y ≤ m) :
    2*(∑ i ∈ range (x+1), min (y+1) (m-i+1)) + (x+y-m)*(x+y-m+1) =
      2*(x+1)*(y+1) := by
  induction x with
  | zero => simp [Nat.sub_eq_zero_of_le hy, hy]
  | succ x ih =>
    have hx' : x ≤ m := by omega
    specialize ih hx'
    rw [sum_range_succ]
    by_cases small : x+y< m
    · have e : x+y-m=0 := by omega
      have e' : x+1+y-m=0 := by omega
      have r : min (y+1) (m-(x+1)+1)=y+1 := by omega
      simp only [e,e',r,zero_mul,add_zero] at *
      nlinarith only [ih]
    · have e : x+1+y-m=(x+y-m)+1 := by omega
      have r : min (y+1) (m-(x+1)+1)+(x+y-m+1)=y+1 := by omega
      simp only [e]
      nlinarith only [ih,r]

theorem endpointLattice272 {x y m : Nat} (hx : x ≤ m) (hy : y ≤ m) :
    2*#(endpointPairs272 x y m)+(x+y-m)*(x+y-m+1) = 2*(x+1)*(y+1) := by
  rw [endpointRows272 x y m hx]
  exact rowTriangle272 hx hy

theorem endpointAreaUpper272 {x y m : Nat} (hx : x ≤ m) (hy : y ≤ m) :
    (#(endpointPairs272 x y m) : ℚ) ≤ (x:ℚ)*y-(↑(x+y-m):ℚ)^2/2+x+y+1 := by
  have he : (2:ℚ)*#(endpointPairs272 x y m) + (↑(x+y-m):ℚ)*(↑(x+y-m)+1) =
      2*((x:ℚ)+1)*((y:ℚ)+1) := by exact_mod_cast endpointLattice272 hx hy
  nlinarith only [he,Nat.cast_nonneg (α:=ℚ) (x+y-m)]

end OpenProofs.Lib.Erdos272Rectangle

end

section

/- Two endpoint triangles and the crossing pairs missed by an interval family. -/

open Finset

namespace OpenProofs.Lib.Erdos272IntervalPairs

def gapEdges272 (c N : Nat) (I : Finset (Nat × Nat)) : Finset (Nat × Nat) :=
  (((Icc (c+1) N) ×ˢ (Icc (c+1) N))).filter fun p =>
    p.1< p.2 ∧ ∃ t∈I, (p.1< t.1 ∨ t.2< p.1) ∧ (p.2< t.1 ∨ t.2< p.2)

def orderedPairs272 (lo hi : Nat) : Finset (Nat × Nat) :=
  ((Icc lo hi) ×ˢ (Icc lo hi)).filter fun p => p.1< p.2

theorem intervalGapCount272 {c N L R : Nat} (I : Finset (Nat × Nat))
    (bounds : ∀ t∈I, c< t.1 ∧ t.1≤ L ∧ R≤ t.2 ∧ t.2≤ N)
    (overlap : L≤ R) (hL : ∃ t∈I, t.1=L) (hR : ∃ t∈I, t.2=R) :
    #(orderedPairs272 (c+1) (L-1)) + #(orderedPairs272 (R+1) N) + #I ≤
      #(gapEdges272 c N I) + 2*(N+1) := by
  classical
  obtain ⟨l,hl,hl'⟩ := hL
  obtain ⟨r,hr,hr'⟩ := hR
  have bL := bounds l hl
  have bR := bounds r hr
  let A := orderedPairs272 (c+1) (L-1)
  let B := orderedPairs272 (R+1) N
  let J := I.filter fun t => c+1< t.1 ∧ t.2< N
  let f (t : Nat × Nat) := (t.1-1,t.2+1)
  let E := J.image f
  have prop (i j : Nat) {p : Nat × Nat} (h : p∈orderedPairs272 i j) :
      i≤ p.1 ∧ p.1< p.2 ∧ p.2≤ j := by
    obtain ⟨hp,hlt⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact ⟨(mem_Icc.mp hx).1,hlt,(mem_Icc.mp hy).2⟩
  have lm (p : Nat × Nat) (hp : p∈A) : p.2< L := by have := prop _ _ hp; omega
  have rm (p : Nat × Nat) (hp : p∈B) : R< p.1 := (prop _ _ hp).1
  have em (p : Nat × Nat) (hp : p∈E) : p.1< L ∧ R< p.2 := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,extra⟩ := mem_filter.mp ht
    have := bounds t ht
    dsimp [f]
    omega
  have inj : Set.InjOn f (↑J) := by
    intro s hs t ht he
    have e₁ : s.1-1=t.1-1 := congrArg Prod.fst he
    have e₂ : s.2+1=t.2+1 := congrArg Prod.snd he
    have hs' := (mem_filter.mp (show s∈J from hs)).2
    have ht' := (mem_filter.mp (show t∈J from ht)).2
    exact Prod.ext (by omega) (by omega)
  have hecard : #E=#J := card_image_of_injOn inj
  have disAB : Disjoint A B := disjoint_left.mpr fun p ha hb => by
    have := lm _ ha; have := rm _ hb; have := (prop _ _ ha).2.1; omega
  have disE : Disjoint (A∪B) E := disjoint_left.mpr fun p hp he => by
    have := em _ he
    rcases mem_union.mp hp with ha | hb
    · have := lm _ ha; omega
    · have := rm _ hb; omega
  have sub : (A∪B)∪E ⊆ gapEdges272 c N I := by
    intro p hp
    rcases mem_union.mp hp with hab | he
    · rcases mem_union.mp hab with ha | hb
      · obtain ⟨h₁,h₂,h₃⟩ := prop _ _ ha
        have h := lm _ ha
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h₁,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,
          h₂,l,hl,Or.inl (by omega),Or.inl (by omega)⟩
      · obtain ⟨h₁,h₂,h₃⟩ := prop _ _ hb
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,h₃⟩⟩,
          h₂,r,hr,Or.inr (by omega),Or.inr (by omega)⟩
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      obtain ⟨hi,extra⟩ := mem_filter.mp ht
      have := bounds _ hi
      apply mem_filter.mpr
      dsimp [f]
      exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,
        by omega,t,hi,Or.inl (by omega),Or.inr (by omega)⟩
  have packed := card_le_card sub
  rw [card_union_of_disjoint disE,card_union_of_disjoint disAB,hecard] at packed
  have outer : I \ J ⊆ ({c+1} ×ˢ range (N+1)) ∪ (range (N+1) ×ˢ {N}) := by
    intro t ht
    obtain ⟨hi,hj⟩ := mem_sdiff.mp ht
    have := bounds _ hi
    have hbad : ¬(c+1< t.1 ∧ t.2< N) := fun h => hj (mem_filter.mpr ⟨hi,h⟩)
    by_cases h : t.1=c+1
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr h,mem_range.mpr (by omega)⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_range.mpr (by omega),mem_singleton.mpr (by omega)⟩)
  have ow := (card_le_card outer).trans (card_union_le ..)
  simp only [card_product,card_singleton,card_range,one_mul,mul_one] at ow
  have bal := card_sdiff_add_card_eq_card (show J⊆I from filter_subset ..)
  change #A+#B+#I ≤ _
  omega

end OpenProofs.Lib.Erdos272IntervalPairs

end

section

/- The possible normalized widths of a one-gap set on the positive side. -/

namespace OpenProofs.Lib.Erdos272SingleGap

theorem innerCoprime272 {k : Nat} (hk : 8≤ k) (even : 2∣k) :
    ∃ j, 2≤ j ∧ j≤ k-2 ∧ j.Coprime k := by
  let j := 2*(k/4)-1
  have eq : k-2*j=2 ∨ k-2*j=4 := by dsimp [j]; omega
  let g := j.gcd k
  have dj : g∣j := Nat.gcd_dvd_left ..
  have dk : g∣k := Nat.gcd_dvd_right ..
  have dsub := Nat.dvd_sub dk (dj.trans (dvd_mul_left j 2))
  have d4 : g∣4 := by
    rcases eq with e | e <;> rw [e] at dsub
    · exact dsub.trans (by decide : 2∣4)
    · exact dsub
  have upper : g≤4 := Nat.le_of_dvd (by decide) d4
  have odd : j%2=1 := by dsimp [j]; omega
  have gone : g=1 := by
    interval_cases g <;> omega
  exact ⟨j,by dsimp [j]; omega,by dsimp [j]; omega,gone⟩

theorem positiveGapWidth272 {k b : Nat} (b₂ : 2≤ b) (gap : b+2≤ k)
    (all : ∀ j, 2≤ j → j≤ b → k - j.gcd k ≤ b) : (k=4 ∨ k=6) ∧ k=b+2 := by
  have div := Nat.gcd_dvd_left 2 k
  have hk := all 2 (by decide) b₂
  have le := Nat.le_of_dvd (by decide : 0<2) div
  have eq : (2:Nat).gcd k=2 := by omega
  have even := Nat.gcd_dvd_right 2 k
  rw [eq] at even
  have bw : k=b+2 := by omega
  refine ⟨?_,bw⟩
  by_contra! no
  have big : 8≤ k := by omega
  obtain ⟨j,jlo,jhi,cop⟩ := innerCoprime272 big even
  have hg := all j jlo (by omega)
  change j.gcd k=1 at cop
  omega

end OpenProofs.Lib.Erdos272SingleGap

end

section

/- Recovering the side, step and normalized indices of a covered pair of vertices. -/

namespace OpenProofs.Lib.Erdos272PairCoordinates

def encodeOffsets272 (c side d i j : Nat) : Nat×Nat :=
  if side=0 then (c-j*d,c-i*d) else if side=1 then (c+i*d,c+j*d) else (c-i*d,c+j*d)

def decodeOffsets272 (c : Nat) (p : Nat×Nat) : Nat×Nat×Nat×Nat :=
  let d := (Nat.dist c p.1).gcd (Nat.dist c p.2)
  if p.2< c then (0,d,(c-p.2)/d,(c-p.1)/d)
  else if c< p.1 then (1,d,(p.1-c)/d,(p.2-c)/d)
  else (2,d,(c-p.1)/d,(p.2-c)/d)

theorem pairCoordinates272 {c side d i j : Nat} (hs : side<3) (hd : 0< d)
    (hi : 0< i) (hj : 0< j) (cop : i.Coprime j)
    (left : side=0 → j*d≤ c) (cross : side=2 → i*d≤ c) (same : side≠2 → i< j) :
    decodeOffsets272 c (encodeOffsets272 c side d i j) = (side,d,i,j) ∧
      (encodeOffsets272 c side d i j).1 < (encodeOffsets272 c side d i j).2 := by
  have a : 0< i*d := Nat.mul_pos hi hd
  have b : 0< j*d := Nat.mul_pos hj hd
  have g : (i*d).gcd (j*d) = d := by rw [Nat.gcd_mul_right,show i.gcd j=1 from cop]; simp
  have g' : (j*d).gcd (i*d)=d := (Nat.gcd_comm ..).trans g
  have below (z : Nat) (hz : z≤ c) : Nat.dist c (c-z)=z := by
    rw [Nat.dist_eq_sub_of_le_right (Nat.sub_le ..)]; omega
  have above (z : Nat) : Nat.dist c (c+z)=z := by rw [Nat.dist_eq_sub_of_le (Nat.le_add_right ..)]; simp
  interval_cases side
  · have lj := left rfl
    have order := Nat.mul_lt_mul_of_pos_right (same (by decide)) hd
    have li : i*d≤ c := by omega
    have range : c-i*d< c := by omega
    simp [encodeOffsets272,decodeOffsets272,range,below _ lj,below _ li,g',Nat.sub_sub_self lj,
      Nat.sub_sub_self li,Nat.mul_div_cancel _ hd]
    omega
  · have order := Nat.mul_lt_mul_of_pos_right (same (by decide)) hd
    have range : c< c+i*d := by omega
    simp [encodeOffsets272,decodeOffsets272,range,above,g,Nat.mul_div_cancel _ hd]
    omega
  · have li := cross rfl
    simp [encodeOffsets272,decodeOffsets272,below _ li,above,g,Nat.sub_sub_self li,Nat.mul_div_cancel _ hd]
    omega

end OpenProofs.Lib.Erdos272PairCoordinates

end

section

/- Periodic edge starts for long arithmetic progressions of a fixed step. -/

open Finset

namespace OpenProofs.Lib.Erdos272GridAnchors

def periodicStarts272 (N d L : Nat) := (range (N+1)).filter fun p => L∣p/d

theorem startCount272 (N : Nat) {d L : Nat} (hd : 0< d) (hL : 0< L) :
    #(periodicStarts272 N d L) ≤ N/L+d := by
  let R := range ((N/d)/L+1) ×ˢ range d
  let f (p : periodicStarts272 N d L) : R := ⟨((p.val/d)/L,p.val%d),by
    have hp := mem_filter.mp p.property
    have hle : (p.val/d)/L ≤ (N/d)/L := Nat.div_le_div_right (Nat.div_le_div_right (Nat.lt_succ_iff.mp (mem_range.mp hp.1)))
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),mem_range.mpr (Nat.mod_lt _ hd)⟩⟩
  have inj : Function.Injective f := by
    intro p q he
    have e₁ : (p.val/d)/L=(q.val/d)/L := congrArg Prod.fst (congrArg Subtype.val he)
    have e₂ : p.val%d=q.val%d := congrArg Prod.snd (congrArg Subtype.val he)
    have r₁ := Nat.mod_eq_zero_of_dvd (mem_filter.mp p.property).2
    have r₂ := Nat.mod_eq_zero_of_dvd (mem_filter.mp q.property).2
    have x := Nat.mod_add_div (p.val/d) L
    have y := Nat.mod_add_div (q.val/d) L
    rw [r₁,zero_add,e₁] at x
    rw [r₂,zero_add] at y
    have same := x.symm.trans y
    apply Subtype.ext
    exact (Nat.mod_add_div p.val d).symm.trans (by rw [same,e₂,Nat.mod_add_div])
  have count := card_le_card_of_injective inj
  simp only [R,card_product,card_range,Nat.add_mul,one_mul] at count
  have c₁ := Nat.div_mul_le_self (N/d) L
  have c₂ := (Nat.mul_le_mul_right d c₁).trans (Nat.div_mul_le_self N d)
  have hq : N/d/L*d ≤ N/L := (Nat.le_div_iff_mul_le hL).mpr (by rw [Nat.mul_right_comm]; exact c₂)
  omega

theorem twoAnchorEdges272 (a : Nat) {d L k : Nat} (hd : 0< d) (hL : 0< L) (len : 2*L+1≤ k) :
    ∃ i< L, i+L+1< k ∧ L∣(a+i*d)/d ∧ L∣(a+(i+L)*d)/d := by
  let q := a/d
  let i := if q%L=0 then 0 else L-q%L
  have hi : i< L := by
    dsimp [i]
    split <;> have := Nat.mod_lt q hL <;> omega
  have p : L∣q+i := by
    dsimp [i]
    split
    · rename_i he
      simpa using Nat.dvd_of_mod_eq_zero he
    · refine ⟨q/L+1,?_⟩
      have := Nat.mod_add_div q L
      have := Nat.mod_lt q hL
      rw [Nat.mul_add,Nat.mul_one]
      omega
  have q₁ : (a+i*d)/d=q+i := Nat.add_mul_div_right _ _ hd
  have q₂ : (a+(i+L)*d)/d=q+(i+L) := Nat.add_mul_div_right _ _ hd
  rw [← Nat.add_assoc] at q₂
  exact ⟨i,hi,by omega,q₁ ▸ p,q₂ ▸ Nat.dvd_add p dvd_rfl⟩

end OpenProofs.Lib.Erdos272GridAnchors

end

section

/- Monotonicity of the clipped rectangle area used in the interval cap. -/

namespace OpenProofs.Lib.Erdos272Area

def innerArea272 (u v m : ℚ) := u*v-(max 0 (u+v-m))^2/2
def clippedArea272 (x y m : ℚ) := innerArea272 (min x m) (min y m) m

theorem innerSymmetric272 (u v m : ℚ) : innerArea272 u v m = innerArea272 v u m := by
  simp only [innerArea272,mul_comm u v,add_comm u v]

theorem firstAreaMono272 {u v u' m : ℚ} (hu : u≤ u') (hv : 0≤ v) (hu' : u' ≤ m) :
    innerArea272 u v m ≤ innerArea272 u' v m := by
  let z := max 0 (u+v-m)
  let w := max 0 (u'+v-m)
  have z0 : 0≤ z := le_max_left ..
  have w0 : 0≤ w := le_max_left ..
  have zw : z≤ w := max_le_max_left _ (by linarith)
  have wv : w≤ v := max_le hv (by linarith)
  have step : w-z ≤ u'-u := by
    dsimp [w,z]
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith [le_max_left 0 (u+v-m)]
    · linarith [le_max_right 0 (u+v-m)]
  have loss := mul_le_mul step (show w+z≤2*v by linarith) (by linarith : 0≤ w+z) (by linarith)
  change u*v-z^2/2 ≤ u'*v-w^2/2
  nlinarith only [loss]

theorem heightAreaMono272 (u v : ℚ) {m n : ℚ} (h : m≤ n) :
    innerArea272 u v m ≤ innerArea272 u v n := by
  have hle : max 0 (u+v-n) ≤ max 0 (u+v-m) := max_le_max_left _ (by linarith)
  have hpow := pow_le_pow_left₀ (le_max_left 0 _) hle 2
  unfold innerArea272
  linarith

theorem clippedAreaMono272 {x y m X Y M : ℚ} (x₀ : 0≤ x) (y₀ : 0≤ y) (m₀ : 0 ≤ m)
    (hx : x≤ X) (hy : y≤ Y) (hm : m≤ M) : clippedArea272 x y m ≤ clippedArea272 X Y M := by
  unfold clippedArea272
  apply (heightAreaMono272 _ _ hm).trans
  have h₁ := firstAreaMono272 (m:=M) (min_le_min hx hm) (le_min y₀ m₀) (min_le_right X M)
  apply h₁.trans
  rw [innerSymmetric272 (min X M) (min y m),innerSymmetric272 (min X M) (min Y M)]
  exact firstAreaMono272 (min_le_min hy hm) (le_min (x₀.trans hx) (m₀.trans hm)) (min_le_right ..)

theorem clippedAreaNonneg272 {x y m : ℚ} (hx : 0≤ x) (hy : 0≤ y) (hm : 0 ≤ m) :
    0 ≤ clippedArea272 x y m := by
  simpa [clippedArea272,innerArea272] using
    (clippedAreaMono272 (x:=0) (y:=0) (m:=0) le_rfl le_rfl le_rfl hx hy hm)

end OpenProofs.Lib.Erdos272Area

end

section

/- Exact inclusion-exclusion for the four small primes in a finite rectangle. -/

open Finset OpenProofs.Lib.Erdos272Sieve

namespace OpenProofs.Lib.Erdos272SmallSieve

def sieveBox272 (a b : Nat) := (Ioc 0 a) ×ˢ (Ioc 0 b)

def divBit272 (k n : Nat) : Nat := if k∣n then 1 else 0

def siftBit272 (g : Nat) : Nat := if (¬ 2 ∣ g) ∧ (¬ 3 ∣ g) ∧ (¬ 5 ∣ g) ∧ (¬ 7 ∣ g) then 1 else 0

def siftCount272 (a b : Nat) : Nat :=
  ∑ p∈sieveBox272 a b, siftBit272 (p.1.gcd p.2)

theorem periodicBit272 {k : Nat} (hk : k∣210) (g : Nat) :
    divBit272 k (g%210)=divBit272 k g := by
  simp only [divBit272,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd g hk]

theorem periodicSift272 (g : Nat) : siftBit272 (g%210) = siftBit272 g := by
  simp only [siftBit272,Nat.dvd_iff_mod_eq_zero,
    Nat.mod_mod_of_dvd g (by decide : 2∣210),Nat.mod_mod_of_dvd g (by decide : 3∣210),
    Nat.mod_mod_of_dvd g (by decide : 5∣210),Nat.mod_mod_of_dvd g (by decide : 7∣210)]

theorem exactBits272 (g : Nat) : siftBit272 g + (divBit272 2 g + divBit272 3 g + divBit272 5 g + divBit272 7 g + divBit272 30 g + divBit272 42 g + divBit272 70 g + divBit272 105 g) = divBit272 1 g + divBit272 6 g + divBit272 10 g + divBit272 14 g + divBit272 15 g + divBit272 21 g + divBit272 35 g + divBit272 210 g := by
  have finite : ∀ r : Fin 210, siftBit272 r + (divBit272 2 r + divBit272 3 r + divBit272 5 r + divBit272 7 r + divBit272 30 r + divBit272 42 r + divBit272 70 r + divBit272 105 r) = divBit272 1 r + divBit272 6 r + divBit272 10 r + divBit272 14 r + divBit272 15 r + divBit272 21 r + divBit272 35 r + divBit272 210 r := by decide +kernel
  have h := finite ⟨g%210,Nat.mod_lt _ (by decide)⟩
  simpa only [periodicSift272,periodicBit272 (by decide : 1∣210),
    periodicBit272 (by decide : 2∣210),
    periodicBit272 (by decide : 3∣210),
    periodicBit272 (by decide : 5∣210),
    periodicBit272 (by decide : 6∣210),
    periodicBit272 (by decide : 7∣210),
    periodicBit272 (by decide : 10∣210),
    periodicBit272 (by decide : 14∣210),
    periodicBit272 (by decide : 15∣210),
    periodicBit272 (by decide : 21∣210),
    periodicBit272 (by decide : 30∣210),
    periodicBit272 (by decide : 35∣210),
    periodicBit272 (by decide : 42∣210),
    periodicBit272 (by decide : 70∣210),
    periodicBit272 (by decide : 105∣210),
    periodicBit272 (by decide : 210∣210)] using h

theorem rectangleMultiples272 (a b k : Nat) :
    (∑ p∈sieveBox272 a b, divBit272 k (p.1.gcd p.2)) = a/k*(b/k) := by
  simp only [divBit272, ← card_filter]
  have he : (sieveBox272 a b).filter (fun p => k∣p.1.gcd p.2) =
      ((Ioc 0 a).filter (k∣·)) ×ˢ ((Ioc 0 b).filter (k∣·)) := by
    ext p
    simp [sieveBox272,Nat.dvd_gcd_iff,and_assoc,and_left_comm,and_comm]
  rw [he,card_product,Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div]

theorem smallSieveExact272 (a b : Nat) :
    siftCount272 a b + ((a/2)*(b/2) + (a/3)*(b/3) + (a/5)*(b/5) + (a/7)*(b/7) + (a/30)*(b/30) + (a/42)*(b/42) + (a/70)*(b/70) + (a/105)*(b/105)) = (a/1)*(b/1) + (a/6)*(b/6) + (a/10)*(b/10) + (a/14)*(b/14) + (a/15)*(b/15) + (a/21)*(b/21) + (a/35)*(b/35) + (a/210)*(b/210) := by
  have h := sum_congr (s₁:=sieveBox272 a b) rfl (fun p _ => exactBits272 (p.1.gcd p.2))
  simpa only [siftCount272,sum_add_distrib,rectangleMultiples272] using h

/-- The unshifted count has absolute error at most sixteen boundary lengths. -/
theorem smallSieveError272 (a b : Nat) :
    |(siftCount272 a b:ℚ)-(768:ℚ)/1225*a*b| ≤ 16*((a:ℚ)+b) := by
  have ex : (siftCount272 a b:ℚ) + ((↑(a/2):ℚ)*↑(b/2) + (↑(a/3):ℚ)*↑(b/3) + (↑(a/5):ℚ)*↑(b/5) + (↑(a/7):ℚ)*↑(b/7) + (↑(a/30):ℚ)*↑(b/30) + (↑(a/42):ℚ)*↑(b/42) + (↑(a/70):ℚ)*↑(b/70) + (↑(a/105):ℚ)*↑(b/105)) = (↑(a/1):ℚ)*↑(b/1) + (↑(a/6):ℚ)*↑(b/6) + (↑(a/10):ℚ)*↑(b/10) + (↑(a/14):ℚ)*↑(b/14) + (↑(a/15):ℚ)*↑(b/15) + (↑(a/21):ℚ)*↑(b/21) + (↑(a/35):ℚ)*↑(b/35) + (↑(a/210):ℚ)*↑(b/210) := by exact_mod_cast smallSieveExact272 a b
  obtain ⟨lo1,hi1⟩ := floorProductError272 a b 1 (by decide)
  obtain ⟨lo2,hi2⟩ := floorProductError272 a b 2 (by decide)
  obtain ⟨lo3,hi3⟩ := floorProductError272 a b 3 (by decide)
  obtain ⟨lo5,hi5⟩ := floorProductError272 a b 5 (by decide)
  obtain ⟨lo6,hi6⟩ := floorProductError272 a b 6 (by decide)
  obtain ⟨lo7,hi7⟩ := floorProductError272 a b 7 (by decide)
  obtain ⟨lo10,hi10⟩ := floorProductError272 a b 10 (by decide)
  obtain ⟨lo14,hi14⟩ := floorProductError272 a b 14 (by decide)
  obtain ⟨lo15,hi15⟩ := floorProductError272 a b 15 (by decide)
  obtain ⟨lo21,hi21⟩ := floorProductError272 a b 21 (by decide)
  obtain ⟨lo30,hi30⟩ := floorProductError272 a b 30 (by decide)
  obtain ⟨lo35,hi35⟩ := floorProductError272 a b 35 (by decide)
  obtain ⟨lo42,hi42⟩ := floorProductError272 a b 42 (by decide)
  obtain ⟨lo70,hi70⟩ := floorProductError272 a b 70 (by decide)
  obtain ⟨lo105,hi105⟩ := floorProductError272 a b 105 (by decide)
  obtain ⟨lo210,hi210⟩ := floorProductError272 a b 210 (by decide)
  apply abs_le.mpr
  constructor <;> linarith only [ex,lo1,hi1,lo2,hi2,lo3,hi3,lo5,hi5,
    lo6,hi6,lo7,hi7,lo10,hi10,lo14,hi14,
    lo15,hi15,lo21,hi21,lo30,hi30,lo35,hi35,
    lo42,hi42,lo70,hi70,lo105,hi105,lo210,hi210,Nat.cast_nonneg (α:=ℚ) a,Nat.cast_nonneg (α:=ℚ) b]

end OpenProofs.Lib.Erdos272SmallSieve

end

section

/- Uniform sums of fixed-step error terms, with integer square roots. -/

open Finset OpenProofs.Lib.Erdos272Sieve

namespace OpenProofs.Lib.Erdos272Series

theorem finiteQuart272 (N : Nat) :
    (∑ i∈range N, (1:ℚ)/((i:ℚ)+1)^2) ≤ 4*(17841899491456177/43353900793082880:ℚ) := by
  by_cases small : N≤20
  · have h : (∑ i∈range N, (1:ℚ)/((i:ℚ)+1)^2) ≤
        ∑ i∈range 20, (1:ℚ)/((i:ℚ)+1)^2 :=
      sum_le_sum_of_subset_of_nonneg (range_mono small) (fun _ _ _ => by positivity)
    linarith only [h,quartConstant272]
  · have e : N=20+(N-20) := by omega
    conv_lhs => rw [e,sum_range_add]
    have tail := reciprocalTail272 20 (N-20) (by decide)
    simp only [Nat.cast_add,Nat.cast_ofNat] at *
    have hp : 0 ≤ 1/((20:ℚ)+(↑(N-20):ℚ)) := by positivity
    linarith only [quartConstant272,tail,hp]

theorem harmonicRoot272 (N : Nat) :
    (∑ i∈range N, (1:ℚ)/((i:ℚ)+1)) ≤ 2*((N.sqrt:ℚ)+1) := by
  let k := N.sqrt+1
  have hp : (0:ℚ)< k := by exact_mod_cast (show 0< k by dsimp [k]; omega)
  have hN : (N:ℚ) ≤ (k:ℚ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' N).le
  have each (i : Nat) : (1:ℚ)/((i:ℚ)+1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℚ) i]
  by_cases sm : N≤ k
  · have h := sum_le_sum (s:=range N) (fun i _ => each i)
    simp only [sum_const,card_range,nsmul_one] at h
    have le : (N:ℚ) ≤ k := by exact_mod_cast sm
    dsimp [k] at le
    push_cast at le
    linarith
  · have e : N=k+(N-k) := by omega
    conv_lhs => rw [e,sum_range_add]
    have head := sum_le_sum (s:=range k) (fun i _ => each i)
    have tail : (∑ i∈range (N-k), (1:ℚ)/((↑(k+i):ℚ)+1)) ≤ ∑ _i∈range (N-k), (1:ℚ)/k := by
      apply sum_le_sum
      intro i hi
      apply one_div_le_one_div_of_le hp
      push_cast
      linarith [Nat.cast_nonneg (α:=ℚ) i]
    simp only [sum_const,card_range,nsmul_eq_mul] at head tail
    have len : (↑(N-k):ℚ) ≤ (N:ℚ) := by exact_mod_cast Nat.sub_le N k
    have cost : (↑(N-k):ℚ)*(1/(k:ℚ)) ≤ k := by
      rw [← div_eq_mul_one_div,div_le_iff₀ hp]
      linarith only [len,hN]
    have hh := add_le_add head (tail.trans cost)
    simpa [k,two_mul] using hh

theorem stepSum272 (N : Nat) :
    (∑ i∈range N, ((N:ℚ)/((i:ℚ)+1)+2)^2/4) ≤
      (17841899491456177/43353900793082880:ℚ)*(N:ℚ)^2 + 2*N*((N.sqrt:ℚ)+1)+N := by
  have expand (i : Nat) : ((N:ℚ)/((i:ℚ)+1)+2)^2/4 =
      (N:ℚ)^2/4*(1/((i:ℚ)+1)^2)+(N:ℚ)*(1/((i:ℚ)+1))+1 := by
    field_simp [show (i:ℚ)+1≠0 by positivity]
    ring
  simp only [expand,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_one]
  have h₁ := mul_le_mul_of_nonneg_left (finiteQuart272 N) (show 0≤(N:ℚ)^2/4 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (harmonicRoot272 N) (Nat.cast_nonneg (α:=ℚ) N)
  linarith only [h₁,h₂]

end OpenProofs.Lib.Erdos272Series

end

section

/- The right-hand pairs missed by some interval pay for the interval population. -/

open Finset OpenProofs.Lib.Erdos272IntervalPairs

namespace OpenProofs.Lib.Erdos272IntervalPayment

theorem intervalPayment272 {c N L R : Nat} (I : Finset (Nat × Nat))
    (bounds : ∀ t∈I, c< t.1 ∧ t.1≤ L ∧ R≤ t.2 ∧ t.2≤ N)
    (overlap : L≤ R) (hL : ∃ t∈I, t.1=L) (hR : ∃ t∈I, t.2=R) :
    2*#I ≤ #(gapEdges272 c N I)+5*(N+1) := by
  obtain ⟨l,il,leq⟩ := hL
  have lo := bounds l il
  let x := L-(c+1)
  let y := N-R
  have xN : x≤ N := by dsimp [x]; omega
  have yN : y≤ N := Nat.sub_le ..
  have rect : I⊆Icc (c+1) L ×ˢ Icc R N := fun t ht => by
    obtain ⟨a,b,f,g⟩ := bounds t ht
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨a,b⟩,mem_Icc.mpr ⟨f,g⟩⟩
  have cnt := card_le_card rect
  rw [card_product,Nat.card_Icc,Nat.card_Icc] at cnt
  have lx : L+1-(c+1)=x+1 := by dsimp [x]; omega
  have ry : N+1-R=y+1 := by dsimp [y]; omega
  rw [lx,ry] at cnt
  have ord (a b : Nat) : #(orderedPairs272 a b) = (b+1-a).choose 2 := by
    simp [orderedPairs272,card_product_filter_lt,Nat.card_Icc]
  have stair := intervalGapCount272 I bounds overlap ⟨l,il,leq⟩ hR
  rw [ord,ord,show L-1+1-(c+1)=x by dsimp [x]; omega,
    show N+1-(R+1)=y by dsimp [y]; omega] at stair
  have sq : (0:ℚ)≤((x:ℚ)-y)^2 := sq_nonneg _
  have cast : (x.choose 2:ℚ)+(y.choose 2:ℚ)+#I ≤ #(gapEdges272 c N I)+2*((N:ℚ)+1) := by exact_mod_cast stair
  rw [Nat.cast_choose_two,Nat.cast_choose_two] at cast
  have cc : (#I:ℚ)≤((x:ℚ)+1)*(y+1) := by exact_mod_cast cnt
  have xx : (x:ℚ)≤ N := by exact_mod_cast xN
  have yy : (y:ℚ)≤ N := by exact_mod_cast yN
  exact_mod_cast (show (2:ℚ)*#I≤#(gapEdges272 c N I)+5*((N:ℚ)+1) by nlinarith only [sq,cast,cc,xx,yy])

end OpenProofs.Lib.Erdos272IntervalPayment

end

section

/- Reduction of the strong estimate to an eventual upper bound for every admissible family. -/

open Filter Asymptotics

namespace OpenProofs.Lib.Erdos272Main

open Erdos272 OpenProofs.Lib.Erdos272AP

theorem polynomialLower272 {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ)^2 - 3*N + 2)/2 ≤ maxArithInterCard N := by
  have h : (((N-1).choose 2 : ℕ) : ℝ) ≤ maxArithInterCard N := by
    exact_mod_cast chooseLower272 hN
  rw [Nat.cast_choose_two, Nat.cast_sub hN, Nat.cast_one] at h
  linarith

/-- An eventual upper estimate for individual families is the remaining direction
    needed for the strong asymptotic. The lower estimate follows from actual triples. -/
theorem strongFromFamilyUpper272 (K : ℝ)
    (upper : ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Finset ℕ), IsArithInterSet N A →
      (A.card : ℝ) ≤ (N : ℝ)^2 / 2 + K*N) :
    (fun N ↦ (maxArithInterCard N - N^2/2 : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ) := by
  refine isBigO_iff.mpr ⟨max K 2, ?_⟩
  filter_upwards [upper, eventually_ge_atTop 1] with N hu hn
  obtain ⟨A, ha, he⟩ := maximalFamily272 N
  have hU := hu A ha
  rw [he] at hU
  have hL := polynomialLower272 hn
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right K 2) (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hK := mul_le_mul_of_nonneg_right (le_max_left K 2) (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  apply abs_le.mpr
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) N]

end OpenProofs.Lib.Erdos272Main

end

section

/- Removing multiples of two and three after rescaling by a middle prime. -/

open Finset OpenProofs.Lib.Erdos272SmallSieve OpenProofs.Lib.Erdos272Sieve

namespace OpenProofs.Lib.Erdos272Middle

def middleBit272 (p g : Nat) : Nat :=
  if p∣g ∧ (¬2*p∣g) ∧ (¬3*p∣g) then 1 else 0

def middleCount272 (a b p : Nat) :=
  ∑ q∈sieveBox272 a b, middleBit272 p (q.1.gcd q.2)

theorem middleBits272 {p : Nat} (hp : 0< p) (g : Nat) :
    middleBit272 p g + divBit272 (2*p) g + divBit272 (3*p) g =
      divBit272 p g + divBit272 (6*p) g := by
  by_cases div : p∣g
  · obtain ⟨k,rfl⟩ := div
    have scale (j : Nat) : j*p∣p*k ↔ j∣k := by
      rw [Nat.mul_comm j p,Nat.mul_dvd_mul_iff_left hp]
    have both : 6∣k ↔ 2∣k ∧ 3∣k := by omega
    by_cases h₂ : 2∣k <;> by_cases h₃ : 3∣k <;> simp [middleBit272,divBit272,scale,both,h₂,h₃]
  · have no (j : Nat) : ¬j*p∣g := fun h => div ((dvd_mul_left p j).trans h)
    simp [middleBit272,divBit272,div,no]

theorem middleCountIdentity272 (a b : Nat) {p : Nat} (hp : 0< p) :
    middleCount272 a b p + (a/(2*p))*(b/(2*p)) + (a/(3*p))*(b/(3*p)) =
      (a/p)*(b/p) + (a/(6*p))*(b/(6*p)) := by
  have he := sum_congr (s₁:=sieveBox272 a b) rfl (fun q _ => middleBits272 hp (q.1.gcd q.2))
  simpa only [middleCount272,sum_add_distrib,rectangleMultiples272] using he

theorem scaledFloor272 (a b : Nat) {p : Nat} (hp : 0< p) :
    let c := (↑(a/p):ℚ)*↑(b/p)
    c ≤ (a:ℚ)*b / (p:ℚ)^2 ∧ (a:ℚ)*b/(p:ℚ)^2-((a:ℚ)+b)/p ≤ c := by
  obtain ⟨hl,hu⟩ := floorProductError272 a b p hp
  have e : (a:ℚ)/p*((b:ℚ)/p)=(a:ℚ)*b/(p:ℚ)^2 := by ring
  dsimp
  rw [e] at hl hu
  constructor <;> linarith

theorem middleCountBound272 (a b : Nat) {p : Nat} (hp : 0< p) :
    (middleCount272 a b p:ℚ) ≤ (2/3:ℚ)*(a:ℚ)*b/(p:ℚ)^2 + (a+b) := by
  have ident : (middleCount272 a b p:ℚ) + (↑(a/(2*p)):ℚ)*↑(b/(2*p)) +
      (↑(a/(3*p)):ℚ)*↑(b/(3*p)) = (↑(a/p):ℚ)*↑(b/p)+(↑(a/(6*p)):ℚ)*↑(b/(6*p)) := by
    exact_mod_cast middleCountIdentity272 a b hp
  have h₁ := (scaledFloor272 a b hp).1
  have h₂ := (scaledFloor272 a b (Nat.mul_pos (by decide : 0<2) hp)).2
  have h₃ := (scaledFloor272 a b (Nat.mul_pos (by decide : 0<3) hp)).2
  have h₆ := (scaledFloor272 a b (Nat.mul_pos (by decide : 0<6) hp)).1
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h₂ h₃ h₆
  have pos : (0:ℚ)< p := by exact_mod_cast hp
  have lower : (1:ℚ)≤ p := by exact_mod_cast hp
  have hratio : ((a:ℚ)+b)/(2*p)+((a:ℚ)+b)/(3*p) ≤ (a:ℚ)+b := by
    have e : ((a:ℚ)+b)/(2*p)+((a:ℚ)+b)/(3*p)=(5/6:ℚ)*((a:ℚ)+b)/p := by ring
    rw [e,div_le_iff₀ pos]
    nlinarith only [mul_nonneg (show 0≤(a:ℚ)+b by positivity) (sub_nonneg.mpr lower),
      Nat.cast_nonneg (α:=ℚ) a,Nat.cast_nonneg (α:=ℚ) b]
  ring_nf at ident h₁ h₂ h₃ h₆ hratio ⊢
  linarith only [ident,h₁,h₂,h₃,h₆,hratio]

end OpenProofs.Lib.Erdos272Middle

end

section

/- Removing one residue from interval rows and columns costs a bounded edge error. -/

open Finset

namespace OpenProofs.Lib.Erdos272ResidueRows

def filled272 (S : Finset Nat) : Prop := ∀ x∈S,∀ z∈S,∀ y,x≤ y → y≤ z → y∈S

theorem thinLine272 {d r : Nat} (hd : 0< d) (S : Finset Nat) (filled : filled272 S) :
    (1-1/(d:ℚ))*(#S:ℚ)≤#(S.filter (fun x => x%d≠r))+1 := by
  let A := S.filter (fun x => x%d=r)
  have pop : #A+#(S.filter (fun x => x%d≠r))=#S := card_filter_add_card_filter_not _
  have count : d*#A≤#S+d := by
    rcases A.eq_empty_or_nonempty with empty|ne
    · simp [empty]
    let a := A.min' ne
    let z := A.max' ne
    have lo := mem_filter.mp (A.min'_mem ne)
    have hi := mem_filter.mp (A.max'_mem ne)
    have incl : Icc a z⊆S := fun y hy => filled a lo.1 z hi.1 y (mem_Icc.mp hy).1 (mem_Icc.mp hy).2
    have len := card_le_card incl
    rw [Nat.card_Icc] at len
    let f (x : Nat) := (x-a)/d
    have key (x) (hx : x∈A) : x=a+f x*d := by
      have ord : a≤ x := A.min'_le x hx
      have am : a≡x [MOD d] := lo.2.trans (mem_filter.mp hx).2.symm
      have eq := Nat.div_mul_cancel ((Nat.modEq_iff_dvd' ord).mp am)
      dsimp [f]
      omega
    have inj : Set.InjOn f (↑A) := by
      intro x hx y hy he
      rw [key x hx,he,←key y hy]
    have sub : A.image f⊆range ((z-a)/d+1) := image_subset_iff.mpr fun x hx =>
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (A.le_max' x hx) a)))
    have cnt := card_le_card sub
    rw [card_image_of_injOn inj,card_range] at cnt
    have lim := Nat.mul_le_mul_right d cnt
    have per := Nat.div_mul_le_self (z-a) d
    have ord : a≤ z := A.min'_le_max' ne
    rw [Nat.add_mul,one_mul] at lim
    rw [Nat.mul_comm d]
    omega
  have prod : (d:ℚ)*#A≤#S+d := by exact_mod_cast count
  have total : (#A:ℚ)+#(S.filter (fun x => x%d≠r))=#S := by exact_mod_cast pop
  have dp : (0:ℚ)< d := by exact_mod_cast hd
  have bound : (#A:ℚ)≤(#S:ℚ)/d+1 := by
    rw [show (1:ℚ)=(d:ℚ)/d from (div_self dp.ne').symm,←add_div,le_div_iff₀ dp]
    linarith only [prod]
  rw [sub_mul,one_mul,one_div,mul_comm (d:ℚ)⁻¹,←div_eq_mul_inv]
  linarith only [bound,total]

end OpenProofs.Lib.Erdos272ResidueRows

end

section

/- Exact inclusion-exclusion for the three small odd primes in a finite rectangle. -/

open Finset OpenProofs.Lib.Erdos272Sieve OpenProofs.Lib.Erdos272SmallSieve

namespace OpenProofs.Lib.Erdos272OddSmall

def oddSiftBit272 (g : Nat) : Nat := if (¬3∣g) ∧ (¬5∣g) ∧ (¬7∣g) then 1 else 0

def oddSiftCount272 (a b : Nat) : Nat :=
  ∑ p∈sieveBox272 a b, oddSiftBit272 (p.1.gcd p.2)

theorem oddPeriodicBit272 {k : Nat} (hk : k∣105) (g : Nat) :
    divBit272 k (g%105)=divBit272 k g := by
  simp only [divBit272,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd g hk]

theorem oddPeriodicSift272 (g : Nat) : oddSiftBit272 (g%105) = oddSiftBit272 g := by
  simp only [oddSiftBit272,Nat.dvd_iff_mod_eq_zero,
    Nat.mod_mod_of_dvd g (by decide : 3∣105),
    Nat.mod_mod_of_dvd g (by decide : 5∣105),Nat.mod_mod_of_dvd g (by decide : 7∣105)]

theorem oddExactBits272 (g : Nat) : oddSiftBit272 g + (divBit272 3 g + divBit272 5 g + divBit272 7 g + divBit272 105 g) = divBit272 1 g + divBit272 15 g + divBit272 21 g + divBit272 35 g := by
  have finite : ∀ r : Fin 105, oddSiftBit272 r + (divBit272 3 r + divBit272 5 r + divBit272 7 r + divBit272 105 r) = divBit272 1 r + divBit272 15 r + divBit272 21 r + divBit272 35 r := by decide +kernel
  have h := finite ⟨g%105,Nat.mod_lt _ (by decide)⟩
  simpa only [oddPeriodicSift272,oddPeriodicBit272 (by decide : 1∣105),
    oddPeriodicBit272 (by decide : 3∣105),
    oddPeriodicBit272 (by decide : 5∣105),
    oddPeriodicBit272 (by decide : 7∣105),
    oddPeriodicBit272 (by decide : 15∣105),
    oddPeriodicBit272 (by decide : 21∣105),
    oddPeriodicBit272 (by decide : 35∣105),
    oddPeriodicBit272 (by decide : 105∣105)] using h

theorem oddSmallSieveExact272 (a b : Nat) :
    oddSiftCount272 a b + ((a/3)*(b/3) + (a/5)*(b/5) + (a/7)*(b/7) + (a/105)*(b/105)) = (a/1)*(b/1) + (a/15)*(b/15) + (a/21)*(b/21) + (a/35)*(b/35) := by
  have h := sum_congr (s₁:=sieveBox272 a b) rfl (fun p _ => oddExactBits272 (p.1.gcd p.2))
  simpa only [oddSiftCount272,sum_add_distrib,rectangleMultiples272] using h

/-- The unshifted count has absolute error at most eight boundary lengths. -/
theorem oddSmallSieveError272 (a b : Nat) :
    |(oddSiftCount272 a b:ℚ)-(1024:ℚ)/1225*a*b| ≤ 8*((a:ℚ)+b) := by
  have ex : (oddSiftCount272 a b:ℚ) + ((↑(a/3):ℚ)*↑(b/3) + (↑(a/5):ℚ)*↑(b/5) + (↑(a/7):ℚ)*↑(b/7) + (↑(a/105):ℚ)*↑(b/105)) = (↑(a/1):ℚ)*↑(b/1) + (↑(a/15):ℚ)*↑(b/15) + (↑(a/21):ℚ)*↑(b/21) + (↑(a/35):ℚ)*↑(b/35) := by exact_mod_cast oddSmallSieveExact272 a b
  obtain ⟨lo1,hi1⟩ := floorProductError272 a b 1 (by decide)
  obtain ⟨lo3,hi3⟩ := floorProductError272 a b 3 (by decide)
  obtain ⟨lo5,hi5⟩ := floorProductError272 a b 5 (by decide)
  obtain ⟨lo7,hi7⟩ := floorProductError272 a b 7 (by decide)
  obtain ⟨lo15,hi15⟩ := floorProductError272 a b 15 (by decide)
  obtain ⟨lo21,hi21⟩ := floorProductError272 a b 21 (by decide)
  obtain ⟨lo35,hi35⟩ := floorProductError272 a b 35 (by decide)
  obtain ⟨lo105,hi105⟩ := floorProductError272 a b 105 (by decide)
  apply abs_le.mpr
  constructor <;> linarith only [ex,lo1,hi1,lo3,hi3,lo5,hi5,lo7,hi7,
    lo15,hi15,lo21,hi21,lo35,hi35,lo105,hi105,Nat.cast_nonneg (α:=ℚ) a,Nat.cast_nonneg (α:=ℚ) b]

end OpenProofs.Lib.Erdos272OddSmall

end

section

/- Pairs with a common prime factor at least 37 in the unshifted rectangle. -/

open Finset OpenProofs.Lib.Erdos272SmallSieve OpenProofs.Lib.Erdos272Sieve

namespace OpenProofs.Lib.Erdos272Tail

def multiplesBox272 (a b k : Nat) := (sieveBox272 a b).filter fun p => k∣p.1.gcd p.2

noncomputable def tailBox272 (a b : Nat) : Finset (Nat×Nat) := by
  classical
  exact (sieveBox272 a b).filter fun p => ∃ k∈range (a+1), 37≤ k ∧ k.Prime ∧ k∣p.1.gcd p.2

theorem largePrimeForm272 {p : Nat} (hp : p.Prime) (hbig : 37≤ p) :
    ∃ i≤ p, p = 6*(i+6)-1 ∨ p = 6*(i+6)+1 := by
  have not₂ : ¬ 2∣p := by intro h; rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have not₃ : ¬ 3∣p := by intro h; rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have res2 : ¬ 2∣p%6 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (by decide : 2∣6)]
    exact fun h => not₂ (Nat.dvd_of_mod_eq_zero h)
  have res3 : ¬ 3∣p%6 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (by decide : 3∣6)]
    exact fun h => not₃ (Nat.dvd_of_mod_eq_zero h)
  have possibilities : p%6=1 ∨ p%6=5 := by
    have finite : ∀ r : Fin 6, (¬2∣r.val) → (¬3∣r.val) → r.val=1 ∨ r.val=5 := by decide +kernel
    exact finite ⟨p%6,Nat.mod_lt _ (by decide)⟩ res2 res3
  by_cases e : p%6=1
  · exact ⟨p/6-6,by omega,Or.inr (by omega)⟩
  · have r := possibilities.resolve_left e
    exact ⟨p/6-5,by omega,Or.inl (by omega)⟩

theorem multipleBound272 (a b k : Nat) : (#(multiplesBox272 a b k):ℚ) ≤ (a:ℚ)*b*(1/(k:ℚ)^2) := by
  have hc : #(multiplesBox272 a b k)=a/k*(b/k) := by
    simpa only [multiplesBox272,divBit272,card_filter] using rectangleMultiples272 a b k
  rw [hc,Nat.cast_mul]
  have h₁ : (↑(a/k):ℚ) ≤ (a:ℚ)/k := Nat.cast_div_le
  have h₂ : (↑(b/k):ℚ) ≤ (b:ℚ)/k := Nat.cast_div_le
  apply (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem largePrimeTailCount272 (a b : Nat) : (#(tailBox272 a b):ℚ) ≤ (a:ℚ)*b/90 := by
  classical
  let blocks (i : Nat) := multiplesBox272 a b (6*(i+6)-1) ∪ multiplesBox272 a b (6*(i+6)+1)
  have sub : tailBox272 a b ⊆ (range (a+1)).biUnion blocks := by
    intro q h
    simp only [tailBox272,mem_filter] at h
    obtain ⟨inbox,p,hr,hbig,hp,hdiv⟩ := h
    obtain ⟨i,hi,e⟩ := largePrimeForm272 hp hbig
    apply mem_biUnion.mpr
    refine ⟨i,mem_range.mpr (lt_of_le_of_lt hi (mem_range.mp hr)),?_⟩
    rcases e with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨inbox,hdiv⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨inbox,hdiv⟩)
  have hc := (card_le_card sub).trans card_biUnion_le
  have row (i : Nat) : (#(blocks i):ℚ) ≤ (a:ℚ)*b*
      (1/(6*((i:ℚ)+6)-1)^2 + 1/(6*((i:ℚ)+6)+1)^2) := by
    have h := card_union_le (multiplesBox272 a b (6*(i+6)-1)) (multiplesBox272 a b (6*(i+6)+1))
    have h' : (#(blocks i):ℚ) ≤ ↑(#(multiplesBox272 a b (6*(i+6)-1))) +
        ↑(#(multiplesBox272 a b (6*(i+6)+1))) := by exact_mod_cast h
    have e : (↑(6*(i+6)-1):ℚ) = 6*((i:ℚ)+6)-1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have f : (↑(6*(i+6)+1):ℚ) = 6*((i:ℚ)+6)+1 := by push_cast; ring
    have le₁ := multipleBound272 a b (6*(i+6)-1)
    have le₂ := multipleBound272 a b (6*(i+6)+1)
    rw [e] at le₁
    rw [f] at le₂
    rw [mul_add]
    exact h'.trans (add_le_add le₁ le₂)
  have hreal : (#(tailBox272 a b):ℚ) ≤ ∑ i∈range (a+1), (#(blocks i):ℚ) := by exact_mod_cast hc
  apply hreal.trans ((sum_le_sum fun i _ => row i).trans ?_)
  rw [← mul_sum]
  have h := finitePrimeTail272 (a+1)
  have pos : 0 ≤ 1/(18*((↑(a+1):ℚ)+5)) := by positivity
  have bound := mul_le_mul_of_nonneg_left (h.trans (sub_le_self _ pos)) (show 0≤(a:ℚ)*b by positivity)
  exact bound.trans_eq (by ring)

end OpenProofs.Lib.Erdos272Tail

end

section

/- Translating a row of the coprime sieve costs at most one point for each divisor. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace OpenProofs.Lib.Erdos272SieveShift

theorem shiftMultiple272 (t b : Nat) {k : Nat} (hk : 0< k) :
    let m := #((Ioc t (t+b)).filter (k∣·))
    b/k≤ m ∧ m≤ b/k+1 := by
  let f (u v : Nat) := (Ioc u v).filter (k∣·)
  have union : f 0 t ∪ f t (t+b) = f 0 (t+b) := by
    ext x
    simp only [f,mem_union,mem_filter,mem_Ioc]
    omega
  have dis : Disjoint (f 0 t) (f t (t+b)) := disjoint_left.mpr fun x h j =>
    (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp h).1).2) (mem_Ioc.mp (mem_filter.mp j).1).1
  have count := congrArg Finset.card union
  rw [card_union_of_disjoint dis] at count
  simp only [f,Nat.Ioc_filter_dvd_card_eq_div] at count
  have lo : t/k+b/k≤(t+b)/k := Nat.div_add_div_le_add_div
  have hi : (t+b)/k< t/k+b/k+2 := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    have ht := Nat.mod_add_div t k
    have hb := Nat.mod_add_div b k
    have rt := Nat.mod_lt t hk
    have rb := Nat.mod_lt b hk
    rw [Nat.mul_comm k (t/k)] at ht
    rw [Nat.mul_comm k (b/k)] at hb
    rw [Nat.add_mul,Nat.add_mul]
    omega
  dsimp
  omega

theorem rowMobius272 {x : Nat} (hx : x≠0) (y : Nat) :
    (if x.Coprime y then (1:ℤ) else 0) =
      ∑ k∈x.divisors, if k∣y then moebius k else 0 := by
  have gcdne : x.gcd y≠0 := by simp [Nat.gcd_eq_zero_iff,hx]
  have same : x.divisors.filter (·∣y)=(x.gcd y).divisors := by
    ext k
    simp [Nat.mem_divisors,hx,gcdne,Nat.dvd_gcd_iff]
  rw [←sum_filter,same,←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]

theorem rowCount272 {x : Nat} (hx : x≠0) (I : Finset Nat) :
    (#(I.filter (x.Coprime ·)):ℤ) =
      ∑ k∈x.divisors, moebius k * (#(I.filter (k∣·)):ℤ) := by
  classical
  have indicators (P : Nat → Prop) [DecidablePred P] :
      (#(I.filter P):ℤ)=∑ y∈I, if P y then (1:ℤ) else 0 := by
    rw [←sum_filter]; simp
  rw [indicators]
  simp_rw [rowMobius272 hx]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [←sum_filter]
  simp [mul_comm]

theorem shiftCoprimeRow272 {x : Nat} (hx : x≠0) (t b : Nat) :
    |(#((Ioc t (t+b)).filter (x.Coprime ·)):ℤ)-#((Ioc 0 b).filter (x.Coprime ·))|≤ x.divisors.card := by
  classical
  rw [rowCount272 hx,rowCount272 hx,←sum_sub_distrib]
  have h (k) (hk : k∈x.divisors) :
      |moebius k*(#((Ioc t (t+b)).filter (k∣·)):ℤ)-moebius k*(#((Ioc 0 b).filter (k∣·)):ℤ)|≤1 := by
    rw [←mul_sub,abs_mul,Nat.Ioc_filter_dvd_card_eq_div]
    obtain ⟨lo,hi⟩ := shiftMultiple272 t b (Nat.pos_of_mem_divisors hk)
    have dist : |(#((Ioc t (t+b)).filter (k∣·)):ℤ)-(↑(b/k):ℤ)|≤1 := by
      apply abs_le.mpr; constructor <;> omega
    exact (mul_le_mul abs_moebius_le_one dist (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum h)

end OpenProofs.Lib.Erdos272SieveShift

end

section

/- Endpoint deficits and the exact counts used for overlapping right intervals. -/

open Finset OpenProofs.Lib.Erdos272IntervalPairs OpenProofs.Lib.Erdos272Rectangle

namespace OpenProofs.Lib.Erdos272IntervalStats

def deficit272 (c N : Nat) (t : Nat×Nat) := (t.1-(c+1),N-t.2)
def missingRight272 (c N : Nat) (t : Nat×Nat) := Icc (c+1) N \ Icc t.1 t.2

theorem deficitCount272 {N c L R : Nat} (I : Finset (Nat×Nat)) (bound : ∀ t∈I,c< t.1 ∧ t.1≤ L ∧ R≤ t.2 ∧ t.2≤ N)
    (x y m : Nat) (dx : x=L-(c+1)) (dy : y=N-R)
    (mcap : ∀ t∈I,(deficit272 c N t).1+(deficit272 c N t).2≤ m)
    (lx : x≤ m) (ly : y≤ m) :
    (#I:ℚ)≤(x:ℚ)*y-(↑(x+y-m):ℚ)^2/2+x+y+1 := by
  let f := deficit272 c N
  have inj : Set.InjOn f (↑I) := by
    intro s hs t ht eq
    have a := congrArg Prod.fst eq; have b := congrArg Prod.snd eq
    change s.1-(c+1)=t.1-(c+1) at a
    change N-s.2=N-t.2 at b
    have := bound s hs; have := bound t ht
    exact Prod.ext (by omega) (by omega)
  have fits : I.image f⊆endpointPairs272 x y m := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    have := bound t ht
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨mem_range.mpr (by change t.1-(c+1)< x+1; omega),
      mem_range.mpr (by change N-t.2< y+1; omega)⟩,mcap t ht⟩
  have cnt := card_le_card fits
  rw [card_image_of_injOn inj] at cnt
  exact (show (#I:ℚ)≤#(endpointPairs272 x y m) by exact_mod_cast cnt).trans (endpointAreaUpper272 lx ly)

theorem missingRightSize272 {N c : Nat} {t : Nat×Nat} (lo : c< t.1) (ord : t.1≤ t.2) (hi : t.2≤ N) :
    #(missingRight272 c N t)=(deficit272 c N t).1+(deficit272 c N t).2 := by
  have fits : Icc t.1 t.2⊆Icc (c+1) N := fun _ h => mem_Icc.mpr ⟨lo.trans_le (mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hi⟩
  simp only [missingRight272,card_sdiff_of_subset fits,Nat.card_Icc,deficit272]
  omega

theorem numericGap272 {N c L R : Nat} (I : Finset (Nat×Nat)) (bound : ∀ t∈I,c< t.1 ∧ t.1≤ L ∧ R≤ t.2 ∧ t.2≤ N)
    (ov : L≤ R) (hL : ∃ t∈I,t.1=L) (hR : ∃ t∈I,t.2=R) {x y : Nat} (dx : x=L-(c+1)) (dy : y=N-R) :
    (x:ℚ)^2/2+(y:ℚ)^2/2+#I≤#(gapEdges272 c N I)+3*((N:ℚ)+1) := by
  obtain ⟨t,ht,fst⟩ := hL
  have low := bound t ht
  have ord (a b : Nat) : #(orderedPairs272 a b)=(b+1-a).choose 2 := by simp [orderedPairs272,card_product_filter_lt,Nat.card_Icc]
  have count := intervalGapCount272 I bound ov ⟨t,ht,fst⟩ hR
  rw [ord,ord,show L-1+1-(c+1)=x by omega,show N+1-(R+1)=y by omega] at count
  have cc : (x.choose 2:ℚ)+(y.choose 2:ℚ)+#I≤#(gapEdges272 c N I)+2*((N:ℚ)+1) := by exact_mod_cast count
  rw [Nat.cast_choose_two,Nat.cast_choose_two] at cc
  have xN : (x:ℚ)≤ N := by exact_mod_cast (show x≤ N by omega)
  have yN : (y:ℚ)≤ N := by exact_mod_cast (show y≤ N by omega)
  linarith

end OpenProofs.Lib.Erdos272IntervalStats

end

section

/- Interpretation of the natural arithmetic used by each strict score comparison. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8

namespace OpenProofs.Lib.Erdos272Values

def ticks272 (x : CF272) : ℚ := (x.tickNumer272 : ℚ) / x.tickDenom272
def value272 (x : CF272) : ℚ := ticks272 x / certUnit272

theorem unitPos272 : (0:ℚ) < certUnit272 := by
  exact_mod_cast (show 0 < certUnit272 by decide +kernel)

theorem tickRatioValue272 (n d : Nat) : ticks272 (tickRatio272 n d) = (n:ℚ)/d := by
  unfold tickRatio272
  split
  · rename_i h
    have hd : d=1 := by simpa using h
    simp [hd,ticks272]
  · split
    · rename_i h
      have hm : n%d = 0 := by simpa using (Bool.and_eq_true_iff.mp h).1
      simp [ticks272, Nat.cast_div_charZero (Nat.dvd_of_mod_eq_zero hm)]
    · rfl

theorem tickRatioPos272 {n d : Nat} (hd : 0 < d) : 0 < (tickRatio272 n d).tickDenom272 := by
  unfold tickRatio272
  split_ifs <;> simp_all

theorem literalValue272 (n d : Nat) : value272 (ratio272 n d) = (n:ℚ)/d := by
  simp only [value272, ratio272, tickRatioValue272, Nat.cast_mul]
  rw [mul_div_right_comm, mul_div_cancel_right₀ _ unitPos272.ne']

theorem sumValue272 {x y : CF272} (hx : 0< x.tickDenom272) (hy : 0< y.tickDenom272) :
    value272 (plus272 x y) = value272 x + value272 y := by
  unfold plus272
  split
  · rename_i h
    have hd : x.tickDenom272 = y.tickDenom272 := by simpa using h
    simp [value272,ticks272,hd,add_div]
  · unfold value272
    rw [tickRatioValue272, ← add_div]
    simp only [ticks272,Nat.cast_add,Nat.cast_mul]
    congr 1
    field_simp [show (x.tickDenom272:ℚ) ≠ 0 by positivity,
                show (y.tickDenom272:ℚ) ≠ 0 by positivity]

theorem productValue272 {x y : CF272} (hx : 0< x.tickDenom272) (hy : 0< y.tickDenom272) :
    value272 (mul272 x y) = value272 x * value272 y := by
  unfold value272 mul272
  rw [tickRatioValue272]
  simp only [ticks272, Nat.cast_mul]
  field_simp [unitPos272.ne', show (x.tickDenom272:ℚ) ≠ 0 by positivity,
    show (y.tickDenom272:ℚ) ≠ 0 by positivity]

theorem quotientValue272 {x y : CF272} (hx : 0< x.tickDenom272) (hy : 0< y.tickDenom272)
    (hp : 0< y.tickNumer272) : value272 (div272 x y) = value272 x / value272 y := by
  unfold value272 div272
  rw [tickRatioValue272]
  simp only [ticks272, Nat.cast_mul]
  field_simp [unitPos272.ne', show (x.tickDenom272:ℚ) ≠ 0 by positivity,
    show (y.tickDenom272:ℚ) ≠ 0 by positivity, show (y.tickNumer272:ℚ) ≠ 0 by positivity]

theorem divideNaturalValue272 {x : CF272} (k : Nat) (hk : 0< k) (hx : 0< x.tickDenom272) :
    value272 (over272 x k) = value272 x / k := by
  unfold value272 over272
  rw [tickRatioValue272]
  simp only [ticks272,Nat.cast_mul]
  field_simp [unitPos272.ne',show (k:ℚ) ≠ 0 by positivity,show (x.tickDenom272:ℚ) ≠ 0 by positivity]

theorem sumPos272 {x y : CF272} (hx : 0< x.tickDenom272) (hy : 0< y.tickDenom272) :
    0 < (plus272 x y).tickDenom272 := by
  unfold plus272
  split
  · exact hx
  · exact tickRatioPos272 (Nat.mul_pos hx hy)

theorem strictValue272 {x y : CF272} (hx : 0< x.tickDenom272) (hy : 0< y.tickDenom272)
    (h : lt272 x y = true) : value272 x < value272 y := by
  apply (div_lt_div_iff_of_pos_right unitPos272).mpr
  apply (div_lt_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)).mpr
  have hh : x.tickNumer272*y.tickDenom272 < y.tickNumer272*x.tickDenom272 := by
    exact Nat.blt_eq.mp h
  exact_mod_cast hh

theorem scoreValue272 (s : ScoreTerms272) (k : Nat)
    (h : (s.sideCondition272 && 0< s.areaTerm272.tickDenom272 && 0< s.lossTerm272.tickDenom272 &&
      lt272 (plus272 half272 s.areaTerm272) (plus272 (ratio272 k 1000) s.lossTerm272)) = true) :
    (1/2:ℚ) + value272 s.areaTerm272 - value272 s.lossTerm272 < k/1000 := by
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,ha⟩,hl⟩,hh⟩ := h
  have hhalf : 0 < half272.tickDenom272 := by decide +kernel
  have htar : 0 < (ratio272 k 1000).tickDenom272 := tickRatioPos272 (by decide)
  have hv := strictValue272 (x := plus272 half272 s.areaTerm272) (y := plus272 (ratio272 k 1000) s.lossTerm272)
    (sumPos272 hhalf ha) (sumPos272 htar hl) hh
  rw [sumValue272 hhalf ha,sumValue272 htar hl] at hv
  simpa only [half272,literalValue272,Nat.cast_one,Nat.cast_ofNat,sub_lt_iff_lt_add] using hv

theorem leafValue272 {br : Nat} {b : CertBox272} {r : LeafRule272} (h : leafOK272 br b r = true) :
    (1/2:ℚ) + value272 (scoreTerms272 br b r).areaTerm272 -
      value272 (scoreTerms272 br b r).lossTerm272 < (if br=5 then 499 else 498)/1000 := by
  have hv := scoreValue272 (scoreTerms272 br b r) (if br==5 then 499 else 498) h
  simpa only [beq_iff_eq, Nat.cast_ite, Nat.cast_ofNat] using hv

end OpenProofs.Lib.Erdos272Values

end

section

/- Counting multiples of a middle prime after excluding multiples of three. -/

open Finset OpenProofs.Lib.Erdos272SmallSieve OpenProofs.Lib.Erdos272Middle

namespace OpenProofs.Lib.Erdos272OddMiddle

def oddMiddleBit272 (p g : Nat) : Nat := if p∣g ∧ ¬3*p∣g then 1 else 0

def oddMiddleCount272 (a b p : Nat) := ∑ q∈sieveBox272 a b, oddMiddleBit272 p (q.1.gcd q.2)

theorem oddMiddleCountBound272 (a b : Nat) {p : Nat} (hp : 0< p) :
    (oddMiddleCount272 a b p:ℚ) ≤ (8/9:ℚ)*(a:ℚ)*b/(p:ℚ)^2 + (a+b) := by
  have bits (g : Nat) : oddMiddleBit272 p g + divBit272 (3*p) g = divBit272 p g := by
    by_cases h : 3*p∣g
    · simp [oddMiddleBit272,divBit272,h,(dvd_mul_left p 3).trans h]
    · simp [oddMiddleBit272,divBit272,h]
  have sum := sum_congr (s₁:=sieveBox272 a b) rfl (fun q _ => bits (q.1.gcd q.2))
  have cnt : oddMiddleCount272 a b p + (a/(3*p))*(b/(3*p)) = (a/p)*(b/p) := by
    simpa only [oddMiddleCount272,sum_add_distrib,rectangleMultiples272] using sum
  have ident : (oddMiddleCount272 a b p:ℚ) + (↑(a/(3*p)):ℚ)*↑(b/(3*p)) =
      (↑(a/p):ℚ)*↑(b/p) := by exact_mod_cast cnt
  have h₁ := (scaledFloor272 a b hp).1
  have h₃ := (scaledFloor272 a b (Nat.mul_pos (by decide : 0<3) hp)).2
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h₃
  have low : (1:ℚ)≤ p := by exact_mod_cast hp
  have divs : ((a:ℚ)+b)/(3*p)≤(a:ℚ)+b := div_le_self (by positivity) (by linarith)
  ring_nf at ident h₁ h₃ divs ⊢
  linarith only [ident,h₁,h₃,divs]

end OpenProofs.Lib.Erdos272OddMiddle

end

section

/- Uniform residue estimates on the surviving pairs of an arbitrary family of intervals. -/

open Finset OpenProofs.Lib.Erdos272ResidueRows OpenProofs.Lib.Erdos272IntervalPairs

namespace OpenProofs.Lib.Erdos272ResiduePlane

noncomputable def rel272 (X Y : Finset Nat) (P : Nat → Nat → Prop) := by
  classical
  exact (X×ˢY).filter fun q => P q.1 q.2

theorem relRows272 (X Y : Finset Nat) (P : Nat → Nat → Prop) [DecidableRel P] :
    #(rel272 X Y P)=∑ x∈X,#(Y.filter (P x)) := by
  classical
  simp only [rel272,card_filter,sum_product]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by by_cases h : P x y <;> simp [h]

theorem relCols272 (X Y : Finset Nat) (P : Nat → Nat → Prop) [DecidableRel P] :
    #(rel272 X Y P)=∑ y∈Y,#(X.filter (fun x => P x y)) := by
  classical
  simp only [rel272,card_filter,sum_product]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by by_cases h : P x y <;> simp [h]

theorem thinPlane272 {d r : Nat} (hd : 0< d) (X Y : Finset Nat) (P : Nat → Nat → Prop)
    [DecidableRel P] (rows : ∀ x∈X,filled272 (Y.filter (P x)))
    (cols : ∀ y∈Y,filled272 (X.filter (fun x => P x y))) :
    (1-1/(d:ℚ))^2*#(rel272 X Y P) ≤
      #(rel272 (X.filter (fun x => x%d≠r)) (Y.filter (fun y => y%d≠r)) P)+#X+#Y := by
  classical
  let U := X.filter (fun x => x%d≠r)
  let V := Y.filter (fun y => y%d≠r)
  let w : ℚ := 1-1/d
  have wp : 0≤ w := by dsimp [w]; have h := (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) (by exact_mod_cast hd : (1:ℚ)≤ d)); exact sub_nonneg.mpr (h.trans_eq (by norm_num))
  have wu : w≤1 := sub_le_self _ (by positivity)
  have row (x) (hx : x∈X) : w*#(Y.filter (P x))≤(#(V.filter (P x)):ℚ)+1 := by
    have h := thinLine272 (r:=r) hd _ (rows x hx)
    have eq : (Y.filter (P x)).filter (fun y => y%d≠r)=V.filter (P x) := by ext; simp [V,and_left_comm,and_comm]
    rwa [eq] at h
  have col (y) (hy : y∈V) : w*#(X.filter (fun x => P x y))≤(#(U.filter (fun x => P x y)):ℚ)+1 := by
    have h := thinLine272 (r:=r) hd _ (cols y (mem_filter.mp hy).1)
    have eq : (X.filter (fun x => P x y)).filter (fun x => x%d≠r)=U.filter (fun x => P x y) := by ext; simp [U,and_left_comm,and_comm]
    rwa [eq] at h
  have ar := sum_le_sum row
  have ac := sum_le_sum col
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_one,←Nat.cast_sum,←relRows272] at ar
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_one,←Nat.cast_sum,←relCols272] at ac
  have s := mul_le_mul_of_nonneg_left ar wp
  have v : (#V:ℚ)≤#Y := by exact_mod_cast (card_le_card (filter_subset ..) : #V≤#Y)
  have er := mul_le_mul_of_nonneg_right wu (Nat.cast_nonneg (α:=ℚ) #X)
  change w^2*#(rel272 X Y P)≤#(rel272 U V P)+#X+#Y
  nlinarith only [s,ac,v,er]

def survives272 (I : Finset (Nat×Nat)) (x y : Nat) : Prop :=
  x< y ∧ ∀ t∈I,(t.1≤ x ∧ x≤ t.2) ∨ (t.1≤ y ∧ y≤ t.2)

theorem survivorRows272 (I : Finset (Nat×Nat)) (l h x : Nat) :
    ∀ [DecidablePred (survives272 I x)],filled272 ((Icc l h).filter (survives272 I x)) := by
  intro _ a ha b hb y ay yb
  obtain ⟨ra,xa,ha⟩ := mem_filter.mp ha
  obtain ⟨rb,_,hb⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ra).1.trans ay,yb.trans (mem_Icc.mp rb).2⟩,xa.trans_le ay,?_⟩
  intro t ht
  by_cases hit : t.1≤ x ∧ x≤ t.2
  · exact Or.inl hit
  · exact Or.inr ⟨((ha t ht).resolve_left hit).1.trans ay,yb.trans ((hb t ht).resolve_left hit).2⟩

theorem survivorCols272 (I : Finset (Nat×Nat)) (l h y : Nat) :
    ∀ [DecidablePred (fun x => survives272 I x y)],filled272 ((Icc l h).filter (fun x => survives272 I x y)) := by
  intro _ a ha b hb x ax xb
  obtain ⟨ra,_,ha⟩ := mem_filter.mp ha
  obtain ⟨rb,by',hb⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ra).1.trans ax,xb.trans (mem_Icc.mp rb).2⟩,lt_of_le_of_lt xb by',?_⟩
  intro t ht
  by_cases hit : t.1≤ y ∧ y≤ t.2
  · exact Or.inr hit
  · exact Or.inl ⟨((ha t ht).resolve_right hit).1.trans ax,xb.trans ((hb t ht).resolve_right hit).2⟩

end OpenProofs.Lib.Erdos272ResiduePlane

end

section

/- A bound on the number of noncoprime pairs in a positive integer rectangle. -/

open Finset OpenProofs.Lib.Erdos272SmallSieve OpenProofs.Lib.Erdos272Sieve
open OpenProofs.Lib.Erdos272Middle OpenProofs.Lib.Erdos272Tail

namespace OpenProofs.Lib.Erdos272SieveCounts

def mediumPrimes272 : Finset Nat := {11,13,17,19,23,29,31}
def badBox272 (a b : Nat) := (sieveBox272 a b).filter fun p => ¬p.1.Coprime p.2

theorem smallPrimeCases272 {p : Nat} (h : p<37) (hp : p.Prime)
    (h₂ : p≠2) (h₃ : p≠3) (h₅ : p≠5) (h₇ : p≠7) : p∈mediumPrimes272 := by
  have hh : ∀ v : Fin 37, v.val.Prime → v.val≠2 → v.val≠3 → v.val≠5 → v.val≠7 →
      v.val∈mediumPrimes272 := by decide +kernel
  exact hh ⟨p,h⟩ hp h₂ h₃ h₅ h₇

theorem noncoprimeCensus272 (a b : Nat) :
    #(badBox272 a b) + siftCount272 a b ≤
      a*b + (∑ p∈mediumPrimes272, middleCount272 a b p) + #(tailBox272 a b) := by
  classical
  let D := sieveBox272 a b
  let g (q : Nat×Nat) := q.1.gcd q.2
  let sift (q : Nat×Nat) := (¬2∣g q) ∧ (¬3∣g q) ∧ (¬5∣g q) ∧ (¬7∣g q)
  let small := D.filter fun q => ¬sift q
  let mid (p : Nat) := D.filter fun q => p∣g q ∧ (¬2*p∣g q) ∧ (¬3*p∣g q)
  have sub : badBox272 a b ⊆ (small ∪ mediumPrimes272.biUnion mid) ∪ tailBox272 a b := by
    intro q hq
    obtain ⟨hq,crooked⟩ := mem_filter.mp hq
    by_cases s : sift q
    · obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (n:=g q) (by simpa [g,Nat.Coprime] using crooked)
      by_cases hbig : 37≤ p
      · obtain ⟨in₁,_⟩ := mem_product.mp (show q∈(Ioc 0 a)×ˢ(Ioc 0 b) from hq)
        have pd := Nat.le_of_dvd (mem_Ioc.mp in₁).1 (hdiv.trans (Nat.gcd_dvd_left ..))
        apply mem_union_right
        simp only [tailBox272,mem_filter]
        exact ⟨hq,p,mem_range.mpr (by have := (mem_Ioc.mp in₁).2; omega),hbig,hp,hdiv⟩
      · have neP (k : Nat) (hn : ¬k∣g q) : p≠k := fun e => hn (e ▸ hdiv)
        have pm := smallPrimeCases272 (by omega) hp (neP 2 s.1) (neP 3 s.2.1) (neP 5 s.2.2.1) (neP 7 s.2.2.2)
        refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p,pm,mem_filter.mpr ⟨hq,hdiv,?_,?_⟩⟩))
        · exact fun hd => s.1 ((dvd_mul_right 2 p).trans hd)
        · exact fun hd => s.2.1 ((dvd_mul_right 3 p).trans hd)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq,s⟩))
  have total : siftCount272 a b + #small = a*b := by
    have he := card_filter_add_card_filter_not (s:=D) sift
    simpa only [siftCount272,siftBit272,small,sift,g,D,card_filter,sieveBox272,card_product,Nat.card_Ioc,
      Nat.sub_zero] using he
  have me (p : Nat) : #(mid p)=middleCount272 a b p := by simp only [mid,D,g,card_filter,middleCount272,middleBit272]
  have h₁ := (card_le_card sub).trans (card_union_le ..)
  have h₂ := card_union_le small (mediumPrimes272.biUnion mid)
  have h₃ : #(mediumPrimes272.biUnion mid) ≤ ∑ p∈mediumPrimes272, middleCount272 a b p := by
    simpa only [← me] using (card_biUnion_le (s:=mediumPrimes272) (t:=mid))
  omega

theorem noncoprimeEstimate272 (a b : Nat) :
    (#(badBox272 a b):ℚ) ≤ badCoeff272*(a:ℚ)*b + 23*((a:ℚ)+b) := by
  have count : (#(badBox272 a b):ℚ)+siftCount272 a b ≤ (a:ℚ)*b+
      (∑ p∈mediumPrimes272,(middleCount272 a b p:ℚ))+#(tailBox272 a b) := by
    exact_mod_cast noncoprimeCensus272 a b
  have small := (abs_le.mp (smallSieveError272 a b)).1
  have big := largePrimeTailCount272 a b
  have mid : (∑ p∈mediumPrimes272,(middleCount272 a b p:ℚ)) ≤
      ((2/3:ℚ)*a*b)*middleSum272+7*((a:ℚ)+b) := by
    calc
      _ ≤ ∑ p∈mediumPrimes272, ((2/3:ℚ)*a*b/(p:ℚ)^2+((a:ℚ)+b)) := sum_le_sum fun p hp =>
        middleCountBound272 a b (by unfold mediumPrimes272 at hp; simp only [mem_insert,mem_singleton] at hp; omega)
      _ = _ := by
        simp only [div_eq_mul_inv,sum_add_distrib,← mul_sum,sum_const]
        have hm : ∑ p∈mediumPrimes272, ((p:ℚ)^2)⁻¹ = middleSum272 := by
          norm_num [mediumPrimes272,middleSum272]
        have hc : #mediumPrimes272=7 := by decide +kernel
        rw [hm,hc]
        norm_num
        ring
  unfold badCoeff272
  linarith only [count,small,big,mid]

end OpenProofs.Lib.Erdos272SieveCounts

end

section

/- The clipped rectangle in the natural certificate computes its rational area exactly. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Values OpenProofs.Lib.Erdos272Area

namespace OpenProofs.Lib.Erdos272AreaValues

theorem valueNonneg272 (x : CF272) : 0 ≤ value272 x := by
  unfold value272 ticks272
  positivity

theorem weakCompare272 {x y : CF272} (hx : 0< x.tickDenom272) (hy : 0< y.tickDenom272) :
    le272 x y = true ↔ value272 x ≤ value272 y := by
  unfold le272 value272 ticks272
  rw [div_le_div_iff_of_pos_right unitPos272,div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]
  exact_mod_cast Iff.of_eq (Nat.ble_eq (x:=x.tickNumer272*y.tickDenom272) (y:=y.tickNumer272*x.tickDenom272))

theorem minValue272 {x y : CF272} (hx : 0< x.tickDenom272) (hy : 0< y.tickDenom272) :
    value272 (min272 x y) = min (value272 x) (value272 y) := by
  unfold min272
  split
  · rename_i h
    exact (min_eq_left ((weakCompare272 hx hy).mp h)).symm
  · rename_i h
    exact (min_eq_right (le_of_not_ge (fun e => h ((weakCompare272 hx hy).mpr e)))).symm

theorem castGap272 (n m : Nat) : (↑(n-m):ℚ) = max 0 ((n:ℚ)-m) := by
  by_cases he : m≤ n
  · rw [Nat.cast_sub he,max_eq_right (sub_nonneg.mpr (by exact_mod_cast he))]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge he),Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast Nat.le_of_not_ge he))]

theorem clippedDivision272 (x : ℚ) {d : ℚ} (hd : 0≤ d) :
    max 0 x / d = max 0 (x/d) := by simpa using (max_div_div_right hd 0 x).symm

theorem gapValue272 {x y : CF272} (hx : 0< x.tickDenom272) (hy : 0< y.tickDenom272) :
    value272 (diff272 x y) = max 0 (value272 x-value272 y) := by
  change ticks272 (diff272 x y)/certUnit272 = _
  rw [show value272 x-value272 y = (ticks272 x-ticks272 y)/certUnit272 by simp [value272,sub_div],
    ← clippedDivision272 _ unitPos272.le]
  congr 1
  unfold diff272
  split
  · rename_i he
    have e : x.tickDenom272=y.tickDenom272 := by simpa using he
    simp only [ticks272,e,castGap272,clippedDivision272 _ (Nat.cast_nonneg _),sub_div]
  · rw [tickRatioValue272,castGap272,clippedDivision272 _ (Nat.cast_nonneg _)]
    congr 1
    unfold ticks272
    simp only [Nat.cast_mul]
    field_simp [show (x.tickDenom272:ℚ) ≠ 0 by positivity,show (y.tickDenom272:ℚ) ≠ 0 by positivity]

theorem gapPos272 {x y : CF272} (hx : 0< x.tickDenom272) (hy : 0< y.tickDenom272) :
    0 < (diff272 x y).tickDenom272 := by
  unfold diff272
  split
  · exact hx
  · exact tickRatioPos272 (Nat.mul_pos hx hy)

theorem minPos272 {x y : CF272} (hx : 0< x.tickDenom272) (hy : 0< y.tickDenom272) :
    0 < (min272 x y).tickDenom272 := by
  unfold min272
  split <;> assumption

theorem productPos272 {x y : CF272} (hx : 0< x.tickDenom272) (hy : 0< y.tickDenom272) :
    0 < (mul272 x y).tickDenom272 := by
  exact tickRatioPos272 (Nat.mul_pos (Nat.mul_pos (by decide +kernel) hx) hy)

theorem rectangleValue272 {x y m : CF272} (hx : 0< x.tickDenom272) (hy : 0< y.tickDenom272)
    (hm : 0< m.tickDenom272) :
    value272 (rect272 x y m) = clippedArea272 (value272 x) (value272 y) (value272 m) := by
  let a := min272 x m
  let b := min272 y m
  let z := diff272 (plus272 a b) m
  have ha : 0< a.tickDenom272 := minPos272 hx hm
  have hb : 0< b.tickDenom272 := minPos272 hy hm
  have hz : 0< z.tickDenom272 := gapPos272 (sumPos272 ha hb) hm
  have hsq := productPos272 hz hz
  have hdiv : 0<(over272 (mul272 z z) 2).tickDenom272 := tickRatioPos272 (Nat.mul_pos hsq (by decide))
  change value272 (diff272 (mul272 a b) (over272 (mul272 z z) 2)) = _
  rw [gapValue272 (productPos272 ha hb) hdiv, productValue272 ha hb,divideNaturalValue272 2 (by decide) hsq,
    productValue272 hz hz]
  have zv : value272 z = max 0 (value272 a+value272 b-value272 m) := by
    rw [show z=diff272 (plus272 a b) m from rfl,gapValue272 (sumPos272 ha hb) hm,sumValue272 ha hb]
  rw [zv,show value272 a = min (value272 x) (value272 m) from minValue272 hx hm,
    show value272 b = min (value272 y) (value272 m) from minValue272 hy hm]
  simp only [Nat.cast_ofNat,← sq]
  exact max_eq_right (clippedAreaNonneg272 (valueNonneg272 x) (valueNonneg272 y) (valueNonneg272 m))

end OpenProofs.Lib.Erdos272AreaValues

end

section

/- Continuous box coverage. The five coordinates here are measured in grid units,
so a feasible point can have arbitrary real coordinates between two adjacent grid ticks. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272Cover

structure Point272 where
  lPoint272 : ℝ
  tPoint272 : ℝ
  xPoint272 : ℝ
  yPoint272 : ℝ
  zPoint272 : ℝ

def inRange272 (v : ℝ) (r : CertRange272) : Prop := r.lowTick272 ≤ v ∧ v ≤ r.highTick272

structure InBox272 (p : Point272) (b : CertBox272) : Prop where
  lIn272 : inRange272 p.lPoint272 b.len272
  tIn272 : inRange272 p.tPoint272 b.theta272
  xIn272 : inRange272 p.xPoint272 b.xaxis272
  yIn272 : inRange272 p.yPoint272 b.yaxis272
  zLower272 : b.zaxis272.lowTick272 ≤ p.zPoint272
  zUpper272 : b.lifted272 = true → p.zPoint272 ≤ b.zaxis272.highTick272

structure Feasible272 (br : Nat) (p : Point272) : Prop where
  hasStepOne272 : br%2 = 1 →
    p.tPoint272+p.xPoint272+p.yPoint272 ≤ certUnit272 ∧
    p.lPoint272+p.tPoint272+p.xPoint272 ≤ certUnit272 ∧
    p.lPoint272+p.tPoint272+p.yPoint272 ≤ certUnit272
  hasStepTwo272 : br/2 = 2 → 2*p.lPoint272+p.tPoint272+2*p.zPoint272 ≤ certUnit272

theorem upperRestrict272 {r : CertRange272} {v : ℝ} {h : Nat}
    (hr : inRange272 v r) (hv : v ≤ h) : inRange272 v (restrict272 r h) :=
  ⟨hr.1, by simpa [restrict272] using le_min hr.2 hv⟩

theorem tickSubBound272 (n m : Nat) : (n:ℝ)-m ≤ (↑(n-m) : ℝ) := by
  by_cases h : m ≤ n
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    have hh : (n:ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_ge h
    linarith

theorem tickHalfBound272 (n : Nat) : (n:ℝ)/2 ≤ (↑((n+1)/2) : ℝ) := by
  have hn : n ≤ 2*((n+1)/2) := by omega
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by exact_mod_cast (Nat.mul_comm 2 _ ▸ hn : n ≤ _))

theorem coordinateCap272 {v a b : ℝ} {A B : Nat}
    (h : v+a+b ≤ certUnit272) (ha : (A:ℝ) ≤ a) (hb : (B:ℝ) ≤ b) :
    v ≤ (↑(certUnit272-A-B) : ℝ) := by
  rw [Nat.sub_sub]
  have hh := tickSubBound272 certUnit272 (A+B)
  push_cast at hh
  linarith

theorem clippedPoint272 {p : Point272} {b : CertBox272} {br : Nat}
    (hb : InBox272 p b) (hf : Feasible272 br p) : InBox272 p (clipBox272 br b) := by
  obtain ⟨hl,ht,hx,hy,hz,hu⟩ := hb
  have h1 (ho : br%2 = 1) := hf.hasStepOne272 ho
  have h2 (he : br/2 = 2) := hf.hasStepTwo272 he
  have hm : (↑(max b.xaxis272.lowTick272 b.yaxis272.lowTick272) : ℝ) ≤
      max p.xPoint272 p.yPoint272 := by
    simpa using max_le_max hx.1 hy.1
  have hmax (ho : br%2 = 1) :
      p.lPoint272+p.tPoint272+max p.xPoint272 p.yPoint272 ≤ certUnit272 := by
    rcases le_total p.xPoint272 p.yPoint272 with h | h
    · simpa [max_eq_right h] using (h1 ho).2.2
    · simpa [max_eq_left h] using (h1 ho).2.1
  have boundsOne (ho : br%2 = 1) :
      p.lPoint272 ≤ (↑(certUnit272-b.theta272.lowTick272-max b.xaxis272.lowTick272 b.yaxis272.lowTick272) : ℝ) ∧
      p.tPoint272 ≤ (↑(min (certUnit272-b.xaxis272.lowTick272-b.yaxis272.lowTick272)
          (certUnit272-b.len272.lowTick272-max b.xaxis272.lowTick272 b.yaxis272.lowTick272)) : ℝ) ∧
      p.xPoint272 ≤ (↑(min (certUnit272-b.theta272.lowTick272-b.yaxis272.lowTick272)
          (certUnit272-b.len272.lowTick272-b.theta272.lowTick272)) : ℝ) ∧
      p.yPoint272 ≤ (↑(min (certUnit272-b.theta272.lowTick272-b.xaxis272.lowTick272)
          (certUnit272-b.len272.lowTick272-b.theta272.lowTick272)) : ℝ) := by
    simp only [Nat.cast_min, le_min_iff]
    obtain ⟨a,b',c⟩ := h1 ho
    exact ⟨coordinateCap272 (hmax ho) ht.1 hm,
      ⟨coordinateCap272 a hx.1 hy.1, coordinateCap272 (by linarith [hmax ho]) hl.1 hm⟩,
      ⟨coordinateCap272 (by linarith) ht.1 hy.1, coordinateCap272 (by linarith) hl.1 ht.1⟩,
      ⟨coordinateCap272 (by linarith) ht.1 hx.1, coordinateCap272 (by linarith) hl.1 ht.1⟩⟩
  have boundsTwo (he : br/2 = 2) :
      p.lPoint272 ≤ (↑((certUnit272-b.theta272.lowTick272-2*b.zaxis272.lowTick272+1)/2) : ℝ) ∧
      p.tPoint272 ≤ (↑(certUnit272-2*b.len272.lowTick272-2*b.zaxis272.lowTick272) : ℝ) ∧
      p.zPoint272 ≤ (↑((certUnit272-2*b.len272.lowTick272-b.theta272.lowTick272+1)/2) : ℝ) := by
    have zl : (↑(2*b.zaxis272.lowTick272) : ℝ) ≤ 2*p.zPoint272 := by push_cast; linarith
    have ll : (↑(2*b.len272.lowTick272) : ℝ) ≤ 2*p.lPoint272 := by push_cast; linarith [hl.1]
    have a := coordinateCap272 (h2 he) ht.1 zl
    have c := coordinateCap272 (v := 2*p.zPoint272) (by linarith [h2 he]) ll ht.1
    exact ⟨le_trans (by linarith) (tickHalfBound272 _),
      coordinateCap272 (by linarith [h2 he]) ll zl, le_trans (by linarith) (tickHalfBound272 _)⟩
  by_cases ho : br%2 = 1 <;> by_cases he : br/2 = 2
  · obtain ⟨l₁,t₁,x₁,y₁⟩ := boundsOne ho
    obtain ⟨l₂,t₂,z₂⟩ := boundsTwo he
    simp [clipBox272, ho, he]
    exact ⟨upperRestrict272 (upperRestrict272 hl l₁) l₂,
        upperRestrict272 (upperRestrict272 ht t₁) t₂, upperRestrict272 hx x₁,
        upperRestrict272 hy y₁,hz, fun h => by simpa [restrict272] using le_min (hu h) z₂⟩
  · obtain ⟨l₁,t₁,x₁,y₁⟩ := boundsOne ho
    simp [clipBox272, ho, he]
    exact ⟨upperRestrict272 hl l₁,upperRestrict272 ht t₁,upperRestrict272 hx x₁,upperRestrict272 hy y₁,hz,hu⟩
  · obtain ⟨l₂,t₂,z₂⟩ := boundsTwo he
    simp [clipBox272, ho, he]
    exact ⟨upperRestrict272 hl l₂,upperRestrict272 ht t₂,hx,hy,hz,
      fun h => by simpa [restrict272] using le_min (hu h) z₂⟩
  · simpa [clipBox272, ho, he] using (show InBox272 p b from ⟨hl,ht,hx,hy,hz,hu⟩)


theorem feasibleNonempty272 {p : Point272} {b : CertBox272} {br : Nat}
    (hb : InBox272 p b) (hf : Feasible272 br p) (hmode : b.lifted272 = true → br/2 = 2) :
    emptyBox272 br b = false := by
  have t := hb.tIn272.1
  have x := hb.xIn272.1
  have y := hb.yIn272.1
  have l := hb.lIn272.1
  have z := hb.zLower272
  have z₀ : 0 ≤ p.zPoint272 := (Nat.cast_nonneg _).trans z
  have simple (h : br%2=1) :
      b.theta272.lowTick272+b.xaxis272.lowTick272+b.yaxis272.lowTick272 ≤ certUnit272 ∧
      b.len272.lowTick272+b.theta272.lowTick272+b.xaxis272.lowTick272 ≤ certUnit272 ∧
      b.len272.lowTick272+b.theta272.lowTick272+b.yaxis272.lowTick272 ≤ certUnit272 := by
    obtain ⟨h₁,h₂,h₃⟩ := hf.hasStepOne272 h
    constructor
    · exact_mod_cast (show (b.theta272.lowTick272:ℝ)+b.xaxis272.lowTick272+b.yaxis272.lowTick272 ≤ certUnit272 by linarith)
    constructor
    · exact_mod_cast (show (b.len272.lowTick272:ℝ)+b.theta272.lowTick272+b.xaxis272.lowTick272 ≤ certUnit272 by linarith)
    · exact_mod_cast (show (b.len272.lowTick272:ℝ)+b.theta272.lowTick272+b.yaxis272.lowTick272 ≤ certUnit272 by linarith)
  have other (h : br/2=2) :
      2*b.len272.lowTick272+b.theta272.lowTick272+2*b.zaxis272.lowTick272 ≤ certUnit272 := by
    have h' : 2*(b.len272.lowTick272:ℝ)+b.theta272.lowTick272+2*b.zaxis272.lowTick272 ≤ certUnit272 :=
      by linarith [hf.hasStepTwo272 h]
    exact_mod_cast h'
  simp only [emptyBox272, Bool.or_eq_false_iff, Bool.and_eq_false_imp, beq_iff_eq, decide_eq_false_iff_not,
    not_lt]
  exact ⟨⟨fun h => and_assoc.mpr (simple h), fun h => by have := other h; omega⟩, fun h => other (hmode h)⟩

theorem rangeCut272 {v : ℝ} {r : CertRange272} (h : inRange272 v r) :
    ∃ high : Bool, inRange272 v (cutAxis272 r high) := by
  rcases le_total (↑((r.lowTick272+r.highTick272)/2) : ℝ) v with hh | hh
  · exact ⟨true, hh, h.2⟩
  · exact ⟨false, h.1, hh⟩

theorem boxCut272 {p : Point272} {b : CertBox272} (h : InBox272 p b) (j : Nat)
    (hj : j < (if b.lifted272 then 5 else 4)) :
    ∃ high : Bool, InBox272 p (cutBox272 b j high) := by
  obtain ⟨l,t,x,y,z,u⟩ := h
  rcases j with _ | ⟨j⟩
  · obtain ⟨v,hv⟩ := rangeCut272 l
    exact ⟨v,hv,t,x,y,z,u⟩
  rcases j with _ | ⟨j⟩
  · obtain ⟨v,hv⟩ := rangeCut272 t
    exact ⟨v,l,hv,x,y,z,u⟩
  rcases j with _ | ⟨j⟩
  · obtain ⟨v,hv⟩ := rangeCut272 x
    exact ⟨v,l,t,hv,y,z,u⟩
  rcases j with _ | ⟨j⟩
  · obtain ⟨v,hv⟩ := rangeCut272 y
    exact ⟨v,l,t,x,hv,z,u⟩
  have h₅ : b.lifted272 = true := by cases h : b.lifted272 <;> simp_all; omega
  obtain ⟨v,hv⟩ := rangeCut272 (show inRange272 p.zPoint272 b.zaxis272 from ⟨z,u h₅⟩)
  exact ⟨v,l,t,x,y,hv.1,fun _ => hv.2⟩

theorem boxLift272 {p : Point272} {b : CertBox272} {br : Nat} (h : InBox272 p b)
    (hf : Feasible272 br p) (hm : br/2=2) : InBox272 p (liftBox272 b) := by
  obtain ⟨l,t,x,y,z,u⟩ := h
  refine ⟨l,t,x,y,by simpa [liftBox272] using (Nat.cast_nonneg _).trans z,fun _ => ?_⟩
  have ha := tickSubBound272 certUnit272 b.theta272.lowTick272
  have hh := tickHalfBound272 (certUnit272-b.theta272.lowTick272)
  have hs := tickSubBound272 ((certUnit272-b.theta272.lowTick272+1)/2) b.len272.lowTick272
  change p.zPoint272 ≤ (↑((certUnit272-b.theta272.lowTick272+1)/2-b.len272.lowTick272) : ℝ)
  linarith [hf.hasStepTwo272 hm,l.1,t.1]


theorem clipFlag272 (br : Nat) (b : CertBox272) : (clipBox272 br b).lifted272 = b.lifted272 := by
  by_cases h : br%2=1 <;> by_cases h' : br/2=2 <;> simp [clipBox272,h,h']

theorem cutFlag272 (b : CertBox272) (j : Nat) (v : Bool) :
    (cutBox272 b j v).lifted272 = b.lifted272 := by
  cases j with
  | zero => rfl
  | succ j => cases j with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j => cases j <;> rfl

def acceptedPoint272 (br : Nat) (p : Point272) : Prop :=
  ∃ box rule, InBox272 p box ∧ leafOK272 br box rule = true

theorem treeCoversPoint272 {p : Point272} {br : Nat} (hf : Feasible272 br p)
    (tree : CertTree272) (b : CertBox272) (inside : InBox272 p b)
    (mode : b.lifted272 = true → br/2 = 2) (valid : checkTree272 br tree b = true) :
    acceptedPoint272 br p := by
  induction tree generalizing b with
  | endLeaf272 rule => exact ⟨_,rule,clippedPoint272 inside hf,valid⟩
  | voidLeaf272 =>
    change emptyBox272 br b = true at valid
    rw [feasibleNonempty272 inside hf mode] at valid
    contradiction
  | splitNode272 j hi lo ih il =>
    change (_ && _ && _) = true at valid
    obtain ⟨⟨hj,vh⟩,vl⟩ := Bool.and_eq_true_iff.mp valid |>.imp_left Bool.and_eq_true_iff.mp
    obtain ⟨v,hin⟩ := boxCut272 (clippedPoint272 inside hf) j
      (by simpa [clipFlag272] using of_decide_eq_true hj)
    cases v with
    | false => exact il _ hin (by simpa [cutFlag272,clipFlag272] using mode) vl
    | true => exact ih _ hin (by simpa [cutFlag272,clipFlag272] using mode) vh
  | liftNode272 child ih =>
    change (_ && _ && _) = true at valid
    obtain ⟨⟨he,_⟩,vc⟩ := Bool.and_eq_true_iff.mp valid |>.imp_left Bool.and_eq_true_iff.mp
    have he' : br/2 = 2 := of_decide_eq_true (by simpa using he)
    exact ih _ (boxLift272 (clippedPoint272 inside hf) hf he') (fun _ => he') vc

theorem coveredPoint272 {br : Nat} {b : CertBox272} {p : Point272} (hf : Feasible272 br p)
    (hc : Covered272 br b) (inside : InBox272 p b) (mode : b.lifted272 = true → br/2 = 2) :
    acceptedPoint272 br p := by
  induction hc with
  | byTree272 b tree h => exact treeCoversPoint272 hf tree b inside mode h
  | bySplit272 b j hj _ _ ih il =>
    obtain ⟨v,hin⟩ := boxCut272 (clippedPoint272 inside hf) j (by simpa [clipFlag272] using hj)
    cases v with
    | false => exact il hin (by simpa [cutFlag272,clipFlag272] using mode)
    | true => exact ih hin (by simpa [cutFlag272,clipFlag272] using mode)
  | byLift272 b h _ ih => exact ih (boxLift272 (clippedPoint272 inside hf) hf h.1) (fun _ => h.1)

end OpenProofs.Lib.Erdos272Cover

end

section

/- Finite progressions through a center as a step with a left and right radius. -/

open Finset OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid

namespace OpenProofs.Lib.Erdos272StarShape

structure StarShape272 where
  shapeStep272 : Nat
  shapeLeft272 : Nat
  shapeRight272 : Nat

instance shapeEquality272 : DecidableEq StarShape272
  | ⟨d,i,j⟩, ⟨e,x,y⟩ => decidable_of_iff (d=e ∧ i=x ∧ j=y)
      ⟨fun ⟨rfl,rfl,rfl⟩ => rfl,fun h => ⟨congrArg StarShape272.shapeStep272 h,
        congrArg StarShape272.shapeLeft272 h,congrArg StarShape272.shapeRight272 h⟩⟩

def shapeSet272 (c : Nat) (v : StarShape272) :=
  natGrid272 (c-v.shapeLeft272*v.shapeStep272) v.shapeStep272 (v.shapeLeft272+v.shapeRight272+1)

theorem starShapeExists272 {N c : Nat} {S : Finset Nat} (sub : S⊆Icc 1 N) (center : c∈S)
    (large : 2≤#S) (ap : ∃ l>0,(S : Set Nat).IsAPOfLength l) :
    ∃ v : StarShape272, 0< v.shapeStep272 ∧ v.shapeStep272≤ N ∧ v.shapeLeft272*v.shapeStep272≤ c ∧
      S=shapeSet272 c v := by
  let hn : S.Nonempty := ⟨c,center⟩
  let lo := S.min' hn
  let hi := S.max' hn
  let d := hullStep272 S hn
  let k := (hi-lo)/d+1
  have hd : 0< d := positiveHullStep272 hn large
  have grid : S=natGrid272 lo d k := by
    rw [←hullGrid272 hn large]
    exact Subset.antisymm (subsetHull272 ..) ((setIsAPIffHull272 hn large).mp ap)
  have hc := grid ▸ center
  obtain ⟨i,hi',eq⟩ := mem_image.mp (show c∈natGrid272 lo d k from hc)
  have hi₂ := mem_range.mp hi'
  let j := k-1-i
  have k₂ : 2≤ k := by simpa only [grid,gridCard272 hd] using large
  have dj : lo+d∈S := by rw [grid]; exact mem_image.mpr ⟨1,mem_range.mpr k₂,by simp⟩
  have dN := (mem_Icc.mp (sub dj)).2
  have ci : c-i*d=lo := by omega
  have kj : i+j+1=k := by dsimp [j]; omega
  refine ⟨⟨d,i,j⟩,hd,(show d≤ N by omega),(show i*d≤ c by omega),?_⟩
  simpa only [shapeSet272,ci,kj] using grid

theorem shapeLeftPoint272 {c d i j a : Nat} (bound : i*d≤ c) (ha : a ≤ i) :
    c-a*d ∈ shapeSet272 c ⟨d,i,j⟩ := by
  refine mem_image.mpr ⟨i-a,mem_range.mpr (show i - a < i + j + 1 by omega),?_⟩
  change c-i*d + (i-a)*d = c-a*d
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right d ha
  omega

theorem shapeRightPoint272 {c d i j b : Nat} (bound : i*d≤ c) (hb : b≤ j) :
    c+b*d ∈ shapeSet272 c ⟨d,i,j⟩ := by
  refine mem_image.mpr ⟨i+b,mem_range.mpr (show i + b < i + j + 1 by omega),?_⟩
  change c-i*d+(i+b)*d=c+b*d
  rw [Nat.add_mul]
  omega

end OpenProofs.Lib.Erdos272StarShape

end

section

/- Reflection of finite grids and of the arithmetic-progression condition. -/

open Finset OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid OpenProofs.Lib.Erdos272AP

namespace OpenProofs.Lib.Erdos272Reflection

def mirrorSet272 (M : Nat) (S : Finset Nat) := S.image (fun x => M-x)

theorem mirrorNonempty272 {M : Nat} {S : Finset Nat} (h : S.Nonempty) : (mirrorSet272 M S).Nonempty := h.image _

theorem mirrorInvolution272 {M : Nat} {S : Finset Nat} (bound : ∀ x∈S, x≤ M) :
    mirrorSet272 M (mirrorSet272 M S)=S := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    simpa [Nat.sub_sub_self (bound z hz)] using hz
  · intro hx
    exact mem_image.mpr ⟨M-x,mem_image.mpr ⟨x,hx,rfl⟩,Nat.sub_sub_self (bound x hx)⟩

theorem mirrorCard272 {M : Nat} {S : Finset Nat} (bound : ∀ x∈S, x≤ M) :
    #(mirrorSet272 M S)=#S := by
  apply card_image_of_injOn
  intro x hx y hy eq
  change M-x=M-y at eq
  have := bound x hx
  have := bound y hy
  omega

theorem mirrorGrid272 {M a d n : Nat} (bound : a+n*d≤ M) :
    mirrorSet272 M (natGrid272 a d (n+1)) = natGrid272 (M-(a+n*d)) d (n+1) := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have le := Nat.lt_succ_iff.mp (mem_range.mp hi)
    refine mem_image.mpr ⟨n-i,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right d le
    omega
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have le := Nat.lt_succ_iff.mp (mem_range.mp hi)
    refine mem_image.mpr ⟨a+(n-i)*d,mem_image.mpr ⟨n-i,mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right d le
    omega

theorem mirrorProgression272 {M : Nat} {S : Finset Nat} (bound : ∀ x∈S, x≤ M)
    (ap : ∃ l>0,(S:Set Nat).IsAPOfLength l) : ∃ l>0,(mirrorSet272 M S:Set Nat).IsAPOfLength l := by
  obtain ⟨l,hl,hap⟩ := ap
  by_cases big : 2≤#S
  · have hn : S.Nonempty := by apply card_pos.mp; omega
    let a := S.min' hn
    let d := hullStep272 S hn
    let n := (S.max' hn-a)/d
    have hd : 0< d := positiveHullStep272 hn big
    have eq : S=natGrid272 a d (n+1) := by
      rw [←hullGrid272 hn big]
      exact Subset.antisymm (subsetHull272 ..) ((setIsAPIffHull272 hn big).mp ⟨l,hl,hap⟩)
    have mem : a+n*d∈S := by rw [eq]; exact mem_image.mpr ⟨n,mem_range.mpr (Nat.lt_succ_self n),rfl⟩
    rw [eq,mirrorGrid272 (bound _ mem)]
    exact ⟨n+1,by exact_mod_cast (Nat.zero_lt_succ n),_,d,gridIsAP272 hd⟩
  · obtain ⟨a,d,h⟩ := hap
    have aa : a∈S := by
      change a∈(S:Set Nat)
      rw [h.eq]
      exact ⟨0,by simpa using hl,by simp⟩
    have pos := card_pos.mpr (show S.Nonempty from ⟨a,aa⟩)
    apply smallIntersectionAP272 <;> rw [mirrorCard272 bound] <;> omega

theorem hullGoodIff272 {S T : Finset Nat} (ht : T.Nonempty) (big : 2≤#T) :
    arithHull272 T ht ⊆ S ↔ ∃ P : Finset Nat, ∃ l>0,(P:Set Nat).IsAPOfLength l ∧ T⊆P ∧ P⊆S := by
  constructor
  · intro sub
    obtain ⟨l,hl,ap⟩ := hullIsAP272 ht big
    exact ⟨_,l,hl,ap,subsetHull272 ..,sub⟩
  · rintro ⟨P,l,_,ap,sub,inc⟩
    exact fun _ hx => inc (hullInProgression272 ht ap (show (T:Set Nat)⊆P from sub) hx)

theorem reflectedHullGood272 {M : Nat} {S T : Finset Nat} (bound : ∀ x∈S, x≤ M) (sub : T⊆S)
    (hn : T.Nonempty) (big : 2≤#T) :
    arithHull272 T hn ⊆ S ↔ arithHull272 (mirrorSet272 M T) (mirrorNonempty272 hn) ⊆ mirrorSet272 M S := by
  have bounds (U : Finset Nat) : ∀ x∈mirrorSet272 M U, x≤ M := by
    intro x hx; obtain ⟨y,_,rfl⟩ := mem_image.mp hx; exact Nat.sub_le ..
  have tlim : ∀ x∈T,x≤ M := fun x hx => bound x (sub hx)
  have mb : 2≤#(mirrorSet272 M T) := (mirrorCard272 tlim) ▸ big
  rw [hullGoodIff272 hn big,hullGoodIff272 (mirrorNonempty272 hn) mb]
  constructor
  · rintro ⟨P,l,hl,hp,inc,fit⟩
    obtain ⟨k,hk,ap⟩ := mirrorProgression272 (M:=M) (fun x hx => bound _ (fit hx)) ⟨l,hl,hp⟩
    exact ⟨_,k,hk,ap,image_subset_image inc,image_subset_image fit⟩
  · rintro ⟨P,l,hl,hp,inc,fit⟩
    obtain ⟨k,hk,ap⟩ := mirrorProgression272 (M:=M) (fun x hx => bounds _ _ (fit hx)) ⟨l,hl,hp⟩
    have h₁ : mirrorSet272 M (mirrorSet272 M T)⊆mirrorSet272 M P := image_subset_image inc
    have h₂ : mirrorSet272 M P⊆mirrorSet272 M (mirrorSet272 M S) := image_subset_image fit
    rw [mirrorInvolution272 tlim] at h₁
    rw [mirrorInvolution272 bound] at h₂
    exact ⟨_,k,hk,ap,h₁,h₂⟩

end OpenProofs.Lib.Erdos272Reflection

end

section

/- Counting the intersecting and disjoint cores at a fixed grid step. Each
    intersecting pair is charged to its later start, including repeated cores. -/

open Finset OpenProofs.Lib.Erdos272Grid

namespace OpenProofs.Lib.Erdos272WorldB

theorem laterStartInGrid272 {a b d m n x : Nat} (hd : 0< d) (hab : a ≤ b)
    (hx : x ∈ natGrid272 a d m) (hx' : x ∈ natGrid272 b d n) : b ∈ natGrid272 a d m := by
  obtain ⟨i,hi,he⟩ := mem_image.mp hx
  obtain ⟨j,_,he'⟩ := mem_image.mp hx'
  have hij : j*d ≤ i*d := by omega
  have hj := Nat.le_of_mul_le_mul_right hij hd
  refine mem_image.mpr ⟨i-j, mem_range.mpr (by have := mem_range.mp hi; omega), ?_⟩
  simp only [Nat.sub_mul]
  omega

theorem disjointGridCount272 {ι : Type*} [DecidableEq ι] (I : Finset ι) (a k : ι → Nat)
    {d H : Nat} (hd : 0< d)
    (depth : ∀ i∈I, #(I.filter (fun j => a i ∈ natGrid272 (a j) d (k j))) ≤ H) :
    #I*#I ≤ 2*#I*H +
      ∑ i ∈ I, #(I.filter (fun j => Disjoint (natGrid272 (a i) d (k i)) (natGrid272 (a j) d (k j)))) := by
  classical
  let g (i : ι) := natGrid272 (a i) d (k i)
  let h (i j : ι) := if a i ∈ g j then 1 else 0
  let dis (i j : ι) := if Disjoint (g i) (g j) then 1 else 0
  have each (i j : ι) : 1 ≤ h i j + h j i + dis i j := by
    by_cases hij : Disjoint (g i) (g j)
    · simp [dis,hij]
    · obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hij
      rcases le_total (a i) (a j) with ha | ha
      · have hm : a j ∈ g i := laterStartInGrid272 hd ha hx hx'
        simp only [h,hm,if_true]; omega
      · have hm : a i ∈ g j := laterStartInGrid272 hd ha hx' hx
        simp only [h,hm,if_true]; omega
  have htotal : (∑ i ∈ I, ∑ j ∈ I, h i j) ≤ #I*H := by
    calc
      _ ≤ ∑ i ∈ I, H := sum_le_sum (fun i hi => by simpa only [card_filter,g,h] using depth i hi)
      _ = _ := by simp
  have htotal' : (∑ i ∈ I, ∑ j ∈ I, h j i) ≤ #I*H := by rw [sum_comm]; exact htotal
  have upper : (∑ i ∈ I, ∑ j ∈ I, 1) ≤ ∑ i ∈ I, ∑ j ∈ I, (h i j+h j i+dis i j) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => each i j
  simp only [sum_add_distrib, Nat.nsmul_eq_mul, sum_const, mul_one] at upper
  simp only [card_filter]
  change #I*#I ≤ 2*#I*H + ∑ i ∈ I, ∑ j ∈ I, dis i j
  linarith

end OpenProofs.Lib.Erdos272WorldB

end

section

/- The full surviving staircase has interval rows and columns, even for sparse families. -/

open Finset OpenProofs.Lib.Erdos272ResiduePlane OpenProofs.Lib.Erdos272IntervalPairs
open OpenProofs.Lib.Erdos272IntervalStats

namespace OpenProofs.Lib.Erdos272KilledPlane

noncomputable def rrKilled272 (c N d r : Nat) (I : Finset (Nat×Nat)) :=
  gapEdges272 c N I ∪ ((orderedPairs272 (c+1) N).filter (fun p => p.1%d≠r ∧ p.2%d≠r))

theorem rightResidue272 {c N d r : Nat} (I : Finset (Nat×Nat)) (hd : 0< d) :
    let w : ℚ := (1-1/(d:ℚ))^2
    (1-w)*#(gapEdges272 c N I)+w*#(orderedPairs272 (c+1) N) ≤ #(rrKilled272 c N d r I)+2*N := by
  classical
  let H := Icc (c+1) N
  let V := H.filter (fun x => x%d≠r)
  let A := orderedPairs272 (c+1) N
  let G := gapEdges272 c N I
  let S := rel272 H H (survives272 I)
  let T := rel272 V V (survives272 I)
  have part : S=A \ G := by
    apply Finset.ext
    intro p
    constructor
    · intro v
      obtain ⟨h,ord,all⟩ := mem_filter.mp v
      apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨h,ord⟩,?_⟩
      intro g
      obtain ⟨_,_,t,ht,a,b⟩ := mem_filter.mp g
      rcases all t ht with one|one <;> rcases a with a|a <;> rcases b with b|b <;> omega
    · intro v
      obtain ⟨a,no⟩ := mem_sdiff.mp v
      obtain ⟨h,ord⟩ := mem_filter.mp a
      apply mem_filter.mpr
      refine ⟨h,ord,?_⟩
      intro t ht
      by_contra! bad
      apply no
      apply mem_filter.mpr
      exact ⟨h,ord,t,ht,by by_cases e : p.1< t.1 <;> simp_all,
        by by_cases e : p.2< t.1 <;> simp_all⟩
  have subG : G⊆A := fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  have eq : #S+#G=#A := part ▸ card_sdiff_add_card_eq_card subG
  have st : T⊆S := by
    intro p h
    obtain ⟨v,pred⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_product.mp v
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp l).1,(mem_filter.mp r).1⟩,pred⟩
  have dis : Disjoint G T := disjoint_left.mpr fun p h k => (mem_sdiff.mp (part ▸ st k)).2 h
  have sub : G∪T⊆rrKilled272 c N d r I := by
    intro p h
    rcases mem_union.mp h with g|t
    · exact mem_union_left _ g
    · obtain ⟨v,_⟩ := mem_filter.mp t
      obtain ⟨l,r⟩ := mem_product.mp v
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp (part ▸ st t)).1,(mem_filter.mp l).2,(mem_filter.mp r).2⟩)
  have cap := card_le_card sub
  rw [card_union_of_disjoint dis] at cap
  have res := thinPlane272 (r:=r) hd H H (survives272 I) (fun x _ => survivorRows272 I _ _ x)
    (fun y _ => survivorCols272 I _ _ y)
  have cnt : (#S:ℚ)+#G=#A := by exact_mod_cast eq
  have cost : (#G:ℚ)+#T≤#(rrKilled272 c N d r I) := by exact_mod_cast cap
  have hi : #H≤ N := by simp [H,Nat.card_Icc]
  have hh : (#H:ℚ)≤ N := by exact_mod_cast hi
  let w : ℚ := (1-1/(d:ℚ))^2
  change w*#S≤#T+#H+#H at res
  change (1-w)*#G+w*#A≤_
  rw [←cnt]
  linarith only [res,hh,cost]

end OpenProofs.Lib.Erdos272KilledPlane

end

section

/- Coprime pairs on one side of a center, including the empty side. -/

open Finset OpenProofs.Lib.Erdos272SmallSieve OpenProofs.Lib.Erdos272Sieve
open OpenProofs.Lib.Erdos272SieveCounts

namespace OpenProofs.Lib.Erdos272SameSide

def coprimeBox272 (a b : Nat) := (sieveBox272 a b).filter fun p => p.1.Coprime p.2
def increasingCoprime272 (m : Nat) := (coprimeBox272 m m).filter fun p => p.1< p.2

theorem diagonalCoprime272 (m : Nat) :
    #(coprimeBox272 m m)=2*#(increasingCoprime272 m)+(if 0< m then 1 else 0) := by
  classical
  let B := coprimeBox272 m m
  let D := B.filter fun p => p.1=p.2
  let R := B.filter fun p => p.2< p.1
  let L := increasingCoprime272 m
  have sw (p : Nat×Nat) : p.swap∈B ↔ p∈B := by
    simp [B,coprimeBox272,sieveBox272,and_comm,Nat.coprime_comm]
  have he : L.image Prod.swap = R := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨(sw q).mpr (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
    · intro hp
      obtain ⟨hB,lt⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨(sw p).mpr hB,lt⟩,Prod.swap_swap _⟩
  have same : #R=#L := by rw [←he,card_image_of_injective _ Prod.swap_injective]
  have diag : #D=(if 0< m then 1 else 0) := by
    by_cases hp : 0< m
    · have e : D={(1,1)} := by
        ext p
        obtain ⟨x,y⟩ := p
        simp only [D,B,coprimeBox272,sieveBox272,mem_filter,mem_product,mem_Ioc,mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_,h⟩,rfl⟩
          have one : x=1 := by simpa [Nat.Coprime] using h
          exact ⟨one,one⟩
        · rintro ⟨rfl,rfl⟩; simp; exact hp
      simp [e,hp]
    · have z : m=0 := by omega
      simp [D,B,coprimeBox272,sieveBox272,z]
  have eq : (L∪R)∪D=B := by
    ext p
    simp only [D,R,L,increasingCoprime272,mem_union,mem_filter]
    change ((p∈B ∧ p.1< p.2) ∨ p∈B ∧ p.2< p.1) ∨ p∈B ∧ p.1=p.2 ↔ p∈B
    by_cases mem : p∈B
    · simp [mem]; omega
    · simp [mem]
  have dis : Disjoint L R := disjoint_left.mpr (fun p hl hr => by
    have a : p.1< p.2 := (mem_filter.mp hl).2; have b : p.2< p.1 := (mem_filter.mp hr).2; omega)
  have dd : Disjoint (L∪R) D := disjoint_left.mpr fun p h hD => by
    have e : p.1=p.2 := (mem_filter.mp hD).2
    rcases mem_union.mp h with hl|hr
    · have : p.1< p.2 := (mem_filter.mp hl).2; omega
    · have : p.2< p.1 := (mem_filter.mp hr).2; omega
  have hb := congrArg Finset.card eq
  rw [card_union_of_disjoint dd,card_union_of_disjoint dis,same,diag] at hb
  change #B=2*#L+_
  omega

theorem sameSideEstimates272 (m : Nat) :
    (1-badCoeff272)/2*(m:ℚ)^2-23*m-1/2 ≤ #(increasingCoprime272 m) ∧
      (#(increasingCoprime272 m):ℚ) ≤ (384/1225:ℚ)*m^2+16*m := by
  classical
  have count : #(coprimeBox272 m m) + #(badBox272 m m) = m*m := by
    simpa [coprimeBox272,badBox272,sieveBox272,card_product,Nat.card_Ioc] using
      card_filter_add_card_filter_not (s:=sieveBox272 m m) (fun p => p.1.Coprime p.2)
  have count' : (#(coprimeBox272 m m):ℚ)+#(badBox272 m m)=(m:ℚ)*m := by exact_mod_cast count
  have hc : (#(coprimeBox272 m m):ℚ) ≤ siftCount272 m m := by
    exact_mod_cast (show #(coprimeBox272 m m) ≤ siftCount272 m m by
      simp only [coprimeBox272,card_filter,siftCount272]
      apply sum_le_sum
      intro q _
      by_cases eq : q.1.Coprime q.2
      · rw [if_pos eq]
        simp [siftBit272,show q.1.gcd q.2=1 from eq]
      · rw [if_neg eq]; exact Nat.zero_le _)
  have he := diagonalCoprime272 m
  have h₁ : (2:ℚ)*#(increasingCoprime272 m) ≤ #(coprimeBox272 m m) := by
    exact_mod_cast (show 2*#(increasingCoprime272 m)≤#(coprimeBox272 m m) by omega)
  have h₂ : (#(coprimeBox272 m m):ℚ) ≤ 2*#(increasingCoprime272 m)+1 := by
    exact_mod_cast (show #(coprimeBox272 m m)≤2*#(increasingCoprime272 m)+1 by split at he <;> omega)
  have bad := noncoprimeEstimate272 m m
  have small := (abs_le.mp (smallSieveError272 m m)).2
  constructor <;> linarith only [count',hc,h₁,h₂,bad,small]

end OpenProofs.Lib.Erdos272SameSide

end

section

/- A bound on the number of noncoprime pairs in a positive integer rectangle. -/

open Finset OpenProofs.Lib.Erdos272SmallSieve OpenProofs.Lib.Erdos272Sieve
open OpenProofs.Lib.Erdos272OddSmall OpenProofs.Lib.Erdos272OddMiddle OpenProofs.Lib.Erdos272SieveCounts OpenProofs.Lib.Erdos272Tail

namespace OpenProofs.Lib.Erdos272OddCounts

def oddBadBox272 (a b : Nat) :=
  (sieveBox272 a b).filter fun q => ¬(ordCompl[2] q.1).Coprime q.2

theorem oddBadCensus272 (a b : Nat) :
    #(oddBadBox272 a b) + oddSiftCount272 a b ≤
      a*b + (∑ p∈mediumPrimes272, oddMiddleCount272 a b p) + #(tailBox272 a b) := by
  classical
  let D := sieveBox272 a b
  let g (q : Nat×Nat) := q.1.gcd q.2
  let sift (q : Nat×Nat) := (¬3∣g q) ∧ (¬5∣g q) ∧ (¬7∣g q)
  let small := D.filter fun q => ¬sift q
  let mid (p : Nat) := D.filter fun q => p∣g q ∧ (¬3*p∣g q)
  have sub : oddBadBox272 a b ⊆ (small ∪ mediumPrimes272.biUnion mid) ∪ tailBox272 a b := by
    intro q hq
    obtain ⟨hq,crooked⟩ := mem_filter.mp hq
    by_cases s : sift q
    · obtain ⟨p,hp,h₀⟩ := Nat.exists_prime_and_dvd (n:=(ordCompl[2] q.1).gcd q.2)
          (by simpa [Nat.Coprime] using crooked)
      have hx := h₀.trans (Nat.gcd_dvd_left ..)
      have hdiv : p∣g q := Nat.dvd_gcd (hx.trans (Nat.ordCompl_dvd ..)) (h₀.trans (Nat.gcd_dvd_right ..))
      have nz : q.1≠0 := (mem_Ioc.mp (mem_product.mp hq).1).1.ne'
      have notTwo : p≠2 := fun he => Nat.not_dvd_ordCompl Nat.prime_two nz (he ▸ hx)
      by_cases hbig : 37≤ p
      · obtain ⟨in₁,_⟩ := mem_product.mp (show q∈(Ioc 0 a)×ˢ(Ioc 0 b) from hq)
        have pd := Nat.le_of_dvd (mem_Ioc.mp in₁).1 (hdiv.trans (Nat.gcd_dvd_left ..))
        apply mem_union_right
        simp only [tailBox272,mem_filter]
        exact ⟨hq,p,mem_range.mpr (by have := (mem_Ioc.mp in₁).2; omega),hbig,hp,hdiv⟩
      · have neP (k : Nat) (hn : ¬k∣g q) : p≠k := fun e => hn (e ▸ hdiv)
        have pm := smallPrimeCases272 (by omega) hp notTwo (neP 3 s.1) (neP 5 s.2.1) (neP 7 s.2.2)
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p,pm,mem_filter.mpr ⟨hq,hdiv,
          fun hd => s.1 ((dvd_mul_right 3 p).trans hd)⟩⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq,s⟩))
  have total : oddSiftCount272 a b + #small = a*b := by
    have he := card_filter_add_card_filter_not (s:=D) sift
    simpa only [oddSiftCount272,oddSiftBit272,small,sift,g,D,card_filter,sieveBox272,card_product,Nat.card_Ioc,
      Nat.sub_zero] using he
  have me (p : Nat) : #(mid p)=oddMiddleCount272 a b p := by simp only [mid,D,g,card_filter,oddMiddleCount272,oddMiddleBit272]
  have h₁ := (card_le_card sub).trans (card_union_le ..)
  have h₂ := card_union_le small (mediumPrimes272.biUnion mid)
  have h₃ : #(mediumPrimes272.biUnion mid) ≤ ∑ p∈mediumPrimes272, oddMiddleCount272 a b p := by
    simpa only [← me] using (card_biUnion_le (s:=mediumPrimes272) (t:=mid))
  omega

theorem oddBadEstimate272 (a b : Nat) :
    (#(oddBadBox272 a b):ℚ) ≤ oddBadCoeff272*(a:ℚ)*b + 15*((a:ℚ)+b) := by
  have count : (#(oddBadBox272 a b):ℚ)+oddSiftCount272 a b ≤ (a:ℚ)*b+
      (∑ p∈mediumPrimes272,(oddMiddleCount272 a b p:ℚ))+#(tailBox272 a b) := by
    exact_mod_cast oddBadCensus272 a b
  have small := (abs_le.mp (oddSmallSieveError272 a b)).1
  have big := largePrimeTailCount272 a b
  have mid : (∑ p∈mediumPrimes272,(oddMiddleCount272 a b p:ℚ)) ≤
      ((8/9:ℚ)*a*b)*middleSum272+7*((a:ℚ)+b) := by
    calc
      _ ≤ ∑ p∈mediumPrimes272, ((8/9:ℚ)*a*b/(p:ℚ)^2+((a:ℚ)+b)) := sum_le_sum fun p hp =>
        oddMiddleCountBound272 a b (by unfold mediumPrimes272 at hp; simp only [mem_insert,mem_singleton] at hp; omega)
      _ = _ := by
        simp only [div_eq_mul_inv,sum_add_distrib,← mul_sum,sum_const]
        have hm : ∑ p∈mediumPrimes272, ((p:ℚ)^2)⁻¹ = middleSum272 := by
          norm_num [mediumPrimes272,middleSum272]
        have hc : #mediumPrimes272=7 := by decide +kernel
        rw [hm,hc]
        norm_num
        ring
  unfold oddBadCoeff272
  linarith only [count,small,big,mid]

end OpenProofs.Lib.Erdos272OddCounts

end

section

/- Counting intersecting intervals of a minimum length on an arbitrary finite chain. -/

open Finset OpenProofs.Lib.Erdos272Rectangle OpenProofs.Lib.Erdos272Area OpenProofs.Lib.Erdos272AreaValues

namespace OpenProofs.Lib.Erdos272ChainCap

def chainCap272 (k M : ℚ) :=
  if M≤ k then 0 else if M≤2*k then (M-k)^2/2 else (M^2-2*k^2)/4

theorem capFromTotal272 {x y k M : ℚ} (hx : 0≤ x) (hy : 0≤ y) (hk : 0≤ k) (hM : k≤ M)
    (total : x+y≤ M) : clippedArea272 x y (M-k)≤ chainCap272 k M := by
  let m := M-k
  let u := min x m
  let v := min y m
  let s := u+v
  have lo : 0≤ m := sub_nonneg.mpr hM
  have up : 0≤ u := le_min hx lo
  have vp : 0≤ v := le_min hy lo
  have pos : 0≤ s := add_nonneg up vp
  have lim : s≤ M := (add_le_add (min_le_left ..) (min_le_left ..)).trans total
  have two : s≤2*m := by have hu : u≤ m := min_le_right ..; have hv : v≤ m := min_le_right ..; dsimp [s]; linarith
  have uv : 4*u*v≤ s^2 := by dsimp [s]; nlinarith only [sq_nonneg (u-v)]
  change u*v-(max 0 (s-m))^2/2≤_
  unfold chainCap272
  split_ifs with low mid
  · have mz : m=0 := by dsimp [m]; linarith
    have sz : s=0 := by linarith
    rw [mz,sz]; norm_num; nlinarith only [uv,sz]
  · by_cases sm : s≤ m
    · rw [max_eq_left (by linarith)]
      have sq := pow_le_pow_left₀ pos sm 2
      change _≤ m^2/2
      nlinarith only [uv,sq,sq_nonneg m]
    · rw [max_eq_right (by linarith)]
      change _≤ m^2/2
      nlinarith only [uv,sq_nonneg (s-2*m)]
  · have left : 0≤2*m-M := by dsimp [m]; linarith
    by_cases sm : s≤ m
    · rw [max_eq_left (by linarith)]
      have sq := pow_le_pow_left₀ pos sm 2
      have prod := mul_nonneg hk (show 0≤2*M-3*k by linarith)
      dsimp [m] at sq
      nlinarith only [uv,sq,prod]
    · rw [max_eq_right (by linarith)]
      have prod := mul_nonneg (sub_nonneg.mpr lim) (show 0≤4*m-M-s by linarith)
      dsimp [m] at prod ⊢
      nlinarith only [uv,prod]

theorem latticeClip272 (x y m : Nat) :
    (#(endpointPairs272 x y m):ℚ)≤ clippedArea272 x y m+x+y+1 := by
  rw [clipEndpoints272 x y m]
  have h := endpointAreaUpper272 (x:=min x m) (y:=min y m) (min_le_right ..) (min_le_right ..)
  rw [castGap272,Nat.cast_add] at h
  simp only [Nat.cast_min] at h
  unfold clippedArea272 innerArea272
  linarith only [h,min_le_left (x:ℚ) m,min_le_left (y:ℚ) m]

theorem chainLengthCount272 {M k : Nat} (I : Finset (Nat×Nat))
    (bounds : ∀ p∈I,p.2≤ M ∧ p.1+k≤ p.2)
    (cross : ∀ p∈I,∀ q∈I,p.1≤ q.2) :
    (#I:ℚ)≤ chainCap272 k M+M+1 := by
  classical
  by_cases kn : k≤ M
  · let z := I.sup Prod.fst
    have zM : z≤ M := Finset.sup_le fun p hp => by have := bounds p hp; omega
    have target (p) (hp : p∈I) : (p.1,M-p.2)∈endpointPairs272 z (M-z) (M-k) := by
      have l : p.1≤ z := le_sup (f:=Prod.fst) hp
      have r : z≤ p.2 := Finset.sup_le fun q hq => cross q hq p hp
      have h := bounds p hp
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
      change p.1+(M-p.2)≤ M-k
      omega
    let f (p : Nat×Nat) := (p.1,M-p.2)
    have inj : Set.InjOn f (↑I) := by
      intro p hp q hq e
      have eq := congrArg Prod.snd e
      change M-p.2=M-q.2 at eq
      have hb := bounds p hp; have hc := bounds q hq
      have first := congrArg Prod.fst e
      change p.1=q.1 at first
      exact Prod.ext first (by omega)
    have count := card_le_card (image_subset_iff.mpr target)
    rw [card_image_of_injOn inj] at count
    have r : (#I:ℚ)≤#(endpointPairs272 z (M-z) (M-k)) := by exact_mod_cast count
    have e := latticeClip272 z (M-z) (M-k)
    rw [Nat.cast_sub zM,Nat.cast_sub kn] at e
    have h := capFromTotal272 (x:=(z:ℚ)) (y:=(M:ℚ)-z) (k:=(k:ℚ)) (M:=(M:ℚ)) (Nat.cast_nonneg _)
      (sub_nonneg.mpr (by exact_mod_cast zM)) (Nat.cast_nonneg _) (by exact_mod_cast kn) (by linarith)
    linarith only [r,e,h]
  · have nil : I=∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by have := bounds p hp; omega
    simp [nil,chainCap272,(by exact_mod_cast (show M≤ k by omega) : (M:ℚ)≤ k)]
    positivity

end OpenProofs.Lib.Erdos272ChainCap

end

section

/- Reflection of an entire admissible intersection family in its ambient interval. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Reflection

namespace OpenProofs.Lib.Erdos272FamilyReflection

def reflectFamily272 (N : Nat) (F : Finset (Finset Nat)) := F.image (mirrorSet272 (N+1))

theorem reflectAdmissible272 {N : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F) :
    IsArithInterSet N (reflectFamily272 N F) ∧ #(reflectFamily272 N F)=#F := by
  let M := N+1
  have lim {S} (h : S∈F) (x) (hs : x∈S) : x≤ M := by
    have := (mem_Icc.mp (mem_powerset.mp (hf.1 h) hs)).2
    dsimp [M]; omega
  have inj : Set.InjOn (mirrorSet272 M) (↑F) := by
    intro S hS T hT e
    simpa only [mirrorInvolution272 (lim hS),mirrorInvolution272 (lim hT)] using congrArg (mirrorSet272 M) e
  refine ⟨⟨?_,?_⟩,card_image_of_injOn inj⟩
  · intro S hS
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hS
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_Icc.mp (mem_powerset.mp (hf.1 hP) hy)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro S hS T hT ne
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hS
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hT
    have pNe : P≠Q := fun e => ne (congrArg (mirrorSet272 _) e)
    have eq : mirrorSet272 M P∩mirrorSet272 M Q=mirrorSet272 M (P∩Q) := by
      ext z
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_inter.mp h).1
        obtain ⟨y,hy,ee⟩ := mem_image.mp (mem_inter.mp h).2
        have := lim hP x hx; have := lim hQ y hy
        have xy : x=y := by change M-y=M-x at ee; omega
        exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,xy ▸ hy⟩,rfl⟩
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨mem_image.mpr ⟨x,(mem_inter.mp hx).1,rfl⟩,mem_image.mpr ⟨x,(mem_inter.mp hx).2,rfl⟩⟩
    change ∃ l>0,(↑(mirrorSet272 M P∩mirrorSet272 M Q):Set Nat).IsAPOfLength l
    rw [eq]
    exact mirrorProgression272 (fun x hx => lim hP x (mem_inter.mp hx).1) (hf.2 hP hQ pNe)

end OpenProofs.Lib.Erdos272FamilyReflection

end

section

/- A common point for intersecting grids of a fixed positive step, and the
    sharp bound for the number of intervals through a point on a finite chain. -/

open Finset OpenProofs.Lib.Erdos272Grid OpenProofs.Lib.Erdos272WorldB

namespace OpenProofs.Lib.Erdos272APCount

theorem fixedStepHelly272 {ι : Type*} (I : Finset ι) (a k : ι → Nat) {d : Nat}
    (hn : I.Nonempty) (hd : 0< d) (hk : ∀ i∈I, 0< k i)
    (meet : ∀ i∈I, ∀ j∈I, i≠j → ∃ x, x∈natGrid272 (a i) d (k i) ∧ x∈natGrid272 (a j) d (k j)) :
    ∃ p, ∀ i∈I, p∈natGrid272 (a i) d (k i) := by
  classical
  obtain ⟨j,hj,hmax⟩ := I.exists_max_image a hn
  refine ⟨a j,fun i hi => ?_⟩
  by_cases h : i=j
  · subst i
    exact mem_image.mpr ⟨0,mem_range.mpr (hk j hj),by simp⟩
  obtain ⟨x,hx,hy⟩ := meet i hi j hj h
  exact laterStartInGrid272 hd (hmax i hi) hx hy

theorem chainIntervalCount272 (I : Finset (ℕ×ℕ)) (m : ℕ)
    (bounds : ∀ t ∈ I, 1 ≤ t.1 ∧ t.2 ≤ m)
    (meet : ∀ s ∈ I, ∀ t ∈ I, s.1 ≤ t.2) : 4*#I ≤ (m+1)^2 := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨s,hs,hmax⟩ := I.exists_max_image Prod.fst hn
  let p := s.1
  have hp : 1≤ p := (bounds _ hs).1
  have hpm : p ≤ m := (meet _ hs _ hs).trans (bounds _ hs).2
  have sub : I ⊆ (Icc 1 p) ×ˢ (Icc p m) := by
    intro t ht
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(bounds _ ht).1,hmax _ ht⟩,
      mem_Icc.mpr ⟨meet _ hs _ ht,(bounds _ ht).2⟩⟩
  have hc := card_le_card sub
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hcast : (I.card:ℤ) ≤ (↑(p*(m+1-p)) : ℤ) := by exact_mod_cast hc
  rw [Nat.cast_mul, Nat.cast_sub (by omega : p ≤ m+1), Nat.cast_add_one] at hcast
  have h' : 4*(I.card:ℤ) ≤ ((m:ℤ)+1)^2 := by nlinarith [sq_nonneg ((m:ℤ)+1-2*p)]
  exact_mod_cast h'

end OpenProofs.Lib.Erdos272APCount

end

section

/- Deleting the exceptional point of a unique bad pair leaves a single progression. -/

open Finset OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid OpenProofs.Lib.Erdos272Witness

namespace OpenProofs.Lib.Erdos272GapCore

theorem coreProgressions272 {S : Finset Nat} {c u w : Nat} (cu : c≠u)
    (near : ∀ x∈S, x≠c → Nat.dist c u ≤ Nat.dist c x)
    (missing : ¬arithHull272 {c,u,w} ⟨c,by simp⟩ ⊆ S)
    (others : ∀ x∈S, x≠w → arithHull272 {c,u,x} ⟨c,by simp⟩ ⊆ S) :
    ∀ x∈S.erase w, ∃ (P : Finset Nat) (l : ℕ∞) (a : Nat),
      (P : Set Nat).IsAPOfLengthWith l a (Nat.dist c u) ∧ P⊆S.erase w ∧ c∈P ∧ x∈P := by
  intro x hx
  obtain ⟨xw,xs⟩ := mem_erase.mp hx
  let T : Finset Nat := {c,u,x}
  have ht : T.Nonempty := ⟨c,by simp [T]⟩
  have small : ({c,u} : Finset Nat)⊆T := by simp [T,insert_subset_iff,singleton_subset_iff]
  have t₂ : 2≤#T := by simpa [cu] using card_le_card small
  let P := arithHull272 T ht
  have pS : P⊆S := others x xs xw
  have cp : c∈P := subsetHull272 T ht (by simp [T])
  have up : u∈P := subsetHull272 T ht (by simp [T])
  have xp : x∈P := subsetHull272 T ht (by simp [T])
  obtain ⟨l,_,a,e,hap⟩ := hullIsAP272 ht t₂
  have eq := nearestStep272 cu near pS cp up hap
  have no : w∉P := by
    intro wp
    have incl : ({c,u,w}:Finset Nat)⊆P := insert_subset_iff.mpr ⟨cp,insert_subset_iff.mpr ⟨up,singleton_subset_iff.mpr wp⟩⟩
    exact missing fun _ h => pS (hullInProgression272 _ ⟨a,e,hap⟩ (show (_ : Set Nat) ⊆ ↑P from incl) h)
  exact ⟨P,l,a,eq ▸ hap,fun y hy => mem_erase.mpr ⟨fun eq => no (eq ▸ hy),pS hy⟩,cp,xp⟩

theorem deletedCoreAP272 {S : Finset Nat} {c u w : Nat} (hc : c∈S) (cu : c≠u) (cw : c≠w)
    (near : ∀ x∈S, x≠c → Nat.dist c u ≤ Nat.dist c x)
    (missing : ¬arithHull272 {c,u,w} ⟨c,by simp⟩ ⊆ S)
    (others : ∀ x∈S, x≠w → arithHull272 {c,u,x} ⟨c,by simp⟩ ⊆ S) :
    ∃ l>0, ((S.erase w):Set Nat).IsAPOfLength l := by
  have pos : 0< Nat.dist c u := Nat.pos_of_ne_zero (fun h => cu (Nat.eq_of_dist_eq_zero h))
  exact commonStepForcesAP272 (mem_erase.mpr ⟨cw,hc⟩) pos (coreProgressions272 cu near missing others)

theorem noOtherNearest272 {S : Finset Nat} {c u w v : Nat} (hc : c∈S) (cu : c≠u) (cv : c≠v)
    (near : ∀ x∈S, x≠c → Nat.dist c u ≤ Nat.dist c x)
    (equal : Nat.dist c v = Nat.dist c u)
    (missing : ¬arithHull272 {c,u,w} ⟨c,by simp⟩ ⊆ S)
    (others : ∀ x∈S, x≠w → arithHull272 {c,u,x} ⟨c,by simp⟩ ⊆ S)
    (good : arithHull272 {c,v,w} ⟨c,by simp⟩ ⊆ S)
    (bad : ¬∃ l>0,(S : Set Nat).IsAPOfLength l) : False := by
  let T : Finset Nat := {c,v,w}
  have ht : T.Nonempty := ⟨c,by simp [T]⟩
  have sub : ({c,v}:Finset Nat)⊆T := by simp [T,insert_subset_iff,singleton_subset_iff]
  have h₂ : 2≤#T := by simpa [cv] using card_le_card sub
  obtain ⟨l,_,a,e,hap⟩ := hullIsAP272 ht h₂
  have cp := subsetHull272 T ht (show c∈T by simp [T])
  have vp := subsetHull272 T ht (show v∈T by simp [T])
  have wp := subsetHull272 T ht (show w∈T by simp [T])
  have eq := (nearestStep272 cv (fun x hx hne => equal ▸ near x hx hne) good cp vp hap).trans equal
  have pos : 0< Nat.dist c u := Nat.pos_of_ne_zero (fun h => cu (Nat.eq_of_dist_eq_zero h))
  apply bad (commonStepForcesAP272 hc pos ?_)
  intro x xs
  by_cases ex : x=w
  · rw [ex]
    exact ⟨_,l,a,eq ▸ hap,good,cp,wp⟩
  obtain ⟨P,k,b,hp,inc,pc,px⟩ := coreProgressions272 cu near missing others x (mem_erase.mpr ⟨ex,xs⟩)
  exact ⟨P,k,b,hp,inc.trans (erase_subset ..),pc,px⟩

end OpenProofs.Lib.Erdos272GapCore

end

section

/- Counting ordered pairs of distinct vertices without the diagonal degree term. -/

open Finset OpenProofs.Lib.Erdos272Incidence

namespace OpenProofs.Lib.Erdos272DistinctPairs

theorem totalDegree272 {U : Finset Nat} {C : Finset (Finset Nat)} (sub : ∀ S∈C, S⊆U) :
    (∑ S∈C,#S) = ∑ x∈U,#(through272 C x) := by
  have row (S) (hs : S∈C) : #S = #({x∈U|x∈S}) := by
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨sub S hs h,h⟩,And.right⟩
  rw [sum_congr rfl row]
  simp only [through272,card_filter]
  exact sum_comm

theorem orderedCensus272 {U : Finset Nat} {C : Finset (Finset Nat)} (sub : ∀ S∈C, S⊆U) :
    (∑ S∈C,#S*(#S-1)) = ∑ x∈U,∑ y∈U.erase x,#(jointly272 C x y) := by
  have split (n : Nat) : n^2=n+n*(n-1) := by cases n <;> simp [pow_two,Nat.mul_add,Nat.add_comm]
  have moment := secondMoment272 sub
  have row (x : Nat) (hx : x∈U) : (∑ y∈U,#(jointly272 C x y)) =
      #(through272 C x)+(∑ y∈U.erase x,#(jointly272 C x y)) := by
    rw [← add_sum_erase _ _ hx]
    simp [jointly272,through272]
  simp_rw [split] at moment
  rw [sum_congr rfl row, sum_add_distrib,sum_add_distrib,totalDegree272 sub] at moment
  omega

theorem orderedBudget272 {U : Finset Nat} {C : Finset (Finset Nat)} (L : Nat)
    (sub : ∀ S∈C, S⊆U) (co : ∀ x∈U, ∀ y∈U, x≠y → #(jointly272 C x y) ≤ L) :
    (∑ S∈C,#S*(#S-1)) ≤ #U*(#U-1)*L := by
  rw [orderedCensus272 sub]
  calc
    _ ≤ ∑ x∈U,∑ _y∈U.erase x,L := sum_le_sum fun x hx => sum_le_sum fun y hy =>
      co x hx y (mem_of_mem_erase hy) (Ne.symm (ne_of_mem_erase hy))
    _ = ∑ _x∈U,(#U-1)*L := sum_congr rfl fun x hx => by simp [card_erase_of_mem hx]
    _ = _ := by simp [Nat.mul_assoc]

end OpenProofs.Lib.Erdos272DistinctPairs

end

section

/- Straddling endpoints in one step class and the pairs covered by those progressions. -/

open Finset OpenProofs.Lib.Erdos272SmallSieve OpenProofs.Lib.Erdos272Sieve
open OpenProofs.Lib.Erdos272SieveCounts OpenProofs.Lib.Erdos272SameSide

namespace OpenProofs.Lib.Erdos272StepPairs

noncomputable def coveredCross272 (a b : Nat) (R : Finset (Nat×Nat)) : Finset (Nat×Nat) := by
  classical
  exact (coprimeBox272 a b).filter fun p => ∃ t∈R, p.1≤ t.1 ∧ p.2≤ t.2

theorem endpointSurplus272 (a b : Nat) {R : Finset (Nat×Nat)}
    (bound : R⊆range (a+1) ×ˢ range (b+1)) :
    #R ≤ #(coveredCross272 a b R)+#(badBox272 a b)+(a+b+2) := by
  classical
  let E := ({0}×ˢrange (b+1))∪(range (a+1)×ˢ{0})
  have incl : R⊆(coveredCross272 a b R ∪ badBox272 a b) ∪ E := by
    intro p h
    obtain ⟨hi,hj⟩ := mem_product.mp (bound h)
    by_cases iz : p.1=0
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr iz,hj⟩))
    by_cases jz : p.2=0
    · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨hi,mem_singleton.mpr jz⟩))
    have hb : p∈sieveBox272 a b := mem_product.mpr
      ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero iz,Nat.lt_succ_iff.mp (mem_range.mp hi)⟩,
       mem_Ioc.mpr ⟨Nat.pos_of_ne_zero jz,Nat.lt_succ_iff.mp (mem_range.mp hj)⟩⟩
    by_cases cop : p.1.Coprime p.2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb,cop⟩,p,h,le_rfl,le_rfl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hb,cop⟩))
  have hi := (card_le_card incl).trans (card_union_le ..)
  have h₁ := card_union_le (coveredCross272 a b R) (badBox272 a b)
  have h₂ : #E≤ a+b+2 := by
    have hh := card_union_le (({0}:Finset Nat)×ˢrange (b+1)) (range (a+1)×ˢ({0}:Finset Nat))
    simp only [card_product,card_singleton,card_range,one_mul,mul_one] at hh
    dsimp [E]
    omega
  omega

theorem crossedSieve272 (a b : Nat) (R : Finset (Nat×Nat)) :
    (#(coveredCross272 a b R):ℚ) ≤ (768/1225:ℚ)*a*b + 16*((a:ℚ)+b) := by
  classical
  have h₁ : #(coveredCross272 a b R) ≤ #(coprimeBox272 a b) := card_le_card (filter_subset ..)
  have h₂ : #(coprimeBox272 a b) ≤ siftCount272 a b := by
    simp only [coprimeBox272,card_filter,siftCount272]
    apply sum_le_sum
    intro p _
    by_cases h : p.1.Coprime p.2
    · rw [if_pos h]
      simp [siftBit272,show p.1.gcd p.2=1 from h]
    · rw [if_neg h]; exact Nat.zero_le _
  have h₃ : (#(coveredCross272 a b R):ℚ) ≤ siftCount272 a b := by exact_mod_cast h₁.trans h₂
  linarith only [h₃,(abs_le.mp (smallSieveError272 a b)).2]

end OpenProofs.Lib.Erdos272StepPairs

end

section

/- The chain cap as a clipped square and its change under rescaling. -/

open OpenProofs.Lib.Erdos272ChainCap OpenProofs.Lib.Erdos272Area

namespace OpenProofs.Lib.Erdos272CapAlgebra

theorem capSquare272 {k M : ℚ} (h₀ : 0≤ k) (hM : 0≤ M) :
    chainCap272 k M=clippedArea272 (M/2) (M/2) (max 0 (M-k)) := by
  unfold chainCap272 clippedArea272 innerArea272
  split_ifs with one two
  · rw [max_eq_left (by linarith : M-k≤0),min_eq_right (by linarith)]
    norm_num
  · rw [max_eq_right (by linarith : 0≤ M-k),min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith : 0≤ M-k),min_eq_left (by linarith),max_eq_right (by linarith)]
    ring

theorem chainMono272 {k l M W : ℚ} (h₀ : 0≤ l) (hM : 0≤ M) (h : l≤ k) (w : M≤ W) :
    chainCap272 k M≤ chainCap272 l W := by
  rw [capSquare272 (h₀.trans h) hM,capSquare272 h₀ (hM.trans w)]
  exact clippedAreaMono272 (by linarith) (by linarith) (le_max_left ..) (by linarith)
    (by linarith) (max_le_max_left _ (by linarith))

theorem capScale272 (k M : ℚ) {n : ℚ} (hn : 0< n) :
    chainCap272 (k*n) (M*n)=chainCap272 k M*n^2 := by
  unfold chainCap272
  simp only [←mul_assoc 2 k n,mul_le_mul_iff_left₀ hn]
  split_ifs <;> ring

theorem capPositive272 {k M : ℚ} (hk : 0≤ k) (hM : 0≤ M) : 0≤ chainCap272 k M := by
  rw [capSquare272 hk hM]
  exact clippedAreaNonneg272 (by linarith) (by linarith) (le_max_left ..)

end OpenProofs.Lib.Erdos272CapAlgebra

end

section

/- A subtree is specified by its cuts, its lifts, and the score test at each leaf. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272CertTrees

namespace OpenProofs.Lib.Erdos272CertData

theorem allBranches272 (br : Nat) (hb : br < 6) : Covered272 br (rootBox272 br) := by
  have h : br = 0 ∨ br = 1 ∨ br = 2 ∨ br = 3 ∨ br = 4 ∨ br = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootChecked272_0
  · exact rootChecked272_1
  · exact rootChecked272_2
  · exact rootChecked272_3
  · exact rootChecked272_4
  · exact rootChecked272_5

end OpenProofs.Lib.Erdos272CertData

end

section

/- The global progression census with the exact leading coefficient. -/

open Finset OpenProofs.Lib.Erdos272APCount OpenProofs.Lib.Erdos272Progressions
open OpenProofs.Lib.Erdos272Series OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid

namespace OpenProofs.Lib.Erdos272APSharp

theorem sharpProgressionCount272 {N : Nat} {C : Finset (Finset Nat)}
    (sub : ∀ S∈C, S⊆Icc 1 N) (meet : ∀ S∈C, ∀ T∈C, ∃ x, x∈S ∧ x∈T)
    (big : ∀ S∈C, 2≤#S) (aps : ∀ S∈C, ∃ l>0,(S : Set Nat).IsAPOfLength l) :
    (#C:ℚ) ≤ (17841899491456177/43353900793082880:ℚ)*N^2 + 2*N*((N.sqrt:ℚ)+1)+N := by
  classical
  have ne (S) (hs : S∈C) : S.Nonempty := by have := big S hs; apply card_pos.mp; omega
  have grid (S) (hs : S∈C) : S = natGrid272 (start272 S) (stride272 S)
      ((endPoint272 S - start272 S) / stride272 S + 1) := by
    simp only [start272,endPoint272,stride272,dif_pos (ne S hs),← hullGrid272 _ (big S hs)]
    exact Subset.antisymm (subsetHull272 ..) ((setIsAPIffHull272 _ (big S hs)).mp (aps S hs))
  have bounds (S) (hs : S∈C) {x : Nat} (hx : x∈S) : start272 S≤ x ∧ x≤ endPoint272 S ∧ endPoint272 S≤ N := by
    simp only [start272,endPoint272,dif_pos (ne S hs)]
    exact ⟨S.min'_le _ hx,S.le_max' _ hx,(mem_Icc.mp (sub _ hs (S.max'_mem _))).2⟩
  have residue (S) (hs : S∈C) {x : Nat} (hx : x∈S) : start272 S ≡ x [MOD stride272 S] := by
    simp only [start272,stride272,dif_pos (ne S hs)]
    exact (Nat.modEq_iff_dvd' (S.min'_le _ hx)).mpr (gcd_dvd hx)
  have last (S) (hs : S∈C) : endPoint272 S∈S := by simpa only [endPoint272,dif_pos (ne S hs)] using S.max'_mem (ne S hs)
  have step (S) (hs : S∈C) : stride272 S∈Icc 1 N := by
    have hp : 0< stride272 S := by simpa [stride272,ne S hs] using positiveHullStep272 (ne S hs) (big S hs)
    have hc := congrArg Finset.card (grid S hs)
    rw [gridCard272 hp] at hc
    have hsize := big S hs
    have q : 1≤(endPoint272 S-start272 S)/stride272 S := by omega
    have he := (Nat.le_div_iff_mul_le hp).mp q
    rw [one_mul] at he
    have := bounds _ hs (last _ hs)
    exact mem_Icc.mpr ⟨hp,by omega⟩
  have slice (d : Nat) (hd : d∈Icc 1 N) :
      (↑(#(C.filter fun S => stride272 S=d)):ℚ) ≤ ((N:ℚ)/d+2)^2/4 := by
    let F := C.filter fun S => stride272 S=d
    let code (S : Finset Nat) := (start272 S/d+1,endPoint272 S/d+1)
    let I := F.image code
    have spec (q) (hq : q∈I) : ∃ S∈C, stride272 S=d ∧ code S=q := by
      obtain ⟨S,hs,e⟩ := mem_image.mp hq
      exact ⟨S,(mem_filter.mp hs).1,(mem_filter.mp hs).2,e⟩
    have inj : Set.InjOn code (↑F) := by
      intro S hs T ht he
      obtain ⟨sC,sd⟩ := mem_filter.mp (show S∈F from hs)
      obtain ⟨tC,td⟩ := mem_filter.mp (show T∈F from ht)
      obtain ⟨x,hsx,htx⟩ := meet _ sC _ tC
      have rS := residue _ sC hsx
      have rT := residue _ tC htx
      have lS := residue _ sC (last _ sC)
      have lT := residue _ tC (last _ tC)
      rw [sd] at rS lS
      rw [td] at rT lT
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      have reco {i j : Nat} (hq : i/d+1=j/d+1) (hr : i≡j [MOD d]) : i=j := by
        have h : i/d=j/d := by omega
        have s := Nat.mod_add_div i d
        rw [h,show i%d=j%d from hr,Nat.mod_add_div] at s
        exact s.symm
      have a := reco (i:=start272 S) (j:=start272 T) h₁ (rS.trans rT.symm)
      have b := reco (i:=endPoint272 S) (j:=endPoint272 T) h₂ (lS.symm.trans ((rS.trans rT.symm).trans lT))
      exact (grid _ sC).trans (by rw [a,b,sd,← td,← grid _ tC])
    have hI := chainIntervalCount272 I (N/d+1) (by
      intro q hq
      obtain ⟨S,hs,_,rfl⟩ := spec q hq
      exact ⟨Nat.zero_lt_succ _,Nat.succ_le_succ (Nat.div_le_div_right (bounds _ hs (last _ hs)).2.2)⟩) (by
      intro q hq r hr
      obtain ⟨S,hs,_,rfl⟩ := spec q hq
      obtain ⟨T,ht,_,rfl⟩ := spec r hr
      obtain ⟨x,xS,xT⟩ := meet _ hs _ ht
      exact Nat.succ_le_succ (Nat.div_le_div_right ((bounds _ hs xS).1.trans (bounds _ ht xT).2.1)))
    rw [show #I=#F from card_image_of_injOn inj] at hI
    have hh : (4:ℚ)*#F ≤ ((↑(N/d):ℚ)+2)^2 := by exact_mod_cast hI
    have hl : (↑(N/d):ℚ) ≤ (N:ℚ)/d := Nat.cast_div_le
    have hsq := pow_le_pow_left₀ (by positivity : 0≤(↑(N/d):ℚ)+2) (show (↑(N/d):ℚ)+2 ≤ (N:ℚ)/d+2 by linarith) 2
    change (#F:ℚ) ≤ _
    linarith
  have count := card_eq_sum_card_fiberwise (f:=stride272) (t:=Icc 1 N) (s:=C) (fun S hs => step S hs)
  rw [count,Nat.cast_sum]
  apply (sum_le_sum slice).trans
  rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
  simpa [add_comm] using stepSum272 N

end OpenProofs.Lib.Erdos272APSharp

end

section

/- Summing boundary errors for every step in a translated rectangle. -/

open Finset OpenProofs.Lib.Erdos272Series OpenProofs.Lib.Erdos272Progressions

namespace OpenProofs.Lib.Erdos272ShiftError

def rowError272 (N d : Nat) : ℚ :=
  (144/1000000000:ℚ)*((N:ℚ)/d)^2+200000000000*((N:ℚ)/d)+100

theorem rowErrorBound272 {N d a b : Nat} (hd : 0< d) (aa : a*d≤ N) (bb : b*d≤ N) :
    100*((a:ℚ)+b+1)+a*(144*(a.sqrt+1):ℚ)≤ rowError272 N d := by
  have hp : (0:ℚ)< d := by exact_mod_cast hd
  have bound (x : Nat) (h : x*d≤ N) : (x:ℚ)≤(N:ℚ)/d := (le_div_iff₀ hp).mpr (by exact_mod_cast h)
  have rt : 1000000000*a.sqrt≤ a+1000000000^2 := by
    by_cases big : 1000000000≤ a.sqrt
    · have u := (Nat.mul_le_mul_right a.sqrt big).trans (by simpa [pow_two] using Nat.sqrt_le' a)
      omega
    · have u := Nat.mul_le_mul_left 1000000000 (show a.sqrt≤1000000000 by omega)
      omega
  have r : (1000000000:ℚ)*a.sqrt≤ a+1000000000^2 := by exact_mod_cast rt
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℚ) a) (bound a aa) 2
  have term := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℚ) a)
  unfold rowError272
  nlinarith only [term,sq,bound a aa,bound b bb,Nat.cast_nonneg (α:=ℚ) a,Nat.cast_nonneg (α:=ℚ) b,
    div_nonneg (Nat.cast_nonneg (α:=ℚ) N) hp.le]

theorem allRowErrors272 {N : Nat} (hn : 10^124≤ N) :
    (∑ d∈Icc 1 N,rowError272 N d)≤(N:ℚ)^2/1000000 := by
  rw [←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  have expand (i : Nat) : rowError272 N (1+i) = ((144/1000000000:ℚ)*(N:ℚ)^2)*(1/((i:ℚ)+1)^2)+
      (200000000000*(N:ℚ))*(1/((i:ℚ)+1))+100 := by
    unfold rowError272
    push_cast
    rw [add_comm (1:ℚ)]
    field_simp [show (i:ℚ)+1≠0 by positivity]
  simp only [Nat.add_sub_cancel,expand,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
  have x := mul_le_mul_of_nonneg_left (sumRecipSquares272 N) (show (0:ℚ)≤(144/1000000000:ℚ)*(N:ℚ)^2 by positivity)
  have y := mul_le_mul_of_nonneg_left (harmonicRoot272 N) (show (0:ℚ)≤200000000000*(N:ℚ) by positivity)
  have big : 10^32≤ N.sqrt := Nat.le_sqrt'.mpr (by norm_num at hn ⊢; omega)
  have root := (Nat.mul_le_mul_right N.sqrt big).trans (by simpa [pow_two] using Nat.sqrt_le' N)
  have rt : (10^32:ℚ)*N.sqrt≤ N := by exact_mod_cast root
  have lg : (10^32:ℚ)≤ N := by exact_mod_cast (show 10^32≤ N by omega)
  have r := mul_le_mul_of_nonneg_right rt (Nat.cast_nonneg (α:=ℚ) N)
  have l := mul_le_mul_of_nonneg_right lg (Nat.cast_nonneg (α:=ℚ) N)
  linarith only [x,y,r,l,sq_nonneg (N:ℚ)]

end OpenProofs.Lib.Erdos272ShiftError

end

section

/- Shape of the good core when the closest point is on the right. -/

open Finset OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid
open OpenProofs.Lib.Erdos272Witness OpenProofs.Lib.Erdos272GapCore

namespace OpenProofs.Lib.Erdos272OrientedCore

def fitsTriple272 (S : Finset Nat) (c u w : Nat) :=
  arithHull272 {c,u,w} ⟨c,by simp⟩ ⊆ S

theorem rightCore272 {S : Finset Nat} {c d w : Nat} (hd : 0< d) (hw : w∈S) (hc : c∈S)
    (cw : c≠w) (size : 4≤#S) (near : ∀ x∈S, x≠c → d≤ Nat.dist c x)
    (bad : ¬ ∃ l>0,(S:Set Nat).IsAPOfLength l)
    (missing : ¬fitsTriple272 S c (c+d) w)
    (other : ∀ x∈S, x≠w → fitsTriple272 S c (c+d) x)
    (both : ∀ x∈S, x≠c+d → fitsTriple272 S c x w) :
    ∃ b, 2≤ b ∧ S.erase w=natGrid272 c d (b+1) := by
  have dist : Nat.dist c (c+d)=d := by simp [Nat.dist]
  have ne : c≠c+d := by omega
  have nearest : ∀ x∈S, x≠c → Nat.dist c (c+d)≤ Nat.dist c x := by simpa only [dist] using near
  have seg := coreProgressions272 ne nearest missing other
  rw [dist] at seg
  have right (x) (hx : x∈S.erase w) : c≤ x := by
    by_contra! h
    obtain ⟨P,l,a,ap,inc,cp,xp⟩ := seg x hx
    have dv := stepDividesDiff272 ap xp cp
    have le := Nat.le_of_dvd (by omega : 0< c-x) dv
    have dv' : d∣(c-d)-x := by
      rw [show c-d-x=c-x-d by omega]
      exact Nat.dvd_sub dv dvd_rfl
    have vs := (mem_erase.mp (inc (intermediatePoint272 ap xp cp (by omega) (by omega) dv'))).2
    have ev : Nat.dist c (c-d) = Nat.dist c (c+d) := by simp [Nat.dist]; omega
    exact noOtherNearest272 hc ne (by omega) nearest ev missing other (both _ vs (by omega)) bad
  let C := S.erase w
  have cn : C.Nonempty := ⟨c,mem_erase.mpr ⟨cw,hc⟩⟩
  let m := C.max' cn
  have hm : m∈C := C.max'_mem cn
  obtain ⟨P,l,a,ap,inc,cp,mp⟩ := seg m hm
  let b := (m-c)/d
  have eq : C=natGrid272 c d (b+1) := by
    ext x
    constructor
    · intro hx
      obtain ⟨Q,k,v,hq,_,cq,xq⟩ := seg x hx
      obtain ⟨i,hi⟩ := stepDividesDiff272 hq cq xq
      have hcx := right x hx
      have hxm := C.le_max' _ hx
      refine mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr ?_)),?_⟩
      · rw [Nat.mul_comm]; omega
      · rw [Nat.mul_comm]; omega
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have le := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ (mem_range.mp hi))
      have cm := right m hm
      exact inc (intermediatePoint272 ap cp mp (by omega) (by omega) (by simp))
  have cc : #C=#S-1 := card_erase_of_mem hw
  rw [eq,gridCard272 hd] at cc
  exact ⟨b,by omega,eq⟩

end OpenProofs.Lib.Erdos272OrientedCore

end

section

/- Separating the covered and unused two-element sets by their side and gcd. -/

open Finset OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272PairCoordinates

namespace OpenProofs.Lib.Erdos272Occupied

noncomputable def occupied272 (N c : Nat) (P : Finset (Finset Nat)) : Finset (Finset Nat) := by
  classical
  exact (((Icc 1 N).erase c).powersetCard 2).filter fun q => ∃ S∈P, c∈S ∧ progressionMember272 S ∧ q⊆S

theorem usedAndFree272 (N c : Nat) (P : Finset (Finset Nat)) :
    #(occupied272 N c P)+#(availablePairs272 N c P) = (#((Icc 1 N).erase c)).choose 2 := by
  classical
  let U := ((Icc 1 N).erase c).powersetCard 2
  let seen (q : Finset Nat) := ∃ S∈P, c∈S ∧ progressionMember272 S ∧ q⊆S
  have he : availablePairs272 N c P = U.filter fun q => ¬seen q := by
    ext q
    simp [availablePairs272,U,seen]
  rw [he,← card_powersetCard]
  exact card_filter_add_card_filter_not _

def twoSet272 (p : Nat×Nat) : Finset Nat := {p.1,p.2}

def endpoints272 (q : Finset Nat) : Nat×Nat := if h : q.Nonempty then (q.min' h,q.max' h) else (0,0)

theorem recoverEndpoints272 {x y : Nat} (h : x < y) : endpoints272 (twoSet272 (x,y))=(x,y) := by
  let q := twoSet272 (x,y)
  have hx : x∈q := by simp [q,twoSet272]
  have hy : y∈q := by simp [q,twoSet272]
  have ne : q.Nonempty := ⟨x,hx⟩
  have least : x ≤ q.min' ne := by
    have hh := q.min'_mem ne
    have either : q.min' ne=x ∨ q.min' ne=y := by simpa [q,twoSet272] using hh
    omega
  have greatest : q.max' ne ≤ y := by
    have hh := q.max'_mem ne
    have either : q.max' ne=x ∨ q.max' ne=y := by simpa [q,twoSet272] using hh
    omega
  change endpoints272 q=(x,y)
  simp only [endpoints272,dif_pos ne]
  exact Prod.ext (le_antisymm (q.min'_le _ hx) least) (le_antisymm greatest (q.le_max' _ hy))

def pairStep272 (c : Nat) (q : Finset Nat) := (decodeOffsets272 c (endpoints272 q)).2.1

theorem encodedKey272 {c side d i j : Nat} (hs : side < 3) (hd : 0 < d) (hi : 0 < i) (hj : 0 < j)
    (cop : i.Coprime j) (left : side=0 → j*d ≤ c) (cross : side=2 → i*d ≤ c) (same : side≠2 → i < j) :
    decodeOffsets272 c (endpoints272 (twoSet272 (encodeOffsets272 c side d i j)))=(side,d,i,j) := by
  obtain ⟨decode,sorted⟩ := pairCoordinates272 hs hd hi hj cop left cross same
  rw [show endpoints272 (twoSet272 (encodeOffsets272 c side d i j))=encodeOffsets272 c side d i j from
    recoverEndpoints272 sorted]
  exact decode

end OpenProofs.Lib.Erdos272Occupied

end

section

/- The endpoints, span and common residue of actual finite progressions. -/

open Finset OpenProofs.Lib.Erdos272Grid OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272Hull
open OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272StepGeometry

theorem apFormat272 {S : Finset Nat} (big : 2≤#S) (ap : progressionMember272 S) :
    0< stride272 S ∧ S=natGrid272 (start272 S) (stride272 S) #S ∧
    endPoint272 S=start272 S+(#S-1)*stride272 S := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  have hp : 0< stride272 S := by simpa [stride272,ne] using positiveHullStep272 ne big
  have grid : S=natGrid272 (start272 S) (stride272 S) ((endPoint272 S-start272 S)/stride272 S+1) := by
    simp only [start272,endPoint272,stride272,dif_pos ne,←hullGrid272 ne big]
    exact Subset.antisymm (subsetHull272 ..) ((setIsAPIffHull272 ne big).mp ap)
  have n := congrArg Finset.card grid
  rw [gridCard272 hp] at n
  rw [←n] at grid
  have inc (x) (hx : x∈S) : x≤ endPoint272 S := by simpa [endPoint272,ne] using S.le_max' x hx
  have last : endPoint272 S∈S := by simpa [endPoint272,ne] using S.max'_mem ne
  have h₁ : start272 S+(#S-1)*stride272 S∈S := by
    apply (show natGrid272 (start272 S) (stride272 S) #S⊆S from grid.ge)
    exact mem_image.mpr ⟨#S-1,mem_range.mpr (by omega),rfl⟩
  obtain ⟨i,hi,eq⟩ := mem_image.mp (grid ▸ last : endPoint272 S∈natGrid272 (start272 S) (stride272 S) #S)
  have im := Nat.mul_le_mul_right (stride272 S) (show i≤#S-1 by have := mem_range.mp hi; omega)
  exact ⟨hp,grid,le_antisymm (by omega) (inc _ h₁)⟩

theorem apPoint272 {S : Finset Nat} {x : Nat} (big : 2≤#S) (ap : progressionMember272 S) :
    x∈S ↔ start272 S≤ x ∧ x≤ endPoint272 S ∧ start272 S≡x [MOD stride272 S] := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨hd,grid,last⟩ := apFormat272 big ap
  constructor
  · intro hx
    have r : start272 S≡x [MOD stride272 S] := by
      simp only [start272,stride272,dif_pos ne]
      exact (Nat.modEq_iff_dvd' (S.min'_le _ hx)).mpr (gcd_dvd hx)
    exact ⟨by simpa [start272,ne] using S.min'_le _ hx,by simpa [endPoint272,ne] using S.le_max' _ hx,r⟩
  · rintro ⟨lo,hi,r⟩
    obtain ⟨i,he⟩ := (Nat.modEq_iff_dvd' lo).mp r
    have eq : x=start272 S+i*stride272 S := by rw [Nat.mul_comm] at he; omega
    have ib : i*stride272 S≤(#S-1)*stride272 S := by omega
    have bound := Nat.le_of_mul_le_mul_right ib hd
    apply (show natGrid272 (start272 S) (stride272 S) #S⊆S from grid.ge)
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),eq.symm⟩

theorem sameResidue272 {S T : Finset Nat} (bS : 2≤#S) (bT : 2≤#T) (pS : progressionMember272 S)
    (pT : progressionMember272 T) (same : stride272 S=stride272 T) (meet : (S∩T).Nonempty) :
    start272 S≡start272 T [MOD stride272 S] := by
  obtain ⟨x,hx⟩ := meet
  have hs := ((apPoint272 bS pS).mp (mem_inter.mp hx).1).2.2
  have ht := ((apPoint272 bT pT).mp (mem_inter.mp hx).2).2.2
  rw [←same] at ht
  exact hs.trans ht.symm

theorem endpointsIn272 {S : Finset Nat} (ne : S.Nonempty) : start272 S∈S ∧ endPoint272 S∈S := by
  simp only [start272,endPoint272,dif_pos ne]
  exact ⟨S.min'_mem ne,S.max'_mem ne⟩

end OpenProofs.Lib.Erdos272StepGeometry

end

section

/- A vertex in many crooked sets forces a small off-center population. -/

open Finset OpenProofs.Lib.Erdos272Cross OpenProofs.Lib.Erdos272Incidence

namespace OpenProofs.Lib.Erdos272Heavy

theorem heavyOutsideDegree272 {U : Finset Nat} {C : Finset (Finset Nat)} {c : Nat}
    (hc : c∈U) (bigN : 500≤#U) (heavy : 9*#U^2≤1000*#(through272 C c))
    (meet : ∀ S∈C, ∀ T∈C, ∃ x∈U, x∈S ∧ x∈T)
    (co : ∀ x∈U, ∀ y∈U, x≠y → #(jointly272 C x y) ≤ 2*U.card) :
    ∀ b∈U, #(through272 (C \ through272 C c) b) ≤ 800*#U := by
  intro b hb
  have outer : through272 (C \ through272 C c) b = through272 C b \ through272 C c := by
    ext S
    simp [through272,and_assoc,and_comm]
  rw [outer]
  by_cases e : b=c
  · simp [e]
  have same : through272 C c ∩ through272 C b = jointly272 C c b := by
    ext S
    simp [through272,jointly272,and_assoc,and_left_comm,and_comm]
  have eq := card_sdiff_add_card_inter (through272 C c) (through272 C b)
  rw [same] at eq
  have joint := co c hc b hb (Ne.symm e)
  have enough : #U^2 ≤ 200*#(through272 C c \ through272 C b) := by
    have hn := Nat.mul_le_mul_right (#U) bigN
    nlinarith only [hn,eq,joint,heavy]
  have cross := crossStars272 2 meet co hb hc
  have h : #U^2*#(through272 C b \ through272 C c) ≤ #U^2*(800*#U) := by
    calc
      _ ≤ 200*#(through272 C c \ through272 C b)*#(through272 C b \ through272 C c) :=
        Nat.mul_le_mul_right _ enough
      _ = 200*(#(through272 C c \ through272 C b)*#(through272 C b \ through272 C c)) := by ring
      _ ≤ 200*(#U*(2*#U)^2) := Nat.mul_le_mul_left 200 cross
      _ = _ := by ring
  have hu : 0<#U := by omega
  exact Nat.le_of_mul_le_mul_left h (by rw [pow_two]; exact Nat.mul_pos hu hu)

theorem outsideDichotomy272 {U : Finset Nat} {C : Finset (Finset Nat)} {c : Nat}
    (K T : Nat) (sub : ∀ S∈C, S⊆U)
    (meet : ∀ S∈C, ∀ R∈C, ∃ x∈U, x∈S ∧ x∈R)
    (moment : (∑ S∈C,#S^2) ≤ 3*#U^3)
    (deg : ∀ x∈U, #(through272 (C \ through272 C c) x) ≤ K*#U) :
    #(C \ through272 C c) ≤ T*(K*#U) ∨
      #(C \ through272 C c)*T^2 ≤ 3*#U^3 := by
  let E := C \ through272 C c
  by_cases small : ∃ S∈E,#S≤ T
  · obtain ⟨S,hs,k⟩ := small
    have sC := (mem_sdiff.mp hs).1
    have hit := countHits272 S E fun R hr => by
      obtain ⟨x,_,hx,hx'⟩ := meet S sC R (mem_sdiff.mp hr).1
      exact ⟨x,hx,hx'⟩
    apply Or.inl
    apply hit.trans
    calc
      _ ≤ ∑ _x∈S, K*#U := sum_le_sum fun x hx => deg x (sub S sC hx)
      _ ≤ _ := by simp only [sum_const,Nat.nsmul_eq_mul]; exact Nat.mul_le_mul_right _ k
  · apply Or.inr
    have lower (S : Finset Nat) (hs : S∈E) : T≤#S := by
      by_contra! hh
      exact small ⟨S,hs,hh.le⟩
    calc
      #E*T^2 = ∑ _S∈E,T^2 := by simp
      _ ≤ ∑ S∈E,#S^2 := sum_le_sum fun S hs => Nat.pow_le_pow_left (lower S hs) 2
      _ ≤ ∑ S∈C,#S^2 := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := moment

end OpenProofs.Lib.Erdos272Heavy

end

section

/- A uniform weighted surplus for an arbitrary collection of centered progressions of one step. -/

open Finset OpenProofs.Lib.Erdos272SmallSieve OpenProofs.Lib.Erdos272Sieve
open OpenProofs.Lib.Erdos272SieveCounts OpenProofs.Lib.Erdos272SameSide
open OpenProofs.Lib.Erdos272StepPairs OpenProofs.Lib.Erdos272Killing

namespace OpenProofs.Lib.Erdos272Surplus

def weightTest272 (l r s : ℚ) : Prop :=
  let u := 2995/10000 - l*(3136/10000)
  let v := 2995/10000 - r*(3136/10000)
  let z := 4007/10000 + s*(6271/10000)
  0≤ l ∧ l≤1 ∧ 0≤ r ∧ r≤1 ∧ 0≤ s ∧ s≤1 ∧ 0≤ u ∧ 0≤ v ∧ z^2≤4*u*v

theorem rationalDet272 {u v z x y : ℚ} (hu : 0≤ u) (hv : 0≤ v) (h : z^2≤4*u*v) :
    z*x*y≤ u*x^2+v*y^2 := by
  have h₁ : (0:ℝ) ≤ (u:ℝ) := Rat.cast_nonneg.mpr hu
  have h₂ : (0:ℝ) ≤ (v:ℝ) := Rat.cast_nonneg.mpr hv
  have h₃ : (z:ℝ)^2 ≤ 4*(u:ℝ)*v := by exact_mod_cast h
  exact_mod_cast (surplusQuadratic272 (x:=(x:ℝ)) (y:=(y:ℝ)) h₁ h₂ h₃)

theorem stepSurplus272 (a b : Nat) {R : Finset (Nat×Nat)} (bounded : R⊆range (a+1)×ˢrange (b+1))
    {l r s : ℚ} (test : weightTest272 l r s) :
    (#R:ℚ) ≤ (1-l)*#(increasingCoprime272 a)+(1-r)*#(increasingCoprime272 b)+
      (1-s)*#(coveredCross272 a b R)+4000004000001 := by
  obtain ⟨hl,hl',hr,hr',hs,hs',hu,hv,hd⟩ := test
  have lpos := mul_nonneg (sub_nonneg.mpr hl') (Nat.cast_nonneg (α:=ℚ) #(increasingCoprime272 a))
  have rpos := mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (α:=ℚ) #(increasingCoprime272 b))
  have spos := mul_nonneg (sub_nonneg.mpr hs') (Nat.cast_nonneg (α:=ℚ) #(coveredCross272 a b R))
  by_cases small : a≤2000000 ∧ b≤2000000
  · have num := card_le_card bounded
    simp only [card_product,card_range] at num
    have bound : #R≤4000004000001 := num.trans (Nat.mul_le_mul (Nat.succ_le_succ small.1) (Nat.succ_le_succ small.2))
    have c : (#R:ℚ)≤4000004000001 := by exact_mod_cast bound
    linarith only [c,lpos,rpos,spos]
  have slo := (sameSideEstimates272 a).1
  have slo' := (sameSideEstimates272 b).1
  have shi := mul_le_mul_of_nonneg_left (sameSideEstimates272 a).2 hl
  have shi' := mul_le_mul_of_nonneg_left (sameSideEstimates272 b).2 hr
  have sc := mul_le_mul_of_nonneg_left (crossedSieve272 a b R) hs
  have bad := noncoprimeEstimate272 a b
  have upper : (#R:ℚ) ≤ #(coveredCross272 a b R)+(#(badBox272 a b):ℚ)+(a+b+2) := by
    exact_mod_cast endpointSurplus272 a b bounded
  have quad := rationalDet272 (x:=(a:ℚ)) (y:=(b:ℚ)) hu hv hd
  have alo := mul_le_mul_of_nonneg_right sieveRounding272.2.1 (sq_nonneg (a:ℚ))
  have blo := mul_le_mul_of_nonneg_right sieveRounding272.2.1 (sq_nonneg (b:ℚ))
  have ab : (0:ℚ)≤(a:ℚ)*b := by positivity
  have blo' := mul_le_mul_of_nonneg_right sieveRounding272.1.le ab
  have err (w z : ℚ) (hw : w≤1) (hz : 0≤ z) : w*z≤ z := by simpa using mul_le_mul_of_nonneg_right hw hz
  have el := err l (a:ℚ) hl' (by positivity)
  have er := err r (b:ℚ) hr' (by positivity)
  have es := err s ((a:ℚ)+b) hs' (by positivity)
  have relaxL := mul_nonneg hl (sq_nonneg (a:ℚ))
  have relaxR := mul_nonneg hr (sq_nonneg (b:ℚ))
  have relaxS := mul_nonneg hs ab
  have absorb : 100*((a:ℚ)+b) ≤ (23/100000:ℚ)*((a:ℚ)^2+b^2) := by
    by_cases order : a≤ b
    · have big : 2000000≤(b:ℚ) := by exact_mod_cast (show 2000000≤ b by omega)
      have ord : (a:ℚ)≤ b := by exact_mod_cast order
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) b) (sub_nonneg.mpr big),ord,sq_nonneg (a:ℚ),Nat.cast_nonneg (α:=ℚ) b]
    · have big : 2000000≤(a:ℚ) := by exact_mod_cast (show 2000000≤ a by omega)
      have ord : (b:ℚ)≤ a := by exact_mod_cast (Nat.le_of_not_ge order)
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) a) (sub_nonneg.mpr big),ord,sq_nonneg (b:ℚ),Nat.cast_nonneg (α:=ℚ) a]
  linarith only [slo,slo',shi,shi',sc,bad,upper,quad,alo,blo,blo',el,er,es,
    relaxL,relaxR,relaxS,absorb,Nat.cast_nonneg (α:=ℚ) a,Nat.cast_nonneg (α:=ℚ) b]

end OpenProofs.Lib.Erdos272Surplus

end

section

/- Arithmetic interpretation with positive denominators throughout the score evaluator. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Values OpenProofs.Lib.Erdos272AreaValues
open OpenProofs.Lib.Erdos272ChainCap OpenProofs.Lib.Erdos272Area

namespace OpenProofs.Lib.Erdos272FracSound

structure Represents272 (x : CF272) (v : ℚ) : Prop where
  validDen272 : 0< x.tickDenom272
  rationalValue272 : value272 x=v

theorem representedValue272 {x : CF272} (h : 0< x.tickDenom272) : Represents272 x (value272 x) := ⟨h,rfl⟩
theorem representedNonneg272 {x v} (a : Represents272 x v) : 0≤ v := a.rationalValue272 ▸ valueNonneg272 x

theorem literalRep272 (n : Nat) {d : Nat} (d₀ : 0< d) : Represents272 (ratio272 n d) ((n:ℚ)/d) :=
  ⟨tickRatioPos272 d₀,literalValue272 ..⟩

theorem zeroRep272 : Represents272 zero272 0 := ⟨by decide,by simp [value272,ticks272,zero272]⟩
theorem oneRep272 : Represents272 one272 1 := ⟨by decide,by simp [value272,ticks272,one272,unitPos272.ne']⟩
theorem halfRep272 : Represents272 half272 (1/2) := literalRep272 1 (by decide)

theorem plusRep272 {x y u v} (a : Represents272 x u) (b : Represents272 y v) :
    Represents272 (plus272 x y) (u+v) :=
  ⟨sumPos272 a.1 b.1,by rw [sumValue272 a.1 b.1,a.2,b.2]⟩

theorem diffRep272 {x y u v} (a : Represents272 x u) (b : Represents272 y v) :
    Represents272 (diff272 x y) (max 0 (u-v)) :=
  ⟨gapPos272 a.1 b.1,by rw [gapValue272 a.1 b.1,a.2,b.2]⟩

theorem mulRep272 {x y u v} (a : Represents272 x u) (b : Represents272 y v) :
    Represents272 (mul272 x y) (u*v) :=
  ⟨productPos272 a.1 b.1,by rw [productValue272 a.1 b.1,a.2,b.2]⟩

theorem numPositive272 {x u} (a : Represents272 x u) (hu : 0< u) : 0< x.tickNumer272 := by
  by_contra! e
  have eq : x.tickNumer272=0 := by omega
  have h := a.2
  simp [value272,ticks272,eq] at h
  linarith

theorem divRep272 {x y u v} (a : Represents272 x u) (b : Represents272 y v) (hv : 0< v) :
    Represents272 (div272 x y) (u/v) :=
  ⟨tickRatioPos272 (Nat.mul_pos a.1 (numPositive272 b hv)),by rw [quotientValue272 a.1 b.1 (numPositive272 b hv),a.2,b.2]⟩

theorem overRep272 {x u} (a : Represents272 x u) {d : Nat} (h : 0< d) :
    Represents272 (over272 x d) (u/d) :=
  ⟨tickRatioPos272 (Nat.mul_pos a.1 h),by rw [divideNaturalValue272 _ h a.1,a.2]⟩

theorem scaleRep272 (k : Nat) {x u} (a : Represents272 x u) : Represents272 (scale272 k x) ((k:ℚ)*u) := by
  refine ⟨a.1,?_⟩
  rw [←a.2]
  simp only [scale272,value272,ticks272,Nat.cast_mul,mul_div_assoc]

theorem squareRep272 {x u} (a : Represents272 x u) : Represents272 (sq272 x) (u^2) := by
  simpa only [sq272,pow_two] using mulRep272 a a

theorem leRep272 {x y u v} (a : Represents272 x u) (b : Represents272 y v) : le272 x y=true ↔ u≤ v := by
  rw [weakCompare272 a.1 b.1,a.2,b.2]

theorem ltRep272 {x y u v} (a : Represents272 x u) (b : Represents272 y v) : lt272 x y=true ↔ u< v := by
  have comp : lt272 x y=true ↔ ¬le272 y x=true := by
    unfold lt272 le272
    rw [Nat.blt_eq,Nat.ble_eq,not_le]
  rw [comp,leRep272 b a,not_le]

theorem minRep272 {x y u v} (a : Represents272 x u) (b : Represents272 y v) :
    Represents272 (min272 x y) (min u v) := ⟨minPos272 a.1 b.1,by rw [minValue272 a.1 b.1,a.2,b.2]⟩

theorem maxRep272 {x y u v} (a : Represents272 x u) (b : Represents272 y v) :
    Represents272 (max272 x y) (max u v) := by
  unfold max272
  split
  · rename_i h; rwa [max_eq_right ((leRep272 a b).mp h)]
  · rename_i h; rwa [max_eq_left (le_of_not_ge (fun e => h ((leRep272 a b).mpr e)))]

theorem rectRep272 {x y z u v m} (a : Represents272 x u) (b : Represents272 y v) (c : Represents272 z m) :
    Represents272 (rect272 x y z) (clippedArea272 u v m) := by
  let i := minRep272 a c
  let j := minRep272 b c
  have s := diffRep272 (plusRep272 i j) c
  have d := diffRep272 (mulRep272 i j) (overRep272 (squareRep272 s) (by decide : 0<2))
  exact ⟨d.1,by rw [rectangleValue272 a.1 b.1 c.1,a.2,b.2,c.2]⟩

theorem capRep272 {x y u v} (a : Represents272 x u) (b : Represents272 y v) :
    Represents272 (cap272 x y) (chainCap272 u v) := by
  have u₀ := representedNonneg272 a; have v₀ := representedNonneg272 b
  have two := scaleRep272 2 a
  change Represents272 (scale272 2 x) (2*u) at two
  unfold cap272 chainCap272
  by_cases no : v≤ u
  · rw [if_pos no,if_pos ((leRep272 b a).mpr no)]
    exact zeroRep272
  rw [if_neg no,if_neg (fun h => no ((leRep272 b a).mp h))]
  by_cases h : v≤2*u
  · rw [if_pos h,if_pos ((leRep272 b two).mpr h)]
    simpa only [max_eq_right (sub_nonneg.mpr (le_of_not_ge no)),Nat.cast_ofNat] using
      overRep272 (squareRep272 (diffRep272 b a)) (by decide : 0<2)
  · rw [if_neg h,if_neg (fun e => h ((leRep272 b two).mp e))]
    have sq := pow_le_pow_left₀ (show 0≤2*u by linarith) (le_of_not_ge h) 2
    have pos : 0≤ v^2-2*u^2 := by nlinarith only [sq,sq_nonneg u]
    simpa only [Nat.cast_ofNat,max_eq_right pos] using
      overRep272 (diffRep272 (squareRep272 b) (scaleRep272 2 (squareRep272 a))) (by decide : 0<4)

end OpenProofs.Lib.Erdos272FracSound

end

section

/- Endpoints suffice for the combined long and short progression cap. -/

open OpenProofs.Lib.Erdos272ChainCap

namespace OpenProofs.Lib.Erdos272LengthOptimize

def jointCap272 (v M a : ℚ) := chainCap272 v M+(max 0 (v-a))^2/2

theorem positiveChord272 {u v p q : ℚ} (hp : 0≤ p) (hq : 0≤ q) (w : p+q=1) :
    (max 0 (p*u+q*v))^2≤ p*(max 0 u)^2+q*(max 0 v)^2 := by
  let X := max 0 u
  let Y := max 0 v
  have X₀ : 0≤ X := le_max_left ..
  have Y₀ : 0≤ Y := le_max_left ..
  have a : max 0 (p*u+q*v)≤ p*X+q*Y := max_le (add_nonneg (mul_nonneg hp X₀) (mul_nonneg hq Y₀))
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) hp) (mul_le_mul_of_nonneg_left (le_max_right ..) hq))
  have sq := pow_le_pow_left₀ (le_max_left ..) a 2
  have var := mul_nonneg (mul_nonneg hp hq) (sq_nonneg (X-Y))
  change _≤ p*X^2+q*Y^2
  apply sq.trans
  calc
    (p*X+q*Y)^2 ≤ (p*X+q*Y)^2+p*q*(X-Y)^2 := le_add_of_nonneg_right var
    _ = (p+q)*(p*X^2+q*Y^2) := by ring
    _ = _ := by rw [w,one_mul]

theorem lateCap272 {v M a : ℚ} (half : M≤2*v) :
    jointCap272 v M a=((max 0 (M-v))^2+(max 0 (v-a))^2)/2 := by
  unfold jointCap272 chainCap272
  by_cases h : M≤ v
  · rw [if_pos h,max_eq_left (sub_nonpos.mpr h)]; ring
  · rw [if_neg h,if_pos half,max_eq_right (by linarith : 0≤ M-v)]; ring

theorem convexLate272 {u v z M a : ℚ} (lo : u≤ v) (hi : v≤ z) (half : M≤2*u) :
    jointCap272 v M a≤ max (jointCap272 u M a) (jointCap272 z M a) := by
  by_cases same : z=u
  · have eq : v=u := le_antisymm (hi.trans_eq same) lo
    rw [eq]; exact le_max_left ..
  let q := (v-u)/(z-u)
  let p := 1-q
  have dz : 0< z-u := by linarith [lt_of_le_of_ne (lo.trans hi) (Ne.symm same)]
  have q₀ : 0≤ q := div_nonneg (sub_nonneg.mpr lo) dz.le
  have q₁ : q≤1 := (div_le_one dz).mpr (by linarith)
  have p₀ : 0≤ p := sub_nonneg.mpr q₁
  have w : p+q=1 := by dsimp [p]; ring
  have mix : p*u+q*z=v := by
    dsimp [p,q]
    field_simp [dz.ne']
    ring
  have ch (f : ℚ → ℚ) (eq : p*f u+q*f z=f v) :
      (max 0 (f v))^2≤ p*(max 0 (f u))^2+q*(max 0 (f z))^2 := eq ▸ positiveChord272 p₀ q₀ w
  have rising := ch (fun n => n-a) (by linear_combination mix - a*w)
  have falling := ch (fun n => M-n) (by linear_combination M*w - mix)
  let U := jointCap272 u M a
  let Z := jointCap272 z M a
  have cap : p*U+q*Z≤ max U Z := by
    have x := mul_le_mul_of_nonneg_left (le_max_left U Z) p₀
    have y := mul_le_mul_of_nonneg_left (le_max_right U Z) q₀
    have eq := congrArg (fun n : ℚ => n*max U Z) w
    linarith only [x,y,eq]
  have cu := lateCap272 (a:=a) half
  have cv := lateCap272 (a:=a) (v:=v) (M:=M) (by linarith)
  have cz := lateCap272 (a:=a) (v:=z) (M:=M) (by linarith)
  change _≤ max U Z
  apply le_trans _ cap
  dsimp only [U,Z]
  rw [cu,cv,cz]
  linarith only [rising,falling]

theorem earlyCap272 {u v M a : ℚ} (u₀ : 0≤ u) (a₀ : 0≤ a) (uv : u≤ v) (early : 2*v≤ M) :
    jointCap272 v M a≤ jointCap272 u M a := by
  have exactCap (x : ℚ) (x₀ : 0≤ x) (h : 2*x≤ M) : chainCap272 x M=(M^2-2*x^2)/4 := by
    unfold chainCap272
    split_ifs with lo mid
    · have xx : x=0 := by linarith
      have mm : M=0 := by linarith
      rw [xx,mm]; norm_num
    · have mm : M=2*x := by linarith
      rw [mm]; ring
    · rfl
  unfold jointCap272
  rw [exactCap u u₀ (by linarith),exactCap v (u₀.trans uv) early]
  by_cases left : v≤ a
  · rw [max_eq_left (sub_nonpos.mpr left),max_eq_left (sub_nonpos.mpr (uv.trans left))]
    linarith only [pow_le_pow_left₀ u₀ uv 2]
  rw [max_eq_right (by linarith : 0≤ v-a)]
  by_cases right : a≤ u
  · rw [max_eq_right (sub_nonneg.mpr right)]
    nlinarith only [mul_nonneg a₀ (sub_nonneg.mpr uv)]
  · rw [max_eq_left (by linarith : u-a≤0)]
    have h := pow_le_pow_left₀ u₀ (le_of_not_ge right) 2
    have v' := mul_nonneg a₀ (show 0≤ v-a by linarith)
    nlinarith only [h,v']

theorem endpointsJoint272 {u v z M a : ℚ} (u₀ : 0≤ u) (a₀ : 0≤ a) (lo : u≤ v) (hi : v≤ z) :
    jointCap272 v M a≤ max (jointCap272 u M a) (jointCap272 z M a) := by
  by_cases late : M≤2*u
  · exact convexLate272 lo hi late
  by_cases early : 2*v≤ M
  · exact (earlyCap272 u₀ a₀ lo early).trans (le_max_left ..)
  have g := convexLate272 (M:=M) (a:=a) (u:=M/2) (v:=v) (by linarith) hi (by linarith)
  exact g.trans (max_le_max_right _ (earlyCap272 u₀ a₀ (by linarith) (by linarith)))

end OpenProofs.Lib.Erdos272LengthOptimize

end

section

/- A clipped rectangle with a bound on the sum of its two side lengths. -/

open OpenProofs.Lib.Erdos272Area

namespace OpenProofs.Lib.Erdos272AreaOptimize

theorem areaSym272 (x y m : ℚ) : clippedArea272 x y m=clippedArea272 y x m :=
  innerSymmetric272 ..

theorem areaSquares272 {x y m : ℚ} (hx : 0≤ x) (hy : 0≤ y) (hm : 0≤ m) :
    2*clippedArea272 x y m = m^2-(max 0 (m-x))^2-(max 0 (m-y))^2+(max 0 (m-x-y))^2 := by
  unfold clippedArea272 innerArea272
  rcases le_total x m with xh|xh <;> rcases le_total y m with yh|yh
  · rw [min_eq_left xh,min_eq_left yh,max_eq_right (by linarith : 0≤ m-x),max_eq_right (by linarith : 0≤ m-y)]
    by_cases d : x+y≤ m
    · rw [max_eq_left (by linarith : x+y-m≤0),max_eq_right (by linarith : 0≤ m-x-y)]; ring
    · rw [max_eq_right (by linarith : 0≤ x+y-m),max_eq_left (by linarith : m-x-y≤0)]; ring
  · rw [min_eq_left xh,min_eq_right yh,max_eq_right (by linarith : 0≤ m-x),max_eq_left (by linarith : m-y≤0),
      max_eq_left (by linarith : m-x-y≤0),max_eq_right (by linarith : 0≤ x+m-m)]; ring
  · rw [min_eq_right xh,min_eq_left yh,max_eq_left (by linarith : m-x≤0),max_eq_right (by linarith : 0≤ m-y),
      max_eq_left (by linarith : m-x-y≤0),max_eq_right (by linarith : 0≤ m+y-m)]; ring
  · rw [min_eq_right xh,min_eq_right yh,max_eq_left (by linarith : m-x≤0),max_eq_left (by linarith : m-y≤0),
      max_eq_left (by linarith : m-x-y≤0),max_eq_right (by linarith : 0≤ m+m-m)]; ring

theorem balanceCuts272 {u v e : ℚ} (ev : 0≤ e) (ord : v+e≤ u-e) :
    (max 0 (u-e))^2+(max 0 (v+e))^2≤(max 0 u)^2+(max 0 v)^2 := by
  by_cases neg : u-e≤0
  · rw [max_eq_left neg,max_eq_left (ord.trans neg)]
    nlinarith only [sq_nonneg (max 0 u),sq_nonneg (max 0 v)]
  have up : 0≤ u := by linarith
  rw [max_eq_right (le_of_not_ge neg),max_eq_right up]
  by_cases vn : v+e≤0
  · rw [max_eq_left vn,max_eq_left (by linarith : v≤0)]
    nlinarith only [mul_nonneg ev (show 0≤2*u-e by linarith)]
  rw [max_eq_right (le_of_not_ge vn)]
  by_cases vp : 0≤ v
  · rw [max_eq_right vp]
    nlinarith only [mul_nonneg ev (show 0≤ u-v-e by linarith)]
  · rw [max_eq_left (by linarith : v≤0)]
    have small := pow_le_pow_left₀ (show 0≤ v+e by linarith) (show v+e≤ e by linarith) 2
    nlinarith only [small,mul_nonneg ev (show 0≤ u-e by linarith)]

theorem balancedArea272 {x w M m : ℚ} (hx : 0≤ x) (hm : 0≤ m) (xw : x≤ w) (mid : 2*w≤ M) :
    clippedArea272 x (M-x) m≤ clippedArea272 w (M-w) m := by
  have a := areaSquares272 hx (show 0≤ M-x by linarith) hm
  have b := areaSquares272 (hx.trans xw) (show 0≤ M-w by linarith) hm
  have c := balanceCuts272 (u:=m-x) (v:=m-(M-x)) (e:=w-x) (sub_nonneg.mpr xw) (by linarith)
  rw [show m-x-(w-x)=m-w by ring,show m-(M-x)+(w-x)=m-(M-w) by ring] at c
  rw [show m-x-(M-x)=m-M by ring] at a
  rw [show m-w-(M-w)=m-M by ring] at b
  linarith only [a,b,c]

theorem projectArea272 {x y X Y M m : ℚ} (hx : 0≤ x) (hy : 0≤ y) (hm : 0≤ m) (xx : x≤ X) (yy : y≤ Y)
    (xy : x+y≤ M) (more : M≤ X+Y) :
    let u := min X (max (max 0 (M-Y)) (M/2))
    clippedArea272 x y m≤ clippedArea272 u (M-u) m := by
  let v := max x (M-Y)
  let u := min X (max (max 0 (M-Y)) (M/2))
  have vx : x≤ v := le_max_left ..
  have vl : v≤ X := max_le xx (by linarith)
  have vy : y≤ M-v := by dsimp [v]; rw [le_sub_comm]; exact max_le (by linarith) (by linarith)
  have vM : v≤ M := max_le (by linarith) (by linarith)
  have vs : 0≤ v := hx.trans vx
  have mid : 0≤ M/2 := by linarith
  have h := clippedAreaMono272 hx hy hm vx vy le_rfl
  change _≤ clippedArea272 u (M-u) m
  apply h.trans
  by_cases small : X≤ M/2
  · have eq : u=X := min_eq_left (small.trans (le_max_right ..))
    rw [eq]; exact balancedArea272 vs hm vl (by linarith)
  by_cases high : M/2≤ M-Y
  · have eq : u=M-Y := by dsimp [u]; rw [max_eq_right (mid.trans high),max_eq_left high,min_eq_right (by linarith)]
    rw [eq,areaSym272 v,areaSym272 (M-Y)]
    have lower : M-Y≤ v := le_max_right ..
    have g := balancedArea272 (M:=M) (x:=M-v) (w:=Y) (m:=m) (by linarith) hm (by linarith) (by linarith)
    simpa only [sub_sub_cancel] using g
  · have eq : u=M/2 := by dsimp [u]; rw [max_eq_right (max_le mid (by linarith)),min_eq_right (by linarith)]
    rw [eq]
    by_cases vm : v≤ M/2
    · exact balancedArea272 vs hm vm (by linarith)
    · rw [areaSym272 v]
      have g := balancedArea272 (M:=M) (x:=M-v) (w:=M/2) (m:=m) (by linarith) hm (by linarith) (by linarith)
      simpa only [sub_sub_cancel] using g

end OpenProofs.Lib.Erdos272AreaOptimize

end

section

/- The six complete certificates cover the continuous feasible domains. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272CertData OpenProofs.Lib.Erdos272Cover

open OpenProofs.Lib.Erdos272Values OpenProofs.Lib.Erdos272Part8

namespace OpenProofs.Lib.Erdos272Interval

theorem allFeasiblePoints272 {br : Nat} (h : br < 6) {p : Point272} (hf : Feasible272 br p)
    (inside : InBox272 p (rootBox272 br)) : acceptedPoint272 br p :=
  coveredPoint272 hf (allBranches272 br h) inside (by simp [rootBox272])

theorem strictEnvelope272 {br : Nat} (h : br < 6) {p : Point272} (hf : Feasible272 br p)
    (inside : InBox272 p (rootBox272 br)) :
    ∃ box rule, InBox272 p box ∧ leafOK272 br box rule = true ∧
      (1/2:ℚ) + value272 (scoreTerms272 br box rule).areaTerm272 -
        value272 (scoreTerms272 br box rule).lossTerm272 < (if br=5 then 499 else 498)/1000 := by
  obtain ⟨box,rule,hb,ok⟩ := allFeasiblePoints272 h hf inside
  exact ⟨box,rule,hb,ok,leafValue272 ok⟩

end OpenProofs.Lib.Erdos272Interval

end

section

/- A unique missing triple gives only finitely many offsets for the exceptional point. -/

open Finset OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid
open OpenProofs.Lib.Erdos272SingleGap OpenProofs.Lib.Erdos272OrientedCore

namespace OpenProofs.Lib.Erdos272ExceptionalPoint

theorem gridMem272 {c d x b : Nat} : x∈natGrid272 c d (b+1) ↔ ∃ i≤ b, c+i*d=x := by
  simp [natGrid272]

theorem gridTriple272 {S : Finset Nat} {c d j w : Nat} (hd : 0< d) (hj : 0< j)
    (fits : fitsTriple272 S c (c+j*d) w) :
    ∃ P : Finset Nat, ∃ (l : ℕ∞) (a e : Nat), (P:Set Nat).IsAPOfLengthWith l a e ∧
      P⊆S ∧ c∈P ∧ c+j*d∈P ∧ w∈P := by
  let T : Finset Nat := {c,c+j*d,w}
  have hn : T.Nonempty := ⟨c,by simp [T]⟩
  have ne : c≠c+j*d := by have := Nat.mul_pos hj hd; omega
  have sub : ({c,c+j*d}:Finset Nat)⊆T := by simp [T,insert_subset_iff,singleton_subset_iff]
  have h₂ : 2≤#T := by simpa only [card_pair ne] using card_le_card sub
  obtain ⟨l,_,a,e,h⟩ := hullIsAP272 hn h₂
  have incl := subsetHull272 T hn
  exact ⟨_,l,a,e,h,fits,incl (by simp [T]),incl (by simp [T]),incl (by simp [T])⟩

theorem positiveExceptional272 {S : Finset Nat} {c d b k : Nat} (hd : 0< d) (hb : 2≤ b)
    (hw : c+k*d∈S) (core : S.erase (c+k*d)=natGrid272 c d (b+1))
    (bad : ¬ ∃ l>0,(S:Set Nat).IsAPOfLength l)
    (both : ∀ x∈S, x≠c+d → fitsTriple272 S c x (c+k*d)) : k=4 ∨ k=6 := by
  have mem (i) (hi : i≤ b) : c+i*d∈S.erase (c+k*d) := by rw [core]; exact gridMem272.mpr ⟨_,hi,rfl⟩
  have gt : b< k := by by_contra! h; exact (mem_erase.mp (mem k h)).1 rfl
  have gap : b+2≤ k := by
    by_contra! h
    have eq : k=b+1 := by omega
    apply bad
    have same : S = natGrid272 c d (k+1) := by
      ext x
      constructor
      · intro hx
        by_cases ew : x=c+k*d
        · exact gridMem272.mpr ⟨k,le_rfl,ew.symm⟩
        have hx' := mem_erase.mpr ⟨ew,hx⟩
        rw [core] at hx'
        obtain ⟨i,hi,e⟩ := gridMem272.mp hx'
        exact gridMem272.mpr ⟨i,by omega,e⟩
      · intro hx
        obtain ⟨i,hi,rfl⟩ := gridMem272.mp hx
        by_cases ik : i=k
        · simpa [ik] using hw
        exact (mem_erase.mp (mem i (by omega))).2
    rw [same]
    exact ⟨k+1,by exact_mod_cast (Nat.zero_lt_succ k),_,_,gridIsAP272 hd⟩
  apply (positiveGapWidth272 hb gap ?_).1
  intro j hj jb
  have notone : c+j*d≠c+d := by
    intro he; have hh : j*d=1*d := by simpa using Nat.add_left_cancel he
    have := Nat.eq_of_mul_eq_mul_right hd hh
    omega
  obtain ⟨P,l,a,e,ap,incl,cp,jp,wp⟩ := gridTriple272 hd (by omega : 0< j)
    (both _ (mem_erase.mp (mem j jb)).2 notone)
  have divJ : e∣j*d := by simpa using stepDividesDiff272 ap cp jp
  have divK : e∣k*d := by simpa using stepDividesDiff272 ap cp wp
  have mid := Nat.dvd_gcd divJ divK
  rw [Nat.gcd_mul_right] at mid
  let g := j.gcd k
  have dg : e∣g*d := by simpa only [Nat.mul_comm] using mid
  have dk : e∣(k-g)*d := by rw [Nat.sub_mul]; exact Nat.dvd_sub divK dg
  have gpos : 0< g := Nat.gcd_pos_of_pos_left k (by omega)
  have pred : (k-g)*d< k*d := Nat.mul_lt_mul_of_pos_right (by omega) hd
  have inside := intermediatePoint272 ap cp wp (z:=c+(k-g)*d) (by omega) (by omega) (by simpa using dk)
  have gp : c+(k-g)*d∈S.erase (c+k*d) := mem_erase.mpr ⟨by omega,incl inside⟩
  rw [core] at gp
  obtain ⟨i,hi,eq⟩ := gridMem272.mp gp
  have eqi := Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel eq)
  omega

theorem exceptionalOffsets272 {S : Finset Nat} {c d w b : Nat}
    (hd : 0< d) (hb : 2≤ b) (hw : w∈S) (core : S.erase w=natGrid272 c d (b+1))
    (near : ∀ x∈S, x≠c → d≤ Nat.dist c x)
    (bad : ¬ ∃ l>0,(S:Set Nat).IsAPOfLength l)
    (both : ∀ x∈S, x≠c+d → fitsTriple272 S c x w) :
    w=c+4*d ∨ w=c+6*d ∨ w=c-d ∨ w=c-2*d := by
  have two : c+2*d∈S.erase w := by rw [core]; exact gridMem272.mpr ⟨_,hb,rfl⟩
  obtain ⟨P,l,a,e,ap,fit,cp,tp,wp⟩ := gridTriple272 hd (by decide : 0<2)
    (both _ (mem_erase.mp two).2 (by omega))
  have div : e∣2*d := by simpa using stepDividesDiff272 ap cp tp
  have epos := Nat.pos_of_dvd_of_pos div (by omega)
  have ele := Nat.le_of_dvd (by omega : 0<2*d) div
  have step := fit (intermediatePoint272 ap cp tp (z:=c+e) (by omega) (by omega) (by simp))
  have dle := near _ step (by omega)
  simp [Nat.dist] at dle
  obtain ⟨q,hq⟩ := div
  have eq : e=d ∨ e=2*d := by
    by_cases ge : 3≤ q
    · have := Nat.mul_le_mul_left e ge; omega
    rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with z|z|z
    · rw [z,Nat.mul_zero] at hq; omega
    · rw [z,Nat.mul_one] at hq; omega
    · rw [z,Nat.mul_two] at hq; omega
  rcases le_total c w with cw|wc
  · have dv : d∣w-c := (show d∣e by rcases eq with h|h <;> simp [h]).trans (stepDividesDiff272 ap cp wp)
    obtain ⟨k,hk⟩ := dv
    have ew : w=c+k*d := by rw [Nat.mul_comm]; omega
    subst w
    rcases positiveExceptional272 hd hb hw core bad both with h|h <;> simp [h]
  · have we : w< c := by
      by_contra! h
      have ic : c∈natGrid272 c d (b+1) := gridMem272.mpr ⟨0,Nat.zero_le _,by simp⟩
      rw [←core] at ic
      have := (mem_erase.mp ic).1
      omega
    have dv := stepDividesDiff272 ap wp cp
    have le := Nat.le_of_dvd (by omega : 0< c-w) dv
    have dv' : e∣c-e-w := by rw [show c-e-w=c-w-e by omega]; exact Nat.dvd_sub dv dvd_rfl
    have pt := fit (intermediatePoint272 ap wp cp (z:=c-e) (by omega) (by omega) dv')
    have ew : c-e=w := by
      by_contra h
      have inc := mem_erase.mpr ⟨h,pt⟩
      rw [core] at inc
      obtain ⟨i,_,ei⟩ := gridMem272.mp inc
      omega
    rcases eq with he|he
    · exact Or.inr (Or.inr (Or.inl (he ▸ ew.symm)))
    · exact Or.inr (Or.inr (Or.inr (he ▸ ew.symm)))

end OpenProofs.Lib.Erdos272ExceptionalPoint

end

section

/- The distinct bad pairs of a set, their privacy, and the closest-point witness. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid OpenProofs.Lib.Erdos272AP
open OpenProofs.Lib.Erdos272OrientedCore OpenProofs.Lib.Erdos272Witness OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272PrivatePairs

def badPairs272 (c : Nat) (S : Finset Nat) := ((S.erase c).powersetCard 2).filter
  fun q => ¬arithHull272 (insert c q) ⟨c,mem_insert_self ..⟩ ⊆ S

theorem badPairMem272 {S : Finset Nat} {c u v : Nat} (cs : c∈S) (us : u∈S) (vs : v∈S)
    (missing : ¬fitsTriple272 S c u v) : {u,v}∈badPairs272 c S := by
  have large : 2 < #({c,u,v}:Finset Nat) := by
    by_contra! small
    let T : Finset Nat := {c,u,v}
    have tn : T.Nonempty := ⟨c,by simp [T]⟩
    obtain ⟨_,_,ap⟩ := smallIntersectionAP272 (card_pos.mpr tn) small
    have sub : T⊆S := by simpa only [T,insert_subset_iff,singleton_subset_iff] using And.intro cs (And.intro us vs)
    exact missing (fun _ hx => sub (hullInProgression272 tn ap (Set.Subset.rfl) hx))
  have pairSmall (x y : Nat) : #({x,y}:Finset Nat)≤2 := by simpa using card_insert_le x ({y}:Finset Nat)
  have uc : u≠c := by rintro rfl; simp at large; exact (Nat.not_lt_of_ge (pairSmall u v)) large
  have vc : v≠c := by
    rintro rfl
    rw [insert_comm] at large
    simp at large
    exact (Nat.not_lt_of_ge (pairSmall u v)) large
  have uv : u≠v := by rintro rfl; simp at large; exact (Nat.not_lt_of_ge (pairSmall c u)) large
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨mem_erase.mpr ⟨uc,us⟩,
    singleton_subset_iff.mpr (mem_erase.mpr ⟨vc,vs⟩)⟩,card_pair uv⟩,missing⟩

theorem badPairNearest272 {S : Finset Nat} {c : Nat} (hc : c∈S) (big : 2≤#S)
    (bad : ¬progressionMember272 S) :
    ∃ u∈S, ∃ w∈S, u≠c ∧ (∀ x∈S, x≠c → Nat.dist c u≤ Nat.dist c x) ∧ ¬fitsTriple272 S c u w := by
  have pos : 0 < #(S.erase c) := by rw [card_erase_of_mem hc]; omega
  obtain ⟨u,hu,hmin⟩ := (S.erase c).exists_min_image (Nat.dist c) (card_pos.mp pos)
  obtain ⟨uc,us⟩ := mem_erase.mp hu
  have nearest (x) (xs : x∈S) (xc : x≠c) := hmin x (mem_erase.mpr ⟨xc,xs⟩)
  have existsBad : ∃ w∈S, ¬fitsTriple272 S c u w := by
    by_contra! allfit
    apply bad (commonStepForcesAP272 hc (Nat.dist_pos_of_ne uc.symm) ?_)
    intro x hx
    let T : Finset Nat := {c,u,x}
    have tn : T.Nonempty := ⟨c,by simp [T]⟩
    have sub : ({c,u}:Finset Nat)⊆T := by simp [T,insert_subset_iff,singleton_subset_iff]
    have size : 2≤#T := by simpa only [card_pair uc.symm] using card_le_card sub
    obtain ⟨l,_,a,e,ap⟩ := hullIsAP272 tn size
    have contain := subsetHull272 T tn
    have fit := allfit x hx
    have cp := contain (show c∈T by simp [T])
    have up := contain (show u∈T by simp [T])
    have eq := nearestStep272 uc.symm nearest fit cp up ap
    exact ⟨_,l,a,eq ▸ ap,fit,cp,contain (by simp [T])⟩
  obtain ⟨w,ws,hw⟩ := existsBad
  exact ⟨u,us,w,ws,uc,nearest,hw⟩

theorem badPairUnique272 {S : Finset Nat} {c u w : Nat} (cs : c∈S) (us : u∈S) (ws : w∈S)
    (missing : ¬fitsTriple272 S c u w) (unique : #(badPairs272 c S)≤1) :
    (∀ x∈S, x≠w → fitsTriple272 S c u x) ∧ (∀ x∈S, x≠u → fitsTriple272 S c x w) := by
  have mem := badPairMem272 cs us ws missing
  have uw : u≠w := by
    intro eq
    have h := (mem_powersetCard.mp (mem_filter.mp mem).1).2
    simp [eq] at h
  constructor
  · intro x xs xw
    by_contra miss
    have eq := card_le_one.mp unique _ mem _ (badPairMem272 cs us xs miss)
    have present : w∈({u,x}:Finset Nat) := eq ▸ (show w∈({u,w}:Finset Nat) by simp)
    simp [uw.symm,xw.symm] at present
  · intro x xs xu
    by_contra miss
    have eq := card_le_one.mp unique _ mem _ (badPairMem272 cs xs ws miss)
    have present : u∈({x,w}:Finset Nat) := eq ▸ (show u∈({u,w}:Finset Nat) by simp)
    simp [uw,xu.symm] at present

theorem badPairBudget272 {N c : Nat} {F C : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sub : C⊆F) (cent : ∀ S∈C,c∈S) (bad : ∀ S∈C, ¬progressionMember272 S) :
    (∑ S∈C,#(badPairs272 c S)) ≤ #(availablePairs272 N c F) := by
  classical
  have spec {S q : Finset Nat} (hq : q∈badPairs272 c S) (hc : c∈S) : insert c q⊆S :=
    insert_subset_iff.mpr ⟨hc,(mem_powersetCard.mp (mem_filter.mp hq).1).1.trans (erase_subset ..)⟩
  rw [←card_biUnion]
  · apply card_le_card
    intro q hq
    obtain ⟨S,hs,hb⟩ := mem_biUnion.mp hq
    obtain ⟨qsub,qcard⟩ := mem_powersetCard.mp (mem_filter.mp hb).1
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨qsub.trans (erase_subset_erase _ (mem_powerset.mp (hf.1 (sub hs)))),qcard⟩,?_⟩
    intro P hp cp ap qp
    have eq := privateWitness272 hf _ (sub hs) hp (spec hb (cent S hs)) (insert_subset_iff.mpr ⟨cp,qp⟩) (mem_filter.mp hb).2
    exact bad S hs (eq ▸ ap)
  · intro S hs T ht ne
    apply disjoint_left.mpr
    intro q qs qt
    exact ne (privateWitness272 hf _ (sub hs) (sub ht) (spec qs (cent S hs)) (spec qt (cent T ht)) (mem_filter.mp qs).2)

end OpenProofs.Lib.Erdos272PrivatePairs

end

section

/- Every counted coprime pair at a fixed step has an actual containing progression. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Occupied OpenProofs.Lib.Erdos272Star
open OpenProofs.Lib.Erdos272PairCoordinates OpenProofs.Lib.Erdos272StarShape
open OpenProofs.Lib.Erdos272SmallSieve OpenProofs.Lib.Erdos272SameSide OpenProofs.Lib.Erdos272StepPairs

namespace OpenProofs.Lib.Erdos272RowLabels

noncomputable def rowPairs272 (a b : Nat) (R : Finset (Nat×Nat)) : Finset (Nat×Nat×Nat) :=
  (({0}×ˢincreasingCoprime272 a) ∪ ({1}×ˢincreasingCoprime272 b)) ∪ ({2}×ˢcoveredCross272 a b R)

theorem rowCard272 (a b : Nat) (R : Finset (Nat×Nat)) : #(rowPairs272 a b R) =
    #(increasingCoprime272 a)+#(increasingCoprime272 b)+#(coveredCross272 a b R) := by
  have dis (s t : Nat) (h : s≠t) (S T : Finset (Nat×Nat)) : Disjoint ({s}×ˢS) ({t}×ˢT) := by
    apply disjoint_left.mpr
    intro p hs ht
    exact h ((mem_singleton.mp (mem_product.mp hs).1).symm.trans (mem_singleton.mp (mem_product.mp ht).1))
  unfold rowPairs272
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dis 0 2 (by decide) ..,dis 1 2 (by decide) ..⟩),
    card_union_of_disjoint (dis 0 1 (by decide) ..)]
  simp

def pairForLabel272 (c d : Nat) (t : Nat×Nat×Nat) := twoSet272 (encodeOffsets272 c t.1 d t.2.1 t.2.2)

theorem encodeRowMember272 {N c d i j s : Nat} (hd : 0 < d) (hs : s < 3) (hi : 0 < i) (hj : 0 < j)
    (cop : i.Coprime j) (left : s=0 → j*d ≤ c) (cross : s=2 → i*d ≤ c) (same : s≠2 → i < j)
    {F : Finset (Finset Nat)} (hf : IsArithInterSet N F) {S : Finset Nat}
    (mem : S∈F) (ap : progressionMember272 S) (center : c∈S)
    (contains : (encodeOffsets272 c s d i j).1∈S ∧ (encodeOffsets272 c s d i j).2∈S) :
    pairForLabel272 c d (s,i,j)∈occupied272 N c F ∧
      decodeOffsets272 c (endpoints272 (pairForLabel272 c d (s,i,j)))=(s,d,i,j) := by
  classical
  let f := encodeOffsets272 c s d i j
  have sorted : f.1 < f.2 := (pairCoordinates272 hs hd hi hj cop left cross same).2
  have ni := Nat.mul_pos hi hd
  have nj := Nat.mul_pos hj hd
  have no : f.1≠c ∧ f.2≠c := by
    dsimp [f,encodeOffsets272]
    split_ifs with eq e
    · have bound := left eq
      have lt := Nat.mul_lt_mul_of_pos_right (same (by omega)) hd
      omega
    · omega
    · have bound := cross (by omega)
      omega
  have fit : twoSet272 f ⊆ S := insert_subset_iff.mpr ⟨contains.1,singleton_subset_iff.mpr contains.2⟩
  have sz : #(twoSet272 f)=2 := by simp [twoSet272,sorted.ne]
  have nc : c∉twoSet272 f := by simp [twoSet272,Ne.symm no.1,Ne.symm no.2]
  refine ⟨?_,encodedKey272 hs hd hi hj cop left cross same⟩
  simp only [occupied272,mem_filter]
  refine ⟨mem_powersetCard.mpr ⟨?_,sz⟩,S,mem,center,ap,fit⟩
  intro z hz
  have he : z≠c := by intro eq; subst z; exact nc hz
  exact mem_erase.mpr ⟨he,mem_powerset.mp (hf.1 mem) (fit hz)⟩

theorem rowWitness272 {N c d a b : Nat} (hd : 0 < d) {R : Finset (Nat×Nat)}
    {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (actual : ∀ v∈R, v.1*d ≤ c ∧ shapeSet272 c ⟨d,v.1,v.2⟩∈F ∧ progressionMember272 (shapeSet272 c ⟨d,v.1,v.2⟩))
    (maxA : ∃ v∈R, v.1=a) (maxB : ∃ v∈R, v.2=b) {t : Nat×Nat×Nat} (ht : t∈rowPairs272 a b R) :
    pairForLabel272 c d t∈occupied272 N c F ∧
      decodeOffsets272 c (endpoints272 (pairForLabel272 c d t))=(t.1,d,t.2.1,t.2.2) := by
  obtain ⟨s,i,j⟩ := t
  have inc {h : Nat} (mem : (i,j)∈increasingCoprime272 h) :
      0 < i ∧ 0 < j ∧ i < j ∧ j ≤ h ∧ i.Coprime j := by
    obtain ⟨base,ij⟩ := mem_filter.mp mem
    obtain ⟨box,cop⟩ := mem_filter.mp base
    obtain ⟨x,y⟩ := mem_product.mp box
    exact ⟨(mem_Ioc.mp x).1,(mem_Ioc.mp y).1,ij,(mem_Ioc.mp y).2,cop⟩
  have center (v : Nat×Nat) (h : v.1*d ≤ c) : c∈shapeSet272 c ⟨d,v.1,v.2⟩ := by
    simpa using shapeLeftPoint272 (j:=v.2) h (Nat.zero_le v.1)
  rcases mem_union.mp ht with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨hs,hij⟩ := mem_product.mp h
      obtain rfl : s=0 := mem_singleton.mp hs
      obtain ⟨hi,hj,ij,ja,cop⟩ := inc hij
      obtain ⟨v,hv,va⟩ := maxA
      obtain ⟨cap,mem,ap⟩ := actual _ hv
      have bound : j ≤ v.1 := va ▸ ja
      exact encodeRowMember272 hd (by decide) hi hj cop (fun _ => (Nat.mul_le_mul_right d bound).trans cap)
        (by omega) (fun _ => ij) hf mem ap (center _ cap)
        ⟨shapeLeftPoint272 cap bound,shapeLeftPoint272 cap (ij.le.trans bound)⟩
    · obtain ⟨hs,hij⟩ := mem_product.mp h
      obtain rfl : s=1 := mem_singleton.mp hs
      obtain ⟨hi,hj,ij,jb,cop⟩ := inc hij
      obtain ⟨v,hv,vb⟩ := maxB
      obtain ⟨cap,mem,ap⟩ := actual _ hv
      have bound : j ≤ v.2 := vb ▸ jb
      exact encodeRowMember272 hd (by decide) hi hj cop (by omega) (by omega) (fun _ => ij) hf mem ap (center _ cap)
        ⟨shapeRightPoint272 cap (ij.le.trans bound),shapeRightPoint272 cap bound⟩
  · obtain ⟨hs,hij⟩ := mem_product.mp h
    obtain rfl : s=2 := mem_singleton.mp hs
    simp only [coveredCross272,mem_filter] at hij
    obtain ⟨box,cp⟩ := mem_filter.mp hij.1
    obtain ⟨v,hv,il,jr⟩ := hij.2
    obtain ⟨cap,mem,ap⟩ := actual _ hv
    obtain ⟨xl,yr⟩ := mem_product.mp box
    exact encodeRowMember272 hd (by decide) (mem_Ioc.mp xl).1 (mem_Ioc.mp yr).1 cp (by omega)
      (fun _ => (Nat.mul_le_mul_right d il).trans cap) (by omega) hf mem ap (center _ cap)
      ⟨shapeLeftPoint272 cap il,shapeRightPoint272 cap jr⟩

end OpenProofs.Lib.Erdos272RowLabels

end

section

/- A minimum-length cap for actual, intersecting progressions of one given step. -/

open Finset OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272StepGeometry
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272CapAlgebra OpenProofs.Lib.Erdos272ChainCap

namespace OpenProofs.Lib.Erdos272FixedCap

theorem fixedCap272 {k d lo hi : Nat} {C : Finset (Finset Nat)} (hd : 0< d)
    (big : ∀ S∈C, 2≤#S) (ap : ∀ S∈C,progressionMember272 S)
    (meet : ∀ S∈C,∀ T∈C,(S∩T).Nonempty) (prop : ∀ S∈C,stride272 S=d ∧ lo≤ start272 S ∧ endPoint272 S≤ hi ∧ k≤#S-1) :
    (#C:ℚ)≤ chainCap272 k ((↑(hi-lo):ℚ)/d)+(↑(hi-lo):ℚ)/d+1 := by
  classical
  let M := (hi-lo)/d
  have floor : (M:ℚ)≤(↑(hi-lo):ℚ)/d := Nat.cast_div_le
  rcases C.eq_empty_or_nonempty with zero|nonempty
  · rw [zero,card_empty,Nat.cast_zero]
    have := capPositive272 (k:=(k:ℚ)) (Nat.cast_nonneg _) (show 0≤(↑(hi-lo):ℚ)/d by positivity)
    linarith only [this,show 0≤(↑(hi-lo):ℚ)/d by positivity]
  obtain ⟨B,hb,first⟩ := C.exists_min_image start272 nonempty
  let a := start272 B
  let f (S : Finset Nat) := ((start272 S-a)/d,(endPoint272 S-a)/d)
  have ends (S) (hs : S∈C) : start272 S=a+(f S).1*d ∧ endPoint272 S=a+(f S).2*d ∧
      (f S).2=(f S).1+(#S-1) := by
    obtain ⟨sd,_,_,_⟩ := prop S hs
    have ss := (prop B hb).1
    have res := sameResidue272 (big B hb) (big S hs) (ap B hb) (ap S hs) (ss.trans sd.symm) (meet B hb S hs)
    change a≡start272 S [MOD stride272 B] at res
    rw [ss] at res
    have low : a≤ start272 S := first S hs
    have mod := (Nat.modEq_iff_dvd' low).mp res
    have restored := Nat.div_mul_cancel mod
    have start : start272 S=a+(f S).1*d := by dsimp [f]; omega
    have last := (apFormat272 (big S hs) (ap S hs)).2.2
    rw [sd] at last
    have span : endPoint272 S-a=((f S).1+(#S-1))*d := by rw [Nat.add_mul]; omega
    have endIdx : (f S).2=(f S).1+(#S-1) := by
      change (endPoint272 S-a)/d=_
      rw [span,Nat.mul_div_cancel _ hd]
    exact ⟨start,by rw [endIdx,Nat.add_mul]; omega,endIdx⟩
  have inj : Set.InjOn f (↑C) := by
    intro S hs T ht e
    have x := congrArg Prod.fst e
    have y := congrArg Prod.snd e
    obtain ⟨s₁,s₂,s₃⟩ := ends S hs
    obtain ⟨t₁,t₂,t₃⟩ := ends T ht
    have key : start272 S=start272 T := by rw [s₁,x,←t₁]
    have num : #S=#T := by have := big S hs; have := big T ht; omega
    exact (apFormat272 (big S hs) (ap S hs)).2.1.trans (by
      rw [key,num,(prop S hs).1,←(prop T ht).1,←(apFormat272 (big T ht) (ap T ht)).2.1])
  have bound (p) (hp : p∈C.image f) : p.2≤ M ∧ p.1+k≤ p.2 := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
    obtain ⟨s₁,s₂,s₃⟩ := ends S hs
    have h := prop S hs
    have al : lo≤ a := (prop B hb).2.1
    exact ⟨(Nat.le_div_iff_mul_le hd).mpr (by omega),by omega⟩
  have cross (p) (hp : p∈C.image f) (q) (hq : q∈C.image f) : p.1≤ q.2 := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hq
    obtain ⟨v,hv⟩ := meet S hs T ht
    have l := ((apPoint272 (big S hs) (ap S hs)).mp (mem_inter.mp hv).1).1
    have r := ((apPoint272 (big T ht) (ap T ht)).mp (mem_inter.mp hv).2).2.1
    rw [(ends S hs).1] at l
    rw [(ends T ht).2.1] at r
    exact Nat.le_of_mul_le_mul_right (by omega : (f S).1*d≤(f T).2*d) hd
  have cnt := chainLengthCount272 (C.image f) bound cross
  rw [card_image_of_injOn inj] at cnt
  have bigger := chainMono272 (k:=(k:ℚ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl floor
  linarith only [cnt,bigger,floor]

end OpenProofs.Lib.Erdos272FixedCap

end

section

/- Relative start and end indices for progressions lying on one side of their center. -/

open Finset OpenProofs.Lib.Erdos272StepGeometry OpenProofs.Lib.Erdos272Progressions
open OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272ChainCap OpenProofs.Lib.Erdos272Rectangle
open OpenProofs.Lib.Erdos272Area OpenProofs.Lib.Erdos272CapAlgebra

namespace OpenProofs.Lib.Erdos272Frame

def fromCenter272 (c d : Nat) (S : Finset Nat) := ((start272 S-c)/d,(endPoint272 S-c)/d)

theorem centeredIndices272 {S : Finset Nat} {N c d : Nat} (big : 2≤#S) (ap : progressionMember272 S)
    (step : stride272 S=d) (right : c< start272 S) (res : c≡start272 S [MOD d])
    (upper : endPoint272 S≤ N) :
    let p := fromCenter272 c d S
    1≤ p.1 ∧ p.2≤(N-c)/d ∧ start272 S=c+p.1*d ∧ endPoint272 S=c+p.2*d ∧ p.2=p.1+(#S-1) := by
  let p := fromCenter272 c d S
  obtain ⟨hd,_,endpt⟩ := apFormat272 big ap
  rw [step] at hd endpt
  have divis := (Nat.modEq_iff_dvd' right.le).mp res
  have un := Nat.div_mul_cancel divis
  have st : start272 S=c+p.1*d := by dsimp [p,fromCenter272]; omega
  have span : endPoint272 S-c=(p.1+(#S-1))*d := by rw [Nat.add_mul]; omega
  have en : p.2=p.1+(#S-1) := by change (endPoint272 S-c)/d=_; rw [span,Nat.mul_div_cancel _ hd]
  have ee : endPoint272 S=c+p.2*d := by rw [en,Nat.add_mul]; omega
  have one : 1≤ p.1 := by
    by_contra! h
    have z : p.1=0 := by omega
    rw [z,zero_mul,add_zero] at st
    omega
  have count : p.2≤(N-c)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  exact ⟨one,count,st,ee,en⟩

structure Frame272 (I : Finset (Nat×Nat)) (n k X Y : Nat) : Prop where
  frameRows272 : ∀ p∈I,1≤ p.1 ∧ p.1≤ X+1 ∧ n-Y≤ p.2 ∧ p.2≤ n ∧ p.1+k≤ p.2
  frameX272 : ∃ p∈I,p.1=X+1
  frameY272 : ∃ p∈I,p.2=n-Y
  frameGap272 : X+Y+1≤ n
  frameLeftLen272 : X+k+1≤ n
  frameRightLen272 : Y+k+1≤ n

theorem frameExists272 {I : Finset (Nat×Nat)} {n k : Nat} (ne : I.Nonempty)
    (rows : ∀ p∈I,1≤ p.1 ∧ p.1+k≤ p.2 ∧ p.2≤ n) (cross : ∀ p∈I,∀ q∈I,p.1≤ q.2) :
    ∃ X Y,Frame272 I n k X Y := by
  obtain ⟨a,ha,amax⟩ := I.exists_max_image Prod.fst ne
  obtain ⟨b,hb,bmin⟩ := I.exists_min_image Prod.snd ne
  have a₁ := rows a ha
  have b₁ := rows b hb
  have ordered := cross a ha b hb
  refine ⟨a.1-1,n-b.2,?_,⟨a,ha,by omega⟩,⟨b,hb,by omega⟩,by omega,by omega,by omega⟩
  intro p hp
  have bound := rows p hp
  have x : p.1≤ a.1 := amax p hp
  have y : b.2≤ p.2 := bmin p hp
  exact ⟨bound.1,by omega,by omega,bound.2.2,bound.2.1⟩

theorem frameCount272 {I : Finset (Nat×Nat)} {n k X Y : Nat} (fr : Frame272 I n k X Y) :
    (#I:ℚ)≤ clippedArea272 X Y (↑(n-1-k):ℚ)+(X:ℚ)+Y+1 := by
  let f (p : Nat×Nat) := (p.1-1,n-p.2)
  have inj : Set.InjOn f (↑I) := by
    intro p hp q hq e
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    change p.1-1=q.1-1 at a
    change n-p.2=n-q.2 at b
    have h := fr.frameRows272 p hp
    have j := fr.frameRows272 q hq
    exact Prod.ext (by omega) (by omega)
  have sub : I.image f⊆endpointPairs272 X Y (n-1-k) := by
    apply image_subset_iff.mpr
    intro p hp
    obtain ⟨l,x,y,u,z⟩ := fr.frameRows272 p hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by change p.1-1< X+1; omega),
      mem_range.mpr (by change n-p.2< Y+1; omega)⟩,?_⟩
    change p.1-1+(n-p.2)≤ n-1-k
    omega
  have r := card_le_card sub
  rw [card_image_of_injOn inj] at r
  exact (show (#I:ℚ)≤#(endpointPairs272 X Y (n-1-k)) by exact_mod_cast r).trans (latticeClip272 ..)

end OpenProofs.Lib.Erdos272Frame

end

section

/- Every crooked centered triple supplies a distinct surviving pair. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Family

namespace OpenProofs.Lib.Erdos272Three

noncomputable def survivingPairs272 (N c : Nat) (F : Finset (Finset Nat)) := by
  classical
  exact (availablePairs272 N c F).filter fun q => ∀ B∈F, c∉B → (q∩B).Nonempty

theorem tripleSurvivorCount272 {N c : Nat} {F C : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sub : C⊆F) (hc : ∀ S∈C, c∈S) (sz : ∀ S∈C, #S=3)
    (bad : ∀ S∈C, ¬progressionMember272 S) : #C ≤ #(survivingPairs272 N c F) := by
  classical
  have ok (S : C) : S.val.erase c ∈ survivingPairs272 N c F := by
    have hS := sub S.property
    have center := hc _ S.property
    apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      constructor
      · refine mem_powersetCard.mpr ⟨?_,by simp [card_erase_of_mem center,sz _ S.property]⟩
        exact erase_subset_erase _ (mem_powerset.mp (hf.1 hS))
      · intro P hP cp ap fits
        have full : S.val⊆P := by
          intro y hy
          by_cases e : y=c
          · simpa [e] using cp
          exact fits (mem_erase.mpr ⟨e,hy⟩)
        by_cases e : S.val=P
        · exact bad _ S.property (e ▸ ap)
        obtain ⟨l,hl,hap⟩ := hf.2 hS hP e
        exact bad _ S.property ⟨l,hl,by simpa [inter_eq_left.mpr full] using hap⟩
    · intro B hB no
      have ne : S.val≠B := fun e => no (e ▸ center)
      obtain ⟨y,_,ys,yb⟩ := meetDistinct272 hf hS hB ne
      have yn : y≠c := by intro e; subst y; exact no yb
      exact ⟨y,mem_inter.mpr ⟨mem_erase.mpr ⟨yn,ys⟩,yb⟩⟩
  let f (S : C) : survivingPairs272 N c F := ⟨S.val.erase c,ok S⟩
  apply card_le_card_of_injective (f:=f)
  intro S T he
  have h : S.val.erase c = T.val.erase c := congrArg Subtype.val he
  exact Subtype.ext (by simpa only [insert_erase (hc _ S.property),insert_erase (hc _ T.property)] using congrArg (insert c) h)

end OpenProofs.Lib.Erdos272Three

end

section

/- A near-extremal family must contain more than eight percent of N squared crooked sets. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272APSharp OpenProofs.Lib.Erdos272Family OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272FewCrooked

noncomputable def crookedFamily272 (F : Finset (Finset Nat)) : Finset (Finset Nat) := by
  classical
  exact F.filter fun S => ¬progressionMember272 S

theorem rootError272 {N : Nat} (hn : 1000000≤ N) : 1000*N.sqrt≤ N := by
  have low : 1000≤ N.sqrt := Nat.le_sqrt'.mpr hn
  exact (Nat.mul_le_mul_right _ low).trans (by simpa [pow_two] using Nat.sqrt_le' N)

theorem upperFewCrooked272 {N : Nat} (hn : 1000000≤ N) {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (few : 25*#(crookedFamily272 F) ≤ 2*N^2) : 2*#F≤ N^2 := by
  classical
  by_cases size : 2≤#F
  · let P := F.filter progressionMember272
    let C := crookedFamily272 F
    let A := P.filter fun S => 2≤#S
    let I := P.filter fun S => ¬2≤#S
    have subA : A⊆F := (filter_subset ..).trans (filter_subset ..)
    have subI : I⊆F := (filter_subset ..).trans (filter_subset ..)
    have h₁ := sharpProgressionCount272 (C:=A) (N:=N) (fun S hs => mem_powerset.mp (hf.1 (subA hs))) (by
      intro S hs T ht
      obtain ⟨x,_,h⟩ := meetsFamily272 hf size (subA hs) (subA ht)
      exact ⟨x,h⟩) (fun S hs => (mem_filter.mp hs).2)
      (fun S hs => (mem_filter.mp (mem_filter.mp hs).1).2)
    have hsmall : #I≤ N := smallSetsBound272 (fun S hs => mem_powerset.mp (hf.1 (subI hs))) (by
      intro S hs
      obtain ⟨x,_,hx,_⟩ := meetsFamily272 hf size (subI hs) (subI hs)
      have p := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
      have small : ¬2≤#S := (mem_filter.mp hs).2
      omega)
    have hF : #P+#C=#F := card_filter_add_card_filter_not _
    have hP : #A+#I=#P := card_filter_add_card_filter_not _
    have card : #F≤#A+N+#C := by omega
    have r : (1000:ℚ)*N.sqrt≤ N := by exact_mod_cast rootError272 hn
    have positive : (0:ℚ)≤ N := Nat.cast_nonneg _
    have rN := mul_le_mul_of_nonneg_left r positive
    have hN : (1000000:ℚ)≤ N := by exact_mod_cast hn
    have large := mul_le_mul_of_nonneg_right hN positive
    have fC : (25:ℚ)*#C≤2*(N:ℚ)^2 := by exact_mod_cast few
    have fF : (#F:ℚ)≤(#A:ℚ)+N+#C := by exact_mod_cast card
    exact_mod_cast (show (2:ℚ)*#F≤(N:ℚ)^2 by linarith only [h₁,rN,large,fC,fF])
  · have le : #F≤1 := by omega
    have b : 2≤ N^2 := by nlinarith only [hn,sq_nonneg (N:ℤ)]
    omega

end OpenProofs.Lib.Erdos272FewCrooked

end

section

/- Representing a family of intervals to the right of a specified point. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Family

namespace OpenProofs.Lib.Erdos272ActualIntervals

theorem actualIntervals272 {N c : Nat} {F Q : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sq : Q⊆F) (ne : Q.Nonempty)
    (seg : ∀ S : Q, ∃ t : Nat×Nat, c< t.1 ∧ t.1≤ t.2 ∧ t.2≤ N ∧ S.val=Icc t.1 t.2) :
    ∃ I : Finset (Nat×Nat), ∃ L R, #I=#Q ∧ (∀ t∈I,Icc t.1 t.2∈F) ∧
      (∀ t∈I,c< t.1 ∧ t.1≤ L ∧ R≤ t.2 ∧ t.2≤ N) ∧ L≤ R ∧
      (∃ t∈I,t.1=L) ∧ (∃ t∈I,t.2=R) := by
  classical
  let t (S : Q) := (seg S).choose
  have spec (S : Q) : c<(t S).1 ∧ (t S).1≤(t S).2 ∧ (t S).2≤ N ∧ S.val=Icc (t S).1 (t S).2 :=
    (seg S).choose_spec
  let I := Q.attach.image t
  have nc : I.Nonempty := ne.attach.image _
  have inj : Function.Injective t := fun S T eq => Subtype.ext ((spec S).2.2.2.trans
    ((congrArg (fun z : Nat×Nat => Icc z.1 z.2) eq).trans (spec T).2.2.2.symm))
  have same : #I=#Q := by simp [I,card_image_of_injective _ inj]
  have data (z) (hz : z∈I) : c< z.1 ∧ z.1≤ z.2 ∧ z.2≤ N ∧ Icc z.1 z.2 ∈ F := by
    obtain ⟨S,_,rfl⟩ := mem_image.mp hz
    obtain ⟨p,q,r,eq⟩ := spec S
    exact ⟨p,q,r,eq ▸ sq S.property⟩
  obtain ⟨a,ha,amax⟩ := I.exists_max_image Prod.fst nc
  obtain ⟨b,hb,bmin⟩ := I.exists_min_image Prod.snd nc
  have da := data a ha
  have db := data b hb
  have overlap : a.1≤ b.2 := by
    by_cases e : Icc a.1 a.2 = Icc b.1 b.2
    · have z : a.1∈Icc a.1 a.2 := mem_Icc.mpr ⟨le_rfl,da.2.1⟩
      exact (mem_Icc.mp (e ▸ z)).2
    obtain ⟨x,_,hs,ht⟩ := meetDistinct272 hf da.2.2.2 db.2.2.2 e
    exact (mem_Icc.mp hs).1.trans (mem_Icc.mp ht).2
  exact ⟨I,a.1,b.2,same,(fun z hz => (data z hz).2.2.2),
    (fun z hz => ⟨(data z hz).1,amax z hz,bmin z hz,(data z hz).2.2.1⟩),overlap,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩

end OpenProofs.Lib.Erdos272ActualIntervals

end

section

/- One-sided secant bounds on the clipped rectangle as its first side varies. -/

open OpenProofs.Lib.Erdos272Area

namespace OpenProofs.Lib.Erdos272Slopes

def falling272 (t m : ℚ) := min t (max 0 m)

theorem areaCut272 {x y m : ℚ} (_hx : 0≤ x) (hy : 0≤ y) (hm : 0≤ m) :
    let v := min y m
    clippedArea272 x y m =
      if x≤ m-v then x*v else (m*v-v^2/2)-(max 0 (m-x))^2/2 := by
  let v := min y m
  have vp : 0≤ v := le_min hy hm
  have vm : v≤ m := min_le_right ..
  change innerArea272 (min x m) v m=if x≤ m-v then x*v else _
  unfold innerArea272
  split_ifs with a
  · rw [min_eq_left (by linarith),max_eq_left (by linarith : x+v-m≤0)]; ring
  · by_cases xm : x≤ m
    · rw [min_eq_left xm,max_eq_right (by linarith : 0≤ x+v-m),max_eq_right (by linarith : 0≤ m-x)]; ring
    · rw [min_eq_right (by linarith),max_eq_right (by linarith : 0≤ m+v-m),max_eq_left (by linarith : m-x≤0)]; ring

theorem lateInterval272 {x z m : ℚ} (xz : x≤ z) :
    let a := max 0 (m-x)
    let b := max 0 (m-z)
    (z-x)*b≤(a^2-b^2)/2 ∧ (a^2-b^2)/2≤(z-x)*a := by
  by_cases left : m≤ x
  · rw [max_eq_left (by linarith : m-x≤0),max_eq_left (by linarith : m-z≤0)]
    norm_num
  rw [max_eq_right (by linarith : 0≤ m-x)]
  by_cases right : z≤ m
  · rw [max_eq_right (by linarith : 0≤ m-z)]
    constructor <;> nlinarith only [sq_nonneg (z-x)]
  · rw [max_eq_left (by linarith : m-z≤0)]
    constructor <;> nlinarith only [sq_nonneg (m-x),mul_nonneg (show 0≤ m-x by linarith) (show 0≤ z-m by linarith)]

theorem rectSlopes272 {x z y m : ℚ} (hx : 0≤ x) (xz : x≤ z) (hy : 0≤ y) (hm : 0≤ m) :
    (z-x)*falling272 (min y m) (m-z)≤ clippedArea272 z y m-clippedArea272 x y m ∧
    clippedArea272 z y m-clippedArea272 x y m≤(z-x)*falling272 (min y m) (m-x) := by
  let v := min y m
  have v₀ : 0≤ v := le_min hy hm
  have v₁ : v≤ m := min_le_right ..
  let h := m-v
  have cut (w : ℚ) (hp : 0≤ w) := areaCut272 hp hy hm
  rw [cut x hx,cut z (hx.trans xz)]
  change (z-x)*falling272 v (m-z)≤(if z≤ h then z*v else _)-(if x≤ h then x*v else _) ∧ _
  have before (w : ℚ) (hw : w≤ h) : falling272 v (m-w)=v := by
    unfold falling272
    exact min_eq_left ((by dsimp [h] at hw; linarith : v≤ m-w).trans (le_max_right ..))
  have after (w : ℚ) (hw : h≤ w) : falling272 v (m-w)=max 0 (m-w) :=
    min_eq_right (max_le v₀ (by dsimp [h] at hw; linarith))
  change _ ∧ (if z≤ h then z*v else _)-(if x≤ h then x*v else _)≤(z-x)*falling272 v (m-x)
  by_cases za : z≤ h
  · rw [if_pos za,if_pos (xz.trans za),before z za,before x (xz.trans za)]; constructor <;> linarith
  rw [if_neg za,after z (le_of_not_ge za)]
  by_cases xa : x≤ h
  · rw [if_pos xa,before x xa]
    have s := lateInterval272 (m:=m) (x:=h) (z:=z) (le_of_not_ge za)
    have hEq : max 0 (m-h)=v := by dsimp [h]; simp [v₀]
    dsimp only at s
    rw [hEq] at s
    have f := mul_le_mul_of_nonneg_left (show max 0 (m-z)≤ v from max_le v₀ (by dsimp [h] at za; linarith)) (sub_nonneg.mpr xa)
    dsimp only [h] at s f
    constructor <;> linarith only [s.1,s.2,f]
  · rw [if_neg xa,after x (le_of_not_ge xa)]
    have ⟨l,r⟩ := lateInterval272 (m:=m) xz
    constructor <;> linarith only [l,r]

end OpenProofs.Lib.Erdos272Slopes

end

section

/- Applying a branch to a family with a certified upper estimate and a uniform error. -/

open Filter Asymptotics Erdos272
open OpenProofs.Lib.Erdos272Main OpenProofs.Lib.Erdos272Interval
open OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272Values
open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Cover

namespace OpenProofs.Lib.Erdos272EnvelopeApplication

def boxScore272 (br : Nat) (b : CertBox272) (rule : LeafRule272) : ℚ :=
  1/2 + value272 (scoreTerms272 br b rule).areaTerm272 - value272 (scoreTerms272 br b rule).lossTerm272

def modeledSize272 (n size : Nat) (err : ℝ) : Prop :=
  ∃ br<6, ∃ p : Point272, Feasible272 br p ∧ InBox272 p (rootBox272 br) ∧
    ∀ b rule, InBox272 p b → leafOK272 br b rule=true →
      (size:ℝ) ≤ (boxScore272 br b rule : ℝ)*(n:ℝ)^2 + err

theorem absorbedEnvelope272 {n size : Nat} {err : ℝ} (modeled : modeledSize272 n size err)
    (noise : err≤(n:ℝ)^2/1000) : (size:ℝ) ≤ (n:ℝ)^2/2 := by
  obtain ⟨br,hb,p,hf,inside,upper⟩ := modeled
  obtain ⟨b,rule,hp,ok,strict⟩ := strictEnvelope272 hb hf inside
  have cap : boxScore272 br b rule ≤ (499/1000:ℚ) := by
    unfold boxScore272
    split at strict <;> linarith
  have realCap : (boxScore272 br b rule:ℝ) ≤ 499/1000 := by
    have cast : (boxScore272 br b rule:ℝ) ≤ ((499/1000:ℚ):ℝ) := Rat.cast_le.mpr cap
    simpa only [Rat.cast_div,Rat.cast_ofNat] using cast
  have bound := mul_le_mul_of_nonneg_right realCap (sq_nonneg (n:ℝ))
  linarith only [upper b rule hp ok,bound,noise]

theorem strongFromModeledCases272 (K : ℝ) (err : Nat → ℝ) (pos : 0≤ K)
    (noise : ∀ᶠ n : Nat in atTop, err n ≤ (n:ℝ)^2/1000)
    (cases : ∀ᶠ n : Nat in atTop, ∀ F : Finset (Finset Nat), IsArithInterSet n F →
      (F.card:ℝ)≤(n:ℝ)^2/2+K*n ∨ modeledSize272 n F.card (err n)) :
    (fun n ↦ (maxArithInterCard n - n^2/2 : ℝ)) =O[atTop] fun n : ℕ ↦ (n:ℝ) := by
  apply strongFromFamilyUpper272 K
  filter_upwards [noise,cases] with n h₁ h₂
  intro F hf
  rcases h₂ F hf with plain | model
  · exact plain
  · exact (absorbedEnvelope272 model h₁).trans (le_add_of_nonneg_right (mul_nonneg pos (Nat.cast_nonneg n)))

end OpenProofs.Lib.Erdos272EnvelopeApplication

end

section

/- Applying the positive-direction classification to either orientation. -/

open Finset OpenProofs.Lib.Erdos272OrientedCore OpenProofs.Lib.Erdos272ExceptionalPoint
open OpenProofs.Lib.Erdos272PrivatePairs OpenProofs.Lib.Erdos272Reflection
open OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272Orientation

def rightOptions272 (c d : Nat) : Finset Nat := {c+4*d,c+6*d,c-d,c-2*d}

theorem rightClass272 {S : Finset Nat} {c u w : Nat} (lt : c< u) (cs : c∈S) (ws : w∈S)
    (cw : c≠w) (size : 4≤#S) (near : ∀ x∈S,x≠c → Nat.dist c u ≤ Nat.dist c x)
    (bad : ¬progressionMember272 S) (miss : ¬fitsTriple272 S c u w)
    (others : ∀ x∈S,x≠w → fitsTriple272 S c u x) (both : ∀ x∈S,x≠u → fitsTriple272 S c x w) :
    w∈rightOptions272 c (u-c) := by
  let d := u-c
  have ed : c+d=u := by dsimp [d]; omega
  have hd : 0< d := by dsimp [d]; omega
  have dist : Nat.dist c u=d := Nat.dist_eq_sub_of_le lt.le
  rw [dist] at near
  have mo : ¬fitsTriple272 S c (c+d) w := ed ▸ miss
  have oth : ∀ x∈S,x≠w → fitsTriple272 S c (c+d) x := by simpa only [ed] using others
  have two : ∀ x∈S,x≠c+d → fitsTriple272 S c x w := by simpa only [ed] using both
  obtain ⟨b,hb,core⟩ := rightCore272 hd ws cs cw size near bad mo oth two
  simpa only [rightOptions272,mem_insert,mem_singleton] using exceptionalOffsets272 hd hb ws core near bad two

theorem mirrorFits272 {S : Finset Nat} {c u w M : Nat} (lim : ∀ x∈S,x≤ M)
    (cs : c∈S) (us : u∈S) (ws : w∈S) (distinct : c≠u ∨ c≠w) :
    fitsTriple272 S c u w ↔ fitsTriple272 (mirrorSet272 M S) (M-c) (M-u) (M-w) := by
  let T : Finset Nat := {c,u,w}
  have sub : T⊆S := by simpa only [T,insert_subset_iff,singleton_subset_iff] using And.intro cs (And.intro us ws)
  have two : 2≤#T := by
    rcases distinct with h|h
    · have sub₂ : ({c,u}:Finset Nat)⊆T := by simp [T,insert_subset_iff,singleton_subset_iff]
      simpa only [card_pair h] using card_le_card sub₂
    · have sub₂ : ({c,w}:Finset Nat)⊆T := by simp [T,insert_subset_iff,singleton_subset_iff]
      simpa only [card_pair h] using card_le_card sub₂
  have hn : T.Nonempty := ⟨c,by simp [T]⟩
  simpa only [fitsTriple272,T,mirrorSet272,image_insert,image_singleton] using reflectedHullGood272 lim sub hn two

def optionsAt272 (M c d : Nat) : Finset (Finset Nat) :=
  ((rightOptions272 c d).image (fun z => ({c+d,z}:Finset Nat))) ∪
  ((rightOptions272 (M-c) d).image (fun z => mirrorSet272 M {M-c+d,z}))

theorem classifiedPair272 {S : Finset Nat} {M c : Nat} (lim : ∀ x∈S,x≤ M) (cs : c∈S)
    (size : 4≤#S) (bad : ¬progressionMember272 S) (only : #(badPairs272 c S)≤1) :
    ∃ d∈Icc 1 M, ∃ q∈badPairs272 c S, q∈optionsAt272 M c d := by
  obtain ⟨u,us,w,ws,uc,near,miss⟩ := badPairNearest272 cs (by omega) bad
  have member := badPairMem272 cs us ws miss
  obtain ⟨oth,both⟩ := badPairUnique272 cs us ws miss only
  have cw : c≠w := by
    intro eq
    have no := ((mem_powersetCard.mp (mem_filter.mp member).1).1 (show w∈({u,w}:Finset Nat) by simp))
    exact (mem_erase.mp no).1 eq.symm
  have cM := lim _ cs
  have uM := lim _ us
  have wM := lim _ ws
  rcases lt_or_gt_of_ne uc with left|right
  · let r (x : Nat) := M-x
    let V := mirrorSet272 M S
    have here {x : Nat} (hx : x∈S) : r x∈V := mem_image.mpr ⟨x,hx,rfl⟩
    have dist {x y : Nat} (hx : x∈S) (hy : y∈S) : Nat.dist (r x) (r y)=Nat.dist x y := by
      have := lim x hx; have := lim y hy
      simp [r,Nat.dist]; omega
    have near' (y) (hy : y∈V) (ne : y≠r c) : Nat.dist (r c) (r u)≤ Nat.dist (r c) y := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [dist cs us,show Nat.dist (r c) (M-x)=Nat.dist c x from dist cs hx]
      exact near x hx (fun e => ne (e ▸ rfl))
    have no : ¬progressionMember272 V := by
      intro yes
      have h := mirrorProgression272 (M:=M) (S:=V) (fun x h => by obtain ⟨y,_,rfl⟩ := mem_image.mp h; exact Nat.sub_le ..) yes
      exact bad (by simpa only [progressionMember272,V,mirrorInvolution272 lim] using h)
    have rcw : r c≠r w := fun e => cw (by dsimp [r] at e; omega)
    have rm : ¬fitsTriple272 V (r c) (r u) (r w) := fun h => miss ((mirrorFits272 lim cs us ws (Or.inl uc.symm)).mpr h)
    have ro (y) (hy : y∈V) (ne : y≠r w) : fitsTriple272 V (r c) (r u) y := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mirrorFits272 lim cs us hx (Or.inl uc.symm)).mp (oth x hx (fun e => ne (e ▸ rfl)))
    have rb (y) (hy : y∈V) (ne : y≠r u) : fitsTriple272 V (r c) y (r w) := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mirrorFits272 lim cs hx ws (Or.inr cw)).mp (both x hx (fun e => ne (e ▸ rfl)))
    let d := r u-r c
    have lr : r c< r u := by dsimp [r]; omega
    have e : r c+d=r u := by dsimp [d]; omega
    have val := rightClass272 lr (here cs) (here ws) rcw (by simpa [V,mirrorCard272 lim] using size) near' no rm ro rb
    refine ⟨d,mem_Icc.mpr (by dsimp [d,r]; omega),{u,w},member,mem_union_right _ (mem_image.mpr ⟨r w,val,?_⟩)⟩
    change mirrorSet272 M {r c+d,r w}={u,w}
    rw [e]
    simp [mirrorSet272,r,Nat.sub_sub_self uM,Nat.sub_sub_self wM]
  · have val := rightClass272 right cs ws cw size near bad miss oth both
    exact ⟨u-c,mem_Icc.mpr (by omega),{u,w},member,mem_union_left _ (mem_image.mpr ⟨w,val,by rw [Nat.add_sub_of_le right.le]⟩)⟩

end OpenProofs.Lib.Erdos272Orientation

end

section

/- Summing the retained weights after recovering the side of each pair. -/

open Finset OpenProofs.Lib.Erdos272RowLabels OpenProofs.Lib.Erdos272Surplus
open OpenProofs.Lib.Erdos272SameSide OpenProofs.Lib.Erdos272StepPairs
open OpenProofs.Lib.Erdos272Occupied OpenProofs.Lib.Erdos272PairCoordinates

namespace OpenProofs.Lib.Erdos272WeightSum

def retainedWeight272 (l r s : ℚ) (side : Nat) := if side=0 then 1-l else if side=1 then 1-r else 1-s
def pairWeight272 (l r s : ℚ) (c : Nat) (q : Finset Nat) :=
  retainedWeight272 l r s (decodeOffsets272 c (endpoints272 q)).1

theorem pairWeightNonneg272 {l r s : ℚ} (test : weightTest272 l r s) (c : Nat) (q : Finset Nat) :
    0≤ pairWeight272 l r s c q := by
  obtain ⟨_,hl,_,hr,_,hs,_⟩ := test
  unfold pairWeight272 retainedWeight272
  split_ifs <;> linarith

theorem sumRowWeights272 (a b : Nat) (R : Finset (Nat×Nat)) (l r s : ℚ) :
    (∑ t∈rowPairs272 a b R, retainedWeight272 l r s t.1) =
      (1-l)*#(increasingCoprime272 a)+(1-r)*#(increasingCoprime272 b)+(1-s)*#(coveredCross272 a b R) := by
  have dis (i j : Nat) (h : i≠j) (S T : Finset (Nat×Nat)) : Disjoint ({i}×ˢS) ({j}×ˢT) := by
    apply disjoint_left.mpr
    intro p hs ht
    exact h ((mem_singleton.mp (mem_product.mp hs).1).symm.trans (mem_singleton.mp (mem_product.mp ht).1))
  unfold rowPairs272
  rw [sum_union (Finset.disjoint_union_left.mpr ⟨dis 0 2 (by decide) ..,dis 1 2 (by decide) ..⟩),
    sum_union (dis 0 1 (by decide) ..)]
  simp [retainedWeight272,mul_comm]
  ring

theorem weightTransport272 {α β : Type*} [DecidableEq β] {S : Finset α} {T : Finset β}
    (f : α → β) (inj : Set.InjOn f (↑S)) (fits : ∀ x∈S,f x∈T)
    (v : α→ℚ) (w : β→ℚ) (same : ∀ x∈S, v x=w (f x)) (pos : ∀ y∈T,0≤ w y) :
    (∑ x∈S,v x) ≤ ∑ y∈T,w y := by
  calc
    _ = ∑ x∈S,w (f x) := sum_congr rfl same
    _ = ∑ y∈S.image f,w y := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fits) (fun y hy _ => pos y hy)

end OpenProofs.Lib.Erdos272WeightSum

end

section

/- Counting a fixed centered step from the two actual endpoints. -/

open Finset OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272StepGeometry
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272StarShape OpenProofs.Lib.Erdos272Grid

namespace OpenProofs.Lib.Erdos272StarBounds

def radii272 (c d : Nat) (S : Finset Nat) := ((c-start272 S)/d,(endPoint272 S-c)/d)

theorem radiiSpec272 {S : Finset Nat} {c d : Nat} (big : 2≤#S) (ap : progressionMember272 S)
    (step : stride272 S=d) (cs : c∈S) :
    let p := radii272 c d S
    start272 S+p.1*d=c ∧ c+p.2*d=endPoint272 S ∧ p.1+p.2=#S-1 ∧ S=shapeSet272 c ⟨d,p.1,p.2⟩ := by
  let p := radii272 c d S
  obtain ⟨hd,grid,last⟩ := apFormat272 big ap
  obtain ⟨lc,cr,res⟩ := (apPoint272 big ap).mp cs
  have ne : S.Nonempty := ⟨c,cs⟩
  have endres := ((apPoint272 big ap).mp (endpointsIn272 ne).2).2.2
  rw [step] at hd res last endres grid
  have left := Nat.div_mul_cancel ((Nat.modEq_iff_dvd' lc).mp res)
  have right := Nat.div_mul_cancel ((Nat.modEq_iff_dvd' cr).mp (res.symm.trans endres))
  have ls : start272 S+p.1*d=c := by dsimp [p,radii272]; omega
  have rs : c+p.2*d=endPoint272 S := by dsimp [p,radii272]; omega
  have num : p.1+p.2=#S-1 := Nat.eq_of_mul_eq_mul_right hd (by rw [Nat.add_mul]; omega)
  refine ⟨ls,rs,num,?_⟩
  change S=natGrid272 (c-p.1*d) d (p.1+p.2+1)
  rwa [show c-p.1*d=start272 S by omega,show p.1+p.2+1=#S by omega]

theorem centeredCount272 {N c d h : Nat} {C : Finset (Finset Nat)} (hd : 0< d) (hc : c∈Icc 1 N)
    (big : ∀ S∈C,2≤#S) (ap : ∀ S∈C,progressionMember272 S)
    (data : ∀ S∈C,stride272 S=d ∧ c∈S ∧ S⊆Icc 1 N ∧ c+h≤ endPoint272 S) :
    (#C:ℚ)≤(↑(c-1):ℚ)*(↑(N-c+1-h):ℚ)/(d:ℚ)^2+2*(N:ℚ)/d+1 := by
  classical
  rcases C.eq_empty_or_nonempty with e|ne
  · rw [e,card_empty,Nat.cast_zero]; positivity
  obtain ⟨B,hb,bmin⟩ := C.exists_min_image (fun S => (radii272 c d S).2) ne
  let j := (radii272 c d B).2
  have spec (S) (hs : S∈C) := radiiSpec272 (big S hs) (ap S hs) (data S hs).1 (data S hs).2.1
  have ends (S) (hs : S∈C) : 1≤ start272 S ∧ endPoint272 S≤ N := by
    have h := endpointsIn272 (show S.Nonempty from ⟨c,(data S hs).2.1⟩)
    exact ⟨(mem_Icc.mp ((data S hs).2.2.1 h.1)).1,(mem_Icc.mp ((data S hs).2.2.1 h.2)).2⟩
  have lowest : h≤ j*d := by have w := (spec B hb).2.1; have y := (data B hb).2.2.2; change c+j*d=_ at w; omega
  let f (S : Finset Nat) := ((radii272 c d S).1,(radii272 c d S).2-j)
  have inj : Set.InjOn f (↑C) := by
    intro S hs T ht eq
    have a := congrArg Prod.fst eq; have b := congrArg Prod.snd eq
    change (radii272 c d S).1=(radii272 c d T).1 at a
    change (radii272 c d S).2-j=(radii272 c d T).2-j at b
    have l : j≤(radii272 c d S).2 := bmin _ hs
    have r : j≤(radii272 c d T).2 := bmin _ ht
    have v : (radii272 c d S).2=(radii272 c d T).2 := by omega
    exact (spec S hs).2.2.2.trans (by rw [a,v,←(spec T ht).2.2.2])
  have sub : C.image f⊆range ((c-1)/d+1) ×ˢ range ((N-c+1-h)/d+1) := by
    apply image_subset_iff.mpr
    intro S hs
    obtain ⟨ls,rs,_,_⟩ := spec S hs
    have en := ends S hs
    have jm : j≤(radii272 c d S).2 := bmin _ hs
    apply mem_product.mpr
    change (radii272 c d S).1∈range _ ∧ (radii272 c d S).2-j∈range _
    constructor <;> apply mem_range.mpr <;> apply Nat.lt_succ_of_le <;> apply (Nat.le_div_iff_mul_le hd).mpr
    · omega
    · rw [Nat.sub_mul]; omega
  have card := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_range,card_range] at card
  have real : (#C:ℚ)≤((↑((c-1)/d):ℚ)+1)*((↑((N-c+1-h)/d):ℚ)+1) := by exact_mod_cast card
  have ma : (↑((c-1)/d):ℚ)≤(↑(c-1):ℚ)/d := Nat.cast_div_le
  have mb : (↑((N-c+1-h)/d):ℚ)≤(↑(N-c+1-h):ℚ)/d := Nat.cast_div_le
  have prod := mul_le_mul (add_le_add_right ma 1) (add_le_add_right mb 1) (by positivity) (by positivity)
  have num : (↑(c-1):ℚ)+(↑(N-c+1-h):ℚ)≤2*N := by
    exact_mod_cast (show c-1+(N-c+1-h)≤2*N by obtain ⟨_,_⟩ := mem_Icc.mp hc; omega)
  have ratio := div_le_div_of_nonneg_right num (Nat.cast_nonneg (α:=ℚ) d)
  have final : ((↑(c-1):ℚ)/d+1)*((↑(N-c+1-h):ℚ)/d+1) =
      (↑(c-1):ℚ)*(↑(N-c+1-h):ℚ)/(d:ℚ)^2+((↑(c-1):ℚ)+(↑(N-c+1-h):ℚ))/d+1 := by
    field_simp [show (d:ℚ)≠0 by exact_mod_cast hd.ne']; ring
  linarith only [real,prod,final,ratio]

end OpenProofs.Lib.Erdos272StarBounds

end

section

/- Uniform square-root error in the number of crooked sets containing a fixed pair. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Divisors OpenProofs.Lib.Erdos272Codegree

namespace OpenProofs.Lib.Erdos272PairError

theorem divisorSquare272 {n N : Nat} (hn : n≠0) (hN : n≤ N) :
    n.divisors.card^2 ≤ 144*(N.sqrt+1) := by
  have h₁ := divisorFourth272 hn
  have h₂ := Nat.lt_succ_sqrt' N
  have hh : (n.divisors.card^2)^2 ≤ (144*(N.sqrt+1))^2 := by
    calc
      _ = n.divisors.card^4 := by ring
      _ ≤ 20736*N := h₁.trans (Nat.mul_le_mul_left _ hN)
      _ ≤ 20736*(N.sqrt+1)^2 := Nat.mul_le_mul_left _ h₂.le
      _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp hh

theorem pairSquareRoot272 {N a b : Nat} (hab : a< b) (hbN : b≤ N) {F C : Finset (Finset Nat)}
    (hf : IsArithInterSet N F) (subC : C⊆F) (ha : ∀ S∈C, a∈S) (hb : ∀ S∈C, b∈S)
    (bad : ∀ S∈C, ¬∃ l>0, (S : Set Nat).IsAPOfLength l) : #C ≤ N + 432*(N.sqrt+1) := by
  have h := pairCensus272 hab hf subC ha hb bad
  have he := divisorSquare272 (n:=b-a) (N:=N) (by omega) (by omega)
  omega

end OpenProofs.Lib.Erdos272PairError

end

section

/- Optimizing the cost of a late right start together with the step-one rectangle. -/

open OpenProofs.Lib.Erdos272Area OpenProofs.Lib.Erdos272Slopes

namespace OpenProofs.Lib.Erdos272JointStart

def chargedArea272 (x y m t s : ℚ) := clippedArea272 x y m-t*max 0 (x-s)

theorem chargeWithin272 {p z y m t s : ℚ} (p₀ : 0≤ p) (pz : p≤ z) (y₀ : 0≤ y) (m₀ : 0≤ m)
    (sp : s≤ p) (t₀ : 0≤ t) :
    (t≤ min y m → z≤ m-t → chargedArea272 p y m t s≤ chargedArea272 z y m t s) ∧
    ((min y m≤ t ∨ m-t≤ p) → chargedArea272 z y m t s≤ chargedArea272 p y m t s) := by
  have ⟨lo,hi⟩ := rectSlopes272 p₀ pz y₀ m₀
  unfold chargedArea272
  rw [max_eq_right (sub_nonneg.mpr sp),max_eq_right (sub_nonneg.mpr (sp.trans pz))]
  constructor
  · intro ty tz
    have le : t≤ falling272 (min y m) (m-z) := le_min ty ((by linarith : t≤ m-z).trans (le_max_right ..))
    have scaled := mul_le_mul_of_nonneg_left le (sub_nonneg.mpr pz)
    linarith only [scaled,lo]
  · intro h
    have le : falling272 (min y m) (m-p)≤ t := by
      rcases h with b|b
      · exact (min_le_left ..).trans b
      · exact (min_le_right ..).trans (max_le t₀ (by linarith))
    have scaled := mul_le_mul_of_nonneg_left le (sub_nonneg.mpr pz)
    linarith only [scaled,hi]

theorem chargeMaximum272 {x X y m t s : ℚ} (hx : 0≤ x) (xx : x≤ X) (hy : 0≤ y) (hm : 0≤ m)
    (ht : 0≤ t) (hs : 0≤ s) :
    let x₀ := min X s
    let u := if t≤ min y m then min X (max x₀ (max 0 (m-t))) else x₀
    chargedArea272 x y m t s≤ chargedArea272 u y m t s := by
  let x₀ := min X s
  let u := min X (max x₀ (max 0 (m-t)))
  have X₀ := hx.trans xx
  by_cases small : X≤ s
  · have e : x₀=X := min_eq_left small
    have uX : u=X := min_eq_left (e ▸ le_max_left x₀ (max 0 (m-t)))
    change _≤ chargedArea272 (if t≤ min y m then u else x₀) y m t s
    simp only [uX,e,ite_self,chargedArea272,max_eq_left (sub_nonpos.mpr small),
      max_eq_left (sub_nonpos.mpr (xx.trans small)),mul_zero,sub_zero]
    exact clippedAreaMono272 hx hy hm xx le_rfl le_rfl
  have sx : s≤ X := le_of_not_ge small
  have base : x₀=s := min_eq_right sx
  let v := max x s
  have sv : s≤ v := le_max_right ..
  have v₀ : 0≤ v := hs.trans sv
  have vX : v≤ X := max_le xx sx
  have prev : chargedArea272 x y m t s≤ chargedArea272 v y m t s := by
    by_cases xs : x≤ s
    · have vs : v=s := max_eq_right xs
      simp only [vs,chargedArea272,max_eq_left (sub_nonpos.mpr xs),sub_self,max_self,mul_zero,sub_zero]
      exact clippedAreaMono272 hx hy hm xs le_rfl le_rfl
    · rw [show v=x from max_eq_left (le_of_not_ge xs)]
  apply prev.trans
  change _≤ chargedArea272 (if t≤ min y m then u else x₀) y m t s
  by_cases cut : t≤ min y m
  · rw [if_pos cut]
    have su : s≤ u := le_min sx (base ▸ le_max_left x₀ _)
    have u₀ := hs.trans su
    by_cases vu : v≤ u
    · by_cases tiny : m-t≤ s
      · have eq : u=s := by dsimp [u]; rw [base,max_eq_left (max_le hs tiny),min_eq_right sx]
        have eqv : v=s := le_antisymm (vu.trans_eq eq) sv
        rw [eq,eqv]
      · have mt : s≤ m-t := le_of_not_ge tiny
        have um : u≤ m-t := (min_le_right ..).trans (max_le (base ▸ mt) (max_le (hs.trans mt) le_rfl))
        exact (chargeWithin272 v₀ vu hy hm sv ht).1 cut um
    · have uv := le_of_not_ge vu
      have low : m-t≤ u := by
        by_contra! h
        have high : min X (max x₀ (max 0 (m-t)))< m-t := h
        rcases le_total X (max x₀ (max 0 (m-t))) with e|e
        · have ux : u=X := min_eq_left e
          exact vu (vX.trans_eq ux.symm)
        · rw [min_eq_right e] at high
          linarith [le_max_right x₀ (max 0 (m-t)),le_max_right 0 (m-t)]
      exact (chargeWithin272 u₀ uv hy hm su ht).2 (Or.inr low)
  · rw [if_neg cut,base]
    exact (chargeWithin272 hs sv hy hm le_rfl ht).2 (Or.inl (le_of_not_ge cut))

theorem chargeCoarse272 {x X y m t s : ℚ} (hx : 0≤ x) (xx : x≤ X) (hy : 0≤ y) (hm : 0≤ m) (hs : 0≤ s) :
    chargedArea272 x y m t s≤ clippedArea272 (min X s) y m+max 0 (y-t)*max 0 (X-s) := by
  by_cases small : x≤ s
  · have a := clippedAreaMono272 hx hy hm (le_min xx small) le_rfl le_rfl
    unfold chargedArea272
    rw [max_eq_left (sub_nonpos.mpr small),mul_zero,sub_zero]
    exact a.trans (le_add_of_nonneg_right (mul_nonneg (le_max_left ..) (le_max_left ..)))
  have sx := le_of_not_ge small
  rw [min_eq_right (sx.trans xx),max_eq_right (sub_nonneg.mpr (sx.trans xx))]
  unfold chargedArea272
  rw [max_eq_right (sub_nonneg.mpr sx)]
  have a := (rectSlopes272 hs sx hy hm).2
  have b := mul_le_mul_of_nonneg_left ((min_le_left ..).trans (min_le_left y m) :
    falling272 (min y m) (m-s)≤ y) (sub_nonneg.mpr sx)
  have h := mul_le_mul (le_max_right 0 (y-t)) (sub_le_sub_right xx s) (sub_nonneg.mpr sx) (le_max_left ..)
  unfold falling272 at a
  linarith only [a,b,h]

end OpenProofs.Lib.Erdos272JointStart

end

section

/- Counting two private pairs per larger crooked member, with a linear exception. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Hull
open OpenProofs.Lib.Erdos272PrivatePairs OpenProofs.Lib.Erdos272Orientation
open OpenProofs.Lib.Erdos272AP

namespace OpenProofs.Lib.Erdos272SecondCount

theorem sizeOptions272 (M c d : Nat) : #(optionsAt272 M c d)≤8 := by
  have four (a : Nat) : #(rightOptions272 a d)≤4 := by
    let x := a+4*d
    let y := a+6*d
    let z := a-d
    let w := a-2*d
    have p := card_insert_le z ({w}:Finset Nat)
    have q := card_insert_le y ({z,w}:Finset Nat)
    have r := card_insert_le x ({y,z,w}:Finset Nat)
    change #({x,y,z,w}:Finset Nat)≤4
    rw [card_singleton] at p
    omega
  exact (card_union_le ..).trans (Nat.add_le_add ((card_image_le).trans (four c)) ((card_image_le).trans (four (M-c))))

theorem sparseExceptions272 {N c : Nat} {F E : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sub : E⊆F) (cent : ∀ S∈E,c∈S) (bad : ∀ S∈E,¬progressionMember272 S)
    (large : ∀ S∈E,4≤#S) (only : ∀ S∈E,#(badPairs272 c S)≤1) : #E≤8*N := by
  let V := (Icc 1 N).biUnion (optionsAt272 N c)
  have bound : #V≤8*N := by
    have step := sum_le_sum (s:=Icc 1 N) (f:=fun d => #(optionsAt272 N c d)) (g:=fun _ => 8)
      (fun d _ => sizeOptions272 N c d)
    have num : #(Icc 1 N)=N := by simp [Nat.card_Icc]
    simpa only [sum_const,Nat.nsmul_eq_mul,num,Nat.mul_comm N 8] using card_biUnion_le.trans step
  have existsQ (S : E) : ∃ q∈badPairs272 c S.val,q∈V := by
    have lim (x) (hx : x∈S.val) := (mem_Icc.mp (mem_powerset.mp (hf.1 (sub S.property)) hx)).2
    obtain ⟨d,hd,q,hq,hv⟩ := classifiedPair272 lim (cent _ S.property) (large _ S.property)
      (bad _ S.property) (only _ S.property)
    exact ⟨q,hq,mem_biUnion.mpr ⟨d,hd,hv⟩⟩
  let f (S : E) : V := ⟨(existsQ S).choose,(existsQ S).choose_spec.2⟩
  have root (S : E) : insert c (f S).val⊆S.val := insert_subset_iff.mpr ⟨cent _ S.property,
    (mem_powersetCard.mp (mem_filter.mp (existsQ S).choose_spec.1).1).1.trans (erase_subset ..)⟩
  apply (card_le_card_of_injective (f:=f) ?_).trans bound
  intro S T heq
  apply Subtype.ext
  exact privateWitness272 hf _ (sub S.property) (sub T.property) (root S)
    (by rw [heq]; exact root T) (mem_filter.mp (existsQ S).choose_spec.1).2

theorem secondPrivateCount272 {N c : Nat} {F C : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sub : C⊆F) (cent : ∀ S∈C,c∈S) (bad : ∀ S∈C,¬progressionMember272 S) :
    #C + #(C.filter (fun S => 4≤#S)) ≤ #(availablePairs272 N c F)+8*N := by
  classical
  let L := C.filter (fun S => 4≤#S)
  let E := L.filter (fun S => #(badPairs272 c S)≤1)
  let B := L.filter (fun S => ¬#(badPairs272 c S)≤1)
  have subL : L⊆C := filter_subset ..
  have subE : E⊆C := (filter_subset ..).trans subL
  have exceptions := sparseExceptions272 hf (subE.trans sub) (fun S hs => cent S (subE hs))
    (fun S hs => bad S (subE hs)) (fun _ hs => (mem_filter.mp (mem_filter.mp hs).1).2)
    (fun _ hs => (mem_filter.mp hs).2)
  have part : #E+#B=#L := card_filter_add_card_filter_not _
  have per (S) (hs : S∈C) : 1+(if S∈B then 1 else 0)≤#(badPairs272 c S) := by
    by_cases good : S∈B
    · have gt := (mem_filter.mp good).2
      simpa [good] using (show 2≤#(badPairs272 c S) by omega)
    have size : 2≤#S := by
      by_contra! small
      exact bad S hs (smallIntersectionAP272 (card_pos.mpr ⟨c,cent S hs⟩) (by omega))
    obtain ⟨u,us,w,ws,_,_,miss⟩ := badPairNearest272 (cent S hs) size (bad S hs)
    have pos := card_pos.mpr (show (badPairs272 c S).Nonempty from ⟨_,badPairMem272 (cent S hs) us ws miss⟩)
    simpa [good] using pos
  have cnt := (sum_le_sum per).trans (badPairBudget272 hf sub cent bad)
  have split : C.filter (fun S => S∈B)=B := by
    ext S; exact mem_filter.trans (and_iff_right_of_imp fun h => subL (mem_filter.mp h).1)
  simp only [sum_add_distrib,sum_const,nsmul_one,sum_boole,split,Nat.cast_id] at cnt
  change #C+#L≤_
  omega

end OpenProofs.Lib.Erdos272SecondCount

end

section

/- A linear-error upper bound for every family with a common vertex. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Occupied
open OpenProofs.Lib.Erdos272StarShape OpenProofs.Lib.Erdos272PairCoordinates
open OpenProofs.Lib.Erdos272RowLabels OpenProofs.Lib.Erdos272Surplus OpenProofs.Lib.Erdos272Family

open OpenProofs.Lib.Erdos272WeightSum

namespace OpenProofs.Lib.Erdos272PureStar

theorem starredWeighted272 {N c : Nat} {F P : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sub : P⊆F) (cp : ∀ S∈P, c∈S) (large : ∀ S∈P, 2≤#S) (aps : ∀ S∈P, progressionMember272 S)
    {l r s : ℚ} (test : weightTest272 l r s) :
    (#P:ℚ) ≤ (∑ q∈occupied272 N c F, pairWeight272 l r s c q) + 4000004000001*N := by
  classical
  have witness (S : P) := starShapeExists272 (mem_powerset.mp (hf.1 (sub S.property)))
    (cp _ S.property) (large _ S.property) (aps _ S.property)
  let shape (S : P) := (witness S).choose
  have spec (S : P) : 0<(shape S).shapeStep272 ∧ (shape S).shapeStep272≤ N ∧
      (shape S).shapeLeft272*(shape S).shapeStep272≤ c ∧ S.val=shapeSet272 c (shape S) := (witness S).choose_spec
  let G := P.attach.image shape
  have inj : Function.Injective shape := fun S T h => Subtype.ext ((spec S).2.2.2.trans
    ((congrArg (shapeSet272 c) h).trans (spec T).2.2.2.symm))
  have gc : #G=#P := by simp [G,card_image_of_injective _ inj]
  have origin (v) (hv : v∈G) : ∃ S : P, shape S=v := by
    obtain ⟨S,_,e⟩ := mem_image.mp hv
    exact ⟨S,e⟩
  let D := Icc 1 N
  let step := StarShape272.shapeStep272
  let R (d : Nat) := (G.filter fun v => step v=d).image fun v => (v.shapeLeft272,v.shapeRight272)
  have cardR (d : Nat) : #(R d)=#(G.filter fun v => step v=d) := by
    apply card_image_of_injOn
    intro v hv w hw h
    have sd := (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
    obtain ⟨vd,va,vb⟩ := v
    obtain ⟨wd,wa,wb⟩ := w
    change vd=wd at sd
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    change va=wa at a
    change vb=wb at b
    congr
  have total : #P=∑ d∈D,#(R d) := by
    rw [←gc]
    simp_rw [cardR]
    apply card_eq_sum_card_fiberwise
    intro v hv
    obtain ⟨S,rfl⟩ := origin v hv
    exact mem_Icc.mpr ⟨(spec S).1,(spec S).2.1⟩
  let U := occupied272 N c F
  let Q (d : Nat) := U.filter fun q => pairStep272 c q=d
  let W := pairWeight272 l r s c
  have per (d) (hd : d∈D) : (↑(#(R d)):ℚ) ≤ (∑ q∈Q d,W q)+4000004000001 := by
    rcases (R d).eq_empty_or_nonempty with empty|hn
    · have nonneg : (0:ℚ)≤∑ q∈Q d,W q := sum_nonneg fun q _ => pairWeightNonneg272 test c q
      simpa only [empty,card_empty,Nat.cast_zero] using (by linarith : (0:ℚ)≤(∑ q∈Q d,W q)+4000004000001)
    let a := (R d).sup Prod.fst
    let b := (R d).sup Prod.snd
    have bound : R d⊆range (a+1)×ˢrange (b+1) := fun v hv => mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup hv)),mem_range.mpr (Nat.lt_succ_of_le (le_sup hv))⟩
    have actual (v) (hv : v∈R d) : v.1*d≤ c ∧ shapeSet272 c ⟨d,v.1,v.2⟩∈F ∧
        progressionMember272 (shapeSet272 c ⟨d,v.1,v.2⟩) := by
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      obtain ⟨wg,wd⟩ := mem_filter.mp hw
      obtain ⟨S,rfl⟩ := origin _ wg
      change (shape S).shapeStep272=d at wd
      subst d
      have eq := (spec S).2.2.2
      exact ⟨(spec S).2.2.1,eq ▸ sub S.property,eq ▸ aps S.val S.property⟩
    obtain ⟨v,hv,av⟩ := (R d).exists_mem_eq_sup hn Prod.fst
    obtain ⟨w,hw,bw⟩ := (R d).exists_mem_eq_sup hn Prod.snd
    let L := rowPairs272 a b (R d)
    have decode (t : L) := rowWitness272 (mem_Icc.mp hd).1 hf actual ⟨v,hv,av.symm⟩ ⟨w,hw,bw.symm⟩ t.property
    let f := pairForLabel272 c d
    have inject : Set.InjOn f (↑L) := by
      intro t ht u hu eq
      have h := congrArg (fun q => decodeOffsets272 c (endpoints272 q)) eq
      rw [(decode ⟨t,ht⟩).2,(decode ⟨u,hu⟩).2] at h
      exact congrArg (fun p : Nat×Nat×Nat×Nat => (p.1,p.2.2)) h
    have pack := weightTransport272 (T:=Q d) f inject (fun t ht => mem_filter.mpr
      ⟨(decode ⟨t,ht⟩).1,congrArg (fun p : Nat×Nat×Nat×Nat => p.2.1) (decode ⟨t,ht⟩).2⟩)
      (fun t => retainedWeight272 l r s t.1) W (by
        intro t ht
        change retainedWeight272 l r s t.1=retainedWeight272 l r s (decodeOffsets272 c (endpoints272 (f t))).1
        rw [(decode ⟨t,ht⟩).2]) (fun q _ => pairWeightNonneg272 test c q)
    rw [show (∑ t∈L,retainedWeight272 l r s t.1)=_ from sumRowWeights272 a b (R d) l r s] at pack
    linarith only [stepSurplus272 a b bound test,pack]
  rw [total,Nat.cast_sum]
  have budget := sum_le_sum per
  have sumQ : (∑ d∈D,∑ q∈Q d,W q)≤∑ q∈U,W q := by
    rw [show (∑ d∈D,∑ q∈Q d,W q)=(∑ q∈U.filter (fun q => pairStep272 c q∈D),W q) from
      sum_fiberwise_eq_sum_filter ..]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun q _ _ => pairWeightNonneg272 test c q)
  have countD : #D=N := by simp [D,Nat.card_Icc]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,countD] at budget
  change (∑ d∈D,(↑(#(R d)):ℚ)) ≤ (∑ q∈U,W q) + 4000004000001*N
  linarith only [budget,sumQ]

theorem starredPopulation272 {N c : Nat} {F P : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sub : P⊆F) (cp : ∀ S∈P, c∈S) (large : ∀ S∈P, 2≤#S) (aps : ∀ S∈P, progressionMember272 S) :
    #P ≤ #(occupied272 N c F) + 4000004000001*N := by
  have h := starredWeighted272 hf sub cp large aps (l:=0) (r:=0) (s:=0) (by norm_num [weightTest272])
  have eq (q : Finset Nat) : pairWeight272 0 0 0 c q=1 := by
    unfold pairWeight272 retainedWeight272
    split_ifs <;> norm_num
  simp only [eq,sum_const,nsmul_one] at h
  exact_mod_cast h

theorem centeredFamilyUpper272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (center : ∀ S∈F, c∈S) : (F.card:ℝ) ≤ (N:ℝ)^2/2+4000004000002*N := by
  classical
  let P := F.filter progressionMember272
  let C := F.filter fun S => ¬progressionMember272 S
  let A := P.filter fun S => 2≤#S
  let I := P.filter fun S => ¬2≤#S
  have subA : A⊆F := (filter_subset ..).trans (filter_subset ..)
  have subI : I⊆F := (filter_subset ..).trans (filter_subset ..)
  have subC : C⊆F := filter_subset ..
  have large := starredPopulation272 (c:=c) hf subA (fun S hs => center S (subA hs))
    (fun S hs => (mem_filter.mp hs).2) (fun S hs => (mem_filter.mp (mem_filter.mp hs).1).2)
  have small := smallSetsBound272 (C:=I) (N:=N) (fun S hs => mem_powerset.mp (hf.1 (subI hs))) (by
    intro S hs
    have h₁ := card_pos.mpr (show S.Nonempty from ⟨c,center S (subI hs)⟩)
    have h₂ : ¬2≤#S := (mem_filter.mp hs).2
    omega)
  have crooked := centeredUnusedCount272 hf subC (fun S hs => center S (subC hs)) (fun S hs => (mem_filter.mp hs).2)
  have hF : #P+#C=#F := card_filter_add_card_filter_not _
  have hP : #A+#I=#P := card_filter_add_card_filter_not _
  have partition := usedAndFree272 N c F
  have k : #((Icc 1 N).erase c)≤ N := by simpa [Nat.card_Icc] using card_le_card (erase_subset c (Icc 1 N))
  have comb := Nat.choose_le_choose 2 k
  have final : #F≤ N.choose 2+4000004000002*N := by omega
  have cast : (#F:ℝ) ≤ ↑(N.choose 2)+4000004000002*(N:ℝ) := by exact_mod_cast final
  rw [Nat.cast_choose_two] at cast
  linarith [Nat.cast_nonneg (α:=ℝ) N]

end OpenProofs.Lib.Erdos272PureStar

end

section

/- Counting short centered progressions above a lower endpoint constraint. -/

open Finset OpenProofs.Lib.Erdos272StarBounds OpenProofs.Lib.Erdos272Star
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272Rectangle

namespace OpenProofs.Lib.Erdos272ShortStars

theorem shortStarCount272 {c d h k : Nat} {C : Finset (Finset Nat)} (hd : 0< d)
    (big : ∀ S∈C,2≤#S) (ap : ∀ S∈C,progressionMember272 S)
    (data : ∀ S∈C,stride272 S=d ∧ c∈S ∧ c+h≤ endPoint272 S ∧ #S-1≤ k) :
    (#C:ℚ)≤(max 0 ((k:ℚ)-(h:ℚ)/d))^2/2+2*k+1 := by
  classical
  rcases C.eq_empty_or_nonempty with e|ne
  · rw [e,card_empty,Nat.cast_zero]; positivity
  obtain ⟨B,hb,bmin⟩ := C.exists_min_image (fun S => (radii272 c d S).2) ne
  let j := (radii272 c d B).2
  let f (S : Finset Nat) := ((radii272 c d S).1,(radii272 c d S).2-j)
  have spec (S) (hs : S∈C) := radiiSpec272 (big S hs) (ap S hs) (data S hs).1 (data S hs).2.1
  have jlo (S) (hs : S∈C) : j≤(radii272 c d S).2 := bmin S hs
  have hj : h≤ j*d := by have a := (spec B hb).2.1; have b := (data B hb).2.2.1; change c+j*d=_ at a; omega
  have jk : j≤ k := by have a := (spec B hb).2.2.1; have b := (data B hb).2.2.2; change _+j=_ at a; omega
  have inj : Set.InjOn f (↑C) := by
    intro S hs T ht eq
    have a := congrArg Prod.fst eq; have b := congrArg Prod.snd eq
    change (radii272 c d S).1=(radii272 c d T).1 at a
    change (radii272 c d S).2-j=(radii272 c d T).2-j at b
    have p := jlo S hs; have q := jlo T ht
    have r : (radii272 c d S).2=(radii272 c d T).2 := by omega
    exact (spec S hs).2.2.2.trans (by rw [a,r,←(spec T ht).2.2.2])
  let m := k-j
  have sub : C.image f⊆endpointPairs272 m m m := by
    apply image_subset_iff.mpr
    intro S hs
    have b := (spec S hs).2.2.1
    have c₁ := (data S hs).2.2.2
    have j₁ := jlo S hs
    have lim : (f S).1+(f S).2≤ m := by dsimp only [f,m]; omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,lim⟩
  have bound := card_le_card sub
  rw [card_image_of_injOn inj] at bound
  have area := endpointAreaUpper272 (x:=m) (y:=m) le_rfl le_rfl
  rw [show m+m-m=m by omega] at area
  have below : (h:ℚ)/d≤ j := (div_le_iff₀ (show (0:ℚ)< d by exact_mod_cast hd)).mpr (by exact_mod_cast hj)
  have mi : (m:ℚ)=(k:ℚ)-j := Nat.cast_sub jk
  have ratio : (m:ℚ)≤ max 0 ((k:ℚ)-(h:ℚ)/d) := le_trans (show (m:ℚ)≤(k:ℚ)-(h:ℚ)/d by linarith only [below,mi]) (le_max_right ..)
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) ratio 2
  have b : (#C:ℚ)≤#(endpointPairs272 m m m) := by exact_mod_cast bound
  linarith only [b,area,sq,mi,Nat.cast_nonneg (α:=ℚ) j]

end OpenProofs.Lib.Erdos272ShortStars

end

section

/- Counting large crooked members and recognizing long arithmetic progressions as intervals. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272DistinctPairs OpenProofs.Lib.Erdos272Incidence
open OpenProofs.Lib.Erdos272Codegree OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Hull
open OpenProofs.Lib.Erdos272Grid OpenProofs.Lib.Erdos272Progressions

namespace OpenProofs.Lib.Erdos272LongMembers

theorem largeCrookedCount272 {N : Nat} {F C : Finset (Finset Nat)} (hn : 4≤ N)
    (hf : IsArithInterSet N F) (sub : C⊆F) (bad : ∀ S∈C,¬progressionMember272 S)
    (large : ∀ S∈C,N≤2*#S) : #C≤497672*N := by
  let U := Icc 1 N
  have cardU : #U=N := by simp [U,Nat.card_Icc]
  have co {x y : Nat} (lx : x∈U) (ly : y∈U) (xy : x< y) : #(jointly272 C x y)≤62209*N :=
    pairLinear272 xy (mem_Icc.mp ly).2 hf ((filter_subset ..).trans sub)
      (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
      (fun S hs => bad S (mem_filter.mp hs).1)
  have budget := orderedBudget272 (U:=U) (C:=C) (62209*N) (fun S hs => mem_powerset.mp (hf.1 (sub hs))) (by
    intro x hx y hy ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact co hx hy lt
    have eq : jointly272 C x y=jointly272 C y x := by ext S; simp [jointly272,and_comm]
    rw [eq]
    exact co hy hx lt)
  rw [cardU] at budget
  have small (S) (hs : S∈C) : N^2≤8*(#S*(#S-1)) := by
    have hv := large S hs
    have k : 2≤#S := by omega
    have p := Nat.pow_le_pow_left hv 2
    have t : #S-1+1=#S := by omega
    have d := Nat.mul_le_mul_left (#S) (show #S≤2*(#S-1) by omega)
    nlinarith only [p,d]
  have push := sum_le_sum small
  simp only [sum_const,Nat.nsmul_eq_mul,←mul_sum] at push
  have upper := Nat.mul_le_mul_left 8 budget
  have h := Nat.mul_le_mul_right (62209*N) (Nat.mul_le_mul_left N (Nat.sub_le N 1))
  have final : #C*N^2≤(497672*N)*N^2 := by
    calc
      #C*N^2 ≤ 8*(∑ S∈C,#S*(#S-1)) := push
      _ ≤ 8*(N*(N-1)*(62209*N)) := upper
      _ ≤ 8*(N*N*(62209*N)) := Nat.mul_le_mul_left 8 h
      _ = 497672*N*N^2 := by ring
  exact Nat.le_of_mul_le_mul_right final (Nat.pow_pos (by omega))

theorem longInterval272 {N : Nat} {S : Finset Nat} (sub : S⊆Icc 1 N)
    (ap : progressionMember272 S) (hn : 4≤ N) (long : N+2≤2*#S) :
    ∃ a b, 1≤ a ∧ a≤ b ∧ b≤ N ∧ S=Icc a b := by
  have big : 2≤#S := by omega
  have ne : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' ne
  let b := S.max' ne
  let d := hullStep272 S ne
  let k := (b-a)/d
  have hd : 0< d := positiveHullStep272 ne big
  have ha := (mem_Icc.mp (sub (S.min'_mem ne))).1
  have hb := (mem_Icc.mp (sub (S.max'_mem ne))).2
  have ab : a≤ b := S.min'_le_max' ne
  have grid : S=natGrid272 a d (k+1) := by
    rw [←hullGrid272 ne big]
    exact Subset.antisymm (subsetHull272 ..) ((setIsAPIffHull272 ne big).mp ap)
  have card : #S=k+1 := by rw [grid,gridCard272 hd]
  have cap : k*d≤ b-a := Nat.div_mul_le_self ..
  have step : d=1 := by
    by_contra! h
    have m := Nat.mul_le_mul_left k (show 2≤ d by omega)
    change 1≤ a at ha
    change b≤ N at hb
    omega
  refine ⟨a,b,ha,ab,hb,?_⟩
  rw [grid,step]
  have ek : k=b-a := by simp [k,step]
  ext x
  simp only [natGrid272,mem_image,mem_range,mul_one,mem_Icc]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · rintro ⟨lo,hi⟩; exact ⟨x-a,by omega,by omega⟩

end OpenProofs.Lib.Erdos272LongMembers

end

section

/- Both translated rectangular counts, uniformly in the translation distance. -/

open Finset OpenProofs.Lib.Erdos272SieveShift OpenProofs.Lib.Erdos272SmallSieve
open OpenProofs.Lib.Erdos272OddCounts OpenProofs.Lib.Erdos272PairError OpenProofs.Lib.Erdos272SieveCounts
open OpenProofs.Lib.Erdos272Sieve

namespace OpenProofs.Lib.Erdos272ShiftedBox

def shiftedBad272 (f : Nat → Nat) (a t b : Nat) :=
  ((Ioc 0 a) ×ˢ (Ioc t (t+b))).filter fun q => ¬(f q.1).Coprime q.2

theorem shiftedCensus272 (f : Nat → Nat) {a : Nat} (bounded : ∀ x∈Ioc 0 a,0< f x ∧ f x≤ a) (t b : Nat) :
    #(shiftedBad272 f a t b) ≤ #(shiftedBad272 f a 0 b)+a*(144*(a.sqrt+1)) := by
  classical
  have byRow (v : Nat) : #(shiftedBad272 f a v b)=
      ∑ x∈Ioc 0 a,#((Ioc v (v+b)).filter (fun y => ¬(f x).Coprime y)) := by
    simp only [shiftedBad272,card_filter,sum_product]
  have row (x) (hx : x∈Ioc 0 a) : #((Ioc t (t+b)).filter (fun y => ¬(f x).Coprime y))≤
      #((Ioc 0 (0+b)).filter (fun y => ¬(f x).Coprime y))+144*(a.sqrt+1) := by
    obtain ⟨pos,limit⟩ := bounded x hx
    have bound := (abs_le.mp (shiftCoprimeRow272 pos.ne' t b)).1
    have c₁ := card_filter_add_card_filter_not (s:=Ioc t (t+b)) ((f x).Coprime ·)
    have c₂ := card_filter_add_card_filter_not (s:=Ioc 0 b) ((f x).Coprime ·)
    have size := divisorSquare272 pos.ne' limit
    have le : (f x).divisors.card ≤ (f x).divisors.card^2 := Nat.le_self_pow (by decide) _
    simp only [Nat.card_Ioc] at c₁ c₂
    simp only [zero_add]
    omega
  rw [byRow,byRow]
  simpa [sum_add_distrib,Nat.card_Ioc] using sum_le_sum row

theorem shiftedNormal272 (a t b : Nat) :
    (#(shiftedBad272 id a t b):ℚ)≤ badCoeff272*(a:ℚ)*b+23*((a:ℚ)+b)+a*(144*(a.sqrt+1):ℚ) := by
  have cnt := shiftedCensus272 id (a:=a) (fun _ h => mem_Ioc.mp h) t b
  have eq : shiftedBad272 id a 0 b=badBox272 a b := by simp [shiftedBad272,badBox272,sieveBox272]
  rw [eq] at cnt
  have r : (#(shiftedBad272 id a t b):ℚ)≤#(badBox272 a b)+a*(144*(a.sqrt+1):ℚ) := by exact_mod_cast cnt
  linarith only [r,noncoprimeEstimate272 a b]

theorem shiftedOdd272 (a t b : Nat) :
    (#(shiftedBad272 (fun x => ordCompl[2] x) a t b):ℚ)≤ oddBadCoeff272*(a:ℚ)*b+
      15*((a:ℚ)+b)+a*(144*(a.sqrt+1):ℚ) := by
  let f (x : Nat) := ordCompl[2] x
  have cnt := shiftedCensus272 f (a:=a) (fun x h => ⟨Nat.ordCompl_pos 2 (mem_Ioc.mp h).1.ne',
    (Nat.ordCompl_le x 2).trans (mem_Ioc.mp h).2⟩) t b
  have eq : shiftedBad272 f a 0 b=oddBadBox272 a b := by simp [shiftedBad272,oddBadBox272,sieveBox272,f]
  rw [eq] at cnt
  have r : (#(shiftedBad272 f a t b):ℚ)≤#(oddBadBox272 a b)+a*(144*(a.sqrt+1):ℚ) := by exact_mod_cast cnt
  change (#(shiftedBad272 f a t b):ℚ)≤_
  linarith only [r,oddBadEstimate272 a b]

end OpenProofs.Lib.Erdos272ShiftedBox

end

section

/- Uniformly negligible off-center crooked populations at a heavy vertex. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Heavy OpenProofs.Lib.Erdos272FewCrooked
open OpenProofs.Lib.Erdos272PairError OpenProofs.Lib.Erdos272Family OpenProofs.Lib.Erdos272Incidence
open OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272HeavyFamily

theorem sharpJoint272 {N : Nat} {F C : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sub : C⊆F) (bad : ∀ S∈C,¬progressionMember272 S)
    {x y : Nat} (hx : x∈Icc 1 N) (hy : y∈Icc 1 N) (ne : x≠y) :
    #(jointly272 C x y) ≤ N+432*(N.sqrt+1) := by
  have ordered {a b : Nat} (hab : a< b) (hb : b≤ N) : #(jointly272 C a b)≤ N+432*(N.sqrt+1) :=
    pairSquareRoot272 hab hb hf ((filter_subset ..).trans sub) (fun _ h => (mem_filter.mp h).2.1)
      (fun _ h => (mem_filter.mp h).2.2) (fun S hs => bad S (mem_filter.mp hs).1)
  rcases lt_or_gt_of_ne ne with ll|ll
  · exact ordered ll (mem_Icc.mp hy).2
  rw [show jointly272 C x y=jointly272 C y x by simp [jointly272,and_comm]]
  exact ordered ll (mem_Icc.mp hx).2

theorem heavyFewOutside272 {N c M : Nat} {F C : Finset (Finset Nat)} (hM : 1≤ M)
    (large : (3200*M^2+1000)^2≤ N) (hf : IsArithInterSet N F) (size : 2≤#F)
    (sub : C⊆F) (bad : ∀ S∈C,¬progressionMember272 S) (hc : c∈Icc 1 N)
    (heavy : 9*N^2≤1000*#(through272 C c)) : M*#(C \ through272 C c)≤ N^2 := by
  let U := Icc 1 N
  have count : #U=N := by simp [U,Nat.card_Icc]
  have ground (S) (hs : S∈C) : S⊆U := mem_powerset.mp (hf.1 (sub hs))
  have meet (S) (hs : S∈C) (T) (ht : T∈C) := meetsFamily272 hf size (sub hs) (sub ht)
  have hr : 3200*M^2+1000≤ N.sqrt := Nat.le_sqrt'.mpr large
  have rpos : 1≤ N.sqrt := by omega
  have root := Nat.sqrt_le' N
  have rr : 1000000≤ N := by nlinarith only [large,Nat.zero_le (M^2),Nat.zero_le ((M^2)^2)]
  have small := rootError272 rr
  have co (x) (hx : x∈U) (y) (hy : y∈U) (ne : x≠y) : #(jointly272 C x y)≤2*#U := by
    have h := sharpJoint272 hf sub bad hx hy ne
    rw [count]; omega
  have moment := secondMomentUpper272 2 ground (fun x _ => by rw [count]; exact centerSquare272 (x:=x) hf sub bad) co
  have deg := heavyOutsideDegree272 (U:=U) (C:=C) hc (by rw [count]; omega) (by rwa [count]) meet co
  let T := 2*M*(N.sqrt+1)
  have dich := outsideDichotomy272 800 T ground meet (by simpa using moment) deg
  rw [count] at dich
  have recip : 1600*M^2*(N.sqrt+1)≤ N := by
    have h₁ := Nat.mul_le_mul_right N.sqrt (show 3200*M^2≤ N.sqrt by omega)
    have h₂ := Nat.mul_le_mul_left (1600*M^2) rpos
    nlinarith only [root,h₁,h₂]
  have big : 3*M*N≤ T^2 := by
    have less := (Nat.lt_succ_sqrt' N).le
    have mpos : 3*M≤(2*M)^2 := by nlinarith [Nat.mul_le_mul_left M hM]
    have g := Nat.mul_le_mul mpos less
    dsimp [T]
    nlinarith only [g]
  rcases dich with h|h
  · calc
      _ ≤ M*(T*(800*N)) := Nat.mul_le_mul_left M h
      _ = (1600*M^2*(N.sqrt+1))*N := by dsimp [T]; ring
      _ ≤ N^2 := by simpa [pow_two] using Nat.mul_le_mul_right N recip
  · have bound := (Nat.mul_le_mul_left (#(C \ through272 C c)) big).trans h
    have converted : (M*#(C \ through272 C c))*(3*N)≤ N^2*(3*N) := by nlinarith only [bound]
    exact Nat.le_of_mul_le_mul_right converted (by omega)

end OpenProofs.Lib.Erdos272HeavyFamily

end

section

/- Uniform control of the sets having an internal progression through every anchored triple. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272AnchorClasses
open OpenProofs.Lib.Erdos272Codegree OpenProofs.Lib.Erdos272PairError

namespace OpenProofs.Lib.Erdos272Tagged

theorem goodPairCard272 {N a b : Nat} (hab : a< b) {F C : Finset (Finset Nat)}
    (hf : IsArithInterSet N F) (sub : C⊆F) (ha : ∀ S∈C, a∈S) (hb : ∀ S∈C, b∈S)
    (good : ∀ S∈C, anchoredGood272 S a b)
    (bad : ∀ S∈C, ¬∃ l>0,(S : Set Nat).IsAPOfLength l) : #C ≤ 3*(b-a).divisors.card^2 := by
  classical
  let D := (b-a).divisors
  let L := range 3 ×ˢ (D ×ˢ D)
  have tags (S : C) : ∃ q∈L, tagDescribes272 S.val a b q.1 q.2.1 q.2.2 := by
    obtain ⟨j,hj,d,hd,e,he,ok⟩ := anchoredGridTag272 hab (ha _ S.property) (hb _ S.property)
      (good _ S.property) (bad _ S.property)
    exact ⟨(j,d,e),mem_product.mpr ⟨mem_range.mpr hj,mem_product.mpr ⟨hd,he⟩⟩,ok⟩
  let f (S : C) : L := ⟨(tags S).choose,(tags S).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro S T eq
    have same : (tags S).choose=(tags T).choose := congrArg Subtype.val eq
    obtain ⟨_,md⟩ := mem_product.mp (show (tags S).choose∈L from (tags S).choose_spec.1)
    obtain ⟨hd,he⟩ := mem_product.mp md
    apply Subtype.ext
    apply tagUnique272 hab hd he hf (sub S.property) (sub T.property) (ha _ S.property) (ha _ T.property)
      (hb _ S.property) (hb _ T.property) (tags S).choose_spec.2
    rw [same]
    exact (tags T).choose_spec.2
  simpa [L,D,card_product,pow_two] using card_le_card_of_injective inj

theorem swapGood272 {S : Finset Nat} {a b : Nat} (h : anchoredGood272 S a b) : anchoredGood272 S b a := by
  intro z hz
  obtain ⟨P,l,s,d,hp,sub,ap,bp,xp⟩ := h z hz
  exact ⟨P,l,s,d,hp,sub,bp,ap,xp⟩

theorem goodPairError272 {N a b : Nat} (hab : a≠b) (haN : a≤ N) (hbN : b≤ N) {F C : Finset (Finset Nat)}
    (hf : IsArithInterSet N F) (sub : C⊆F) (ha : ∀ S∈C, a∈S) (hb : ∀ S∈C, b∈S)
    (good : ∀ S∈C, anchoredGood272 S a b)
    (bad : ∀ S∈C, ¬∃ l>0,(S : Set Nat).IsAPOfLength l) : #C≤432*(N.sqrt+1) := by
  rcases lt_or_gt_of_ne hab with h | h
  · have hc := goodPairCard272 h hf sub ha hb good bad
    have h₁ := divisorSquare272 (n:=b-a) (N:=N) (by omega) (by omega)
    omega
  · have hc := goodPairCard272 h hf sub hb ha (fun S hs => swapGood272 (good S hs)) bad
    have h₁ := divisorSquare272 (n:=a-b) (N:=N) (by omega) (by omega)
    omega

end OpenProofs.Lib.Erdos272Tagged

end

section

/- The private-pair budget after removing pairs missed by a particular family. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Three
open OpenProofs.Lib.Erdos272SecondCount OpenProofs.Lib.Erdos272AP

namespace OpenProofs.Lib.Erdos272KilledCount

theorem killedCrooked272 {N c : Nat} {F C K : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sc : C⊆F) (cc : ∀ S∈C,c∈S) (bad : ∀ S∈C,¬progressionMember272 S)
    (killed : ∀ q∈K,∃ B∈F,c∉B ∧ ¬(q∩B).Nonempty) :
    2*#C+#(availablePairs272 N c F ∩ K) ≤ 2*#(availablePairs272 N c F)+8*N := by
  classical
  let T := C.filter (fun S => ¬4≤#S)
  let A := availablePairs272 N c F
  have st : T⊆C := filter_subset ..
  have triples (S) (hs : S∈T) : #S=3 := by
    have small := (mem_filter.mp hs).2
    by_contra ne
    exact bad _ (st hs) (smallIntersectionAP272 (card_pos.mpr ⟨c,cc S (st hs)⟩) (by omega))
  have tri := tripleSurvivorCount272 hf (st.trans sc) (fun S hs => cc S (st hs)) triples (fun S hs => bad S (st hs))
  have survive : survivingPairs272 N c F ⊆ A \ (A∩K) := by
    intro q hq
    obtain ⟨ha,alive⟩ := mem_filter.mp hq
    apply mem_sdiff.mpr
    refine ⟨ha,fun h => ?_⟩
    obtain ⟨B,hB,nc,no⟩ := killed q (mem_inter.mp h).2
    exact no (alive B hB nc)
  have split := card_sdiff_add_card_eq_card (show A∩K⊆A from inter_subset_left)
  have tBound := tri.trans (card_le_card survive)
  have sec := secondPrivateCount272 hf sc cc bad
  have part : #(C.filter (fun S => 4≤#S))+#T=#C := card_filter_add_card_filter_not _
  have crooked : 2*#C+#(A∩K)≤2*#A+8*N := by change _≤#A+_ at sec; omega
  exact crooked

end OpenProofs.Lib.Erdos272KilledCount

end

section

/- One choice of the step divisor for ordinary rows and for rows of odd step. -/

open Finset OpenProofs.Lib.Erdos272SmallSieve OpenProofs.Lib.Erdos272OddSmall
open OpenProofs.Lib.Erdos272Sieve OpenProofs.Lib.Erdos272SieveCounts OpenProofs.Lib.Erdos272OddCounts
open OpenProofs.Lib.Erdos272ShiftedBox OpenProofs.Lib.Erdos272StepPairs

namespace OpenProofs.Lib.Erdos272Modes

def base272 (oddOnly : Bool) (x : Nat) := if oddOnly then ordCompl[2] x else x

theorem baseGcd272 (o : Bool) {x y : Nat} (hx : 0< x) :
    (base272 o x).gcd y=base272 o (x.gcd y) := by
  cases o
  · rfl
  change (ordCompl[2] x).gcd y=ordCompl[2] (x.gcd y)
  have nz : x.gcd y≠0 := by simp [Nat.gcd_eq_zero_iff,hx.ne']
  have oddG := Nat.not_dvd_ordCompl Nat.prime_two nz
  have d₁ := Nat.gcd_dvd_left (ordCompl[2] x) y
  have d₂ := Nat.gcd_dvd_right (ordCompl[2] x) y
  have d₃ := Nat.ordCompl_dvd (x.gcd y) 2
  exact Nat.dvd_antisymm
    (Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_gcd (d₁.trans (Nat.ordCompl_dvd ..)) d₂)
      (fun h => Nat.not_dvd_ordCompl Nat.prime_two hx.ne' (h.trans d₁)))
    (Nat.dvd_gcd (Nat.dvd_ordCompl_of_dvd_not_dvd (d₃.trans (Nat.gcd_dvd_left ..)) oddG)
      (d₃.trans (Nat.gcd_dvd_right ..)))

def goodRect272 (o : Bool) (a b : Nat) := (sieveBox272 a b).filter fun q => (base272 o q.1).Coprime q.2
def goodSide272 (o : Bool) (m : Nat) := (goodRect272 o m m).filter fun q => q.1< q.2
noncomputable def goodCross272 (o : Bool) (a b : Nat) (R : Finset (Nat×Nat)) := by
  classical
  exact (goodRect272 o a b).filter fun p => ∃ t∈R,p.1≤ t.1 ∧ p.2≤ t.2

def badRate272 (o : Bool) : ℚ := if o then 1972/10000 else 4007/10000
def sideLower272 (o : Bool) : ℚ := if o then 3992/10000 else 2995/10000
def sideUpper272 (o : Bool) : ℚ := if o then 4182/10000 else 3136/10000
def crossUpper272 (o : Bool) : ℚ := if o then 8362/10000 else 6271/10000

theorem normalOddShift272 (o : Bool) (a t b : Nat) :
    (#(shiftedBad272 (base272 o) a t b):ℚ)≤ badRate272 o*(a:ℚ)*b+
      23*((a:ℚ)+b)+a*(144*(a.sqrt+1):ℚ) := by
  have ab : (0:ℚ)≤(a:ℚ)*b := by positivity
  cases o
  · have bd := mul_le_mul_of_nonneg_right sieveRounding272.1.le ab
    change (#(shiftedBad272 id a t b):ℚ)≤4007/10000*a*b+_+_
    linarith only [bd,shiftedNormal272 a t b]
  · have bd := mul_le_mul_of_nonneg_right sieveRounding272.2.2.2.2.1.le ab
    change (#(shiftedBad272 (fun x => ordCompl[2] x) a t b):ℚ)≤1972/10000*a*b+_+_
    linarith only [bd,shiftedOdd272 a t b,Nat.cast_nonneg (α:=ℚ) a,Nat.cast_nonneg (α:=ℚ) b]

theorem crossRange272 (o : Bool) (a b : Nat) (R : Finset (Nat×Nat)) :
    (#(goodCross272 o a b R):ℚ)≤ crossUpper272 o*a*b+16*((a:ℚ)+b) := by
  have ab : (0:ℚ)≤(a:ℚ)*b := by positivity
  cases o
  · have bd := mul_le_mul_of_nonneg_right sieveRounding272.2.2.2.1.le ab
    change (#(coveredCross272 a b R):ℚ)≤6271/10000*a*b+_
    linarith only [bd,crossedSieve272 a b R]
  · have count := card_le_card (show goodCross272 true a b R⊆goodRect272 true a b from filter_subset ..)
    have sift : #(goodRect272 true a b)≤ oddSiftCount272 a b := by
      simp only [goodRect272,card_filter,oddSiftCount272]
      apply sum_le_sum
      intro q hq
      have x := (mem_Ioc.mp (mem_product.mp hq).1).1
      by_cases co : (base272 true q.1).Coprime q.2
      · have one : base272 true (q.1.gcd q.2)=1 := (baseGcd272 true x).symm.trans co
        have no (p : Nat) (np : ¬2∣p) (ne : p≠1) : ¬p∣q.1.gcd q.2 := fun dvd =>
          ne (Nat.eq_one_of_dvd_one (one ▸ (Nat.dvd_ordCompl_of_dvd_not_dvd dvd np : p∣base272 true (q.1.gcd q.2))))
        rw [if_pos co]
        simp [oddSiftBit272,no 3 (by decide) (by decide),no 5 (by decide) (by decide),no 7 (by decide) (by decide)]
      · simp only [if_neg co]; exact Nat.zero_le _
    have cnt : (#(goodCross272 true a b R):ℚ)≤ oddSiftCount272 a b := by exact_mod_cast count.trans sift
    have h := (abs_le.mp (oddSmallSieveError272 a b)).2
    have bd := mul_le_mul_of_nonneg_right sieveRounding272.2.2.2.2.2.1.le ab
    change _≤(8362/10000:ℚ)*a*b+_
    linarith only [cnt,h,bd,Nat.cast_nonneg (α:=ℚ) a,Nat.cast_nonneg (α:=ℚ) b]

end OpenProofs.Lib.Erdos272Modes

end

section

/- Counting three-element crooked sets in a family without a heavy vertex. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272HeavyFamily OpenProofs.Lib.Erdos272FewCrooked
open OpenProofs.Lib.Erdos272Incidence OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Family

namespace OpenProofs.Lib.Erdos272WorldTriples

theorem thinTriples272 {N : Nat} {F T : Finset (Finset Nat)} (hn : 1000000≤ N) (hf : IsArithInterSet N F)
    (size : 2≤#F) (sub : T⊆F) (bad : ∀ S∈T,¬progressionMember272 S) (three : ∀ S∈T,#S=3)
    (thin : ∀ x∈Icc 1 N, 1000*#(through272 T x)≤9*N^2) : 100*#T≤ N^2 := by
  classical
  rcases T.eq_empty_or_nonempty with h|hne
  · simp [h]
  obtain ⟨B,hb⟩ := hne
  have bsub : B⊆Icc 1 N := mem_powerset.mp (hf.1 (sub hb))
  have bsize := three B hb
  by_cases common : ∃ x∈B,∀ S∈T,x∈S
  · obtain ⟨x,xb,mem⟩ := common
    have eq : through272 T x=T := by ext S; exact mem_filter.trans (and_iff_left_of_imp (mem S))
    have d := thin x (bsub xb)
    rw [eq] at d
    omega
  have per (x) (xb : x∈B) : #(through272 T x)≤6*N := by
    have one : ∃ A∈T,x∉A := by by_contra! h; exact common ⟨x,xb,h⟩
    obtain ⟨A,hA,miss⟩ := one
    have count := countHits272 A (through272 T x) (fun S hS => by
      obtain ⟨z,_,za,zs⟩ := meetsFamily272 hf size (sub hA) (sub (mem_filter.mp hS).1)
      exact ⟨z,za,zs⟩)
    have each (y) (hy : y∈A) : #(through272 (through272 T x) y)≤2*N := by
      have ne : x≠y := fun e => miss (e ▸ hy)
      have q := sharpJoint272 hf sub bad (bsub xb) (mem_powerset.mp (hf.1 (sub hA)) hy) ne
      have eq : through272 (through272 T x) y=jointly272 T x y := by ext S; simp [through272,jointly272,and_assoc]
      rw [eq]
      have r := rootError272 hn
      omega
    have lim := count.trans (sum_le_sum each)
    simpa only [sum_const,Nat.nsmul_eq_mul,three A hA,show 3*(2*N)=6*N by ring] using lim
  have hit := countHits272 B T (fun S hs => by
    obtain ⟨z,_,zb,zs⟩ := meetsFamily272 hf size (sub hb) (sub hs)
    exact ⟨z,zb,zs⟩)
  have total := hit.trans (sum_le_sum per)
  simp only [sum_const,Nat.nsmul_eq_mul,bsize] at total
  have mult := Nat.mul_le_mul_right N (show 1800≤ N by omega)
  nlinarith only [total,mult]

end OpenProofs.Lib.Erdos272WorldTriples

end

section

/- The population at one grid step, using actual sets for both incidence counts. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272WorldB OpenProofs.Lib.Erdos272Grid
open OpenProofs.Lib.Erdos272HeavyFamily OpenProofs.Lib.Erdos272Incidence OpenProofs.Lib.Erdos272Star
open OpenProofs.Lib.Erdos272FewCrooked

namespace OpenProofs.Lib.Erdos272WorldDepth

theorem coreNeighbors272 {p d k x : Nat} (hk : 2≤ k) (hx : x∈natGrid272 p d k) :
    x+d∈natGrid272 p d k ∨ (d≤ x ∧ x-d∈natGrid272 p d k) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have ik := mem_range.mp hi
  by_cases first : i+1< k
  · exact Or.inl (mem_image.mpr ⟨i+1,mem_range.mpr first,by rw [Nat.add_mul,Nat.one_mul]; omega⟩)
  have h : i-1+1=i := by omega
  have u := congrArg (fun j => j*d) h
  change (i-1+1)*d=i*d at u
  rw [Nat.add_mul,Nat.one_mul] at u
  exact Or.inr ⟨by omega,mem_image.mpr ⟨i-1,mem_range.mpr (by omega),by omega⟩⟩

theorem fiberDepth272 {N d : Nat} {F G : Finset (Finset Nat)} (hn : 1000000≤ N) (hf : IsArithInterSet N F)
    (sub : G⊆F) (bad : ∀ S∈G,¬progressionMember272 S) (a k : Finset Nat → Nat)
    (hd : 0< d) (size : ∀ S∈G,2≤ k S) (inside : ∀ S∈G,natGrid272 (a S) d (k S)⊆S) (x : Nat) :
    #(G.filter (fun S => x∈natGrid272 (a S) d (k S)))≤4*N := by
  let J (y) := jointly272 G x y
  have cap (y) (ne : x≠y) : #(J y)≤2*N := by
    by_cases some : (J y).Nonempty
    · obtain ⟨S,hs⟩ := some
      obtain ⟨mem,xx,yy⟩ := mem_filter.mp hs
      have fit := mem_powerset.mp (hf.1 (sub mem))
      have h := sharpJoint272 hf sub bad (fit xx) (fit yy) ne
      have := rootError272 hn
      change #(jointly272 G x y)≤2*N
      omega
    · simp [not_nonempty_iff_eq_empty.mp some]
  let B := G.filter (fun S => x∈natGrid272 (a S) d (k S))
  have right := cap (x+d) (by omega)
  by_cases le : d≤ x
  · have left := cap (x-d) (by omega)
    have inc : B⊆J (x+d) ∪ J (x-d) := by
      intro S hs
      obtain ⟨mem,hx⟩ := mem_filter.mp hs
      rcases coreNeighbors272 (size S mem) hx with p|⟨_,p⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,inside S mem hx,inside S mem p⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,inside S mem hx,inside S mem p⟩)
    have := (card_le_card inc).trans (card_union_le ..)
    change #B≤_
    omega
  · have inc : B⊆J (x+d) := by
      intro S hs
      obtain ⟨mem,hx⟩ := mem_filter.mp hs
      have p := (coreNeighbors272 (size S mem) hx).resolve_right (fun h => le h.1)
      exact mem_filter.mpr ⟨mem,inside S mem hx,inside S mem p⟩
    exact (card_le_card inc).trans (by omega)

theorem stepCoreCount272 {G : Finset (Finset Nat)} (a k : Finset Nat → Nat) {d H K L : Nat} (hd : 0< d)
    (meet : ∀ S∈G,∀ T∈G,(S∩T).Nonempty) (size : ∀ S∈G,#S≤ L)
    (depth : ∀ x,#(G.filter (fun S => x∈natGrid272 (a S) d (k S)))≤ H)
    (outside : ∀ x,#(G.filter (fun S => x∈S ∧ x∉natGrid272 (a S) d (k S)))≤ K) :
    #G≤2*H+2*L*K := by
  classical
  let grid (S) := natGrid272 (a S) d (k S)
  let rel (S T : Finset Nat) := ∃ x∈S,x∈T ∧ x∉grid T
  let f (S T) := if rel S T then 1 else 0
  have row (S) (hs : S∈G) : (∑ T∈G,f S T)≤ L*K := by
    let hit := G.filter (rel S)
    have inc : hit⊆S.biUnion (fun x => G.filter (fun T => x∈T ∧ x∉grid T)) := by
      intro T ht
      obtain ⟨g,x,xs,xt,out⟩ := mem_filter.mp ht
      exact mem_biUnion.mpr ⟨x,xs,mem_filter.mpr ⟨g,xt,out⟩⟩
    have count := (card_le_card inc).trans card_biUnion_le
    have limited := count.trans (sum_le_sum (s:=S) (fun x _ => outside x))
    simp only [sum_const,Nat.nsmul_eq_mul] at limited
    change (∑ T∈G, if rel S T then 1 else 0)≤_
    rw [←card_filter]
    exact limited.trans (Nat.mul_le_mul_right K (size S hs))
  have both : (∑ S∈G, ∑ T∈G,f S T) ≤ #G*(L*K) := by simpa using sum_le_sum row
  have swap : (∑ S∈G, ∑ T∈G,f T S) ≤ #G*(L*K) := by rw [sum_comm]; exact both
  have pack := disjointGridCount272 G a k hd (fun S _ => depth (a S))
  have bound : (∑ S∈G,#(G.filter (fun T => Disjoint (grid S) (grid T))))≤2*(#G*(L*K)) := by
    calc
      _ ≤ ∑ S∈G,∑ T∈G,(f S T+f T S) := by
        apply sum_le_sum; intro S hs; rw [card_filter]; apply sum_le_sum; intro T ht
        by_cases dis : Disjoint (grid S) (grid T)
        · obtain ⟨x,hx⟩ := meet S hs T ht
          obtain ⟨xs,xt⟩ := mem_inter.mp hx
          by_cases h : x∈grid S
          · have r : rel S T := ⟨x,xs,xt,fun t => disjoint_left.mp dis h t⟩
            simp [f,dis,r]
          · have r : rel T S := ⟨x,xt,xs,h⟩
            simp [f,dis,r]
        · simp [dis]
      _ ≤ _ := by simp only [sum_add_distrib]; omega
  change #G*#G≤2*#G*H+∑ S∈G,#(G.filter (fun T => Disjoint (grid S) (grid T))) at pack
  by_cases hh : #G=0
  · simp [hh]
  · exact Nat.le_of_mul_le_mul_right (show #G*#G≤(2*H+2*L*K)*#G by nlinarith only [pack,bound]) (Nat.pos_of_ne_zero hh)

end OpenProofs.Lib.Erdos272WorldDepth

end

section

/- A single off-center member bounds the number of crooked sets through the center. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272AP OpenProofs.Lib.Erdos272Star
open OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid OpenProofs.Lib.Erdos272Family
open OpenProofs.Lib.Erdos272Tagged OpenProofs.Lib.Erdos272AnchorClasses OpenProofs.Lib.Erdos272Incidence

namespace OpenProofs.Lib.Erdos272OneSet

theorem badAnchorWitness272 {S : Finset Nat} {c w : Nat} (hwc : w≠c) (hc : c∈S) (hw : w∈S)
    (bad : ¬anchoredGood272 S c w) :
    ∃ z∈S, z≠c ∧ z≠w ∧ ¬ arithHull272 {c,w,z} ⟨c,by simp⟩ ⊆ S := by
  classical
  have pick : ∃ z∈S, ¬ arithHull272 {c,w,z} ⟨c,by simp⟩ ⊆ S := by
    by_contra! all
    apply bad
    intro z hz
    let T : Finset Nat := {c,w,z}
    have pos : T.Nonempty := ⟨c,by simp [T]⟩
    have hsub : ({c,w} : Finset Nat) ⊆ T := by simp [T,insert_subset_iff,singleton_subset_iff]
    have h₂ : 2≤#T := by simpa [Ne.symm hwc] using card_le_card hsub
    obtain ⟨l,_,i,d,hp⟩ := hullIsAP272 pos h₂
    exact ⟨_,l,i,d,hp,all z hz,subsetHull272 T pos (by simp [T]),
      subsetHull272 T pos (by simp [T]),subsetHull272 T pos (by simp [T])⟩
  obtain ⟨z,hz,miss⟩ := pick
  have fits (h : ({c,w,z} : Finset Nat) ⊆ {c,w}) : False := by
    have ap : progressionMember272 ({c,w} : Finset Nat) := by apply smallIntersectionAP272 <;> simp [Ne.symm hwc]
    have pairSub : ({c,w} : Finset Nat) ⊆ S := insert_subset_iff.mpr ⟨hc,singleton_subset_iff.mpr hw⟩
    obtain ⟨_,_,hp⟩ := ap
    exact miss fun _ hx => pairSub (hullInProgression272 _ hp (show (_ : Set Nat) ⊆ ↑({c,w}:Finset Nat) from h) hx)
  refine ⟨z,hz,?_,?_,miss⟩ <;> intro e <;> apply fits <;> simp [e,insert_subset_iff,singleton_subset_iff]

theorem qualifyingPairs272 {c N : Nat} {F C : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sub : C⊆F) (hc : ∀ S∈C, c∈S) (bad : ∀ S∈C, ¬progressionMember272 S)
    (Q : Finset Nat → Prop) [DecidablePred Q]
    (wit : ∀ S∈C, ∃ q : Finset Nat, q⊆S ∧ c∉q ∧ #q=2 ∧ Q q ∧
      ¬arithHull272 (insert c q) ⟨c,mem_insert_self ..⟩ ⊆ S) :
    #C ≤ #((availablePairs272 N c F).filter Q) := by
  classical
  let q (S : C) := (wit S.val S.property).choose
  have spec (S : C) := (wit S.val S.property).choose_spec
  have inc (S : C) : insert c (q S)⊆S.val := insert_subset_iff.mpr ⟨hc _ S.property,(spec S).1⟩
  have ok (S : C) : q S∈(availablePairs272 N c F).filter Q := by
    obtain ⟨qs,cn,sz,qq,miss⟩ := spec S
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,sz⟩,?_⟩,qq⟩
    · intro x hx
      refine mem_erase.mpr ⟨?_,mem_powerset.mp (hf.1 (sub S.property)) (qs hx)⟩
      intro e; subst x; exact cn hx
    · intro P hP cp ap fits
      have e := privateWitness272 hf _ (sub S.property) hP (inc S) (insert_subset_iff.mpr ⟨cp,fits⟩) miss
      exact bad _ S.property (e ▸ ap)
  let f (S : C) : (availablePairs272 N c F).filter Q := ⟨q S,ok S⟩
  apply card_le_card_of_injective (f:=f)
  intro S T h
  have he : q S=q T := congrArg Subtype.val h
  exact Subtype.ext (privateWitness272 hf _ (sub S.property) (sub T.property) (inc S) (he ▸ inc T)
    (spec S).2.2.2.2)

theorem singleOffcenter272 {N c : Nat} {F C : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sub : C⊆F) (hc : ∀ S∈C, c∈S) (bad : ∀ S∈C, ¬progressionMember272 S)
    {B : Finset Nat} (hB : B∈F) (off : c∉B) :
    #C ≤ #((availablePairs272 N c F).filter fun q => (q∩B).Nonempty) + #B*(432*(N.sqrt+1)) := by
  classical
  let qualifying (S : Finset Nat) := ∃ w∈B, w∈S ∧ ¬anchoredGood272 S c w
  let M := C.filter qualifying
  let E := C.filter fun S => ¬qualifying S
  have decomp : #M+#E=#C := card_filter_add_card_filter_not _
  have inclM : M⊆C := filter_subset ..
  have inclE : E⊆C := filter_subset ..
  have mBound : #M ≤ #((availablePairs272 N c F).filter fun q => (q∩B).Nonempty) := by
    apply qualifyingPairs272 hf (inclM.trans sub) (fun S hs => hc S (inclM hs)) (fun S hs => bad S (inclM hs))
    intro S hs
    obtain ⟨w,wb,ws,ng⟩ := (mem_filter.mp hs).2
    have wc : w≠c := fun e => off (e ▸ wb)
    obtain ⟨z,zs,zc,zw,hg⟩ := badAnchorWitness272 wc (hc _ (inclM hs)) ws ng
    refine ⟨{w,z},insert_subset_iff.mpr ⟨ws,singleton_subset_iff.mpr zs⟩,by simp [Ne.symm wc,Ne.symm zc],
      by simp [Ne.symm zw],⟨w,mem_inter.mpr ⟨by simp,wb⟩⟩,hg⟩
  have meets := countHits272 B E fun S hs => by
    have cs := hc _ (inclE hs)
    have ne : S≠B := fun e => off (e ▸ cs)
    obtain ⟨x,_,xs,xb⟩ := meetDistinct272 hf (sub (inclE hs)) hB ne
    exact ⟨x,xb,xs⟩
  have row (w : Nat) (hw : w∈B) : #(through272 E w) ≤ 432*(N.sqrt+1) := by
    by_cases hn : (through272 E w).Nonempty
    · obtain ⟨S,hs⟩ := hn
      have sc := hc S (inclE (mem_filter.mp hs).1)
      have cN := (mem_Icc.mp (mem_powerset.mp (hf.1 (sub (inclE (mem_filter.mp hs).1))) sc)).2
      have wN := (mem_Icc.mp (mem_powerset.mp (hf.1 hB) hw)).2
      apply goodPairError272 (a:=c) (b:=w) (fun e => off (e ▸ hw)) cN wN hf
        ((filter_subset ..).trans (inclE.trans sub))
      · intro T ht; exact hc T (inclE (mem_filter.mp ht).1)
      · intro T ht; exact (mem_filter.mp ht).2
      · intro T ht; by_contra no
        exact (mem_filter.mp (mem_filter.mp ht).1).2 ⟨w,hw,(mem_filter.mp ht).2,no⟩
      · intro T ht; exact bad T (inclE (mem_filter.mp ht).1)
    · simp [not_nonempty_iff_eq_empty.mp hn]
  have eb := meets.trans (sum_le_sum row)
  simp only [sum_const,Nat.nsmul_eq_mul] at eb
  omega

end OpenProofs.Lib.Erdos272OneSet

end

section

/- For fixed anchors the good cores preserve the pairwise intersections of their original members. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Tagged OpenProofs.Lib.Erdos272Hull
open OpenProofs.Lib.Erdos272Grid OpenProofs.Lib.Erdos272AP OpenProofs.Lib.Erdos272OrientedCore
open OpenProofs.Lib.Erdos272AnchorClasses OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272WorldCores

def goodCore272 (a b : Nat) (S : Finset Nat) := S.filter (fun x => arithHull272 {a,b,x} ⟨a,by simp⟩ ⊆ S)

theorem progressionInCore272 {S P : Finset Nat} {a b : Nat} {l : ℕ∞} (ap : (P:Set Nat).IsAPOfLength l)
    (sub : P⊆S) (ha : a∈P) (hb : b∈P) : P⊆goodCore272 a b S := by
  intro z hz
  refine mem_filter.mpr ⟨sub hz,?_⟩
  have fit : ({a,b,z}:Finset Nat)⊆P := insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hb,singleton_subset_iff.mpr hz⟩⟩
  exact fun _ hx => sub (hullInProgression272 _ ap (show (_:Set Nat) ⊆ ↑P from fit) hx)

theorem anchorsInCore272 {S : Finset Nat} {a b : Nat} (ne : a≠b) (ha : a∈S) (hb : b∈S) :
    a∈goodCore272 a b S ∧ b∈goodCore272 a b S := by
  let P : Finset Nat := {a,b}
  have pp : #P=2 := card_pair ne
  obtain ⟨_,_,ap⟩ := smallIntersectionAP272 (s:=P) (by omega) (by omega)
  have sub : P⊆S := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
  have aa : a∈P := by simp [P]
  have bb : b∈P := by simp [P]
  have core := progressionInCore272 ap sub aa bb
  exact ⟨core aa,core bb⟩

theorem coreIsGood272 {S : Finset Nat} {a b : Nat} (ne : a≠b) :
    anchoredGood272 (goodCore272 a b S) a b := by
  intro x hx
  let T : Finset Nat := {a,b,x}
  have hn : T.Nonempty := ⟨a,by simp [T]⟩
  have pair : ({a,b}:Finset Nat)⊆T := by simp [T,insert_subset_iff,singleton_subset_iff]
  have big : 2≤#T := by simpa only [card_pair ne] using card_le_card pair
  obtain ⟨l,_,s,d,ap⟩ := hullIsAP272 hn big
  have all := subsetHull272 T hn
  have ha := all (show a∈T by simp [T])
  have hb := all (show b∈T by simp [T])
  have hx' := all (show x∈T by simp [T])
  exact ⟨_,l,s,d,ap,progressionInCore272 ⟨s,d,ap⟩ (mem_filter.mp hx).2 ha hb,ha,hb,hx'⟩

theorem coreIntersection272 {N a b : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    {S T : Finset Nat} (hs : S∈F) (ht : T∈F) (ne : S≠T) (aS : a∈S) (aT : a∈T) (bS : b∈S) (bT : b∈T) :
    goodCore272 a b S∩goodCore272 a b T = S∩T := by
  obtain ⟨_,_,ap⟩ := hf.2 hs ht ne
  have ha := mem_inter.mpr ⟨aS,aT⟩
  have hb := mem_inter.mpr ⟨bS,bT⟩
  exact Subset.antisymm (inter_subset_inter (filter_subset ..) (filter_subset ..))
    (subset_inter (progressionInCore272 ap inter_subset_left ha hb) (progressionInCore272 ap inter_subset_right ha hb))

theorem nonprogressionCores272 {N a b : Nat} {F C : Finset (Finset Nat)} (ord : a< b)
    (hf : IsArithInterSet N F) (sub : C⊆F) (ha : ∀ S∈C,a∈S) (hb : ∀ S∈C,b∈S)
    (bad : ∀ S∈C,¬progressionMember272 (goodCore272 a b S)) :
    #C ≤ 3*(b-a).divisors.card^2 := by
  let f := goodCore272 a b
  let G := C.image f
  have origin (Q) (hq : Q∈G) : ∃ S∈C, f S=Q := mem_image.mp hq
  have admissible : IsArithInterSet N G := by
    constructor
    · intro Q hq
      obtain ⟨S,hs,rfl⟩ := origin Q hq
      exact mem_powerset.mpr ((filter_subset ..).trans (mem_powerset.mp (hf.1 (sub hs))))
    · intro Q hQ R hR ne
      obtain ⟨S,hs,rfl⟩ := origin Q hQ
      obtain ⟨T,ht,rfl⟩ := origin R hR
      have n : S≠T := fun e => ne (congrArg f e)
      change ∃ l>0,(↑(goodCore272 a b S ∩ goodCore272 a b T):Set Nat).IsAPOfLength l
      rw [coreIntersection272 hf (sub hs) (sub ht) n (ha S hs) (ha T ht) (hb S hs) (hb T ht)]
      exact hf.2 (sub hs) (sub ht) n
  have inject : Set.InjOn f (↑C) := by
    intro S hs T ht e
    by_contra ne
    have eq := coreIntersection272 hf (sub hs) (sub ht) ne (ha S hs) (ha T ht) (hb S hs) (hb T ht)
    change f S∩f T=S∩T at eq
    rw [←e,inter_self] at eq
    apply bad S hs
    change progressionMember272 (f S)
    rw [eq]
    exact hf.2 (sub hs) (sub ht) ne
  have count : #G=#C := card_image_of_injOn inject
  have anchor (Q) (hq : Q∈G) : a∈Q ∧ b∈Q := by
    obtain ⟨S,hs,rfl⟩ := origin Q hq
    exact anchorsInCore272 ord.ne (ha S hs) (hb S hs)
  rw [←count]
  exact goodPairCard272 ord admissible Subset.rfl (fun Q h => (anchor Q h).1) (fun Q h => (anchor Q h).2)
    (fun Q h => by obtain ⟨S,_,rfl⟩ := origin Q h; exact coreIsGood272 ord.ne)
    (fun Q h => by obtain ⟨S,hs,rfl⟩ := origin Q h; exact bad S hs)

end OpenProofs.Lib.Erdos272WorldCores

end

section

/- The half-weight bound for a collection of pairs missed off the center. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Occupied
open OpenProofs.Lib.Erdos272WeightSum OpenProofs.Lib.Erdos272Surplus
open OpenProofs.Lib.Erdos272PureStar OpenProofs.Lib.Erdos272Three
open OpenProofs.Lib.Erdos272SecondCount OpenProofs.Lib.Erdos272AP

namespace OpenProofs.Lib.Erdos272HalfPayment

theorem halfPayment272 {N c : Nat} {F C P K : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sc : C⊆F) (sp : P⊆F) (cc : ∀ S∈C,c∈S) (cp : ∀ S∈P,c∈S)
    (bad : ∀ S∈C,¬progressionMember272 S) (ap : ∀ S∈P,progressionMember272 S) (big : ∀ S∈P,2≤#S)
    (pairs : K⊆((Icc 1 N).erase c).powersetCard 2)
    (killed : ∀ q∈K,∃ B∈F,c∉B ∧ ¬(q∩B).Nonempty)
    {l r s : ℚ} (test : weightTest272 l r s)
    (weight : ∀ q∈K, pairWeight272 l r s c q≤1/2) :
    2*(#P+#C)+#K ≤ 2*(#((Icc 1 N).erase c)).choose 2+8000008000010*N := by
  classical
  let U := occupied272 N c F
  let A := availablePairs272 N c F
  let W := pairWeight272 l r s c
  have crooked : 2*#C+#(A∩K)≤2*#A+8*N := OpenProofs.Lib.Erdos272KilledCount.killedCrooked272 hf sc cc bad killed
  have weighted := starredWeighted272 hf sp cp big ap test
  have wle (q) : W q≤1 := by
    obtain ⟨hl,_,hr,_,ht,_,_⟩ := test
    unfold W pairWeight272 retainedWeight272
    split_ifs <;> linarith
  have v (q) (_ : q∈U) : 2*W q+(if q∈K then (1:ℚ) else 0)≤2 := by
    by_cases hq : q∈K
    · simpa only [if_pos hq] using (show 2*W q+1≤2 by linarith only [weight q hq])
    · simpa only [if_neg hq,add_zero] using (show 2*W q≤2 by linarith only [wle q])
  have vSum := sum_le_sum v
  have fk : U.filter (fun q => q∈K)=U∩K := by ext q; simp
  simp only [sum_add_distrib,←mul_sum,sum_boole,fk,sum_const,nsmul_eq_mul] at vSum
  have pBound : 2*#P+#(U∩K)≤2*#U+8000008000002*N := by
    change (#P:ℚ)≤(∑ q∈U,W q)+_ at weighted
    exact_mod_cast (show (2:ℚ)*#P+#(U∩K)≤2*#U+8000008000002*N by linarith only [weighted,vSum])
  have divided : U∩K ∪ (A∩K) = K := by
    ext q
    constructor
    · intro h
      rcases mem_union.mp h with h|h <;> exact (mem_inter.mp h).2
    · intro h
      by_cases u : q∈U
      · exact mem_union_left _ (mem_inter.mpr ⟨u,h⟩)
      have a : q∈A := by
        apply mem_filter.mpr
        refine ⟨pairs h,?_⟩
        intro S hs hc ap sub
        exact u (mem_filter.mpr ⟨pairs h,S,hs,hc,ap,sub⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨a,h⟩)
  have cap := card_union_le (U∩K) (A∩K)
  rw [divided] at cap
  have full : #U+#A=(#((Icc 1 N).erase c)).choose 2 := usedAndFree272 ..
  omega

end OpenProofs.Lib.Erdos272HalfPayment

end

section

/- Recovering the physical step from an endpoint pair in either divisor convention. -/

open Finset OpenProofs.Lib.Erdos272Modes OpenProofs.Lib.Erdos272PairCoordinates OpenProofs.Lib.Erdos272Occupied
open OpenProofs.Lib.Erdos272RowLabels OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272StarShape Erdos272

namespace OpenProofs.Lib.Erdos272ModeKeys

def modeDecode272 (o : Bool) (c : Nat) (p : Nat×Nat) : Nat×Nat×Nat×Nat :=
  let d := base272 o ((Nat.dist c p.1).gcd (Nat.dist c p.2))
  if p.2< c then (0,d,(c-p.2)/d,(c-p.1)/d)
  else if c< p.1 then (1,d,(p.1-c)/d,(p.2-c)/d)
  else (2,d,(c-p.1)/d,(p.2-c)/d)

theorem modeCoordinates272 {o : Bool} {c side d i j : Nat} (hs : side<3) (hd : 0< d)
    (hi : 0< i) (hj : 0< j) (free : base272 o d=d) (cop : (base272 o i).Coprime j)
    (left : side=0 → j*d≤ c) (cross : side=2 → i*d≤ c) (same : side≠2 → i< j) :
    modeDecode272 o c (encodeOffsets272 c side d i j) = (side,d,i,j) ∧
      (encodeOffsets272 c side d i j).1 < (encodeOffsets272 c side d i j).2 := by
  have a : 0< i*d := Nat.mul_pos hi hd
  have b : 0< j*d := Nat.mul_pos hj hd
  have unit : base272 o (i.gcd j)=1 := (baseGcd272 o hi).symm.trans cop
  have mult (x y : Nat) : base272 o (x*y)=base272 o x*base272 o y := by
    cases o
    · rfl
    · exact Nat.ordCompl_mul ..
  have g : base272 o ((i*d).gcd (j*d)) = d := by
    rw [Nat.gcd_mul_right,mult,free,unit,one_mul]
  have g' : base272 o ((j*d).gcd (i*d))=d := by rw [Nat.gcd_comm,g]
  have below (z : Nat) (hz : z≤ c) : Nat.dist c (c-z)=z := by
    rw [Nat.dist_eq_sub_of_le_right (Nat.sub_le ..)]; omega
  have above (z : Nat) : Nat.dist c (c+z)=z := by rw [Nat.dist_eq_sub_of_le (Nat.le_add_right ..)]; simp
  interval_cases side
  · have lj := left rfl
    have order := Nat.mul_lt_mul_of_pos_right (same (by decide)) hd
    have li : i*d≤ c := by omega
    have range : c-i*d< c := by omega
    simp [encodeOffsets272,modeDecode272,range,below _ lj,below _ li,g',Nat.sub_sub_self lj,
      Nat.sub_sub_self li,Nat.mul_div_cancel _ hd]
    omega
  · have order := Nat.mul_lt_mul_of_pos_right (same (by decide)) hd
    have range : c< c+i*d := by omega
    simp [encodeOffsets272,modeDecode272,range,above,g,Nat.mul_div_cancel _ hd]
    omega
  · have li := cross rfl
    simp [encodeOffsets272,modeDecode272,below _ li,above,g,Nat.sub_sub_self li,Nat.mul_div_cancel _ hd]
    omega

theorem sameDecodedSide272 (o : Bool) (c : Nat) (p : Nat×Nat) :
    (modeDecode272 o c p).1=(decodeOffsets272 c p).1 := by
  unfold modeDecode272 decodeOffsets272
  split_ifs <;> rfl

theorem modeRowMember272 {o : Bool} {N c d i j s : Nat} (hd : 0 < d) (hs : s < 3) (hi : 0 < i) (hj : 0 < j)
    (free : base272 o d=d) (cop : (base272 o i).Coprime j) (left : s=0 → j*d ≤ c) (cross : s=2 → i*d ≤ c) (same : s≠2 → i < j)
    {F : Finset (Finset Nat)} (hf : IsArithInterSet N F) {S : Finset Nat}
    (mem : S∈F) (ap : progressionMember272 S) (center : c∈S)
    (contains : (encodeOffsets272 c s d i j).1∈S ∧ (encodeOffsets272 c s d i j).2∈S) :
    pairForLabel272 c d (s,i,j)∈occupied272 N c F ∧
      modeDecode272 o c (endpoints272 (pairForLabel272 c d (s,i,j)))=(s,d,i,j) := by
  classical
  let f := encodeOffsets272 c s d i j
  have sorted : f.1 < f.2 := (modeCoordinates272 hs hd hi hj free cop left cross same).2
  have ni := Nat.mul_pos hi hd
  have nj := Nat.mul_pos hj hd
  have no : f.1≠c ∧ f.2≠c := by
    dsimp [f,encodeOffsets272]
    split_ifs with eq e
    · have bound := left eq
      have lt := Nat.mul_lt_mul_of_pos_right (same (by omega)) hd
      omega
    · omega
    · have bound := cross (by omega)
      omega
  have fit : twoSet272 f ⊆ S := insert_subset_iff.mpr ⟨contains.1,singleton_subset_iff.mpr contains.2⟩
  have sz : #(twoSet272 f)=2 := by simp [twoSet272,sorted.ne]
  have nc : c∉twoSet272 f := by simp [twoSet272,Ne.symm no.1,Ne.symm no.2]
  refine ⟨?_,?_⟩
  swap
  · rw [show endpoints272 (pairForLabel272 c d (s,i,j))=f from recoverEndpoints272 sorted]
    exact (modeCoordinates272 hs hd hi hj free cop left cross same).1
  simp only [occupied272,mem_filter]
  refine ⟨mem_powersetCard.mpr ⟨?_,sz⟩,S,mem,center,ap,fit⟩
  intro z hz
  have he : z≠c := by intro eq; subst z; exact nc hz
  exact mem_erase.mpr ⟨he,mem_powerset.mp (hf.1 mem) (fit hz)⟩

noncomputable def modeRows272 (o : Bool) (a b : Nat) (R : Finset (Nat×Nat)) :=
  (({0} : Finset Nat)×ˢgoodSide272 o a)∪({1}×ˢgoodSide272 o b)∪({2}×ˢgoodCross272 o a b R)

theorem modeWitness272 {o : Bool} {N c d a b : Nat} (hd : 0 < d) (free : base272 o d=d) {R : Finset (Nat×Nat)}
    {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (actual : ∀ v∈R, v.1*d ≤ c ∧ shapeSet272 c ⟨d,v.1,v.2⟩∈F ∧ progressionMember272 (shapeSet272 c ⟨d,v.1,v.2⟩))
    (maxA : ∃ v∈R, v.1=a) (maxB : ∃ v∈R, v.2=b) {t : Nat×Nat×Nat} (ht : t∈modeRows272 o a b R) :
    pairForLabel272 c d t∈occupied272 N c F ∧
      modeDecode272 o c (endpoints272 (pairForLabel272 c d t))=(t.1,d,t.2.1,t.2.2) := by
  obtain ⟨s,i,j⟩ := t
  have inc {h : Nat} (mem : (i,j)∈goodSide272 o h) :
      0 < i ∧ 0 < j ∧ i < j ∧ j ≤ h ∧ (base272 o i).Coprime j := by
    obtain ⟨base,ij⟩ := mem_filter.mp mem
    obtain ⟨box,cop⟩ := mem_filter.mp base
    obtain ⟨x,y⟩ := mem_product.mp box
    exact ⟨(mem_Ioc.mp x).1,(mem_Ioc.mp y).1,ij,(mem_Ioc.mp y).2,cop⟩
  have center (v : Nat×Nat) (h : v.1*d ≤ c) : c∈shapeSet272 c ⟨d,v.1,v.2⟩ := by
    simpa using shapeLeftPoint272 (j:=v.2) h (Nat.zero_le v.1)
  rcases mem_union.mp ht with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨hs,hij⟩ := mem_product.mp h
      obtain rfl : s=0 := mem_singleton.mp hs
      obtain ⟨hi,hj,ij,ja,cop⟩ := inc hij
      obtain ⟨v,hv,va⟩ := maxA
      obtain ⟨cap,mem,ap⟩ := actual _ hv
      have bound : j ≤ v.1 := va ▸ ja
      exact modeRowMember272 hd (by decide) hi hj free cop (fun _ => (Nat.mul_le_mul_right d bound).trans cap)
        (by omega) (fun _ => ij) hf mem ap (center _ cap)
        ⟨shapeLeftPoint272 cap bound,shapeLeftPoint272 cap (ij.le.trans bound)⟩
    · obtain ⟨hs,hij⟩ := mem_product.mp h
      obtain rfl : s=1 := mem_singleton.mp hs
      obtain ⟨hi,hj,ij,jb,cop⟩ := inc hij
      obtain ⟨v,hv,vb⟩ := maxB
      obtain ⟨cap,mem,ap⟩ := actual _ hv
      have bound : j ≤ v.2 := vb ▸ jb
      exact modeRowMember272 hd (by decide) hi hj free cop (by omega) (by omega) (fun _ => ij) hf mem ap (center _ cap)
        ⟨shapeRightPoint272 cap (ij.le.trans bound),shapeRightPoint272 cap bound⟩
  · obtain ⟨hs,hij⟩ := mem_product.mp h
    obtain rfl : s=2 := mem_singleton.mp hs
    simp only [goodCross272,mem_filter] at hij
    obtain ⟨box,cp⟩ := mem_filter.mp hij.1
    obtain ⟨v,hv,il,jr⟩ := hij.2
    obtain ⟨cap,mem,ap⟩ := actual _ hv
    obtain ⟨xl,yr⟩ := mem_product.mp box
    exact modeRowMember272 hd (by decide) (mem_Ioc.mp xl).1 (mem_Ioc.mp yr).1 free cp (by omega)
      (fun _ => (Nat.mul_le_mul_right d il).trans cap) (by omega) hf mem ap (center _ cap)
      ⟨shapeLeftPoint272 cap il,shapeRightPoint272 cap jr⟩

end OpenProofs.Lib.Erdos272ModeKeys

end

section

/- An independent one-dimensional bound when no step-one progressions occur. -/

open Finset OpenProofs.Lib.Erdos272CapAlgebra OpenProofs.Lib.Erdos272ChainCap

namespace OpenProofs.Lib.Erdos272Bands

def firstStep272 (o : Bool) : Nat := if o then 2 else 3
def commonWeight272 (o : Bool) : ℚ := if o then 3/10 else 3/20

theorem bandLimit272 (o : Bool) {x : ℚ} (lo : 23/256≤ x) (hi : x≤1/2) :
    (∑ d∈Icc (firstStep272 o) 11,chainCap272 x (1/(d:ℚ)))+1/200 ≤ commonWeight272 o*(1-x)^2/2 := by
  have bound (a b : ℚ) (a₀ : 0≤ a) (b₁ : b≤1) (ax : a≤ x) (xb : x≤ b)
      (cert : (∑ d∈Icc (firstStep272 o) 11,chainCap272 a (1/(d:ℚ)))+1/200≤ commonWeight272 o*(1-b)^2/2) :
      (∑ d∈Icc (firstStep272 o) 11,chainCap272 x (1/(d:ℚ)))+1/200≤ commonWeight272 o*(1-x)^2/2 := by
    have sums := sum_le_sum (s:=Icc (firstStep272 o) 11) (fun d _ => chainMono272 a₀ (show 0≤1/(d:ℚ) by positivity) ax le_rfl)
    have sq := pow_le_pow_left₀ (sub_nonneg.mpr b₁) (show 1-b≤1-x by linarith) 2
    have wp : 0≤ commonWeight272 o := by cases o <;> norm_num [commonWeight272]
    have scaled := mul_le_mul_of_nonneg_left sq wp
    linarith only [sums,scaled,cert]
  by_cases h0 : x≤1/8
  · apply bound (23/256) (1/8) (by norm_num) (by norm_num) (by linarith) (by linarith)
    cases o <;> norm_num [firstStep272,commonWeight272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
  by_cases h1 : x≤1/6
  · apply bound (1/8) (1/6) (by norm_num) (by norm_num) (by linarith) (by linarith)
    cases o <;> norm_num [firstStep272,commonWeight272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
  by_cases h2 : x≤1/5
  · apply bound (1/6) (1/5) (by norm_num) (by norm_num) (by linarith) (by linarith)
    cases o <;> norm_num [firstStep272,commonWeight272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
  by_cases h3 : x≤1/4
  · apply bound (1/5) (1/4) (by norm_num) (by norm_num) (by linarith) (by linarith)
    cases o <;> norm_num [firstStep272,commonWeight272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
  by_cases h4 : x≤1/3
  · apply bound (1/4) (1/3) (by norm_num) (by norm_num) (by linarith) (by linarith)
    cases o <;> norm_num [firstStep272,commonWeight272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
  apply bound (1/3) (1/2) (by norm_num) (by norm_num) (by linarith) (by linarith)
  cases o <;> norm_num [firstStep272,commonWeight272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]

end OpenProofs.Lib.Erdos272Bands

end

section

/- A direct same-side count via symmetry of the odd part of the common divisor. -/

open Finset OpenProofs.Lib.Erdos272Modes OpenProofs.Lib.Erdos272SieveCounts
open OpenProofs.Lib.Erdos272OddCounts OpenProofs.Lib.Erdos272SameSide OpenProofs.Lib.Erdos272Sieve
open OpenProofs.Lib.Erdos272SmallSieve

namespace OpenProofs.Lib.Erdos272ModeSides

theorem sameRange272 (o : Bool) (m : Nat) :
    sideLower272 o*(m:ℚ)^2-24*m-1 ≤ #(goodSide272 o m) := by
  cases o
  · have lo := (sameSideEstimates272 m).1
    have v := mul_le_mul_of_nonneg_right sieveRounding272.2.1 (sq_nonneg (m:ℚ))
    change 2995/10000*(m:ℚ)^2-24*m-1≤#(increasingCoprime272 m)
    linarith only [lo,v,sq_nonneg (m:ℚ),Nat.cast_nonneg (α:=ℚ) m]
  · let A := goodRect272 true m m
    let L := goodSide272 true m
    let D := (Ioc 0 m).image (fun x => (x,x))
    have sw {x y : Nat} (hx : 0< x) (hy : 0< y) : (base272 true x).Coprime y ↔ (base272 true y).Coprime x := by
      simp only [Nat.Coprime,baseGcd272 true hx,baseGcd272 true hy,Nat.gcd_comm x y]
    have sub : A⊆(L∪L.image Prod.swap)∪D := by
      intro q h
      obtain ⟨x,y⟩ := q
      obtain ⟨box,co⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp box
      rcases lt_trichotomy x y with xy|rfl|yx
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,xy⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,(sw (mem_Ioc.mp hx).1 (mem_Ioc.mp hy).1).mp co⟩,yx⟩,rfl⟩))
    have a := (card_le_card sub).trans (card_union_le ..)
    have b := card_union_le L (L.image Prod.swap)
    have d : #D≤ m := (card_image_le).trans_eq (by simp [Nat.card_Ioc])
    have bound : #A≤2*#L+m := by have := card_image_le (s:=L) (f:=Prod.swap); omega
    have total : #A+#(oddBadBox272 m m)=m*m := by
      simpa only [A,goodRect272,base272,ite_true,oddBadBox272,sieveBox272,card_product,Nat.card_Ioc,Nat.sub_zero]
        using card_filter_add_card_filter_not (s:=sieveBox272 m m) (fun q => (ordCompl[2] q.1).Coprime q.2)
    have tr : (#A:ℚ)+#(oddBadBox272 m m)=(m:ℚ)*m := by exact_mod_cast total
    have br : (#A:ℚ)≤2*#L+m := by exact_mod_cast bound
    have coef : oddBadCoeff272≤1972/10000 := sieveRounding272.2.2.2.2.1.le
    have v := mul_le_mul_of_nonneg_right coef (sq_nonneg (m:ℚ))
    change 3992/10000*(m:ℚ)^2-24*m-1≤#L
    linarith only [tr,br,v,oddBadEstimate272 m m,Nat.cast_nonneg (α:=ℚ) m,sq_nonneg (m:ℚ)]

end OpenProofs.Lib.Erdos272ModeSides

end

section

/- A sufficiently numerous, nonconcentrated crooked family has intermediate minimum size. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272FewCrooked OpenProofs.Lib.Erdos272HeavyFamily
open OpenProofs.Lib.Erdos272Incidence OpenProofs.Lib.Erdos272Cross OpenProofs.Lib.Erdos272Family
open OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272WorldMinimum

theorem middleMinimum272 {N : Nat} {F C : Finset (Finset Nat)} (hn : 1000000≤ N) (hf : IsArithInterSet N F)
    (size : 2≤#F) (sub : C⊆F) (bad : ∀ S∈C,¬progressionMember272 S)
    (many : 7*N^2≤100*#C) (thin : ∀ x∈Icc 1 N,1000*#(through272 C x)≤9*N^2) :
    ∃ S∈C, (∀ T∈C,#S≤#T) ∧ N<10000*#S^2 ∧ #S^2≤50*N := by
  let U := Icc 1 N
  have uc : #U=N := by simp [U,Nat.card_Icc]
  have pos : 0< N := by omega
  have pop : 0<#C := by have := Nat.pow_pos pos (n:=2); omega
  obtain ⟨S,hs,least⟩ := C.exists_min_image Finset.card (card_pos.mp pop)
  let k := #S
  have sU : S⊆U := mem_powerset.mp (hf.1 (sub hs))
  have meet (A) (ha : A∈C) (B) (hb : B∈C) := meetsFamily272 hf size (sub ha) (sub hb)
  have co (x) (hx : x∈U) (y) (hy : y∈U) (ne : x≠y) : #(jointly272 C x y)≤2*#U := by
    rw [uc]
    have := sharpJoint272 hf sub bad hx hy ne
    have := rootError272 hn
    omega
  have moment := secondMomentUpper272 (U:=U) 2 (fun T hT => mem_powerset.mp (hf.1 (sub hT)))
    (fun x _ => by rw [uc]; exact centerSquare272 (x:=x) hf sub bad) co
  rw [uc] at moment
  have minCost := sum_le_sum (s:=C) (fun T hT => Nat.pow_le_pow_left (least T hT) 2)
  simp only [sum_const,Nat.nsmul_eq_mul] at minCost
  have upper : k^2≤50*N := by
    have a := Nat.mul_le_mul_right (k^2) many
    have m := Nat.mul_le_mul_left 100 (minCost.trans moment)
    apply Nat.le_of_mul_le_mul_right (show k^2*N^2≤(50*N)*N^2 by
      change #C*k^2≤_ at minCost
      nlinarith only [a,m,Nat.zero_le (N^3)])
    exact Nat.pow_pos pos
  refine ⟨S,hs,least,?_,upper⟩
  by_contra! err
  change 10000*k^2≤ N at err
  have kscale : 200*k≤ N := by
    by_cases h : k=0
    · simp [h]
    have := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero h)
    nlinarith only [this,err]
  obtain ⟨x,_,xs,_⟩ := meet S hs S hs
  obtain ⟨c,hc,most⟩ := S.exists_max_image (fun z => #(through272 C z)) ⟨x,xs⟩
  have hits := countHits272 S C (fun T ht => by obtain ⟨z,_,v,w⟩ := meet S hs T ht; exact ⟨z,v,w⟩)
  have dc := hits.trans (sum_le_sum most)
  simp only [sum_const,Nat.nsmul_eq_mul] at dc
  change #C≤ k*#(through272 C c) at dc
  let E := C \ through272 C c
  have outer (b) (hb : b∈S) : #(through272 E b)≤67*k*N := by
    have eq : through272 E b=through272 C b \ through272 C c := by ext T; simp [through272,E,and_assoc,and_comm]
    rw [eq]
    by_cases same : b=c
    · simp [same]
    have inter : through272 C c ∩ through272 C b=jointly272 C c b := by ext T; simp [through272,jointly272,and_assoc,and_left_comm,and_comm]
    have joint := co c (sU hc) b (sU hb) (Ne.symm same)
    rw [uc] at joint
    have balance := card_sdiff_add_card_inter (through272 C c) (through272 C b)
    rw [inter] at balance
    let A := through272 C c \ through272 C b
    let B := through272 C b \ through272 C c
    have enough : 6*N^2≤100*k*#A := by
      have m := Nat.mul_le_mul_left k joint
      have sum := congrArg (fun z : Nat => k*z) balance
      have scale := Nat.mul_le_mul_right N kscale
      change k*(#A+#(jointly272 C c b))=k*#(through272 C c) at sum
      nlinarith only [many,dc,m,sum,scale]
    have pairs := crossStars272 (U:=U) (C:=C) 2 meet co (sU hb) (sU hc)
    rw [uc] at pairs
    change #A*#B≤_ at pairs
    have combine := Nat.mul_le_mul_right (#B) enough
    have limit := Nat.mul_le_mul_left (100*k) pairs
    change #B≤67*k*N
    apply Nat.le_of_mul_le_mul_right (show #B*(6*N^2)≤(67*k*N)*(6*N^2) by
      nlinarith only [combine,limit,Nat.zero_le (k*N^3)])
    exact Nat.mul_pos (by decide) (Nat.pow_pos pos)
  have outerCount := countHits272 S E (fun T ht => by
    obtain ⟨z,_,v,w⟩ := meet S hs T (mem_sdiff.mp ht).1
    exact ⟨z,v,w⟩)
  have extBound := outerCount.trans (sum_le_sum outer)
  simp only [sum_const,Nat.nsmul_eq_mul] at extBound
  change #E≤ k*(67*k*N) at extBound
  have split : #E+#(through272 C c)=#C := card_sdiff_add_card_eq_card (filter_subset ..)
  have ct := thin c (sU hc)
  have scale := Nat.mul_le_mul_right N err
  nlinarith only [ct,scale,extBound,split,many,Nat.pow_pos pos (n:=2)]

end OpenProofs.Lib.Erdos272WorldMinimum

end

section

/- Comparing the actual hitting-pair count with the complement's full triangle. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272OneSet

namespace OpenProofs.Lib.Erdos272SmallHit

theorem pairsHitting272 {N c : Nat} {F : Finset (Finset Nat)} {B : Finset Nat} (inside : B⊆Icc 1 N) :
    (#((availablePairs272 N c F).filter (fun q => (q∩B).Nonempty)):ℚ) ≤ (#B:ℚ)*N-(#B:ℚ)^2/2 := by
  classical
  let U := Icc 1 N
  let A := (availablePairs272 N c F).filter (fun q => (q∩B).Nonempty)
  let M := (U \ B).powersetCard 2
  have sub : A∪M⊆U.powersetCard 2 := by
    intro q h
    rcases mem_union.mp h with h|h
    · obtain ⟨fit,sz⟩ := mem_powersetCard.mp (mem_filter.mp (mem_filter.mp h).1).1
      exact mem_powersetCard.mpr ⟨fit.trans (erase_subset ..),sz⟩
    · obtain ⟨fit,sz⟩ := mem_powersetCard.mp h
      exact mem_powersetCard.mpr ⟨fit.trans sdiff_subset,sz⟩
  have dis : Disjoint A M := by
    apply disjoint_left.mpr
    intro q ha hm
    obtain ⟨x,hx⟩ := (mem_filter.mp ha).2
    exact (mem_sdiff.mp ((mem_powersetCard.mp hm).1 (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
  have cardU : #U=N := by simp [U,Nat.card_Icc]
  have sizeB : #B≤ N := cardU ▸ card_le_card inside
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis,show #M=(N-#B).choose 2 by
    change (#((U \ B).powersetCard 2))=_
    rw [card_powersetCard,card_sdiff_of_subset (show B⊆U from inside),cardU],card_powersetCard,cardU] at bound
  have cast : (#A:ℚ)+((N-#B).choose 2:ℚ)≤(N.choose 2:ℚ) := by exact_mod_cast bound
  rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub sizeB] at cast
  change (#A:ℚ) ≤ _
  linarith [Nat.cast_nonneg (α:=ℚ) (#B)]

theorem shortCenter272 {N c : Nat} {F C : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sub : C⊆F) (cs : ∀ S∈C,c∈S) (bad : ∀ S∈C,¬progressionMember272 S)
    {B : Finset Nat} (hb : B∈F) (off : c∉B) (short : 100*#B≤9*N) :
    (#C:ℚ) ≤ (1719/20000:ℚ)*N^2+432*N*(N.sqrt+1) := by
  have single := singleOffcenter272 hf sub cs bad hb off
  let a := #((availablePairs272 N c F).filter (fun q => (q∩B).Nonempty))
  have cast : (#C:ℚ)≤(a:ℚ)+#B*(432*((N.sqrt:ℚ)+1)) := by exact_mod_cast single
  have triangle := pairsHitting272 (F:=F) (c:=c) (mem_powerset.mp (hf.1 hb))
  change (a:ℚ)≤_ at triangle
  have r : (100:ℚ)*#B≤9*N := by exact_mod_cast short
  have n := Nat.cast_nonneg (α:=ℚ) N
  have b := Nat.cast_nonneg (α:=ℚ) (#B)
  have sq := mul_nonneg (show (0:ℚ)≤9/100*N-#B by linarith)
    (show (0:ℚ)≤(2-9/100)*N-#B by linarith)
  have cost := mul_le_mul_of_nonneg_right (show (#B:ℚ)≤ N by linarith) (show (0:ℚ)≤432*(N.sqrt+1) by positivity)
  nlinarith only [cast,triangle,sq,cost]

end OpenProofs.Lib.Erdos272SmallHit

end

section

/- Interpolating the private-pair inequalities for a real family and an off-center member. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Occupied
open OpenProofs.Lib.Erdos272OneSet OpenProofs.Lib.Erdos272KilledCount OpenProofs.Lib.Erdos272PureStar
open OpenProofs.Lib.Erdos272Surplus OpenProofs.Lib.Erdos272WeightSum

namespace OpenProofs.Lib.Erdos272MixedBudget

def charge272 (tau : ℚ) (K J : Finset (Finset Nat)) (q : Finset Nat) :=
  (if q∈K then tau/2 else 0)+(if q∈J then 1-tau else 0)

theorem chargedCrooked272 {N c : Nat} {F C K J : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sc : C⊆F) (cc : ∀ S∈C,c∈S) (bad : ∀ S∈C,¬progressionMember272 S)
    (killed : ∀ q∈K,∃ D∈F,c∉D ∧ ¬(q∩D).Nonempty)
    {B : Finset Nat} (hb : B∈F) (off : c∉B) (miss : ∀ q∈J,¬(q∩B).Nonempty)
    {tau : ℚ} (t₀ : 0≤ tau) (t₁ : tau≤1) :
    (#C:ℚ)+(∑ q∈availablePairs272 N c F, charge272 tau K J q) ≤
      #(availablePairs272 N c F)+4*N+#B*(432*(N.sqrt+1):ℚ) := by
  classical
  let A := availablePairs272 N c F
  let H := A.filter fun q => (q∩B).Nonempty
  have sub : H⊆A \ (A∩J) := by
    intro q h
    have he := mem_filter.mp h
    exact mem_sdiff.mpr ⟨he.1,fun inc => miss q (mem_inter.mp inc).2 he.2⟩
  have dis := card_sdiff_add_card_eq_card (show A∩J⊆A from inter_subset_left)
  have h := singleOffcenter272 hf sc cc bad hb off
  change #C≤#H+_ at h
  have fit := card_le_card sub
  have q₁ : (#C:ℚ)+#(A∩J)≤#A+#B*(432*((N.sqrt:ℚ)+1)) := by
    exact_mod_cast (show #C+#(A∩J)≤#A+#B*(432*(N.sqrt+1)) by omega)
  have q₂ : (2:ℚ)*#C+#(A∩K)≤2*#A+8*N := by exact_mod_cast killedCrooked272 hf sc cc bad killed
  have kterm := mul_le_mul_of_nonneg_left q₂ (show (0:ℚ)≤ tau/2 by linarith)
  have jterm := mul_le_mul_of_nonneg_left q₁ (sub_nonneg.mpr t₁)
  have rem := mul_le_mul_of_nonneg_right t₁ (show (0:ℚ)≤4*N by positivity)
  have rem' := mul_nonneg t₀ (show (0:ℚ)≤#B*(432*((N.sqrt:ℚ)+1)) by positivity)
  have bk (V : Finset (Finset Nat)) (w : ℚ) :
      (∑ q∈A,if q∈V then w else 0)=#(A∩V)*w := by
    rw [←sum_filter]
    have eq : A.filter (fun q => q∈V)=A∩V := by ext; simp
    simp [eq]
  change (#C:ℚ)+(∑ q∈A,charge272 tau K J q)≤_
  simp only [charge272,sum_add_distrib,bk]
  change _≤(#A:ℚ)+_+_
  linarith only [kterm,jterm,rem,rem']

theorem mixedFamily272 {N c : Nat} {F C P K J : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sc : C⊆F) (sp : P⊆F) (cc : ∀ S∈C,c∈S) (cp : ∀ S∈P,c∈S)
    (bad : ∀ S∈C,¬progressionMember272 S) (ap : ∀ S∈P,progressionMember272 S) (big : ∀ S∈P,2≤#S)
    (killed : ∀ q∈K,∃ D∈F,c∉D ∧ ¬(q∩D).Nonempty)
    {B : Finset Nat} (hb : B∈F) (off : c∉B) (miss : ∀ q∈J,¬(q∩B).Nonempty)
    {tau : ℚ} (t₀ : 0≤ tau) (t₁ : tau≤1) {l r s : ℚ} (test : weightTest272 l r s) :
    (#C:ℚ)+#P+(∑ q∈((Icc 1 N).erase c).powersetCard 2,
      min (1-pairWeight272 l r s c q) (charge272 tau K J q)) ≤
    (#((Icc 1 N).erase c)).choose 2+4000004000005*N+#B*(432*(N.sqrt+1):ℚ) := by
  classical
  let A := availablePairs272 N c F
  let U := occupied272 N c F
  let V := ((Icc 1 N).erase c).powersetCard 2
  let W := pairWeight272 l r s c
  let D (q) := min (1-W q) (charge272 tau K J q)
  have pBound := starredWeighted272 hf sp cp big ap test
  have cBound := chargedCrooked272 hf sc cc bad killed hb off miss t₀ t₁
  have lowerA : (∑ q∈A,D q)≤∑ q∈A,charge272 tau K J q := sum_le_sum fun q _ => min_le_right ..
  have lowerU : (∑ q∈U,W q)+(∑ q∈U,D q)≤(#U:ℚ) := by
    rw [←sum_add_distrib]
    have row (q) (_ : q∈U) : W q+D q≤1 := by dsimp [D]; linarith only [min_le_left (1-W q) (charge272 tau K J q)]
    simpa using sum_le_sum row
  have sep : Disjoint U A := by
    apply disjoint_left.mpr
    intro q hu ha
    obtain ⟨S,hs,cs,ap,qs⟩ := (mem_filter.mp hu).2
    exact (mem_filter.mp ha).2 S hs cs ap qs
  have eq : U∪A=V := by
    ext q
    constructor
    · intro h
      rcases mem_union.mp h with h|h <;> exact (mem_filter.mp h).1
    · intro h
      by_cases u : q∈U
      · exact mem_union_left _ u
      exact mem_union_right _ (mem_filter.mpr ⟨h,fun S hs cs ap qs => u (mem_filter.mpr ⟨h,S,hs,cs,ap,qs⟩)⟩)
  have rc : (#U:ℚ)+#A=(#((Icc 1 N).erase c)).choose 2 := by exact_mod_cast usedAndFree272 N c F
  change (#C:ℚ)+#P+(∑ q∈V,D q)≤_
  rw [←eq,sum_union sep]
  change (#P:ℚ)≤(∑ q∈U,W q)+_ at pBound
  change (#C:ℚ)+(∑ q∈A,charge272 tau K J q)≤(#A:ℚ)+_+_ at cBound
  linarith only [pBound,cBound,lowerA,lowerU,rc]

end OpenProofs.Lib.Erdos272MixedBudget

end

section

/- Two good edges bracketing the original anchors force the point into their good core. -/

open Finset OpenProofs.Lib.Erdos272WorldCores OpenProofs.Lib.Erdos272OrientedCore
open OpenProofs.Lib.Erdos272Grid OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Witness

namespace OpenProofs.Lib.Erdos272Bracket

theorem hullResidue272 {T : Finset Nat} (tn : T.Nonempty) (d x : Nat)
    (one : ∀ y∈T,x ≡ y [MOD d]) {z : Nat} (hz : z∈arithHull272 T tn) : x ≡ z [MOD d] := by
  have min := one _ (T.min'_mem tn)
  have dvd : d∣hullStep272 T tn := dvd_gcd (fun y hy => (Nat.modEq_iff_dvd' (T.min'_le y hy)).mp (min.symm.trans (one y hy)))
  obtain ⟨i,h⟩ := mem_filter.mp hz
  exact min.trans ((Nat.modEq_iff_dvd' (mem_Icc.mp i).1).mpr (dvd.trans h))

theorem segmentMem272 {P : Finset Nat} {a d x y z : Nat} {l : ℕ∞}
    (ap : (P:Set Nat).IsAPOfLengthWith l a d) (hx : x∈P) (hy : y∈P)
    (range : min x y≤ z ∧ z≤ max x y) (same : x ≡ z [MOD d]) : z∈P := by
  rcases le_total x y with le|le
  · rw [min_eq_left le,max_eq_right le] at range
    exact intermediatePoint272 ap hx hy range.1 range.2 ((Nat.modEq_iff_dvd' range.1).mp same)
  · rw [min_eq_right le,max_eq_left le] at range
    exact intermediatePoint272 ap hy hx range.1 range.2 ((Nat.modEq_iff_dvd' range.1).mp ((progressionResidue272 ap hy hx).trans same))

theorem bracketGood272 {S : Finset Nat} {x a b u v d : Nat} (hd : 0< d)
    (left : u≤ a) (mid : a≤ b) (right : b≤ v+d)
    (gridA : u ≡ a [MOD d]) (gridB : u ≡ b [MOD d]) (gridV : u ≡ v [MOD d])
    (fitsU : fitsTriple272 S u (u+d) x) (fitsV : fitsTriple272 S v (v+d) x) :
    fitsTriple272 S a b x := by
  let T : Finset Nat := {a,b,x}
  have hn : T.Nonempty := ⟨a,by simp [T]⟩
  have edges (t) (h : fitsTriple272 S t (t+d) x) :
      ∃ P : Finset Nat, ∃ (l : ℕ∞) (s e : Nat), (P:Set Nat).IsAPOfLengthWith l s e ∧ P⊆S ∧ t∈P ∧ t+d∈P ∧ x∈P := by
    simpa only [one_mul] using OpenProofs.Lib.Erdos272ExceptionalPoint.gridTriple272 hd (by decide : 0<1)
      (show fitsTriple272 S t (t+1*d) x by simpa only [one_mul] using h)
  obtain ⟨P,l,s,e,ap,fit,up,ud,xp⟩ := edges u fitsU
  obtain ⟨Q,k,r,f,aq,fit',vq,vd,xq⟩ := edges v fitsV
  have d₁ : e∣d := by simpa using stepDividesDiff272 ap up ud
  have d₂ : f∣d := by simpa using stepDividesDiff272 aq vq vd
  have all {m : Nat} (g : x ≡ u [MOD m]) (dv : m∣d) (y) (hy : y∈T) : x ≡ y [MOD m] := by
    rcases (show y=a ∨ y=b ∨ y=x by simpa [T] using hy) with e|e|e
    · exact e ▸ g.trans (gridA.of_dvd dv)
    · exact e ▸ g.trans (gridB.of_dvd dv)
    · exact e ▸ Nat.ModEq.refl _
  intro z hz
  have one := hullResidue272 hn e x (all (progressionResidue272 ap xp up) d₁) hz
  have two := hullResidue272 hn f x (all ((progressionResidue272 aq xq vq).trans (gridV.of_dvd d₂).symm) d₂) hz
  have lo := (mem_Icc.mp (mem_filter.mp hz).1).1
  have hi := (mem_Icc.mp (mem_filter.mp hz).1).2
  have low : min x u≤ T.min' hn := by
    have w := T.min'_mem hn
    rcases (show T.min' hn=a ∨ T.min' hn=b ∨ T.min' hn=x by simpa only [T,mem_insert,mem_singleton] using w) with h|h|h <;> omega
  change T.min' hn≤ z at lo
  change z≤ T.max' hn at hi
  have high : T.max' hn≤ max x (v+d) := by
    have w := T.max'_mem hn
    rcases (show T.max' hn=a ∨ T.max' hn=b ∨ T.max' hn=x by simpa only [T,mem_insert,mem_singleton] using w) with h|h|h <;> omega
  by_cases first : min x u≤ z ∧ z≤ max x u
  · exact fit (segmentMem272 ap xp up first one)
  exact fit' (segmentMem272 aq xq vd (by omega) two)
end OpenProofs.Lib.Erdos272Bracket

end

section

/- Charging actual off-center intervals to pairs on the right of the center. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272HalfPayment OpenProofs.Lib.Erdos272IntervalPayment
open OpenProofs.Lib.Erdos272IntervalPairs OpenProofs.Lib.Erdos272Occupied OpenProofs.Lib.Erdos272Star
open OpenProofs.Lib.Erdos272Surplus OpenProofs.Lib.Erdos272WeightSum OpenProofs.Lib.Erdos272PairCoordinates

namespace OpenProofs.Lib.Erdos272RightIntervals

theorem rightIntervals272 {N c : Nat} {F C P : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sc : C⊆F) (sp : P⊆F) (cc : ∀ S∈C,c∈S) (cp : ∀ S∈P,c∈S)
    (bad : ∀ S∈C,¬progressionMember272 S) (ap : ∀ S∈P,progressionMember272 S) (big : ∀ S∈P,2≤#S)
    {L R : Nat} (I : Finset (Nat × Nat))
    (inside : ∀ t∈I,Icc t.1 t.2 ∈ F)
    (bounds : ∀ t∈I, c< t.1 ∧ t.1≤ L ∧ R≤ t.2 ∧ t.2≤ N)
    (overlap : L≤ R) (hL : ∃ t∈I, t.1=L) (hR : ∃ t∈I, t.2=R) :
    2*(#P+#C+#I) ≤ 2*(#((Icc 1 N).erase c)).choose 2+8000008000015*N+5 := by
  let D := gapEdges272 c N I
  let K := D.image twoSet272
  have data {p : Nat×Nat} (hp : p∈D) : c< p.1 ∧ p.1< p.2 ∧ p.2≤ N := by
    obtain ⟨dom,lt,_⟩ := mem_filter.mp hp
    obtain ⟨x,y⟩ := mem_product.mp dom
    exact ⟨(mem_Icc.mp x).1,lt,(mem_Icc.mp y).2⟩
  have pairs : K⊆((Icc 1 N).erase c).powersetCard 2 := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨h₁,h₂,h₃⟩ := data hp
    apply mem_powersetCard.mpr
    exact ⟨insert_subset_iff.mpr ⟨mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩,
      singleton_subset_iff.mpr (mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,h₃⟩⟩)⟩,card_pair h₂.ne⟩
  have killed (q) (hq : q∈K) : ∃ B∈F,c∉B ∧ ¬(q∩B).Nonempty := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨t,ht,miss₁,miss₂⟩ := (mem_filter.mp hp).2.2
    refine ⟨_,inside t ht,fun h => (Nat.not_le_of_gt (bounds t ht).1) (mem_Icc.mp h).1,?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨a,b⟩ := mem_inter.mp hz
    have bound := mem_Icc.mp b
    rcases (show z=p.1 ∨ z=p.2 by simpa [twoSet272] using a) with eq|eq <;> omega
  have weight (q) (hq : q∈K) : pairWeight272 0 (1/2) 0 c q≤1/2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨cp,lt,_⟩ := data hp
    have eq : endpoints272 (twoSet272 p)=p := recoverEndpoints272 lt
    have no : ¬p.2< c := by omega
    norm_num [pairWeight272,eq,retainedWeight272,decodeOffsets272,no,cp]
  have bound := halfPayment272 hf sc sp cc cp bad ap big pairs killed (by norm_num [weightTest272]) weight
  have cnt : #K=#D := by
    apply card_image_of_injOn
    intro p hp z hz h
    have inv := congrArg endpoints272 h
    rwa [show endpoints272 (twoSet272 p)=p from recoverEndpoints272 (data hp).2.1,
      show endpoints272 (twoSet272 z)=z from recoverEndpoints272 (data hz).2.1] at inv
  have budget := intervalPayment272 I bounds overlap hL hR
  change _≤#D+_ at budget
  omega

end OpenProofs.Lib.Erdos272RightIntervals

end

section

/- Two-coordinate rational bounds for aligned step two in the absence of intervals. -/

open Finset OpenProofs.Lib.Erdos272ChainCap OpenProofs.Lib.Erdos272CapAlgebra

namespace OpenProofs.Lib.Erdos272AlignedBands

def offCost272 (v t : ℚ) := chainCap272 v ((1-t)/2)+∑ d∈Icc (3:Nat) 11,chainCap272 v (1/(d:ℚ))

theorem clampParabola272 {c t e : ℚ} (lo : c≤ t) (hi : t≤ e) :
    t*(1-t) ≤ (min e (max c (1/2)))*(1-(min e (max c (1/2)))) := by
  by_cases a : e≤1/2
  · rw [min_eq_left (a.trans (le_max_right ..))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0≤1-e-t by linarith)]
  by_cases b : 1/2≤ c
  · rw [max_eq_left b,min_eq_right (lo.trans hi)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (show 0≤ t+c-1 by linarith)]
  rw [max_eq_right (le_of_not_ge b),min_eq_right (le_of_not_ge a)]
  nlinarith only [sq_nonneg (t-1/2)]

set_option maxHeartbeats 600000 in
theorem alignedBands272 {v t : ℚ} (v₀ : 23/256≤ v) (v₁ : v≤1/2) (t₀ : 0≤ t) (t₁ : t≤1) :
    offCost272 v t+1/5000 ≤ (158/1000)*(1-v)^2/2 ∨ t*(1-t)+162/1000+1/5000≤(1-v)^2/2 := by
  have weighted (a b c : ℚ) (ha : 0≤ a) (hb : b≤1) (av : a≤ v) (vb : v≤ b) (ct : c≤ t)
      (cert : offCost272 a c+1/5000≤158/1000*(1-b)^2/2) :
      offCost272 v t+1/5000≤158/1000*(1-v)^2/2 := by
    have one := chainMono272 ha (show 0≤(1-t)/2 by linarith) av (show (1-t)/2≤(1-c)/2 by linarith)
    have rest := sum_le_sum (s:=Icc (3:Nat) 11) (fun d _ => chainMono272 ha (show 0≤1/(d:ℚ) by positivity) av le_rfl)
    have sq := pow_le_pow_left₀ (sub_nonneg.mpr hb) (show 1-b≤1-v by linarith) 2
    unfold offCost272 at cert ⊢
    linarith only [one,rest,cert,sq]
  have direct (b c e : ℚ) (hb : b≤1) (vb : v≤ b) (ct : c≤ t) (te : t≤ e)
      (cert : (min e (max c (1/2)))*(1-(min e (max c (1/2))))+162/1000+1/5000≤(1-b)^2/2) :
      t*(1-t)+162/1000+1/5000≤(1-v)^2/2 := by
    have sq := pow_le_pow_left₀ (sub_nonneg.mpr hb) (show 1-b≤1-v by linarith) 2
    linarith only [cert,sq,clampParabola272 ct te]
  by_cases h0 : v≤(151/512)
  · by_cases h1 : t≤(1/2)
    · by_cases h2 : v≤(197/1024)
      · by_cases h3 : t≤(1/4)
        · by_cases h4 : v≤(289/2048)
          · right
            apply direct (289/2048) 0 (1/4) (by norm_num) (by linarith) (by linarith) (by linarith)
            norm_num
          · by_cases h5 : t≤(1/8)
            · right
              apply direct (197/1024) 0 (1/8) (by norm_num) (by linarith) (by linarith) (by linarith)
              norm_num
            · by_cases h6 : t≤(3/16)
              · right
                apply direct (197/1024) (1/8) (3/16) (by norm_num) (by linarith) (by linarith) (by linarith)
                norm_num
              · by_cases h7 : v≤(683/4096)
                · by_cases h8 : v≤(1261/8192)
                  · right
                    apply direct (1261/8192) (3/16) (1/4) (by norm_num) (by linarith) (by linarith) (by linarith)
                    norm_num
                  · left
                    apply weighted (1261/8192) (683/4096) (3/16) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
                    norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
                · left
                  apply weighted (683/4096) (197/1024) (3/16) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
                  norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
        · by_cases h4 : v≤(289/2048)
          · by_cases h5 : t≤(3/8)
            · by_cases h6 : v≤(473/4096)
              · by_cases h7 : t≤(5/16)
                · right
                  apply direct (473/4096) (1/4) (5/16) (by norm_num) (by linarith) (by linarith) (by linarith)
                  norm_num
                · by_cases h8 : v≤(841/8192)
                  · right
                    apply direct (841/8192) (5/16) (3/8) (by norm_num) (by linarith) (by linarith) (by linarith)
                    norm_num
                  · by_cases h9 : v≤(1787/16384)
                    · right
                      apply direct (1787/16384) (5/16) (3/8) (by norm_num) (by linarith) (by linarith) (by linarith)
                      norm_num
                    · left
                      apply weighted (1787/16384) (473/4096) (5/16) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
                      norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
              · by_cases h7 : v≤(1051/8192)
                · by_cases h8 : t≤(5/16)
                  · right
                    apply direct (1051/8192) (1/4) (5/16) (by norm_num) (by linarith) (by linarith) (by linarith)
                    norm_num
                  · left
                    apply weighted (473/4096) (1051/8192) (5/16) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
                    norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
                · left
                  apply weighted (1051/8192) (289/2048) (1/4) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
                  norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
            · by_cases h6 : v≤(473/4096)
              · by_cases h7 : v≤(841/8192)
                · by_cases h8 : t≤(7/16)
                  · by_cases h9 : v≤(1577/16384)
                    · right
                      apply direct (1577/16384) (3/8) (7/16) (by norm_num) (by linarith) (by linarith) (by linarith)
                      norm_num
                    · left
                      apply weighted (1577/16384) (841/8192) (3/8) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
                      norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
                  · left
                    apply weighted (23/256) (841/8192) (7/16) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
                    norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
                · left
                  apply weighted (841/8192) (473/4096) (3/8) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
                  norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
              · left
                apply weighted (473/4096) (289/2048) (3/8) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
                norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
          · left
            apply weighted (289/2048) (197/1024) (1/4) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
            norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
      · by_cases h3 : t≤(1/4)
        · by_cases h4 : v≤(499/2048)
          · by_cases h5 : t≤(1/8)
            · right
              apply direct (499/2048) 0 (1/8) (by norm_num) (by linarith) (by linarith) (by linarith)
              norm_num
            · left
              apply weighted (197/1024) (499/2048) (1/8) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
              norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
          · left
            apply weighted (499/2048) (151/512) 0 (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
            norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
        · left
          apply weighted (197/1024) (151/512) (1/4) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
          norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
    · by_cases h2 : v≤(197/1024)
      · by_cases h3 : t≤(3/4)
        · by_cases h4 : v≤(289/2048)
          · by_cases h5 : v≤(473/4096)
            · left
              apply weighted (23/256) (473/4096) (1/2) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
              norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
            · left
              apply weighted (473/4096) (289/2048) (1/2) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
              norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
          · left
            apply weighted (289/2048) (197/1024) (1/2) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
            norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
        · left
          apply weighted (23/256) (197/1024) (3/4) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
          norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
      · left
        apply weighted (197/1024) (151/512) (1/2) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
        norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
  · by_cases h1 : v≤(407/1024)
    · left
      apply weighted (151/512) (407/1024) 0 (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
      norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]
    · left
      apply weighted (407/1024) (1/2) 0 (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
      norm_num [offCost272,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,sum_range_succ,chainCap272]

end OpenProofs.Lib.Erdos272AlignedBands

end

section

/- Determinant and endpoint charges for one fixed step and translated right endpoints. -/

open Finset OpenProofs.Lib.Erdos272Modes OpenProofs.Lib.Erdos272ModeSides OpenProofs.Lib.Erdos272ShiftedBox
open OpenProofs.Lib.Erdos272SmallSieve OpenProofs.Lib.Erdos272Surplus

namespace OpenProofs.Lib.Erdos272ShiftedSurplus

def modeTest272 (o : Bool) (beta l r s : ℚ) : Prop :=
  let u := sideLower272 o-l*sideUpper272 o
  let v := sideLower272 o-r*sideUpper272 o
  let z := badRate272 o*beta+s*crossUpper272 o
  0≤ beta ∧ beta≤1 ∧ 0≤ l ∧ l≤1 ∧ 0≤ r ∧ r≤1 ∧ 0≤ s ∧ s≤1 ∧ 0≤ u ∧ 0≤ v ∧ z^2≤4*u*v

theorem shiftedEndpoints272 (o : Bool) (a b t : Nat) {R : Finset (Nat×Nat)} (tb : t≤ b)
    (bounded : R⊆range (a+1)×ˢrange (b+1)) (shifted : ∀ v∈R,0< v.2 → t< v.2) :
    #R≤#(goodCross272 o a b R)+#(shiftedBad272 (base272 o) a t (b-t))+(a+b+2) := by
  classical
  let E := ({0}×ˢrange (b+1))∪(range (a+1)×ˢ{0})
  have sub : R⊆(goodCross272 o a b R∪shiftedBad272 (base272 o) a t (b-t))∪E := by
    intro q hq
    obtain ⟨hi,hj⟩ := mem_product.mp (bounded hq)
    by_cases iz : q.1=0
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr iz,hj⟩))
    by_cases jz : q.2=0
    · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨hi,mem_singleton.mpr jz⟩))
    have x := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have y := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have qx := mem_Ioc.mpr ⟨Nat.pos_of_ne_zero iz,x⟩
    by_cases cop : (base272 o q.1).Coprime q.2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨qx,mem_Ioc.mpr ⟨Nat.pos_of_ne_zero jz,y⟩⟩,cop⟩,q,hq,le_rfl,le_rfl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨qx,mem_Ioc.mpr ⟨shifted q hq (Nat.pos_of_ne_zero jz),by omega⟩⟩,cop⟩))
  have h := (card_le_card sub).trans (card_union_le ..)
  have j := card_union_le (goodCross272 o a b R) (shiftedBad272 (base272 o) a t (b-t))
  have k := card_union_le (({0}:Finset Nat)×ˢrange (b+1)) (range (a+1)×ˢ({0}:Finset Nat))
  simp only [card_product,card_singleton,card_range,one_mul,mul_one] at k
  change #E≤_ at k
  omega

theorem shiftedStep272 (o : Bool) (a b t : Nat) {R : Finset (Nat×Nat)} (tb : t≤ b)
    (bounded : R⊆range (a+1)×ˢrange (b+1)) (shifted : ∀ v∈R,0< v.2 → t< v.2)
    {beta l r s : ℚ} (height : (↑(b-t):ℚ)≤ beta*b+1) (test : modeTest272 o beta l r s) :
    (#R:ℚ) ≤ (1-l)*#(goodSide272 o a)+(1-r)*#(goodSide272 o b)+
      (1-s)*#(goodCross272 o a b R)+100*((a:ℚ)+b+1)+a*(144*(a.sqrt+1):ℚ) := by
  obtain ⟨_,_,hl,hL,hr,hR,hs,hS,hu,hv,det⟩ := test
  have lower (v : ℚ) (w : Nat) (v₀ : 0≤ v) (v₁ : v≤1) :
      (sideLower272 o-v*sideUpper272 o)*(w:ℚ)^2-24*w-1≤(1-v)*#(goodSide272 o w) := by
    have q := mul_le_mul_of_nonneg_left (sameRange272 o w) (sub_nonneg.mpr v₁)
    have ord : sideLower272 o≤ sideUpper272 o := by cases o <;> norm_num [sideLower272,sideUpper272]
    have gain := mul_nonneg (mul_nonneg v₀ (sub_nonneg.mpr ord)) (sq_nonneg (w:ℚ))
    nlinarith only [q,gain,v₀,mul_nonneg v₀ (Nat.cast_nonneg (α:=ℚ) w)]
  have rate : 0≤ badRate272 o ∧ badRate272 o≤1 := by cases o <;> norm_num [badRate272]
  have rectangle := mul_le_mul_of_nonneg_left height (mul_nonneg rate.1 (Nat.cast_nonneg (α:=ℚ) a))
  have bd := normalOddShift272 o a t (b-t)
  have bh : (↑(b-t):ℚ)≤ b := by exact_mod_cast Nat.sub_le b t
  have e : (#R:ℚ)≤#(goodCross272 o a b R)+#(shiftedBad272 (base272 o) a t (b-t))+((a:ℚ)+b+2) := by
    exact_mod_cast shiftedEndpoints272 o a b t tb bounded shifted
  have cr := mul_le_mul_of_nonneg_left (crossRange272 o a b R) hs
  have quad := rationalDet272 (x:=(a:ℚ)) (y:=(b:ℚ)) hu hv det
  have er := mul_le_mul_of_nonneg_right hS (show (0:ℚ)≤ a+b by positivity)
  have ea := mul_le_mul_of_nonneg_right rate.2 (Nat.cast_nonneg (α:=ℚ) a)
  nlinarith only [lower l a hl hL,lower r b hr hR,rectangle,bd,bh,e,cr,quad,er,ea,
    Nat.cast_nonneg (α:=ℚ) a,Nat.cast_nonneg (α:=ℚ) b]

end OpenProofs.Lib.Erdos272ShiftedSurplus

end

section

/- Global privacy and the budget for members containing too many bad triples. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272PrivatePairs

namespace OpenProofs.Lib.Erdos272WorldBudget

def badTriples272 (S : Finset Nat) := (S.powersetCard 3).filter fun q =>
  ∃ h : q.Nonempty, ¬arithHull272 q h ⊆ S

theorem privateTripleBudget272 {N : Nat} {F C : Finset (Finset Nat)} (hf : IsArithInterSet N F) (sub : C⊆F) :
    (∑ S∈C,#(badTriples272 S))≤ N.choose 3 := by
  classical
  have total : #((Icc 1 N).powersetCard 3)=N.choose 3 := by simp [Nat.card_Icc]
  rw [←total,←card_biUnion]
  · apply card_le_card
    intro q hq
    obtain ⟨S,hs,hb⟩ := mem_biUnion.mp hq
    obtain ⟨fits,size⟩ := mem_powersetCard.mp (mem_filter.mp hb).1
    exact mem_powersetCard.mpr ⟨fits.trans (mem_powerset.mp (hf.1 (sub hs))),size⟩
  · intro S hs T ht ne
    apply disjoint_left.mpr
    intro q hq hq'
    obtain ⟨hn,no⟩ := (mem_filter.mp hq).2
    exact ne (privateWitness272 hf hn (sub hs) (sub ht) (mem_powersetCard.mp (mem_filter.mp hq).1).1
      (mem_powersetCard.mp (mem_filter.mp hq').1).1 no)

theorem removeManyTriples272 {N : Nat} {F C : Finset (Finset Nat)} (hn : 1≤ N)
    (hf : IsArithInterSet N F) (sub : C⊆F) :
    36*#(C.filter (fun S => 6*N < #(badTriples272 S))) ≤ N^2 := by
  let E := C.filter (fun S => 6*N < #(badTriples272 S))
  have amount := privateTripleBudget272 hf ((filter_subset ..).trans sub : E⊆F)
  have many := sum_le_sum (s:=E) (f:=fun _ => 6*N) (g:=fun S => #(badTriples272 S)) (fun _ h => (mem_filter.mp h).2.le)
  simp only [sum_const,Nat.nsmul_eq_mul] at many
  have bound := many.trans amount
  have div : 6*(N.choose 3)≤ N^3 := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 3=6 by decide] using Nat.descFactorial_le_pow N 3
  have h := Nat.mul_le_mul_left 6 bound
  apply Nat.le_of_mul_le_mul_right (show (36*#E)*N≤ N^2*N by nlinarith only [h,div]) hn

end OpenProofs.Lib.Erdos272WorldBudget

end

section

/- A short off-center member forces the actual family below one half. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272SmallHit OpenProofs.Lib.Erdos272HeavyFamily
open OpenProofs.Lib.Erdos272FewCrooked OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Family
open OpenProofs.Lib.Erdos272Incidence OpenProofs.Lib.Erdos272APSharp

namespace OpenProofs.Lib.Erdos272ShortCase

theorem shortOffCenter272 {N c : Nat} {F : Finset (Finset Nat)} (large : 10^24≤ N)
    (hf : IsArithInterSet N F) (hc : c∈Icc 1 N)
    (heavy : 9*N^2≤1000*#(through272 (crookedFamily272 F) c))
    {B : Finset Nat} (hb : B∈F) (off : c∉B) (short : 256*(#B-1)≤23*N) : 2*#F≤ N^2 := by
  classical
  by_cases size : 2≤#F
  · let C := crookedFamily272 F
    let P := F.filter progressionMember272
    let A := P.filter fun S => 2≤#S
    let I := P.filter fun S => ¬2≤#S
    let Z := through272 C c
    have sc : C⊆F := filter_subset ..
    have sa : A⊆F := (filter_subset ..).trans (filter_subset ..)
    have si : I⊆F := (filter_subset ..).trans (filter_subset ..)
    have sz : Z⊆C := filter_subset ..
    have bad (S) (hs : S∈C) : ¬progressionMember272 S := (mem_filter.mp hs).2
    have rest := heavyFewOutside272 (M:=2000) (by decide) (by norm_num at large ⊢; omega) hf size sc bad hc heavy
    have central := shortCenter272 hf (sz.trans sc) (fun S hs => (mem_filter.mp hs).2) (fun S hs => bad S (sz hs))
      hb off (by omega)
    have prog := sharpProgressionCount272 (C:=A) (N:=N) (fun S hs => mem_powerset.mp (hf.1 (sa hs))) (by
      intro S hs T ht
      obtain ⟨x,_,h⟩ := meetsFamily272 hf size (sa hs) (sa ht)
      exact ⟨x,h⟩) (fun _ hs => (mem_filter.mp hs).2) (fun _ hs => (mem_filter.mp (mem_filter.mp hs).1).2)
    have tiny := smallSetsBound272 (C:=I) (N:=N) (fun S hs => mem_powerset.mp (hf.1 (si hs))) (by
      intro S hs
      obtain ⟨x,_,hx,_⟩ := meetsFamily272 hf size (si hs) (si hs)
      have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
      have lim : ¬2≤#S := (mem_filter.mp hs).2
      omega)
    have f₁ : #P+#C=#F := card_filter_add_card_filter_not _
    have f₂ : #A+#I=#P := card_filter_add_card_filter_not _
    have f₃ := card_sdiff_add_card_eq_card sz
    have total : (#F:ℚ)≤#A+N+#Z+#(C \ Z) := by exact_mod_cast (show #F≤#A+N+#Z+#(C \ Z) by omega)
    have err : (2000:ℚ)*#(C \ Z)≤(N:ℚ)^2 := by exact_mod_cast rest
    have sq := Nat.sqrt_le' N
    have hr : 1000000≤ N.sqrt := Nat.le_sqrt'.mpr (by norm_num at large ⊢; omega)
    have bounds := (Nat.mul_le_mul_right N.sqrt hr).trans (by simpa [pow_two] using sq)
    have x : (1000000:ℚ)*N.sqrt≤ N := by exact_mod_cast bounds
    have y := mul_le_mul_of_nonneg_right x (Nat.cast_nonneg (α:=ℚ) N)
    have nn : (1000000:ℚ)≤ N := by exact_mod_cast (show 1000000≤ N by omega)
    have nn' := mul_le_mul_of_nonneg_right nn (Nat.cast_nonneg (α:=ℚ) N)
    change (#Z:ℚ)≤_ at central
    exact_mod_cast (show (2:ℚ)*#F≤(N:ℚ)^2 by linarith only [total,err,central,prog,y,nn'])
  · have ones : #F≤1 := by omega
    have pow := Nat.pow_le_pow_left (show 2≤ N by omega) 2
    omega

end OpenProofs.Lib.Erdos272ShortCase

end

section

/- Extracting a uniform or right-sided charge from the exact pair budget. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272MixedBudget OpenProofs.Lib.Erdos272Surplus
open OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272WeightSum OpenProofs.Lib.Erdos272Occupied
open OpenProofs.Lib.Erdos272PairCoordinates

namespace OpenProofs.Lib.Erdos272UniformLoss

theorem sumPairCharge272 (A K J : Finset (Finset Nat)) (hK : K⊆A) (hJ : J⊆K)
    (f : Finset Nat → ℚ) (outside : ∀ q∈A,0≤ f q) (u w tau : ℚ)
    (ordinary : ∀ q∈K,u≤ min (f q) (tau/2)) (special : ∀ q∈J,u+w≤ min (f q) (1-tau/2)) :
    u*#K+w*#J ≤ ∑ q∈A,min (f q) (charge272 tau K J q) := by
  have term (q) (hq : q∈A) :
      (if q∈K then u else 0)+(if q∈J then w else 0)≤ min (f q) (charge272 tau K J q) := by
    by_cases j : q∈J
    · have k := hJ j
      simpa only [if_pos j,if_pos k,charge272,show tau/2+(1-tau)=1-tau/2 by ring] using special q j
    by_cases k : q∈K
    · simpa only [charge272,if_pos k,if_neg j,add_zero] using ordinary q k
    simp only [charge272,if_neg j,if_neg k,add_zero,le_min_iff,le_refl,and_true]
    exact outside q hq
  have sum := sum_le_sum term
  have val (V : Finset (Finset Nat)) (sub : V⊆A) (z : ℚ) :
      (∑ q∈A,if q∈V then z else 0)=z*#V := by
    rw [←sum_filter]
    have eq : A.filter (fun q => q∈V)=V := by ext q; exact mem_filter.trans (and_iff_right_of_imp fun h => sub h)
    simp [eq,mul_comm]
  rwa [sum_add_distrib,val K hK,val J (hJ.trans hK)] at sum

theorem weightBound272 {l r s : ℚ} (test : weightTest272 l r s) (c : Nat) (q : Finset Nat) :
    pairWeight272 l r s c q≤1 := by
  obtain ⟨hl,_,hr,_,hs,_⟩ := test
  unfold pairWeight272 retainedWeight272
  split_ifs <;> linarith

theorem singleSurplus272 {N c : Nat} {F C P : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sc : C⊆F) (sp : P⊆F) (cc : ∀ S∈C,c∈S) (cp : ∀ S∈P,c∈S)
    (bad : ∀ S∈C,¬progressionMember272 S) (ap : ∀ S∈P,progressionMember272 S) (big : ∀ S∈P,2≤#S)
    {B : Finset Nat} (hb : B∈F) (off : c∉B) :
    (#C:ℚ)+#P+(3/20:ℚ)*(#(((Icc 1 N).erase c) \ B)).choose 2 ≤
      (#((Icc 1 N).erase c)).choose 2+4000004000005*N+#B*(432*(N.sqrt+1):ℚ) := by
  classical
  let U := (Icc 1 N).erase c
  let K := (U \ B).powersetCard 2
  have sub : K⊆U.powersetCard 2 := by
    intro q h
    obtain ⟨inc,sz⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨inc.trans sdiff_subset,sz⟩
  have m (q) (hq : q∈K) : ¬(q∩B).Nonempty := by
    rintro ⟨x,hx⟩
    exact (mem_sdiff.mp ((mem_powersetCard.mp hq).1 (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
  let v : ℚ := 3/20
  have test : weightTest272 v v v := by norm_num [v,weightTest272]
  have budget := mixedFamily272 hf sc sp cc cp bad ap big (fun q h => ⟨B,hb,off,m q h⟩) hb off m
    (tau:=0) (by decide) (by decide) test
  have same (q) : 1-pairWeight272 v v v c q=v := by unfold pairWeight272 retainedWeight272; split_ifs <;> ring
  have saving := sumPairCharge272 _ K K sub Subset.rfl (fun q => 1-pairWeight272 v v v c q)
    (fun q _ => sub_nonneg.mpr (weightBound272 test c q)) 0 v 0
    (fun q _ => by rw [same]; norm_num [v]) (fun q _ => by rw [same]; norm_num [v])
  simp only [zero_mul,zero_add,show #K=(#(U \ B)).choose 2 from card_powersetCard ..] at saving
  change (#C:ℚ)+#P+v*(#(U \ B)).choose 2≤_
  linarith only [saving,budget]

end OpenProofs.Lib.Erdos272UniformLoss

end

section

/- Putting the actual long off-center progressions into the right-interval count. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272LongMembers OpenProofs.Lib.Erdos272RightIntervals
open OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Family OpenProofs.Lib.Erdos272HalfPayment
open OpenProofs.Lib.Erdos272Surplus

namespace OpenProofs.Lib.Erdos272LongIntervals

theorem longIntervalFamily272 {N c : Nat} {F C P Q : Finset (Finset Nat)} (hn : 4≤ N)
    (left : 2*c≤ N+1) (hf : IsArithInterSet N F)
    (sc : C⊆F) (sp : P⊆F) (cc : ∀ S∈C,c∈S) (cp : ∀ S∈P,c∈S)
    (bad : ∀ S∈C,¬progressionMember272 S) (ap : ∀ S∈P,progressionMember272 S) (big : ∀ S∈P,2≤#S)
    (sq : Q⊆F) (off : ∀ S∈Q,c∉S) (pr : ∀ S∈Q,progressionMember272 S)
    (long : ∀ S∈Q,N+2≤2*#S) :
    2*(#P+#C+#Q) ≤ 2*(#((Icc 1 N).erase c)).choose 2+8000008000015*N+5 := by
  classical
  rcases Q.eq_empty_or_nonempty with eq|ne
  · have h := halfPayment272 hf sc sp cc cp bad ap big (K:=∅) (empty_subset _) (by simp)
      (l:=0) (r:=0) (s:=0) (by norm_num [weightTest272]) (by simp)
    simp only [card_empty,add_zero] at h
    rw [eq,card_empty,add_zero]
    omega
  have seg (S : Q) : ∃ t : Nat×Nat, c< t.1 ∧ t.1≤ t.2 ∧ t.2≤ N ∧ S.val=Icc t.1 t.2 := by
    have lo := long _ S.property
    obtain ⟨a,b,ha,ab,bN,eq⟩ := longInterval272 (mem_powerset.mp (hf.1 (sq S.property))) (pr _ S.property) hn lo
    have no := off _ S.property
    rw [eq,mem_Icc] at no
    rw [eq,Nat.card_Icc] at lo
    exact ⟨(a,b),by omega,ab,bN,eq⟩
  obtain ⟨I,L,R,same,actual,bounds,overlap,left,right⟩ := OpenProofs.Lib.Erdos272ActualIntervals.actualIntervals272 hf sq ne seg
  rw [←same]
  exact rightIntervals272 hf sc sp cc cp bad ap big I actual bounds overlap left right

end OpenProofs.Lib.Erdos272LongIntervals

end

section

/- The determinant checked at a leaf certifies a valid choice of all three weights. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272Values
open OpenProofs.Lib.Erdos272FracSound OpenProofs.Lib.Erdos272Modes OpenProofs.Lib.Erdos272ShiftedSurplus

namespace OpenProofs.Lib.Erdos272WeightSound

def lowerCF272 (o : Bool) := ratio272 (if o then 3992 else 2995) 10000
def upperCF272 (o : Bool) := ratio272 (if o then 4182 else 3136) 10000
def crossCF272 (o : Bool) := ratio272 (if o then 8362 else 6271) 10000
def rateCF272 (o : Bool) := ratio272 (if o then 1972 else 4007) 10000

def shiftCF272 (p : LeafParam272) := if (rHi272 p).tickNumer272==0 then one272
  else diff272 one272 (div272 (sLo272 p) (rHi272 p))

def shiftFactor272 (s r : ℚ) := if r=0 then 1 else max 0 (1-s/r)

theorem factorRep272 {p : LeafParam272} {s r : ℚ} (hs : Represents272 (sLo272 p) s)
    (hr : Represents272 (rHi272 p) r) : Represents272 (shiftCF272 p) (shiftFactor272 s r) := by
  unfold shiftCF272 shiftFactor272
  by_cases eq : (rHi272 p).tickNumer272=0
  · have rz := hr.2
    simp only [value272,ticks272,eq,Nat.cast_zero,zero_div] at rz
    simpa only [eq,beq_self_eq_true,ite_true,←rz] using oneRep272
  · have nz : 0< r := by
      rw [←hr.2]
      unfold value272 ticks272
      exact div_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero eq) (by exact_mod_cast hr.1)) unitPos272
    rw [if_neg (by simpa using eq),if_neg nz.ne']
    exact diffRep272 oneRep272 (divRep272 hs hr nz)

theorem factorLimits272 {s r : ℚ} (hs : 0≤ s) (hr : 0≤ r) : 0≤ shiftFactor272 s r ∧ shiftFactor272 s r≤1 := by
  unfold shiftFactor272
  split
  · norm_num
  · exact ⟨le_max_left ..,max_le (by norm_num) (sub_le_self _ (div_nonneg hs hr))⟩

def legalTriple272 (o : Bool) (p : LeafParam272) (t : Triple272) : Bool :=
  let f := lowerCF272 o
  let g := upperCF272 o
  let b := crossCF272 o
  let a := mul272 (rateCF272 o) (shiftCF272 p)
  let u := mul272 t.leftVal272 g
  let v := mul272 t.rightVal272 g
  let ok (x : CF272) := 0< x.tickDenom272 && le272 x one272
  ok t.leftVal272 && ok t.rightVal272 && ok t.crossVal272 && le272 u f && le272 v f &&
    le272 (sq272 (plus272 a (mul272 t.crossVal272 b))) (scale272 4 (mul272 (diff272 f u) (diff272 f v)))

theorem declaredLegal272 {br rid : Nat} {p : LeafParam272} (h : (weights272 br rid p).valid272=true) :
    legalTriple272 (br/2==0) p (weights272 br rid p).bounds272=true := by
  let t := (weights272 br rid p).bounds272
  let o := br/2==0
  let f := lowerCF272 o
  let g := upperCF272 o
  let b := crossCF272 o
  let a := mul272 (rateCF272 o) (shiftCF272 p)
  let u := mul272 t.leftVal272 g
  let v := mul272 t.rightVal272 g
  let ok (x : CF272) := 0< x.tickDenom272 && le272 x one272
  let det := le272 (sq272 (plus272 a (mul272 t.crossVal272 b))) (scale272 4 (mul272 (diff272 f u) (diff272 f v)))
  change (rid≤6 && ok t.leftVal272 && ok t.rightVal272 && ok t.crossVal272 && le272 u f && le272 v f && det)=true at h
  change (ok t.leftVal272 && ok t.rightVal272 && ok t.crossVal272 && le272 u f && le272 v f && det)=true
  simp only [Bool.and_eq_true_iff] at h ⊢
  tauto

theorem lowerRep272 (o : Bool) : Represents272 (lowerCF272 o) (sideLower272 o) := by
  cases o <;> exact literalRep272 _ (by decide)
theorem upperRep272 (o : Bool) : Represents272 (upperCF272 o) (sideUpper272 o) := by
  cases o <;> exact literalRep272 _ (by decide)
theorem crossRep272 (o : Bool) : Represents272 (crossCF272 o) (crossUpper272 o) := by
  cases o <;> exact literalRep272 _ (by decide)
theorem rateRep272 (o : Bool) : Represents272 (rateCF272 o) (badRate272 o) := by
  cases o <;> exact literalRep272 _ (by decide)

theorem validDet272 {o : Bool} {p : LeafParam272} {t : Triple272} {s r : ℚ}
    (hs : Represents272 (sLo272 p) s) (hr : Represents272 (rHi272 p) r) (h : legalTriple272 o p t=true) :
    0< t.leftVal272.tickDenom272 ∧ 0< t.rightVal272.tickDenom272 ∧ 0< t.crossVal272.tickDenom272 ∧
    modeTest272 o (shiftFactor272 s r) (value272 t.leftVal272) (value272 t.rightVal272) (value272 t.crossVal272) := by
  unfold legalTriple272 at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨dl,bl⟩,dr,br⟩,dc,bc⟩,u⟩,v⟩,det⟩ := h
  let L := representedValue272 dl
  let R := representedValue272 dr
  let C := representedValue272 dc
  let f := lowerRep272 o
  let g := upperRep272 o
  let x := crossRep272 o
  let U := mulRep272 L g
  let V := mulRep272 R g
  let A := mulRep272 (rateRep272 o) (factorRep272 hs hr)
  have ul := (leRep272 U f).mp u
  have vl := (leRep272 V f).mp v
  have test := (leRep272 (squareRep272 (plusRep272 A (mulRep272 C x)))
    (scaleRep272 4 (mulRep272 (diffRep272 f U) (diffRep272 f V)))).mp det
  rw [max_eq_right (sub_nonneg.mpr ul),max_eq_right (sub_nonneg.mpr vl)] at test
  have fac := factorLimits272 (representedNonneg272 hs) (representedNonneg272 hr)
  refine ⟨dl,dr,dc,fac.1,fac.2,representedNonneg272 L,(leRep272 L oneRep272).mp bl,
    representedNonneg272 R,(leRep272 R oneRep272).mp br,representedNonneg272 C,(leRep272 C oneRep272).mp bc,
    sub_nonneg.mpr ul,sub_nonneg.mpr vl,?_⟩
  simpa only [Nat.cast_ofNat,mul_assoc] using test

end OpenProofs.Lib.Erdos272WeightSound

end

section

/- The translated surplus bound on actual families of centered progressions. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Occupied
open OpenProofs.Lib.Erdos272StarShape OpenProofs.Lib.Erdos272PairCoordinates
open OpenProofs.Lib.Erdos272RowLabels OpenProofs.Lib.Erdos272Surplus OpenProofs.Lib.Erdos272Family

open OpenProofs.Lib.Erdos272WeightSum

open OpenProofs.Lib.Erdos272ShiftError OpenProofs.Lib.Erdos272ShiftedSurplus
open OpenProofs.Lib.Erdos272ModeKeys OpenProofs.Lib.Erdos272Modes

namespace OpenProofs.Lib.Erdos272PhysicalShift

def stepRestriction272 (o : Bool) (beta : ℚ) (N c : Nat) (P : Finset (Finset Nat)) : Prop :=
  ∀ d i j : Nat, 0< d → i*d≤ c → shapeSet272 c ⟨d,i,j⟩∈P →
    base272 o d=d ∧ (1-beta)*(↑(N-c):ℚ)≤(j:ℚ)*d


theorem sumModeWeights272 (o : Bool) (a b : Nat) (R : Finset (Nat×Nat)) (l r s : ℚ) :
    (∑ t∈modeRows272 o a b R, retainedWeight272 l r s t.1) =
      (1-l)*#(goodSide272 o a)+(1-r)*#(goodSide272 o b)+(1-s)*#(goodCross272 o a b R) := by
  have dis (i j : Nat) (h : i≠j) (S T : Finset (Nat×Nat)) : Disjoint ({i}×ˢS) ({j}×ˢT) := by
    apply disjoint_left.mpr
    intro p hs ht
    exact h ((mem_singleton.mp (mem_product.mp hs).1).symm.trans (mem_singleton.mp (mem_product.mp ht).1))
  unfold modeRows272
  rw [sum_union (Finset.disjoint_union_left.mpr ⟨dis 0 2 (by decide) ..,dis 1 2 (by decide) ..⟩),
    sum_union (dis 0 1 (by decide) ..)]
  simp [retainedWeight272,mul_comm]
  ring

theorem shiftedFamily272 {N c : Nat} {F P : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sub : P⊆F) (cp : ∀ S∈P, c∈S) (large : ∀ S∈P, 2≤#S) (aps : ∀ S∈P, progressionMember272 S)
    {o : Bool} {beta l r s : ℚ} (hn : 10^124≤ N) (hc : c≤ N)
    (test : modeTest272 o beta l r s) (restrict : stepRestriction272 o beta N c P) :
    (#P:ℚ) ≤ (∑ q∈occupied272 N c F, pairWeight272 l r s c q) + (N:ℚ)^2/1000000 := by
  classical
  have nonnegW (q : Finset Nat) : 0≤ pairWeight272 l r s c q := by
    obtain ⟨_,_,_,hl,_,hr,_,hs,_⟩ := test
    unfold pairWeight272 retainedWeight272
    split_ifs <;> linarith
  have witness (S : P) := starShapeExists272 (mem_powerset.mp (hf.1 (sub S.property)))
    (cp _ S.property) (large _ S.property) (aps _ S.property)
  let shape (S : P) := (witness S).choose
  have spec (S : P) : 0<(shape S).shapeStep272 ∧ (shape S).shapeStep272≤ N ∧
      (shape S).shapeLeft272*(shape S).shapeStep272≤ c ∧ S.val=shapeSet272 c (shape S) := (witness S).choose_spec
  let G := P.attach.image shape
  have inj : Function.Injective shape := fun S T h => Subtype.ext ((spec S).2.2.2.trans
    ((congrArg (shapeSet272 c) h).trans (spec T).2.2.2.symm))
  have gc : #G=#P := by simp [G,card_image_of_injective _ inj]
  have origin (v) (hv : v∈G) : ∃ S : P, shape S=v := by
    obtain ⟨S,_,e⟩ := mem_image.mp hv
    exact ⟨S,e⟩
  let D := Icc 1 N
  let step := StarShape272.shapeStep272
  let R (d : Nat) := (G.filter fun v => step v=d).image fun v => (v.shapeLeft272,v.shapeRight272)
  have cardR (d : Nat) : #(R d)=#(G.filter fun v => step v=d) := by
    apply card_image_of_injOn
    intro v hv w hw h
    have sd := (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
    obtain ⟨vd,va,vb⟩ := v
    obtain ⟨wd,wa,wb⟩ := w
    change vd=wd at sd
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    change va=wa at a
    change vb=wb at b
    congr
  have total : #P=∑ d∈D,#(R d) := by
    rw [←gc]
    simp_rw [cardR]
    apply card_eq_sum_card_fiberwise
    intro v hv
    obtain ⟨S,rfl⟩ := origin v hv
    exact mem_Icc.mpr ⟨(spec S).1,(spec S).2.1⟩
  let U := occupied272 N c F
  let Q (d : Nat) := U.filter fun q => (modeDecode272 o c (endpoints272 q)).2.1=d
  let W := pairWeight272 l r s c
  have per (d) (hd : d∈D) : (↑(#(R d)):ℚ) ≤ (∑ q∈Q d,W q)+rowError272 N d := by
    rcases (R d).eq_empty_or_nonempty with empty|hn
    · have nonneg : (0:ℚ)≤∑ q∈Q d,W q := sum_nonneg fun q _ => nonnegW q
      have err : 0≤ rowError272 N d := by unfold rowError272; positivity
      simpa only [empty,card_empty,Nat.cast_zero] using add_nonneg nonneg err
    let a := (R d).sup Prod.fst
    let b := (R d).sup Prod.snd
    have bound : R d⊆range (a+1)×ˢrange (b+1) := fun v hv => mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup hv)),mem_range.mpr (Nat.lt_succ_of_le (le_sup hv))⟩
    have actual (v) (hv : v∈R d) : v.1*d≤ c ∧ shapeSet272 c ⟨d,v.1,v.2⟩∈F ∧
        progressionMember272 (shapeSet272 c ⟨d,v.1,v.2⟩) := by
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      obtain ⟨wg,wd⟩ := mem_filter.mp hw
      obtain ⟨S,rfl⟩ := origin _ wg
      change (shape S).shapeStep272=d at wd
      subst d
      have eq := (spec S).2.2.2
      exact ⟨(spec S).2.2.1,eq ▸ sub S.property,eq ▸ aps S.val S.property⟩
    obtain ⟨v,hv,av⟩ := (R d).exists_mem_eq_sup hn Prod.fst
    obtain ⟨w,hw,bw⟩ := (R d).exists_mem_eq_sup hn Prod.snd
    have inP (v) (hv : v∈R d) : shapeSet272 c ⟨d,v.1,v.2⟩∈P := by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      obtain ⟨wg,wd⟩ := mem_filter.mp hq
      obtain ⟨S,rfl⟩ := origin _ wg
      change (shape S).shapeStep272=d at wd
      subst d
      exact (spec S).2.2.2 ▸ S.property
    change a=v.1 at av
    change b=w.2 at bw
    have aa : a*d≤ N := by rw [av]; exact (actual v hv).1.trans hc
    have endW := shapeRightPoint272 (actual w hw).1 (le_refl w.2)
    have rightmost := (mem_Icc.mp (mem_powerset.mp (hf.1 (actual w hw).2.1) endW)).2
    change c+w.2*d≤ N at rightmost
    have bb : b*d≤ N-c := by rw [bw]; omega
    obtain ⟨u,hu,low⟩ := (R d).exists_min_image Prod.snd hn
    let t := u.2-1
    have ub : u.2≤ b := le_sup (f:=Prod.snd) hu
    have tb : t≤ b := by dsimp [t]; omega
    have shift (v) (hv : v∈R d) (pos : 0< v.2) : t< v.2 := by
      have h : u.2≤ v.2 := low v hv
      dsimp [t]; omega
    obtain ⟨free,reaches⟩ := restrict d u.1 u.2 (mem_Icc.mp hd).1 (actual u hu).1 (inP u hu)
    have rem : (b:ℚ)*d≤(↑(N-c):ℚ) := by exact_mod_cast bb
    have prod := mul_le_mul_of_nonneg_left rem (sub_nonneg.mpr test.2.1)
    have dp : (0:ℚ)< d := by exact_mod_cast (mem_Icc.mp hd).1
    have frac : (1-beta)*(b:ℚ)≤ u.2 := le_of_mul_le_mul_right
      (by nlinarith only [prod,reaches]) dp
    have round : u.2≤ t+1 := by dsimp [t]; omega
    have rc : (u.2:ℚ)≤ t+1 := by exact_mod_cast round
    have height : (↑(b-t):ℚ)≤ beta*b+1 := by rw [Nat.cast_sub tb]; linarith only [frac,rc]
    let L := modeRows272 o a b (R d)
    have decode (t : L) := modeWitness272 (mem_Icc.mp hd).1 free hf actual ⟨v,hv,av.symm⟩ ⟨w,hw,bw.symm⟩ t.property
    let f := pairForLabel272 c d
    have inject : Set.InjOn f (↑L) := by
      intro t ht u hu eq
      have h := congrArg (fun q => modeDecode272 o c (endpoints272 q)) eq
      rw [(decode ⟨t,ht⟩).2,(decode ⟨u,hu⟩).2] at h
      exact congrArg (fun p : Nat×Nat×Nat×Nat => (p.1,p.2.2)) h
    have pack := weightTransport272 (T:=Q d) f inject (fun t ht => mem_filter.mpr
      ⟨(decode ⟨t,ht⟩).1,congrArg (fun p : Nat×Nat×Nat×Nat => p.2.1) (decode ⟨t,ht⟩).2⟩)
      (fun t => retainedWeight272 l r s t.1) W (by
        intro t ht
        change retainedWeight272 l r s t.1=retainedWeight272 l r s (decodeOffsets272 c (endpoints272 (f t))).1
        rw [←sameDecodedSide272 o,(decode ⟨t,ht⟩).2]) (fun q _ => nonnegW q)
    rw [show (∑ t∈L,retainedWeight272 l r s t.1)=_ from sumModeWeights272 o a b (R d) l r s] at pack
    have e := rowErrorBound272 (mem_Icc.mp hd).1 aa (bb.trans (Nat.sub_le ..))
    linarith only [shiftedStep272 o a b t tb bound shift height test,pack,e]
  rw [total,Nat.cast_sum]
  have budget := sum_le_sum per
  have sumQ : (∑ d∈D,∑ q∈Q d,W q)≤∑ q∈U,W q := by
    rw [show (∑ d∈D,∑ q∈Q d,W q)=(∑ q∈U.filter (fun q => (modeDecode272 o c (endpoints272 q)).2.1∈D),W q) from
      sum_fiberwise_eq_sum_filter ..]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun q _ _ => nonnegW q)
  simp only [sum_add_distrib] at budget
  change (∑ d∈D,(↑(#(R d)):ℚ)) ≤ (∑ q∈U,W q)+(N:ℚ)^2/1000000
  exact budget.trans (add_le_add sumQ (allRowErrors272 hn))

end OpenProofs.Lib.Erdos272PhysicalShift

end

section

/- A positive density of intermediate-sized members with few bad triples. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272WorldTriples OpenProofs.Lib.Erdos272WorldMinimum
open OpenProofs.Lib.Erdos272WorldBudget OpenProofs.Lib.Erdos272FewCrooked
open OpenProofs.Lib.Erdos272HeavyFamily OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Family
open OpenProofs.Lib.Erdos272Incidence OpenProofs.Lib.Erdos272AP

namespace OpenProofs.Lib.Erdos272WorldRetained

theorem retainedMiddle272 {N : Nat} {F : Finset (Finset Nat)} (hn : 1000000≤ N)
    (hf : IsArithInterSet N F) (large : N^2<2*#F)
    (thin : ∀ x∈Icc 1 N,1000*#(through272 (crookedFamily272 F) x)≤9*N^2) :
    ∃ G : Finset (Finset Nat), G⊆F ∧ N^2≤25*#G ∧
      ∀ S∈G, ¬progressionMember272 S ∧ N<10000*#S^2 ∧ #S^2≤2500*N ∧ #(badTriples272 S)≤6*N := by
  classical
  let C := crookedFamily272 F
  let L := C.filter (fun S => 4≤#S)
  let T := C.filter (fun S => ¬4≤#S)
  have sc : C⊆F := filter_subset ..
  have sl : L⊆C := filter_subset ..
  have st : T⊆C := filter_subset ..
  have bad (S) (hs : S∈C) : ¬progressionMember272 S := (mem_filter.mp hs).2
  have nn : 2≤#F := by have := Nat.pow_le_pow_left (show 2≤ N by omega) 2; omega
  have positive : 0< N := by omega
  have lots : 2*N^2<25*#C := by
    by_contra! few
    exact (not_le_of_gt large) (upperFewCrooked272 hn hf few)
  have light (H : Finset (Finset Nat)) (sh : H⊆C) (x) (hx : x∈Icc 1 N) : 1000*#(through272 H x)≤9*N^2 :=
    (Nat.mul_le_mul_left 1000 (card_le_card (filter_subset_filter _ sh))).trans (thin x hx)
  have tiny := thinTriples272 hn hf nn (st.trans sc) (fun S hs => bad S (st hs)) (by
    intro S hs
    have cap : ¬4≤#S := (mem_filter.mp hs).2
    obtain ⟨x,_,sx,_⟩ := meetsFamily272 hf nn (sc (st hs)) (sc (st hs))
    have nz := card_pos.mpr (show S.Nonempty from ⟨x,sx⟩)
    by_contra other
    exact bad S (st hs) (smallIntersectionAP272 nz (by omega))) (light T st)
  have part : #L+#T=#C := card_filter_add_card_filter_not _
  have many : 7*N^2≤100*#L := by omega
  obtain ⟨S,hs,least,low,_⟩ := middleMinimum272 hn hf nn (sl.trans sc) (fun X hx => bad X (sl hx)) many (light L sl)
  let D := L.filter fun X => 2500*N<#X^2
  let P := L.filter fun X => 6*N<#(badTriples272 X)
  let G := L \ (D∪P)
  have countP : 36*#P≤ N^2 := removeManyTriples272 positive hf (sl.trans sc)
  have countD : 2500*#D≤3*N^2 := by
    have sizeU : #(Icc 1 N)=N := by simp [Nat.card_Icc]
    have sd : D⊆L := filter_subset ..
    have subD := sd.trans (sl.trans sc)
    have bD (X) (hx : X∈D) := bad X (sl (sd hx))
    have moment := secondMomentUpper272 (U:=Icc 1 N) (C:=D) 2 (fun X hx => mem_powerset.mp (hf.1 (subD hx)))
      (fun x _ => by rw [sizeU]; exact centerSquare272 (x:=x) hf subD bD) (by
        intro x hx y hy ne; rw [sizeU]; have := sharpJoint272 hf subD bD hx hy ne; have := rootError272 hn; omega)
    rw [sizeU] at moment
    have cost := sum_le_sum (s:=D) (f:=fun _ =>2500*N) (g:=fun X => #X^2) (fun X h => (mem_filter.mp h).2.le)
    simp only [sum_const,Nat.nsmul_eq_mul] at cost
    have bound := cost.trans moment
    apply Nat.le_of_mul_le_mul_right (show 2500*#D*N≤3*N^2*N by nlinarith only [bound]) positive
  have sx : D∪P⊆L := union_subset (filter_subset ..) (filter_subset ..)
  have split : #G+#(D∪P)=#L := card_sdiff_add_card_eq_card sx
  have u := card_union_le D P
  refine ⟨G,sdiff_subset.trans (sl.trans sc),by omega,?_⟩
  intro X hx
  obtain ⟨xl,ex⟩ := mem_sdiff.mp hx
  have upper : ¬2500*N<#X^2 := fun h => ex (mem_union_left _ (mem_filter.mpr ⟨xl,h⟩))
  have triples : ¬6*N<#(badTriples272 X) := fun h => ex (mem_union_right _ (mem_filter.mpr ⟨xl,h⟩))
  exact ⟨bad X (sl xl),low.trans_le (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left (least X xl) 2)),by omega,by omega⟩

end OpenProofs.Lib.Erdos272WorldRetained

end

section

/- Both distant blocks contain a good third point for some short middle pair. -/

open Finset OpenProofs.Lib.Erdos272WorldBudget OpenProofs.Lib.Erdos272Hull

namespace OpenProofs.Lib.Erdos272ThirdPoints

theorem goodThirdPoints272 {S X Y Z : Finset Nat} {P : Finset (Finset Nat)} {k : Nat}
    (xs : X⊆S) (ys : Y⊆S) (zs : Z⊆S) (cx : #X=k) (cz : #Z=k)
    (lx : Disjoint X Y) (rz : Disjoint Z Y) (pairs : P⊆Y.powersetCard 2)
    (many : #(badTriples272 S)<#P*k) :
    ∃ q∈P, (∃ x∈X,arithHull272 (insert x q) ⟨x,mem_insert_self ..⟩⊆S) ∧
      (∃ z∈Z,arithHull272 (insert z q) ⟨z,mem_insert_self ..⟩⊆S) := by
  classical
  let good (q : Finset Nat) (x : Nat) := arithHull272 (insert x q) ⟨x,mem_insert_self ..⟩⊆S
  by_contra failed
  have pick (q) (hq : q∈P) : ∃ B : Finset Nat, #B=k ∧ B⊆S ∧ Disjoint B Y ∧ ∀ x∈B,¬good q x := by
    by_cases h : ∃ x∈X,good q x
    · refine ⟨Z,cz,zs,rz,fun z hz ok => failed ⟨q,hq,h,z,hz,ok⟩⟩
    exact ⟨X,cx,xs,lx,fun x hx ok => h ⟨x,hx,ok⟩⟩
  let B (q : P) := (pick q q.property).choose
  have spec (q : P) : #(B q)=k ∧ B q⊆S ∧ Disjoint (B q) Y ∧ ∀ x∈B q,¬good q x := (pick q q.property).choose_spec
  let T (q : P) := (B q).image (fun x => insert x q.val)
  have subY (q : P) := (mem_powersetCard.mp (pairs q.property)).1
  have outside (q : P) (x) (hx : x∈B q) : x∉Y := fun h => disjoint_left.mp (spec q).2.2.1 hx h
  have recover (q : P) (t) (ht : t∈T q) : t∩Y=q.val := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    ext z
    simp only [mem_inter,mem_insert]
    exact ⟨fun ⟨p,y⟩ => p.resolve_left (fun e => outside q x hx (e ▸ y)),fun h => ⟨Or.inr h,subY q h⟩⟩
  have dis : (P.attach : Set P).PairwiseDisjoint T := by
    intro q hq r hr ne
    exact disjoint_left.mpr fun t ht ht' => ne (Subtype.ext ((recover q t ht).symm.trans (recover r t ht')))
  have counted (q : P) : #(T q)=k := by
    have inj : Set.InjOn (fun x => insert x q.val) (↑(B q)) := by
      intro x hx z hz eq
      change insert x q.val=insert z q.val at eq
      have mem : x∈insert z q.val := by rw [←eq]; exact mem_insert_self ..
      exact (mem_insert.mp mem).resolve_right (fun h => outside q x hx (subY q h))
    exact (card_image_of_injOn inj).trans (spec q).1
  have incl : P.attach.biUnion T ⊆ badTriples272 S := by
    intro t ht
    obtain ⟨q,_,h⟩ := mem_biUnion.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have no : x∉q.val := fun h => outside q x hx (subY q h)
    have nt : #(insert x q.val)=3 := by rw [card_insert_of_notMem no,(mem_powersetCard.mp (pairs q.property)).2]
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(spec q).2.1 hx,(subY q).trans ys⟩,nt⟩,
      ⟨_,(spec q).2.2.2 x hx⟩⟩
  have bound := card_le_card incl
  simp only [card_biUnion dis,counted,sum_const,Nat.nsmul_eq_mul,card_attach] at bound
  omega

end OpenProofs.Lib.Erdos272ThirdPoints

end

section

/- Vertex-pair representations of all interval gaps and of one selected gap. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272IntervalStats OpenProofs.Lib.Erdos272IntervalPairs
open OpenProofs.Lib.Erdos272Occupied OpenProofs.Lib.Erdos272PairCoordinates OpenProofs.Lib.Erdos272WeightSum

namespace OpenProofs.Lib.Erdos272RightKeys

def rightKeys272 (c N : Nat) (I : Finset (Nat×Nat)) := (gapEdges272 c N I).image twoSet272

theorem rightKeyData272 {N c : Nat} {F : Finset (Finset Nat)} (I : Finset (Nat×Nat))
    (right : ∀ t∈I,c< t.1) (actual : ∀ t∈I,Icc t.1 t.2∈F) :
    #(rightKeys272 c N I)=#(gapEdges272 c N I) ∧
    rightKeys272 c N I⊆((Icc 1 N).erase c).powersetCard 2 ∧
    (∀ q∈rightKeys272 c N I,∃ B∈F,c∉B ∧ ¬(q∩B).Nonempty) ∧
    (∀ q∈rightKeys272 c N I, pairWeight272 0 (13/25) 0 c q=12/25) := by
  let D := gapEdges272 c N I
  have data {p : Nat×Nat} (hp : p∈D) : c< p.1 ∧ p.1< p.2 ∧ p.2≤ N := by
    obtain ⟨dom,lt,_⟩ := mem_filter.mp hp
    obtain ⟨x,y⟩ := mem_product.mp dom
    exact ⟨(mem_Icc.mp x).1,lt,(mem_Icc.mp y).2⟩
  refine ⟨?_,?_,?_,?_⟩
  · apply card_image_of_injOn
    intro p hp z hz h
    have inv := congrArg endpoints272 h
    rwa [show endpoints272 (twoSet272 p)=p from recoverEndpoints272 (data hp).2.1,
      show endpoints272 (twoSet272 z)=z from recoverEndpoints272 (data hz).2.1] at inv
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨h₁,h₂,h₃⟩ := data hp
    exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩,
      singleton_subset_iff.mpr (mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,h₃⟩⟩)⟩,card_pair h₂.ne⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨t,ht,miss₁,miss₂⟩ := (mem_filter.mp hp).2.2
    refine ⟨_,actual t ht,fun h => (Nat.not_le_of_gt (right t ht)) (mem_Icc.mp h).1,?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨a,b⟩ := mem_inter.mp hz
    have bound := mem_Icc.mp b
    rcases (show z=p.1 ∨ z=p.2 by simpa [twoSet272] using a) with eq|eq <;> omega
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨cp,lt,_⟩ := data hp
    have eq : endpoints272 (twoSet272 p)=p := recoverEndpoints272 lt
    have no : ¬p.2< c := by omega
    norm_num [pairWeight272,eq,retainedWeight272,decodeOffsets272,no,cp]

theorem rightSpecialKeys272 {N c : Nat} {I : Finset (Nat×Nat)} {t : Nat×Nat} (ht : t∈I) :
    (missingRight272 c N t).powersetCard 2⊆rightKeys272 c N I := by
  intro q hq
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hq
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp card
  have win (a b) (ord : a< b) (pair : q=({a,b}:Finset Nat)) : q∈rightKeys272 c N I := by
    have aM := mem_sdiff.mp (sub (show a∈q by simp [pair]))
    have bM := mem_sdiff.mp (sub (show b∈q by simp [pair]))
    have no (v) (h : v∉Icc t.1 t.2) : v< t.1 ∨ t.2< v := by simp only [mem_Icc] at h; omega
    refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨aM.1,bM.1⟩,ord,t,ht,no a aM.2,no b bM.2⟩,pair.symm⟩
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact win x y lt eq
  · exact win y x lt (eq.trans (Finset.pair_comm ..))

end OpenProofs.Lib.Erdos272RightKeys

end

section

/- A uniform population decomposition for the remaining heavy cases. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Incidence OpenProofs.Lib.Erdos272FewCrooked
open OpenProofs.Lib.Erdos272Family OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272Population

noncomputable def centerNontriv272 (F : Finset (Finset Nat)) (c : Nat) := by
  classical
  exact F.filter (fun S => c∈S ∧ progressionMember272 S ∧ 2≤#S)

noncomputable def outerAP272 (F : Finset (Finset Nat)) (c : Nat) := by
  classical
  exact F.filter (fun S => c∉S ∧ progressionMember272 S)

theorem populationBalance272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F) :
    #F ≤ #(through272 (crookedFamily272 F) c)+#(centerNontriv272 F c)+#(outerAP272 F c)+N+
      #(crookedFamily272 F \ through272 (crookedFamily272 F) c) := by
  classical
  let A := F.filter progressionMember272
  let C := crookedFamily272 F
  let Z := A.filter (fun S => c∈S)
  let O := A.filter (fun S => c∉S)
  let P := Z.filter (fun S => 2≤#S)
  let I := Z.filter (fun S => ¬2≤#S)
  have si : I⊆F := (filter_subset ..).trans ((filter_subset ..).trans (filter_subset ..))
  have small := smallSetsBound272 (C:=I) (N:=N) (fun S hs => mem_powerset.mp (hf.1 (si hs))) (by
    intro S hs
    have centre : c∈S := (mem_filter.mp (mem_filter.mp hs).1).2
    have low := card_pos.mpr (show S.Nonempty from ⟨c,centre⟩)
    have hi : ¬2≤#S := (mem_filter.mp hs).2
    omega)
  have p : P=centerNontriv272 F c := by ext S; simp [P,Z,A,centerNontriv272,and_assoc,and_left_comm]
  have o : O=outerAP272 F c := by ext S; simp [O,A,outerAP272,and_comm,and_left_comm]
  have fA : #A+#C=#F := card_filter_add_card_filter_not _
  have fZ : #Z+#O=#A := card_filter_add_card_filter_not _
  have fP : #P+#I=#Z := card_filter_add_card_filter_not _
  have fC := card_sdiff_add_card_eq_card (show through272 C c⊆C from filter_subset ..)
  change #F≤#(through272 C c)+_+_+N+#(C \ through272 C c)
  rw [←p,←o]
  omega

theorem missingSize272 {N c : Nat} {B : Finset Nat} (inside : B⊆Icc 1 N) (nc : c∉B) (hc : c∈Icc 1 N) :
    #(((Icc 1 N).erase c) \ B)+#B+1=N := by
  have sub : B⊆(Icc 1 N).erase c := fun x hx => mem_erase.mpr ⟨fun e => nc (e ▸ hx),inside hx⟩
  have count := card_sdiff_add_card_eq_card sub
  have one := card_erase_add_one hc
  have total : #(Icc 1 N)=N := by simp [Nat.card_Icc]
  omega

end OpenProofs.Lib.Erdos272Population

end

section

/- The linear-error estimate whenever all off-center members are long. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272FamilyReflection OpenProofs.Lib.Erdos272Reflection
open OpenProofs.Lib.Erdos272LongIntervals OpenProofs.Lib.Erdos272LongMembers OpenProofs.Lib.Erdos272Star
open OpenProofs.Lib.Erdos272Family

namespace OpenProofs.Lib.Erdos272LongCase

theorem largeOffCenterLeft272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 4≤ N) (left : 2*c≤ N+1)
    (hf : IsArithInterSet N F) (long : ∀ S∈F,c∉S → N+2≤2*#S) :
    (#F:ℝ) ≤ (N:ℝ)^2/2 + 4000005000000*N := by
  classical
  let Z := F.filter (fun S => c∈S)
  let O := F.filter (fun S => c∉S)
  let A := Z.filter progressionMember272
  let C := Z.filter (fun S => ¬progressionMember272 S)
  let P := A.filter (fun S => 2≤#S)
  let I := A.filter (fun S => ¬2≤#S)
  let Q := O.filter progressionMember272
  let E := O.filter (fun S => ¬progressionMember272 S)
  have sz : Z⊆F := filter_subset ..
  have so : O⊆F := filter_subset ..
  have sc : C⊆Z := filter_subset ..
  have sa : A⊆Z := filter_subset ..
  have sp : P⊆A := filter_subset ..
  have si : I⊆A := filter_subset ..
  have sq : Q⊆O := filter_subset ..
  have se : E⊆O := filter_subset ..
  have cent (S) (hs : S∈Z) : c∈S := (mem_filter.mp hs).2
  have large (S) (hs : S∈O) := long S (so hs) (mem_filter.mp hs).2
  have small := smallSetsBound272 (C:=I) (N:=N) (fun S hs => mem_powerset.mp (hf.1 (sz (sa (si hs))))) (by
    intro S hs
    have hp := card_pos.mpr (show S.Nonempty from ⟨c,cent S (sa (si hs))⟩)
    have k : ¬2≤#S := (mem_filter.mp hs).2
    omega)
  have outside := largeCrookedCount272 hn hf (se.trans so) (fun _ hs => (mem_filter.mp hs).2)
    (fun S hs => by have := large S (se hs); omega)
  have paid := longIntervalFamily272 hn left hf (sc.trans sz) (sp.trans (sa.trans sz))
    (fun S hs => cent S (sc hs)) (fun S hs => cent S (sa (sp hs))) (fun _ hs => (mem_filter.mp hs).2)
    (fun S hs => (mem_filter.mp (sp hs)).2) (fun _ hs => (mem_filter.mp hs).2)
    (sq.trans so) (fun S hs => (mem_filter.mp (sq hs)).2) (fun _ hs => (mem_filter.mp hs).2)
    (fun S hs => large S (sq hs))
  have k : #((Icc 1 N).erase c)≤ N := by simpa [Nat.card_Icc] using card_le_card (erase_subset c (Icc 1 N))
  have b := Nat.choose_le_choose 2 k
  have fF : #Z+#O=#F := card_filter_add_card_filter_not _
  have fZ : #A+#C=#Z := card_filter_add_card_filter_not _
  have fA : #P+#I=#A := card_filter_add_card_filter_not _
  have fO : #Q+#E=#O := card_filter_add_card_filter_not _
  have bound : 2*#F ≤ 2*N.choose 2+8000010000000*N := by omega
  have cast : (2:ℝ)*#F ≤ 2*(N.choose 2:ℝ)+8000010000000*N := by exact_mod_cast bound
  rw [Nat.cast_choose_two] at cast
  linarith [Nat.cast_nonneg (α:=ℝ) N]

theorem largeOffCenter272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 4≤ N) (hc : c≤ N+1)
    (hf : IsArithInterSet N F) (long : ∀ S∈F,c∉S → N+2≤2*#S) :
    (#F:ℝ) ≤ (N:ℝ)^2/2 + 4000005000000*N := by
  by_cases mid : 2*c≤ N+1
  · exact largeOffCenterLeft272 hn mid hf long
  let M := N+1
  obtain ⟨reflected,count⟩ := reflectAdmissible272 hf
  rw [←count]
  apply largeOffCenterLeft272 (c:=M-c) hn (by dsimp [M]; omega) reflected
  intro T ht out
  obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
  have lim (x) (hx : x∈S) : x≤ M := by
    have := (mem_Icc.mp (mem_powerset.mp (hf.1 hS) hx)).2
    dsimp [M]; omega
  rw [mirrorCard272 lim]
  apply long S hS
  intro cs
  exact out (mem_image.mpr ⟨c,cs,rfl⟩)

end OpenProofs.Lib.Erdos272LongCase

end

section

/- A retained set has a long internal progression. -/

open Finset OpenProofs.Lib.Erdos272Quantiles OpenProofs.Lib.Erdos272ThirdPoints
open OpenProofs.Lib.Erdos272ShortPairs OpenProofs.Lib.Erdos272WorldBudget OpenProofs.Lib.Erdos272Hull
open OpenProofs.Lib.Erdos272Grid

namespace OpenProofs.Lib.Erdos272LongGrid

theorem gridFromSpan272 {S q : Finset Nat} {u v x a b m : Nat} (uv : u< v) (uq : u∈q) (vq : v∈q)
    (close : m*(v-u)≤ b-a) (good : arithHull272 (insert x q) ⟨x,mem_insert_self ..⟩⊆S)
    (far : b-a≤2*(v-x) ∨ b-a≤2*(x-u)) :
    ∃ t d n, 0< d ∧ m≤2*n ∧ natGrid272 t d (n+1)⊆S := by
  let T := insert x q
  have hn : T.Nonempty := ⟨x,mem_insert_self ..⟩
  have p : ({u,v}:Finset Nat)⊆T := insert_subset_iff.mpr ⟨mem_insert_of_mem uq,singleton_subset_iff.mpr (mem_insert_of_mem vq)⟩
  have big : 2≤#T := by simpa only [card_pair uv.ne] using card_le_card p
  let d := hullStep272 T hn
  let t := T.min' hn
  let z := T.max' hn
  let n := (z-t)/d
  have hd : 0< d := positiveHullStep272 hn big
  have span : n*d=z-t := Nat.div_mul_cancel (gcd_dvd (T.max'_mem hn))
  have lo (w) (hw : w∈T) : t≤ w := T.min'_le w hw
  have hi (w) (hw : w∈T) : w≤ z := T.le_max' w hw
  have um : u∈T := mem_insert_of_mem uq
  have vm : v∈T := mem_insert_of_mem vq
  have xm := mem_insert_self x q
  have du : d∣u-t := gcd_dvd (show u∈T from um)
  have dv : d∣v-t := gcd_dvd (show v∈T from vm)
  have diff : d∣v-u := by
    rw [show v-u=(v-t)-(u-t) by have := lo u um; omega]
    exact Nat.dvd_sub dv du
  have near := Nat.le_of_dvd (by omega : 0< v-u) diff
  have cap := (Nat.mul_le_mul_left m near).trans close
  have ends : b-a≤2*(z-t) := by
    have := lo u um; have := lo x xm; have := hi v vm; have := hi x xm
    omega
  have len : m≤2*n := by
    apply Nat.le_of_mul_le_mul_right (b:=2*n) _ hd
    calc
      m*d ≤ 2*(z-t) := cap.trans ends
      _ = 2*n*d := by rw [←span,Nat.mul_assoc]
  refine ⟨t,d,n,hd,len,?_⟩
  rw [←hullGrid272 hn big]
  exact good

theorem retainedGrid272 {N : Nat} {S : Finset Nat} (hN : 10^32≤ N) (size : N<10000*#S^2)
    (budget : #(badTriples272 S)≤6*N) :
    ∃ t d n, 0< d ∧ N.sqrt/1000000000000≤2*n ∧ natGrid272 t d (n+1)⊆S := by
  let k := #S/3
  let m := N.sqrt/1000000000000
  have sq := Nat.sqrt_le' N
  have hr : 1000000000000≤ N.sqrt := Nat.le_sqrt'.mpr (by norm_num at hN ⊢; omega)
  have ss : 12≤#S := by
    by_contra! no
    have := Nat.pow_le_pow_left (show #S≤12 by omega) 2
    omega
  have kpos : 0< k := by dsimp [k]; omega
  have ks : #S≤4*k := by dsimp [k]; omega
  have small : N<160000*k^2 := by have := Nat.pow_le_pow_left ks 2; nlinarith only [this,size]
  have r : N.sqrt<400*k := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    nlinarith only [this,sq,small]
  have ratio : 1000000000*m≤ k := by dsimp [m]; omega
  have mp : 0 < m := by dsimp [m]; omega
  obtain ⟨X,Y,Z,a,b,xs,ys,zs,cx,cy,cz,ab,lx,yi,rz⟩ := threeBlocks272 S kpos (by dsimp [k]; omega)
  obtain ⟨P,pcount,pairs,close⟩ := shortPairs272 mp ab yi
  rw [cy] at pcount
  have many : #(badTriples272 S)<#P*k := by
    by_contra! h
    have pk := h.trans budget
    have est := Nat.mul_le_mul_right k pcount
    have cm := Nat.mul_le_mul_left (2*m) pk
    have sc := Nat.mul_le_mul_left (12*m) small.le
    have k₃ : k*k^2≤1920001*m*k^2 := by nlinarith only [est,cm,sc]
    have limit := Nat.le_of_mul_le_mul_right k₃ (Nat.pow_pos kpos)
    omega
  have disX : Disjoint X Y := disjoint_left.mpr fun x hx hy => (Nat.not_lt_of_ge (yi x hy).1) (lx x hx)
  have disZ : Disjoint Z Y := disjoint_left.mpr fun z hz hy => (Nat.not_lt_of_ge (yi z hy).2) (rz z hz)
  obtain ⟨q,hq,⟨x,hx,goodX⟩,z,hz,goodZ⟩ := goodThirdPoints272 xs ys zs cx cz disX disZ pairs many
  obtain ⟨sub,card⟩ := mem_powersetCard.mp (pairs hq)
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp card
  have chooseOrder (i j : Nat) (ij : i< j) (iq : i∈q) (jq : j∈q) :
      ∃ t d n, 0< d ∧ m≤2*n ∧ natGrid272 t d (n+1)⊆S := by
    have lo := lx x hx
    have hi := rz z hz
    have iB := yi i (sub iq)
    have jB := yi j (sub jq)
    have near := close q hq i iq j jq
    by_cases left : b-a≤2*(j-x)
    · exact gridFromSpan272 ij iq jq near goodX (Or.inl left)
    exact gridFromSpan272 ij iq jq near goodZ (Or.inr (by omega))
  have uu : u∈q := by simp [eq]
  have vv : v∈q := by simp [eq]
  rcases lt_or_gt_of_ne ne with h|h
  · exact chooseOrder u v h uu vv
  · exact chooseOrder v u h vv uu

end OpenProofs.Lib.Erdos272LongGrid

end

section

/- A positive quadratic saving when right intervals have a substantial endpoint deficit. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272IntervalStats OpenProofs.Lib.Erdos272IntervalPairs
open OpenProofs.Lib.Erdos272RightKeys OpenProofs.Lib.Erdos272UniformLoss OpenProofs.Lib.Erdos272MixedBudget
open OpenProofs.Lib.Erdos272WeightSum OpenProofs.Lib.Erdos272Surplus OpenProofs.Lib.Erdos272Star
open OpenProofs.Lib.Erdos272Killing

namespace OpenProofs.Lib.Erdos272DenseIntervals

theorem rightDeficitSaving272 {N c L R : Nat} {F C P : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sc : C⊆F) (sp : P⊆F) (cc : ∀ S∈C,c∈S) (cp : ∀ S∈P,c∈S)
    (bad : ∀ S∈C,¬progressionMember272 S) (ap : ∀ S∈P,progressionMember272 S) (big : ∀ S∈P,2≤#S)
    {I : Finset (Nat×Nat)} (actual : ∀ t∈I,Icc t.1 t.2∈F)
    (bound : ∀ t∈I,c< t.1 ∧ t.1≤ L ∧ R≤ t.2 ∧ t.2≤ N) (ov : L≤ R)
    (hL : ∃ t∈I,t.1=L) (hR : ∃ t∈I,t.2=R) :
    ∃ m : Nat, #I≤(m+1)^2 ∧
      (#C:ℚ)+#P+#I+(96/10000:ℚ)*(m:ℚ)^2 ≤
        (#((Icc 1 N).erase c)).choose 2+4000004000010*((N:ℚ)+1)+N*(432*(N.sqrt+1):ℚ) := by
  classical
  obtain ⟨tL,tl,left⟩ := hL
  obtain ⟨tR,tr,right⟩ := hR
  let g (t : Nat×Nat) := (deficit272 c N t).1+(deficit272 c N t).2
  obtain ⟨t,ht,most⟩ := I.exists_max_image g ⟨tL,tl⟩
  let m := g t
  let x := L-(c+1)
  let y := N-R
  have bL := bound tL tl
  have br := bound tR tr
  have bt := bound t ht
  have xle : x≤ m := by have h := most tL tl; change tL.1-(c+1)+(N-tL.2)≤ m at h; dsimp [x]; omega
  have yle : y≤ m := by have h := most tR tr; change tR.1-(c+1)+(N-tR.2)≤ m at h; dsimp [y]; omega
  have boundm : m≤ x+y := by change t.1-(c+1)+(N-t.2)≤(L-(c+1))+(N-R); omega
  have mN : m≤ N := by change t.1-(c+1)+(N-t.2)≤ N; omega
  have count := deficitCount272 I bound x y m rfl rfl most xle yle
  rw [Nat.cast_sub boundm,Nat.cast_add] at count
  have xx : (x:ℚ)≤ m := by exact_mod_cast xle
  have yy : (y:ℚ)≤ m := by exact_mod_cast yle
  have npos : (0:ℚ)≤ m := Nat.cast_nonneg _
  have xnon : (0:ℚ)≤ x := Nat.cast_nonneg _
  have ynon : (0:ℚ)≤ y := Nat.cast_nonneg _
  have xy := mul_le_mul xx yy ynon npos
  have qBound : #I≤(m+1)^2 := by
    exact_mod_cast (show (#I:ℚ)≤((m:ℚ)+1)^2 by nlinarith only [count,xy,xx,yy,sq_nonneg ((x:ℚ)+y-m)])
  refine ⟨m,qBound,?_⟩
  let B := Icc t.1 t.2
  let K := rightKeys272 c N I
  let J := (missingRight272 c N t).powersetCard 2
  obtain ⟨kcard,subK,killed,wt⟩ := rightKeyData272 I (fun s h => (bound s h).1) actual
  have subJ : J⊆K := rightSpecialKeys272 ht
  have no : c∉B := fun h => (Nat.not_le_of_gt bt.1) (mem_Icc.mp h).1
  have miss (q) (hq : q∈J) : ¬(q∩B).Nonempty := by
    rintro ⟨z,hz⟩
    exact (mem_sdiff.mp ((mem_powersetCard.mp hq).1 (mem_inter.mp hz).1)).2 (mem_inter.mp hz).2
  let w := pairWeight272 0 (13/25) 0 c
  have test : weightTest272 0 (13/25) 0 := by norm_num [weightTest272]
  have h := mixedFamily272 hf sc sp cc cp bad ap big killed (actual t ht) no miss
    (tau:=24/25) (by norm_num) (by norm_num) test
  have pay := sumPairCharge272 _ K J subK subJ (fun q => 1-w q)
    (fun q _ => sub_nonneg.mpr (weightBound272 test c q)) (12/25) (1/25) (24/25)
    (fun q h => by change _≤ min (1-pairWeight272 _ _ _ _ _) _; rw [wt q h]; norm_num)
    (fun q h => by change _≤ min (1-pairWeight272 _ _ _ _ _) _; rw [wt q (subJ h)]; norm_num)
  have cb : #B≤ N := by
    have inc : B⊆Icc 1 N := mem_powerset.mp (hf.1 (actual t ht))
    exact (card_le_card inc).trans_eq (by simp [Nat.card_Icc])
  have cj : #J=m.choose 2 := by rw [show #J=(#(missingRight272 c N t)).choose 2 from card_powersetCard ..,
    missingRightSize272 bt.1 (bt.2.1.trans (ov.trans bt.2.2.1)) bt.2.2.2]
  rw [show #K=#(gapEdges272 c N I) from kcard,cj,Nat.cast_choose_two] at pay
  have gaps := numericGap272 I bound ov ⟨tL,tl,left⟩ ⟨tR,tr,right⟩ (x:=x) (y:=y) rfl rfl
  have sos : (96/10000:ℚ)*(m:ℚ)^2-(52/100:ℚ)*((x:ℚ)+y+1)≤
      (48/100:ℚ)*(((x:ℚ)^2+(y:ℚ)^2)/2+#I)+(4/100:ℚ)*(m:ℚ)^2/2-#I := by
    nlinarith only [count,sq_nonneg ((x:ℚ)-y),sq_nonneg (((x:ℚ)+y)/2-(52/100)*(m:ℚ))]
  have mr : (m:ℚ)≤ N := by exact_mod_cast mN
  have cost := mul_le_mul_of_nonneg_right (show (#B:ℚ)≤ N by exact_mod_cast cb) (show (0:ℚ)≤432*((N.sqrt:ℚ)+1) by positivity)
  change (#C:ℚ)+#P+_≤_+_+(#B:ℚ)*_ at h
  change _≤∑ q∈_,min (1-pairWeight272 0 (13/25) 0 c q) (charge272 (24/25) K J q) at pay
  linarith only [h,pay,gaps,sos,mr,xx,yy,cost]

end OpenProofs.Lib.Erdos272DenseIntervals

end

section

/- An off-center progression of the opposite parity rules out every even starred step. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Modes OpenProofs.Lib.Erdos272PhysicalShift
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272StarShape OpenProofs.Lib.Erdos272Family
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272StepGeometry

namespace OpenProofs.Lib.Erdos272EvenFree

theorem oppositeStep272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (size : 2≤#F) {B : Finset Nat} (hb : B∈outerAP272 F c) (big : 2≤#B) (step : stride272 B=2)
    (opposite : start272 B%2≠c%2) {d i j : Nat} (cap : i*d≤ c)
    (hp : shapeSet272 c ⟨d,i,j⟩∈centerNontriv272 F c) : ¬2∣d := by
  classical
  intro even
  obtain ⟨x,_,xb,xs⟩ := meetsFamily272 hf size (mem_filter.mp hb).1 (mem_filter.mp hp).1
  have res := ((apPoint272 big (mem_filter.mp hb).2.2).mp xb).2.2
  rw [step] at res
  obtain ⟨k,_,he⟩ := mem_image.mp xs
  change c-i*d+k*d=x at he
  apply opposite
  apply res.trans
  have h₁ := even.trans (dvd_mul_left d i)
  have h₂ := even.trans (dvd_mul_left d k)
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  change x%2=c%2
  omega

theorem evenFreeRestriction272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (size : 2≤#F) {B : Finset Nat} (hb : B∈outerAP272 F c) (big : 2≤#B) (step : stride272 B=2)
    (opposite : start272 B%2≠c%2) : stepRestriction272 true 1 N c (centerNontriv272 F c) := by
  intro d i j _ cap mem
  exact ⟨(Nat.ordCompl_eq_self_iff_zero_or_not_dvd d Nat.prime_two).mpr
    (Or.inr (oppositeStep272 hf size hb big step opposite cap mem)),by simp; positivity⟩

theorem regularUnshifted272 (N c : Nat) (P : Finset (Finset Nat)) : stepRestriction272 false 1 N c P := by
  intro d i j _ _ _
  exact ⟨rfl,by simp; positivity⟩

end OpenProofs.Lib.Erdos272EvenFree

end

section

/- The mixed inequality for the whole admissible family with translated surplus. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272WeightSum
open OpenProofs.Lib.Erdos272Occupied OpenProofs.Lib.Erdos272MixedBudget OpenProofs.Lib.Erdos272PhysicalShift
open OpenProofs.Lib.Erdos272ShiftedSurplus OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Incidence
open OpenProofs.Lib.Erdos272FewCrooked OpenProofs.Lib.Erdos272HeavyFamily

namespace OpenProofs.Lib.Erdos272PhysicalBudget

theorem mixedShifted272 {N c : Nat} {F C P K J : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (sc : C⊆F) (sp : P⊆F) (cc : ∀ S∈C,c∈S) (cp : ∀ S∈P,c∈S)
    (bad : ∀ S∈C,¬progressionMember272 S) (ap : ∀ S∈P,progressionMember272 S) (big : ∀ S∈P,2≤#S)
    (killed : ∀ q∈K,∃ D∈F,c∉D ∧ ¬(q∩D).Nonempty)
    {B : Finset Nat} (hb : B∈F) (off : c∉B) (miss : ∀ q∈J,¬(q∩B).Nonempty)
    {tau : ℚ} (t₀ : 0≤ tau) (t₁ : tau≤1) {o : Bool} {beta l r s : ℚ} (hn : 10^124≤ N) (hc : c≤ N)
    (test : modeTest272 o beta l r s) (restrict : stepRestriction272 o beta N c P) :
    (#C:ℚ)+#P+(∑ q∈((Icc 1 N).erase c).powersetCard 2,
      min (1-pairWeight272 l r s c q) (charge272 tau K J q)) ≤
    (#((Icc 1 N).erase c)).choose 2+((N:ℚ)^2/1000000+4*N)+#B*(432*(N.sqrt+1):ℚ) := by
  classical
  let A := availablePairs272 N c F
  let U := occupied272 N c F
  let V := ((Icc 1 N).erase c).powersetCard 2
  let W := pairWeight272 l r s c
  let D (q) := min (1-W q) (charge272 tau K J q)
  have pBound := shiftedFamily272 hf sp cp big ap hn hc test restrict
  have cBound := chargedCrooked272 hf sc cc bad killed hb off miss t₀ t₁
  have lowerA : (∑ q∈A,D q)≤∑ q∈A,charge272 tau K J q := sum_le_sum fun q _ => min_le_right ..
  have lowerU : (∑ q∈U,W q)+(∑ q∈U,D q)≤(#U:ℚ) := by
    rw [←sum_add_distrib]
    have row (q) (_ : q∈U) : W q+D q≤1 := by dsimp [D]; linarith only [min_le_left (1-W q) (charge272 tau K J q)]
    simpa using sum_le_sum row
  have sep : Disjoint U A := by
    apply disjoint_left.mpr
    intro q hu ha
    obtain ⟨S,hs,cs,ap,qs⟩ := (mem_filter.mp hu).2
    exact (mem_filter.mp ha).2 S hs cs ap qs
  have eq : U∪A=V := by
    ext q
    constructor
    · intro h
      rcases mem_union.mp h with h|h <;> exact (mem_filter.mp h).1
    · intro h
      by_cases u : q∈U
      · exact mem_union_left _ u
      exact mem_union_right _ (mem_filter.mpr ⟨h,fun S hs cs ap qs => u (mem_filter.mpr ⟨h,S,hs,cs,ap,qs⟩)⟩)
  have rc : (#U:ℚ)+#A=(#((Icc 1 N).erase c)).choose 2 := by exact_mod_cast usedAndFree272 N c F
  change (#C:ℚ)+#P+(∑ q∈V,D q)≤_
  rw [←eq,sum_union sep]
  change (#P:ℚ)≤(∑ q∈U,W q)+_ at pBound
  change (#C:ℚ)+(∑ q∈A,charge272 tau K J q)≤(#A:ℚ)+_+_ at cBound
  linarith only [pBound,cBound,lowerA,lowerU,rc]

theorem fullShifted272 {N c : Nat} {F K J : Finset (Finset Nat)} (hn : 10^124≤ N)
    (hf : IsArithInterSet N F) (hc : c∈Icc 1 N) (size : 2≤#F)
    (heavy : 9*N^2≤1000*#(through272 (crookedFamily272 F) c))
    (killed : ∀ q∈K,∃ D∈F,c∉D ∧ ¬(q∩D).Nonempty)
    {B : Finset Nat} (hb : B∈F) (off : c∉B) (miss : ∀ q∈J,¬(q∩B).Nonempty)
    {tau : ℚ} (t₀ : 0≤ tau) (t₁ : tau≤1) {o : Bool} {beta l r s : ℚ}
    (test : modeTest272 o beta l r s) (restrict : stepRestriction272 o beta N c (centerNontriv272 F c)) :
    (#F:ℚ)+(∑ q∈((Icc 1 N).erase c).powersetCard 2,
      min (1-pairWeight272 l r s c q) (charge272 tau K J q)) ≤
      (N:ℚ)^2/2+#(outerAP272 F c)+(N:ℚ)^2/100000 := by
  classical
  let C := crookedFamily272 F
  let Z := through272 C c
  let P := centerNontriv272 F c
  have cf : C⊆F := filter_subset ..
  have zc : Z⊆C := filter_subset ..
  have pf : P⊆F := filter_subset ..
  have m := mixedShifted272 hf (zc.trans cf) pf (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp (zc h)).2)
    (fun _ h => (mem_filter.mp h).2.2.1) (fun _ h => (mem_filter.mp h).2.2.2)
    killed hb off miss t₀ t₁ hn (mem_Icc.mp hc).2 test restrict
  have err := heavyFewOutside272 (M:=1000000) (by decide) (by norm_num at hn ⊢; omega) hf size cf
    (fun _ h => (mem_filter.mp h).2) hc heavy
  have r : (1000000:ℚ)*#(C \ Z)≤(N:ℚ)^2 := by exact_mod_cast err
  have count : (#F:ℚ)≤#Z+#P+#(outerAP272 F c)+N+#(C \ Z) := by exact_mod_cast populationBalance272 (c:=c) hf
  have ne : #((Icc 1 N).erase c)≤ N := by simpa [Nat.card_Icc] using card_le_card (erase_subset c (Icc 1 N))
  have ce : ((#((Icc 1 N).erase c)).choose 2:ℚ)≤(N.choose 2:ℚ) := by exact_mod_cast Nat.choose_le_choose 2 ne
  rw [Nat.cast_choose_two (K:=ℚ) (a:=N)] at ce
  have big : 10^20≤ N.sqrt := Nat.le_sqrt'.mpr (by norm_num at hn ⊢; omega)
  have root := (Nat.mul_le_mul_right N.sqrt big).trans (by simpa [pow_two] using Nat.sqrt_le' N)
  have rt : (10^20:ℚ)*N.sqrt≤ N := by exact_mod_cast root
  have lg : (10^20:ℚ)≤ N := by exact_mod_cast (show 10^20≤ N by omega)
  have y := mul_le_mul_of_nonneg_right rt (Nat.cast_nonneg (α:=ℚ) N)
  have v := mul_le_mul_of_nonneg_right lg (Nat.cast_nonneg (α:=ℚ) N)
  have bf : #B≤ N := by simpa [Nat.card_Icc] using card_le_card (mem_powerset.mp (hf.1 hb))
  have bx := mul_le_mul_of_nonneg_right (show (#B:ℚ)≤ N by exact_mod_cast bf)
    (show (0:ℚ)≤432*(N.sqrt+1) by positivity)
  change (#Z:ℚ)+#P+_≤_ at m
  linarith only [m,r,count,ce,y,v,bx,Nat.cast_nonneg (α:=ℚ) N,sq_nonneg (N:ℚ)]

end OpenProofs.Lib.Erdos272PhysicalBudget

end

section

/- Tracking the heavy point and the off-center progression family through reflection. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272FamilyReflection OpenProofs.Lib.Erdos272Reflection
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Incidence OpenProofs.Lib.Erdos272FewCrooked
open OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272ReflectedCenter

theorem reflectedProps272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F) (hc : c∈Icc 1 N)
    {S : Finset Nat} (hs : S∈F) :
    (N+1-c∈mirrorSet272 (N+1) S ↔ c∈S) ∧
    (progressionMember272 (mirrorSet272 (N+1) S) ↔ progressionMember272 S) := by
  let M := N+1
  have lim (x) (hx : x∈S) : x≤ M := by
    have y := (mem_Icc.mp (mem_powerset.mp (hf.1 hs) hx)).2
    dsimp [M]; omega
  have cN := (mem_Icc.mp hc).2
  refine ⟨⟨?_,fun h => mem_image.mpr ⟨c,h,rfl⟩⟩,⟨?_,mirrorProgression272 lim⟩⟩
  · intro h
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    have n := lim x hx
    change N+1-x=N+1-c at eq
    have same : x=c := by dsimp [M] at n; omega
    exact same ▸ hx
  · intro h
    have bound (x) (hx : x∈mirrorSet272 M S) : x≤ M := by obtain ⟨y,_,rfl⟩ := mem_image.mp hx; exact Nat.sub_le ..
    have ap := mirrorProgression272 bound h
    simpa only [progressionMember272,mirrorInvolution272 lim] using ap

theorem reflectedCenterCount272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F) (hc : c∈Icc 1 N) :
    #(through272 (crookedFamily272 (reflectFamily272 N F)) (N+1-c)) = #(through272 (crookedFamily272 F) c) := by
  classical
  let M := N+1
  let C := through272 (crookedFamily272 F) c
  have sc : C⊆F := (filter_subset ..).trans (filter_subset ..)
  have eq : through272 (crookedFamily272 (reflectFamily272 N F)) (M-c)=C.image (mirrorSet272 M) := by
    ext T
    constructor
    · intro h
      obtain ⟨h,b⟩ := mem_filter.mp h
      obtain ⟨h,bad⟩ := mem_filter.mp h
      obtain ⟨S,hs,rfl⟩ := mem_image.mp h
      obtain ⟨center,pr⟩ := reflectedProps272 hf hc hs
      exact mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_filter.mpr ⟨hs,fun g => bad (pr.mpr g)⟩,center.mp b⟩,rfl⟩
    · intro h
      obtain ⟨S,hs,rfl⟩ := mem_image.mp h
      obtain ⟨sC,b⟩ := mem_filter.mp hs
      obtain ⟨sf,bad⟩ := mem_filter.mp sC
      obtain ⟨center,pr⟩ := reflectedProps272 hf hc sf
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨S,sf,rfl⟩,fun g => bad (pr.mp g)⟩,center.mpr b⟩
  rw [eq]
  apply card_image_of_injOn
  intro S hs T ht e
  have lim {A : Finset Nat} (h : A∈C) (x) (hx : x∈A) : x≤ M := by
    have n := (mem_Icc.mp (mem_powerset.mp (hf.1 (sc h)) hx)).2
    dsimp [M]; omega
  simpa only [mirrorInvolution272 (lim hs),mirrorInvolution272 (lim ht)] using congrArg (mirrorSet272 M) e

theorem mirrorInterval272 {a b M : Nat} (ab : a≤ b) (bM : b≤ M) : mirrorSet272 M (Icc a b)=Icc (M-b) (M-a) := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro h
    have := mem_Icc.mp h
    exact mem_image.mpr ⟨M-z,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩

end OpenProofs.Lib.Erdos272ReflectedCenter

end

section

/- If few progressions avoid a heavy point, one off-center member gives enough saving. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272UniformLoss
open OpenProofs.Lib.Erdos272HeavyFamily OpenProofs.Lib.Erdos272FewCrooked OpenProofs.Lib.Erdos272Incidence
open OpenProofs.Lib.Erdos272LongCase OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272FewOuter

theorem fewOuterShort272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N)
    (hf : IsArithInterSet N F) (size : 2≤#F) (hc : c∈Icc 1 N)
    (heavy : 9*N^2≤1000*#(through272 (crookedFamily272 F) c))
    (few : 100*#(outerAP272 F c)≤ N^2) {B : Finset Nat} (hb : B∈F) (nc : c∉B) (short : 2*#B≤ N+1) : 2*#F≤ N^2 := by
  classical
  let C := crookedFamily272 F
  let Z := through272 C c
  let P := centerNontriv272 F c
  let Q := outerAP272 F c
  let E := C \ Z
  let U := (Icc 1 N).erase c
  let m := #(U \ B)
  have subC : C⊆F := filter_subset ..
  have subZ : Z⊆C := filter_subset ..
  have subP : P⊆F := filter_subset ..
  have budget := singleSurplus272 hf (subZ.trans subC) subP (fun S hs => (mem_filter.mp hs).2)
    (fun S hs => (mem_filter.mp hs).2.1) (fun S hs => (mem_filter.mp (subZ hs)).2)
    (fun S hs => (mem_filter.mp hs).2.2.1) (fun S hs => (mem_filter.mp hs).2.2.2) hb nc
  have err := heavyFewOutside272 (M:=1000) (by decide) (by norm_num at hn ⊢; omega) hf size subC
    (fun S hs => (mem_filter.mp hs).2) hc heavy
  have count := populationBalance272 (c:=c) hf
  have miss := missingSize272 (mem_powerset.mp (hf.1 hb)) nc hc
  change m+#B+1=N at miss
  have uu : #U≤ N := by simpa [Nat.card_Icc] using card_le_card (erase_subset c (Icc 1 N))
  have bb : #B≤ N := by omega
  have ix : 9*N≤20*m := by omega
  have sq := Nat.pow_le_pow_left ix 2
  have loss : (81:ℚ)*(N:ℚ)^2≤400*(m:ℚ)^2 := by exact_mod_cast (show 81*N^2≤400*m^2 by nlinarith only [sq])
  have er : (1000:ℚ)*#E≤(N:ℚ)^2 := by exact_mod_cast err
  have qr : (100:ℚ)*#Q≤(N:ℚ)^2 := by exact_mod_cast few
  have total : (#F:ℚ)≤#Z+#P+#Q+N+#E := by exact_mod_cast count
  have cap : ((#U).choose 2:ℚ)≤(N.choose 2:ℚ) := by exact_mod_cast Nat.choose_le_choose 2 uu
  change (#Z:ℚ)+#P+3/20*(m.choose 2:ℚ)≤((#U).choose 2:ℚ)+_+_ at budget
  rw [Nat.cast_choose_two] at budget
  rw [Nat.cast_choose_two (K:=ℚ) (a:=N)] at cap
  have root : 100000000≤ N.sqrt := Nat.le_sqrt'.mpr (by norm_num at hn ⊢; omega)
  have r := (Nat.mul_le_mul_right N.sqrt root).trans (by simpa [pow_two] using Nat.sqrt_le' N)
  have rN : (100000000:ℚ)*N.sqrt≤ N := by exact_mod_cast r
  have rootCost := mul_le_mul_of_nonneg_right rN (Nat.cast_nonneg (α:=ℚ) N)
  have bigN : (10^18:ℚ)≤ N := by exact_mod_cast (show 10^18≤ N by omega)
  have linear := mul_le_mul_of_nonneg_right bigN (Nat.cast_nonneg (α:=ℚ) N)
  have cost := mul_le_mul_of_nonneg_right (show (#B:ℚ)≤ N by exact_mod_cast bb)
    (show (0:ℚ)≤432*((N.sqrt:ℚ)+1) by positivity)
  have mr : (m:ℚ)≤ N := by exact_mod_cast (show m≤ N by omega)
  exact_mod_cast (show (2:ℚ)*#F≤(N:ℚ)^2 by linarith only [budget,cap,loss,er,qr,total,rootCost,linear,cost,mr])

theorem fewOuter272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N)
    (hf : IsArithInterSet N F) (size : 2≤#F) (hc : c∈Icc 1 N)
    (heavy : 9*N^2≤1000*#(through272 (crookedFamily272 F) c))
    (few : 100*#(outerAP272 F c)≤ N^2) : (#F:ℝ)≤(N:ℝ)^2/2+4000005000000*N := by
  by_cases long : ∀ S∈F,c∉S → N+2≤2*#S
  · exact largeOffCenter272 (by omega) ((mem_Icc.mp hc).2.trans (Nat.le_succ _)) hf long
  push Not at long
  obtain ⟨B,hb,off,short⟩ := long
  have bound : (2:ℝ)*#F≤(N:ℝ)^2 := by exact_mod_cast fewOuterShort272 hn hf size hc heavy few hb off (by omega)
  linarith [Nat.cast_nonneg (α:=ℝ) N]

end OpenProofs.Lib.Erdos272FewOuter

end

section

/- Choosing a periodic anchor well inside an actual long grid. -/

open Finset OpenProofs.Lib.Erdos272LongGrid OpenProofs.Lib.Erdos272GridAnchors OpenProofs.Lib.Erdos272Grid
open OpenProofs.Lib.Erdos272WorldCores OpenProofs.Lib.Erdos272WorldBudget

namespace OpenProofs.Lib.Erdos272FirstAnchor

structure AnchorRun272 where
  runStart272 : Nat
  runStep272 : Nat
  runEndIndex272 : Nat
  runMark272 : Nat

def markPoint272 (v : AnchorRun272) := v.runStart272+v.runMark272*v.runStep272

def validRun272 (N L : Nat) (S : Finset Nat) (v : AnchorRun272) : Prop :=
  0< v.runStep272 ∧ v.runStep272≤ N/L ∧ markPoint272 v∈periodicStarts272 N v.runStep272 L ∧
  2*L≤ v.runMark272 ∧ v.runMark272+1+2*L≤ v.runEndIndex272 ∧
  natGrid272 v.runStart272 v.runStep272 (v.runEndIndex272+1)⊆S

theorem anchorRunExists272 {N L : Nat} {S : Finset Nat} (hn : 10^32≤ N)
    (scale : L=N.sqrt/1000000000000000) (hL : 0< L) (sub : S⊆Icc 1 N)
    (size : N<10000*#S^2) (bad : #(badTriples272 S)≤6*N) : ∃ v,validRun272 N L S v := by
  obtain ⟨t,e,n,he,long,grid⟩ := retainedGrid272 hn size bad
  have len : 6*L≤ n := by omega
  obtain ⟨j,hj,_,period,_⟩ := twoAnchorEdges272 (t+2*L*e) he hL (show 2*L+1≤2*L+1 from le_rfl)
  let i := 2*L+j
  let v : AnchorRun272 := ⟨t,e,n,i⟩
  have fits (k) (hk : k≤ n) : t+k*e∈S := grid (mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩)
  have last := (mem_Icc.mp (sub (fits n le_rfl))).2
  have order := Nat.mul_le_mul_right e (show L≤ n by omega)
  have bound : e≤ N/L := (Nat.le_div_iff_mul_le hL).mpr (by rw [Nat.mul_comm]; omega)
  have ip : i+1+2*L≤ n := by dsimp [i]; omega
  have atI := (mem_Icc.mp (sub (fits i (by omega)))).2
  have eq : t+i*e=t+2*L*e+j*e := by dsimp [i]; ring
  exact ⟨v,he,bound,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le atI),by change L∣(t+i*e)/e; rw [eq]; exact period⟩,
    by dsimp [v,i]; omega,ip,grid⟩

theorem fullRunInCore272 {N L : Nat} {S : Finset Nat} {v : AnchorRun272} (valid : validRun272 N L S v) :
    natGrid272 v.runStart272 v.runStep272 (v.runEndIndex272+1) ⊆
      goodCore272 (markPoint272 v) (markPoint272 v+v.runStep272) S := by
  obtain ⟨hd,_,_,_,len,grid⟩ := valid
  apply progressionInCore272 ⟨_,_,gridIsAP272 hd⟩ grid
  · exact mem_image.mpr ⟨v.runMark272,mem_range.mpr (by omega),rfl⟩
  · exact mem_image.mpr ⟨v.runMark272+1,mem_range.mpr (by omega),by dsimp [markPoint272]; ring⟩

end OpenProofs.Lib.Erdos272FirstAnchor

end

section

/- The upper bound when the off-center progressions are right intervals. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272ActualIntervals OpenProofs.Lib.Erdos272DenseIntervals
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272HeavyFamily OpenProofs.Lib.Erdos272FewOuter
open OpenProofs.Lib.Erdos272Incidence OpenProofs.Lib.Erdos272FewCrooked OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272IntervalsCase

theorem rightIntervalCase272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N)
    (hf : IsArithInterSet N F) (size : 2≤#F) (hc : c∈Icc 1 N)
    (heavy : 9*N^2≤1000*#(through272 (crookedFamily272 F) c))
    (right : ∀ S∈outerAP272 F c, ∃ t : Nat×Nat,c< t.1 ∧ t.1≤ t.2 ∧ t.2≤ N ∧ S=Icc t.1 t.2) :
    (#F:ℝ)≤(N:ℝ)^2/2+4000005000000*N := by
  classical
  let C := crookedFamily272 F
  let Z := through272 C c
  let P := centerNontriv272 F c
  let Q := outerAP272 F c
  let E := C \ Z
  by_cases few : 100*#Q≤ N^2
  · exact fewOuter272 hn hf size hc heavy few
  have subC : C⊆F := filter_subset ..
  have subZ : Z⊆C := filter_subset ..
  have subP : P⊆F := filter_subset ..
  have subQ : Q⊆F := filter_subset ..
  have ne : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨I,L,R,count,actual,inside,ov,hL,hR⟩ := actualIntervals272 hf subQ ne (fun S => right S.val S.property)
  obtain ⟨m,bound,saving⟩ := rightDeficitSaving272 hf (subZ.trans subC) subP (fun S hs => (mem_filter.mp hs).2)
    (fun S hs => (mem_filter.mp hs).2.1) (fun S hs => (mem_filter.mp (subZ hs)).2)
    (fun S hs => (mem_filter.mp hs).2.2.1) (fun S hs => (mem_filter.mp hs).2.2.2) actual inside ov hL hR
  rw [count] at bound saving
  have msize : N<10*(m+1) := by
    by_contra! no
    have q := Nat.pow_le_pow_left no 2
    nlinarith only [q,bound,show N^2<100*#Q by omega]
  have gap : N≤20*m := by omega
  have gsr := Nat.pow_le_pow_left gap 2
  have sq : (N:ℚ)^2≤400*(m:ℚ)^2 := by exact_mod_cast (show N^2≤400*m^2 by nlinarith only [gsr])
  have err := heavyFewOutside272 (M:=10000000) (by decide) (by norm_num at hn ⊢; omega) hf size subC
    (fun S hs => (mem_filter.mp hs).2) hc heavy
  have total : (#F:ℚ)≤#Z+#P+#Q+N+#E := by exact_mod_cast populationBalance272 (c:=c) hf
  have er : (10000000:ℚ)*#E≤(N:ℚ)^2 := by exact_mod_cast err
  have cho : (#((Icc 1 N).erase c)).choose 2≤ N.choose 2 := Nat.choose_le_choose 2 (by simpa [Nat.card_Icc] using card_le_card (erase_subset c (Icc 1 N)))
  have cap : ((#((Icc 1 N).erase c)).choose 2:ℚ)≤(N.choose 2:ℚ) := by exact_mod_cast cho
  rw [Nat.cast_choose_two (K:=ℚ) (a:=N)] at cap
  have rs : 10^12≤ N.sqrt := Nat.le_sqrt'.mpr (by norm_num at hn ⊢; omega)
  have r := (Nat.mul_le_mul_right N.sqrt rs).trans (by simpa [pow_two] using Nat.sqrt_le' N)
  have rr : (10^12:ℚ)*N.sqrt≤ N := by exact_mod_cast r
  have npos := Nat.cast_nonneg (α:=ℚ) N
  have rN := mul_le_mul_of_nonneg_right rr npos
  have nn : (10^20:ℚ)≤ N := by exact_mod_cast (show 10^20≤ N by omega)
  have nN := mul_le_mul_of_nonneg_right nn npos
  have nat : 2*#F≤ N^2 := by exact_mod_cast (show (2:ℚ)*#F≤(N:ℚ)^2 by linarith only [saving,total,er,sq,cap,rN,nN,nn])
  have result : (2:ℝ)*#F≤(N:ℝ)^2 := by exact_mod_cast nat
  linarith [Nat.cast_nonneg (α:=ℝ) N]

end OpenProofs.Lib.Erdos272IntervalsCase

end

section

/- Counting original members whose core at the first anchor is crooked. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272FirstAnchor OpenProofs.Lib.Erdos272WorldCores
open OpenProofs.Lib.Erdos272GridAnchors OpenProofs.Lib.Erdos272Divisors OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272WorldBadCores

theorem badCoreGroup272 {N L : Nat} {F V : Finset (Finset Nat)} (hL : 0< L) (hf : IsArithInterSet N F)
    (sub : V⊆F) (v : Finset Nat → AnchorRun272) (valid : ∀ S∈V,validRun272 N L S (v S))
    (bad : ∀ S∈V,¬progressionMember272 (goodCore272 (markPoint272 (v S)) (markPoint272 (v S)+(v S).runStep272) S)) :
    #V≤124416*(N/L)^3 := by
  let D := N/L
  let Fd (d) := V.filter (fun S => (v S).runStep272=d)
  let rangeD := Icc 1 D
  have split : #V=∑ d∈rangeD,#(Fd d) := card_eq_sum_card_fiberwise fun S hs => mem_Icc.mpr ⟨(valid S hs).1,(valid S hs).2.1⟩
  have bystep (d) (hd : d∈rangeD) : #(Fd d)≤2*D*(62208*D) := by
    obtain ⟨pos,cap⟩ := mem_Icc.mp hd
    let A := periodicStarts272 N d L
    let R (x) := (Fd d).filter (fun S => markPoint272 (v S)=x)
    have count : #(Fd d)=∑ x∈A,#(R x) := by
      apply card_eq_sum_card_fiberwise
      intro S hs
      have h := (valid S (mem_filter.mp hs).1).2.2.1
      rwa [(mem_filter.mp hs).2] at h
    have per (x) (_ : x∈A) : #(R x)≤62208*D := by
      have subR : R x⊆V := (filter_subset ..).trans (filter_subset ..)
      have anchors (S) (hs : S∈R x) : x∈S ∧ x+d∈S := by
        obtain ⟨hs',eq⟩ := mem_filter.mp hs
        obtain ⟨hV,step⟩ := mem_filter.mp hs'
        obtain ⟨hp,_,_,_,len,fit⟩ := valid S hV
        have first : markPoint272 (v S)∈S := fit (mem_image.mpr ⟨(v S).runMark272,mem_range.mpr (by omega),rfl⟩)
        have last : markPoint272 (v S)+(v S).runStep272∈S :=
          fit (mem_image.mpr ⟨(v S).runMark272+1,mem_range.mpr (by omega),by dsimp [markPoint272]; ring⟩)
        simpa only [eq,step] using And.intro first last
      have limited := nonprogressionCores272 (show x< x+d by omega) hf (subR.trans sub)
        (fun S hs => (anchors S hs).1) (fun S hs => (anchors S hs).2) (by
          intro S hs
          obtain ⟨hs',eq⟩ := mem_filter.mp hs
          obtain ⟨hV,step⟩ := mem_filter.mp hs'
          simpa only [eq,step] using bad S hV)
      rw [Nat.add_sub_cancel_left] at limited
      have fourth := divisorFourth272 (n:=d) (by omega)
      have bound : d.divisors.card^2 ≤ d.divisors.card^4 := by
        rcases Nat.eq_zero_or_pos d.divisors.card with zero|positive
        · simp [zero]
        exact Nat.pow_le_pow_right positive (by decide)
      omega
    have total := sum_le_sum per
    simp only [sum_const,Nat.nsmul_eq_mul] at total
    have capA : #A≤2*D := (startCount272 N pos hL).trans (by change D+d≤2*D; omega)
    rw [count]
    exact total.trans (Nat.mul_le_mul_right _ capA)
  have all := sum_le_sum bystep
  simp only [sum_const,Nat.nsmul_eq_mul,show #rangeD=D by simp [rangeD,Nat.card_Icc],←split] at all
  change #V≤124416*D^3
  nlinarith only [all]

end OpenProofs.Lib.Erdos272WorldBadCores

end

section

/- Periodic edges of the core's own step bracket both original anchors. -/

open Finset OpenProofs.Lib.Erdos272FirstAnchor OpenProofs.Lib.Erdos272GridAnchors OpenProofs.Lib.Erdos272Grid
open OpenProofs.Lib.Erdos272WorldCores OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Witness
open OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Bracket OpenProofs.Lib.Erdos272OrientedCore

namespace OpenProofs.Lib.Erdos272Reanchor

structure CoreRun272 where
  coreStart272 : Nat
  coreStep272 : Nat
  coreLen272 : Nat

def coreGrid272 (q : CoreRun272) := natGrid272 q.coreStart272 q.coreStep272 q.coreLen272

def validCore272 (N L : Nat) (S : Finset Nat) (q : CoreRun272) : Prop :=
  0< q.coreStep272 ∧ q.coreStep272≤ N/L ∧ 2≤ q.coreLen272 ∧ coreGrid272 q ⊆ S ∧
    ∀ x∈S, x∉coreGrid272 q → ∃ p∈periodicStarts272 N q.coreStep272 L,
      p∈S ∧ p+q.coreStep272∈S ∧ ¬fitsTriple272 S p (p+q.coreStep272) x

theorem reanchor272 {N L : Nat} {S : Finset Nat} {v : AnchorRun272} (hL : 0< L) (sub : S⊆Icc 1 N)
    (valid : validRun272 N L S v) (good : progressionMember272 (goodCore272 (markPoint272 v) (markPoint272 v+v.runStep272) S)) :
    ∃ q,validCore272 N L S q := by
  let a := markPoint272 v
  let e := v.runStep272
  let b := a+e
  let C := goodCore272 a b S
  have run := fullRunInCore272 valid
  obtain ⟨he,cap,_,pre,post,grid⟩ := valid
  have mem (k) (hk : k≤ v.runEndIndex272) : v.runStart272+k*e∈C :=
    run (mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩)
  have aC : a∈C := mem v.runMark272 (by omega)
  have bC : b∈C := by
    have eq : b=v.runStart272+(v.runMark272+1)*e := by dsimp [b,a,e,markPoint272]; ring
    exact eq ▸ mem _ (by omega)
  have bdiff : a< b := by dsimp [b,e]; omega
  have pair : ({a,b}:Finset Nat)⊆C := insert_subset_iff.mpr ⟨aC,singleton_subset_iff.mpr bC⟩
  have big : 2≤#C := by simpa only [card_pair bdiff.ne] using card_le_card pair
  have hn : C.Nonempty := ⟨a,aC⟩
  let t := C.min' hn
  let z := C.max' hn
  let d := hullStep272 C hn
  let k := (z-t)/d+1
  have hd : 0< d := positiveHullStep272 hn big
  have eq : C=natGrid272 t d k := by
    rw [←hullGrid272 hn big]
    exact Subset.antisymm (subsetHull272 ..) ((setIsAPIffHull272 hn big).mp good)
  have ap : (C:Set Nat).IsAPOfLengthWith k t d := eq ▸ gridIsAP272 hd
  have dv : d∣e := by simpa only [b,Nat.add_sub_cancel_left] using stepDividesDiff272 ap aC bC
  have de : d≤ e := Nat.le_of_dvd he dv
  have csub : C⊆S := filter_subset ..
  have ka : 2≤ k := by rwa [eq,gridCard272 hd] at big
  let q : CoreRun272 := ⟨t,d,k⟩
  have qeq : coreGrid272 q=C := eq.symm
  refine ⟨q,hd,de.trans cap,ka,qeq ▸ csub,?_⟩
  intro x xs out
  change x∉coreGrid272 q at out
  rw [qeq] at out
  have far := mem (v.runMark272+1+2*L) post
  have start := mem 0 (Nat.zero_le _)
  simp only [Nat.zero_mul,Nat.add_zero] at start
  have pre' : v.runStart272+L*d≤ a := by
    have h := Nat.mul_le_mul (show L≤ v.runMark272 by omega) de
    change _≤ v.runStart272+v.runMark272*e
    omega
  have post' : b+L*d≤ v.runStart272+(v.runMark272+1+2*L)*e := by
    have h := Nat.mul_le_mul (show L≤2*L by omega) de
    change (v.runStart272+v.runMark272*e+e)+L*d≤_
    nlinarith only [h]
  obtain ⟨i,hi,_,il,_⟩ := twoAnchorEdges272 v.runStart272 hd hL (show 2*L+1≤2*L+1 from le_rfl)
  obtain ⟨j,hj,_,jr,_⟩ := twoAnchorEdges272 b hd hL (show 2*L+1≤2*L+1 from le_rfl)
  let u := v.runStart272+i*d
  let w := b+j*d
  have left (n) (hn : n≤ L) : v.runStart272+n*d∈C := by
    apply intermediatePoint272 ap start aC (by omega) _ (by simp)
    have := Nat.mul_le_mul_right d hn
    omega
  have right (n) (hn : n≤ L) : b+n*d∈C := by
    apply intermediatePoint272 ap bC far (by omega) _ (by simp)
    have := Nat.mul_le_mul_right d hn
    omega
  have uC := left i hi.le
  have wC := right j hj.le
  have ud : u+d∈C := by simpa only [u,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using left (i+1) hi
  have wd : w+d∈C := by simpa only [w,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using right (j+1) hj
  have eligible (y) (hy : y∈C) (per : L∣y/d) : y∈periodicStarts272 N d L :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (sub (csub hy))).2),per⟩
  by_cases gu : fitsTriple272 S u (u+d) x
  · refine ⟨w,eligible w wC jr,csub wC,csub wd,fun gw => out (mem_filter.mpr ⟨xs,?_⟩)⟩
    have first : u≤ a := by have := Nat.mul_le_mul_right d hi.le; dsimp [u]; omega
    have last : b≤ w+d := by dsimp [w]; omega
    exact bracketGood272 hd first bdiff.le last (progressionResidue272 ap uC aC) (progressionResidue272 ap uC bC)
      (progressionResidue272 ap uC wC) gu gw
  · exact ⟨u,eligible u uC il,csub uC,csub ud,gu⟩

end OpenProofs.Lib.Erdos272Reanchor

end

section

/- Either orientation of the interval-only part of the heavy-point argument. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272FamilyReflection OpenProofs.Lib.Erdos272Reflection
open OpenProofs.Lib.Erdos272ReflectedCenter OpenProofs.Lib.Erdos272IntervalsCase OpenProofs.Lib.Erdos272Population
open OpenProofs.Lib.Erdos272Incidence OpenProofs.Lib.Erdos272FewCrooked OpenProofs.Lib.Erdos272Star
open OpenProofs.Lib.Erdos272Family

namespace OpenProofs.Lib.Erdos272AllIntervals

theorem intervalCase272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (size : 2≤#F) (hc : c∈Icc 1 N) (heavy : 9*N^2≤1000*#(through272 (crookedFamily272 F) c))
    (intervals : ∀ S∈outerAP272 F c, ∃ a b, a≤ b ∧ S=Icc a b) :
    (#F:ℝ)≤(N:ℝ)^2/2+4000005000000*N := by
  classical
  let Q := outerAP272 F c
  have sub : Q⊆F := filter_subset ..
  have data {S : Finset Nat} (hs : S∈Q) : ∃ a b,1≤ a ∧ a≤ b ∧ b≤ N ∧ S=Icc a b := by
    obtain ⟨a,b,ord,eq⟩ := intervals S hs
    have sU := mem_powerset.mp (hf.1 (sub hs))
    rw [eq] at sU
    exact ⟨a,b,(mem_Icc.mp (sU (mem_Icc.mpr ⟨le_rfl,ord⟩))).1,ord,
      (mem_Icc.mp (sU (mem_Icc.mpr ⟨ord,le_rfl⟩))).2,eq⟩
  by_cases right : ∀ S∈Q,∀ x∈S,c< x
  · apply rightIntervalCase272 hn hf size hc heavy
    intro S hs
    obtain ⟨a,b,_,ord,bN,eq⟩ := data hs
    have aS : a∈S := eq ▸ mem_Icc.mpr ⟨le_rfl,ord⟩
    exact ⟨(a,b),right S hs a aS,ord,bN,eq⟩
  push Not at right
  obtain ⟨T,ht,y,yt,low⟩ := right
  obtain ⟨u,v,_,uv,_,interval⟩ := data ht
  have noT : c∉T := (mem_filter.mp ht).2.1
  rw [interval] at noT yt
  have lo := mem_Icc.mp yt
  have vc : v< c := by apply Nat.lt_of_not_ge; intro h; exact noT (mem_Icc.mpr ⟨by omega,h⟩)
  obtain ⟨ok,count⟩ := reflectAdmissible272 hf
  rw [←count]
  have mc : N+1-c∈Icc 1 N := by have := mem_Icc.mp hc; exact mem_Icc.mpr ⟨by omega,by omega⟩
  apply rightIntervalCase272 hn ok (by rwa [count]) mc (by rwa [reflectedCenterCount272 hf hc])
  intro R hr
  obtain ⟨rf,ro,rp⟩ := mem_filter.mp hr
  obtain ⟨S,hs,rfl⟩ := mem_image.mp rf
  obtain ⟨cent,pr⟩ := reflectedProps272 hf hc hs
  have off : c∉S := fun h => ro (cent.mpr h)
  have sQ : S∈Q := mem_filter.mpr ⟨hs,off,pr.mp rp⟩
  obtain ⟨a,b,a₁,ab,bN,eq⟩ := data sQ
  obtain ⟨z,_,zs,zt⟩ := meetsFamily272 hf size hs (sub ht)
  rw [eq] at zs off
  rw [interval] at zt
  have s := mem_Icc.mp zs
  have t := mem_Icc.mp zt
  have bc : b< c := by apply Nat.lt_of_not_ge; intro h; exact off (mem_Icc.mpr ⟨by omega,h⟩)
  have cN := (mem_Icc.mp hc).2
  refine ⟨(N+1-b,N+1-a),by change N+1-c< N+1-b; omega,by change N+1-b≤ N+1-a; omega,
    by change N+1-a≤ N; omega,?_⟩
  rw [eq,mirrorInterval272 ab (by omega : b≤ N+1)]

end OpenProofs.Lib.Erdos272AllIntervals

end

section

/- Bounding the entire group of admissible members with progression cores. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272WorldDepth OpenProofs.Lib.Erdos272Reanchor
open OpenProofs.Lib.Erdos272GridAnchors OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Hull
open OpenProofs.Lib.Erdos272OrientedCore OpenProofs.Lib.Erdos272Family

namespace OpenProofs.Lib.Erdos272WorldGroups

theorem progressionCoreGroup272 {N L H : Nat} {F G : Finset (Finset Nat)} (hn : 1000000≤ N) (hL : 0< L)
    (hf : IsArithInterSet N F) (size : 2≤#F) (sub : G⊆F) (bad : ∀ S∈G,¬progressionMember272 S)
    (small : ∀ S∈G,#S≤ H) (assigned : ∀ S∈G,∃ q,validCore272 N L S q) :
    #G≤(N/L)*(8*N+4*H*(N/L)) := by
  classical
  let q (S : Finset Nat) := if h : S∈G then (assigned S h).choose else (⟨0,0,0⟩ : CoreRun272)
  have valid (S) (hs : S∈G) : validCore272 N L S (q S) := by simpa only [q,dif_pos hs] using (assigned S hs).choose_spec
  let D := Icc 1 (N/L)
  let R (d) := G.filter (fun S => (q S).coreStep272=d)
  have split : #G=∑ d∈D,#(R d) := card_eq_sum_card_fiberwise fun S hs => mem_Icc.mpr ⟨(valid S hs).1,(valid S hs).2.1⟩
  have each (d) (hd : d∈D) : #(R d)≤8*N+4*H*(N/L) := by
    obtain ⟨pos,cap⟩ := mem_Icc.mp hd
    let a (S) := (q S).coreStart272
    let k (S) := (q S).coreLen272
    let grid (S) := OpenProofs.Lib.Erdos272Grid.natGrid272 (a S) d (k S)
    have core (S) (hs : S∈R d) : coreGrid272 (q S)=grid S := by
      change OpenProofs.Lib.Erdos272Grid.natGrid272 _ (q S).coreStep272 _=_
      rw [(mem_filter.mp hs).2]
    have outside (x) : #((R d).filter (fun S => x∈S ∧ x∉grid S)) ≤ 2*(N/L) := by
      let B := (R d).filter (fun S => x∈S ∧ x∉grid S)
      have wit (S : B) : ∃ p∈periodicStarts272 N d L, p∈S.val ∧ p+d∈S.val ∧ ¬fitsTriple272 S.val p (p+d) x := by
        obtain ⟨hs,hx,no⟩ := mem_filter.mp S.property
        have t := (valid S.val (mem_filter.mp hs).1).2.2.2.2 x hx (fun h => no (core S.val hs ▸ h))
        rwa [(mem_filter.mp hs).2] at t
      let f (S : B) : periodicStarts272 N d L := ⟨(wit S).choose,(wit S).choose_spec.1⟩
      have tri (S : B) : ({(f S).val,(f S).val+d,x}:Finset Nat)⊆S.val :=
        insert_subset_iff.mpr ⟨(wit S).choose_spec.2.1,insert_subset_iff.mpr
          ⟨(wit S).choose_spec.2.2.1,singleton_subset_iff.mpr (mem_filter.mp S.property).2.1⟩⟩
      have inj : Function.Injective f := by
        intro S T heq
        have sm := (mem_filter.mp (mem_filter.mp S.property).1).1
        have tm := (mem_filter.mp (mem_filter.mp T.property).1).1
        exact Subtype.ext (privateWitness272 hf _ (sub sm) (sub tm) (tri S) (by rw [heq]; exact tri T) (wit S).choose_spec.2.2.2)
      exact (card_le_card_of_injective inj).trans ((startCount272 N pos hL).trans (by omega))
    have subR : R d⊆G := filter_subset ..
    have length (S) (hs : S∈R d) : 2≤ k S := (valid S (subR hs)).2.2.1
    have incl (S) (hs : S∈R d) : grid S⊆S := (core S hs) ▸ (valid S (subR hs)).2.2.2.1
    have depth := fiberDepth272 hn hf (subR.trans sub) (fun S hs => bad S (subR hs)) a k pos length incl
    have bound := stepCoreCount272 (G:=R d) a k pos (fun S hs T ht => by
      obtain ⟨x,_,sx,tx⟩ := meetsFamily272 hf size (sub (subR hs)) (sub (subR ht))
      exact ⟨x,mem_inter.mpr ⟨sx,tx⟩⟩) (fun S hs => small S (subR hs)) depth outside
    nlinarith only [bound]
  rw [split]
  simpa [D,Nat.card_Icc] using sum_le_sum each

end OpenProofs.Lib.Erdos272WorldGroups

end

section

/- Every sufficiently large admissible family above one half has a heavy vertex. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272WorldRetained OpenProofs.Lib.Erdos272FirstAnchor
open OpenProofs.Lib.Erdos272WorldGroups OpenProofs.Lib.Erdos272WorldBadCores OpenProofs.Lib.Erdos272Reanchor
open OpenProofs.Lib.Erdos272WorldCores OpenProofs.Lib.Erdos272FewCrooked OpenProofs.Lib.Erdos272Incidence
open OpenProofs.Lib.Erdos272Star

namespace OpenProofs.Lib.Erdos272NoHeavy

theorem heavyNecessary272 {N : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (large : N^2<2*#F) : ∃ c∈Icc 1 N, 9*N^2<1000*#(through272 (crookedFamily272 F) c) := by
  classical
  by_contra! thin
  have nn : 1000000≤ N := by omega
  have size : 2≤#F := by have := Nat.pow_le_pow_left (show 2≤ N by omega) 2; omega
  obtain ⟨G,sub,many,middle⟩ := retainedMiddle272 nn hf large thin
  let r := N.sqrt
  let L := r/1000000000000000
  let D := N/L
  let K := 8000000000000000
  have root : r^2≤ N := Nat.sqrt_le' N
  have hi : N<(r+1)^2 := Nat.lt_succ_sqrt' N
  have enough : 10^62≤ r := Nat.le_sqrt'.mpr (by norm_num at hn ⊢; omega)
  have lpos : 0< L := by dsimp [L]; omega
  have rpos : 0< r := by omega
  have npos : 0< N := by omega
  have scale : r≤2000000000000000*L := by dsimp [L]; omega
  have upper : N≤4*r^2 := by have := Nat.pow_le_pow_left (show r+1≤2*r by omega) 2; nlinarith only [this,hi]
  have cap : D≤ K*r := by
    have h := Nat.div_mul_le_self N L
    have s := Nat.mul_le_mul_right r scale
    apply Nat.le_of_mul_le_mul_right (b:=K*r) _ lpos
    change D*L≤ N at h
    dsimp [K]
    nlinarith only [h,s,upper]
  have small (S) (hs : S∈G) : #S≤100*r := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    have bound := (middle S hs).2.2.1.trans (Nat.mul_le_mul_left 2500 upper)
    nlinarith only [bound]
  have choose (S) (hs : S∈G) := anchorRunExists272 (N:=N) (L:=L) (by omega) rfl lpos (mem_powerset.mp (hf.1 (sub hs)))
    (middle S hs).2.1 (middle S hs).2.2.2
  let v (S) := if h : S∈G then (choose S h).choose else (⟨0,0,0,0⟩ : AnchorRun272)
  have valid (S) (hs : S∈G) : validRun272 N L S (v S) := by simpa only [v,dif_pos hs] using (choose S hs).choose_spec
  let isAP (S) := progressionMember272 (goodCore272 (markPoint272 (v S)) (markPoint272 (v S)+(v S).runStep272) S)
  let A := G.filter isAP
  let B := G.filter (fun S => ¬isAP S)
  have sa : A⊆G := filter_subset ..
  have sb : B⊆G := filter_subset ..
  have countA := progressionCoreGroup272 (L:=L) nn lpos hf size (sa.trans sub) (fun S hs => (middle S (sa hs)).1)
    (fun S hs => small S (sa hs)) (fun S hs => reanchor272 lpos (mem_powerset.mp (hf.1 (sub (sa hs))))
      (valid S (sa hs)) (mem_filter.mp hs).2)
  have countB := badCoreGroup272 lpos hf (sb.trans sub) v (fun S hs => valid S (sb hs)) (fun S hs => (mem_filter.mp hs).2)
  have partition : #A+#B=#G := card_filter_add_card_filter_not _
  change #A≤ D*(8*N+4*(100*r)*D) at countA
  change #B≤124416*D^3 at countB
  have a := Nat.mul_le_mul cap (Nat.add_le_add_left (Nat.mul_le_mul_left (4*(100*r)) cap) (8*N))
  have b := Nat.pow_le_pow_left cap 3
  have cubic := Nat.mul_le_mul_right r root
  have linear : #G≤10^55*(r*N) := by
    dsimp [K] at a b
    nlinarith only [a,b,cubic,countA,countB,partition,Nat.zero_le (r*N)]
  have below : 25*10^55*r< N := by
    have h := Nat.mul_lt_mul_of_pos_right (show 25*10^55< r by omega) rpos
    nlinarith only [h,root]
  have prod := Nat.mul_lt_mul_of_pos_right below npos
  nlinarith only [prod,linear,many]

end OpenProofs.Lib.Erdos272NoHeavy

end

section

/- Exhaustion of the cases preceding the six finite interval trees. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272NoHeavy OpenProofs.Lib.Erdos272AllIntervals
open OpenProofs.Lib.Erdos272ShortCase OpenProofs.Lib.Erdos272FewOuter OpenProofs.Lib.Erdos272Star
open OpenProofs.Lib.Erdos272Family OpenProofs.Lib.Erdos272FewCrooked OpenProofs.Lib.Erdos272Incidence
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Hull OpenProofs.Lib.Erdos272Grid
open OpenProofs.Lib.Erdos272Progressions

namespace OpenProofs.Lib.Erdos272Remaining

theorem outerStride272 {N : Nat} {S : Finset Nat} (sub : S⊆Icc 1 N)
    (ap : progressionMember272 S) (big : 23*N<256*(#S-1)) :
    stride272 S∈Icc 1 11 ∧ (stride272 S=1 → ∃ a b,a≤ b ∧ S=Icc a b) := by
  have size : 2≤#S := by omega
  have ne : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' ne
  let b := S.max' ne
  let d := hullStep272 S ne
  let k := (b-a)/d
  have hd : 0< d := positiveHullStep272 ne size
  have ha : 1≤ a := (mem_Icc.mp (sub (S.min'_mem ne))).1
  have hb : b≤ N := (mem_Icc.mp (sub (S.max'_mem ne))).2
  have ab : a≤ b := S.min'_le_max' ne
  have grid : S=natGrid272 a d (k+1) := by
    rw [←hullGrid272 ne size]
    exact Subset.antisymm (subsetHull272 ..) ((setIsAPIffHull272 ne size).mp ap)
  have card : #S=k+1 := by rw [grid,gridCard272 hd]
  have cap : k*d≤ b-a := Nat.div_mul_le_self ..
  have eq : stride272 S=d := by simp [stride272,d,ne]
  rw [eq]
  refine ⟨mem_Icc.mpr ⟨hd,?_⟩,?_⟩
  · by_contra! too
    have := Nat.mul_le_mul_left k (show 12≤ d by omega)
    omega
  · intro one
    refine ⟨a,b,ab,?_⟩
    rw [grid,one]
    have hk : k=b-a := by simp [k,one]
    ext x
    simp only [natGrid272,mem_image,mem_range,mul_one,mem_Icc]
    constructor
    · rintro ⟨i,hi,rfl⟩; omega
    · rintro ⟨lo,hi⟩; exact ⟨x-a,by omega,by omega⟩

structure HardFamily272 (N c : Nat) (F : Finset (Finset Nat)) : Prop where
  centerIn272 : c∈Icc 1 N
  centerLoad272 : 9*N^2<1000*#(through272 (crookedFamily272 F) c)
  outerMass272 : N^2<100*#(outerAP272 F c)
  outerLength272 : ∀ S∈F,c∉S → 23*N<256*(#S-1)
  outerSteps272 : ∀ S∈outerAP272 F c,stride272 S∈Icc 1 11
  nonunitStep272 : ∃ S∈outerAP272 F c,2≤ stride272 S

theorem remainingFamily272 {N : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N)
    (hf : IsArithInterSet N F) :
    (#F:ℝ)≤(N:ℝ)^2/2+4000005000000*N ∨ ∃ c, HardFamily272 N c F := by
  classical
  have small (h : 2*#F≤ N^2) : (#F:ℝ)≤(N:ℝ)^2/2+4000005000000*N := by
    have r : (2:ℝ)*#F≤(N:ℝ)^2 := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  by_cases many : N^2<2*#F
  · obtain ⟨c,hc,hc'⟩ := heavyNecessary272 hn hf many
    have size : 2≤#F := by have := Nat.pow_le_pow_left (show 2≤ N by omega) 2; omega
    by_cases mass : N^2<100*#(outerAP272 F c)
    · by_cases long : ∀ S∈F,c∉S → 23*N<256*(#S-1)
      · have props (S) (hs : S∈outerAP272 F c) := outerStride272 (mem_powerset.mp (hf.1 (mem_filter.mp hs).1))
          (mem_filter.mp hs).2.2 (long S (mem_filter.mp hs).1 (mem_filter.mp hs).2.1)
        by_cases d : ∃ S∈outerAP272 F c,2≤ stride272 S
        · exact Or.inr ⟨c,hc,hc',mass,long,fun S hs => (props S hs).1,d⟩
        · left
          apply intervalCase272 hn hf size hc hc'.le
          intro S hs
          exact (props S hs).2 (by have := (mem_Icc.mp (props S hs).1).1; have hnot : ¬ 2≤ stride272 S := fun h => d ⟨S,hs,h⟩; omega)
      · push Not at long
        obtain ⟨S,hs,off,len⟩ := long
        exact Or.inl (small (shortOffCenter272 (by norm_num at hn ⊢; omega) hf hc hc'.le hs off len))
    · exact Or.inl (fewOuter272 hn hf size hc hc'.le (by omega))
  · exact Or.inl (small (by omega))

end OpenProofs.Lib.Erdos272Remaining

end

section

/- A whole-family inequality from the shortest off-center progression. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Population
open OpenProofs.Lib.Erdos272WeightSum OpenProofs.Lib.Erdos272UniformLoss OpenProofs.Lib.Erdos272MixedBudget
open OpenProofs.Lib.Erdos272ShiftedSurplus OpenProofs.Lib.Erdos272PhysicalShift OpenProofs.Lib.Erdos272PhysicalBudget
open OpenProofs.Lib.Erdos272Remaining

namespace OpenProofs.Lib.Erdos272ShortestBudget

theorem shortestWeighted272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N)
    (hf : IsArithInterSet N F) (hard : HardFamily272 N c F) (size : 2≤#F)
    {B : Finset Nat} (hb : B∈outerAP272 F c) {w beta : ℚ} {o : Bool} (test : modeTest272 o beta w w w)
    (restrict : stepRestriction272 o beta N c (centerNontriv272 F c)) :
    (#F:ℚ)+w*((N:ℚ)-(↑(#B-1):ℚ))^2/2≤(N:ℚ)^2/2+#(outerAP272 F c)+(N:ℚ)^2/10000 := by
  classical
  let U := (Icc 1 N).erase c
  let J := (U \ B).powersetCard 2
  have sb := (mem_filter.mp hb).1
  have off := (mem_filter.mp hb).2.1
  have fit : J⊆U.powersetCard 2 := fun q hq => by
    obtain ⟨inc,sz⟩ := mem_powersetCard.mp hq
    exact mem_powersetCard.mpr ⟨inc.trans sdiff_subset,sz⟩
  have miss (q) (hq : q∈J) : ¬(q∩B).Nonempty := by
    rintro ⟨x,hx⟩
    exact (mem_sdiff.mp ((mem_powersetCard.mp hq).1 (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
  have pay := fullShifted272 hn hf hard.centerIn272 size hard.centerLoad272.le
    (fun q h => ⟨B,sb,off,miss q h⟩) sb off miss (tau:=0) (by decide) (by decide) test restrict
  have same (q : Finset Nat) : 1-pairWeight272 w w w c q=w := by
    unfold pairWeight272 retainedWeight272
    split_ifs <;> ring
  have w₀ := test.2.2.1
  have w₁ := test.2.2.2.1
  have gain := sumPairCharge272 _ J J fit Subset.rfl (fun q => 1-pairWeight272 w w w c q)
    (fun q _ => (same q).symm ▸ w₀) 0 w 0
    (fun q _ => by rw [same]; simp [w₀]) (fun q _ => by rw [same]; simp [w₁])
  let m := #(U \ B)
  have cnt := missingSize272 (mem_powerset.mp (hf.1 sb)) off hard.centerIn272
  change m+#B+1=N at cnt
  have big := hard.outerLength272 B sb off
  have sz : 1≤#B := by omega
  have sum : (m:ℚ)+(↑(#B-1):ℚ)+2=N := by exact_mod_cast (show m+(#B-1)+2=N by omega)
  have limit : (m:ℚ)≤ N := by exact_mod_cast (show m≤ N by omega)
  simp only [zero_mul,zero_add,show #J=m.choose 2 from card_powersetCard ..] at gain
  rw [Nat.cast_choose_two] at gain
  have n : (1000000:ℚ)≤ N := by exact_mod_cast (show 1000000≤ N by omega)
  have linear := mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α:=ℚ) N)
  have wm := mul_le_mul_of_nonneg_right w₁ (Nat.cast_nonneg (α:=ℚ) m)
  rw [show (N:ℚ)-(↑(#B-1):ℚ)=(m:ℚ)+2 by linarith only [sum]]
  nlinarith only [pay,gain,limit,linear,wm,w₁,n]

end OpenProofs.Lib.Erdos272ShortestBudget

end

section

/- Reflection preserves each positive stride and reflects its endpoint coordinates. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Reflection OpenProofs.Lib.Erdos272ReflectedCenter
open OpenProofs.Lib.Erdos272FamilyReflection OpenProofs.Lib.Erdos272StepGeometry OpenProofs.Lib.Erdos272Star
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Remaining

namespace OpenProofs.Lib.Erdos272MirrorSteps

theorem mirrorEndpoints272 {M : Nat} {S : Finset Nat} (ne : S.Nonempty) :
    start272 (mirrorSet272 M S)=M-endPoint272 S ∧ endPoint272 (mirrorSet272 M S)=M-start272 S := by
  have mn := mirrorNonempty272 (M:=M) ne
  obtain ⟨a,b⟩ := endpointsIn272 ne
  have lo := mem_image.mpr (show ∃ x∈S,M-x=M-endPoint272 S from ⟨_,b,rfl⟩)
  have hi := mem_image.mpr (show ∃ x∈S,M-x=M-start272 S from ⟨_,a,rfl⟩)
  obtain ⟨ma,mb⟩ := endpointsIn272 mn
  obtain ⟨x,hx,ex⟩ := mem_image.mp ma
  obtain ⟨y,hy,ey⟩ := mem_image.mp mb
  have l : start272 S≤ y := by simpa [start272,ne] using S.min'_le y hy
  have r : x≤ endPoint272 S := by simpa [endPoint272,ne] using S.le_max' _ hx
  have ml : start272 (mirrorSet272 M S)≤ M-endPoint272 S := by
    simpa [start272,mn] using (mirrorSet272 M S).min'_le _ lo
  have mr : M-start272 S≤ endPoint272 (mirrorSet272 M S) := by
    simpa [endPoint272,mn] using (mirrorSet272 M S).le_max' _ hi
  constructor <;> omega

theorem mirrorStride272 {M : Nat} {S : Finset Nat} (big : 2≤#S) (ap : progressionMember272 S)
    (sub : ∀ x∈S,x≤ M) : stride272 (mirrorSet272 M S)=stride272 S := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  have ⟨a,b⟩ := mirrorEndpoints272 (M:=M) ne
  have eq := mirrorCard272 sub
  have len := (apFormat272 (S:=mirrorSet272 M S) (eq ▸ big) (mirrorProgression272 sub ap)).2.2
  rw [eq,a,b] at len
  have h := (apFormat272 big ap).2.2
  have u := sub _ (endpointsIn272 ne).1
  have v := sub _ (endpointsIn272 ne).2
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<#S-1) (by omega)

theorem mirrorOuter272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F) (hc : c∈Icc 1 N) :
    outerAP272 (reflectFamily272 N F) (N+1-c)=(outerAP272 F c).image (mirrorSet272 (N+1)) := by
  classical
  ext T
  constructor
  · intro h
    obtain ⟨inF,off,ap⟩ := mem_filter.mp h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp inF
    obtain ⟨eq,pr⟩ := reflectedProps272 hf hc hs
    exact mem_image.mpr ⟨S,mem_filter.mpr ⟨hs,fun inc => off (eq.mpr inc),pr.mp ap⟩,rfl⟩
  · intro h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨inF,off,ap⟩ := mem_filter.mp hs
    obtain ⟨eq,pr⟩ := reflectedProps272 hf hc inF
    exact mem_filter.mpr ⟨mem_image.mpr ⟨S,inF,rfl⟩,fun inc => off (eq.mp inc),pr.mpr ap⟩

end OpenProofs.Lib.Erdos272MirrorSteps

end

section

/- Summing minimum-length caps over the actual off-center steps. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Population
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272FixedCap OpenProofs.Lib.Erdos272Family
open OpenProofs.Lib.Erdos272CapAlgebra OpenProofs.Lib.Erdos272ChainCap OpenProofs.Lib.Erdos272StepGeometry

namespace OpenProofs.Lib.Erdos272OffCount

theorem offCaps272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (n₀ : 0< N) {D k : Nat}
    (start : ∀ S∈outerAP272 F c,D≤ stride272 S) (len : ∀ S∈outerAP272 F c,k≤#S-1) (hD : 1≤ D) :
    (#(outerAP272 F c):ℚ) ≤ (∑ d∈Icc D 11,chainCap272 ((k:ℚ)/N) (1/(d:ℚ)))*(N:ℚ)^2+
      11*((N:ℚ)+1) := by
  classical
  let Q := outerAP272 F c
  let R (d : Nat) := Q.filter fun S => stride272 S=d
  have spec (d) (S) (hs : S∈R d) := mem_filter.mp hs
  have sub (S) (hs : S∈Q) : S∈F := (mem_filter.mp hs).1
  have big (S) (hs : S∈Q) : 2≤#S := by
    have := hard.outerLength272 S (sub S hs) (mem_filter.mp hs).2.1
    omega
  have realN : (0:ℚ)< N := by exact_mod_cast n₀
  have each (d) (hd : d∈Icc D 11) :
      (#(R d):ℚ)≤ chainCap272 ((k:ℚ)/N) (1/(d:ℚ))*(N:ℚ)^2+((N:ℚ)+1) := by
    have pos := hD.trans (mem_Icc.mp hd).1
    have cap := fixedCap272 (lo:=0) (hi:=N) (k:=k) pos (fun S hs => big S (spec d S hs).1)
      (fun _ hs => (mem_filter.mp (spec d _ hs).1).2.2) (by
        intro S hs T ht
        obtain ⟨x,_,hx,hy⟩ := meetsFamily272 hf size (sub S (spec d S hs).1) (sub T (spec d T ht).1)
        exact ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩) (by
        intro S hs
        have ne : S.Nonempty := card_pos.mp (by have := big S (spec d S hs).1; omega)
        exact ⟨(spec d S hs).2,Nat.zero_le _,(mem_Icc.mp (mem_powerset.mp (hf.1 (sub S (spec d S hs).1)) (endpointsIn272 ne).2)).2,len S (spec d S hs).1⟩)
    simp only [Nat.sub_zero] at cap
    have eq := capScale272 ((k:ℚ)/N) (1/(d:ℚ)) realN
    rw [div_mul_cancel₀ _ realN.ne',show (1/(d:ℚ))*(N:ℚ)=(N:ℚ)/d by ring] at eq
    have b := div_le_self (Nat.cast_nonneg (α:=ℚ) N) (show (1:ℚ)≤ d by exact_mod_cast pos)
    linarith only [cap,eq,b]
  have total : #Q=∑ d∈Icc D 11,#(R d) := card_eq_sum_card_fiberwise (f:=stride272) (fun S h => mem_Icc.mpr
    ⟨start S h,(mem_Icc.mp (hard.outerSteps272 S h)).2⟩)
  have cap := sum_le_sum each
  simp only [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul,←Nat.cast_sum] at cap
  have count : #(Icc D 11)≤11 := by rw [Nat.card_Icc]; omega
  have er := mul_le_mul_of_nonneg_right (show (↑(#(Icc D 11)):ℚ)≤11 by exact_mod_cast count)
    (show (0:ℚ)≤ N+1 by positivity)
  change (#Q:ℚ)≤_
  rw [total]
  linarith only [cap,er]

end OpenProofs.Lib.Erdos272OffCount

end

section

/- The direct family estimate using all progressions and any one off-center witness. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Population
open OpenProofs.Lib.Erdos272OneSet OpenProofs.Lib.Erdos272SmallHit OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272FewCrooked OpenProofs.Lib.Erdos272Incidence OpenProofs.Lib.Erdos272HeavyFamily

namespace OpenProofs.Lib.Erdos272DirectBudget

theorem directFamily272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N)
    (hf : IsArithInterSet N F) (hard : HardFamily272 N c F) (size : 2≤#F)
    {B : Finset Nat} (hb : B∈F) (off : c∉B) :
    (#F:ℚ)+((N:ℚ)-(↑(#B-1):ℚ))^2/2 ≤ (N:ℚ)^2/2+#(centerNontriv272 F c)+#(outerAP272 F c)+(N:ℚ)^2/100000 := by
  classical
  let C := crookedFamily272 F
  let Z := through272 C c
  let P := centerNontriv272 F c
  let Q := outerAP272 F c
  have subC : C⊆F := filter_subset ..
  have subZ : Z⊆C := filter_subset ..
  have bad (S) (hs : S∈C) : ¬progressionMember272 S := (mem_filter.mp hs).2
  have err := heavyFewOutside272 (M:=1000000) (by decide) (by norm_num at hn ⊢; omega)
    hf size subC bad hard.centerIn272 hard.centerLoad272.le
  have one := singleOffcenter272 hf (subZ.trans subC) (fun _ hs => (mem_filter.mp hs).2)
    (fun _ hs => bad _ (subZ hs)) hb off
  let hits := #((availablePairs272 N c F).filter (fun q => (q∩B).Nonempty))
  have single : (#Z:ℚ)≤(hits:ℚ)+#B*(432*((N.sqrt:ℚ)+1)) := by exact_mod_cast one
  have hit := pairsHitting272 (F:=F) (c:=c) (mem_powerset.mp (hf.1 hb))
  change (hits:ℚ)≤_ at hit
  have outside : (1000000:ℚ)*#(C \ Z)≤(N:ℚ)^2 := by exact_mod_cast err
  have balance : (#F:ℚ)≤#Z+#P+#Q+N+#(C \ Z) := by exact_mod_cast populationBalance272 (c:=c) hf
  have len := hard.outerLength272 B hb off
  have subB : #B≤ N := by simpa [Nat.card_Icc] using card_le_card (mem_powerset.mp (hf.1 hb))
  have bx := mul_le_mul_of_nonneg_right (show (#B:ℚ)≤ N by exact_mod_cast subB)
    (show (0:ℚ)≤432*(N.sqrt+1) by positivity)
  have root : 10^20≤ N.sqrt := Nat.le_sqrt'.mpr (by norm_num at hn ⊢; omega)
  have r := (Nat.mul_le_mul_right N.sqrt root).trans (by simpa [pow_two] using Nat.sqrt_le' N)
  have small := mul_le_mul_of_nonneg_right (show (10^20:ℚ)*N.sqrt≤ N by exact_mod_cast r) (Nat.cast_nonneg (α:=ℚ) N)
  have n : (10^20:ℚ)≤ N := by exact_mod_cast (show 10^20≤ N by omega)
  have linear := mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α:=ℚ) N)
  change _≤(N:ℚ)^2/2+#P+#Q+_
  rw [Nat.cast_sub (show 1≤#B by omega),Nat.cast_one]
  linarith only [balance,outside,hit,single,bx,small,linear,n,Nat.cast_nonneg (α:=ℚ) (#B)]

end OpenProofs.Lib.Erdos272DirectBudget

end

section

/- The hard-family hypotheses are invariant under reflection in the whole interval. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272MirrorSteps OpenProofs.Lib.Erdos272Reflection
open OpenProofs.Lib.Erdos272FamilyReflection OpenProofs.Lib.Erdos272ReflectedCenter
open OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Progressions

namespace OpenProofs.Lib.Erdos272HardReflect

theorem mirroredHard272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) : HardFamily272 N (N+1-c) (reflectFamily272 N F) := by
  classical
  let M := N+1
  let Q := outerAP272 F c
  have limit (S) (hs : S∈F) (x) (hx : x∈S) : x≤ M :=
    (mem_Icc.mp (mem_powerset.mp (hf.1 hs) hx)).2.trans (Nat.le_succ _)
  have outer := mirrorOuter272 hf hard.centerIn272
  have inj : Set.InjOn (mirrorSet272 M) (↑Q) := by
    intro S hs T ht eq
    simpa only [mirrorInvolution272 (limit S (mem_filter.mp hs).1),
      mirrorInvolution272 (limit T (mem_filter.mp ht).1)] using congrArg (mirrorSet272 M) eq
  have mQ : #(outerAP272 (reflectFamily272 N F) (M-c))=#Q := by rw [outer]; exact card_image_of_injOn inj
  have d (S) (hs : S∈Q) : stride272 (mirrorSet272 M S)=stride272 S := by
    obtain ⟨sf,off,ap⟩ := mem_filter.mp hs
    have len := hard.outerLength272 S sf off
    exact mirrorStride272 (by omega) ap (limit S sf)
  constructor
  · have lim := mem_Icc.mp hard.centerIn272
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rw [reflectedCenterCount272 hf hard.centerIn272]; exact hard.centerLoad272
  · change N^2<100*#(outerAP272 (reflectFamily272 N F) (M-c))
    rw [mQ]; exact hard.outerMass272
  · intro T ht off
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    have eq := (reflectedProps272 hf hard.centerIn272 hs).1
    rw [mirrorCard272 (limit S hs)]
    exact hard.outerLength272 S hs (fun h => off (eq.mpr h))
  · intro T ht
    rw [outer] at ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    rw [d S hs]
    exact hard.outerSteps272 S hs
  · obtain ⟨S,hs,step⟩ := hard.nonunitStep272
    exact ⟨mirrorSet272 M S,outer ▸ mem_image_of_mem _ hs,by rwa [d S hs]⟩

end OpenProofs.Lib.Erdos272HardReflect

end

section

/- The two no-interval branches with absent or opposite-parity step two. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Bands OpenProofs.Lib.Erdos272EvenFree
open OpenProofs.Lib.Erdos272ShortestBudget OpenProofs.Lib.Erdos272OffCount OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272ShiftedSurplus OpenProofs.Lib.Erdos272Modes
open OpenProofs.Lib.Erdos272PhysicalShift OpenProofs.Lib.Erdos272StepGeometry OpenProofs.Lib.Erdos272Population

namespace OpenProofs.Lib.Erdos272AbsentOne

theorem missingInterval272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (o : Bool)
    (start : ∀ S∈outerAP272 F c,firstStep272 o≤ stride272 S)
    (restrict : stepRestriction272 o 1 N c (centerNontriv272 F c)) : 2*#F≤ N^2 := by
  classical
  let Q := outerAP272 F c
  obtain ⟨A,ha,_⟩ := hard.nonunitStep272
  obtain ⟨B,hb,hmin⟩ := Q.exists_min_image (fun S => #S-1) ⟨A,ha⟩
  let k := #B-1
  let x : ℚ := k/N
  have n₀ : 0< N := by omega
  have n₁ : (0:ℚ)< N := by exact_mod_cast n₀
  have n₂ : (0:ℚ)<(N:ℚ)^2 := sq_pos_of_pos n₁
  have reach := hard.outerLength272 B (mem_filter.mp hb).1 (mem_filter.mp hb).2.1
  change 23*N<256*k at reach
  have bsize : 2≤#B := by dsimp [k] at reach; omega
  have d₂ : 2≤ stride272 B := (by cases o <;> decide : 2≤ firstStep272 o).trans (start B hb)
  have dist := (apFormat272 bsize (mem_filter.mp hb).2.2).2.2
  have nb : B.Nonempty := card_pos.mp (by omega)
  have endN := (mem_Icc.mp (mem_powerset.mp (hf.1 (mem_filter.mp hb).1) (endpointsIn272 nb).2)).2
  have kd := Nat.mul_le_mul_left k d₂
  change endPoint272 B=start272 B+k*stride272 B at dist
  have upper : 2*k≤ N := by omega
  have rlo : (23:ℚ)*N<256*k := by exact_mod_cast reach
  have rhi : (2:ℚ)*k≤ N := by exact_mod_cast upper
  have lo : 23/256≤ x := (le_div_iff₀ n₁).mpr (by linarith only [rlo])
  have hi : x≤1/2 := (div_le_iff₀ n₁).mpr (by linarith only [rhi])
  have step := offCaps272 hf hard size n₀ start hmin (by cases o <;> decide)
  have v := mul_le_mul_of_nonneg_right (bandLimit272 o lo hi) n₂.le
  have test : modeTest272 o 1 (commonWeight272 o) (commonWeight272 o) (commonWeight272 o) := by
    cases o <;> norm_num [modeTest272,commonWeight272,sideLower272,sideUpper272,crossUpper272,badRate272]
  have pay := shortestWeighted272 hn hf hard size hb test restrict
  have eq : (1-x)^2*(N:ℚ)^2=((N:ℚ)-k)^2 := by dsimp [x]; field_simp
  have one : (1000000:ℚ)≤ N := by exact_mod_cast (show 1000000≤ N by omega)
  have linear := mul_le_mul_of_nonneg_right one n₁.le
  change (#Q:ℚ)≤(∑ d∈Icc (firstStep272 o) 11,_) * (N:ℚ)^2+_ at step
  change (#F:ℚ)+commonWeight272 o*((N:ℚ)-k)^2/2≤(N:ℚ)^2/2+#Q+_ at pay
  have ev := congrArg (fun z : ℚ => commonWeight272 o*z) eq
  change (_+1/200)*(N:ℚ)^2≤ commonWeight272 o*(1-x)^2/2*(N:ℚ)^2 at v
  exact_mod_cast (show (2:ℚ)*#F≤(N:ℚ)^2 by
    dsimp only [x,k] at step v ev pay
    linarith only [pay,v,ev,step,linear,one])

theorem absentAC272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (noOne : ∀ S∈outerAP272 F c,stride272 S≠1)
    (cases : (∀ S∈outerAP272 F c,stride272 S≠2) ∨
      ∃ B∈outerAP272 F c,stride272 B=2 ∧ start272 B%2≠c%2) : 2*#F≤ N^2 := by
  classical
  rcases cases with none|⟨B,hb,d,opp⟩
  · apply missingInterval272 hn hf hard size false _ (regularUnshifted272 N c (centerNontriv272 F c))
    intro S hs
    have h := (mem_Icc.mp (hard.outerSteps272 S hs)).1
    change 3≤ stride272 S
    have a := noOne S hs; have b := none S hs; omega
  · have len := hard.outerLength272 B (mem_filter.mp hb).1 (mem_filter.mp hb).2.1
    apply missingInterval272 hn hf hard size true _ (evenFreeRestriction272 hf size hb (by omega) d opp)
    intro S hs
    have h := (mem_Icc.mp (hard.outerSteps272 S hs)).1
    change 2≤ stride272 S
    have a := noOne S hs; omega

end OpenProofs.Lib.Erdos272AbsentOne

end

section

/- Orienting every member at once, using only pairwise intersection. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272HardReflect OpenProofs.Lib.Erdos272Reflection
open OpenProofs.Lib.Erdos272FamilyReflection OpenProofs.Lib.Erdos272Family OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272StepGeometry OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Progressions
open OpenProofs.Lib.Erdos272Population

namespace OpenProofs.Lib.Erdos272Facing

def facesRight272 (c : Nat) (F : Finset (Finset Nat)) := ∀ S∈F,∃ x∈S,c≤ x

theorem orientFamily272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) :
    ∃ c' G,IsArithInterSet N G ∧ HardFamily272 N c' G ∧ #G=#F ∧ facesRight272 c' G := by
  classical
  by_cases already : facesRight272 c F
  · exact ⟨c,F,hf,hard,rfl,already⟩
  unfold facesRight272 at already
  push Not at already
  obtain ⟨T,ht,left⟩ := already
  obtain ⟨ok,num⟩ := reflectAdmissible272 hf
  refine ⟨N+1-c,reflectFamily272 N F,ok,mirroredHard272 hf hard,num,?_⟩
  intro U hu
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
  obtain ⟨x,_,xs,xt⟩ := meetsFamily272 hf size hs ht
  exact ⟨N+1-x,mem_image_of_mem _ xs,Nat.sub_le_sub_left (left x xt).le _⟩

theorem alignedRight272 {N c : Nat} {F : Finset (Finset Nat)} (hard : HardFamily272 N c F)
    (face : facesRight272 c F) {S : Finset Nat} (hs : S∈outerAP272 F c)
    (same : start272 S≡c [MOD stride272 S]) : c< start272 S := by
  classical
  obtain ⟨sf,off,ap⟩ := mem_filter.mp hs
  obtain ⟨x,hx,cx⟩ := face S sf
  have len := hard.outerLength272 S sf off
  have size : 2≤#S := by omega
  have hi := ((apPoint272 size ap).mp hx).2.1
  by_contra! lo
  exact off ((apPoint272 size ap).mpr ⟨lo,cx.trans hi,same⟩)

end OpenProofs.Lib.Erdos272Facing

end

section

/- Actual interval frames of a fixed off-center step aligned with the heavy point. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Frame OpenProofs.Lib.Erdos272Facing
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272StepGeometry
open OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272Family

namespace OpenProofs.Lib.Erdos272FrameFamily

def slice272 (Q : Finset (Finset Nat)) (d : Nat) := Q.filter fun S => stride272 S=d

theorem frameAtStep272 {N c d k : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (face : facesRight272 c F)
    (len : ∀ S∈outerAP272 F c,k≤#S-1) {A : Finset Nat} (ha : A∈slice272 (outerAP272 F c) d)
    (aligned : start272 A≡c [MOD d]) :
    let Q := slice272 (outerAP272 F c) d;
    let I := Q.image (fromCenter272 c d);
    I.card=Q.card ∧ ∃ X Y,Frame272 I ((N-c)/d) k X Y ∧ ∀ S∈Q,
      start272 S=c+(fromCenter272 c d S).1*d ∧ endPoint272 S=c+(fromCenter272 c d S).2*d ∧
      (fromCenter272 c d S).2=(fromCenter272 c d S).1+(#S-1) := by
  classical
  let Q := slice272 (outerAP272 F c) d
  let f := fromCenter272 c d
  let I := Q.image f
  have data (S) (hs : S∈Q) : S∈F ∧ 2≤#S ∧ progressionMember272 S ∧ stride272 S=d := by
    obtain ⟨h,eq⟩ := mem_filter.mp hs
    obtain ⟨sf,nc,ap⟩ := mem_filter.mp h
    have h := hard.outerLength272 S sf nc
    exact ⟨sf,by omega,ap,eq⟩
  have d₀ := data A ha
  have ix (S) (hs : S∈Q) :
      let p := fromCenter272 c d S;
      1≤ p.1 ∧ p.2≤(N-c)/d ∧ start272 S=c+p.1*d ∧ endPoint272 S=c+p.2*d ∧ p.2=p.1+(#S-1) := by
    obtain ⟨sf,sz,ap,sd⟩ := data S hs
    obtain ⟨x,_,xs,xa⟩ := meetsFamily272 hf size sf d₀.1
    have r := sameResidue272 sz d₀.2.1 ap d₀.2.2.1 (sd.trans d₀.2.2.2.symm) ⟨x,mem_inter.mpr ⟨xs,xa⟩⟩
    rw [sd] at r
    have sc := r.trans aligned
    have right := alignedRight272 hard face (mem_filter.mp hs).1 (by rwa [sd])
    have ne : S.Nonempty := ⟨x,xs⟩
    have upper := (mem_Icc.mp (mem_powerset.mp (hf.1 sf) (endpointsIn272 ne).2)).2
    exact centeredIndices272 sz ap sd right sc.symm upper
  have inj : Set.InjOn f (↑Q) := by
    intro S hs T ht he
    have a := congrArg Prod.fst he; have b := congrArg Prod.snd he
    obtain ⟨_,_,s₁,_,s₃⟩ := ix S hs
    obtain ⟨_,_,t₁,_,t₃⟩ := ix T ht
    have ss := data S hs; have tt := data T ht
    have first : start272 S=start272 T := by rw [s₁,t₁]; exact congrArg (fun v => c+v*d) a
    change (fromCenter272 c d S).1=(fromCenter272 c d T).1 at a
    change (fromCenter272 c d S).2=(fromCenter272 c d T).2 at b
    have num : #S=#T := by omega
    exact (apFormat272 ss.2.1 ss.2.2.1).2.1.trans (by
      rw [first,num,ss.2.2.2,←tt.2.2.2,←(apFormat272 tt.2.1 tt.2.2.1).2.1])
  have bounds (p) (hp : p∈I) : 1≤ p.1 ∧ p.1+k≤ p.2 ∧ p.2≤(N-c)/d := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
    obtain ⟨one,cap,_,_,num⟩ := ix S hs
    have l := len S (mem_filter.mp hs).1
    exact ⟨one,by change (fromCenter272 c d S).1+k≤(fromCenter272 c d S).2; omega,cap⟩
  have cross (p) (hp : p∈I) (q) (hq : q∈I) : p.1≤ q.2 := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hq
    have ss := data S hs; have tt := data T ht
    obtain ⟨x,_,xs,xt⟩ := meetsFamily272 hf size ss.1 tt.1
    have bound := ((apPoint272 ss.2.1 ss.2.2.1).mp xs).1.trans ((apPoint272 tt.2.1 tt.2.2.1).mp xt).2.1
    rw [(ix S hs).2.2.1,(ix T ht).2.2.2.1] at bound
    have pos := (apFormat272 ss.2.1 ss.2.2.1).1
    rw [ss.2.2.2] at pos
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left bound) pos
  obtain ⟨X,Y,frame⟩ := frameExists272 (show I.Nonempty from ⟨_,mem_image_of_mem f ha⟩) bounds cross
  exact ⟨card_image_of_injOn inj,X,Y,frame,fun S hs => (ix S hs).2.2⟩

end OpenProofs.Lib.Erdos272FrameFamily

end

section

/- Fixed-step counts for the actual centered and off-center progressions. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272Family OpenProofs.Lib.Erdos272StepGeometry
open OpenProofs.Lib.Erdos272ChainCap OpenProofs.Lib.Erdos272FixedCap OpenProofs.Lib.Erdos272Series
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272Population

namespace OpenProofs.Lib.Erdos272Census

noncomputable def allProg272 (F : Finset (Finset Nat)) (c : Nat) := centerNontriv272 F c ∪ outerAP272 F c

theorem censusSize272 (F : Finset (Finset Nat)) (c : Nat) :
    #(allProg272 F c)=#(centerNontriv272 F c)+#(outerAP272 F c) := by
  classical
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ p q => (mem_filter.mp q).2.1 (mem_filter.mp p).2.1

theorem censusSpec272 {N c : Nat} {F : Finset (Finset Nat)} (hard : HardFamily272 N c F)
    {S : Finset Nat} (hs : S∈allProg272 F c) : S∈F ∧ 2≤#S ∧ progressionMember272 S := by
  classical
  rcases mem_union.mp hs with p|q
  · obtain ⟨f,_,ap,b⟩ := mem_filter.mp p; exact ⟨f,b,ap⟩
  · obtain ⟨f,off,ap⟩ := mem_filter.mp q
    have x := hard.outerLength272 S f off; exact ⟨f,by omega,ap⟩

theorem memberStep272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) {S : Finset Nat} (hs : S∈allProg272 F c) :
    stride272 S∈Icc 1 N := by
  obtain ⟨f,b,ap⟩ := censusSpec272 hard hs
  obtain ⟨pos,_,span⟩ := apFormat272 b ap
  have ne : S.Nonempty := card_pos.mp (by omega)
  have e := (mem_Icc.mp (mem_powerset.mp (hf.1 f) (endpointsIn272 ne).2)).2
  have m := Nat.mul_le_mul_right (stride272 S) (show 1≤#S-1 by omega)
  simp only [one_mul] at m
  exact mem_Icc.mpr ⟨pos,by omega⟩

theorem fixedOn272 {N c d k a : Nat} {F C : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (hd : 0< d) (sub : C⊆allProg272 F c)
    (data : ∀ S∈C,stride272 S=d ∧ a≤ start272 S ∧ k≤#S-1) :
    (#C:ℚ)≤ chainCap272 k ((↑(N-a):ℚ)/d)+(↑(N-a):ℚ)/d+1 := by
  have spec (S) (h : S∈C) := censusSpec272 hard (sub h)
  apply fixedCap272 hd (fun _ h => (spec _ h).2.1) (fun _ h => (spec _ h).2.2)
  · intro S hs T ht
    obtain ⟨x,_,xs,xt⟩ := meetsFamily272 hf size (spec _ hs).1 (spec _ ht).1
    exact ⟨x,mem_inter.mpr ⟨xs,xt⟩⟩
  · intro S hs
    have ne : S.Nonempty := card_pos.mp (by have := (spec S hs).2.1; omega)
    exact ⟨(data S hs).1,(data S hs).2.1,(mem_Icc.mp (mem_powerset.mp (hf.1 (spec S hs).1)
      (endpointsIn272 ne).2)).2,(data S hs).2.2⟩

theorem zeroLength272 {v : ℚ} (h : 0≤ v) : chainCap272 0 v=v^2/4 := by
  unfold chainCap272
  by_cases e : v=0
  · subst v; norm_num
  · have p : 0< v := lt_of_le_of_ne h (Ne.symm e)
    simp [not_le.mpr p]

theorem unitCorrection272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (hn : 0< N) :
    (↑(#(allProg272 F c)):ℚ) ≤ #(slice272 (allProg272 F c) 1) +
      (17841899491456177/43353900793082880-1/4:ℚ)*N^2+2*N*((N.sqrt:ℚ)+1)+N := by
  classical
  let C := allProg272 F c
  let R := slice272 C
  let term (d : Nat) := ((N:ℚ)/d+2)^2/4
  have slice (d) (hd : d∈Icc 1 N) : (#(R d):ℚ)≤ term d := by
    have a := fixedOn272 (C:=R d) (k:=0) (a:=0) hf hard size (mem_Icc.mp hd).1 (filter_subset ..)
      (fun S h => ⟨(mem_filter.mp h).2,Nat.zero_le _,Nat.zero_le _⟩)
    simp only [Nat.sub_zero,Nat.cast_zero,zeroLength272 (show (0:ℚ)≤(N:ℚ)/d by positivity)] at a
    dsimp only [term]; linarith only [a]
  have total : #C=∑ d∈Icc 1 N,#(R d) := card_eq_sum_card_fiberwise (f:=stride272) fun _ hs => memberStep272 hf hard hs
  have tail := sum_le_sum (s:=(Icc 1 N).erase 1) (fun d hd => slice d (mem_of_mem_erase hd))
  have one : 1∈Icc 1 N := mem_Icc.mpr ⟨le_rfl,hn⟩
  have ec := sum_erase_add (Icc 1 N) (fun d => (#(R d):ℚ)) one
  have et := sum_erase_add (Icc 1 N) term one
  have series : (∑ d∈Icc 1 N,term d)≤(17841899491456177/43353900793082880:ℚ)*N^2+2*N*((N.sqrt:ℚ)+1)+N := by
    rw [←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    simpa [term,add_comm] using stepSum272 N
  have h₁ : (N:ℚ)^2/4≤ term 1 := by dsimp [term]; nlinarith only [Nat.cast_nonneg (α:=ℚ) N]
  change (#C:ℚ)≤#(R 1)+_+_+_
  rw [total,Nat.cast_sum]
  linarith only [series,ec,et,tail,h₁]

end OpenProofs.Lib.Erdos272Census

end

section

/- Bounds on the two populations when intervals are all centered and step two is aligned. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272Census OpenProofs.Lib.Erdos272Family OpenProofs.Lib.Erdos272ChainCap
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272CapAlgebra
open OpenProofs.Lib.Erdos272StarBounds OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272AlignedBands
open OpenProofs.Lib.Erdos272StepGeometry

namespace OpenProofs.Lib.Erdos272AlignedCounts

theorem allWithoutIntervals272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (hn : 0< N)
    (noOne : ∀ S∈outerAP272 F c,stride272 S≠1) :
    (↑(#(allProg272 F c)):ℚ)≤(c:ℚ)*((N:ℚ)-c)+(162/1000:ℚ)*N^2+2*N*((N.sqrt:ℚ)+1)+5*N+1 := by
  classical
  let C := slice272 (allProg272 F c) 1
  have spec (S) (h : S∈C) := censusSpec272 hard (mem_filter.mp h).1
  have cs (S) (h : S∈C) : c∈S := by
    rcases mem_union.mp (mem_filter.mp h).1 with p|q
    · exact (mem_filter.mp p).2.1
    · exact False.elim (noOne S q (mem_filter.mp h).2)
  have cnt := centeredCount272 (C:=C) (d:=1) (h:=0) (by decide) hard.centerIn272
    (fun S h => (spec S h).2.1) (fun S h => (spec S h).2.2) (by
      intro S h
      exact ⟨(mem_filter.mp h).2,cs S h,mem_powerset.mp (hf.1 (spec S h).1),
        by simpa only [Nat.add_zero] using ((apPoint272 (spec S h).2.1 (spec S h).2.2).mp (cs S h)).2.1⟩)
  have corr := unitCorrection272 hf hard size hn
  have cf := mem_Icc.mp hard.centerIn272
  simp only [Nat.sub_zero,Nat.cast_one,one_pow,div_one,Nat.cast_add,Nat.cast_sub cf.2,Nat.cast_sub cf.1] at cnt
  change _≤(#C:ℚ)+_+_+_ at corr
  have cN : (c:ℚ)≤ N := by exact_mod_cast cf.2
  linarith only [corr,cnt,cN,Nat.cast_nonneg (α:=ℚ) N,sq_nonneg (N:ℚ)]

theorem alignedOffCount272 {N c k : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (hn : 0< N)
    (noOne : ∀ S∈outerAP272 F c,stride272 S≠1) (right : ∀ S∈outerAP272 F c,stride272 S=2 → c≤ start272 S)
    (len : ∀ S∈outerAP272 F c,k≤#S-1) :
    (↑(#(outerAP272 F c)):ℚ)≤ offCost272 ((k:ℚ)/N) ((c:ℚ)/N)*(N:ℚ)^2+11*((N:ℚ)+1) := by
  classical
  let Q := outerAP272 F c
  let R := slice272 Q
  have n : (0:ℚ)< N := by exact_mod_cast hn
  have cn := (mem_Icc.mp hard.centerIn272).2
  have each (d a : Nat) (pos : 0< d) (aN : a≤ N) (right' : ∀ S∈R d,a≤ start272 S) :
      (#(R d):ℚ)≤ chainCap272 ((k:ℚ)/N) (((N:ℚ)-a)/N/d)*(N:ℚ)^2+((N:ℚ)+1) := by
    have cnt := fixedOn272 (C:=R d) hf hard size pos (fun S h => mem_union_right _ (mem_filter.mp h).1)
      (fun S h => ⟨(mem_filter.mp h).2,right' S h,len S (mem_filter.mp h).1⟩)
    rw [Nat.cast_sub aN] at cnt
    have eq := capScale272 ((k:ℚ)/N) (((N:ℚ)-a)/N/d) n
    rw [div_mul_cancel₀ _ n.ne',show (((N:ℚ)-a)/N/d)*(N:ℚ)=((N:ℚ)-a)/d by
      rw [div_right_comm,div_mul_cancel₀ _ n.ne']] at eq
    have low := div_le_self (show (0:ℚ)≤(N:ℚ)-a from sub_nonneg.mpr (by exact_mod_cast aN))
      (show (1:ℚ)≤ d by exact_mod_cast pos)
    linarith only [cnt,eq,low,Nat.cast_nonneg (α:=ℚ) a]
  have second := each 2 c (by decide) cn (fun S h => right S (mem_filter.mp h).1 (mem_filter.mp h).2)
  have other (d) (hd : d∈Icc (3:Nat) 11) : (#(R d):ℚ)≤ chainCap272 ((k:ℚ)/N) (1/(d:ℚ))*(N:ℚ)^2+((N:ℚ)+1) := by
    simpa only [Nat.cast_zero,sub_zero,div_self n.ne'] using each d 0 (by have := (mem_Icc.mp hd).1; omega)
      (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  have total : #Q=∑ d∈Icc (2:Nat) 11,#(R d) := card_eq_sum_card_fiberwise (f:=stride272) fun S hs => by
    have d := mem_Icc.mp (hard.outerSteps272 S hs); have no := noOne S hs
    exact mem_Icc.mpr ⟨by omega,d.2⟩
  have rest := sum_le_sum other
  simp only [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul] at rest
  rw [show #(Icc (3:Nat) 11)=9 by decide] at rest
  have sep : Icc (2:Nat) 11=insert 2 (Icc (3:Nat) 11) := by decide
  change (#Q:ℚ)≤_
  rw [total,sep,sum_insert (by decide),Nat.cast_add,Nat.cast_sum]
  rw [show ((N:ℚ)-c)/N=1-(c:ℚ)/N by rw [sub_div,div_self n.ne']] at second
  unfold offCost272
  linarith only [second,rest,n]

end OpenProofs.Lib.Erdos272AlignedCounts

end

section

/- Every remaining family with no off-center interval obeys the half-square bound. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272AlignedCounts OpenProofs.Lib.Erdos272AlignedBands
open OpenProofs.Lib.Erdos272Census OpenProofs.Lib.Erdos272DirectBudget OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272AbsentOne OpenProofs.Lib.Erdos272Facing OpenProofs.Lib.Erdos272ShortestBudget
open OpenProofs.Lib.Erdos272ShiftedSurplus OpenProofs.Lib.Erdos272Modes OpenProofs.Lib.Erdos272EvenFree
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272StepGeometry OpenProofs.Lib.Erdos272Progressions

namespace OpenProofs.Lib.Erdos272NoIntervals

theorem alignedAbsent272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (face : facesRight272 c F)
    (noOne : ∀ S∈outerAP272 F c,stride272 S≠1)
    (aligned : ∀ S∈outerAP272 F c,stride272 S=2 → start272 S%2=c%2) : 2*#F≤ N^2 := by
  classical
  let Q := outerAP272 F c
  obtain ⟨A,ha,_⟩ := hard.nonunitStep272
  obtain ⟨B,hb,hmin⟩ := Q.exists_min_image (fun S => #S-1) ⟨A,ha⟩
  let k := #B-1
  let v : ℚ := (k:ℚ)/N
  let t : ℚ := (c:ℚ)/N
  have nn : 0< N := by omega
  have n : (0:ℚ)< N := by exact_mod_cast nn
  have sq : (0:ℚ)≤(N:ℚ)^2 := sq_nonneg _
  have reach := hard.outerLength272 B (mem_filter.mp hb).1 (mem_filter.mp hb).2.1
  change 23*N<256*k at reach
  have cs := censusSpec272 hard (mem_union_right (centerNontriv272 F c) hb)
  have d₂ : 2≤ stride272 B := by have d := (mem_Icc.mp (hard.outerSteps272 B hb)).1; have x := noOne B hb; omega
  have term := (apFormat272 cs.2.1 cs.2.2).2.2
  have cap := (mem_Icc.mp (mem_powerset.mp (hf.1 cs.1) (endpointsIn272 (card_pos.mp (by omega : 0<#B))).2)).2
  have dist := Nat.mul_le_mul_left k d₂
  change endPoint272 B=start272 B+k*stride272 B at term
  have upper : (2:ℚ)*k≤ N := by exact_mod_cast (show 2*k≤ N by omega)
  have lower : (23:ℚ)*N≤256*k := by exact_mod_cast reach.le
  have v₀ : 23/256≤ v := (le_div_iff₀ n).mpr (by linarith only [lower])
  have v₁ : v≤1/2 := (div_le_iff₀ n).mpr (by linarith only [upper])
  have t₀ : 0≤ t := div_nonneg (Nat.cast_nonneg _) n.le
  have t₁ : t≤1 := (div_le_one n).mpr (by exact_mod_cast (mem_Icc.mp hard.centerIn272).2)
  have n₂ : (10^20:ℚ)≤ N := by exact_mod_cast (show 10^20≤ N by omega)
  have linear := mul_le_mul_of_nonneg_right n₂ n.le
  have root : 10^20≤ N.sqrt := Nat.le_sqrt'.mpr (by norm_num at hn ⊢; omega)
  have raw := (Nat.mul_le_mul_right N.sqrt root).trans (by simpa [pow_two] using Nat.sqrt_le' N)
  have small := mul_le_mul_of_nonneg_right (show (10^20:ℚ)*N.sqrt≤ N by exact_mod_cast raw) n.le
  have same : (1-v)^2*(N:ℚ)^2=((N:ℚ)-k)^2 := by dsimp [v]; field_simp
  have mid : t*(1-t)*(N:ℚ)^2=(c:ℚ)*((N:ℚ)-c) := by dsimp [t]; field_simp
  rcases alignedBands272 v₀ v₁ t₀ t₁ with w|z
  · have bound := alignedOffCount272 hf hard size nn noOne (fun S hs d => (alignedRight272 hard face hs
      (by rw [d]; exact aligned S hs d)).le) hmin
    have ws := mul_le_mul_of_nonneg_right w sq
    have test : modeTest272 false 1 (158/1000) (158/1000) (158/1000) := by
      norm_num [modeTest272,sideLower272,sideUpper272,badRate272,crossUpper272]
    have pay := shortestWeighted272 hn hf hard size hb test (regularUnshifted272 N c (centerNontriv272 F c))
    change (#Q:ℚ)≤ offCost272 v t*(N:ℚ)^2+_ at bound
    change (#F:ℚ)+158/1000*((N:ℚ)-(k:ℚ))^2/2≤(N:ℚ)^2/2+#Q+_ at pay
    exact_mod_cast (show (2:ℚ)*#F≤(N:ℚ)^2 by linarith only [ws,same,bound,pay,linear,n₂])
  · have bound := allWithoutIntervals272 hf hard size nn noOne
    have pay := directFamily272 hn hf hard size cs.1 (mem_filter.mp hb).2.1
    have ds := mul_le_mul_of_nonneg_right z sq
    rw [censusSize272,Nat.cast_add] at bound
    change (#F:ℚ)+((N:ℚ)-(k:ℚ))^2/2≤_ at pay
    exact_mod_cast (show (2:ℚ)*#F≤(N:ℚ)^2 by linarith only [pay,bound,ds,mid,same,linear,n₂,small])

theorem noIntervals272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (face : facesRight272 c F)
    (noOne : ∀ S∈outerAP272 F c,stride272 S≠1) : 2*#F≤ N^2 := by
  by_cases e : ∃ B∈outerAP272 F c,stride272 B=2 ∧ start272 B%2≠c%2
  · exact absentAC272 hn hf hard size noOne (Or.inr e)
  exact alignedAbsent272 hn hf hard size face noOne (fun S h d => by
    by_contra same
    exact e ⟨S,h,d,same⟩)

theorem remainingWithInterval272 {N : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F) :
    (#F:ℝ)≤(N:ℝ)^2/2+4000005000000*N ∨
      ∃ c G,IsArithInterSet N G ∧ HardFamily272 N c G ∧ #G=#F ∧ facesRight272 c G ∧
        ∃ S∈outerAP272 G c,stride272 S=1 := by
  rcases remainingFamily272 hn hf with h|⟨c,hard⟩
  · exact Or.inl h
  have small (a : 2*#F≤ N^2) : (#F:ℝ)≤(N:ℝ)^2/2+4000005000000*N := by
    have b : (2:ℝ)*#F≤(N:ℝ)^2 := by exact_mod_cast a
    linarith only [b,Nat.cast_nonneg (α:=ℝ) N]
  by_cases big : 2≤#F
  · obtain ⟨c',G,hg,hr,num,face⟩ := orientFamily272 hf hard big
    by_cases yes : ∃ S∈outerAP272 G c',stride272 S=1
    · exact Or.inr ⟨c',G,hg,hr,num,face,yes⟩
    push Not at yes
    have sol := noIntervals272 hn hg hr (num.symm ▸ big) face yes
    exact Or.inl (small (num ▸ sol))
  · have lim := Nat.pow_le_pow_left (show 2≤ N by omega) 2
    exact Or.inl (small (by omega))

end OpenProofs.Lib.Erdos272NoIntervals

end

section

/- Choosing the actual endpoint data and the correct case for each remaining family. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Census
open OpenProofs.Lib.Erdos272Facing OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Frame
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272StepGeometry
open OpenProofs.Lib.Erdos272Family

namespace OpenProofs.Lib.Erdos272Chart

structure Axis272 (Q : Finset (Finset Nat)) (N c d k X Y : Nat) : Prop where
  axisNum272 : #((slice272 Q d).image (fromCenter272 c d))=#(slice272 Q d)
  axisFrame272 : Frame272 ((slice272 Q d).image (fromCenter272 c d)) ((N-c)/d) k X Y
  axisPositions272 : ∀ S∈slice272 Q d,
    start272 S=c+(fromCenter272 c d S).1*d ∧ endPoint272 S=c+(fromCenter272 c d S).2*d ∧
      (fromCenter272 c d S).2=(fromCenter272 c d S).1+(#S-1)

theorem axisExists272 {N c d k : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (face : facesRight272 c F)
    (len : ∀ S∈outerAP272 F c,k≤#S-1) {A : Finset Nat} (ha : A∈slice272 (outerAP272 F c) d)
    (align : start272 A≡c [MOD d]) : ∃ X Y,Axis272 (outerAP272 F c) N c d k X Y := by
  obtain ⟨num,X,Y,frame,data⟩ := frameAtStep272 hf hard size face len ha align
  exact ⟨X,Y,num,frame,data⟩

theorem latestStart272 {Q N c d k X Y} (a : Axis272 Q N c d k X Y) :
    ∃ S∈slice272 Q d,start272 S=c+(X+1)*d := by
  obtain ⟨p,hp,h⟩ := a.axisFrame272.frameX272
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
  exact ⟨S,hs,by rw [(a.axisPositions272 S hs).1,h]⟩

theorem earliestEnd272 {Q N c d k X Y} (a : Axis272 Q N c d k X Y) :
    ∃ S∈slice272 Q d,endPoint272 S=c+((N-c)/d-Y)*d := by
  obtain ⟨p,hp,h⟩ := a.axisFrame272.frameY272
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
  exact ⟨S,hs,by rw [(a.axisPositions272 S hs).2.1,h]⟩

theorem axisReach272 {N c d k X Y : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Axis272 (outerAP272 F c) N c d k X Y)
    {T : Finset Nat} (ht : T∈centerNontriv272 F c) : c+X*d≤ endPoint272 T := by
  classical
  obtain ⟨S,hs,st⟩ := latestStart272 a
  have s := censusSpec272 hard (mem_union_right (centerNontriv272 F c) (mem_filter.mp hs).1)
  have t := censusSpec272 hard (mem_union_left (outerAP272 F c) ht)
  obtain ⟨x,_,xs,xt⟩ := meetsFamily272 hf size s.1 t.1
  have l := ((apPoint272 s.2.1 s.2.2).mp xs).1
  have r := ((apPoint272 t.2.1 t.2.2).mp xt).2.1
  rw [st,Nat.add_one_mul] at l
  omega

inductive StepTwoCase272 (Q : Finset (Finset Nat)) (N c k : Nat) : Nat → Nat → Nat → Prop where
  | opposite272 {B} (hb : B∈Q) (step : stride272 B=2) (opp : start272 B%2≠c%2) :
      StepTwoCase272 Q N c k 1 0 0
  | absent272 (no : ∀ B∈Q,stride272 B≠2) : StepTwoCase272 Q N c k 3 0 0
  | aligned272 {z w} (axis : Axis272 Q N c 2 k z w) : StepTwoCase272 Q N c k 5 z w

structure Chart272 (F : Finset (Finset Nat)) (N c br k X Y Z W : Nat) : Prop where
  chartLength272 : ∀ S∈outerAP272 F c,k≤#S-1
  chartShortest272 : ∃ B∈outerAP272 F c,#B-1=k
  chartOne272 : Axis272 (outerAP272 F c) N c 1 k X Y
  chartTwo272 : StepTwoCase272 (outerAP272 F c) N c k br Z W

theorem chartExists272 {N c : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (face : facesRight272 c F)
    (one : ∃ S∈outerAP272 F c,stride272 S=1) : ∃ br k X Y Z W, Chart272 F N c br k X Y Z W := by
  classical
  let Q := outerAP272 F c
  obtain ⟨A,ha,d₁⟩ := one
  obtain ⟨B,hb,short⟩ := Q.exists_min_image (fun T => #T-1) ⟨A,ha⟩
  obtain ⟨X,Y,axis⟩ := axisExists272 hf hard size face short (mem_filter.mpr ⟨ha,d₁⟩) (by simp only [Nat.ModEq,Nat.mod_one])
  by_cases two : ∃ D∈Q,stride272 D=2
  · obtain ⟨D,hd,d₂⟩ := two
    by_cases same : start272 D%2=c%2
    · obtain ⟨z,w,a⟩ := axisExists272 hf hard size face short (mem_filter.mpr ⟨hd,d₂⟩) same
      exact ⟨5,_,X,Y,z,w,short,⟨B,hb,rfl⟩,axis,.aligned272 a⟩
    · exact ⟨1,_,X,Y,0,0,short,⟨B,hb,rfl⟩,axis,.opposite272 hd d₂ same⟩
  · push Not at two
    exact ⟨3,_,X,Y,0,0,short,⟨B,hb,rfl⟩,axis,.absent272 two⟩

theorem chartReach272 {F N c br k X Y Z W} (hf : IsArithInterSet N F) (hard : HardFamily272 N c F)
    (size : 2≤#F) (h : Chart272 F N c br k X Y Z W) {S} (hs : S∈centerNontriv272 F c) :
    c+max X (2*Z)≤ endPoint272 S := by
  have x := axisReach272 hf hard size h.chartOne272 hs
  rw [Nat.mul_one] at x
  obtain ⟨_,_,_,two⟩ := h
  cases two with
  | opposite272 => simpa using x
  | absent272 => simpa using x
  | aligned272 a =>
    have z := axisReach272 hf hard size a hs
    rw [Nat.mul_comm] at z
    rw [←Nat.add_max_add_left]
    exact max_le x z

end OpenProofs.Lib.Erdos272Chart

end

section

/- Resolving the mixed family inequality into the three disjoint pair positions. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272MixedBudget OpenProofs.Lib.Erdos272PhysicalBudget
open OpenProofs.Lib.Erdos272PhysicalShift OpenProofs.Lib.Erdos272ShiftedSurplus OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272Occupied OpenProofs.Lib.Erdos272PairCoordinates OpenProofs.Lib.Erdos272WeightSum
open OpenProofs.Lib.Erdos272Population

namespace OpenProofs.Lib.Erdos272SideCosts

def pool272 (N c : Nat) := ((Icc 1 N).erase c).powersetCard 2

def position272 (c : Nat) (p : Nat×Nat) : Nat := if p.2< c then 0 else if c< p.1 then 1 else 2

def taggedSide272 (c : Nat) (q : Finset Nat) : Nat := position272 c (endpoints272 q)

noncomputable def killedSets272 (N c : Nat) (F : Finset (Finset Nat)) := by
  classical
  exact (pool272 N c).filter (fun q => ∃ D∈F,c∉D ∧ ¬(q∩D).Nonempty)

def missedSets272 (N c : Nat) (B : Finset Nat) :=
  (pool272 N c).filter (fun q => ¬(q∩B).Nonempty)

def bySide272 (V : Finset (Finset Nat)) (c i : Nat) := V.filter (fun q => taggedSide272 c q=i)

def weightSide272 (l r s : ℚ) (i : Nat) := if i=0 then l else if i=1 then r else s
def sideCost272 (tau w k j : ℚ) := min (tau/2) w*k+(min (1-tau/2) w-min (tau/2) w)*j

theorem weightSideEq272 (c : Nat) (l r s : ℚ) (q : Finset Nat) :
    1-pairWeight272 l r s c q=weightSide272 l r s (taggedSide272 c q) := by
  unfold pairWeight272 retainedWeight272 taggedSide272 weightSide272 position272 decodeOffsets272
  split_ifs <;> simp_all

theorem sideCostBounds272 {tau w : ℚ} (ht : 0≤ tau) (le : tau≤1) (hw : 0≤ w) :
    0≤ min (tau/2) w ∧ min (tau/2) w≤ min (1-tau/2) w ∧ min (1-tau/2) w≤ w := by
  exact ⟨le_min (by linarith) hw,min_le_min_right _ (by linarith),min_le_right ..⟩

theorem splitCharges272 {V K J : Finset (Finset Nat)} {c : Nat} {l r s tau : ℚ}
    (hK : K⊆V) (hJ : J⊆K) (l₀ : 0≤ l) (r₀ : 0≤ r) (s₀ : 0≤ s) :
    (∑ q∈V,min (1-pairWeight272 l r s c q) (charge272 tau K J q)) =
      ∑ i∈range 3,sideCost272 tau (weightSide272 l r s i) #(bySide272 K c i) #(bySide272 J c i) := by
  classical
  let tag := taggedSide272 c
  let cost (q : Finset Nat) := min (1-pairWeight272 l r s c q) (charge272 tau K J q)
  have side (q) (_ : q∈V) : tag q∈range 3 := by
    dsimp only [tag,taggedSide272,position272]; split_ifs <;> decide
  have cells (i) (_ : i∈range 3) : (∑ q∈V.filter (fun q => tag q=i),cost q)=
      sideCost272 tau (weightSide272 l r s i) #(bySide272 K c i) #(bySide272 J c i) := by
    let w := weightSide272 l r s i
    have wp : 0≤ w := by dsimp [w,weightSide272]; split_ifs <;> assumption
    let cell := V.filter (fun q => tag q=i)
    have eq (q) (hq : q∈cell) : cost q =
        (if q∈K then min (tau/2) w else 0)+(if q∈J then min (1-tau/2) w-min (tau/2) w else 0) := by
      have a : taggedSide272 c q=i := (mem_filter.mp hq).2
      dsimp only [cost]; rw [weightSideEq272,a]
      change min w (charge272 tau K J q)=_
      by_cases j : q∈J
      · simp only [charge272,if_pos j,if_pos (hJ j),show tau/2+(1-tau)=1-tau/2 by ring,min_comm w]
        ring
      by_cases k : q∈K
      · simp only [charge272,if_pos k,if_neg j,add_zero,min_comm]
      simp only [charge272,if_neg k,if_neg j,add_zero,min_eq_right wp]
    have total (T : Finset (Finset Nat)) (sub : T⊆V) (val : ℚ) :
        (∑ q∈cell,if q∈T then val else 0)=val*#(bySide272 T c i) := by
      rw [←sum_filter]
      have e : cell.filter (fun q => q∈T)=bySide272 T c i := by
        ext q
        simp only [cell,bySide272,mem_filter,tag]
        constructor
        · rintro ⟨⟨_,t⟩,m⟩; exact ⟨m,t⟩
        · rintro ⟨m,t⟩; exact ⟨⟨sub m,t⟩,m⟩
      simp [e,mul_comm]
    change (∑ q∈cell,cost q)=_
    rw [sum_congr rfl eq,sum_add_distrib,total K hK,total J (hJ.trans hK)]
    rfl
  change (∑ q∈V,cost q)=_
  exact (sum_fiberwise_of_maps_to side cost).symm.trans (sum_congr rfl cells)

theorem fullSideBudget272 {N c : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) {B : Finset Nat} (hb : B∈F) (off : c∉B)
    {tau beta l r s : ℚ} {o : Bool} (t₀ : 0≤ tau) (t₁ : tau≤1) (test : modeTest272 o beta l r s)
    (restrict : stepRestriction272 o beta N c (centerNontriv272 F c)) :
    (#F:ℚ)+(∑ i∈range 3,sideCost272 tau (weightSide272 l r s i)
      #(bySide272 (killedSets272 N c F) c i) #(bySide272 (missedSets272 N c B) c i)) ≤
      (N:ℚ)^2/2+#(outerAP272 F c)+(N:ℚ)^2/100000 := by
  classical
  let K := killedSets272 N c F
  let J := missedSets272 N c B
  have subK : K⊆pool272 N c := filter_subset ..
  have subJ : J⊆K := fun q h => mem_filter.mpr ⟨(mem_filter.mp h).1,B,hb,off,(mem_filter.mp h).2⟩
  have pay := fullShifted272 hn hf hard.centerIn272 size hard.centerLoad272.le
    (fun q (h : q∈K) => (mem_filter.mp h).2) hb off (fun q (h : q∈J) => (mem_filter.mp h).2) t₀ t₁ test restrict
  have e := splitCharges272 (c:=c) (tau:=tau) subK subJ test.2.2.1 test.2.2.2.2.1 test.2.2.2.2.2.2.1
  rw [←e]; exact pay

end OpenProofs.Lib.Erdos272SideCosts

end

section

/- The endpoint of the latest off-center progression forces the leaf's translated surplus. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272WeightSound
open OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272EvenFree OpenProofs.Lib.Erdos272StarShape
open OpenProofs.Lib.Erdos272PhysicalShift OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Census
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272StepGeometry OpenProofs.Lib.Erdos272Modes

namespace OpenProofs.Lib.Erdos272ChartShift

theorem shiftBound272 {s r v : ℚ} (s₀ : 0≤ s) (v₀ : 0≤ v) (sv : s≤ v) (vr : v≤ r) :
    (1-shiftFactor272 s r)*v≤ s := by
  unfold shiftFactor272
  by_cases rz : r=0
  · rw [if_pos rz]; simpa using s₀
  rw [if_neg rz]
  have rp : 0< r := lt_of_le_of_ne (v₀.trans vr) (Ne.symm rz)
  have sr : s/r≤1 := (div_le_one rp).mpr (sv.trans vr)
  rw [max_eq_right (sub_nonneg.mpr sr),sub_sub_cancel]
  have cmp := mul_le_mul_of_nonneg_left vr (div_nonneg s₀ rp.le)
  rwa [div_mul_cancel₀ _ rz] at cmp

theorem chartRestriction272 {N c br k X Y Z W : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (hn : 0< N) (a : Chart272 F N c br k X Y Z W)
    {s r : ℚ} (s₀ : 0≤ s) (sv : s≤(↑(max X (2*Z)):ℚ)/N) (vr : (↑(N-c):ℚ)/N≤ r) :
    stepRestriction272 (br/2==0) (shiftFactor272 s r) N c (centerNontriv272 F c) := by
  classical
  let H := max X (2*Z)
  have hn' : (0:ℚ)< N := by exact_mod_cast hn
  have xlim := a.chartOne272.axisFrame272.frameLeftLen272
  simp only [Nat.div_one] at xlim
  have hc := (mem_Icc.mp hard.centerIn272).2
  have lim : H≤ N-c := by
    obtain ⟨_,_,_,two⟩ := a
    cases two with
    | opposite272 => simp [H]; omega
    | absent272 => simp [H]; omega
    | aligned272 axis =>
      have l := axis.axisFrame272.frameLeftLen272
      exact max_le (by omega) (by omega)
  have gap := shiftBound272 s₀ (show 0≤(↑(N-c):ℚ)/N by positivity)
    (sv.trans (div_le_div_of_nonneg_right (by exact_mod_cast lim) hn'.le)) vr
  have q := mul_le_mul_of_nonneg_right gap hn'.le
  rw [mul_assoc,div_mul_cancel₀ _ hn'.ne'] at q
  have sH := (le_div_iff₀ hn').mp sv
  intro d i j hd bound hs
  have reach := chartReach272 hf hard size a hs
  have mem := (endpointsIn272 (show (shapeSet272 c ⟨d,i,j⟩).Nonempty from ⟨c,(mem_filter.mp hs).2.1⟩)).2
  obtain ⟨u,hu,he⟩ := mem_image.mp mem
  have ucap : u≤ i+j := Nat.lt_succ_iff.mp (mem_range.mp hu)
  have mul := Nat.mul_le_mul_right d ucap
  rw [Nat.add_mul] at mul
  change c-i*d+u*d=endPoint272 _ at he
  have cap : H≤ j*d := by change c+H≤_ at reach; omega
  refine ⟨?_,?_⟩
  · obtain ⟨_,_,_,two⟩ := a
    cases two with
    | opposite272 hb db op =>
      have sp := censusSpec272 hard (mem_union_right (centerNontriv272 F c) hb)
      exact (evenFreeRestriction272 hf size hb sp.2.1 db op d i j hd bound hs).1
    | absent272 => rfl
    | aligned272 => rfl
  · exact q.trans (sH.trans (by exact_mod_cast cap))

end OpenProofs.Lib.Erdos272ChartShift

end

section

/- The normalized coordinates of each actual family lie in its certificate domain. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Cover
open OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Census
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272StepGeometry

namespace OpenProofs.Lib.Erdos272ChartBox

noncomputable def coord272 (N m : Nat) : ℝ := (m:ℝ)/N*certUnit272

noncomputable def chartPoint272 (N c k X Y Z : Nat) : Point272 :=
  ⟨coord272 N k,coord272 N c,coord272 N X,coord272 N Y,coord272 N Z⟩

theorem coordNonneg272 (N m : Nat) : 0≤ coord272 N m := by unfold coord272; positivity

theorem coordAdd272 (N a b : Nat) : coord272 N (a+b)=coord272 N a+coord272 N b := by
  simp only [coord272,Nat.cast_add,add_div,add_mul]

theorem coordMul272 (N m a : Nat) : coord272 N (m*a)=(m:ℝ)*coord272 N a := by
  simp only [coord272,Nat.cast_mul]; ring

theorem coordCap272 {N a : Nat} (hn : 0< N) (h : a≤ N) : coord272 N a≤ certUnit272 := by
  have le : (a:ℝ)/N≤1 := (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast h)
  unfold coord272
  simpa only [one_mul] using mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) certUnit272)

theorem gridLength272 {N c br k X Y Z W : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (a : Chart272 F N c br k X Y Z W) :
    23*N<256*k ∧ 2*k≤ N ∧ (br=3 → 3*k≤ N) := by
  classical
  obtain ⟨B,hb,lb⟩ := a.chartShortest272
  have small := hard.outerLength272 B (mem_filter.mp hb).1 (mem_filter.mp hb).2.1
  rw [lb] at small
  obtain ⟨D,hd,d₂⟩ := hard.nonunitStep272
  have h := censusSpec272 hard (mem_union_right (centerNontriv272 F c) hd)
  have span := (apFormat272 h.2.1 h.2.2).2.2
  have endN := (mem_Icc.mp (mem_powerset.mp (hf.1 h.1) (endpointsIn272 (card_pos.mp (by have := h.2.1; omega))).2)).2
  have kD := (Nat.mul_le_mul_right (stride272 D) (a.chartLength272 D hd))
  have le (m : Nat) (hm : m≤ stride272 D) : m*k≤ N := by
    have im := Nat.mul_le_mul_left k hm
    rw [Nat.mul_comm m k]; omega
  refine ⟨small,le 2 d₂,?_⟩
  intro br₃
  obtain ⟨_,_,_,two⟩ := a
  subst br
  cases two with
  | absent272 no => exact le 3 (by have := no D hd; omega)

theorem chartInDomain272 {N c br k X Y Z W : Nat} {F : Finset (Finset Nat)} (hn : 0< N)
    (hf : IsArithInterSet N F) (hard : HardFamily272 N c F) (a : Chart272 F N c br k X Y Z W) :
    br<6 ∧ Feasible272 br (chartPoint272 N c k X Y Z) ∧ InBox272 (chartPoint272 N c k X Y Z) (rootBox272 br) := by
  have len := gridLength272 hf hard a
  have cn := (mem_Icc.mp hard.centerIn272).2
  have gap := a.chartOne272.axisFrame272.frameGap272
  have xl := a.chartOne272.axisFrame272.frameLeftLen272
  have yl := a.chartOne272.axisFrame272.frameRightLen272
  simp only [Nat.div_one] at gap xl yl
  have g := coordCap272 hn (show c+X+Y≤ N by omega)
  have l := coordCap272 hn (show k+c+X≤ N by omega)
  have r := coordCap272 hn (show k+c+Y≤ N by omega)
  simp only [coordAdd272] at g l r
  have tcap := coordCap272 hn cn
  have xcap := coordCap272 hn (show X≤ N by omega)
  have ycap := coordCap272 hn (show Y≤ N by omega)
  have D : (0:ℝ)< certUnit272 := by exact_mod_cast (show 0< certUnit272 by decide +kernel)
  have n : (0:ℝ)< N := by exact_mod_cast hn
  have cv (m : Nat) : coord272 N m*(N:ℝ)=(m:ℝ)*certUnit272 := by dsimp [coord272]; field_simp
  have ll : (↑(23*certUnit272/256):ℝ)≤ coord272 N k := by
    have bound : (23:ℝ)*N≤256*k := by exact_mod_cast len.1.le
    have w := mul_le_mul_of_nonneg_right bound D.le
    have fl : (↑(23*certUnit272/256):ℝ)≤(↑(23*certUnit272):ℝ)/256 := Nat.cast_div_le
    apply fl.trans
    apply (mul_le_mul_iff_left₀ n).mp
    push_cast; linarith only [w,cv k]
  have capHalf : coord272 N k≤↑(certUnit272/2) := by
    have eq : 2*(certUnit272/2)=certUnit272 := by decide +kernel
    have two : (2:ℝ)*(↑(certUnit272/2):ℝ)=certUnit272 := by exact_mod_cast eq
    have raw := coordCap272 hn len.2.1
    rw [coordMul272] at raw
    push_cast at raw; linarith only [raw,two]
  have capThird (h : br=3) : coord272 N k≤↑(43*certUnit272/128) := by
    have eq : 128*(43*certUnit272/128)=43*certUnit272 := by decide +kernel
    have num : (128:ℝ)*(↑(43*certUnit272/128):ℝ)=43*certUnit272 := by exact_mod_cast eq
    have raw := coordCap272 hn (len.2.2 h)
    rw [coordMul272] at raw
    push_cast at raw; linarith only [raw,num,D.le]
  have floorZero (m : Nat) : (↑(0:Nat):ℝ)≤ coord272 N m := by simpa only [Nat.cast_zero] using coordNonneg272 N m
  have initial (h : br=1 ∨ br=3) (z : Z=0) : InBox272 (chartPoint272 N c k X Y Z) (rootBox272 br) := by
    rcases h with b|b <;> subst br <;> subst Z
    · exact ⟨⟨ll,capHalf⟩,⟨floorZero c,tcap⟩,⟨floorZero X,xcap⟩,⟨floorZero Y,ycap⟩,floorZero _,by intro impossible; contradiction⟩
    · exact ⟨⟨ll,capThird rfl⟩,⟨floorZero c,tcap⟩,⟨floorZero X,xcap⟩,⟨floorZero Y,ycap⟩,floorZero _,by intro impossible; contradiction⟩
  obtain ⟨_,_,_,two⟩ := a
  cases two with
  | opposite272 =>
    exact ⟨by decide,⟨fun _ => ⟨g,l,r⟩,by intro impossible; contradiction⟩,initial (Or.inl rfl) rfl⟩
  | absent272 =>
    exact ⟨by decide,⟨fun _ => ⟨g,l,r⟩,by intro impossible; contradiction⟩,initial (Or.inr rfl) rfl⟩
  | aligned272 frame =>
    have base := frame.axisFrame272.frameLeftLen272
    have both := coordCap272 hn (show 2*k+c+2*Z≤ N by omega)
    simp only [coordAdd272,coordMul272,Nat.cast_ofNat] at both
    have divs : 2*(23*certUnit272/256)≤ certUnit272 := by decide +kernel
    have upper : coord272 N c≤(↑(certUnit272-2*(23*certUnit272/256)):ℝ) := by
      rw [Nat.cast_sub divs,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [ll,both,coordNonneg272 N Z]
    exact ⟨by decide,⟨fun _ => ⟨g,l,r⟩,fun _ => both⟩,
      ⟨⟨ll,capHalf⟩,⟨floorZero c,upper⟩,⟨floorZero X,xcap⟩,⟨floorZero Y,ycap⟩,floorZero _,by intro impossible; contradiction⟩⟩

end OpenProofs.Lib.Erdos272ChartBox

end

section

/- Transporting counted ordered pairs to actual killed pairs, with their side preserved. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Occupied OpenProofs.Lib.Erdos272SideCosts
open OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Frame
open OpenProofs.Lib.Erdos272IntervalPairs OpenProofs.Lib.Erdos272IntervalStats
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272StepGeometry

namespace OpenProofs.Lib.Erdos272EdgeSets

theorem edgeTransport272 {T : Finset (Nat×Nat)} {K : Finset (Finset Nat)} {c i : Nat}
    (ord : ∀ p∈T,p.1< p.2) (side : ∀ p∈T,position272 c p=i) (inK : ∀ p∈T,twoSet272 p∈K) :
    #T≤#(bySide272 K c i) := by
  classical
  have back (p) (hp : p∈T) : endpoints272 (twoSet272 p)=p := recoverEndpoints272 (ord p hp)
  have inj : Set.InjOn twoSet272 (↑T) := fun a ha b hb eq =>
    (back a ha).symm.trans ((congrArg endpoints272 eq).trans (back b hb))
  have inc : T.image twoSet272⊆bySide272 K c i := image_subset_iff.mpr fun p hp =>
    mem_filter.mpr ⟨inK p hp,by change position272 c (endpoints272 (twoSet272 p))=i; rw [back p hp,side p hp]⟩
  simpa only [card_image_of_injOn inj] using card_le_card inc

theorem pairPool272 {N c : Nat} {p : Nat×Nat} (xy : p.1< p.2)
    (lx : 1≤ p.1) (ry : p.2≤ N) (cx : p.1≠c) (cy : p.2≠c) : twoSet272 p∈pool272 N c := by
  apply mem_powersetCard.mpr
  refine ⟨insert_subset_iff.mpr ⟨mem_erase.mpr ⟨cx,mem_Icc.mpr ⟨lx,by omega⟩⟩,
    singleton_subset_iff.mpr (mem_erase.mpr ⟨cy,mem_Icc.mpr ⟨by omega,ry⟩⟩)⟩,?_⟩
  simp [twoSet272,xy.ne]

theorem missesPoints272 {p : Nat×Nat} {T : Finset Nat} (hx : p.1∉T) (hy : p.2∉T) :
    ¬((twoSet272 p)∩T).Nonempty := by
  rintro ⟨x,hx'⟩
  obtain ⟨e,h⟩ := mem_inter.mp hx'
  rcases mem_insert.mp e with eq|eq
  · exact hx (eq ▸ h)
  · exact hy (mem_singleton.mp eq ▸ h)

def atUnit272 (Q : Finset (Finset Nat)) := (slice272 Q 1).image (fun S => (start272 S,endPoint272 S))

theorem unitGeometry272 {Q : Finset (Finset Nat)} {N c k X Y : Nat} (cap : c≤ N)
    (a : Axis272 Q N c 1 k X Y) :
    #(atUnit272 Q)=#(slice272 Q 1) ∧
      (∀ t∈atUnit272 Q,c< t.1 ∧ t.1≤ c+1+X ∧ N-Y≤ t.2 ∧ t.2≤ N) ∧
      c+1+X≤ N-Y ∧ (∃ t∈atUnit272 Q,t.1=c+1+X) ∧ (∃ t∈atUnit272 Q,t.2=N-Y) := by
  classical
  let R := slice272 Q 1
  let f := fromCenter272 c 1
  let abs (p : Nat×Nat) := (c+p.1,c+p.2)
  have map (S) (h : S∈R) : (start272 S,endPoint272 S)=abs (f S) := by
    obtain ⟨s,t,_⟩ := a.axisPositions272 S h
    exact Prod.ext (by simpa [abs,f] using s) (by simpa [abs,f] using t)
  have same : atUnit272 Q=(R.image f).image abs := by
    change R.image _=_
    rw [image_image]; exact image_congr map
  have inj : Function.Injective abs := by
    intro p q e
    exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst e)) (Nat.add_left_cancel (congrArg Prod.snd e))
  have rows (p) (h : p∈R.image f) := a.axisFrame272.frameRows272 p h
  have gap := a.axisFrame272.frameGap272
  simp only [Nat.div_one] at gap
  rw [same,card_image_of_injective _ inj,a.axisNum272]
  refine ⟨rfl,?_,by omega,?_,?_⟩
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    have r := rows p hp
    simp only [Nat.div_one] at r
    change c< c+p.1 ∧ c+p.1≤ c+1+X ∧ N-Y≤ c+p.2 ∧ c+p.2≤ N
    omega
  · obtain ⟨p,hp,h⟩ := a.axisFrame272.frameX272
    exact ⟨abs p,mem_image_of_mem abs hp,by change c+p.1=c+1+X; omega⟩
  · obtain ⟨p,hp,h⟩ := a.axisFrame272.frameY272
    simp only [Nat.div_one] at h
    exact ⟨abs p,mem_image_of_mem abs hp,by change c+p.2=N-Y; omega⟩

theorem unitGap272 {Q : Finset (Finset Nat)} {N c k X Y : Nat} (cap : c≤ N) (a : Axis272 Q N c 1 k X Y) :
    (X:ℚ)^2/2+(Y:ℚ)^2/2+#(slice272 Q 1)≤#(gapEdges272 c N (atUnit272 Q))+3*((N:ℚ)+1) := by
  obtain ⟨num,rows,gap,top,bot⟩ := unitGeometry272 cap a
  have v := numericGap272 _ rows gap top bot (show X=c+1+X-(c+1) by omega)
    (show Y=N-(N-Y) by omega)
  rwa [num] at v

end OpenProofs.Lib.Erdos272EdgeSets

end

section

/- Bounds for the actual centered, off-center and combined populations at each step. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272Census
open OpenProofs.Lib.Erdos272Star OpenProofs.Lib.Erdos272StarBounds OpenProofs.Lib.Erdos272ShortStars
open OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272StepGeometry
open OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Facing OpenProofs.Lib.Erdos272Family
open OpenProofs.Lib.Erdos272ChainCap OpenProofs.Lib.Erdos272CapAlgebra OpenProofs.Lib.Erdos272EvenFree

namespace OpenProofs.Lib.Erdos272StepCaps

theorem sliceBalance272 (F : Finset (Finset Nat)) (c d : Nat) :
    #(slice272 (allProg272 F c) d)=#(slice272 (centerNontriv272 F c) d)+#(slice272 (outerAP272 F c) d) := by
  classical
  unfold slice272 allProg272
  rw [filter_union,card_union_of_disjoint]
  exact disjoint_left.mpr fun S h g => (mem_filter.mp (mem_filter.mp g).1).2.1 (mem_filter.mp (mem_filter.mp h).1).2.1

theorem chartShiftFits272 {F N c br k X Y Z W} (a : Chart272 F N c br k X Y Z W) :
    max X (2*Z)≤ N-c := by
  have one := a.chartOne272.axisFrame272.frameLeftLen272
  simp only [Nat.div_one] at one
  obtain ⟨_,_,_,two⟩ := a
  cases two with
  | opposite272 => simp; omega
  | absent272 => simp; omega
  | aligned272 axis =>
    have y := axis.axisFrame272.frameLeftLen272; exact max_le (by omega) (by omega)

theorem starStepCap272 {N c br k X Y Z W d : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) (hd : 0< d) :
    (↑(#(slice272 (centerNontriv272 F c) d)):ℚ)≤
      (c:ℚ)*(↑(N-c-max X (2*Z)):ℚ)/(d:ℚ)^2+3*(N:ℚ)/d+1 := by
  classical
  let H := max X (2*Z)
  let P := slice272 (centerNontriv272 F c) d
  have p (S) (hp : S∈P) := censusSpec272 hard (mem_union_left (outerAP272 F c) (mem_filter.mp hp).1)
  have count := centeredCount272 (C:=P) (h:=H) hd hard.centerIn272 (fun S h => (p S h).2.1) (fun S h => (p S h).2.2)
    (fun S h => ⟨(mem_filter.mp h).2,(mem_filter.mp (mem_filter.mp h).1).2.1,
      mem_powerset.mp (hf.1 (p S h).1),chartReach272 hf hard size a (mem_filter.mp h).1⟩)
  have cap : H≤ N-c := chartShiftFits272 a
  have cN := mem_Icc.mp hard.centerIn272
  rw [show N-c+1-H=N-c-H+1 by omega,Nat.cast_add,Nat.cast_one,Nat.cast_sub cN.1,Nat.cast_one] at count
  have d₁ : (1:ℚ)≤ d := by exact_mod_cast hd
  have dp : (0:ℚ)< d := by exact_mod_cast hd
  have num : ((c:ℚ)-1)*((↑(N-c-H):ℚ)+1)≤(c:ℚ)*(↑(N-c-H):ℚ)+N := by
    have h : (c:ℚ)≤ N := by exact_mod_cast cN.2
    linarith only [h,Nat.cast_nonneg (α:=ℚ) (N-c-H)]
  have le := div_le_div_of_nonneg_right num (sq_nonneg (d:ℚ))
  have dd := mul_le_mul_of_nonneg_left d₁ dp.le
  have small : (N:ℚ)/(d:ℚ)^2≤(N:ℚ)/d := div_le_div_of_nonneg_left (Nat.cast_nonneg _) dp (by simpa [pow_two] using dd)
  rw [add_div] at le
  change (#P:ℚ)≤(c:ℚ)*(↑(N-c-H):ℚ)/(d:ℚ)^2+3*(N:ℚ)/d+1
  rw [mul_div_assoc (2:ℚ)] at count
  rw [mul_div_assoc (3:ℚ)]
  linarith only [count,le,small]

theorem offStepCap272 {N c br k X Y Z W d lo : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) (hd : 0< d)
    (low : ∀ S∈slice272 (outerAP272 F c) d,lo≤ start272 S) :
    (↑(#(slice272 (outerAP272 F c) d)):ℚ)≤ chainCap272 k ((↑(N-lo):ℚ)/d)+(N:ℚ)/d+1 := by
  classical
  have cnt := fixedOn272 (C:=slice272 (outerAP272 F c) d) hf hard size hd
    (fun S h => mem_union_right _ (mem_filter.mp h).1)
    (fun S h => ⟨(mem_filter.mp h).2,low S h,a.chartLength272 S (mem_filter.mp h).1⟩)
  have smaller := div_le_div_of_nonneg_right (show (↑(N-lo):ℚ)≤ N by exact_mod_cast Nat.sub_le N lo)
    (Nat.cast_nonneg (α:=ℚ) d)
  linarith only [cnt,smaller]

theorem alignmentFromStar272 {N c d : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (face : facesRight272 c F)
    (has : (slice272 (centerNontriv272 F c) d).Nonempty) :
    ∀ S∈slice272 (outerAP272 F c) d,c≤ start272 S := by
  classical
  obtain ⟨P,hp⟩ := has
  have cp := (mem_filter.mp hp).1
  have pp := censusSpec272 hard (mem_union_left (outerAP272 F c) cp)
  intro S hs
  have sq := (mem_filter.mp hs).1
  have sp := censusSpec272 hard (mem_union_right (centerNontriv272 F c) sq)
  have sc := ((apPoint272 pp.2.1 pp.2.2).mp (mem_filter.mp cp).2.1).2.2
  obtain ⟨x,_,xs,xp⟩ := meetsFamily272 hf size sp.1 pp.1
  have eq := (mem_filter.mp hs).2.trans (mem_filter.mp hp).2.symm
  have res := sameResidue272 sp.2.1 pp.2.1 sp.2.2 pp.2.2 eq ⟨x,mem_inter.mpr ⟨xs,xp⟩⟩
  rw [←eq] at sc
  exact (alignedRight272 hard face sq (res.trans sc)).le

theorem jointStepCap272 {N c br k X Y Z W d : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) (hd : 0< d) :
    (↑(#(slice272 (allProg272 F c) d)):ℚ)≤ chainCap272 k ((N:ℚ)/d)+
      (max 0 ((k:ℚ)-(↑(max X (2*Z)):ℚ)/d))^2/2+(N:ℚ)/d+2*k+2 := by
  classical
  let C := slice272 (allProg272 F c) d
  let L := C.filter (fun S => k≤#S-1)
  let T := C.filter (fun S => ¬ k≤#S-1)
  have pop : #L+#T=#C := card_filter_add_card_filter_not _
  have subs (S) (h : S∈C) := (mem_filter.mp h).1
  have long := fixedOn272 (C:=L) (a:=0) hf hard size hd ((filter_subset ..).trans (filter_subset ..))
    (fun S h => ⟨(mem_filter.mp (mem_filter.mp h).1).2,Nat.zero_le _,(mem_filter.mp h).2⟩)
  have spec (S) (h : S∈T) := censusSpec272 hard (subs S (mem_filter.mp h).1)
  have star (S) (h : S∈T) : S∈centerNontriv272 F c := by
    rcases mem_union.mp (subs S (mem_filter.mp h).1) with inside|off
    · exact inside
    · exact False.elim ((mem_filter.mp h).2 (a.chartLength272 S off))
  have short := shortStarCount272 (C:=T) (h:=max X (2*Z)) (k:=k) hd (fun S h => (spec S h).2.1) (fun S h => (spec S h).2.2)
    (fun S h => ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp (star S h)).2.1,
      chartReach272 hf hard size a (star S h),le_of_not_ge (mem_filter.mp h).2⟩)
  have balance : (#L:ℚ)+#T=#C := by exact_mod_cast pop
  simp only [Nat.sub_zero] at long
  change (#C:ℚ)≤_
  linarith only [long,short,balance]

end OpenProofs.Lib.Erdos272StepCaps

end

section

/- Endpoint values in an accepted box, expressed on the unit scale. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272FracSound
open OpenProofs.Lib.Erdos272Values OpenProofs.Lib.Erdos272ChartBox OpenProofs.Lib.Erdos272Cover

namespace OpenProofs.Lib.Erdos272ParamValues

theorem conditionalRep272 {p q : Prop} [Decidable p] [Decidable q] {x y u v}
    (e : p↔q) (a : Represents272 x u) (b : Represents272 y v) :
    Represents272 (if p then x else y) (if q then u else v) := by
  by_cases h : p
  · simpa only [if_pos h,if_pos (e.mp h)] using a
  · simpa only [if_neg h,if_neg (fun k => h (e.mpr k))] using b

def boxUnit272 (a : Nat) : ℚ := (a:ℚ)/certUnit272

structure RationalBox272 where
  lenLoQ272 : ℚ
  lenHiQ272 : ℚ
  tLoQ272 : ℚ
  tHiQ272 : ℚ
  xLoQ272 : ℚ
  xHiQ272 : ℚ
  yLoQ272 : ℚ
  yHiQ272 : ℚ
  zLoQ272 : ℚ
  zHiQ272 : ℚ

structure BoxInterpretation272 (p : LeafParam272) (q : RationalBox272) : Prop where
  lenLoRep272 : Represents272 p.lenLo272 q.lenLoQ272
  lenHiRep272 : Represents272 p.lenHi272 q.lenHiQ272
  tLoRep272 : Represents272 p.tLo272 q.tLoQ272
  tHiRep272 : Represents272 p.tHi272 q.tHiQ272
  xLoRep272 : Represents272 p.xLo272 q.xLoQ272
  xHiRep272 : Represents272 p.xHi272 q.xHiQ272
  yLoRep272 : Represents272 p.yLo272 q.yLoQ272
  yHiRep272 : Represents272 p.yHi272 q.yHiQ272
  zLoRep272 : Represents272 p.zLo272 q.zLoQ272
  zHiRep272 : Represents272 p.zHi272 q.zHiQ272

def rationalBox272 (b : CertBox272) : RationalBox272 :=
  ⟨boxUnit272 b.len272.lowTick272,
   boxUnit272 b.len272.highTick272,
   boxUnit272 b.theta272.lowTick272,
   boxUnit272 b.theta272.highTick272,
   boxUnit272 b.xaxis272.lowTick272,
   boxUnit272 b.xaxis272.highTick272,
   boxUnit272 b.yaxis272.lowTick272,
   boxUnit272 b.yaxis272.highTick272,
   boxUnit272 b.zaxis272.lowTick272,
   boxUnit272 b.zaxis272.highTick272⟩

theorem tickRep272 (n : Nat) : Represents272 ⟨n,1⟩ (boxUnit272 n) := by
  exact ⟨Nat.zero_lt_one,by simp [value272,ticks272,boxUnit272]⟩

theorem interpretBox272 (b : CertBox272) : BoxInterpretation272 (boxParam272 b) (rationalBox272 b) :=
  ⟨tickRep272 _,tickRep272 _,tickRep272 _,tickRep272 _,tickRep272 _,tickRep272 _,tickRep272 _,tickRep272 _,tickRep272 _,tickRep272 _⟩

def normalized272 (n x : Nat) : ℚ := (x:ℚ)/n

theorem lowerTick272 {N m a : Nat} (h : (a:ℝ)≤ coord272 N m) : boxUnit272 a≤ normalized272 N m := by
  have z : (a:ℚ)≤(m:ℚ)/N*certUnit272 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_div,coord272] using h
  exact (div_le_iff₀ unitPos272).mpr z

theorem upperTick272 {N m a : Nat} (h : coord272 N m≤(a:ℝ)) : normalized272 N m≤ boxUnit272 a := by
  have z : (m:ℚ)/N*certUnit272≤ a := by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_div,coord272] using h
  exact (le_div_iff₀ unitPos272).mpr z

structure PhysicalBox272 (b : CertBox272) (N c k X Y Z : Nat) : Prop where
  lenLoPhysical272 : (rationalBox272 b).lenLoQ272≤ normalized272 N k
  lenHiPhysical272 : normalized272 N k≤(rationalBox272 b).lenHiQ272
  tLoPhysical272 : (rationalBox272 b).tLoQ272≤ normalized272 N c
  tHiPhysical272 : normalized272 N c≤(rationalBox272 b).tHiQ272
  xLoPhysical272 : (rationalBox272 b).xLoQ272≤ normalized272 N X
  xHiPhysical272 : normalized272 N X≤(rationalBox272 b).xHiQ272
  yLoPhysical272 : (rationalBox272 b).yLoQ272≤ normalized272 N Y
  yHiPhysical272 : normalized272 N Y≤(rationalBox272 b).yHiQ272
  zLoPhysical272 : (rationalBox272 b).zLoQ272≤ normalized272 N Z
  zHiPhysical272 : b.lifted272=true → normalized272 N Z≤(rationalBox272 b).zHiQ272

theorem physicalBox272 {b : CertBox272} {N c k X Y Z : Nat}
    (h : InBox272 (chartPoint272 N c k X Y Z) b) : PhysicalBox272 b N c k X Y Z :=
  ⟨lowerTick272 h.lIn272.1,upperTick272 h.lIn272.2,lowerTick272 h.tIn272.1,upperTick272 h.tIn272.2,
   lowerTick272 h.xIn272.1,upperTick272 h.xIn272.2,lowerTick272 h.yIn272.1,upperTick272 h.yIn272.2,
   lowerTick272 h.zLower272,fun l => upperTick272 (h.zUpper272 l)⟩

end OpenProofs.Lib.Erdos272ParamValues

end

section

/- The three pair counts missed by a single chosen right-hand member. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272EdgeSets OpenProofs.Lib.Erdos272SideCosts
open OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272StepGeometry
open OpenProofs.Lib.Erdos272Census

namespace OpenProofs.Lib.Erdos272Selected

theorem missedRectangle272 {N c : Nat} {B L R : Finset Nat} (left : ∀ u∈L,1≤ u ∧ u< c ∧ u∉B)
    (right : ∀ v∈R,c< v ∧ v≤ N ∧ v∉B) (cn : c≤ N) :
    (#L).choose 2≤#(bySide272 (missedSets272 N c B) c 0) ∧
    (#R).choose 2≤#(bySide272 (missedSets272 N c B) c 1) ∧
    #L*#R≤#(bySide272 (missedSets272 N c B) c 2) := by
  classical
  have both (U : Finset Nat) (i : Nat) (side : ∀ a∈U,∀ b∈U,a< b → position272 c (a,b)=i)
      (data : ∀ a∈U,1≤ a ∧ a≤ N ∧ a≠c ∧ a∉B) :
      (#U).choose 2≤#(bySide272 (missedSets272 N c B) c i) := by
    let T := (U×ˢU).filter (fun p => p.1< p.2)
    have raw (p) (h : p∈T) := mem_filter.mp h
    have v := edgeTransport272 (T:=T) (c:=c) (i:=i) (fun p h => (raw p h).2) (fun p h => by
      obtain ⟨e,l⟩ := raw p h
      exact side _ (mem_product.mp e).1 _ (mem_product.mp e).2 l) (K:=missedSets272 N c B) (by
      intro p hp
      obtain ⟨e,l⟩ := raw p hp
      have a := data _ (mem_product.mp e).1; have b := data _ (mem_product.mp e).2
      exact mem_filter.mpr ⟨pairPool272 l a.1 b.2.1 a.2.2.1 b.2.2.1,missesPoints272 a.2.2.2 b.2.2.2⟩)
    simpa only [T,card_product_filter_lt] using v
  refine ⟨both L 0 (fun u _ v hv _ => if_pos (left v hv).2.1) (fun u hu => ?_),
    both R 1 (fun u hu v hv _ => ?_) (fun u hu => ?_),?_⟩
  · obtain ⟨a,b,d⟩ := left u hu; exact ⟨a,b.le.trans cn,b.ne,d⟩
  · simp [position272,not_lt.mpr (right v hv).1.le,(right u hu).1]
  · obtain ⟨a,b,d⟩ := right u hu; exact ⟨by omega,b,a.ne',d⟩
  · have raw (p) (h : p∈L×ˢR) := mem_product.mp h
    have cap := edgeTransport272 (T:=L×ˢR) (c:=c) (i:=2) (fun p h =>
      ((left _ (raw p h).1).2.1).trans ((right _ (raw p h).2).1)) (fun p h => by
      simp [position272,not_lt.mpr (right _ (raw p h).2).1.le,not_lt.mpr (left _ (raw p h).1).2.1.le])
      (K:=missedSets272 N c B) (by
        intro p h
        have a := left _ (raw p h).1; have b := right _ (raw p h).2
        exact mem_filter.mpr ⟨pairPool272 (a.2.1.trans b.1) a.1 b.2.1 a.2.1.ne b.1.ne',missesPoints272 a.2.2 b.2.2⟩)
    simpa only [card_product] using cap

theorem actualMisses272 {N c : Nat} {B : Finset Nat} (inside : B⊆Icc (c+1) N) (hc : c∈Icc 1 N) :
    let m := N-c-#B
    (c-1).choose 2≤#(bySide272 (missedSets272 N c B) c 0) ∧
    m.choose 2≤#(bySide272 (missedSets272 N c B) c 1) ∧
    (c-1)*m≤#(bySide272 (missedSets272 N c B) c 2) := by
  have p := mem_Icc.mp hc
  have h := missedRectangle272 (N:=N) (L:=Icc 1 (c-1)) (R:=Icc (c+1) N \ B) (c:=c) (B:=B) (by
    intro u hu
    have x := mem_Icc.mp hu
    refine ⟨x.1,by omega,fun b => ?_⟩
    have := (mem_Icc.mp (inside b)).1; omega) (by
    intro u hu; obtain ⟨lo,no⟩ := mem_sdiff.mp hu
    exact ⟨(mem_Icc.mp lo).1,(mem_Icc.mp lo).2,no⟩) p.2
  simpa [card_sdiff_of_subset inside,Nat.card_Icc] using h

theorem intervalSelected272 {N c k X Y : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (axis : Axis272 (outerAP272 F c) N c 1 k X Y) :
    ∃ B∈outerAP272 F c,B⊆Icc (c+1) N ∧ max X Y≤ N-c-#B := by
  classical
  let Q := outerAP272 F c
  have data (B) (h : B∈slice272 Q 1) : B⊆Icc (c+1) N ∧ #B+start272 B=endPoint272 B+1 := by
    have sp := censusSpec272 hard (mem_union_right (centerNontriv272 F c) (mem_filter.mp h).1)
    have row := axis.axisFrame272.frameRows272 _ (mem_image_of_mem _ h)
    obtain ⟨st,en,steps⟩ := axis.axisPositions272 B h
    have endN := (mem_Icc.mp (mem_powerset.mp (hf.1 sp.1)
      (endpointsIn272 (card_pos.mp (by have := sp.2.1; omega))).2)).2
    simp only [Nat.mul_one] at st en
    refine ⟨fun x hx => ?_,by have := sp.2.1; omega⟩
    have bb := (apPoint272 sp.2.1 sp.2.2).mp hx
    exact mem_Icc.mpr ⟨by omega,bb.2.1.trans endN⟩
  by_cases xy : Y≤ X
  · obtain ⟨B,hb,edge⟩ := latestStart272 axis
    have h := data B hb; have cc := (mem_Icc.mp hard.centerIn272).2
    have lim := (mem_Icc.mp (h.1 (endpointsIn272 (card_pos.mp (by
      have := hard.outerLength272 B (mem_filter.mp (mem_filter.mp hb).1).1 (mem_filter.mp (mem_filter.mp hb).1).2.1; omega))).2)).2
    simp only [Nat.mul_one] at edge
    exact ⟨B,(mem_filter.mp hb).1,h.1,by rw [max_eq_left xy]; omega⟩
  · obtain ⟨B,hb,edge⟩ := earliestEnd272 axis
    have h := data B hb
    have row := axis.axisFrame272.frameLeftLen272
    have y := axis.axisFrame272.frameRightLen272
    have cc := (mem_Icc.mp hard.centerIn272).2
    have start := axis.axisPositions272 B hb
    have lo := axis.axisFrame272.frameRows272 _ (mem_image_of_mem _ hb)
    simp only [Nat.div_one,Nat.mul_one] at edge row y start
    exact ⟨B,(mem_filter.mp hb).1,h.1,by rw [max_eq_right (le_of_not_ge xy)]; omega⟩

theorem stepTwoSelected272 {N c k Z W : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (axis : Axis272 (outerAP272 F c) N c 2 k Z W) :
    ∃ B∈outerAP272 F c,B⊆Icc (c+1) N ∧ (↑(N-c):ℚ)/2+Z≤(↑(N-c-#B):ℚ)+1 := by
  classical
  obtain ⟨B,hb,edge⟩ := latestStart272 axis
  have gb := (mem_filter.mp hb).1
  have sp := censusSpec272 hard (mem_union_right (centerNontriv272 F c) gb)
  have st := (apFormat272 sp.2.1 sp.2.2).2.2
  rw [(mem_filter.mp hb).2,edge] at st
  have bb := sp.2.1
  have en := (mem_Icc.mp (mem_powerset.mp (hf.1 sp.1) (endpointsIn272 (card_pos.mp (by omega))).2)).2
  have lin : N-c+2*Z≤2*(N-c-#B)+2 := by omega
  have rl : (↑(N-c):ℚ)+2*Z≤2*(↑(N-c-#B):ℚ)+2 := by exact_mod_cast lin
  refine ⟨B,gb,fun x hx => ?_,by linarith only [rl]⟩
  have lo := ((apPoint272 sp.2.1 sp.2.2).mp hx).1
  exact mem_Icc.mpr ⟨by omega,(mem_Icc.mp (mem_powerset.mp (hf.1 sp.1) hx)).2⟩

end OpenProofs.Lib.Erdos272Selected

end

section

/- A lower bound on killed right pairs for actual progressions and intervals. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272EdgeSets OpenProofs.Lib.Erdos272SideCosts
open OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272StepGeometry
open OpenProofs.Lib.Erdos272Census OpenProofs.Lib.Erdos272IntervalPairs OpenProofs.Lib.Erdos272KilledPlane

namespace OpenProofs.Lib.Erdos272RightCharge

theorem rightCharge272 {N c k X Y : Nat} {F : Finset (Finset Nat)} (hard : HardFamily272 N c F)
    (axis : Axis272 (outerAP272 F c) N c 1 k X Y) {B : Finset Nat} (hb : B∈outerAP272 F c)
    {d : Nat} (step : stride272 B=d) (hd : 0< d) {b : ℚ} (b₀ : 0≤ b)
    (bw : b≤(1-1/(d:ℚ))^2) :
    (1-b)*((X:ℚ)^2/2+(Y:ℚ)^2/2+#(slice272 (outerAP272 F c) 1))+b*(↑(N-c):ℚ)^2/2 ≤
      #(bySide272 (killedSets272 N c F) c 1)+6*((N:ℚ)+1) := by
  classical
  let Q := outerAP272 F c
  let I := atUnit272 Q
  let A := orderedPairs272 (c+1) N
  let G := gapEdges272 c N I
  let rem := N-c
  let r := start272 B%d
  let w : ℚ := (1-1/(d:ℚ))^2
  have sp (S) (h : S∈Q) := censusSpec272 hard (mem_union_right (centerNontriv272 F c) h)
  have subsetG : G⊆A := fun p h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have subsetK : rrKilled272 c N d r I ⊆ A := by
    intro p hp
    rcases mem_union.mp hp with e|e
    · exact subsetG e
    · exact (mem_filter.mp e).1
  have key := edgeTransport272 (T:=rrKilled272 c N d r I) (K:=killedSets272 N c F) (c:=c) (i:=1)
    (fun p h => (mem_filter.mp (subsetK h)).2) (fun p h => by
      have sides := mem_product.mp (mem_filter.mp (subsetK h)).1
      have lo := (mem_Icc.mp sides.1).1
      have hi := (mem_Icc.mp sides.2).1
      simp [position272,show ¬p.2< c by omega,show c< p.1 by omega]) (by
      intro p hp
      obtain ⟨ab,ord⟩ := mem_filter.mp (subsetK hp)
      obtain ⟨l,r'⟩ := mem_product.mp ab
      have x := mem_Icc.mp l; have y := mem_Icc.mp r'
      apply mem_filter.mpr
      refine ⟨pairPool272 ord (by omega) y.2 (by omega) (by omega),?_⟩
      rcases mem_union.mp hp with gap|res
      · obtain ⟨_,_,t,ht,xm,ym⟩ := mem_filter.mp gap
        obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
        have h := (mem_filter.mp hs).1
        have s := sp S h
        have no {z : Nat} (v : z< start272 S ∨ endPoint272 S< z) : z∉S := by
          intro hz; have b := (apPoint272 s.2.1 s.2.2).mp hz
          rcases v with v|v <;> omega
        exact ⟨S,s.1,(mem_filter.mp h).2.1,missesPoints272 (no xm) (no ym)⟩
      · obtain ⟨_,xr,yr⟩ := mem_filter.mp res
        have no (v : Nat) (miss : v%d≠r) : v∉B := by
          intro hv
          have rel := ((apPoint272 (sp B hb).2.1 (sp B hb).2.2).mp hv).2.2
          rw [step] at rel
          exact miss rel.symm
        exact ⟨B,(sp B hb).1,(mem_filter.mp hb).2.1,missesPoints272 (no _ xr) (no _ yr)⟩)
  have cN := (mem_Icc.mp hard.centerIn272).2
  have gap := unitGap272 cN axis
  change _≤(#G:ℚ)+_ at gap
  have frac : 0≤1-1/(d:ℚ) := by
    have t : (1:ℚ)≤ d := by exact_mod_cast hd
    have v := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) t
    linarith only [v]
  have w₁ : w≤1 := by
    have s := pow_le_pow_left₀ frac (show 1-1/(d:ℚ)≤1 from sub_le_self _ (by positivity)) 2
    simpa [w] using s
  have gain := mul_nonneg (sub_nonneg.mpr bw) (sub_nonneg.mpr (show (#G:ℚ)≤#A by exact_mod_cast card_le_card subsetG))
  have normal := rightResidue272 (c:=c) (N:=N) (r:=r) I hd
  change (1-w)*#G+w*#A≤_ at normal
  have phys : (#(rrKilled272 c N d r I):ℚ)≤#(bySide272 (killedSets272 N c F) c 1) := by exact_mod_cast key
  have cnt : #A=rem.choose 2 := by simp [A,rem,orderedPairs272,card_product_filter_lt,Nat.card_Icc]
  have ac : (#A:ℚ)=(rem:ℚ)*((rem:ℚ)-1)/2 := by rw [cnt,Nat.cast_choose_two]
  have bgap := mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr (bw.trans w₁))
  have br := mul_le_mul_of_nonneg_right (bw.trans w₁) (Nat.cast_nonneg (α:=ℚ) rem)
  have n : (rem:ℚ)≤ N := by exact_mod_cast Nat.sub_le N c
  have err := mul_nonneg b₀ (show (0:ℚ)≤ N+1 by positivity)
  change (1-b)*_+b*(rem:ℚ)^2/2≤_
  have acb := congrArg (fun z : ℚ => b*z) ac
  nlinarith only [bgap,normal,phys,gain,br,n,err,acb,Nat.cast_nonneg (α:=ℚ) N]

end OpenProofs.Lib.Erdos272RightCharge

end

section

/- Killed crossing pairs outside and inside the common interval. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272EdgeSets OpenProofs.Lib.Erdos272SideCosts
open OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272StepGeometry
open OpenProofs.Lib.Erdos272Census OpenProofs.Lib.Erdos272ResidueRows

namespace OpenProofs.Lib.Erdos272CrossCharge

theorem thinMisses272 {a e d : Nat} {B : Finset Nat} (hd : 0< d) (big : 2≤#B)
    (ap : OpenProofs.Lib.Erdos272Star.progressionMember272 B) (step : stride272 B=d) :
    (1-1/(d:ℚ))*#(Icc a e) ≤ (#((Icc a e).filter (fun x => x∉B)):ℚ)+1 := by
  let I := Icc a e
  have thin := thinLine272 (r:=start272 B%d) hd I (fun x hx z hz y xy yz =>
    mem_Icc.mpr ⟨(mem_Icc.mp hx).1.trans xy,yz.trans (mem_Icc.mp hz).2⟩)
  have sub : I.filter (fun x => x%d≠start272 B%d)⊆I.filter (fun x => x∉B) := by
    intro x hx; obtain ⟨lo,no⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨lo,fun xb => ?_⟩
    have r := ((apPoint272 big ap).mp xb).2.2
    rw [step] at r
    exact no r.symm
  have h : (#(I.filter (fun x => x%d≠start272 B%d)):ℚ)≤#(I.filter (fun x => x∉B)) := by exact_mod_cast card_le_card sub
  exact thin.trans (add_le_add_left h 1)

theorem crossCharge272 {N c k X Y : Nat} {F : Finset (Finset Nat)} (hard : HardFamily272 N c F)
    (axis : Axis272 (outerAP272 F c) N c 1 k X Y) {B : Finset Nat} (hb : B∈outerAP272 F c)
    {d : Nat} (step : stride272 B=d) (hd : 0< d) (p b : ℚ) (p₀ : 0≤ p) (p₁ : p≤1)
    (bp : b≤ p*(1-1/(d:ℚ)))
    (lp : p*#(Icc 1 (c-1))≤(#((Icc 1 (c-1)).filter (fun x => x∉B)):ℚ)+1) :
    (c:ℚ)*(b*(↑(N-c):ℚ)+(1-b)*(↑(X+Y):ℚ))≤
      #(bySide272 (killedSets272 N c F) c 2)+4*((N:ℚ)+1) := by
  classical
  let L := Icc 1 (c-1)
  let H := Icc (c+1) N
  let M := Icc (c+1+X) (N-Y)
  let O := H \ M
  let A := L.filter (fun x => x∉B)
  let D := M.filter (fun x => x∉B)
  let T := (L×ˢO)∪(A×ˢD)
  let Q := outerAP272 F c
  have cn := mem_Icc.mp hard.centerIn272
  have gap := axis.axisFrame272.frameGap272
  simp only [Nat.div_one] at gap
  have inc : M⊆H := fun x hx => by obtain ⟨l,r⟩ := mem_Icc.mp hx; exact mem_Icc.mpr ⟨by omega,by omega⟩
  have data (u) (h : u∈T) : u.1∈L ∧ u.2∈H := by
    rcases mem_union.mp h with h|h
    · obtain ⟨x,y⟩ := mem_product.mp h; exact ⟨x,(mem_sdiff.mp y).1⟩
    · obtain ⟨x,y⟩ := mem_product.mp h; exact ⟨(mem_filter.mp x).1,inc (mem_filter.mp y).1⟩
  have div : Disjoint (L×ˢO) (A×ˢD) := disjoint_left.mpr fun u h₁ h₂ =>
    (mem_sdiff.mp (mem_product.mp h₁).2).2 (mem_filter.mp (mem_product.mp h₂).2).1
  have sp (S) (hs : S∈Q) := censusSpec272 hard (mem_union_right (centerNontriv272 F c) hs)
  have no {S : Finset Nat} (h : S∈Q) {v} (bound : v< start272 S ∨ endPoint272 S< v) : v∉S := by
    intro hv; have e := (apPoint272 (sp S h).2.1 (sp S h).2.2).mp hv
    rcases bound with b|b <;> omega
  have sides (u) (h : u∈T) : 1≤ u.1 ∧ u.1< c ∧ c< u.2 ∧ u.2≤ N := by
    obtain ⟨x,y⟩ := data u h
    have a := mem_Icc.mp x; have b := mem_Icc.mp y
    exact ⟨a.1,by omega,b.1,b.2⟩
  have relation := edgeTransport272 (T:=T) (K:=killedSets272 N c F) (c:=c) (i:=2)
    (fun u h => (sides u h).2.1.trans (sides u h).2.2.1) (fun u h => by
      have e := sides u h; simp [position272,not_lt.mpr e.2.2.1.le,not_lt.mpr e.2.1.le]) (by
      intro u hu
      obtain ⟨one,xc,cy,yn⟩ := sides u hu
      refine mem_filter.mpr ⟨pairPool272 (xc.trans cy) one yn xc.ne cy.ne',?_⟩
      rcases mem_union.mp hu with h|h
      · have out := (mem_sdiff.mp (mem_product.mp h).2).2
        by_cases early : u.2< c+1+X
        · obtain ⟨S,hs,hx⟩ := latestStart272 axis
          simp only [Nat.mul_one] at hx
          have m := (mem_filter.mp hs).1
          exact ⟨S,(sp S m).1,(mem_filter.mp m).2.1,missesPoints272 (no m (Or.inl (by omega))) (no m (Or.inl (by omega)))⟩
        · have late : N-Y< u.2 := by by_contra! cap; exact out (mem_Icc.mpr ⟨le_of_not_gt early,cap⟩)
          obtain ⟨S,hs,hy⟩ := earliestEnd272 axis
          have row := axis.axisFrame272.frameRows272 _ (mem_image_of_mem _ hs)
          have st := (axis.axisPositions272 S hs).1
          simp only [Nat.div_one,Nat.mul_one] at hy st
          have m := (mem_filter.mp hs).1
          exact ⟨S,(sp S m).1,(mem_filter.mp m).2.1,missesPoints272 (no m (Or.inl (by omega))) (no m (Or.inr (by omega)))⟩
      · obtain ⟨a,b⟩ := mem_product.mp h
        exact ⟨B,(sp B hb).1,(mem_filter.mp hb).2.1,missesPoints272 (mem_filter.mp a).2 (mem_filter.mp b).2⟩)
  have rp := thinMisses272 (a:=c+1+X) (e:=N-Y) hd (sp B hb).2.1 (sp B hb).2.2 step
  let g : ℚ := 1-1/(d:ℚ)
  have g₀ : 0≤ g := by
    have e := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) (show (1:ℚ)≤ d by exact_mod_cast hd)
    dsimp [g]; linarith only [e]
  have g₁ : g≤1 := sub_le_self _ (by positivity)
  change p*#L≤(#A:ℚ)+1 at lp
  change g*#M≤(#D:ℚ)+1 at rp
  have prod := mul_le_mul lp rp (mul_nonneg g₀ (Nat.cast_nonneg _)) (by positivity)
  have cmp := mul_le_mul_of_nonneg_right bp (show (0:ℚ)≤(#L:ℚ)*#M by positivity)
  have al : (#A:ℚ)≤ N := by exact_mod_cast (show #A≤ N by apply (card_le_card (filter_subset ..)).trans; simp [L,Nat.card_Icc]; omega)
  have dm : (#D:ℚ)≤ N := by exact_mod_cast (show #D≤ N by apply (card_le_card ((filter_subset ..).trans inc)).trans; simp [H,Nat.card_Icc])
  have count : (#L:ℚ)*#O+(#A:ℚ)*#D≤#(bySide272 (killedSets272 N c F) c 2) := by
    simpa only [T,card_union_of_disjoint div,card_product,Nat.cast_add,Nat.cast_mul] using
      (show (#T:ℚ)≤#(bySide272 (killedSets272 N c F) c 2) by exact_mod_cast relation)
  have o : #O=X+Y := by
    rw [show #O=#H-#M from card_sdiff_of_subset inc]
    simp only [H,M,Nat.card_Icc]; omega
  have parts : (#M:ℚ)+#O=↑(N-c) := by
    exact_mod_cast (show #M+#O=N-c by simp only [o,M,Nat.card_Icc]; omega)
  have left : (#L:ℚ)+1=c := by exact_mod_cast (show #L+1=c by simp [L,Nat.card_Icc]; omega)
  have me : (#M:ℚ)≤ N := by exact_mod_cast (show #M≤ N by apply (card_le_card inc).trans; simp [H,Nat.card_Icc])
  have oe : (#O:ℚ)≤ N := by exact_mod_cast (show #O≤ N by rw [o]; omega)
  have b₁ : b≤1 := bp.trans ((mul_le_mul_of_nonneg_left g₁ p₀).trans (by simpa using p₁))
  have bM := mul_le_mul_of_nonneg_right b₁ (Nat.cast_nonneg (α:=ℚ) #M)
  rw [←o,←parts,←left]
  change b≤ p*g at bp
  change b*((#L:ℚ)*#M)≤ p*g*((#L:ℚ)*#M) at cmp
  linarith only [cmp,prod,count,al,dm,bM,me,oe]

end OpenProofs.Lib.Erdos272CrossCharge

end

section

/- Exact rational values of the geometric quantities in the interval score. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272FracSound
open OpenProofs.Lib.Erdos272ParamValues OpenProofs.Lib.Erdos272Area OpenProofs.Lib.Erdos272ChainCap

namespace OpenProofs.Lib.Erdos272ScoreGeometry

def shiftQ272 (q : RationalBox272) : ℚ :=
  (max q.xLoQ272 (((2:ℕ):ℚ)*q.zLoQ272))

theorem shiftInterpret272 {p : LeafParam272} {q : RationalBox272} (i : BoxInterpretation272 p q) :
    Represents272 (sLo272 p) (shiftQ272 q) :=
  (maxRep272 i.xLoRep272 (scaleRep272 2 i.zLoRep272))

def remainingHiQ272 (q : RationalBox272) : ℚ :=
  (max 0 (1-q.tLoQ272))

theorem remainingHiInterpret272 {p : LeafParam272} {q : RationalBox272} (i : BoxInterpretation272 p q) :
    Represents272 (rHi272 p) (remainingHiQ272 q) :=
  (diffRep272 oneRep272 i.tLoRep272)

def remainingLoQ272 (q : RationalBox272) : ℚ :=
  (max 0 (1-q.tHiQ272))

theorem remainingLoInterpret272 {p : LeafParam272} {q : RationalBox272} (i : BoxInterpretation272 p q) :
    Represents272 (rLo272 p) (remainingLoQ272 q) :=
  (diffRep272 oneRep272 i.tHiRep272)

def firstAreaQ272 (br : Nat) (q : RationalBox272) : ℚ :=
  if br%2==0 then 0 else
  let R := remainingHiQ272 q
  let m := max 0 (R-q.lenLoQ272)
  let area := clippedArea272 q.xHiQ272 q.yHiQ272 m
  if br=5 ∧ R< q.xHiQ272+q.yHiQ272 then
    let x := min q.xHiQ272 (max (max 0 (R-q.yHiQ272)) (R/2))
    min area (clippedArea272 x (max 0 (R-x)) m)
  else area

theorem firstAreaInterpret272 (br : Nat) {p : LeafParam272} {q : RationalBox272} (i : BoxInterpretation272 p q) :
    Represents272 (firstCap272 br p) (firstAreaQ272 br q) :=
by
  let remaining := (remainingHiInterpret272 i)
  let lengthRoom := (diffRep272 remaining i.lenLoRep272)
  let rectangle := (rectRep272 i.xHiRep272 i.yHiRep272 lengthRoom)
  let halfRoom := (overRep272 remaining (by decide : 0<2))
  let rightRoom := (diffRep272 remaining i.yHiRep272)
  let projected := (minRep272 i.xHiRep272 (maxRep272 rightRoom halfRoom))
  exact (conditionalRep272 (p:=br%2==0) Iff.rfl zeroRep272
    (conditionalRep272
      (by simp only [Bool.and_eq_true_iff,beq_iff_eq,ltRep272 remaining (plusRep272 i.xHiRep272 i.yHiRep272)]) (minRep272 rectangle
      (rectRep272 projected (diffRep272 remaining projected) lengthRoom)) rectangle))

def secondAreaQ272 (br : Nat) (lifted : Bool) (q : RationalBox272) : ℚ :=
  if br/2==0 then chainCap272 q.lenLoQ272 (1/2)
  else if br/2==1 then 0
  else
    let R := remainingHiQ272 q/2
    let area := chainCap272 q.lenLoQ272 R
    if lifted then
      min area (clippedArea272 q.zHiQ272 (max 0 (R-max q.lenLoQ272 q.zLoQ272)) (max 0 (R-q.lenLoQ272)))
    else area

theorem secondAreaInterpret272 (br : Nat) (lifted : Bool) {p : LeafParam272} {q : RationalBox272} (i : BoxInterpretation272 p q) :
    Represents272 (secondCap272 br lifted p) (secondAreaQ272 br lifted q) :=
by
  let remaining := (remainingHiInterpret272 i)
  let halfRoom := (overRep272 remaining (by decide : 0<2))
  exact (conditionalRep272 (p:=br/2==0) Iff.rfl (capRep272 i.lenLoRep272 halfRep272)
    (conditionalRep272 (p:=br/2==1) Iff.rfl zeroRep272
    (conditionalRep272 (p:=lifted) Iff.rfl (minRep272 (capRep272 i.lenLoRep272 halfRoom)
      (rectRep272 i.zHiRep272 (diffRep272 halfRoom (maxRep272 i.lenLoRep272 i.zLoRep272)) (diffRep272 halfRoom i.lenLoRep272))) (capRep272 i.lenLoRep272 halfRoom))))

def starAreaQ272 (br : Nat) (q : RationalBox272) : ℚ :=
  let s := shiftQ272 q
  if br==5 then
    let m := max 0 (1-s)
    let u := min q.tHiQ272 (max q.tLoQ272 (m/2))
    u*max 0 (m-u)
  else q.tHiQ272*max 0 (remainingHiQ272 q-s)

theorem starAreaInterpret272 (br : Nat) {p : LeafParam272} {q : RationalBox272} (i : BoxInterpretation272 p q) :
    Represents272 (starCap272 br p) (starAreaQ272 br q) :=
by
  let shift := (shiftInterpret272 i)
  let remaining := (remainingHiInterpret272 i)
  let available := (diffRep272 oneRep272 shift)
  let middle := (overRep272 available (by decide : 0<2))
  let vertex := (minRep272 i.tHiRep272 (maxRep272 i.tLoRep272 middle))
  exact (conditionalRep272 (p:=br==5) Iff.rfl (mulRep272 vertex (diffRep272 available vertex)) (mulRep272 i.tHiRep272 (diffRep272 remaining shift)))

def jointAreaQ272 (q : RationalBox272) (d : Nat) : ℚ :=
  let u := shiftQ272 q/d
  let bound (v : ℚ) := chainCap272 v (1/(d:ℚ))+(max 0 (v-u))^2/2
  max (bound q.lenLoQ272) (bound q.lenHiQ272)

theorem jointAreaInterpret272 {p : LeafParam272} {q : RationalBox272} (i : BoxInterpretation272 p q) (d : Nat) (hd : 0< d) :
    Represents272 (jointLength272 p d) (jointAreaQ272 q d) :=
by
  let shift := (shiftInterpret272 i)
  let dividedShift := (overRep272 shift hd)
  exact (maxRep272 (plusRep272 (capRep272 i.lenLoRep272 (literalRep272 1 hd)) (overRep272 (squareRep272 (diffRep272 i.lenLoRep272 dividedShift)) (by decide : 0<2))) (plusRep272 (capRep272 i.lenHiRep272 (literalRep272 1 hd)) (overRep272 (squareRep272 (diffRep272 i.lenHiRep272 dividedShift)) (by decide : 0<2))))

def lowAreaQ272 (br : Nat) (q : RationalBox272) (h v w : ℚ) : ℚ :=
  if br != 5 then (v+w)+(if br/2==0 then h else h+h/4)
  else
    let s := shiftQ272 q
    let x := min q.xHiQ272 s
    let m := max 0 (remainingHiQ272 q-q.lenLoQ272)
    let u := if q.tLoQ272≤ min q.yHiQ272 m then min q.xHiQ272 (max x (max 0 (m-q.tLoQ272))) else x
    let coarse := h+clippedArea272 x q.yHiQ272 m+(max 0 (q.yHiQ272-q.tLoQ272))*(max 0 (q.xHiQ272-s))
    let fine := max 0 (h+clippedArea272 u q.yHiQ272 m-q.tLoQ272*max 0 (u-s))
    let a₁ := min (min ((1:ℚ)/4) (h+v)) (min coarse fine)
    let a₂ := min ((1:ℚ)/16) (h/4+w)
    min a₁ (jointAreaQ272 q 1)+min a₂ (jointAreaQ272 q 2)

theorem lowAreaInterpret272 (br : Nat) {p : LeafParam272} {q : RationalBox272} (i : BoxInterpretation272 p q) {rawH rawQ rawW : CF272} {h v w : ℚ} (hh : Represents272 rawH h) (hv : Represents272 rawQ v) (hw : Represents272 rawW w) :
    Represents272 (lowSteps272 br p rawH rawQ rawW) (lowAreaQ272 br q h v w) :=
by
  let shift := (shiftInterpret272 i)
  let remaining := (remainingHiInterpret272 i)
  let lengthRoom := (diffRep272 remaining i.lenLoRep272)
  let clipStart := (minRep272 i.xHiRep272 shift)
  let upperSlope := (minRep272 i.yHiRep272 lengthRoom)
  let turning := (diffRep272 lengthRoom i.tLoRep272)
  let conditionalStart := (conditionalRep272 (leRep272 i.tLoRep272 upperSlope) (minRep272 i.xHiRep272 (maxRep272 clipStart turning)) clipStart)
  let coarse := (plusRep272 (plusRep272 hh (rectRep272 clipStart i.yHiRep272 lengthRoom)) (mulRep272 (diffRep272 i.yHiRep272 i.tLoRep272) (diffRep272 i.xHiRep272 shift)))
  let fine := (diffRep272 (plusRep272 hh (rectRep272 conditionalStart i.yHiRep272 lengthRoom)) (mulRep272 i.tLoRep272 (diffRep272 conditionalStart shift)))
  exact (conditionalRep272 (p:=br != 5) Iff.rfl (plusRep272 (plusRep272 hv hw)
    (conditionalRep272 (p:=br/2==0) Iff.rfl hh (plusRep272 hh (overRep272 hh (by decide : 0<4))))) (plusRep272
      (minRep272 (minRep272 (minRep272 (literalRep272 1 (by decide : 0<4)) (plusRep272 hh hv)) (minRep272 coarse fine))
        (jointAreaInterpret272 i 1 (by decide)))
      (minRep272 (minRep272 (literalRep272 1 (by decide : 0<16)) (plusRep272 (overRep272 hh (by decide : 0<4)) hw))
        (jointAreaInterpret272 i 2 (by decide)))))

end OpenProofs.Lib.Erdos272ScoreGeometry

end

section

/- Rescaling finite counts to the common unit interval and absorbing endpoint errors. -/

open OpenProofs.Lib.Erdos272ParamValues OpenProofs.Lib.Erdos272ChainCap OpenProofs.Lib.Erdos272CapAlgebra
open OpenProofs.Lib.Erdos272Area

namespace OpenProofs.Lib.Erdos272Normalization

def density272 (N a : Nat) : ℚ := (a:ℚ)/(N:ℚ)^2
def error272 : ℚ := 1/1000000

theorem normPos272 (N a : Nat) : 0≤ normalized272 N a := by unfold normalized272; positivity
theorem densityPos272 (N a : Nat) : 0≤ density272 N a := by unfold density272; positivity
theorem normNatural272 {N : Nat} (hn : 0< N) (a : Nat) : normalized272 N a*(N:ℚ)=a := by
  exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
theorem densityNatural272 {N : Nat} (hn : 0< N) (a : Nat) : density272 N a*(N:ℚ)^2=a := by
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (by exact_mod_cast hn.ne'))
theorem normRem272 {N c : Nat} (hn : 0< N) (hc : c≤ N) : normalized272 N (N-c)=1-normalized272 N c := by
  simp only [normalized272,Nat.cast_sub hc,sub_div,div_self (by exact_mod_cast hn.ne' : (N:ℚ)≠0)]
theorem normSum272 (N a b : Nat) : normalized272 N (a+b)=normalized272 N a+normalized272 N b := by
  simp only [normalized272,Nat.cast_add,add_div]
theorem normProduct272 (N a b : Nat) : normalized272 N (a*b)=(a:ℚ)*normalized272 N b := by
  simp only [normalized272,Nat.cast_mul,mul_div_assoc]
theorem normMax272 (N a b : Nat) : normalized272 N (max a b)=max (normalized272 N a) (normalized272 N b) := by
  unfold normalized272
  rw [Nat.cast_max,max_div_div_right (Nat.cast_nonneg _)]
theorem normLe272 {N a b : Nat} (h : a≤ b) : normalized272 N a≤ normalized272 N b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
theorem normAtMostOne272 {N a : Nat} (hn : 0< N) (h : a≤ N) : normalized272 N a≤1 :=
  (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast h)

theorem areaScale272 (x y z : ℚ) {n : ℚ} (hn : 0< n) :
    clippedArea272 (x*n) (y*n) (z*n)=clippedArea272 x y z*n^2 := by
  unfold clippedArea272 innerArea272
  rw [←min_mul_of_nonneg x z hn.le,←min_mul_of_nonneg y z hn.le,←add_mul,←sub_mul,
    show max 0 ((min x z+min y z-z)*n)=max 0 (min x z+min y z-z)*n by rw [max_mul_of_nonneg _ _ hn.le,zero_mul]]
  ring

theorem linearError272 {N : Nat} (hn : 10^124≤ N) :
    (10^12:ℚ)*((N:ℚ)*(N.sqrt+1)+N+1)≤ error272*(N:ℚ)^2 := by
  have rt : 10^30≤ N.sqrt := Nat.le_sqrt'.mpr (by norm_num at hn ⊢; omega)
  have line := (Nat.mul_le_mul_right N.sqrt rt).trans (by simpa [pow_two] using Nat.sqrt_le' N)
  have r := mul_le_mul_of_nonneg_right (show (10^30:ℚ)*N.sqrt≤ N by exact_mod_cast line) (Nat.cast_nonneg (α:=ℚ) N)
  have n : (10^30:ℚ)≤ N := by exact_mod_cast (show 10^30≤ N by omega)
  have q := mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α:=ℚ) N)
  dsimp only [error272]; linarith only [r,q,n]

theorem lineDensity272 {N : Nat} (hn : 10^124≤ N) :
    (10^12:ℚ)*((N:ℚ)+1)/(N:ℚ)^2≤ error272 := by
  have pos : (0:ℚ)< N := by exact_mod_cast (show 0< N by omega)
  apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
  linarith only [linearError272 hn,mul_nonneg pos.le (show (0:ℚ)≤ N.sqrt+1 by positivity)]

theorem normalizeUpper272 {N n : Nat} {v err : ℚ} (hn : 0< N) (h : (n:ℚ)≤ v*(N:ℚ)^2+err) :
    density272 N n≤ v+err/(N:ℚ)^2 := by
  have pos : (0:ℚ)<(N:ℚ)^2 := sq_pos_of_pos (by exact_mod_cast hn)
  apply (div_le_iff₀ pos).mpr
  rwa [add_mul,div_mul_cancel₀ _ pos.ne']

theorem normalizedChoose272 {N m : Nat} (hn : 0< N) :
    density272 N (m.choose 2)=(normalized272 N m)^2/2-(m:ℚ)/(N:ℚ)^2/2 := by
  unfold density272 normalized272
  rw [Nat.cast_choose_two]
  field_simp [show (N:ℚ)≠0 by exact_mod_cast hn.ne']

end OpenProofs.Lib.Erdos272Normalization

end

section

/- The residue witness and the correct two densities for each geometric case. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Census OpenProofs.Lib.Erdos272Population
open OpenProofs.Lib.Erdos272StepGeometry OpenProofs.Lib.Erdos272Progressions OpenProofs.Lib.Erdos272CrossCharge
open OpenProofs.Lib.Erdos272SideCosts OpenProofs.Lib.Erdos272RightCharge

namespace OpenProofs.Lib.Erdos272WitnessRates

def pairRate272 (br : Nat) : ℚ := if br/2==1 then 4/9 else 1/4
def crossingRate272 (br : Nat) : ℚ := if br/2==2 then 1/2 else pairRate272 br

theorem rates272 (br : Nat) : 0≤ pairRate272 br ∧ pairRate272 br≤1 ∧ 0≤ crossingRate272 br ∧ crossingRate272 br≤1 := by
  unfold crossingRate272 pairRate272
  split_ifs <;> norm_num

theorem witnessRates272 {N c br k X Y Z W : Nat} {F : Finset (Finset Nat)} (hard : HardFamily272 N c F)
    (a : Chart272 F N c br k X Y Z W) :
    ∃ B∈outerAP272 F c,∃ d p,stride272 B=d ∧ 0< d ∧ 0≤ p ∧ p≤1 ∧
      pairRate272 br≤(1-1/(d:ℚ))^2 ∧ crossingRate272 br≤ p*(1-1/(d:ℚ)) ∧
      p*#(Icc 1 (c-1))≤(#((Icc 1 (c-1)).filter (fun x => x∉B)):ℚ)+1 := by
  classical
  let Q := outerAP272 F c
  have ordinary (B) (hb : B∈Q) (d : Nat) (ds : stride272 B=d) (hd : 0< d) :
      (1-1/(d:ℚ))*#(Icc 1 (c-1))≤(#((Icc 1 (c-1)).filter (fun x => x∉B)):ℚ)+1 := by
    have b := censusSpec272 hard (mem_union_right (centerNontriv272 F c) hb)
    exact thinMisses272 hd b.2.1 b.2.2 ds
  obtain ⟨_,_,_,two⟩ := a
  cases two with
  | opposite272 hb d opp =>
    exact ⟨_,hb,2,1/2,d,by decide,by norm_num,by norm_num,by norm_num [pairRate272],
      by norm_num [crossingRate272,pairRate272],by have h := ordinary _ hb 2 d (by decide); norm_num only [Nat.cast_ofNat,show (1:ℚ)-1/2=1/2 by norm_num] at h; exact h⟩
  | absent272 no =>
    obtain ⟨B,hb,low⟩ := hard.nonunitStep272
    let d := stride272 B
    have d₃ : 3≤ d := by have h := no B hb; dsimp [d]; omega
    have dp : (0:ℚ)< d := by exact_mod_cast (show 0< d by omega)
    have small := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<3) (show (3:ℚ)≤ d by exact_mod_cast d₃)
    have pos : 2/3≤1-1/(d:ℚ) := by linarith only [small]
    have sq := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2/3) pos 2
    refine ⟨B,hb,d,1-1/(d:ℚ),rfl,by omega,by linarith only [pos],sub_le_self _ (by positivity),
      ?_,?_,ordinary B hb d rfl (by omega)⟩
    · change (4/9:ℚ)≤_; linarith only [sq]
    · change (4/9:ℚ)≤_; linarith only [sq]
  | aligned272 axis =>
    obtain ⟨B,hb,key⟩ := latestStart272 axis
    have m := (mem_filter.mp hb).1
    have sp := censusSpec272 hard (mem_union_right (centerNontriv272 F c) m)
    have c₁ := (mem_Icc.mp hard.centerIn272).1
    refine ⟨B,m,2,1,(mem_filter.mp hb).2,by decide,by norm_num,by norm_num,by norm_num [pairRate272],
      by norm_num [crossingRate272],?_⟩
    have eq : (Icc 1 (c-1)).filter (fun x => x∉B)=Icc 1 (c-1) := filter_true_of_mem (fun x hx h => by
      have lo := ((apPoint272 sp.2.1 sp.2.2).mp h).1
      have hi := (mem_Icc.mp hx).2; omega)
    rw [eq,one_mul]; linarith

theorem actualSideRates272 {N c br k X Y Z W : Nat} {F : Finset (Finset Nat)} (hard : HardFamily272 N c F)
    (a : Chart272 F N c br k X Y Z W) :
    let b := pairRate272 br; let v := crossingRate272 br; let Q := outerAP272 F c; let K := killedSets272 N c F;
    (1-b)*((X:ℚ)^2/2+(Y:ℚ)^2/2+#(slice272 Q 1))+b*(↑(N-c):ℚ)^2/2 ≤ #(bySide272 K c 1)+6*((N:ℚ)+1) ∧
    (c:ℚ)*(v*(↑(N-c):ℚ)+(1-v)*(↑(X+Y):ℚ))≤#(bySide272 K c 2)+4*((N:ℚ)+1) := by
  obtain ⟨B,hb,d,p,step,hd,p₀,p₁,r,cost,miss⟩ := witnessRates272 hard a
  exact ⟨rightCharge272 hard a.chartOne272 hb step hd (rates272 br).1 r,
    crossCharge272 hard a.chartOne272 hb step hd p _ p₀ p₁ cost miss⟩

end OpenProofs.Lib.Erdos272WitnessRates

end

section

/- Exact rational values of the three pair losses and their interpolation. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272FracSound
open OpenProofs.Lib.Erdos272ParamValues OpenProofs.Lib.Erdos272ScoreGeometry OpenProofs.Lib.Erdos272Values
open OpenProofs.Lib.Erdos272SideCosts

namespace OpenProofs.Lib.Erdos272LossValues

structure PairAmounts272 where
  leftAmount272 : ℚ
  rightAmount272 : ℚ
  crossAmount272 : ℚ

structure TripleRep272 (t : Triple272) (v : PairAmounts272) : Prop where
  leftRep272 : Represents272 t.leftVal272 v.leftAmount272
  rightRep272 : Represents272 t.rightVal272 v.rightAmount272
  crossRep272 : Represents272 t.crossVal272 v.crossAmount272

def singleAmount272 (l r : ℚ) : PairAmounts272 := ⟨l^2/2,r^2/2,l*r⟩

theorem singleInterpret272 {p q} (i : BoxInterpretation272 p q) {m v} (mv : Represents272 m v) :
    TripleRep272 (single272 p m) (singleAmount272 q.tLoQ272 v) :=
  ⟨overRep272 (squareRep272 i.tLoRep272) (by decide),overRep272 (squareRep272 mv) (by decide),mulRep272 i.tLoRep272 mv⟩

def killedAmount272 (br : Nat) (q : RationalBox272) (v : ℚ) : PairAmounts272 :=
  let C := br/2==1
  let B := br/2==2
  let a : ℚ := if C then 5/9 else 3/4
  let b : ℚ := if C then 4/9 else 1/4
  let r := remainingLoQ272 q
  let t := q.tLoQ272
  let xy := q.xLoQ272+q.yLoQ272
  let hit := singleAmount272 t (r/2+q.zLoQ272)
  let left := t^2/2
  let right := a*(v+(q.xLoQ272^2+q.yLoQ272^2)/2)+b*(r^2/2)
  let cross := t*(if B then (r+xy)/2 else b*r+a*xy)
  ⟨if br%2==1 || B then left else b*left,if B then max right hit.rightAmount272 else right,
    if B then max cross hit.crossAmount272 else cross⟩

theorem killedInterpret272 (br : Nat) {p q} (i : BoxInterpretation272 p q) {m v} (mv : Represents272 m v) :
    TripleRep272 (killGeneral272 br p m) (killedAmount272 br q v) := by
  let C := br/2==1
  let B := br/2==2
  let a := conditionalRep272 (p:=C=true) Iff.rfl (literalRep272 5 (by decide : 0<9)) (literalRep272 3 (by decide : 0<4))
  let b := conditionalRep272 (p:=C=true) Iff.rfl (literalRep272 4 (by decide : 0<9)) (literalRep272 1 (by decide : 0<4))
  let r := remainingLoInterpret272 i
  let xy := plusRep272 i.xLoRep272 i.yLoRep272
  let hit := singleInterpret272 i (plusRep272 (overRep272 r (by decide : 0<2)) i.zLoRep272)
  let left := overRep272 (squareRep272 i.tLoRep272) (by decide : 0<2)
  let sideSq := overRep272 (plusRep272 (squareRep272 i.xLoRep272) (squareRep272 i.yLoRep272)) (by decide : 0<2)
  let right := plusRep272 (mulRep272 a (plusRep272 mv sideSq)) (mulRep272 b (overRep272 (squareRep272 r) (by decide : 0<2)))
  let cross := mulRep272 i.tLoRep272 (conditionalRep272 (p:=B=true) Iff.rfl (overRep272 (plusRep272 r xy) (by decide : 0<2))
    (plusRep272 (mulRep272 b r) (mulRep272 a xy)))
  exact ⟨conditionalRep272 (p:=(br%2==1 || B)=true) Iff.rfl left (mulRep272 b left),
    conditionalRep272 (p:=B=true) Iff.rfl (maxRep272 right hit.rightRep272) right,
    conditionalRep272 (p:=B=true) Iff.rfl (maxRep272 cross hit.crossRep272) cross⟩

def mixedAmount272 (w e j tau : ℚ) := min (tau/2) w*max 0 (e-j)+min (max 0 (1-tau/2)) w*j

theorem mixedInterpret272 {w e j t u v a b} (hw : Represents272 w u) (he : Represents272 e v)
    (hj : Represents272 j a) (ht : Represents272 t b) : Represents272 (mixLoss272 w e j t) (mixedAmount272 u v a b) := by
  let half := overRep272 ht (by decide : 0<2)
  exact plusRep272 (mulRep272 (minRep272 half hw) (diffRep272 he hj)) (mulRep272 (minRep272 (diffRep272 oneRep272 half) hw) hj)

theorem mixedAsCost272 {t w : ℚ} (t₁ : t≤1) (e j : ℚ) :
    mixedAmount272 w e j t=sideCost272 t w (max e j) j := by
  unfold mixedAmount272 sideCost272
  rw [max_eq_right (by linarith : 0≤1-t/2)]
  by_cases small : j≤ e
  · rw [max_eq_left small,max_eq_right (sub_nonneg.mpr small)]; ring
  · rw [max_eq_right (le_of_not_ge small),max_eq_left (sub_nonpos.mpr (le_of_not_ge small))]; ring

end OpenProofs.Lib.Erdos272LossValues

end

section

/- Interpreting the finite sums of the first eleven steps and the remaining tail. -/

open Finset OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272FracSound
open OpenProofs.Lib.Erdos272ParamValues OpenProofs.Lib.Erdos272Area OpenProofs.Lib.Erdos272ChainCap
open OpenProofs.Lib.Erdos272ScoreGeometry

namespace OpenProofs.Lib.Erdos272AreaTotals

theorem foldedRep272 (ds : List Nat) (raw : Nat→CF272) (vals : Nat→ℚ)
    (valid : ∀ d∈ds,Represents272 (raw d) (vals d)) {a v} (start : Represents272 a v) :
    Represents272 (ds.foldl (fun C d => plus272 C (raw d)) a) (v+(ds.map vals).sum) := by
  induction ds generalizing a v with
  | nil => simpa using start
  | cons d ds ih =>
    simpa only [List.map_cons,List.sum_cons,List.foldl_cons,add_assoc] using
      ih (fun i h => valid i (List.mem_cons_of_mem d h)) (plusRep272 start (valid d (List.mem_cons_self ..)))

theorem sumNine272 (f : Nat→ℚ) : ((List.range 9).map (fun i => f (i+3))).sum=∑ d∈Icc 3 11,f d := by
  rw [←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  simp only [Nat.reduceAdd,Nat.reduceSub,sum_range_succ,List.range_succ,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.range_zero,sum_range_zero,Nat.zero_add]

def stepAreaQ272 (br : Nat) (q : RationalBox272) (h : ℚ) (d : Nat) : ℚ :=
  let c := chainCap272 q.lenLoQ272 (1/(d:ℚ))
  let R := remainingHiQ272 q
  let md := if br/2==2 || br%2==1 then R else max R q.tHiQ272
  let a := if br/2==0 && d%2==0 then c else
    max c (h/(d*d:ℕ)+chainCap272 q.lenLoQ272 (md/d))
  if br==5 then min (min a (jointAreaQ272 q d)) (1/(4*d*d:ℕ)) else a

def wholeAreaQ272 (br : Nat) (q : RationalBox272) (v w : ℚ) : ℚ :=
  let h := starAreaQ272 br q
  min (17841899491456177/43353900793082880)
    (lowAreaQ272 br q h v w+(∑ d∈Icc (3:Nat) 11,stepAreaQ272 br q h d)+h/(if br/2==0 then 22 else 11:Nat))

def outerAreaQ272 (q : RationalBox272) (v w : ℚ) : ℚ :=
  v+w+∑ d∈Icc (3:Nat) 11,chainCap272 q.lenLoQ272 (1/(d:ℚ))

theorem outerAreaInterpret272 {p q} (i : BoxInterpretation272 p q) {A B v w} (hv : Represents272 A v)
    (hw : Represents272 B w) : Represents272 (offArea272 p A B) (outerAreaQ272 q v w) := by
  unfold offArea272 outerAreaQ272
  rw [←sumNine272]
  exact foldedRep272 _ _ _ (fun d _ => capRep272 i.lenLoRep272 (literalRep272 1 (by omega))) (plusRep272 hv hw)

theorem wholeAreaInterpret272 (br : Nat) {p q} (i : BoxInterpretation272 p q) {A B v w}
    (hv : Represents272 A v) (hw : Represents272 B w) : Represents272 (allArea272 br p A B) (wholeAreaQ272 br q v w) := by
  let h := starAreaInterpret272 br i
  let rem := remainingHiInterpret272 i
  let md := conditionalRep272 (p:=(br/2==2 || br%2==1)=true) Iff.rfl rem (maxRep272 rem i.tHiRep272)
  let raw (d : Nat) :=
    let c := cap272 p.lenLo272 (ratio272 1 d)
    let M := if br/2==2 || br%2==1 then rHi272 p else max272 (rHi272 p) p.tHi272
    let a := if br/2==0 && d%2==0 then c else
      max272 c (plus272 (over272 (starCap272 br p) (d*d)) (cap272 p.lenLo272 (over272 M d)))
    if br==5 then min272 (min272 a (jointLength272 p d)) (ratio272 1 (4*d*d)) else a
  have term (d : Nat) (dp : 0< d) : Represents272 (raw d) (stepAreaQ272 br q (starAreaQ272 br q) d) := by
    let c := capRep272 i.lenLoRep272 (literalRep272 1 dp)
    let ge := plusRep272 (overRep272 h (Nat.mul_pos dp dp)) (capRep272 i.lenLoRep272 (overRep272 md dp))
    let a := conditionalRep272 (p:=(br/2==0 && d%2==0)=true) Iff.rfl c (maxRep272 c ge)
    exact conditionalRep272 (p:=br==5) Iff.rfl (minRep272 (minRep272 a (jointAreaInterpret272 i d dp))
      (literalRep272 1 (Nat.mul_pos (Nat.mul_pos (by decide : 0<4) dp) dp))) a
  have low := lowAreaInterpret272 br i h hv hw
  have sum := foldedRep272 (List.range 9) (fun d => raw (d+3)) (fun d => stepAreaQ272 br q (starAreaQ272 br q) (d+3))
    (fun d _ => term (d+3) (by omega)) low
  rw [sumNine272] at sum
  have tail := overRep272 h (show 0<(if br/2==0 then 22 else 11:Nat) by split <;> decide)
  exact minRep272 (literalRep272 17841899491456177 (by decide)) (plusRep272 sum tail)

end OpenProofs.Lib.Erdos272AreaTotals

end

section

/- The physical counts of progressions in the rational endpoint rectangle. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272ParamValues
open OpenProofs.Lib.Erdos272StepCaps OpenProofs.Lib.Erdos272CapAlgebra OpenProofs.Lib.Erdos272ChainCap
open OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Frame
open OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Progressions
open OpenProofs.Lib.Erdos272Area OpenProofs.Lib.Erdos272ScoreGeometry OpenProofs.Lib.Erdos272AreaOptimize
open OpenProofs.Lib.Erdos272CertDefs

namespace OpenProofs.Lib.Erdos272NormalizedAxis

theorem capRescale272 {N k m d : Nat} (hn : 0< N) :
    chainCap272 k ((m:ℚ)/d)=chainCap272 (normalized272 N k) (normalized272 N m/d)*(N:ℚ)^2 := by
  have n : (0:ℚ)< N := by exact_mod_cast hn
  have h := capScale272 (normalized272 N k) (normalized272 N m/d) n
  rwa [normNatural272 hn,div_mul_eq_mul_div,normNatural272 hn] at h

theorem offUnitCap272 {N c br k X Y Z W d lo : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) (hd : 0< d)
    (low : ∀ S∈slice272 (outerAP272 F c) d,lo≤ start272 S) :
    density272 N #(slice272 (outerAP272 F c) d)≤ chainCap272 (normalized272 N k) (normalized272 N (N-lo)/d)+error272 := by
  have count := offStepCap272 hf hard size a hd low
  have np : 0< N := by omega
  have rn : (0:ℚ)< N := by exact_mod_cast np
  rw [capRescale272 np] at count
  have big := (normalizeUpper272 np (n:=#(slice272 (outerAP272 F c) d)) (v:=chainCap272 (normalized272 N k) (normalized272 N (N-lo)/d)) (err:=(N:ℚ)/d+1)
    (by simpa only [add_assoc] using count))
  have err := lineDensity272 hn
  have less := div_le_self rn.le (show (1:ℚ)≤ d by exact_mod_cast hd)
  have small := div_le_div_of_nonneg_right (show (N:ℚ)/d+1≤10^12*((N:ℚ)+1) by linarith only [rn.le,less]) (sq_nonneg (N:ℚ))
  exact big.trans (add_le_add le_rfl (small.trans err))

theorem normalizedAxis272 {Q N c d k X Y} (hn : 10^124≤ N) (a : Axis272 Q N c d k X Y) (_hd : 0< d) :
    density272 N #(slice272 Q d)≤
      clippedArea272 (normalized272 N X) (normalized272 N Y) (max 0 (normalized272 N (N-c)/d-normalized272 N k))+error272 := by
  let m := (N-c)/d-1-k
  have n : 0< N := by omega
  have rn : (0:ℚ)< N := by exact_mod_cast n
  have f := a.axisFrame272
  have x := f.frameLeftLen272; have y := f.frameRightLen272
  have eq : m+1+k=(N-c)/d := by dsimp [m]; omega
  have floor : (↑((N-c)/d):ℚ)≤(↑(N-c):ℚ)/d := Nat.cast_div_le
  have m₁ : (m:ℚ)+1+k=↑((N-c)/d) := by exact_mod_cast eq
  have count := frameCount272 f
  rw [a.axisNum272] at count
  have scale := areaScale272 (normalized272 N X) (normalized272 N Y) (normalized272 N m) rn
  rw [normNatural272 n,normNatural272 n,normNatural272 n] at scale
  change _≤ clippedArea272 X Y (m:ℚ)+_+_+_ at count
  rw [scale] at count
  have mm : normalized272 N m≤ max 0 (normalized272 N (N-c)/d-normalized272 N k) := by
    apply le_trans _ (le_max_right ..)
    apply (mul_le_mul_iff_left₀ rn).mp
    rw [sub_mul,div_mul_eq_mul_div,normNatural272 n,normNatural272 n,normNatural272 n]
    linarith only [floor,m₁]
  have better := clippedAreaMono272 (normPos272 N X) (normPos272 N Y) (normPos272 N m) le_rfl le_rfl mm
  have row := normalizeUpper272 n (n:=#(slice272 Q d)) (v:=clippedArea272 (normalized272 N X) (normalized272 N Y) (normalized272 N m)) (err:=(X:ℚ)+Y+1)
    (by linarith only [count])
  have mx := (Nat.div_le_self (N-c) d).trans (Nat.sub_le N c)
  have xy : (X:ℚ)+Y≤2*N := by exact_mod_cast (show X+Y≤2*N by omega)
  have er := div_le_div_of_nonneg_right (show (X:ℚ)+Y+1≤10^12*((N:ℚ)+1) by linarith only [xy,rn.le]) (sq_nonneg (N:ℚ))
  exact row.trans (add_le_add better (er.trans (lineDensity272 hn)))

theorem firstBoxCap272 {N c br k X Y Z W : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N)
    (hard : HardFamily272 N c F) (a : Chart272 F N c br k X Y Z W) {b : CertBox272} (i : PhysicalBox272 b N c k X Y Z) :
    density272 N #(slice272 (outerAP272 F c) 1)≤ firstAreaQ272 br (rationalBox272 b)+error272 := by
  let q := rationalBox272 b
  let R := remainingHiQ272 q
  let m := max 0 (R-q.lenLoQ272)
  have n : 0< N := by omega
  have cc := (mem_Icc.mp hard.centerIn272).2
  have rem := normRem272 n cc
  have t := i.tLoPhysical272
  have r : normalized272 N (N-c)≤ R := by
    apply le_trans _ (le_max_right ..); rw [rem]; linarith only [t]
  have L := i.lenLoPhysical272
  have len : max 0 (normalized272 N (N-c)-normalized272 N k)≤ m := max_le_max_left _ (by linarith only [r,L])
  have x := i.xHiPhysical272; have y := i.yHiPhysical272
  have old := normalizedAxis272 hn a.chartOne272 (by decide)
  simp only [Nat.cast_one,div_one] at old
  apply old.trans
  apply add_le_add_left
  have first := clippedAreaMono272 (normPos272 N X) (normPos272 N Y) (le_max_left ..) x y len
  have odd : (br%2==0) = false := by obtain ⟨_,_,_,two⟩ := a; cases two <;> decide
  unfold firstAreaQ272
  rw [if_neg (by simp [odd])]
  dsimp only
  split
  · rename_i h
    apply le_min first
    have within := a.chartOne272.axisFrame272.frameGap272
    simp only [Nat.div_one] at within
    have span : normalized272 N X+normalized272 N Y≤ R := by rw [←normSum272]; exact (normLe272 (by omega)).trans r
    have bound := projectArea272 (normPos272 N X) (normPos272 N Y) (le_max_left 0 (R-q.lenLoQ272)) x y span h.2.le
    have top := clippedAreaMono272 (normPos272 N X) (normPos272 N Y) (le_max_left ..) le_rfl le_rfl len
    have u : min q.xHiQ272 (max (max 0 (R-q.yHiQ272)) (R/2))≤ R :=
      min_le_of_right_le (max_le (max_le (by have := normPos272 N (N-c); linarith only [this,r])
        (sub_le_self _ (by dsimp [q,rationalBox272,boxUnit272]; positivity))) (by have := normPos272 N (N-c); linarith only [this,r]))
    rw [max_eq_right (sub_nonneg.mpr u)]
    exact top.trans bound
  · exact first

end OpenProofs.Lib.Erdos272NormalizedAxis

end

section

/- Uniform bounds for all steps beyond the eleven finite populations. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272StepCaps OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Chart
open OpenProofs.Lib.Erdos272Census OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272StarBounds
open OpenProofs.Lib.Erdos272StarShape OpenProofs.Lib.Erdos272EvenFree OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Star
open OpenProofs.Lib.Erdos272Sieve OpenProofs.Lib.Erdos272Series OpenProofs.Lib.Erdos272Progressions
open OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272ParamValues

namespace OpenProofs.Lib.Erdos272StepTail

def tailTerm272 (oddOnly : Bool) (d : Nat) : ℚ := if oddOnly && d%2==0 then 0 else 1/(d:ℚ)^2

theorem oddSeries272 (n : Nat) :
    (∑ i∈range n,tailTerm272 true (12+i))+1/(4*(↑((12+n)/2):ℚ))≤1/24 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    let d := 12+n
    let j := d/2
    have jj : 1≤ j := by dsimp [j,d]; omega
    have jp : (0:ℚ)< j := by exact_mod_cast jj
    by_cases even : d%2=0
    · have eq : (12+(n+1))/2=j := by dsimp [j,d] at *; omega
      have z : tailTerm272 true d=0 := by simp [tailTerm272,even]
      change _+tailTerm272 true d+_≤_
      rw [eq,z,add_zero]
      exact ih
    · have eq : (12+(n+1))/2=j+1 := by dsimp [j,d] at *; omega
      have step : d=2*j+1 := by dsimp [j]; omega
      have q := one_div_le_one_div_of_le (show (0:ℚ)<4*j*((j:ℚ)+1) by positivity)
        (show 4*(j:ℚ)*(j+1)≤(2*j+1)^2 by linarith)
      have frac : 1/(4*(j:ℚ)*(j+1))=1/(4*j)-1/(4*((j:ℚ)+1)) := by
        field_simp [jp.ne',show (j:ℚ)+1≠0 by positivity]; ring
      rw [frac] at q
      change _+tailTerm272 true d+_≤_
      rw [eq,Nat.cast_succ,show tailTerm272 true d=1/(d:ℚ)^2 by simp [tailTerm272,even],step,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      change _+1/(4*(j:ℚ))≤_ at ih
      linarith only [ih,q]

theorem tailSeries272 (o : Bool) (N : Nat) :
    (∑ d∈Icc 12 N,tailTerm272 o d)≤1/(if o then 22 else 11:ℚ) := by
  rw [←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  cases o with
  | false =>
    have z := reciprocalTail272 11 (N+1-12) (by decide)
    have same (i : Nat) : tailTerm272 false (12+i)=1/((11:ℚ)+i+1)^2 := by
      simp only [tailTerm272,Bool.false_and,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_ofNat]
      congr 2; ring
    simp only [same,Bool.false_eq_true,if_false]
    exact z.trans (sub_le_self _ (by positivity))
  | true =>
    have z := oddSeries272 (N+1-12)
    have p : (0:ℚ)≤1/(4*(↑((12+(N+1-12))/2):ℚ)) := by positivity
    change (∑ i∈range (N+1-12),tailTerm272 true (12+i))≤1/22
    linarith only [z,p]

theorem evenSliceEmpty272 {N c br k X Y Z W d : Nat} {F : Finset (Finset Nat)} (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W)
    (branch : br/2=0) (even : d%2=0) : slice272 (centerNontriv272 F c) d=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  have h := (mem_filter.mp hs).1
  obtain ⟨f,cs,ap,sz⟩ := mem_filter.mp h
  have radii := radiiSpec272 sz ap (mem_filter.mp hs).2 cs
  let p := radii272 c d S
  have cap : p.1*d≤ c := by have m := radii.1; change start272 S+p.1*d=c at m; omega
  have form := radii.2.2.2
  have step : shapeSet272 c ⟨d,p.1,p.2⟩∈centerNontriv272 F c := form ▸ h
  obtain ⟨_,_,_,two⟩ := a
  cases two with
  | opposite272 hb ds op =>
    have sp := censusSpec272 hard (mem_union_right (centerNontriv272 F c) hb)
    exact oppositeStep272 hf size hb sp.2.1 ds op cap step (Nat.dvd_of_mod_eq_zero even)
  | absent272 => contradiction
  | aligned272 => contradiction

theorem tailCount272 {N c br k X Y Z W : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) :
    (∑ d∈Icc 12 N,(↑(#(slice272 (allProg272 F c) d)):ℚ))≤
      (c:ℚ)*(↑(N-c-max X (2*Z)):ℚ)/(if br/2==0 then 22 else 11:ℚ)+error272*(N:ℚ)^2 := by
  classical
  let H := max X (2*Z)
  let S : ℚ := (c:ℚ)*(↑(N-c-H):ℚ)
  let o := br/2==0
  have pos : 0≤ S := by dsimp [S]; positivity
  have row (d) (hd : d∈Icc 12 N) :
      (↑(#(slice272 (allProg272 F c) d)):ℚ)≤ S*tailTerm272 o d+3*((N:ℚ)*(1/d))+1 := by
    have dp := (mem_Icc.mp hd).1
    have empty : slice272 (outerAP272 F c) d=∅ := eq_empty_iff_forall_notMem.mpr (fun T h => by
      have lim := (mem_Icc.mp (hard.outerSteps272 T (mem_filter.mp h).1)).2
      have dt := (mem_filter.mp h).2; omega)
    rw [sliceBalance272,empty,card_empty,Nat.add_zero]
    unfold tailTerm272
    split
    · rename_i eq
      obtain ⟨b,e⟩ := Bool.and_eq_true_iff.mp eq
      rw [evenSliceEmpty272 hf hard size a (by simpa [o] using b) (by simpa using e),card_empty,Nat.cast_zero]
      positivity
    · have h := starStepCap272 hf hard size a (show 0< d by omega)
      change _≤ S/(d:ℚ)^2+_+_ at h
      simpa only [div_eq_mul_inv,one_mul,mul_assoc] using h
  have total := sum_le_sum row
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_one] at total
  have series := mul_le_mul_of_nonneg_left (tailSeries272 o N) pos
  have harm : (∑ d∈Icc 12 N,(1:ℚ)/d)≤2*((N.sqrt:ℚ)+1) := by
    have inc : Icc 12 N⊆Icc 1 N := Icc_subset_Icc_left (by decide)
    apply (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)).trans
    rw [←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    simpa [add_comm] using harmonicRoot272 N
  have num : (↑(#(Icc 12 N)):ℚ)≤ N := by exact_mod_cast (show #(Icc 12 N)≤ N by rw [Nat.card_Icc]; omega)
  have budget := linearError272 hn
  have err := mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℚ) N)
  have n := Nat.cast_nonneg (α:=ℚ) N
  have v := mul_nonneg n (show (0:ℚ)≤ N.sqrt+1 by positivity)
  change _≤ S/(if o then 22 else 11:ℚ)+_
  rw [←div_eq_mul_one_div] at series
  linarith only [total,series,err,num,budget,n,v]

end OpenProofs.Lib.Erdos272StepTail

end

section

/- The pair counts in the physical family, expressed as fractions of the square. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272WitnessRates OpenProofs.Lib.Erdos272SideCosts
open OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Normalization
open OpenProofs.Lib.Erdos272ParamValues OpenProofs.Lib.Erdos272LossValues OpenProofs.Lib.Erdos272FrameFamily
open OpenProofs.Lib.Erdos272Selected OpenProofs.Lib.Erdos272Population

namespace OpenProofs.Lib.Erdos272PairDensities

def amounts272 (K : Finset (Finset Nat)) (N c : Nat) : PairAmounts272 :=
  ⟨density272 N #(bySide272 K c 0),density272 N #(bySide272 K c 1),density272 N #(bySide272 K c 2)⟩

def lowerAmounts272 (v w : PairAmounts272) (e : ℚ) :=
  v.leftAmount272≤ w.leftAmount272+e ∧ v.rightAmount272≤ w.rightAmount272+e ∧ v.crossAmount272≤ w.crossAmount272+e

theorem selectedDensities272 {N c : Nat} {B : Finset Nat} (hn : 10^124≤ N) (hc : c∈Icc 1 N)
    (inside : B⊆Icc (c+1) N) {y : ℚ} (yp : 0≤ y) (miss : y*(N:ℚ)≤(↑(N-c-#B):ℚ)+1) :
    lowerAmounts272 (singleAmount272 (normalized272 N c) y) (amounts272 (missedSets272 N c B) N c) error272 := by
  let m := N-c-#B
  let t := normalized272 N c
  let J := missedSets272 N c B
  have n : 0< N := by omega
  have rn : (0:ℚ)< N := by exact_mod_cast n
  have n₂ : (0:ℚ)<(N:ℚ)^2 := sq_pos_of_pos rn
  have tn : t*(N:ℚ)=c := normNatural272 n c
  have cp := mem_Icc.mp hc
  have old := actualMisses272 inside hc
  have l : ((c-1).choose 2:ℚ)≤#(bySide272 J c 0) := by exact_mod_cast old.1
  have r : (m.choose 2:ℚ)≤#(bySide272 J c 1) := by exact_mod_cast old.2.1
  have x : (↑(c-1):ℚ)*m≤#(bySide272 J c 2) := by exact_mod_cast old.2.2
  rw [Nat.cast_choose_two,Nat.cast_sub cp.1,Nat.cast_one] at l
  rw [Nat.cast_choose_two] at r
  rw [Nat.cast_sub cp.1,Nat.cast_one] at x
  have cN : (c:ℚ)≤ N := by exact_mod_cast cp.2
  have mN : (m:ℚ)≤ N := by exact_mod_cast (show m≤ N by dsimp [m]; omega)
  change y*(N:ℚ)≤(m:ℚ)+1 at miss
  have sq := pow_le_pow_left₀ (mul_nonneg yp rn.le) miss 2
  have mx := mul_le_mul_of_nonneg_left miss (Nat.cast_nonneg (α:=ℚ) c)
  have sm := linearError272 hn
  have cost : (2:ℚ)*(N+1)≤ error272*(N:ℚ)^2 := by
    have p := mul_nonneg rn.le (show (0:ℚ)≤ N.sqrt+1 by positivity)
    linarith only [sm,p,rn.le]
  have finish (z : ℚ) (i : Nat) (proof : z*(N:ℚ)^2≤#(bySide272 J c i)+2*((N:ℚ)+1)) :
      z≤ density272 N #(bySide272 J c i)+error272 := by
    apply (mul_le_mul_iff_left₀ n₂).mp
    conv_rhs => rw [add_mul,densityNatural272 n]
    linarith only [proof,cost]
  refine ⟨finish (t^2/2) 0 ?_,finish (y^2/2) 1 ?_,finish (t*y) 2 ?_⟩
  · rw [show t^2/2*(N:ℚ)^2=(t*N)^2/2 by ring,tn]; linarith only [l,cN,rn.le]
  · nlinarith only [r,sq,mN,rn.le]
  · rw [show t*y*(N:ℚ)^2=(t*N)*(y*N) by ring,tn]; linarith only [x,mx,cN,mN]

theorem killedContains272 {N c : Nat} {B : Finset Nat} {F : Finset (Finset Nat)} (hb : B∈F) (off : c∉B) (i : Nat) :
    density272 N #(bySide272 (missedSets272 N c B) c i)≤ density272 N #(bySide272 (killedSets272 N c F) c i) := by
  classical
  have sub : bySide272 (missedSets272 N c B) c i⊆bySide272 (killedSets272 N c F) c i := by
    intro q h; obtain ⟨v,side⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp v).1,B,hb,off,(mem_filter.mp v).2⟩,side⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) (sq_nonneg _)

theorem normalizedRates272 {N c br k X Y Z W : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N)
    (hard : HardFamily272 N c F) (a : Chart272 F N c br k X Y Z W) :
    let r := normalized272 N (N-c); let x := normalized272 N X; let y := normalized272 N Y
    let b := pairRate272 br; let v := crossingRate272 br; let Q := outerAP272 F c; let K := killedSets272 N c F
    (1-b)*(density272 N #(slice272 Q 1)+(x^2+y^2)/2)+b*r^2/2≤(amounts272 K N c).rightAmount272+error272 ∧
      normalized272 N c*(v*r+(1-v)*(x+y))≤(amounts272 K N c).crossAmount272+error272 := by
  let K := killedSets272 N c F
  let Q := outerAP272 F c
  have n : 0< N := by omega
  have rn : (0:ℚ)< N := by exact_mod_cast n
  have n₂ := sq_pos_of_pos rn
  obtain ⟨r,x⟩ := actualSideRates272 hard a
  rw [Nat.cast_add] at x
  have d (m : Nat) : normalized272 N m*(N:ℚ)=m := normNatural272 n m
  have prod (m t : Nat) : normalized272 N m*normalized272 N t*(N:ℚ)^2=(m:ℚ)*t := by
    rw [show normalized272 N m*normalized272 N t*(N:ℚ)^2=(normalized272 N m*N)*(normalized272 N t*N) by ring,d,d]
  have scale (m : Nat) : (normalized272 N m)^2*(N:ℚ)^2=(m:ℚ)^2 := by simpa only [pow_two,mul_assoc] using prod m m
  have dQ := densityNatural272 n #(slice272 Q 1)
  have er : 6*((N:ℚ)+1)≤ error272*(N:ℚ)^2 := by
    have p := mul_nonneg rn.le (show (0:ℚ)≤ N.sqrt+1 by positivity)
    linarith only [linearError272 hn,p,rn.le]
  constructor
  · apply (mul_le_mul_iff_left₀ n₂).mp
    change _≤(density272 N #(bySide272 K c 1)+error272)*(N:ℚ)^2
    conv_rhs => rw [add_mul,densityNatural272 n]
    have norm (b : ℚ) : ((1-b)*(density272 N #(slice272 Q 1)+((normalized272 N X)^2+(normalized272 N Y)^2)/2)
        +b*(normalized272 N (N-c))^2/2)*(N:ℚ)^2 =
        (1-b)*((X:ℚ)^2/2+(Y:ℚ)^2/2+#(slice272 Q 1))+b*(↑(N-c):ℚ)^2/2 := by
      linear_combination (1-b)*dQ+(1-b)/2*(scale X+scale Y)+b/2*(scale (N-c))
    rw [norm]; exact r.trans (add_le_add le_rfl er)
  · apply (mul_le_mul_iff_left₀ n₂).mp
    change _≤(density272 N #(bySide272 K c 2)+error272)*(N:ℚ)^2
    conv_rhs => rw [add_mul,densityNatural272 n]
    have norm (v : ℚ) : (normalized272 N c*(v*normalized272 N (N-c)+(1-v)*(normalized272 N X+normalized272 N Y)))*(N:ℚ)^2 =
        (c:ℚ)*(v*(↑(N-c):ℚ)+(1-v)*((X:ℚ)+Y)) := by
      linear_combination v*(prod c (N-c))+(1-v)*(prod c X+prod c Y)
    rw [norm]
    exact x.trans (add_le_add le_rfl (by linarith only [er,rn.le]))

end OpenProofs.Lib.Erdos272PairDensities

end

section

/- Common monotonic bounds for an accepted box and the family it contains. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272ScoreGeometry
open OpenProofs.Lib.Erdos272ParamValues OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272Chart
open OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272StepCaps

namespace OpenProofs.Lib.Erdos272BoxBounds

def starSize272 (N c X Z : Nat) : ℚ := normalized272 N c*normalized272 N (N-c-max X (2*Z))

theorem scalarParabola272 {t a b m : ℚ} (at' : a≤ t) (tb : t≤ b) :
    let u := min b (max a (m/2)); t*(m-t)≤ u*(m-u) := by
  by_cases low : b≤ m/2
  · rw [min_eq_left (low.trans (le_max_right ..))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr tb) (show 0≤ m-t-b by linarith)]
  by_cases high : m/2≤ a
  · rw [max_eq_left high,min_eq_right (at'.trans tb)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr at') (show 0≤ t+a-m by linarith)]
  rw [max_eq_right (le_of_not_ge high),min_eq_right (le_of_not_ge low)]
  nlinarith only [sq_nonneg (t-m/2)]

theorem shiftAndRoom272 {N c br k X Y Z W} {F} (hn : 0< N) (hard : HardFamily272 N c F)
    (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z) :
    let q := rationalBox272 b
    0≤ shiftQ272 q ∧ shiftQ272 q≤ normalized272 N (max X (2*Z)) ∧
    normalized272 N (max X (2*Z))≤ normalized272 N (N-c) ∧ remainingLoQ272 q≤ normalized272 N (N-c) ∧
    normalized272 N (N-c)≤ remainingHiQ272 q ∧ remainingHiQ272 q=1-q.tLoQ272 := by
  let q := rationalBox272 b
  have cc := (mem_Icc.mp hard.centerIn272).2
  have t := i.tLoPhysical272
  have tl := normAtMostOne272 hn cc
  have hi : remainingHiQ272 q=1-q.tLoQ272 := max_eq_right (sub_nonneg.mpr (t.trans tl))
  have rem := normRem272 hn cc
  have xx : 0≤ q.xLoQ272 := by dsimp [q,rationalBox272,boxUnit272]; positivity
  have mul := mul_le_mul_of_nonneg_left i.zLoPhysical272 (by norm_num : (0:ℚ)≤2)
  refine ⟨xx.trans (le_max_left ..),?_,normLe272 (chartShiftFits272 a),?_,?_,hi⟩
  · rw [normMax272,normProduct272,Nat.cast_ofNat]
    exact max_le_max i.xLoPhysical272 mul
  · apply max_le (normPos272 ..)
    rw [rem]; linarith only [i.tHiPhysical272]
  · rw [rem,hi]; linarith only [t]

theorem shiftedStarBox272 {N c br k X Y Z W} {F} (hn : 0< N) (hard : HardFamily272 N c F)
    (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z) :
    let q := rationalBox272 b
    starSize272 N c X Z+q.tLoQ272*max 0 (normalized272 N X-shiftQ272 q)≤ starAreaQ272 br q := by
  let q := rationalBox272 b
  let t := normalized272 N c
  let r := normalized272 N (N-c)
  let h := normalized272 N (max X (2*Z))
  let s := shiftQ272 q
  obtain ⟨s₀,sh,hr,_,rR,_⟩ := shiftAndRoom272 hn hard a i
  have t₀ : 0≤ t := normPos272 ..
  have t₁ : t≤1 := normAtMostOne272 hn (mem_Icc.mp hard.centerIn272).2
  have lo : q.tLoQ272≤ t := i.tLoPhysical272
  have hi : t≤ q.tHiQ272 := i.tHiPhysical272
  have re : r=1-t := normRem272 hn (mem_Icc.mp hard.centerIn272).2
  have shift : normalized272 N (N-c-max X (2*Z))=r-h := by
    dsimp [r,h,normalized272]; rw [Nat.cast_sub (chartShiftFits272 a),sub_div]
  have Hx : normalized272 N X≤ h := normLe272 (le_max_left ..)
  have hh : max 0 (normalized272 N X-s)≤ h-s := max_le (sub_nonneg.mpr sh) (sub_le_sub_right Hx s)
  have corr := mul_le_mul lo hh (le_max_left ..) t₀
  have base : starSize272 N c X Z+q.tLoQ272*max 0 (normalized272 N X-s)≤ t*(r-s) := by
    change t*normalized272 N (N-c-max X (2*Z))+_≤_
    rw [shift]; linarith only [corr]
  apply base.trans
  unfold starAreaQ272
  split
  · have m : max 0 (1-s)=1-s := max_eq_right (by change s≤ h at sh; change h≤ r at hr; linarith only [sh,hr,re,t₀])
    let u := min q.tHiQ272 (max q.tLoQ272 ((1-s)/2))
    have u₀ : 0≤ u := le_min (t₀.trans hi) (le_trans (by have := normPos272 N (N-c); change s≤ h at sh; change h≤ r at hr; linarith only [sh,hr,re,t₀] : 0≤(1-s)/2) (le_max_right ..))
    have eq := scalarParabola272 (m:=1-s) lo hi
    have upper := mul_le_mul_of_nonneg_left (le_max_right 0 (1-s-u)) u₀
    change _≤(min _ (max _ ((max 0 (1-s))/2)))*_
    rw [m]
    change _≤ u*max 0 (1-s-u)
    change t*(1-s-t)≤ u*(1-s-u) at eq
    rw [re]
    linarith only [eq,upper]
  · have tt := mul_le_mul hi (le_trans (sub_le_sub_right rR s) (le_max_right 0 _))
      (sub_nonneg.mpr (sh.trans hr)) (t₀.trans hi)
    exact tt

theorem starBox272 {N c br k X Y Z W} {F} (hn : 0< N) (hard : HardFamily272 N c F)
    (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z) :
    starSize272 N c X Z≤ starAreaQ272 br (rationalBox272 b) := by
  have r := shiftedStarBox272 hn hard a i
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by dsimp [rationalBox272,boxUnit272]; positivity) (le_max_left ..))) r

end OpenProofs.Lib.Erdos272BoxBounds

end

section

/- The witness selected by a leaf misses at least its three claimed pair amounts. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272SideCosts OpenProofs.Lib.Erdos272Selected OpenProofs.Lib.Erdos272LossValues
open OpenProofs.Lib.Erdos272PairDensities OpenProofs.Lib.Erdos272ParamValues OpenProofs.Lib.Erdos272BoxBounds
open OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272ScoreGeometry OpenProofs.Lib.Erdos272Population

namespace OpenProofs.Lib.Erdos272BoxSelected

def selectedWidth272 (useTwo : Bool) (q : RationalBox272) :=
  if useTwo then remainingLoQ272 q/2+q.zLoQ272 else max q.xLoQ272 q.yLoQ272

theorem boxNonneg272 (b : OpenProofs.Lib.Erdos272CertDefs.CertBox272) :
    let q := rationalBox272 b
    0≤ q.tLoQ272 ∧ 0≤ q.xLoQ272 ∧ 0≤ q.yLoQ272 ∧ 0≤ q.zLoQ272 := by
  dsimp only [rationalBox272,boxUnit272]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

theorem actualSelected272 {N c br k X Y Z W : Nat} {F} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z)
    (useTwo : Bool) (legal : useTwo=true → br=5) :
    ∃ B∈outerAP272 F c,lowerAmounts272
      (singleAmount272 (rationalBox272 b).tLoQ272 (selectedWidth272 useTwo (rationalBox272 b)))
      (amounts272 (missedSets272 N c B) N c) error272 := by
  let q := rationalBox272 b
  let w := selectedWidth272 useTwo q
  have nz : 0< N := by omega
  have n : (0:ℚ)< N := by exact_mod_cast nz
  obtain ⟨t₀,x₀,y₀,z₀⟩ := boxNonneg272 b
  have w₀ : 0≤ w := by
    dsimp only [w,selectedWidth272]; split
    · exact add_nonneg (div_nonneg (le_max_left ..) (by norm_num)) z₀
    · exact x₀.trans (le_max_left ..)
  have finish (B : Finset Nat) (hb : B∈outerAP272 F c) (right : B⊆Icc (c+1) N)
      (m : w*(N:ℚ)≤(↑(N-c-#B):ℚ)+1) : lowerAmounts272 (singleAmount272 q.tLoQ272 w)
        (amounts272 (missedSets272 N c B) N c) error272 := by
    obtain ⟨l,r,x⟩ := selectedDensities272 hn hard.centerIn272 right w₀ m
    have sq := pow_le_pow_left₀ t₀ i.tLoPhysical272 2
    exact ⟨(div_le_div_of_nonneg_right sq (by norm_num : (0:ℚ)≤2)).trans l,r,
      (mul_le_mul_of_nonneg_right i.tLoPhysical272 w₀).trans x⟩
  cases useTwo with
  | false =>
    obtain ⟨B,hb,inside,h⟩ := intervalSelected272 hf hard a.chartOne272
    refine ⟨B,hb,finish B hb inside ?_⟩
    have cap := (max_le_max i.xLoPhysical272 i.yLoPhysical272).trans_eq (normMax272 N X Y).symm
    have lim := mul_le_mul_of_nonneg_right cap n.le
    rw [normNatural272 nz] at lim
    have real : (↑(max X Y):ℚ)≤↑(N-c-#B) := by exact_mod_cast h
    change max q.xLoQ272 q.yLoQ272*(N:ℚ)≤(↑(N-c-#B):ℚ)+1
    linarith only [lim,real]
  | true =>
    have br₅ := legal rfl
    obtain ⟨_,_,_,two⟩ := a
    subst br
    cases two with
    | aligned272 axis =>
      obtain ⟨B,hb,inside,h⟩ := stepTwoSelected272 hf hard axis
      refine ⟨B,hb,finish B hb inside ?_⟩
      have re := normRem272 nz (mem_Icc.mp hard.centerIn272).2
      have r : remainingLoQ272 q≤ normalized272 N (N-c) := max_le (normPos272 ..) (by rw [re]; linarith only [i.tHiPhysical272])
      have rt := mul_le_mul_of_nonneg_right r n.le
      have zt := mul_le_mul_of_nonneg_right i.zLoPhysical272 n.le
      rw [normNatural272 nz] at rt zt
      change (remainingLoQ272 q/2+q.zLoQ272)*(N:ℚ)≤(↑(N-c-#B):ℚ)+1
      linarith only [h,rt,zt]

theorem chosenAlsoKilled272 {N c : Nat} {F : Finset (Finset Nat)} {B : Finset Nat} (hb : B∈outerAP272 F c)
    {g : PairAmounts272} {e : ℚ} (h : lowerAmounts272 g (amounts272 (missedSets272 N c B) N c) e) :
    lowerAmounts272 g (amounts272 (killedSets272 N c F) N c) e := by
  classical
  obtain ⟨f,off,_⟩ := mem_filter.mp hb
  exact ⟨h.1.trans (add_le_add (killedContains272 f off 0) le_rfl),
    h.2.1.trans (add_le_add (killedContains272 f off 1) le_rfl),
    h.2.2.trans (add_le_add (killedContains272 f off 2) le_rfl)⟩

end OpenProofs.Lib.Erdos272BoxSelected

end

section

/- The step-two area in each of the three interval cases. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Chart
open OpenProofs.Lib.Erdos272NormalizedAxis OpenProofs.Lib.Erdos272ScoreGeometry OpenProofs.Lib.Erdos272ParamValues
open OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272CapAlgebra OpenProofs.Lib.Erdos272ChainCap
open OpenProofs.Lib.Erdos272Area OpenProofs.Lib.Erdos272BoxBounds OpenProofs.Lib.Erdos272FrameFamily
open OpenProofs.Lib.Erdos272Frame OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Progressions

namespace OpenProofs.Lib.Erdos272SecondBox

theorem secondBoxCap272 {N c br k X Y Z W} {F} (hn : 10^124≤ N) (hf : IsArithInterSet N F) (hard : HardFamily272 N c F)
    (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z) :
    density272 N #(slice272 (outerAP272 F c) 2)≤ secondAreaQ272 br b.lifted272 (rationalBox272 b)+error272 := by
  let q := rationalBox272 b
  let Q := outerAP272 F c
  let r := normalized272 N (N-c)
  let R := remainingHiQ272 q/2
  let v := normalized272 N k
  have n : 0< N := by omega
  have np : (0:ℚ)< N := by exact_mod_cast n
  have pos : 0≤ q.lenLoQ272 := by dsimp [q,rationalBox272,boxUnit272]; positivity
  obtain ⟨_,_,_,_,room,_⟩ := shiftAndRoom272 n hard a i
  have rh : r/2≤ R := by dsimp [r,R]; linarith only [room]
  have kv : q.lenLoQ272≤ v := i.lenLoPhysical272
  have common := offUnitCap272 (d:=2) (lo:=0) hn hf hard size a (by decide) (fun _ _ => Nat.zero_le _)
  simp only [Nat.sub_zero,normalized272,div_self np.ne',Nat.cast_ofNat] at common
  have cases := a.chartTwo272
  cases cases with
  | opposite272 =>
    apply common.trans (add_le_add _ le_rfl)
    exact chainMono272 pos (by norm_num) kv le_rfl
  | absent272 no =>
    have zero : slice272 Q 2=∅ := eq_empty_iff_forall_notMem.mpr (fun S h => no S (mem_filter.mp h).1 (mem_filter.mp h).2)
    change density272 N #(slice272 Q 2)≤0+error272
    rw [zero,card_empty]; dsimp [density272,error272]; norm_num
  | aligned272 axis =>
    have physical := offUnitCap272 (d:=2) (lo:=c) hn hf hard size a (by decide) (fun S hs => by
      rw [(axis.axisPositions272 S hs).1]; omega)
    have chain := chainMono272 pos (show 0≤ r/2 by dsimp [r,normalized272]; positivity) kv rh
    have cp : density272 N #(slice272 Q 2)≤ chainCap272 q.lenLoQ272 R+error272 := physical.trans (add_le_add chain le_rfl)
    change _≤(if b.lifted272 then min (chainCap272 q.lenLoQ272 R) _ else _)+error272
    by_cases lift : b.lifted272=true
    · rw [if_pos lift,←min_add_add_right]; apply le_min cp
      have area := normalizedAxis272 hn axis (by decide)
      have x := i.zHiPhysical272 lift
      have gap := axis.axisFrame272.frameGap272
      have len := axis.axisFrame272.frameRightLen272
      have nw : normalized272 N W+max q.lenLoQ272 q.zLoQ272≤ R := by
        have total : normalized272 N (((N-c)/2)*2)≤ r := normLe272 (Nat.div_mul_le_self ..)
        have frac : normalized272 N ((N-c)/2)≤ r/2 := by
          rw [Nat.mul_comm,normProduct272,Nat.cast_ofNat] at total; linarith only [total]
        have wk : normalized272 N W+v≤ R := by rw [←normSum272]; exact (normLe272 (by omega)).trans (frac.trans rh)
        have wz : normalized272 N W+normalized272 N Z≤ R := by rw [←normSum272]; exact (normLe272 (by omega)).trans (frac.trans rh)
        rw [add_max]; exact max_le (by linarith only [wk,kv]) (by linarith only [wz,i.zLoPhysical272])
      have y : normalized272 N W≤ max 0 (R-max q.lenLoQ272 q.zLoQ272) := le_trans (by linarith only [nw]) (le_max_right ..)
      have cap := max_le_max_left 0 (show r/2-v≤ R-q.lenLoQ272 by linarith only [rh,kv])
      exact area.trans (add_le_add (clippedAreaMono272 (normPos272 N Z) (normPos272 N W) (le_max_left ..) x y cap) le_rfl)
    · rwa [if_neg lift]

end OpenProofs.Lib.Erdos272SecondBox

end

section

/- Normalized census inequalities for one step, before selecting the best cap. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272ParamValues
open OpenProofs.Lib.Erdos272StepCaps OpenProofs.Lib.Erdos272CapAlgebra OpenProofs.Lib.Erdos272ChainCap
open OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Census
open OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Progressions
open OpenProofs.Lib.Erdos272ScoreGeometry OpenProofs.Lib.Erdos272NormalizedAxis OpenProofs.Lib.Erdos272BoxBounds
open OpenProofs.Lib.Erdos272LengthOptimize OpenProofs.Lib.Erdos272StepTail OpenProofs.Lib.Erdos272Facing

namespace OpenProofs.Lib.Erdos272NormalizedSteps

def popStep272 (N : Nat) (C : Finset (Finset Nat)) (d : Nat) := density272 N #(slice272 C d)

theorem popBalance272 (N c d : Nat) (F : Finset (Finset Nat)) : popStep272 N (allProg272 F c) d=
    popStep272 N (centerNontriv272 F c) d+popStep272 N (outerAP272 F c) d := by
  unfold popStep272 density272
  rw [sliceBalance272,Nat.cast_add,add_div]

theorem divisionScale272 (N a b : Nat) (q : ℚ) :
    normalized272 N a*normalized272 N b/q*(N:ℚ)^2=(a:ℚ)*b/q ∨ N=0 := by
  by_cases n : N=0
  · exact Or.inr n
  left; unfold normalized272; field_simp [show (N:ℚ)≠0 by exact_mod_cast n]

theorem smallLinear272 {N : Nat} (hn : 10^124≤ N) {n : ℚ} (v : n≤10^12*((N:ℚ)+1)) :
    n/(N:ℚ)^2≤ error272 :=
  (div_le_div_of_nonneg_right v (sq_nonneg (N:ℚ))).trans (lineDensity272 hn)

theorem starNormalized272 {N c br k X Y Z W d : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) (hd : 0< d) :
    popStep272 N (centerNontriv272 F c) d≤ starSize272 N c X Z/(d:ℚ)^2+error272 := by
  have n : 0< N := by omega
  have cap := starStepCap272 hf hard size a hd
  have eq := (divisionScale272 N c (N-c-max X (2*Z)) ((d:ℚ)^2)).resolve_right n.ne'
  change starSize272 N c X Z/(d:ℚ)^2*(N:ℚ)^2=_ at eq
  rw [←eq,add_assoc] at cap
  have b := normalizeUpper272 n cap
  have dn : (1:ℚ)≤ d := by exact_mod_cast hd
  have nn := Nat.cast_nonneg (α:=ℚ) N
  have er := div_le_self (show 0≤3*(N:ℚ) by positivity) dn
  exact b.trans (add_le_add le_rfl (smallLinear272 hn (by linarith only [er,nn])))

theorem offGlobal272 {N c br k X Y Z W d : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) (hd : 0< d) :
    popStep272 N (outerAP272 F c) d≤ chainCap272 (normalized272 N k) (1/(d:ℚ))+error272 := by
  have n : (0:ℚ)< N := by exact_mod_cast (show 0< N by omega)
  simpa only [Nat.sub_zero,normalized272,div_self n.ne',popStep272] using
    offUnitCap272 (d:=d) (lo:=0) hn hf hard size a hd (fun _ _ => Nat.zero_le _)

theorem allAbsolute272 {N c d : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (hd : 0< d) :
    popStep272 N (allProg272 F c) d≤1/(4*(d:ℚ)^2)+error272 := by
  classical
  let A := slice272 (allProg272 F c) d
  have n : 0< N := by omega
  have cap := fixedOn272 (C:=A) (k:=0) (a:=0) hf hard size hd (filter_subset ..)
    (fun S h => ⟨(mem_filter.mp h).2,Nat.zero_le _,Nat.zero_le _⟩)
  simp only [Nat.sub_zero,Nat.cast_zero,zeroLength272 (show 0≤(N:ℚ)/d by positivity)] at cap
  have sc : ((N:ℚ)/d)^2/4=1/(4*(d:ℚ)^2)*(N:ℚ)^2 := by ring
  rw [sc,add_assoc] at cap
  have dn : (1:ℚ)≤ d := by exact_mod_cast hd
  have nn := Nat.cast_nonneg (α:=ℚ) N
  have e := div_le_self nn dn
  exact (normalizeUpper272 n cap).trans (add_le_add le_rfl (smallLinear272 hn (by linarith only [e,nn])))

theorem jointNormalized272 {N c br k X Y Z W d : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) (hd : 0< d) {b}
    (i : PhysicalBox272 b N c k X Y Z) :
    popStep272 N (allProg272 F c) d≤ jointAreaQ272 (rationalBox272 b) d+error272 := by
  let q := rationalBox272 b
  let s := shiftQ272 q
  let H := max X (2*Z)
  let h := normalized272 N H
  let v := normalized272 N k
  let M := 1/(d:ℚ)
  have n : 0< N := by omega
  have rn : (0:ℚ)< N := by exact_mod_cast n
  have u := normNatural272 n k; have w := normNatural272 n H
  have cap := jointStepCap272 hf hard size a hd
  have normalized := capRescale272 (k:=k) (m:=N) (d:=d) n
  rw [show normalized272 N N=1 from div_self rn.ne'] at normalized
  rw [normalized] at cap
  have x : (v-h/d)*(N:ℚ)=(k:ℚ)-(H:ℚ)/d := by rw [sub_mul,div_mul_eq_mul_div,u,w]
  have xx : (max 0 (v-h/d))*(N:ℚ)=max 0 ((k:ℚ)-(H:ℚ)/d) := by rw [max_mul_of_nonneg _ _ rn.le,zero_mul,x]
  have square := congrArg (fun p : ℚ => p^2/2) xx
  have e : popStep272 N (allProg272 F c) d≤ jointCap272 v M (h/d)+error272 := by
    have bound : (↑(#(slice272 (allProg272 F c) d)):ℚ)≤ jointCap272 v M (h/d)*(N:ℚ)^2+((N:ℚ)/d+2*k+2) := by
      change _≤ chainCap272 v M*(N:ℚ)^2+_+_+_+_ at cap
      unfold jointCap272; linarith only [square,cap]
    have kcap := a.chartOne272.axisFrame272.frameLeftLen272
    simp only [Nat.div_one] at kcap
    have kn : (k:ℚ)≤ N := by exact_mod_cast (show k≤ N by omega)
    have dn := div_le_self rn.le (show (1:ℚ)≤ d by exact_mod_cast hd)
    exact (normalizeUpper272 n bound).trans (add_le_add le_rfl (smallLinear272 hn (by linarith only [kn,dn,rn.le])))
  obtain ⟨s₀,sh,_,_,_,_⟩ := shiftAndRoom272 n hard a i
  have small := div_le_div_of_nonneg_right sh (Nat.cast_nonneg (α:=ℚ) d)
  have sq := pow_le_pow_left₀ (le_max_left 0 (v-h/d)) (max_le_max_left 0 (by linarith only [small] : v-h/d≤ v-s/d)) 2
  have mono : jointCap272 v M (h/d)≤ jointCap272 v M (s/d) := by unfold jointCap272; linarith only [sq]
  have lo : 0≤ q.lenLoQ272 := by dsimp [q,rationalBox272,boxUnit272]; positivity
  have endpoint := endpointsJoint272 (M:=M) lo (div_nonneg s₀ (Nat.cast_nonneg (α:=ℚ) d)) i.lenLoPhysical272 i.lenHiPhysical272
  exact e.trans (add_le_add (mono.trans endpoint) le_rfl)

end OpenProofs.Lib.Erdos272NormalizedSteps

end

section

/- Lower bounds on the killed pairs in each accepted box, using the actual interval count. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272SideCosts OpenProofs.Lib.Erdos272BoxSelected OpenProofs.Lib.Erdos272LossValues
open OpenProofs.Lib.Erdos272PairDensities OpenProofs.Lib.Erdos272ParamValues OpenProofs.Lib.Erdos272BoxBounds
open OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272ScoreGeometry OpenProofs.Lib.Erdos272Population
open OpenProofs.Lib.Erdos272NormalizedSteps OpenProofs.Lib.Erdos272WitnessRates

namespace OpenProofs.Lib.Erdos272BoxKilled

def rightFloor272 (br : Nat) (q : RationalBox272) (v : ℚ) :=
  (1-pairRate272 br)*(v+(q.xLoQ272^2+q.yLoQ272^2)/2)+pairRate272 br*(remainingLoQ272 q)^2/2
def crossFloor272 (br : Nat) (q : RationalBox272) :=
  q.tLoQ272*(crossingRate272 br*remainingLoQ272 q+(1-crossingRate272 br)*(q.xLoQ272+q.yLoQ272))

theorem killedFormula272 {N c br k X Y Z W} {F} (a : Chart272 F N c br k X Y Z W) (q : RationalBox272) (v : ℚ) :
    let hit := singleAmount272 q.tLoQ272 (selectedWidth272 true q)
    killedAmount272 br q v =
      ⟨q.tLoQ272^2/2,if br=5 then max (rightFloor272 br q v) hit.rightAmount272 else rightFloor272 br q v,
        if br=5 then max (crossFloor272 br q) hit.crossAmount272 else crossFloor272 br q⟩ := by
  obtain ⟨_,_,_,two⟩ := a
  cases two <;> norm_num [killedAmount272,selectedWidth272,rightFloor272,crossFloor272,pairRate272,
    crossingRate272,singleAmount272] <;> ring_nf
  trivial

theorem boxKilled272 {N c br k X Y Z W : Nat} {F} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z) :
    lowerAmounts272 (killedAmount272 br (rationalBox272 b) (popStep272 N (outerAP272 F c) 1))
      (amounts272 (killedSets272 N c F) N c) error272 := by
  let q := rationalBox272 b
  let f := popStep272 N (outerAP272 F c) 1
  let K := amounts272 (killedSets272 N c F) N c
  let r := normalized272 N (N-c)
  let l := pairRate272 br
  let v := crossingRate272 br
  obtain ⟨t₀,x₀,y₀,_⟩ := boxNonneg272 b
  obtain ⟨l₀,l₁,v₀,v₁⟩ := rates272 br
  have rLo := (shiftAndRoom272 (by omega) hard a i).2.2.2.1
  have r₀ : 0≤ remainingLoQ272 q := le_max_left ..
  have xx := pow_le_pow_left₀ x₀ i.xLoPhysical272 2
  have yy := pow_le_pow_left₀ y₀ i.yLoPhysical272 2
  have rr := pow_le_pow_left₀ r₀ rLo 2
  obtain ⟨right,cross⟩ := normalizedRates272 hn hard a
  have y := mul_le_mul_of_nonneg_left (add_le_add xx yy) (sub_nonneg.mpr l₁)
  have z := mul_le_mul_of_nonneg_left rr l₀
  have right' : rightFloor272 br q f≤ K.rightAmount272+error272 := by
    change (1-l)*(f+(_+_)/2)+l*r^2/2≤ K.rightAmount272+error272 at right
    unfold rightFloor272; linarith only [y,z,right]
  have cross' : crossFloor272 br q≤ K.crossAmount272+error272 := by
    let X₀ := q.xLoQ272+q.yLoQ272
    let Y₀ := normalized272 N X+normalized272 N Y
    have p := mul_le_mul_of_nonneg_left rLo v₀
    have h := mul_le_mul_of_nonneg_left (add_le_add i.xLoPhysical272 i.yLoPhysical272) (sub_nonneg.mpr v₁)
    have m := mul_le_mul i.tLoPhysical272 (add_le_add p h)
      (add_nonneg (mul_nonneg v₀ r₀) (mul_nonneg (sub_nonneg.mpr v₁) (add_nonneg x₀ y₀))) (normPos272 N c)
    exact m.trans cross
  obtain ⟨A,ha,selected⟩ := actualSelected272 hn hf hard a i false (by intro h; contradiction)
  have left := (chosenAlsoKilled272 ha selected).1
  rw [killedFormula272 a]
  by_cases B : br=5
  · obtain ⟨T,ht,marked⟩ := actualSelected272 hn hf hard a i true (fun _ => B)
    have hit := chosenAlsoKilled272 ht marked
    simp only [if_pos B]
    exact ⟨left,max_le right' hit.2.1,max_le cross' hit.2.2⟩
  · simp only [if_neg B]
    exact ⟨left,right',cross'⟩

end OpenProofs.Lib.Erdos272BoxKilled

end

section

/- Every step from three through eleven satisfies its box cap. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272ParamValues
open OpenProofs.Lib.Erdos272StepCaps OpenProofs.Lib.Erdos272CapAlgebra OpenProofs.Lib.Erdos272ChainCap
open OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Census
open OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Progressions
open OpenProofs.Lib.Erdos272ScoreGeometry OpenProofs.Lib.Erdos272NormalizedAxis OpenProofs.Lib.Erdos272BoxBounds
open OpenProofs.Lib.Erdos272NormalizedSteps OpenProofs.Lib.Erdos272StepTail OpenProofs.Lib.Erdos272Facing
open OpenProofs.Lib.Erdos272AreaTotals

namespace OpenProofs.Lib.Erdos272StepBoxCaps

theorem minBounds272 {f a b e : ℚ} (l : f≤ a+e) (r : f≤ b+e) : f≤ min a b+e := by
  rw [←min_add_add_right]; exact le_min l r

theorem physicalOdd272 {N c br k X Y Z W : Nat} {F} (a : Chart272 F N c br k X Y Z W) : br%2=1 := by
  obtain ⟨_,_,_,two⟩ := a; cases two <;> rfl

theorem boxStarAt272 {N c br k X Y Z W d : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) (hd : 0< d) {b}
    (i : PhysicalBox272 b N c k X Y Z) :
    popStep272 N (centerNontriv272 F c) d≤ starAreaQ272 br (rationalBox272 b)/(d:ℚ)^2+error272 :=
  (starNormalized272 hn hf hard size a hd).trans (add_le_add (div_le_div_of_nonneg_right
    (starBox272 (by omega) hard a i) (sq_nonneg _)) le_rfl)

theorem outerStepBox272 {N c br k X Y Z W d : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) (hd : 0< d) {b}
    (i : PhysicalBox272 b N c k X Y Z) :
    popStep272 N (outerAP272 F c) d≤ chainCap272 (rationalBox272 b).lenLoQ272 (1/(d:ℚ))+error272 :=
  (offGlobal272 hn hf hard size a hd).trans (add_le_add
    (chainMono272 (by dsimp [rationalBox272,boxUnit272]; positivity) (by positivity) i.lenLoPhysical272 le_rfl) le_rfl)

theorem stepBoxCap272 {N c br k X Y Z W d : Nat} {F : Finset (Finset Nat)} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (face : facesRight272 c F) (a : Chart272 F N c br k X Y Z W)
    (hd : 0< d) {b} (i : PhysicalBox272 b N c k X Y Z) :
    popStep272 N (allProg272 F c) d≤
      stepAreaQ272 br (rationalBox272 b) (starAreaQ272 br (rationalBox272 b)) d+2*error272 := by
  classical
  let q := rationalBox272 b
  let P := centerNontriv272 F c
  let Q := outerAP272 F c
  let V := popStep272 N (allProg272 F c) d
  let C := chainCap272 q.lenLoQ272 (1/(d:ℚ))
  let R := remainingHiQ272 q
  let H := starAreaQ272 br q
  let ordinary := if br/2==0 && d%2==0 then C else max C (H/(d:ℚ)^2+chainCap272 q.lenLoQ272 (R/d))
  have er : 0≤ error272 := by norm_num [error272]
  have sum : V=popStep272 N P d+popStep272 N Q d := popBalance272 ..
  have off := outerStepBox272 hn hf hard size a hd i
  have gone (e : slice272 P d=∅) : V=popStep272 N Q d := by rw [sum]; simp [popStep272,density272,e]
  have guard : (br/2==2 || br%2==1)=true := by simp [physicalOdd272 a]
  have before : V≤ ordinary+2*error272 := by
    dsimp only [ordinary]
    split
    · rename_i e
      obtain ⟨bb,even⟩ := Bool.and_eq_true_iff.mp e
      rw [gone (evenSliceEmpty272 hf hard size a (by simpa using bb) (by simpa using even))]
      change popStep272 N Q d≤ C+error272 at off
      linarith only [off,er]
    · rcases (slice272 P d).eq_empty_or_nonempty with empty|star
      · rw [gone empty]
        apply le_trans _ (add_le_add (le_max_left ..) le_rfl)
        change popStep272 N Q d≤ C+error272 at off
        linarith only [off,er]
      · have low := alignmentFromStar272 hf hard size face star
        have ob := offUnitCap272 hn hf hard size a hd low
        have room := (shiftAndRoom272 (by omega) hard a i).2.2.2.2.1
        have c₀ : 0≤ q.lenLoQ272 := by dsimp [q,rationalBox272,boxUnit272]; positivity
        have cap := chainMono272 c₀ (show 0≤ normalized272 N (N-c)/d by dsimp [normalized272]; positivity)
          i.lenLoPhysical272 (div_le_div_of_nonneg_right room (Nat.cast_nonneg (α:=ℚ) d))
        have sb := boxStarAt272 hn hf hard size a hd i
        rw [sum]
        apply le_trans _ (add_le_add (le_max_right ..) le_rfl)
        change popStep272 N Q d≤_ at ob
        change popStep272 N P d≤ H/(d:ℚ)^2+_ at sb
        linarith only [sb,ob,cap]
  change V≤ stepAreaQ272 br q H d+_
  unfold stepAreaQ272
  simp only [guard,ite_true,Nat.cast_mul,←sq]
  by_cases opt : br==5
  · rw [if_pos opt]
    have jo := jointNormalized272 hn hf hard size a hd i
    have abs := allAbsolute272 hn hf hard size hd
    have eq : (4:ℚ)*d*d=4*(d:ℚ)^2 := by ring
    rw [Nat.cast_ofNat,eq]
    apply minBounds272 (minBounds272 before _) _
    · change V≤ jointAreaQ272 q d+error272 at jo
      linarith only [jo,er]
    · change V≤1/(4*(d:ℚ)^2)+error272 at abs
      linarith only [abs,er]
  · rw [if_neg opt]; exact before

end OpenProofs.Lib.Erdos272StepBoxCaps

end

section

/- Replacing the measured interval count by the box cap costs at most their difference. -/

open OpenProofs.Lib.Erdos272LossValues OpenProofs.Lib.Erdos272SideCosts OpenProofs.Lib.Erdos272Chart
open OpenProofs.Lib.Erdos272WitnessRates OpenProofs.Lib.Erdos272BoxKilled OpenProofs.Lib.Erdos272ParamValues
open OpenProofs.Lib.Erdos272BoxSelected OpenProofs.Lib.Erdos272PairDensities

namespace OpenProofs.Lib.Erdos272LossTransfer

def tripCost272 (t : ℚ) (w k j : PairAmounts272) :=
  sideCost272 t w.leftAmount272 k.leftAmount272 j.leftAmount272+
  sideCost272 t w.rightAmount272 k.rightAmount272 j.rightAmount272+
  sideCost272 t w.crossAmount272 k.crossAmount272 j.crossAmount272

def tripMix272 (t : ℚ) (w k j : PairAmounts272) :=
  mixedAmount272 w.leftAmount272 k.leftAmount272 j.leftAmount272 t+
  mixedAmount272 w.rightAmount272 k.rightAmount272 j.rightAmount272 t+
  mixedAmount272 w.crossAmount272 k.crossAmount272 j.crossAmount272 t

def tripHalf272 (w k : PairAmounts272) :=
  min (1/2) w.leftAmount272*k.leftAmount272+min (1/2) w.rightAmount272*k.rightAmount272+
  min (1/2) w.crossAmount272*k.crossAmount272

theorem rightLipschitz272 (br : Nat) (q : RationalBox272) (a b : ℚ) :
    rightFloor272 br q a≤ rightFloor272 br q b+max 0 (a-b) := by
  obtain ⟨v₀,v₁,_,_⟩ := rates272 br
  have d := mul_le_mul_of_nonneg_left (le_max_right 0 (a-b)) (sub_nonneg.mpr v₁)
  have u := mul_le_mul_of_nonneg_right (sub_le_self (1:ℚ) v₀) (le_max_left 0 (a-b))
  unfold rightFloor272
  linarith only [d,u]

theorem boxLossChange272 {F N c br k X Y Z W} (g : Chart272 F N c br k X Y Z W) (q : RationalBox272) (a b : ℚ) :
    let A := killedAmount272 br q a; let B := killedAmount272 br q b
    A.leftAmount272=B.leftAmount272 ∧ A.rightAmount272≤ B.rightAmount272+max 0 (a-b) ∧ A.crossAmount272=B.crossAmount272 := by
  rw [killedFormula272 g q a,killedFormula272 g q b]
  dsimp only
  by_cases opt : br=5
  · simp only [if_pos opt,true_and,and_true]
    rw [←max_add_add_right]
    exact max_le_max (rightLipschitz272 br q a b) (le_add_of_nonneg_right (le_max_left ..))
  · simpa only [if_neg opt,true_and,and_true] using rightLipschitz272 br q a b

theorem mixTransfer272 {w t K J k j e d : ℚ} (w₀ : 0≤ w) (w₁ : w≤1) (t₀ : 0≤ t) (t₁ : t≤1)
    (jK : J≤ K) (ek : k≤ K+e+d) (ej : j≤ J+e) (e₀ : 0≤ e) (d₀ : 0≤ d) :
    mixedAmount272 w k j t≤ sideCost272 t w K J+e+d := by
  let l := min (t/2) w; let h := min (1-t/2) w
  obtain ⟨p₀,ph,h₁⟩ := sideCostBounds272 t₀ t₁ w₀
  have m : max k j≤ K+e+d := max_le ek (by linarith only [ej,jK,d₀])
  have f := mul_le_mul_of_nonneg_left m p₀
  have s := mul_le_mul_of_nonneg_left ej (sub_nonneg.mpr ph)
  have ee := mul_le_mul_of_nonneg_right (h₁.trans w₁) e₀
  have dd := mul_le_mul_of_nonneg_right ((ph.trans h₁).trans w₁) d₀
  rw [mixedAsCost272 t₁]
  unfold sideCost272
  linarith only [f,s,ee,dd]

theorem halfTransfer272 {w K k e d : ℚ} (w₀ : 0≤ w) (w₁ : w≤1) (ek : k≤ K+e+d) (e₀ : 0≤ e) (d₀ : 0≤ d) (J : ℚ) :
    min (1/2) w*k≤ sideCost272 1 w K J+e+d := by
  have p := le_min (by norm_num : (0:ℚ)≤1/2) w₀
  have u := (min_le_right (1/2:ℚ) w).trans w₁
  have a := mul_le_mul_of_nonneg_left ek p
  have b := mul_le_mul_of_nonneg_right u e₀
  have c := mul_le_mul_of_nonneg_right u d₀
  unfold sideCost272
  rw [show (1:ℚ)-1/2=1/2 by norm_num,sub_self,zero_mul,add_zero]
  linarith only [a,b,c]

theorem paidLoss272 {F N c br k X Y Z W} (g : Chart272 F N c br k X Y Z W) (q : RationalBox272)
    (hat actual : ℚ) {K J j w : PairAmounts272} {e t : ℚ}
    (bound : lowerAmounts272 (killedAmount272 br q actual) K e) (sp : lowerAmounts272 j J e)
    (sub : lowerAmounts272 J K 0) (wL : 0≤ w.leftAmount272 ∧ w.leftAmount272≤1)
    (wR : 0≤ w.rightAmount272 ∧ w.rightAmount272≤1) (wX : 0≤ w.crossAmount272 ∧ w.crossAmount272≤1)
    (t₀ : 0≤ t) (t₁ : t≤1) (e₀ : 0≤ e) :
    tripMix272 t w (killedAmount272 br q hat) j≤ tripCost272 t w K J+3*e+max 0 (hat-actual) ∧
    tripHalf272 w (killedAmount272 br q hat)≤ tripCost272 1 w K J+3*e+max 0 (hat-actual) := by
  let d := max 0 (hat-actual)
  obtain ⟨l,r,x⟩ := boxLossChange272 g q hat actual
  obtain ⟨a,b,c⟩ := bound
  obtain ⟨m,n,o⟩ := sp
  obtain ⟨u,v,z⟩ := sub
  simp only [add_zero] at u v z
  have lp := l.trans_le a
  have xp := x.trans_le c
  have rp : (killedAmount272 br q hat).rightAmount272≤ K.rightAmount272+e+d := by linarith only [b,r]
  have d₀ : 0≤ d := le_max_left ..
  have L := mixTransfer272 wL.1 wL.2 t₀ t₁ u (by simpa only [add_zero] using lp : _≤_+e+0) m e₀ le_rfl
  have R := mixTransfer272 wR.1 wR.2 t₀ t₁ v rp n e₀ d₀
  have C := mixTransfer272 wX.1 wX.2 t₀ t₁ z (by simpa only [add_zero] using xp : _≤_+e+0) o e₀ le_rfl
  have L' := halfTransfer272 wL.1 wL.2 (by simpa only [add_zero] using lp : _≤_+e+0) e₀ le_rfl J.leftAmount272
  have R' := halfTransfer272 wR.1 wR.2 rp e₀ d₀ J.rightAmount272
  have C' := halfTransfer272 wX.1 wX.2 (by simpa only [add_zero] using xp : _≤_+e+0) e₀ le_rfl J.crossAmount272
  unfold tripMix272 tripCost272 tripHalf272
  change _≤_+3*e+d ∧ _≤_+3*e+d
  exact ⟨by linarith only [L,R,C],by linarith only [L',R',C']⟩

end OpenProofs.Lib.Erdos272LossTransfer

end

section

/- The combined caps for the first two steps, including the shorter tree's optimizations. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272ParamValues
open OpenProofs.Lib.Erdos272StepCaps OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272FrameFamily
open OpenProofs.Lib.Erdos272Census OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Population
open OpenProofs.Lib.Erdos272ScoreGeometry OpenProofs.Lib.Erdos272NormalizedAxis OpenProofs.Lib.Erdos272BoxBounds
open OpenProofs.Lib.Erdos272NormalizedSteps OpenProofs.Lib.Erdos272StepTail OpenProofs.Lib.Erdos272SecondBox
open OpenProofs.Lib.Erdos272StepBoxCaps OpenProofs.Lib.Erdos272JointStart OpenProofs.Lib.Erdos272Area

namespace OpenProofs.Lib.Erdos272LowBox

theorem firstJointBox272 {N c br k X Y Z W : Nat} {F} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) {b}
    (i : PhysicalBox272 b N c k X Y Z) :
    let q := rationalBox272 b
    let h := starAreaQ272 br q; let s := shiftQ272 q; let m := max 0 (remainingHiQ272 q-q.lenLoQ272)
    let x := min q.xHiQ272 s; let u := if q.tLoQ272≤ min q.yHiQ272 m then min q.xHiQ272 (max x (max 0 (m-q.tLoQ272))) else x
    let C := popStep272 N (allProg272 F c) 1
    C≤ h+clippedArea272 x q.yHiQ272 m+max 0 (q.yHiQ272-q.tLoQ272)*max 0 (q.xHiQ272-s)+2*error272 ∧
      C≤ max 0 (h+clippedArea272 u q.yHiQ272 m-q.tLoQ272*max 0 (u-s))+2*error272 := by
  let q := rationalBox272 b
  let h := starAreaQ272 br q
  let s := shiftQ272 q
  let m := max 0 (remainingHiQ272 q-q.lenLoQ272)
  let x := normalized272 N X
  let P := centerNontriv272 F c
  let Q := outerAP272 F c
  have n : 0< N := by omega
  obtain ⟨s₀,_,_,_,room,_⟩ := shiftAndRoom272 n hard a i
  have y₀ : 0≤ q.yHiQ272 := by dsimp [q,rationalBox272,boxUnit272]; positivity
  have t₀ : 0≤ q.tLoQ272 := by dsimp [q,rationalBox272,boxUnit272]; positivity
  have m₀ : 0≤ m := le_max_left ..
  have xx := i.xHiPhysical272
  have caps := normalizedAxis272 hn a.chartOne272 (by decide)
  simp only [Nat.cast_one,div_one] at caps
  have len := max_le_max_left 0 (show normalized272 N (N-c)-normalized272 N k≤ remainingHiQ272 q-q.lenLoQ272 by
    linarith only [room,i.lenLoPhysical272])
  have up := clippedAreaMono272 (normPos272 N X) (normPos272 N Y) (le_max_left ..) le_rfl i.yHiPhysical272 len
  have qs : popStep272 N Q 1≤ clippedArea272 x q.yHiQ272 m+error272 := caps.trans (add_le_add up le_rfl)
  have ps := starNormalized272 hn hf hard size a (d:=1) (by decide)
  simp only [Nat.cast_one,one_pow,div_one] at ps
  have corr := shiftedStarBox272 n hard a i
  change starSize272 N c X Z+q.tLoQ272*max 0 (x-s)≤ h at corr
  have base : popStep272 N (allProg272 F c) 1≤ h+chargedArea272 x q.yHiQ272 m q.tLoQ272 s+2*error272 := by
    rw [popBalance272]; unfold chargedArea272
    change popStep272 N P 1≤_ at ps
    change popStep272 N P 1+popStep272 N Q 1≤_
    linarith only [ps,qs,corr]
  have coarse := chargeCoarse272 (t:=q.tLoQ272) (normPos272 N X) xx y₀ m₀ s₀
  have fine := chargeMaximum272 (normPos272 N X) xx y₀ m₀ t₀ s₀
  let x₀ := min q.xHiQ272 s
  let u := if q.tLoQ272≤ min q.yHiQ272 m then min q.xHiQ272 (max x₀ (max 0 (m-q.tLoQ272))) else x₀
  change chargedArea272 x q.yHiQ272 m q.tLoQ272 s ≤ chargedArea272 u q.yHiQ272 m q.tLoQ272 s at fine
  constructor
  · linarith only [coarse,base]
  · change _≤ max 0 (h+clippedArea272 u q.yHiQ272 m-q.tLoQ272*max 0 (u-s))+2*error272
    apply le_trans _ (add_le_add (le_max_right ..) le_rfl)
    unfold chargedArea272 at fine base
    linarith only [fine,base]

theorem lowBox272 {N c br k X Y Z W : Nat} {F} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) {b}
    (i : PhysicalBox272 b N c k X Y Z) :
    let q := rationalBox272 b; let A := allProg272 F c
    popStep272 N A 1+popStep272 N A 2≤
      lowAreaQ272 br q (starAreaQ272 br q) (firstAreaQ272 br q) (secondAreaQ272 br b.lifted272 q)+4*error272 := by
  let q := rationalBox272 b
  let h := starAreaQ272 br q
  let v := firstAreaQ272 br q
  let w := secondAreaQ272 br b.lifted272 q
  let P := centerNontriv272 F c
  let Q := outerAP272 F c
  let A := allProg272 F c
  have r₁ : popStep272 N Q 1≤ v+error272 := firstBoxCap272 hn hard a i
  have r₂ : popStep272 N Q 2≤ w+error272 := secondBoxCap272 hn hf hard size a i
  have p₁ := boxStarAt272 hn hf hard size a (d:=1) (by decide) i
  have p₂ := boxStarAt272 hn hf hard size a (d:=2) (by decide) i
  norm_num only [Nat.cast_one,one_pow,div_one,Nat.cast_ofNat,show (2:ℚ)^2=4 by norm_num] at p₁ p₂
  have er : 0≤ error272 := by norm_num [error272]
  have four : popStep272 N A 1≤ h+v+2*error272 := by
    rw [popBalance272]; change popStep272 N P 1+popStep272 N Q 1≤_; change popStep272 N P 1≤ h+_ at p₁; linarith only [p₁,r₁]
  have two : popStep272 N A 2≤ h/4+w+2*error272 := by
    rw [popBalance272]; change popStep272 N P 2+popStep272 N Q 2≤_; change popStep272 N P 2≤ h/4+_ at p₂; linarith only [p₂,r₂]
  change _≤ lowAreaQ272 br q h v w+_
  unfold lowAreaQ272
  split
  · split
    · rename_i odd
      have b₂ : popStep272 N A 2=popStep272 N Q 2 := by
        rw [popBalance272]; simp [popStep272,density272,Q,evenSliceEmpty272 hf hard size a (by simpa using odd) (by decide : 2%2=0)]
      change popStep272 N A 1+popStep272 N A 2≤_
      linarith only [four,b₂,r₂,er]
    · change popStep272 N A 1+popStep272 N A 2≤_; linarith only [four,two]
  · have ax := allAbsolute272 (d:=1) hn hf hard size (by decide)
    have ay := allAbsolute272 (d:=2) hn hf hard size (by decide)
    norm_num only [Nat.cast_one,one_pow,mul_one,Nat.cast_ofNat,show (4:ℚ)*2^2=16 by norm_num] at ax ay
    have j₁ := jointNormalized272 (d:=1) hn hf hard size a (by decide) i
    have j₂ := jointNormalized272 (d:=2) hn hf hard size a (by decide) i
    obtain ⟨c₁,c₂⟩ := firstJointBox272 hn hf hard size a i
    have extra {n z : ℚ} (e : n≤ z+error272) : n≤ z+2*error272 := by linarith only [e,er]
    have x := minBounds272 (minBounds272 (minBounds272 (extra ax) four) (minBounds272 c₁ c₂)) (extra j₁)
    have y := minBounds272 (minBounds272 (extra ay) two) (extra j₂)
    exact (add_le_add x y).trans_eq (by dsimp only; ring)

end OpenProofs.Lib.Erdos272LowBox

end

section

/- Interpreting raw leaf weights and pair charges as rational numbers. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272Values
open OpenProofs.Lib.Erdos272FracSound OpenProofs.Lib.Erdos272ParamValues OpenProofs.Lib.Erdos272ScoreGeometry
open OpenProofs.Lib.Erdos272AreaTotals OpenProofs.Lib.Erdos272LossValues OpenProofs.Lib.Erdos272LossTransfer
open OpenProofs.Lib.Erdos272WeightSound OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272ChartShift
open OpenProofs.Lib.Erdos272BoxBounds OpenProofs.Lib.Erdos272BoxSelected OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272PhysicalShift OpenProofs.Lib.Erdos272ShiftedSurplus OpenProofs.Lib.Erdos272Population

namespace OpenProofs.Lib.Erdos272LeafValues

def reading272 (t : Triple272) : PairAmounts272 := ⟨value272 t.leftVal272,value272 t.rightVal272,value272 t.crossVal272⟩

theorem leafWeights272 {F N c br k X Y Z W} (n : 0< N) (hf : IsArithInterSet N F) (hard : HardFamily272 N c F)
    (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z) (rid : Nat)
    (valid : (weights272 br rid (boxParam272 b)).valid272=true) :
    let t := (weights272 br rid (boxParam272 b)).bounds272; let w := reading272 t; let q := rationalBox272 b
    let beta := shiftFactor272 (shiftQ272 q) (remainingHiQ272 q)
    TripleRep272 t w ∧ modeTest272 (br/2==0) beta w.leftAmount272 w.rightAmount272 w.crossAmount272 ∧
    stepRestriction272 (br/2==0) beta N c (centerNontriv272 F c) := by
  let I := interpretBox272 b
  obtain ⟨l,r,s,test⟩ := validDet272 (shiftInterpret272 I) (remainingHiInterpret272 I) (declaredLegal272 valid)
  have h := shiftAndRoom272 n hard a i
  exact ⟨⟨representedValue272 l,representedValue272 r,representedValue272 s⟩,test,chartRestriction272 hf hard size n a h.1 h.2.1 h.2.2.2.2.1⟩

def tauValue272 (key : Nat) : ℚ := if key==0 then 0 else if key==1 then 1/2 else 17/20

theorem tauBounds272 (key : Nat) : 0≤ tauValue272 key ∧ tauValue272 key≤1 := by
  unfold tauValue272; split_ifs <;> norm_num

theorem tauInterpret272 (key : Nat) : Represents272 (if key==0 then zero272 else if key==1 then half272 else ratio272 17 20) (tauValue272 key) :=
  conditionalRep272 (p:=(key==0)=true) Iff.rfl zeroRep272 (conditionalRep272 (p:=(key==1)=true) Iff.rfl halfRep272 (literalRep272 17 (by decide)))

theorem selectedInterpret272 {p q} (i : BoxInterpretation272 p q) (useTwo : Bool) :
    TripleRep272 (if useTwo then single272 p (plus272 (over272 (rLo272 p) 2) p.zLo272) else single272 p (max272 p.xLo272 p.yLo272))
      (singleAmount272 q.tLoQ272 (selectedWidth272 useTwo q)) := by
  cases useTwo with
  | false => exact singleInterpret272 i (maxRep272 i.xLoRep272 i.yLoRep272)
  | true => exact singleInterpret272 i (plusRep272 (overRep272 (remainingLoInterpret272 i) (by decide)) i.zLoRep272)

theorem halfInterpret272 {U G w g} (u : TripleRep272 U w) (k : TripleRep272 G g) :
    let f (a b : CF272) := mul272 (min272 half272 a) b
    Represents272 (plus272 (plus272 (f U.leftVal272 G.leftVal272) (f U.rightVal272 G.rightVal272)) (f U.crossVal272 G.crossVal272)) (tripHalf272 w g) :=
  plusRep272 (plusRep272 (mulRep272 (minRep272 halfRep272 u.leftRep272) k.leftRep272)
    (mulRep272 (minRep272 halfRep272 u.rightRep272) k.rightRep272)) (mulRep272 (minRep272 halfRep272 u.crossRep272) k.crossRep272)

theorem mixInterpret272 {U G J T w g j t} (u : TripleRep272 U w) (k : TripleRep272 G g) (v : TripleRep272 J j) (h : Represents272 T t) :
    let f (a b c : CF272) := mixLoss272 a b c T
    Represents272 (plus272 (plus272 (f U.leftVal272 G.leftVal272 J.leftVal272) (f U.rightVal272 G.rightVal272 J.rightVal272))
      (f U.crossVal272 G.crossVal272 J.crossVal272)) (tripMix272 t w g j) :=
  plusRep272 (plusRep272 (mixedInterpret272 u.leftRep272 k.leftRep272 v.leftRep272 h)
    (mixedInterpret272 u.rightRep272 k.rightRep272 v.rightRep272 h)) (mixedInterpret272 u.crossRep272 k.crossRep272 v.crossRep272 h)

end OpenProofs.Lib.Erdos272LeafValues

end

section

/- The entire progression population satisfies the two leaf area bounds. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272ParamValues
open OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272FrameFamily OpenProofs.Lib.Erdos272Census
open OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Progressions
open OpenProofs.Lib.Erdos272ScoreGeometry OpenProofs.Lib.Erdos272NormalizedAxis OpenProofs.Lib.Erdos272BoxBounds
open OpenProofs.Lib.Erdos272NormalizedSteps OpenProofs.Lib.Erdos272StepTail OpenProofs.Lib.Erdos272Facing
open OpenProofs.Lib.Erdos272AreaTotals OpenProofs.Lib.Erdos272LowBox OpenProofs.Lib.Erdos272SecondBox
open OpenProofs.Lib.Erdos272StepBoxCaps OpenProofs.Lib.Erdos272APSharp OpenProofs.Lib.Erdos272Family

namespace OpenProofs.Lib.Erdos272AreaBoxTotal

theorem splitPopulation272 (N U : Nat) (C : Finset (Finset Nat)) (large : 11≤ U) (steps : ∀ S∈C,stride272 S∈Icc 1 U) :
    density272 N #C=popStep272 N C 1+popStep272 N C 2+
      (∑ d∈Icc (3:Nat) 11,popStep272 N C d)+∑ d∈Icc 12 U,popStep272 N C d := by
  classical
  have sum : #C=∑ d∈Icc 1 U,#(slice272 C d) := card_eq_sum_card_fiberwise (f:=stride272) steps
  have split : Icc 1 U=insert 1 (insert 2 ((Icc 3 11)∪(Icc 12 U))) := by ext d; simp only [mem_Icc,mem_insert,mem_union]; omega
  have neq₁ : 1∉insert 2 ((Icc 3 11)∪(Icc 12 U)) := by simp
  have neq₂ : 2∉(Icc 3 11)∪(Icc 12 U) := by simp
  have dis : Disjoint (Icc (3:Nat) 11) (Icc 12 U) := disjoint_left.mpr fun d a b => by
    have x := (mem_Icc.mp a).2; have y := (mem_Icc.mp b).1; omega
  unfold popStep272 density272
  rw [sum,split,sum_insert neq₁,sum_insert neq₂,sum_union dis]
  simp only [Nat.cast_add,Nat.cast_sum,add_div,sum_div]; ring

theorem outerBoxTotal272 {N c br k X Y Z W : Nat} {F} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) {b}
    (i : PhysicalBox272 b N c k X Y Z) :
    let Q := outerAP272 F c; let q := rationalBox272 b; let q₁ := firstAreaQ272 br q; let q₂ := secondAreaQ272 br b.lifted272 q
    density272 N #Q+q₁-popStep272 N Q 1≤ outerAreaQ272 q q₁ q₂+10*error272 := by
  let Q := outerAP272 F c
  let q := rationalBox272 b
  have split := splitPopulation272 N 11 Q le_rfl hard.outerSteps272
  rw [show Icc (12:Nat) 11=∅ by decide,sum_empty,add_zero] at split
  have second := secondBoxCap272 hn hf hard size a i
  have other := sum_le_sum (s:=Icc (3:Nat) 11) (fun d h => outerStepBox272 hn hf hard size a (d:=d)
    (by have := (mem_Icc.mp h).1; omega) i)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,show #(Icc (3:Nat) 11)=9 by decide,Nat.cast_ofNat] at other
  change popStep272 N Q 2≤ secondAreaQ272 br b.lifted272 q+error272 at second
  unfold outerAreaQ272
  linarith only [split,second,other]

theorem sharpDensity272 {N c : Nat} {F} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) :
    density272 N #(allProg272 F c)≤17841899491456177/43353900793082880+error272 := by
  let C := allProg272 F c
  have prop (S) (h : S∈C) := censusSpec272 hard h
  have bound := sharpProgressionCount272 (C:=C) (N:=N) (fun S h => mem_powerset.mp (hf.1 (prop S h).1)) (by
    intro S hs T ht; obtain ⟨x,_,e⟩ := meetsFamily272 hf size (prop S hs).1 (prop T ht).1; exact ⟨x,e⟩)
    (fun S h => (prop S h).2.1) (fun S h => (prop S h).2.2)
  have n : 0< N := by omega
  rw [add_assoc] at bound
  have er : (2*(N:ℚ)*(N.sqrt+1)+N)/(N:ℚ)^2≤ error272 := by
    apply (div_le_iff₀ (sq_pos_of_pos (by exact_mod_cast n : (0:ℚ)< N))).mpr
    have p := mul_nonneg (Nat.cast_nonneg (α:=ℚ) N) (show (0:ℚ)≤ N.sqrt+1 by positivity)
    linarith only [linearError272 hn,p,Nat.cast_nonneg (α:=ℚ) N]
  exact (normalizeUpper272 n bound).trans (add_le_add le_rfl er)

theorem allBoxTotal272 {N c br k X Y Z W : Nat} {F} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (face : facesRight272 c F) (a : Chart272 F N c br k X Y Z W) {b}
    (i : PhysicalBox272 b N c k X Y Z) :
    let q := rationalBox272 b
    density272 N #(allProg272 F c)≤ wholeAreaQ272 br q (firstAreaQ272 br q) (secondAreaQ272 br b.lifted272 q)+23*error272 := by
  let A := allProg272 F c; let q := rationalBox272 b
  let h := starAreaQ272 br q; let v := firstAreaQ272 br q; let w := secondAreaQ272 br b.lifted272 q
  let d : ℚ := if br/2==0 then 22 else 11
  have er : 0≤ error272 := by norm_num [error272]
  have n : 0< N := by omega
  have rn : (0:ℚ)< N := by exact_mod_cast n
  have dp : 0≤ d := by dsimp only [d]; split <;> norm_num
  have total := splitPopulation272 N N A (by omega) (fun S hs => memberStep272 hf hard hs)
  have low := lowBox272 hn hf hard size a i
  have mid := sum_le_sum (s:=Icc (3:Nat) 11) (fun d hd => stepBoxCap272 hn hf hard size face a (d:=d)
    (by have := (mem_Icc.mp hd).1; omega) i)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,show #(Icc (3:Nat) 11)=9 by decide,Nat.cast_ofNat] at mid
  have tail : (∑ d∈Icc 12 N,popStep272 N A d)≤ h/d+error272 := by
    have cap := tailCount272 hn hf hard size a
    have eq := (divisionScale272 N c (N-c-max X (2*Z)) d).resolve_right n.ne'
    change _≤(c:ℚ)*(↑(N-c-max X (2*Z)):ℚ)/d+_ at cap
    rw [←eq,←add_mul] at cap
    have s := (div_le_iff₀ (sq_pos_of_pos rn)).mpr cap
    unfold popStep272 density272
    rw [←sum_div]
    exact s.trans (add_le_add (div_le_div_of_nonneg_right (starBox272 n hard a i) dp) le_rfl)
  have sharp := sharpDensity272 hn hf hard size
  change density272 N #A≤ wholeAreaQ272 br q v w+23*error272
  unfold wholeAreaQ272
  simp only [Nat.cast_ite,Nat.cast_ofNat]
  apply minBounds272
  · change density272 N #A≤_ at sharp
    linarith only [sharp,er]
  · change _≤ lowAreaQ272 br q h v w+(∑ d∈Icc (3:Nat) 11,stepAreaQ272 br q h d)+h/d+_
    change popStep272 N A 1+popStep272 N A 2≤ lowAreaQ272 br q h v w+_ at low
    change (∑ d∈Icc (3:Nat) 11,popStep272 N A d)≤(∑ d∈Icc (3:Nat) 11,stepAreaQ272 br q h d)+_ at mid
    linarith only [total,low,mid,tail]

end OpenProofs.Lib.Erdos272AreaBoxTotal

end

section

/- The finite family budgets in the units of the interval certificates. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272SideCosts OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272ChartBox
open OpenProofs.Lib.Erdos272LossTransfer OpenProofs.Lib.Erdos272LossValues OpenProofs.Lib.Erdos272PairDensities
open OpenProofs.Lib.Erdos272ParamValues OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272Remaining
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Census OpenProofs.Lib.Erdos272DirectBudget
open OpenProofs.Lib.Erdos272ShortestBudget OpenProofs.Lib.Erdos272PhysicalShift OpenProofs.Lib.Erdos272ShiftedSurplus

namespace OpenProofs.Lib.Erdos272FinalBudgets

def shortestBoxLoss272 (q : RationalBox272) : ℚ := (max 0 (1-q.lenHiQ272))^2/2

theorem boxShortestScaled272 {F N c br k X Y Z W} (n : 0< N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z) :
    shortestBoxLoss272 (rationalBox272 b)*(N:ℚ)^2≤((N:ℚ)-k)^2/2 := by
  have len := (gridLength272 hf hard a).2.1
  have r := normAtMostOne272 n (show k≤ N by omega)
  have le := max_le (sub_nonneg.mpr r) (sub_le_sub_left i.lenHiPhysical272 1)
  have sq := pow_le_pow_left₀ (le_max_left ..) le 2
  have h := mul_le_mul_of_nonneg_right sq (sq_nonneg (N:ℚ))
  have eq : (1-normalized272 N k)*(N:ℚ)=(N:ℚ)-k := by rw [sub_mul,one_mul,normNatural272 n]
  rw [←mul_pow (1-normalized272 N k) (N:ℚ),eq] at h
  unfold shortestBoxLoss272; linarith only [h]

theorem normalizedDirect272 {F N c br k X Y Z W} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z) :
    density272 N #F+shortestBoxLoss272 (rationalBox272 b)≤1/2+density272 N #(allProg272 F c)+10*error272 := by
  classical
  have n : 0< N := by omega
  have rn : (0:ℚ)< N := by exact_mod_cast n
  obtain ⟨B,hb,eq⟩ := a.chartShortest272
  have p := directFamily272 hn hf hard size (mem_filter.mp hb).1 (mem_filter.mp hb).2.1
  rw [eq] at p
  have h := boxShortestScaled272 n hf hard a i
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos rn)).mp
  simp only [add_mul,densityNatural272 n,censusSize272,Nat.cast_add,error272]
  linarith only [p,h]

theorem normalizedShortest272 {F N c br k X Y Z W} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z)
    {w beta : ℚ} {o : Bool} (test : modeTest272 o beta w w w)
    (restrict : stepRestriction272 o beta N c (centerNontriv272 F c)) :
    density272 N #F+w*shortestBoxLoss272 (rationalBox272 b)≤1/2+density272 N #(outerAP272 F c)+100*error272 := by
  classical
  have n : 0< N := by omega
  have rn : (0:ℚ)< N := by exact_mod_cast n
  obtain ⟨B,hb,eq⟩ := a.chartShortest272
  have p := shortestWeighted272 hn hf hard size hb test restrict
  rw [eq] at p
  have h := mul_le_mul_of_nonneg_left (boxShortestScaled272 n hf hard a i) test.2.2.1
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos rn)).mp
  simp only [add_mul,densityNatural272 n,error272]
  linarith only [p,h]

theorem normalizedSide272 {F N c} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) {B : Finset Nat} (hb : B∈outerAP272 F c)
    {t beta : ℚ} {o : Bool} {w : PairAmounts272} (t₀ : 0≤ t) (t₁ : t≤1)
    (test : modeTest272 o beta w.leftAmount272 w.rightAmount272 w.crossAmount272)
    (restrict : stepRestriction272 o beta N c (centerNontriv272 F c)) :
    density272 N #F+tripCost272 t w (amounts272 (killedSets272 N c F) N c) (amounts272 (missedSets272 N c B) N c)≤
      1/2+density272 N #(outerAP272 F c)+10*error272 := by
  classical
  have n : 0< N := by omega
  have rn : (0:ℚ)< N := by exact_mod_cast n
  have p := fullSideBudget272 hn hf hard size (mem_filter.mp hb).1 (mem_filter.mp hb).2.1 t₀ t₁ test restrict
  simp only [sum_range_succ,sum_range_zero,zero_add] at p
  have scale (v : ℚ) (k j : Nat) : sideCost272 t v (density272 N k) (density272 N j)*(N:ℚ)^2=sideCost272 t v k j := by
    simp only [sideCost272,add_mul,mul_assoc,densityNatural272 n]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos rn)).mp
  simp only [tripCost272,amounts272,add_mul,densityNatural272 n,scale,error272]
  change (#F:ℚ)+((sideCost272 t w.leftAmount272 _ _+sideCost272 t w.rightAmount272 _ _)+sideCost272 t w.crossAmount272 _ _)≤_ at p
  linarith only [p]

end OpenProofs.Lib.Erdos272FinalBudgets

end

section

/- Family budgets using the rational quantities evaluated at the leaves. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272FinalBudgets OpenProofs.Lib.Erdos272LossTransfer
open OpenProofs.Lib.Erdos272LossValues OpenProofs.Lib.Erdos272SideCosts OpenProofs.Lib.Erdos272Chart
open OpenProofs.Lib.Erdos272PairDensities OpenProofs.Lib.Erdos272ParamValues OpenProofs.Lib.Erdos272Normalization
open OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272PhysicalShift OpenProofs.Lib.Erdos272ShiftedSurplus
open OpenProofs.Lib.Erdos272BoxKilled OpenProofs.Lib.Erdos272BoxSelected OpenProofs.Lib.Erdos272AreaBoxTotal
open OpenProofs.Lib.Erdos272ScoreGeometry OpenProofs.Lib.Erdos272AreaTotals OpenProofs.Lib.Erdos272NormalizedAxis
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272NormalizedSteps OpenProofs.Lib.Erdos272CertDefs

namespace OpenProofs.Lib.Erdos272LeafBudget

def outerBoxArea272 (br : Nat) (b : CertBox272) :=
  let q := rationalBox272 b; outerAreaQ272 q (firstAreaQ272 br q) (secondAreaQ272 br b.lifted272 q)

def totalBoxArea272 (br : Nat) (b : CertBox272) :=
  let q := rationalBox272 b; wholeAreaQ272 br q (firstAreaQ272 br q) (secondAreaQ272 br b.lifted272 q)

noncomputable def looseDifference272 (N c br : Nat) (F : Finset (Finset Nat)) (b : CertBox272) :=
  max 0 (firstAreaQ272 br (rationalBox272 b)-popStep272 N (outerAP272 F c) 1)

theorem looseArea272 {F N c br k X Y Z W} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z) :
    density272 N #(outerAP272 F c)+looseDifference272 N c br F b≤ outerBoxArea272 br b+11*error272 := by
  let hat := firstAreaQ272 br (rationalBox272 b); let v := popStep272 N (outerAP272 F c) 1
  let p := density272 N #(outerAP272 F c); let A := outerBoxArea272 br b
  have all : p+hat-v≤ A+10*error272 := outerBoxTotal272 hn hf hard size a i
  have cap : v≤ hat+error272 := firstBoxCap272 hn hard a i
  have e : 0≤ error272 := by norm_num [error272]
  change p+max 0 (hat-v)≤ A+11*error272
  by_cases h : hat≤ v
  · rw [max_eq_left (sub_nonpos.mpr h)]; linarith only [all,cap]
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]; linarith only [all,e]

theorem shortestLeaf272 {F N c br k X Y Z W} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z)
    {w beta : ℚ} {o : Bool} (test : modeTest272 o beta w w w)
    (restrict : stepRestriction272 o beta N c (centerNontriv272 F c)) :
    density272 N #F≤1/2+outerBoxArea272 br b-w*shortestBoxLoss272 (rationalBox272 b)+111*error272 := by
  have p := normalizedShortest272 hn hf hard size a i test restrict
  have s := looseArea272 hn hf hard size a i
  have d : 0≤ looseDifference272 N c br F b := le_max_left ..
  linarith only [p,s,d]

theorem chargedLeaf272 {F N c br k X Y Z W} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z)
    (useTwo : Bool) (legal : useTwo=true → br=5) {t beta : ℚ} {o : Bool} {w : PairAmounts272} (t₀ : 0≤ t) (t₁ : t≤1)
    (test : modeTest272 o beta w.leftAmount272 w.rightAmount272 w.crossAmount272)
    (restrict : stepRestriction272 o beta N c (centerNontriv272 F c)) :
    let q := rationalBox272 b; let g := killedAmount272 br q (firstAreaQ272 br q)
    let j := singleAmount272 q.tLoQ272 (selectedWidth272 useTwo q)
    density272 N #F≤1/2+outerBoxArea272 br b-tripMix272 t w g j+24*error272 ∧
      density272 N #F≤1/2+outerBoxArea272 br b-tripHalf272 w g+24*error272 := by
  classical
  let q := rationalBox272 b; let hat := firstAreaQ272 br q; let v := popStep272 N (outerAP272 F c) 1
  let K := amounts272 (killedSets272 N c F) N c
  obtain ⟨B,hb,jb⟩ := actualSelected272 hn hf hard a i useTwo legal
  let J := amounts272 (missedSets272 N c B) N c
  have sub : lowerAmounts272 J K 0 := by
    have h (s : Nat) := killedContains272 (F:=F) (N:=N) (c:=c) (B:=B) (mem_filter.mp hb).1 (mem_filter.mp hb).2.1 s
    simpa only [lowerAmounts272,J,K,amounts272,add_zero] using And.intro (h 0) (And.intro (h 1) (h 2))
  obtain ⟨_,_,l₀,l₁,r₀,r₁,s₀,s₁,_⟩ := show modeTest272 _ _ _ _ _ from test
  have e : 0≤ error272 := by norm_num [error272]
  obtain ⟨x,y⟩ := paidLoss272 a q hat v (boxKilled272 hn hf hard a i) jb sub (w:=w) ⟨l₀,l₁⟩ ⟨r₀,r₁⟩ ⟨s₀,s₁⟩ t₀ t₁ e
  have p := normalizedSide272 hn hf hard size hb t₀ t₁ test restrict
  have p' := normalizedSide272 hn hf hard size hb (by norm_num : (0:ℚ)≤1) le_rfl test restrict
  have s := looseArea272 hn hf hard size a i
  change _+max 0 (hat-v)≤_ at s
  constructor
  · linarith only [x,p,s]
  · linarith only [y,p',s]

end OpenProofs.Lib.Erdos272LeafBudget

end

section

/- Each accepted rule bounds the finite family by its evaluated leaf score. -/

open Finset Erdos272 OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8 OpenProofs.Lib.Erdos272Values
open OpenProofs.Lib.Erdos272FracSound OpenProofs.Lib.Erdos272ParamValues OpenProofs.Lib.Erdos272ScoreGeometry
open OpenProofs.Lib.Erdos272AreaTotals OpenProofs.Lib.Erdos272LossValues OpenProofs.Lib.Erdos272LossTransfer
open OpenProofs.Lib.Erdos272Chart OpenProofs.Lib.Erdos272LeafValues OpenProofs.Lib.Erdos272LeafBudget
open OpenProofs.Lib.Erdos272BoxSelected OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272ShiftedSurplus
open OpenProofs.Lib.Erdos272Population OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272AreaBoxTotal
open OpenProofs.Lib.Erdos272FinalBudgets OpenProofs.Lib.Erdos272Census OpenProofs.Lib.Erdos272Facing

namespace OpenProofs.Lib.Erdos272LeafCompare

theorem readBudget272 {d A L e : ℚ} {rawA rawL : CF272} (a : Represents272 rawA A) (l : Represents272 rawL L)
    (h : d≤1/2+A-L+e*error272) (he : e≤111) :
    d≤1/2+value272 rawA-value272 rawL+111*error272 := by
  rw [a.rationalValue272,l.rationalValue272]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by norm_num [error272])))

set_option maxHeartbeats 1600000 in
theorem comparedLeaf272 {F N c br k X Y Z W} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (face : facesRight272 c F)
    (a : Chart272 F N c br k X Y Z W) {b} (i : PhysicalBox272 b N c k X Y Z) {rule} (ok : leafOK272 br b rule=true) :
    let s := scoreTerms272 br b rule
    density272 N #F≤1/2+value272 s.areaTerm272-value272 s.lossTerm272+111*error272 := by
  have n : 0< N := by omega
  let q := rationalBox272 b; let I := interpretBox272 b
  let f := firstAreaInterpret272 br I; let g := secondAreaInterpret272 br b.lifted272 I
  let off := outerAreaInterpret272 I f g; let all := wholeAreaInterpret272 br I f g
  let short := overRep272 (squareRep272 (diffRep272 oneRep272 I.lenHiRep272)) (by decide : 0<2)
  let killed := killedInterpret272 br I f
  have side : (scoreTerms272 br b rule).sideCondition272=true := by
    simp only [leafOK272,Bool.and_eq_true_iff] at ok; exact ok.1.1.1
  dsimp only
  cases rule with
  | shortestDirect272 =>
    have d := normalizedDirect272 hn hf hard size a i
    have h := allBoxTotal272 hn hf hard size face a i
    change density272 N #(allProg272 F c)≤ totalBoxArea272 br b+23*error272 at h
    change density272 N #F+shortestBoxLoss272 q≤1/2+density272 N #(allProg272 F c)+10*error272 at d
    have h' : density272 N #F≤1/2+totalBoxArea272 br b-shortestBoxLoss272 q+33*error272 := by linarith only [d,h]
    have v := readBudget272 (e:=33) all short h' (by norm_num)
    simpa only [scoreTerms272] using v
  | shortestSurplus272 =>
    obtain ⟨rep,test,res⟩ := leafWeights272 n hf hard size a i 0 side
    have v := readBudget272 (d:=density272 N #F) (A:=outerBoxArea272 br b) (e:=111) off (mulRep272 rep.leftRep272 short)
      (shortestLeaf272 hn hf hard size a i test res) le_rfl
    simpa only [scoreTerms272] using v
  | allKilled272 rid =>
    obtain ⟨rep,test,res⟩ := leafWeights272 n hf hard size a i rid side
    have h := chargedLeaf272 hn hf hard size a i false (by intro h; contradiction) (w:=reading272 (weights272 br rid (boxParam272 b)).bounds272) (by norm_num : (0:ℚ)≤1) le_rfl test res
    have v := readBudget272 (d:=density272 N #F) (A:=outerBoxArea272 br b) (e:=24) off (halfInterpret272 rep killed) h.2 (by norm_num)
    simpa only [scoreTerms272] using v
  | combined272 rid selected key =>
    let useTwo := br/2==2 && selected==0
    have legal : useTwo=true → br=5 := by
      obtain ⟨_,_,_,two⟩ := a; cases two <;> simp [useTwo]
    have valid : (weights272 br rid (boxParam272 b)).valid272=true := by
      change (_ && (weights272 br rid (boxParam272 b)).valid272)=true at side
      exact (Bool.and_eq_true_iff.mp side).2
    obtain ⟨rep,test,res⟩ := leafWeights272 n hf hard size a i rid valid
    obtain ⟨t₀,t₁⟩ := tauBounds272 key
    have h := chargedLeaf272 hn hf hard size a i useTwo legal (w:=reading272 (weights272 br rid (boxParam272 b)).bounds272) t₀ t₁ test res
    have v := readBudget272 (d:=density272 N #F) (A:=outerBoxArea272 br b) (e:=24) off
      (mixInterpret272 rep killed (selectedInterpret272 I useTwo) (tauInterpret272 key)) h.1 (by norm_num)
    simpa only [scoreTerms272] using v

end OpenProofs.Lib.Erdos272LeafCompare

end

section

/- Uniform upper estimate for admissible families, including all strict interval cases. -/

open Finset Filter Erdos272 OpenProofs.Lib.Erdos272ChartBox OpenProofs.Lib.Erdos272Chart
open OpenProofs.Lib.Erdos272NoIntervals OpenProofs.Lib.Erdos272LeafCompare OpenProofs.Lib.Erdos272Interval
open OpenProofs.Lib.Erdos272Remaining OpenProofs.Lib.Erdos272Normalization OpenProofs.Lib.Erdos272ParamValues
open OpenProofs.Lib.Erdos272Facing OpenProofs.Lib.Erdos272Main

namespace OpenProofs.Lib.Erdos272Final

theorem chartFamilyUpper272 {F N c br k X Y Z W} (hn : 10^124≤ N) (hf : IsArithInterSet N F)
    (hard : HardFamily272 N c F) (size : 2≤#F) (face : facesRight272 c F) (a : Chart272 F N c br k X Y Z W) :
    2*#F≤ N^2 := by
  have n : 0< N := by omega
  obtain ⟨br₀,feasible,inside⟩ := chartInDomain272 n hf hard a
  obtain ⟨b,rule,contains,ok,score⟩ := strictEnvelope272 br₀ feasible inside
  have d := comparedLeaf272 hn hf hard size face a (physicalBox272 contains) ok
  have ceil : (if br=5 then (499:ℚ) else 498)/1000+111*error272≤1/2 := by split_ifs <;> norm_num [error272]
  have rate : density272 N #F≤1/2 := by linarith only [d,score,ceil]
  have scale := mul_le_mul_of_nonneg_right rate (sq_nonneg (N:ℚ))
  rw [densityNatural272 n] at scale
  exact_mod_cast (show 2*(#F:ℚ)≤(N:ℚ)^2 by linarith only [scale])

theorem familyUpper272 {N : Nat} (hn : 10^124≤ N) (F : Finset (Finset Nat)) (hf : IsArithInterSet N F) :
    (#F:ℝ)≤(N:ℝ)^2/2+4000005000000*N := by
  rcases remainingWithInterval272 hn hf with done|⟨c,G,hg,hard,eq,face,one⟩
  · exact done
  rw [←eq]
  by_cases size : 2≤#G
  · obtain ⟨br,k,X,Y,Z,W,a⟩ := chartExists272 hg hard size face one
    have h := chartFamilyUpper272 hn hg hard size face a
    have r : 2*(#G:ℝ)≤(N:ℝ)^2 := by exact_mod_cast h
    linarith only [r,Nat.cast_nonneg (α:=ℝ) N]
  · have g : (#G:ℝ)≤1 := by exact_mod_cast (show #G≤1 by omega)
    have n : (1:ℝ)≤ N := by exact_mod_cast (show 1≤ N by omega)
    linarith only [g,n,sq_nonneg (N:ℝ)]

theorem uniformSzabo272 : type_of% Erdos272.erdos_272.variants.szabo_strong := by
  apply strongFromFamilyUpper272 4000005000000
  filter_upwards [eventually_ge_atTop (10^124 : Nat)] with N hn
  exact familyUpper272 hn

end OpenProofs.Lib.Erdos272Final

end
