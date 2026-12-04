import FormalConjectures.Kourovka.«20_76»
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Disproof of `Kourovka.«20.76».kourovka_20_76` (Pyber's conjecture)

We refute Pyber's order bound in Kourovka Problem 20.76 (`p = 2`, `k = 2037`): an explicit finite
`2`-group `G` of order `2 ^ 6839` in which every abelian normal subgroup has order at most
`2 ^ 2037`, yet an explicit elementary abelian subgroup has order `2 ^ 4094 > 2 ^ (2 * 2037)`.

The group and swapping argument adapt K. Muliarchyk, *Abelian subgroups of finite 2-groups*,
sections 4–5 (2026), replacing the existential counting step with a deterministic choice of
`675` triangular bilinear forms on `(ZMod 2) ^ 2744` indexed by three base-14 digits and a
leading-coordinate argument bounding every common isotropic additive subgroup to order `≤ 2 ^ 343`.
-/

namespace OpenProofs.Kourovka.«20.76»

namespace K2076

abbrev F := ZMod 2
abbrev Vec (n : ℕ) := Fin n → F

variable {n m : ℕ}
abbrev Form (n m : ℕ) := Vec n →ₗ[F] Vec n →ₗ[F] Vec m

@[ext] structure Base (a : Form n m) where
  u : Vec n
  v : Vec n
  z : Vec m
  w : Vec m

namespace Base
variable {a : Form n m}
def unit (a : Form n m) : Base a := ⟨0, 0, 0, 0⟩
def times (x y : Base a) : Base a :=
  ⟨x.u + y.u, x.v + y.v, x.z + y.z + a x.u y.v, x.w + y.w + a x.v y.u⟩
def inverse (x : Base a) : Base a := ⟨-x.u, -x.v, -x.z + a x.u x.v, -x.w + a x.v x.u⟩

instance : Group (Base a) where
  one := unit a
  mul := times
  inv := inverse
  one_mul x := by change times (unit a) x = _; apply Base.ext <;> simp [times, unit]
  mul_one x := by change times x (unit a) = _; apply Base.ext <;> simp [times, unit]
  mul_assoc x y z := by
    change times (times x y) z = times x (times y z)
    apply Base.ext <;> simp [times] <;> abel
  inv_mul_cancel x := by
    change times (inverse x) x = unit a
    apply Base.ext <;> simp [times, inverse, unit]

def swap (a : Form n m) : MulAut (Base a) where
  toFun x := ⟨x.v, x.u, x.w, x.z⟩
  invFun x := ⟨x.v, x.u, x.w, x.z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

abbrev Bit := Multiplicative (ZMod 2)
def k2076_flip : Bit := Multiplicative.ofAdd 1

def action (a : Form n m) : Bit →* MulAut (Base a) where
  toFun b := if b.toAdd = 0 then 1 else swap a
  map_one' := rfl
  map_mul' x y := by
    change (if x.toAdd + y.toAdd = 0 then _ else _) = _
    have bitCases : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    rcases bitCases x.toAdd with hx | hx <;>
      rcases bitCases y.toAdd with hy | hy <;>
      rw [hx, hy] <;> rfl

abbrev Whole (a : Form n m) := SemidirectProduct (Base a) Bit (action a)

def equivCoords (a : Form n m) : Base a ≃ Vec n × Vec n × Vec m × Vec m where
  toFun x := (x.u, x.v, x.z, x.w)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def equivWhole (a : Form n m) : Whole a ≃ Base a × Bit where
  toFun x := (x.left, x.right)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (Base a) := Finite.of_equiv _ (equivCoords a).symm
instance : Finite (Whole a) := Finite.of_equiv _ (equivWhole a).symm

lemma vecCard (n : ℕ) : Nat.card (Vec n) = 2 ^ n := by
  simp [Vec, Nat.card_eq_fintype_card, ZMod.card]

lemma bitCard : Nat.card Bit = 2 := by
  change Nat.card (ZMod 2) = 2
  simp [Nat.card_eq_fintype_card]

lemma wholeCard : Nat.card (Whole a) = 2 ^ (n + n + m + m + 1) := by
  rw [Nat.card_congr (equivWhole a), Nat.card_prod, Nat.card_congr (equivCoords a)]
  simp only [Nat.card_prod, vecCard, pow_add]
  rw [bitCard]
  ring

def large (a : Form n m) : Subgroup (Base a) where
  carrier := {x | x.v = 0}
  one_mem' := rfl
  mul_mem' := by
    intro x y hx hy
    change x.v + y.v = 0
    rw [show x.v = 0 from hx, show y.v = 0 from hy, add_zero]
  inv_mem' := by
    intro x hx
    change -x.v = 0
    rw [show x.v = 0 from hx, neg_zero]

lemma largeComm : IsMulCommutative (large a) := by
  constructor
  constructor
  intro x y
  apply Subtype.ext
  have hx : x.val.v = 0 := x.property
  have hy : y.val.v = 0 := y.property
  change times x.val y.val = times y.val x.val
  apply Base.ext <;> simp [times, hx, hy, add_comm]

def largeCoords (a : Form n m) : large a ≃ Vec n × Vec m × Vec m where
  toFun x := (x.val.u, x.val.z, x.val.w)
  invFun x := ⟨⟨x.1, 0, x.2.1, x.2.2⟩, rfl⟩
  left_inv x := by apply Subtype.ext; exact Base.ext rfl x.property.symm rfl rfl
  right_inv _ := rfl

def inside (H : Subgroup (Whole a)) : Subgroup (Base a) := H.comap SemidirectProduct.inl

def diag (Q : Subgroup (Base a)) : AddSubgroup (Vec n) where
  carrier := {v | ∃ x ∈ Q, x.u = v ∧ x.v = v}
  zero_mem' := ⟨1, Q.one_mem, rfl, rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl, hv⟩ ⟨y, hy, rfl, hw⟩
    exact ⟨x * y, Q.mul_mem hx hy, rfl, congrArg₂ (· + ·) hv hw⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl, hv⟩
    exact ⟨x⁻¹, Q.inv_mem hx, rfl, congrArg Neg.neg hv⟩

lemma diag_symm (Q : Subgroup (Base a)) [IsMulCommutative Q] {u v : Vec n}
    (hu : u ∈ diag Q) (hv : v ∈ diag Q) : a u v = a v u := by
  obtain ⟨x, hx, rfl, hxv⟩ := hu
  obtain ⟨y, hy, rfl, hyv⟩ := hv
  have h := congrArg (fun t : Q => t.val.z)
    (IsMulCommutative.is_comm.comm (⟨x, hx⟩ : Q) (⟨y, hy⟩ : Q))
  change x.z + y.z + a x.u y.v = y.z + x.z + a y.u x.v at h
  rw [hxv, hyv, add_comm y.z x.z] at h
  exact add_left_cancel h

lemma inside_swap (H : Subgroup (Whole a)) [hn : H.Normal] {x : Base a} (hx : x ∈ inside H) :
    swap a x ∈ inside H := by
  change SemidirectProduct.inl ((action a) k2076_flip x) ∈ H
  rw [SemidirectProduct.inl_aut]
  rw [map_inv]
  exact hn.conj_mem _ hx _

def delta (H : Subgroup (Whole a)) [H.Normal] :
    inside H →* Multiplicative (diag (inside H)) where
  toFun x := Multiplicative.ofAdd ⟨x.val.u + x.val.v,
    ⟨x.val * swap a x.val, (inside H).mul_mem x.property (inside_swap H x.property),
    rfl, add_comm _ _⟩⟩
  map_one' := by apply Multiplicative.toAdd.injective; apply Subtype.ext; exact zero_add _
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (x.val.u + y.val.u) + (x.val.v + y.val.v) = _
    change _ = (x.val.u + x.val.v) + (y.val.u + y.val.v)
    abel

lemma fiberBound {P R : Type} [Group P] [Group R] [Finite R] (f : P →* R) :
    Nat.card P ≤ Nat.card f.ker * Nat.card R := by
  rw [← f.ker.card_mul_index, Subgroup.index_ker]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

lemma insideBound (H : Subgroup (Whole a)) : Nat.card H ≤ Nat.card (inside H) * 2 := by
  let f : H →* Bit := SemidirectProduct.rightHom.comp H.subtype
  have right_one (x : f.ker) : x.val.val.right = 1 := x.property
  have eq_inl (x : f.ker) : (SemidirectProduct.inl x.val.val.left : Whole a) = x.val.val :=
    SemidirectProduct.ext rfl (right_one x).symm
  let embed (x : f.ker) : inside H :=
    ⟨x.val.val.left, (show SemidirectProduct.inl x.val.val.left ∈ H from eq_inl x ▸ x.val.property)⟩
  have hinj : Function.Injective embed := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    rw [← eq_inl x, ← eq_inl y]
    exact congrArg _ (congrArg Subtype.val h)
  exact (fiberBound f).trans (by rw [bitCard]; gcongr; exact Nat.card_le_card_of_injective _ hinj)

lemma deltaKernel (H : Subgroup (Whole a)) [H.Normal] :
    Nat.card (delta H).ker ≤ Nat.card (diag (inside H)) * (2 ^ m * 2 ^ m) := by
  let D := diag (inside H)
  have huv (x : (delta H).ker) : x.val.val.u = x.val.val.v := by
    have h := congrArg (fun t : Multiplicative D => t.toAdd.val) x.property
    change x.val.val.u + x.val.val.v = 0 at h
    funext i
    have hi := congrFun h i
    change x.val.val.u i + x.val.val.v i = 0 at hi
    exact (eq_neg_of_add_eq_zero_left hi).trans (CharTwo.neg_eq _)
  let enc (x : (delta H).ker) : D × Vec m × Vec m :=
    (⟨x.val.val.u, ⟨x.val.val, x.val.property, rfl, (huv x).symm⟩⟩, x.val.val.z, x.val.val.w)
  have inj : Function.Injective enc := by
    intro x y h
    have hu := congrArg (fun t : D × Vec m × Vec m => t.1.val) h
    apply Subtype.ext
    apply Subtype.ext
    exact Base.ext hu ((huv x).symm.trans (hu.trans (huv y)))
      (congrArg (fun t : D × Vec m × Vec m => t.2.1) h)
      (congrArg (fun t : D × Vec m × Vec m => t.2.2) h)
  simpa only [Nat.card_prod, vecCard, D] using Nat.card_le_card_of_injective enc inj

lemma normalBound (H : Subgroup (Whole a)) [H.Normal] [IsMulCommutative H] (d : ℕ)
    (hsmall : ∀ D : AddSubgroup (Vec n), (∀ u ∈ D, ∀ v ∈ D, a u v = a v u) →
      Nat.card D ≤ 2 ^ d) :
    Nat.card H ≤ 2 ^ (m + m + d + d + 1) := by
  let Q := inside H
  let D := diag Q
  let _ : IsMulCommutative Q := H.comap_injective_isMulCommutative SemidirectProduct.inl_injective
  have hD : Nat.card D ≤ 2 ^ d := hsmall D (fun _ hu _ hv => diag_symm Q hu hv)
  have hQ := fiberBound (delta H)
  change Nat.card Q ≤ Nat.card (delta H).ker * Nat.card D at hQ
  calc
    Nat.card H ≤ Nat.card Q * 2 := insideBound H
    _ ≤ ((Nat.card D * (2 ^ m * 2 ^ m)) * Nat.card D) * 2 :=
      Nat.mul_le_mul_right _ (hQ.trans (Nat.mul_le_mul_right _ (deltaKernel H)))
    _ ≤ ((2 ^ d * (2 ^ m * 2 ^ m)) * 2 ^ d) * 2 := by gcongr
    _ = _ := by simp only [pow_add]; ring

end Base

def coeff (s : ℕ) (x y : Vec n) (i j : Fin n) : F :=
  if i < j ∧ i.val + j.val = s then x i * y j else 0

def triangle (ss : Fin m → ℕ) : Form n m :=
  LinearMap.mk₂ F (fun x y c => ∑ i, ∑ j, coeff (ss c) x y i j)
    (by intro x y z; funext c; simp [coeff, Pi.add_apply, add_mul, ite_add_zero, Finset.sum_add_distrib])
    (by intro r x y; funext c; simp [coeff, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_ite])
    (by intro x y z; funext c; simp [coeff, Pi.add_apply, mul_add, ite_add_zero, Finset.sum_add_distrib])
    (by intro r x y; funext c; simp [coeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_ite,
      mul_left_comm])

def Leading (x : Vec n) (i : Fin n) : Prop := x i ≠ 0 ∧ ∀ j, i < j → x j = 0

lemma pivot_asym {x y : Vec n} {i j : Fin n} (hx : Leading x i) (hy : Leading y j)
    (hij : i < j) (ss : Fin m → ℕ) {c : Fin m} (hc : ss c = i.val + j.val) :
    triangle ss x y ≠ triangle ss y x := by
  intro h
  have eqn := congrFun h c
  change ∑ t, ∑ s, coeff (ss c) x y t s = ∑ t, ∑ s, coeff (ss c) y x t s at eqn
  have off {t s : Fin n} (hts : t ≠ i ∨ s ≠ j) : coeff (ss c) x y t s = 0 := by
    unfold coeff
    split_ifs with hts'
    · by_cases ti : i < t
      · rw [hx.2 _ ti, zero_mul]
      · have js : j < s := by
          rcases hts with ht | hs
          · have : t.val ≠ i.val := fun he => ht (Fin.ext he)
            omega
          · have : s.val ≠ j.val := fun he => hs (Fin.ext he)
            omega
        rw [hy.2 _ js, mul_zero]
    · rfl
  have rev (t s : Fin n) : coeff (ss c) y x t s = 0 := by
    unfold coeff
    split_ifs with hts
    · by_cases ht : j < t
      · rw [hy.2 _ ht, zero_mul]
      · have hs : i < s := by omega
        rw [hx.2 _ hs, mul_zero]
    · rfl
  have rhs : ∑ t, ∑ s, coeff (ss c) y x t s = 0 := by simp [rev]
  have lhs : ∑ t, ∑ s, coeff (ss c) x y t s = x i * y j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [coeff, hij, hc]
      · intro s _ hs; exact off (Or.inr hs)
      · simp
    · intro t _ ht; exact Finset.sum_eq_zero (fun _ _ => off (Or.inl ht))
    · simp
  exact (mul_ne_zero hx.1 hy.1) (lhs.symm.trans (eqn.trans rhs))

def Occurs (D : AddSubgroup (Vec n)) (i : Fin n) := ∃ x ∈ D, Leading x i

lemma pivotBound {d : ℕ} (tag : Fin n → Fin d) (ss : Fin m → ℕ)
    (cover : ∀ i j : Fin n, i < j → tag i = tag j → ∃ c, ss c = i.val + j.val)
    (D : AddSubgroup (Vec n)) (hD : ∀ u ∈ D, ∀ v ∈ D, triangle ss u v = triangle ss v u) :
    Nat.card D ≤ 2 ^ d := by
  classical
  let I := {i : Fin n // Occurs D i}
  have unique (i j : I) (hij : i.val < j.val) (ht : tag i.val = tag j.val) : False := by
    obtain ⟨x, hx, hi⟩ := i.property
    obtain ⟨y, hy, hj⟩ := j.property
    obtain ⟨c, hc⟩ := cover i j hij ht
    exact pivot_asym hi hj hij ss hc (hD x hx y hy)
  have ht : Function.Injective (fun i : I => tag i.val) := by
    intro i j he
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (unique i j h he).elim
    · exact Subtype.ext h
    · exact (unique j i h he.symm).elim
  let enc (x : D) (i : I) : F := x.val i.val
  have hi : Function.Injective enc := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    let s := Finset.univ.filter (fun i : Fin n => x.val i ≠ y.val i)
    have hn : s.Nonempty := by
      by_contra! he
      apply hne
      funext i
      by_contra hh
      have hm : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
      simp [he] at hm
    let i := s.max' hn
    have hm := Finset.mem_filter.mp (s.max'_mem hn)
    have occ : Occurs D i := by
      refine ⟨x.val - y.val, D.sub_mem x.property y.property, sub_ne_zero.mpr hm.2, ?_⟩
      intro j hj
      change x.val j - y.val j = 0
      apply sub_eq_zero.mpr
      by_contra hj'
      exact (not_le.mpr hj) (Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩))
    exact hm.2 (congrFun hxy (⟨i, occ⟩ : I))
  have cI := Nat.card_le_card_of_injective _ ht
  have cD := Nat.card_le_card_of_injective enc hi
  rw [Nat.card_fun] at cD
  have cF : Nat.card F = 2 := by simp [F, Nat.card_eq_fintype_card]
  rw [cF] at cD
  simp only [Nat.card_fin] at cI
  exact cD.trans (Nat.pow_le_pow_right (by decide) cI)

namespace Witness

def digit0 (x : Fin 2744) := x.val % 14
def digit1 (x : Fin 2744) := x.val / 14 % 14
def digit2 (x : Fin 2744) := x.val / 196

lemma digits (x : Fin 2744) :
    digit0 x < 14 ∧ digit1 x < 14 ∧ digit2 x < 14 ∧
    x.val = digit0 x + 14 * digit1 x + 196 * digit2 x := by
  unfold digit0 digit1 digit2
  omega

def foldDigit (x : ℕ) := min x (13 - x)
lemma fold_lt (x : ℕ) (hx : x < 14) : foldDigit x < 7 := by unfold foldDigit; omega
lemma fold_pair {x y : ℕ} (hx : x < 14) (hy : y < 14) (h : foldDigit x = foldDigit y) :
    x = y ∨ x + y = 13 := by unfold foldDigit at h; omega

def tag (x : Fin 2744) : Fin 343 :=
  ⟨foldDigit (digit0 x) + 7 * foldDigit (digit1 x) + 49 * foldDigit (digit2 x), by
    obtain ⟨h0, h1, h2, _⟩ := digits x
    have := fold_lt _ h0
    have := fold_lt _ h1
    have := fold_lt _ h2
    omega⟩

def valDigit (e : ℕ) := if e < 14 then 2 * e else 13
lemma digit_code {x y : ℕ} (hx : x < 14) (p : x = y ∨ x + y = 13) :
    ∃ e < 15, valDigit e = x + y := by
  rcases p with rfl | hp
  · exact ⟨x, by omega, by simp [valDigit, hx, two_mul]⟩
  · exact ⟨14, by decide, by simp [valDigit, hp]⟩

def sums (c : Fin 675) : ℕ :=
  let e := valDigit (c.val % 15)
  let f := valDigit (c.val / 15 % 15)
  if c.val < 225 then 13 + 14 * e + 196 * f
  else if c.val < 450 then e + 14 * 13 + 196 * f else e + 14 * f + 196 * 13

lemma choose0 {e f : ℕ} (he : e < 15) (hf : f < 15) :
    ∃ c, sums c = 13 + 14 * valDigit e + 196 * valDigit f := by
  refine ⟨⟨e + 15 * f, by omega⟩, ?_⟩
  have h0 : (e + 15 * f) % 15 = e := by omega
  have h1 : (e + 15 * f) / 15 % 15 = f := by omega
  simp [sums, h0, h1, show e + 15 * f < 225 by omega]

lemma choose1 {e f : ℕ} (he : e < 15) (hf : f < 15) :
    ∃ c, sums c = valDigit e + 14 * 13 + 196 * valDigit f := by
  refine ⟨⟨225 + e + 15 * f, by omega⟩, ?_⟩
  have h0 : (225 + e + 15 * f) % 15 = e := by omega
  have h1 : (225 + e + 15 * f) / 15 % 15 = f := by omega
  simp [sums, h0, h1, show ¬ 225 + e + 15 * f < 225 by omega, show 225 + e + 15 * f < 450 by omega]

lemma choose2 {e f : ℕ} (he : e < 15) (hf : f < 15) :
    ∃ c, sums c = valDigit e + 14 * valDigit f + 196 * 13 := by
  refine ⟨⟨450 + e + 15 * f, by omega⟩, ?_⟩
  have h0 : (450 + e + 15 * f) % 15 = e := by omega
  have h1 : (450 + e + 15 * f) / 15 % 15 = f := by omega
  simp [sums, h0, h1, show ¬ 450 + e + 15 * f < 225 by omega, show ¬ 450 + e + 15 * f < 450 by omega]

lemma covers (x y : Fin 2744) (hxy : x < y) (h : tag x = tag y) :
    ∃ c, sums c = x.val + y.val := by
  obtain ⟨x0, x1, x2, dx⟩ := digits x
  obtain ⟨y0, y1, y2, dy⟩ := digits y
  have ex := congrArg Fin.val h
  change foldDigit (digit0 x) + 7 * foldDigit (digit1 x) + 49 * foldDigit (digit2 x) =
    foldDigit (digit0 y) + 7 * foldDigit (digit1 y) + 49 * foldDigit (digit2 y) at ex
  have ax := fold_lt _ x0
  have bx := fold_lt _ x1
  have ay := fold_lt _ y0
  have by' := fold_lt _ y1
  have f0 : foldDigit (digit0 x) = foldDigit (digit0 y) := by omega
  have f1 : foldDigit (digit1 x) = foldDigit (digit1 y) := by omega
  have f2 : foldDigit (digit2 x) = foldDigit (digit2 y) := by omega
  have p0 := fold_pair x0 y0 f0
  have p1 := fold_pair x1 y1 f1
  have p2 := fold_pair x2 y2 f2
  obtain ⟨e0, b0, a0⟩ := digit_code x0 p0
  obtain ⟨e1, b1, a1⟩ := digit_code x1 p1
  obtain ⟨e2, b2, a2⟩ := digit_code x2 p2
  by_cases h0 : digit0 x + digit0 y = 13
  · obtain ⟨c, hc⟩ := choose0 b1 b2
    exact ⟨c, by omega⟩
  by_cases h1 : digit1 x + digit1 y = 13
  · obtain ⟨c, hc⟩ := choose1 b0 b2
    exact ⟨c, by omega⟩
  obtain ⟨c, hc⟩ := choose2 b0 b1
  exact ⟨c, by omega⟩

lemma small (D : AddSubgroup (Vec 2744))
    (h : ∀ x ∈ D, ∀ y ∈ D, triangle sums x y = triangle sums y x) :
    Nat.card D ≤ 2 ^ 343 := pivotBound tag sums covers D h

end Witness

end K2076

set_option exponentiation.threshold 4096 in
/-- Disproof of `Kourovka.«20.76».kourovka_20_76`. -/
theorem kourovka_20_76_false :
    ¬ (∀ᵉ (p : ℕ) (_hp : p.Prime) (G : Type) (_ : Group G) (_hg : IsPGroup p G) (_ : Finite G) (k : ℕ)
      (_h : ∀ H : Subgroup G, H.Normal ∧ IsMulCommutative H → Nat.card H ≤ p ^ k),
      (∀ H : Subgroup G, IsMulCommutative H → Nat.card H ≤ p ^ (2 * k))) := by
  intro conjecture
  let a : K2076.Form 2744 675 := K2076.triangle K2076.Witness.sums
  have h := conjecture 2 Nat.prime_two (K2076.Base.Whole a) inferInstance
    (IsPGroup.of_card (K2076.Base.wholeCard (a := a))) inferInstance 2037
    (fun H ⟨hn, hc⟩ => by
      let _ : H.Normal := hn
      let _ : IsMulCommutative H := hc
      simpa only [] using K2076.Base.normalBound (a := a) H 343 K2076.Witness.small)
  let f : K2076.Base a →* K2076.Base.Whole a := SemidirectProduct.inl
  let _ : IsMulCommutative (K2076.Base.large a) := K2076.Base.largeComm
  specialize h ((K2076.Base.large a).map f) inferInstance
  have eq := Nat.card_congr
    ((K2076.Base.large a).equivMapOfInjective f SemidirectProduct.inl_injective).toEquiv
  rw [← eq, Nat.card_congr (K2076.Base.largeCoords a)] at h
  simp only [Nat.card_prod, K2076.Base.vecCard] at h
  rw [← pow_add, ← pow_add] at h
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (by decide : 2 * 2037 < 2744 + (675 + 675)))) h

end OpenProofs.Kourovka.«20.76»
