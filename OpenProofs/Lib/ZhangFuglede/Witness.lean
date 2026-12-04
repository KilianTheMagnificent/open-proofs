import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import OpenProofs.Lib.ZhangFuglede.Interface

/- The finite spectral non-tile of Tao Zhang, arXiv:2607.15632v1, Section 4. -/
namespace OpenProofs.Lib.ZhangFuglede

abbrev G := Fin 60 × Fin 12

def point (i : Fin 60) : G :=
  let t := i.val / 12
  let k := i.val % 12
  let (x,y) := if t < 3 then (0,k) else if t = 4 then (k,k)
    else (4*(k%6)+k/6, 2*(k%6)+2*(k/6))
  (Fin.ofNat 60 (25*x+36*t), Fin.ofNat 12 y)

def graph (y : Fin 12) : Nat := #[0,5,0,7,9,2,10,4,7,8,10,10][y.val]!

def frequency (i : Fin 60) : G :=
  let y := Fin.ofNat 12 i.val
  (Fin.ofNat 60 (5*graph y + 12*(i.val/12)), y)

def weight (p : G) : Fin 4 :=
  let t := p.1.val % 5
  let x := p.1.val % 12
  let y := p.2.val
  if t = 0 ∧ y = 0 then -(Fin.ofNat 4 (x+1))
  else if t = 4 ∧ y = 0 ∧ x % 2 = 0 then 1
  else if t = 3 ∧ x < 4 ∧ y < 6 ∧ (x+y)%2 = 0 then Fin.ofNat 4 x
  else 0

def diffIndices (d : G) : Fin 60 × Fin 60 :=
  let t := d.1.val % 5
  let x := d.1.val % 12
  let y := d.2.val
  if t = 4 then (Fin.ofNat 60 (48+x), Fin.ofNat 60 ((x+12-y)%12))
  else (Fin.ofNat 60 (12*((4+t)%5)+(y+12-x)%12), Fin.ofNat 60 (48+(12-x)%12))

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem point_injective : Function.Injective point := by decide +kernel
theorem frequency_injective : Function.Injective frequency := by decide +kernel

theorem difference_certificate : ∀ d : G, d.1.val % 5 ≠ 0 →
    point (diffIndices d).1 - point (diffIndices d).2 = d := by decide +kernel

theorem total_weight : ∑ p : G, weight p = 2 := by decide +kernel
theorem tile_weight : ∀ d : G, d.1.val % 5 = 0 → ∑ i : Fin 60, weight (point i + d) = 0 := by decide +kernel

/-- A family of translates tiles the finite group exactly when addition gives a bijection. -/
theorem no_finite_tiling {ι : Type*} [Fintype ι] (t : ι → G) :
    ¬ Function.Bijective (fun p : Fin 60 × ι => point p.1 + t p.2) := by
  intro h
  obtain ⟨⟨_, c⟩, _⟩ := h.surjective 0
  let s (i : ι) := t i - t c
  have hb : Function.Bijective (fun p : Fin 60 × ι => point p.1 + s p.2) := by
    simpa only [s, ← add_sub_assoc, Function.comp_def, Equiv.subRight_apply] using
      (Equiv.subRight (t c)).bijective.comp h
  have hzero : s c = 0 := sub_self _
  have layer (j : ι) : (s j).1.val % 5 = 0 := by
    by_contra hn
    obtain he := difference_certificate (s j) hn
    let a := (diffIndices (s j)).1
    let b := (diffIndices (s j)).2
    have collision : point a + s c = point b + s j := by
      rw [hzero, add_zero, ← he]
      abel
    have eqj : c = j := congrArg Prod.snd (hb.injective (show
      (fun p : Fin 60 × ι => point p.1 + s p.2) (a,c) =
      (fun p : Fin 60 × ι => point p.1 + s p.2) (b,j) from collision))
    subst j
    simp [hzero] at hn
  let e := Equiv.ofBijective _ hb
  have hs : ∑ p : Fin 60 × ι, weight (point p.1 + s p.2) = 2 :=
    (e.sum_comp weight).trans total_weight
  rw [Fintype.sum_prod_type, Finset.sum_comm] at hs
  simp only [fun j => tile_weight (s j) (layer j), Finset.sum_const_zero] at hs
  exact (by decide : (0 : Fin 4) ≠ 2) hs


/- The entries express X^k in the power basis modulo the 60th cyclotomic polynomial.
   The initial row and the multiplication recurrence below certify every table entry. -/
def coeffTable : Array (Array ℤ) := #[
  #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  #[-1,0,-1,0,0,0,1,0,1,0,1,0,0,0,-1,0],
  #[0,-1,0,-1,0,0,0,1,0,1,0,1,0,0,0,-1],
  #[1,0,0,0,-1,0,-1,0,0,0,0,0,1,0,1,0],
  #[0,1,0,0,0,-1,0,-1,0,0,0,0,0,1,0,1],
  #[-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
  #[0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
  #[0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0],
  #[0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0],
  #[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0],
  #[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1],
  #[-1,0,-1,0,0,0,0,0,1,0,1,0,0,0,-1,0],
  #[0,-1,0,-1,0,0,0,0,0,1,0,1,0,0,0,-1],
  #[1,0,0,0,-1,0,-1,0,-1,0,0,0,1,0,1,0],
  #[0,1,0,0,0,-1,0,-1,0,-1,0,0,0,1,0,1],
  #[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
  #[1,0,1,0,0,0,-1,0,-1,0,-1,0,0,0,1,0],
  #[0,1,0,1,0,0,0,-1,0,-1,0,-1,0,0,0,1],
  #[-1,0,0,0,1,0,1,0,0,0,0,0,-1,0,-1,0],
  #[0,-1,0,0,0,1,0,1,0,0,0,0,0,-1,0,-1],
  #[1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0],
  #[0,0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0],
  #[0,0,0,0,1,0,0,0,0,0,0,0,0,0,-1,0],
  #[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,-1],
  #[1,0,1,0,0,0,0,0,-1,0,-1,0,0,0,1,0],
  #[0,1,0,1,0,0,0,0,0,-1,0,-1,0,0,0,1],
  #[-1,0,0,0,1,0,1,0,1,0,0,0,-1,0,-1,0],
  #[0,-1,0,0,0,1,0,1,0,1,0,0,0,-1,0,-1]
]

def coeff (k : Fin 60) (j : Fin 16) : ℤ := (coeffTable[k.val]!)[j.val]!
def phase (d p : G) : Fin 60 :=
  d.1*p.1 + 5 * Fin.ofNat 60 d.2.val * Fin.ofNat 60 p.2.val

def used (d : G) : Bool :=
  (#[3510,3706,4088,1422,1762,198,2842,3168,2284,3636,1022,3022,3511,3706,4088,1422,1762,198,2842,3168,2284,3636,1022,3022,3511,3706,4088,1422,1762,198,2842,3168,2284,3636,1022,3022,3511,3706,4088,1422,1762,198,2842,3168,2284,3636,1022,3022,3511,3706,4088,1422,1762,198,2842,3168,2284,3636,1022,3022] : Array Nat)[d.1.val]!.testBit d.2.val

theorem used_difference : ∀ i j : Fin 60, i ≠ j → used (frequency i - frequency j) = true := by
  decide +kernel

def shift (r : Fin 16 → ℤ) : Fin 16 → ℤ := Fin.cases 0 (fun j => r j.castSucc)

theorem coeff_step : ∀ k : Fin 59, ∀ j : Fin 16,
    coeff k.succ j = shift (coeff k.castSucc) j + coeff k.castSucc 15 * coeff 16 j := by decide +kernel

def evalRow (r : Fin 16 → ℤ) (z : ℂ) : ℂ := ∑ j, (r j : ℂ) * z ^ j.val

theorem sum16 {M : Type*} [AddCommMonoid M] (f : Fin 16 → M) :
    ∑ j, f j = (f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + f 15))))))))))))))) := by
  simp [Fin.sum_univ_succ]

theorem shifted_eval (r : Fin 16 → ℤ) (z : ℂ) :
    evalRow (shift r) z + (r 15 : ℂ)*z^16 = z*evalRow r z := by
  simp only [evalRow, sum16]
  change (((0:ℤ):ℂ)*z^0 + ((r 0:ℂ)*z^1 + ((r 1:ℂ)*z^2 + ((r 2:ℂ)*z^3 + ((r 3:ℂ)*z^4 + ((r 4:ℂ)*z^5 + ((r 5:ℂ)*z^6 + ((r 6:ℂ)*z^7 + ((r 7:ℂ)*z^8 + ((r 8:ℂ)*z^9 + ((r 9:ℂ)*z^10 + ((r 10:ℂ)*z^11 + ((r 11:ℂ)*z^12 + ((r 12:ℂ)*z^13 + ((r 13:ℂ)*z^14 + (r 14:ℂ)*z^15))))))))))))))) + (r 15 : ℂ)*z^16 = z*((r 0:ℂ)*z^0 + ((r 1:ℂ)*z^1 + ((r 2:ℂ)*z^2 + ((r 3:ℂ)*z^3 + ((r 4:ℂ)*z^4 + ((r 5:ℂ)*z^5 + ((r 6:ℂ)*z^6 + ((r 7:ℂ)*z^7 + ((r 8:ℂ)*z^8 + ((r 9:ℂ)*z^9 + ((r 10:ℂ)*z^10 + ((r 11:ℂ)*z^11 + ((r 12:ℂ)*z^12 + ((r 13:ℂ)*z^13 + ((r 14:ℂ)*z^14 + (r 15:ℂ)*z^15)))))))))))))))
  push_cast
  ring

theorem root_relation (z : ℂ) (hz : IsPrimitiveRoot z 60) :
    z^16 + z^14 - z^10 - z^8 - z^6 + z^2 + 1 = 0 := by
  have h30 : z^30 = -1 := by
    apply (sq_eq_one_iff.mp (show (z^30)^2 = 1 from (pow_mul z 30 2).symm.trans hz.pow_eq_one)).resolve_left
    exact hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have ha : z^10+1 ≠ 0 := by
    intro h
    apply hz.pow_ne_one_of_pos_of_lt (l := 20) (by decide) (by decide)
    linear_combination (z^10-1)*h
  have hb : z^6+1 ≠ 0 := by
    intro h
    apply hz.pow_ne_one_of_pos_of_lt (l := 12) (by decide) (by decide)
    linear_combination (z^6-1)*h
  apply (mul_eq_zero.mp (show
    (z^16 + z^14 - z^10 - z^8 - z^6 + z^2 + 1)*((z^10+1)*(z^6+1))=0 by
      linear_combination (z^2+1)*h30)).resolve_right (mul_ne_zero ha hb)

theorem zero_row (z : ℂ) : evalRow (coeff 0) z = 1 := by
  rw [evalRow, sum16]
  change (((1:ℤ):ℂ)*z^0 + (((0:ℤ):ℂ)*z^1 + (((0:ℤ):ℂ)*z^2 + (((0:ℤ):ℂ)*z^3 + (((0:ℤ):ℂ)*z^4 + (((0:ℤ):ℂ)*z^5 + (((0:ℤ):ℂ)*z^6 + (((0:ℤ):ℂ)*z^7 + (((0:ℤ):ℂ)*z^8 + (((0:ℤ):ℂ)*z^9 + (((0:ℤ):ℂ)*z^10 + (((0:ℤ):ℂ)*z^11 + (((0:ℤ):ℂ)*z^12 + (((0:ℤ):ℂ)*z^13 + (((0:ℤ):ℂ)*z^14 + ((0:ℤ):ℂ)*z^15))))))))))))))) = 1
  push_cast
  ring

theorem reduction_row (z : ℂ) (hz : IsPrimitiveRoot z 60) : evalRow (coeff 16) z = z^16 := by
  rw [evalRow, sum16]
  change (((-1:ℤ):ℂ)*z^0 + (((0:ℤ):ℂ)*z^1 + (((-1:ℤ):ℂ)*z^2 + (((0:ℤ):ℂ)*z^3 + (((0:ℤ):ℂ)*z^4 + (((0:ℤ):ℂ)*z^5 + (((1:ℤ):ℂ)*z^6 + (((0:ℤ):ℂ)*z^7 + (((1:ℤ):ℂ)*z^8 + (((0:ℤ):ℂ)*z^9 + (((1:ℤ):ℂ)*z^10 + (((0:ℤ):ℂ)*z^11 + (((0:ℤ):ℂ)*z^12 + (((0:ℤ):ℂ)*z^13 + (((-1:ℤ):ℂ)*z^14 + ((0:ℤ):ℂ)*z^15))))))))))))))) = z^16
  push_cast
  linear_combination -root_relation z hz

theorem character_power (z : ℂ) (hz : IsPrimitiveRoot z 60) (k : Fin 60) :
    evalRow (coeff k) z = z^k.val := by
  induction k using Fin.induction with
  | zero => simpa using zero_row z
  | succ k ih =>
    have step : coeff k.succ = fun j => shift (coeff k.castSucc) j + coeff k.castSucc 15 * coeff 16 j := by
      funext j
      exact coeff_step k j
    rw [step]
    calc
      _ = evalRow (shift (coeff k.castSucc)) z + (coeff k.castSucc 15 : ℂ)*evalRow (coeff 16) z := by
        simp [evalRow, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      _ = z * evalRow (coeff k.castSucc) z := by rw [reduction_row z hz, shifted_eval]
      _ = _ := by rw [ih]; simp [pow_succ']

/-- Balanced base-128 digits are independently zero when a bounded sum packs to zero. -/
theorem unpack {n : ℕ} (f : Fin n → ℤ) (small : ∀ j, -128 < f j ∧ f j < 128)
    (h : ∑ j, f j * 128^j.val = 0) : ∀ j, f j = 0 := by
  induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
      ← Finset.sum_mul] at h
    have first : f 0 = 0 := by
      obtain ⟨_,_⟩ := small 0
      omega
    intro j
    refine Fin.cases first (fun i => ?_) j
    apply ih (fun k => f k.succ) (fun k => small k.succ) ?_ i
    omega

def packed (k : Fin 60) : ℤ := (#[1,128,16384,2097152,268435456,34359738368,4398046511104,562949953421312,72057594037927936,9223372036854775808,1180591620717411303424,151115727451828646838272,19342813113834066795298816,2475880078570760549798248448,316912650057057350374175801344,40564819207303340847894502572032,-316912648876393667664680075265,-40564819056178389461079049633920,316931992870171180042656153601,40567295087381911045459987660928,1180591620717411303423,151115727451828646838144,19342813113834066795282432,2475880078570760549796151296,316912650057057350373907365888,40564819207303340847860142833664,-316912648876393672062726586369,-40564819056178390024029003055232,316931992870099122448618225665,40567295087372687673423132885120,-1,-128,-16384,-2097152,-268435456,-34359738368,-4398046511104,-562949953421312,-72057594037927936,-9223372036854775808,-1180591620717411303424,-151115727451828646838272,-19342813113834066795298816,-2475880078570760549798248448,-316912650057057350374175801344,-40564819207303340847894502572032,316912648876393667664680075265,40564819056178389461079049633920,-316931992870171180042656153601,-40567295087381911045459987660928,-1180591620717411303423,-151115727451828646838144,-19342813113834066795282432,-2475880078570760549796151296,-316912650057057350373907365888,-40564819207303340847860142833664,316912648876393672062726586369,40564819056178390024029003055232,-316931992870099122448618225665,-40567295087372687673423132885120] : Array ℤ)[k.val]!

theorem packed_correct : ∀ k : Fin 60, packed k = ∑ j, coeff k j * 128^j.val := by decide +kernel
theorem coefficient_bounds : ∀ (k : Fin 60) (j : Fin 16), -1 ≤ coeff k j ∧ coeff k j ≤ 1 := by decide +kernel

private theorem packed_chunk_0 : ∀ (x : Fin 5) (y : Fin 12),
    let d : G := (Fin.ofNat 60 (0+x.val), y)
    used d = true → ∑ i : Fin 60, packed (phase d (point i)) = 0 := by decide +kernel

private theorem packed_chunk_1 : ∀ (x : Fin 5) (y : Fin 12),
    let d : G := (Fin.ofNat 60 (5+x.val), y)
    used d = true → ∑ i : Fin 60, packed (phase d (point i)) = 0 := by decide +kernel

private theorem packed_chunk_2 : ∀ (x : Fin 5) (y : Fin 12),
    let d : G := (Fin.ofNat 60 (10+x.val), y)
    used d = true → ∑ i : Fin 60, packed (phase d (point i)) = 0 := by decide +kernel

private theorem packed_chunk_3 : ∀ (x : Fin 5) (y : Fin 12),
    let d : G := (Fin.ofNat 60 (15+x.val), y)
    used d = true → ∑ i : Fin 60, packed (phase d (point i)) = 0 := by decide +kernel

private theorem packed_chunk_4 : ∀ (x : Fin 5) (y : Fin 12),
    let d : G := (Fin.ofNat 60 (20+x.val), y)
    used d = true → ∑ i : Fin 60, packed (phase d (point i)) = 0 := by decide +kernel

private theorem packed_chunk_5 : ∀ (x : Fin 5) (y : Fin 12),
    let d : G := (Fin.ofNat 60 (25+x.val), y)
    used d = true → ∑ i : Fin 60, packed (phase d (point i)) = 0 := by decide +kernel

private theorem packed_chunk_6 : ∀ (x : Fin 5) (y : Fin 12),
    let d : G := (Fin.ofNat 60 (30+x.val), y)
    used d = true → ∑ i : Fin 60, packed (phase d (point i)) = 0 := by decide +kernel

private theorem packed_chunk_7 : ∀ (x : Fin 5) (y : Fin 12),
    let d : G := (Fin.ofNat 60 (35+x.val), y)
    used d = true → ∑ i : Fin 60, packed (phase d (point i)) = 0 := by decide +kernel

private theorem packed_chunk_8 : ∀ (x : Fin 5) (y : Fin 12),
    let d : G := (Fin.ofNat 60 (40+x.val), y)
    used d = true → ∑ i : Fin 60, packed (phase d (point i)) = 0 := by decide +kernel

private theorem packed_chunk_9 : ∀ (x : Fin 5) (y : Fin 12),
    let d : G := (Fin.ofNat 60 (45+x.val), y)
    used d = true → ∑ i : Fin 60, packed (phase d (point i)) = 0 := by decide +kernel

private theorem packed_chunk_10 : ∀ (x : Fin 5) (y : Fin 12),
    let d : G := (Fin.ofNat 60 (50+x.val), y)
    used d = true → ∑ i : Fin 60, packed (phase d (point i)) = 0 := by decide +kernel

private theorem packed_chunk_11 : ∀ (x : Fin 5) (y : Fin 12),
    let d : G := (Fin.ofNat 60 (55+x.val), y)
    used d = true → ∑ i : Fin 60, packed (phase d (point i)) = 0 := by decide +kernel

theorem packed_vanishing : ∀ d : G, used d = true →
    ∑ i : Fin 60, packed (phase d (point i)) = 0 := by
  rintro ⟨x,y⟩
  fin_cases x
  · exact packed_chunk_0 0 y
  · exact packed_chunk_0 1 y
  · exact packed_chunk_0 2 y
  · exact packed_chunk_0 3 y
  · exact packed_chunk_0 4 y
  · exact packed_chunk_1 0 y
  · exact packed_chunk_1 1 y
  · exact packed_chunk_1 2 y
  · exact packed_chunk_1 3 y
  · exact packed_chunk_1 4 y
  · exact packed_chunk_2 0 y
  · exact packed_chunk_2 1 y
  · exact packed_chunk_2 2 y
  · exact packed_chunk_2 3 y
  · exact packed_chunk_2 4 y
  · exact packed_chunk_3 0 y
  · exact packed_chunk_3 1 y
  · exact packed_chunk_3 2 y
  · exact packed_chunk_3 3 y
  · exact packed_chunk_3 4 y
  · exact packed_chunk_4 0 y
  · exact packed_chunk_4 1 y
  · exact packed_chunk_4 2 y
  · exact packed_chunk_4 3 y
  · exact packed_chunk_4 4 y
  · exact packed_chunk_5 0 y
  · exact packed_chunk_5 1 y
  · exact packed_chunk_5 2 y
  · exact packed_chunk_5 3 y
  · exact packed_chunk_5 4 y
  · exact packed_chunk_6 0 y
  · exact packed_chunk_6 1 y
  · exact packed_chunk_6 2 y
  · exact packed_chunk_6 3 y
  · exact packed_chunk_6 4 y
  · exact packed_chunk_7 0 y
  · exact packed_chunk_7 1 y
  · exact packed_chunk_7 2 y
  · exact packed_chunk_7 3 y
  · exact packed_chunk_7 4 y
  · exact packed_chunk_8 0 y
  · exact packed_chunk_8 1 y
  · exact packed_chunk_8 2 y
  · exact packed_chunk_8 3 y
  · exact packed_chunk_8 4 y
  · exact packed_chunk_9 0 y
  · exact packed_chunk_9 1 y
  · exact packed_chunk_9 2 y
  · exact packed_chunk_9 3 y
  · exact packed_chunk_9 4 y
  · exact packed_chunk_10 0 y
  · exact packed_chunk_10 1 y
  · exact packed_chunk_10 2 y
  · exact packed_chunk_10 3 y
  · exact packed_chunk_10 4 y
  · exact packed_chunk_11 0 y
  · exact packed_chunk_11 1 y
  · exact packed_chunk_11 2 y
  · exact packed_chunk_11 3 y
  · exact packed_chunk_11 4 y


theorem vanishing_coefficients (d : G) (hd : used d = true) : ∀ j : Fin 16,
    ∑ i : Fin 60, coeff (phase d (point i)) j = 0 := by
  apply unpack
  · intro j
    have lo := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 60))) (fun i _ =>
      (coefficient_bounds (phase d (point i)) j).1)
    have hi := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 60))) (fun i _ =>
      (coefficient_bounds (phase d (point i)) j).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
    constructor <;> omega
  · have hh := packed_vanishing d hd
    simp_rw [packed_correct] at hh
    rw [Finset.sum_comm] at hh
    simpa only [← Finset.sum_mul] using hh

theorem finite_orthogonality (z : ℂ) (hz : IsPrimitiveRoot z 60) (u v : Fin 60) (huv : u ≠ v) :
    ∑ i : Fin 60, z ^ (phase (frequency u - frequency v) (point i)).val = 0 := by
  let d := frequency u - frequency v
  change ∑ i : Fin 60, z ^ (phase d (point i)).val = 0
  simp_rw [← character_power z hz, evalRow]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul, ← Int.cast_sum, vanishing_coefficients d (used_difference u v huv) j]
  simp

open scoped InnerProductSpace ComplexConjugate

noncomputable def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 60)

noncomputable def circleValue (a : Fin 60) : Circle := ZMod.toCircle (N := 60) a

theorem circleValue_power (a : Fin 60) : (circleValue a : ℂ) = zeta ^ a.val := by
  refine (ZMod.toCircle_apply (N := 60) (show ZMod 60 from a)).trans ?_
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  change 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / 60 =
    (a.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 60)
  ring

theorem phase_sub (a b p : G) : phase (a-b) p = phase a p - phase b p := by
  have liftSub : ∀ u v : Fin 12, (5 : Fin 60)*Fin.ofNat 60 (u-v).val =
      5*Fin.ofNat 60 u.val - 5*Fin.ofNat 60 v.val := by decide +kernel
  change (a.1-b.1)*p.1 + (5*Fin.ofNat 60 (a.2-b.2).val)*Fin.ofNat 60 p.2.val = _
  rw [liftSub, sub_mul, sub_mul]
  unfold phase
  abel

noncomputable def rows (u : Fin 60) : EuclideanSpace ℂ (Fin 60) :=
  WithLp.toLp 2 (fun i => (circleValue (phase (frequency u) (point i)) : ℂ))

theorem spectral_rows_of_sums
    (sums : ∀ u v : Fin 60, u ≠ v →
      ∑ i : Fin 60, zeta ^ (phase (frequency u - frequency v) (point i)).val = 0) :
    (Pairwise fun u v => inner ℂ (rows u) (rows v) = 0) ∧
      Submodule.span ℂ (Set.range rows) = ⊤ := by
  have ho : Pairwise fun u v => inner ℂ (rows u) (rows v) = 0 := by
    intro u v huv
    rw [PiLp.inner_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sums v u huv.symm)
    rw [← circleValue_power, phase_sub, RCLike.inner_apply]
    change (circleValue (phase (frequency v) (point i)) : ℂ) *
        conj (circleValue (phase (frequency u) (point i)) : ℂ) =
        (circleValue _ : ℂ)
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
    congr 1
    exact ((ZMod.toCircle (N := 60)).map_sub_eq_div _ _).symm
  have nz (u : Fin 60) : rows u ≠ 0 := by
    intro h
    have he := congrArg (fun x : EuclideanSpace ℂ (Fin 60) => x 0) h
    exact (Circle.coe_ne_zero _) he
  exact ⟨ho, (linearIndependent_of_ne_zero_of_inner_eq_zero nz ho).span_eq_top_of_card_eq_finrank'
    (by simp)⟩

/-- Actual complex character rows give an orthogonal basis for functions on the 60 points. -/
theorem finite_spectrum :
    (Pairwise fun u v => inner ℂ (rows u) (rows v) = 0) ∧
      Submodule.span ℂ (Set.range rows) = ⊤ :=
  spectral_rows_of_sums (finite_orthogonality zeta (Complex.isPrimitiveRoot_exp 60 (by decide)))


end OpenProofs.Lib.ZhangFuglede

namespace OpenProofs.Lib.ZhangFuglede

noncomputable section

theorem zf_phase_match (b a : G) : zf_phaseZ b a = (show ZMod 60 from phase b a) := by
  have castFin (x : Fin 60) : (x.val : ZMod 60) = x := ZMod.natCast_zmod_val (n := 60) x
  unfold zf_phaseZ
  rw [castFin b.1, castFin a.1]
  rfl

theorem zf_certificate_proved : zf_certificate := by
  refine ⟨point,frequency,point_injective,fun t => no_finite_tiling t,?_⟩
  intro v u hv
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (finite_orthogonality zeta
    (Complex.isPrimitiveRoot_exp 60 (by decide)) v u hv)
  rw [← circleValue_power, phase_sub, zf_phase_match, zf_phase_match, ZMod.stdAddChar_apply]
  rfl

end

end OpenProofs.Lib.ZhangFuglede
