import Mathlib
import OpenProofs.Lib.ZhangFuglede.Interface

namespace OpenProofs.Lib.ZhangFuglede

abbrev ZFIndex := Fin 60 × (Fin 49 × Fin 49)
abbrev ZFGrid := Fin 10000 × Fin 10000

def zf_lift (a : Fin 60 → ZFGroup) (j : ZFIndex) : Fin 2 → ℤ :=
  ![(a j.1).1.val + 60 * (j.2.1.val : ℤ), (a j.1).2.val + 12 * (j.2.2.val : ℤ)]

def zf_site (c : ZFGrid) (b : ZFGroup) : Fin 2 → ℤ :=
  ![60 * (c.1.val : ℤ) + b.1.val, 12 * (c.2.val : ℤ) + b.2.val]

def zf_res (v : Fin 2 → ℤ) : ZFGroup :=
  (⟨(v 0 % 60).toNat, by omega⟩, ⟨(v 1 % 12).toNat, by omega⟩)

theorem zf_lift_inj {a : Fin 60 → ZFGroup} (ha : Function.Injective a) :
    Function.Injective (zf_lift a) := by
  rintro ⟨i,u,v⟩ ⟨j,s,t⟩ h
  have hx := congrFun h 0
  have hy := congrFun h 1
  change (a i).1.val + 60 * (u.val : ℤ) = (a j).1.val + 60 * (s.val : ℤ) at hx
  change (a i).2.val + 12 * (v.val : ℤ) = (a j).2.val + 12 * (t.val : ℤ) at hy
  have e : i = j := ha (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  exact Prod.ext e (Prod.ext (Fin.ext (show u.val = s.val by omega)) (Fin.ext (show v.val = t.val by omega)))
    
noncomputable def zf_lift_equiv {a : Fin 60 → ZFGroup} (ha : Function.Injective a) :
    ZFIndex ≃ Set.range (zf_lift a) := Equiv.ofInjective _ (zf_lift_inj ha)

theorem zf_lift_card {a : Fin 60 → ZFGroup} (ha : Function.Injective a) :
    Nat.card (Set.range (zf_lift a)) = 144060 := by
  rw [← Nat.card_congr (zf_lift_equiv ha), Nat.card_eq_fintype_card]
  simp [ZFIndex]

end OpenProofs.Lib.ZhangFuglede
