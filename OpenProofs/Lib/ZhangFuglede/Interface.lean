import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace OpenProofs.Lib.ZhangFuglede

abbrev ZFGroup := Fin 60 × Fin 12

def zf_phaseZ (b a : ZFGroup) : ZMod 60 :=
  (b.1.val : ZMod 60) * a.1.val + 5 * b.2.val * a.2.val

def zf_certificate : Prop :=
  ∃ a b : Fin 60 → (Fin 60 × Fin 12), Function.Injective a ∧
    (∀ {ι : Type} [Fintype ι] (t : ι → Fin 60 × Fin 12),
      ¬ Function.Bijective (fun p : Fin 60 × ι => a p.1 + t p.2)) ∧
    (∀ v u : Fin 60, v ≠ u → ∑ i, ZMod.stdAddChar (N := 60)
      (zf_phaseZ (b v) (a i) - zf_phaseZ (b u) (a i)) = 0)

end OpenProofs.Lib.ZhangFuglede
