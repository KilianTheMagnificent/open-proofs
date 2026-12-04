import OpenProofs.Results.Wikipedia.BusyBeaver_BB_2

/-! A four-state machine attaining one hundred and seven shifts. -/

namespace OpenProofs.Lib.BBFour
open Turing Turing.BusyBeaver
open OpenProofs.BusyBeaver
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbFourChampion : Machine Bool (Fin 4) := fun q bit =>
  match q.val, bit with
  | 0, false => some (some 1, ⟨true, .right⟩)
  | 0, true => some (some 1, ⟨true, .left⟩)
  | 1, false => some (some 0, ⟨true, .left⟩)
  | 1, true => some (some 2, ⟨false, .left⟩)
  | 2, false => some (none, ⟨true, .right⟩)
  | 2, true => some (some 3, ⟨true, .left⟩)
  | _, false => some (some 3, ⟨true, .right⟩)
  | _, true => some (some 0, ⟨false, .right⟩)

lemma bbFourChampionNumber : bbFourChampion.haltingNumber = 107 := by
  apply Machine.haltingNumber_def _ 107
  · exact ⟨_, rfl⟩
  · rfl

lemma bbFourChampionHalting : bbFourChampion.IsHalting := by
  apply (Machine.isHalting_iff_exists_haltsAt _).mpr
  exact ⟨107, rfl⟩

lemma bbFourLower : 107 ≤ _root_.BusyBeaver.BB 4 := by
  have h : (107 : ENat) ≤ (_root_.BusyBeaver.BB 4 : ENat) := by
    rw [sanity_check 4]
    obtain ⟨e, he⟩ := bbExists_pointed_equiv (α := Bool) (β := Fin 2) (by decide)
    have := bbFourChampionHalting
    exact le_sSup ⟨bbTransportMachine e (Equiv.refl (Fin 4)) bbFourChampion,
      bbTransport_isHalting e he (Equiv.refl (Fin 4)) rfl _,
      (bbTransport_haltingNumber e he (Equiv.refl (Fin 4)) rfl _).trans
        bbFourChampionNumber⟩
  exact_mod_cast h

end OpenProofs.Lib.BBFour
