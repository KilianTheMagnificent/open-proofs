import OpenProofs.Lib.BBFourImported.Reduction
import OpenProofs.Lib.BBFourImported.BB4.Certificates.Common

/-! Packed certificate sources from ProveIt commit
1e262d7dfd52b7303b313c10d9504d46c1a60768.
Copyright 2026 ProveIt Contributors. Licensed under MIT-0. -/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

section

/- Source: BusyBeaver.BB4.Certificates.R04 -/
/-
  BusyBeaver/BB4/Certificates/R04.lean

  Kernel-checked TNF coverage certificate for the root action that writes
  blank, moves right, and returns to state A.
-/


namespace OpenProofs.Lib
namespace BBFourImported
namespace BB4
namespace Certificates

theorem rootBranch_a04 : rootBranch a04 = true := by
  decide +kernel

end Certificates
end BB4
end BBFourImported
end OpenProofs.Lib

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem secondBranch_a05_a00 : secondBranch a05 a00 = true := by
  decide +kernel

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem secondBranch_a05_a01 : secondBranch a05 a01 = true := by
  decide +kernel

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

/-- The fresh `C,0` transition reached after the `a05, a02` prefix. -/
noncomputable def thirdBranchA02 (third : GoAction) : Bool :=
  TNF.checkFrom leaf 104
    (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) third)
    (((PTable.empty.set (0 : Fin 4) false a05).set a05.next false a02).set
      a02.next false third)
    (stepGo (stepGo (stepGo (initial 4) a05) a02) third)

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem thirdBranchA02_a00 : thirdBranchA02 a00 = true := by decide +kernel

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem thirdBranchA02_a01 : thirdBranchA02 a01 = true := by decide +kernel

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem thirdBranchA02_a02 : thirdBranchA02 a02 = true := by decide +kernel

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

/-- The fresh `D,0` transition reached after the `a05, a02, a03` prefix. -/
noncomputable def fourthBranchA02A03 (fourth : GoAction) : Bool :=
  TNF.checkFrom leaf 103
    (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) fourth)
    ((((PTable.empty.set (0 : Fin 4) false a05).set a05.next false a02).set
      a02.next false a03).set a03.next false fourth)
    (stepGo (stepGo (stepGo (stepGo (initial 4) a05) a02) a03) fourth)

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fourthBranchA02A03_a00 : fourthBranchA02A03 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fourthBranchA02A03_a01 : fourthBranchA02A03 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fourthBranchA02A03_a02 : fourthBranchA02A03 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fourthBranchA02A03_a03 : fourthBranchA02A03 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fourthBranchA02A03_a04 : fourthBranchA02A03 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fourthBranchA02A03_a05 : fourthBranchA02A03 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fourthBranchA02A03_a06 : fourthBranchA02A03 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fourthBranchA02A03_a07 : fourthBranchA02A03 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

/-- The fresh `B,1` transition after `a05,a02,a03,a08` rebounds through `A,0`. -/
noncomputable def fifthBranchA02A03A08 (fifth : GoAction) : Bool :=
  TNF.checkFrom leaf 101
    (TNF.grow
      (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a08)
      fifth)
    (((((PTable.empty.set (0 : Fin 4) false a05).set a05.next false a02).set
      a02.next false a03).set a03.next false a08).set a05.next true fifth)
    (stepGo
      (stepGo (stepGo (stepGo (stepGo (stepGo (initial 4) a05) a02) a03) a08)
        a05) fifth)

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A08_a00 : fifthBranchA02A03A08 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A08_a01 : fifthBranchA02A03A08 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A08_a02 : fifthBranchA02A03A08 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A08_a03 : fifthBranchA02A03A08 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A08_a04 : fifthBranchA02A03A08 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A08_a05 : fifthBranchA02A03A08 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A08_a06 : fifthBranchA02A03A08 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A08_a07 : fifthBranchA02A03A08 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A08_a08 : fifthBranchA02A03A08 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A08_a09 : fifthBranchA02A03A08 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A08_a10 : fifthBranchA02A03A08 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A08_a11 : fifthBranchA02A03A08 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

noncomputable def fifthTableA02A03A08A12 : PTable :=
  ((((PTable.empty.set (0 : Fin 4) false a05).set a05.next false a02).set
    a02.next false a03).set a03.next false a08).set a05.next true a12

noncomputable def beforeSixthA02A03A08A12 : Config 4 :=
  stepGo
    (stepGo
      (stepGo
        (stepGo
          (stepGo
            (stepGo
              (stepGo
                (stepGo
                  (stepGo (initial 4) a05) a02) a03) a08) a05) a12) a05) a02)
      a03

/-- The fresh `D,1` transition after the `a12` fifth action and three known steps. -/
noncomputable def sixthBranchA02A03A08A12 (sixth : GoAction) : Bool :=
  TNF.checkFrom leaf 97
    (TNF.grow
      (TNF.grow
        (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a08)
        a12)
      sixth)
    (fifthTableA02A03A08A12.set a03.next true sixth)
    (stepGo beforeSixthA02A03A08A12 sixth)

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a00 : sixthBranchA02A03A08A12 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a01 : sixthBranchA02A03A08A12 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a02 : sixthBranchA02A03A08A12 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a03 : sixthBranchA02A03A08A12 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a04 : sixthBranchA02A03A08A12 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a05 : sixthBranchA02A03A08A12 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a06 : sixthBranchA02A03A08A12 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a07 : sixthBranchA02A03A08A12 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a08 : sixthBranchA02A03A08A12 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a09 : sixthBranchA02A03A08A12 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a10 : sixthBranchA02A03A08A12 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a11 : sixthBranchA02A03A08A12 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a12 : sixthBranchA02A03A08A12 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a13 : sixthBranchA02A03A08A12 a13 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a14 : sixthBranchA02A03A08A12 a14 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A12_a15 : sixthBranchA02A03A08A12 a15 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem fifthBranchA02A03A08_a12 : fifthBranchA02A03A08 a12 = true := by
  have hAll : (TNF.canonicalActions 4).all sixthBranchA02A03A08A12 = true :=
    bb4AllCanonical4 _
      sixthBranchA02A03A08A12_a00 sixthBranchA02A03A08A12_a01 sixthBranchA02A03A08A12_a02 sixthBranchA02A03A08A12_a03
      sixthBranchA02A03A08A12_a04 sixthBranchA02A03A08A12_a05 sixthBranchA02A03A08A12_a06 sixthBranchA02A03A08A12_a07
      sixthBranchA02A03A08A12_a08 sixthBranchA02A03A08A12_a09 sixthBranchA02A03A08A12_a10 sixthBranchA02A03A08A12_a11
      sixthBranchA02A03A08A12_a12 sixthBranchA02A03A08A12_a13 sixthBranchA02A03A08A12_a14 sixthBranchA02A03A08A12_a15
  unfold fifthBranchA02A03A08
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

noncomputable def fifthTableA02A03A08A13 : PTable :=
  ((((PTable.empty.set (0 : Fin 4) false a05).set a05.next false a02).set
    a02.next false a03).set a03.next false a08).set a05.next true a13

noncomputable def beforeSixthA02A03A08A13 : Config 4 :=
  stepGo
    (stepGo
      (stepGo
        (stepGo
          (stepGo
            (stepGo
              (stepGo (initial 4) a05) a02) a03) a08) a05) a13)
      a02

/-- The fresh `C,1` transition after the `a13` fifth action and known `B,0`. -/
noncomputable def sixthBranchA02A03A08A13 (sixth : GoAction) : Bool :=
  TNF.checkFrom leaf 99
    (TNF.grow
      (TNF.grow
        (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a08)
        a13)
      sixth)
    (fifthTableA02A03A08A13.set a02.next true sixth)
    (stepGo beforeSixthA02A03A08A13 sixth)

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a00 : sixthBranchA02A03A08A13 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a01 : sixthBranchA02A03A08A13 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a02 : sixthBranchA02A03A08A13 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a03 : sixthBranchA02A03A08A13 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a04 : sixthBranchA02A03A08A13 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a05 : sixthBranchA02A03A08A13 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a06 : sixthBranchA02A03A08A13 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a07 : sixthBranchA02A03A08A13 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a08 : sixthBranchA02A03A08A13 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a09 : sixthBranchA02A03A08A13 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a10 : sixthBranchA02A03A08A13 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a11 : sixthBranchA02A03A08A13 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a12 : sixthBranchA02A03A08A13 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a13 : sixthBranchA02A03A08A13 a13 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a14 : sixthBranchA02A03A08A13 a14 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A13_a15 : sixthBranchA02A03A08A13 a15 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem fifthBranchA02A03A08_a13 : fifthBranchA02A03A08 a13 = true := by
  have hAll : (TNF.canonicalActions 4).all sixthBranchA02A03A08A13 = true :=
    bb4AllCanonical4 _
      sixthBranchA02A03A08A13_a00 sixthBranchA02A03A08A13_a01 sixthBranchA02A03A08A13_a02 sixthBranchA02A03A08A13_a03
      sixthBranchA02A03A08A13_a04 sixthBranchA02A03A08A13_a05 sixthBranchA02A03A08A13_a06 sixthBranchA02A03A08A13_a07
      sixthBranchA02A03A08A13_a08 sixthBranchA02A03A08A13_a09 sixthBranchA02A03A08A13_a10 sixthBranchA02A03A08A13_a11
      sixthBranchA02A03A08A13_a12 sixthBranchA02A03A08A13_a13 sixthBranchA02A03A08A13_a14 sixthBranchA02A03A08A13_a15
  unfold fifthBranchA02A03A08
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

noncomputable def fifthTableA02A03A08A14 : PTable :=
  ((((PTable.empty.set (0 : Fin 4) false a05).set a05.next false a02).set
    a02.next false a03).set a03.next false a08).set a05.next true a14

noncomputable def beforeSixthA02A03A08A14 : Config 4 :=
  stepGo
    (stepGo
      (stepGo
        (stepGo
          (stepGo
            (stepGo
              (stepGo (initial 4) a05) a02) a03) a08) a05) a14)
      a03

/-- The fresh `D,1` transition after the `a14` fifth action and known `C,0`. -/
noncomputable def sixthBranchA02A03A08A14 (sixth : GoAction) : Bool :=
  TNF.checkFrom leaf 99
    (TNF.grow
      (TNF.grow
        (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a08)
        a14)
      sixth)
    (fifthTableA02A03A08A14.set a03.next true sixth)
    (stepGo beforeSixthA02A03A08A14 sixth)

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a00 : sixthBranchA02A03A08A14 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a01 : sixthBranchA02A03A08A14 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a02 : sixthBranchA02A03A08A14 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a03 : sixthBranchA02A03A08A14 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a04 : sixthBranchA02A03A08A14 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a05 : sixthBranchA02A03A08A14 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a06 : sixthBranchA02A03A08A14 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a07 : sixthBranchA02A03A08A14 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a08 : sixthBranchA02A03A08A14 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a09 : sixthBranchA02A03A08A14 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a10 : sixthBranchA02A03A08A14 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a11 : sixthBranchA02A03A08A14 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a12 : sixthBranchA02A03A08A14 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a13 : sixthBranchA02A03A08A14 a13 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a14 : sixthBranchA02A03A08A14 a14 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A14_a15 : sixthBranchA02A03A08A14 a15 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem fifthBranchA02A03A08_a14 : fifthBranchA02A03A08 a14 = true := by
  have hAll : (TNF.canonicalActions 4).all sixthBranchA02A03A08A14 = true :=
    bb4AllCanonical4 _
      sixthBranchA02A03A08A14_a00 sixthBranchA02A03A08A14_a01 sixthBranchA02A03A08A14_a02 sixthBranchA02A03A08A14_a03
      sixthBranchA02A03A08A14_a04 sixthBranchA02A03A08A14_a05 sixthBranchA02A03A08A14_a06 sixthBranchA02A03A08A14_a07
      sixthBranchA02A03A08A14_a08 sixthBranchA02A03A08A14_a09 sixthBranchA02A03A08A14_a10 sixthBranchA02A03A08A14_a11
      sixthBranchA02A03A08A14_a12 sixthBranchA02A03A08A14_a13 sixthBranchA02A03A08A14_a14 sixthBranchA02A03A08A14_a15
  unfold fifthBranchA02A03A08
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

noncomputable def fifthTableA02A03A08A15 : PTable :=
  ((((PTable.empty.set (0 : Fin 4) false a05).set a05.next false a02).set
    a02.next false a03).set a03.next false a08).set a05.next true a15

noncomputable def beforeSixthA02A03A08A15 : Config 4 :=
  stepGo
    (stepGo
      (stepGo
        (stepGo
          (stepGo
            (stepGo
              (stepGo (initial 4) a05) a02) a03) a08) a05) a15)
      a08

/-- The fresh `A,1` transition after the `a15` fifth action and known `D,0`. -/
noncomputable def sixthBranchA02A03A08A15 (sixth : GoAction) : Bool :=
  TNF.checkFrom leaf 99
    (TNF.grow
      (TNF.grow
        (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a08)
        a15)
      sixth)
    (fifthTableA02A03A08A15.set (0 : Fin 4) true sixth)
    (stepGo beforeSixthA02A03A08A15 sixth)

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a00 : sixthBranchA02A03A08A15 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a01 : sixthBranchA02A03A08A15 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a02 : sixthBranchA02A03A08A15 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a03 : sixthBranchA02A03A08A15 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a04 : sixthBranchA02A03A08A15 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a05 : sixthBranchA02A03A08A15 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a06 : sixthBranchA02A03A08A15 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a07 : sixthBranchA02A03A08A15 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a08 : sixthBranchA02A03A08A15 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a09 : sixthBranchA02A03A08A15 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a10 : sixthBranchA02A03A08A15 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a11 : sixthBranchA02A03A08A15 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a12 : sixthBranchA02A03A08A15 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a13 : sixthBranchA02A03A08A15 a13 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a14 : sixthBranchA02A03A08A15 a14 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A08A15_a15 : sixthBranchA02A03A08A15 a15 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem fifthBranchA02A03A08_a15 : fifthBranchA02A03A08 a15 = true := by
  have hAll : (TNF.canonicalActions 4).all sixthBranchA02A03A08A15 = true :=
    bb4AllCanonical4 _
      sixthBranchA02A03A08A15_a00 sixthBranchA02A03A08A15_a01 sixthBranchA02A03A08A15_a02 sixthBranchA02A03A08A15_a03
      sixthBranchA02A03A08A15_a04 sixthBranchA02A03A08A15_a05 sixthBranchA02A03A08A15_a06 sixthBranchA02A03A08A15_a07
      sixthBranchA02A03A08A15_a08 sixthBranchA02A03A08A15_a09 sixthBranchA02A03A08A15_a10 sixthBranchA02A03A08A15_a11
      sixthBranchA02A03A08A15_a12 sixthBranchA02A03A08A15_a13 sixthBranchA02A03A08A15_a14 sixthBranchA02A03A08A15_a15
  unfold fifthBranchA02A03A08
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem fourthBranchA02A03_a08 : fourthBranchA02A03 a08 = true := by
  have hAll : (TNF.canonicalActions 4).all fifthBranchA02A03A08 = true :=
    bb4AllCanonical4 _
      fifthBranchA02A03A08_a00 fifthBranchA02A03A08_a01 fifthBranchA02A03A08_a02 fifthBranchA02A03A08_a03
      fifthBranchA02A03A08_a04 fifthBranchA02A03A08_a05 fifthBranchA02A03A08_a06 fifthBranchA02A03A08_a07
      fifthBranchA02A03A08_a08 fifthBranchA02A03A08_a09 fifthBranchA02A03A08_a10 fifthBranchA02A03A08_a11
      fifthBranchA02A03A08_a12 fifthBranchA02A03A08_a13 fifthBranchA02A03A08_a14 fifthBranchA02A03A08_a15
  unfold fourthBranchA02A03
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fourthBranchA02A03_a09 : fourthBranchA02A03 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fourthBranchA02A03_a10 : fourthBranchA02A03 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fourthBranchA02A03_a11 : fourthBranchA02A03 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

noncomputable def fourthTableA02A03A12 : PTable :=
  (((PTable.empty.set (0 : Fin 4) false a05).set a05.next false a02).set
    a02.next false a03).set a03.next false a12

noncomputable def beforeFifthA02A03A12 : Config 4 :=
  stepGo
    (stepGo
      (stepGo
        (stepGo
          (stepGo
            (stepGo
              (stepGo (initial 4) a05) a02) a03) a12) a05) a02)
      a03

/-- The fresh `D,1` transition after `a12` and known `A0,B0,C0`. -/
noncomputable def fifthBranchA02A03A12 (fifth : GoAction) : Bool :=
  TNF.checkFrom leaf 99
    (TNF.grow
      (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a12)
      fifth)
    (fourthTableA02A03A12.set a03.next true fifth)
    (stepGo beforeFifthA02A03A12 fifth)

end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a00 : fifthBranchA02A03A12 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a01 : fifthBranchA02A03A12 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a02 : fifthBranchA02A03A12 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a03 : fifthBranchA02A03A12 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a04 : fifthBranchA02A03A12 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a05 : fifthBranchA02A03A12 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a06 : fifthBranchA02A03A12 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a07 : fifthBranchA02A03A12 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
noncomputable def fifthTableA02A03A12A08 : PTable :=
  fourthTableA02A03A12.set a03.next true a08
noncomputable def beforeSixthA02A03A12A08 : Config 4 :=
  stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (initial 4) a05) a02) a03) a12) a05) a02) a03) a08) a05
noncomputable def sixthBranchA02A03A12A08 (sixth : GoAction) : Bool :=
  TNF.checkFrom leaf 97
    (TNF.grow
      (TNF.grow
        (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a12)
        a08)
      sixth)
    (fifthTableA02A03A12A08.set a05.next true sixth)
    (stepGo beforeSixthA02A03A12A08 sixth)
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a00 : sixthBranchA02A03A12A08 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a01 : sixthBranchA02A03A12A08 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a02 : sixthBranchA02A03A12A08 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a03 : sixthBranchA02A03A12A08 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a04 : sixthBranchA02A03A12A08 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a05 : sixthBranchA02A03A12A08 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a06 : sixthBranchA02A03A12A08 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a07 : sixthBranchA02A03A12A08 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a08 : sixthBranchA02A03A12A08 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a09 : sixthBranchA02A03A12A08 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a10 : sixthBranchA02A03A12A08 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a11 : sixthBranchA02A03A12A08 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a12 : sixthBranchA02A03A12A08 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a13 : sixthBranchA02A03A12A08 a13 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a14 : sixthBranchA02A03A12A08 a14 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A08_a15 : sixthBranchA02A03A12A08 a15 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a08 : fifthBranchA02A03A12 a08 = true := by
  have hAll : (TNF.canonicalActions 4).all sixthBranchA02A03A12A08 = true :=
    bb4AllCanonical4 _
      sixthBranchA02A03A12A08_a00 sixthBranchA02A03A12A08_a01 sixthBranchA02A03A12A08_a02 sixthBranchA02A03A12A08_a03
      sixthBranchA02A03A12A08_a04 sixthBranchA02A03A12A08_a05 sixthBranchA02A03A12A08_a06 sixthBranchA02A03A12A08_a07
      sixthBranchA02A03A12A08_a08 sixthBranchA02A03A12A08_a09 sixthBranchA02A03A12A08_a10 sixthBranchA02A03A12A08_a11
      sixthBranchA02A03A12A08_a12 sixthBranchA02A03A12A08_a13 sixthBranchA02A03A12A08_a14 sixthBranchA02A03A12A08_a15
  unfold fifthBranchA02A03A12
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a09 : fifthBranchA02A03A12 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
noncomputable def fifthTableA02A03A12A10 : PTable :=
  fourthTableA02A03A12.set a03.next true a10
noncomputable def beforeSixthA02A03A12A10 : Config 4 :=
  stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (initial 4) a05) a02) a03) a12) a05) a02) a03) a10) a03) a12) a05
noncomputable def sixthBranchA02A03A12A10 (sixth : GoAction) : Bool :=
  TNF.checkFrom leaf 95
    (TNF.grow
      (TNF.grow
        (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a12)
        a10)
      sixth)
    (fifthTableA02A03A12A10.set a05.next true sixth)
    (stepGo beforeSixthA02A03A12A10 sixth)
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a00 : sixthBranchA02A03A12A10 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a01 : sixthBranchA02A03A12A10 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a02 : sixthBranchA02A03A12A10 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a03 : sixthBranchA02A03A12A10 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a04 : sixthBranchA02A03A12A10 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a05 : sixthBranchA02A03A12A10 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a06 : sixthBranchA02A03A12A10 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a07 : sixthBranchA02A03A12A10 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a08 : sixthBranchA02A03A12A10 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a09 : sixthBranchA02A03A12A10 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a10 : sixthBranchA02A03A12A10 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
noncomputable def sixthTableA02A03A12A10A11 : PTable :=
  fifthTableA02A03A12A10.set a05.next true a11
noncomputable def beforeSeventhA02A03A12A10A11 : Config 4 :=
  stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (initial 4) a05) a02) a03) a12) a05) a02) a03) a10) a03) a12) a05) a11) a12
noncomputable def seventhBranchA02A03A12A10A11 (seventh : GoAction) : Bool :=
  TNF.checkFrom leaf 93
    (TNF.grow
      (TNF.grow
        (TNF.grow
          (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a12)
          a10)
        a11)
      seventh)
    (sixthTableA02A03A12A10A11.set (0 : Fin 4) true seventh)
    (stepGo beforeSeventhA02A03A12A10A11 seventh)
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a00 : seventhBranchA02A03A12A10A11 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a01 : seventhBranchA02A03A12A10A11 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a02 : seventhBranchA02A03A12A10A11 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a03 : seventhBranchA02A03A12A10A11 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a04 : seventhBranchA02A03A12A10A11 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a05 : seventhBranchA02A03A12A10A11 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a06 : seventhBranchA02A03A12A10A11 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a07 : seventhBranchA02A03A12A10A11 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a08 : seventhBranchA02A03A12A10A11 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a09 : seventhBranchA02A03A12A10A11 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a10 : seventhBranchA02A03A12A10A11 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a11 : seventhBranchA02A03A12A10A11 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a12 : seventhBranchA02A03A12A10A11 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a13 : seventhBranchA02A03A12A10A11 a13 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a14 : seventhBranchA02A03A12A10A11 a14 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A11_a15 : seventhBranchA02A03A12A10A11 a15 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a11 : sixthBranchA02A03A12A10 a11 = true := by
  have hAll : (TNF.canonicalActions 4).all seventhBranchA02A03A12A10A11 = true :=
    bb4AllCanonical4 _
      seventhBranchA02A03A12A10A11_a00 seventhBranchA02A03A12A10A11_a01 seventhBranchA02A03A12A10A11_a02 seventhBranchA02A03A12A10A11_a03
      seventhBranchA02A03A12A10A11_a04 seventhBranchA02A03A12A10A11_a05 seventhBranchA02A03A12A10A11_a06 seventhBranchA02A03A12A10A11_a07
      seventhBranchA02A03A12A10A11_a08 seventhBranchA02A03A12A10A11_a09 seventhBranchA02A03A12A10A11_a10 seventhBranchA02A03A12A10A11_a11
      seventhBranchA02A03A12A10A11_a12 seventhBranchA02A03A12A10A11_a13 seventhBranchA02A03A12A10A11_a14 seventhBranchA02A03A12A10A11_a15
  unfold sixthBranchA02A03A12A10
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a12 : sixthBranchA02A03A12A10 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
noncomputable def sixthTableA02A03A12A10A13 : PTable :=
  fifthTableA02A03A12A10.set a05.next true a13
noncomputable def beforeSeventhA02A03A12A10A13 : Config 4 :=
  stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (initial 4) a05) a02) a03) a12) a05) a02) a03) a10) a03) a12) a05) a13) a02
noncomputable def seventhBranchA02A03A12A10A13 (seventh : GoAction) : Bool :=
  TNF.checkFrom leaf 93
    (TNF.grow
      (TNF.grow
        (TNF.grow
          (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a12)
          a10)
        a13)
      seventh)
    (sixthTableA02A03A12A10A13.set a02.next true seventh)
    (stepGo beforeSeventhA02A03A12A10A13 seventh)
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a00 : seventhBranchA02A03A12A10A13 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a01 : seventhBranchA02A03A12A10A13 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a02 : seventhBranchA02A03A12A10A13 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a03 : seventhBranchA02A03A12A10A13 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a04 : seventhBranchA02A03A12A10A13 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a05 : seventhBranchA02A03A12A10A13 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a06 : seventhBranchA02A03A12A10A13 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a07 : seventhBranchA02A03A12A10A13 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a08 : seventhBranchA02A03A12A10A13 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a09 : seventhBranchA02A03A12A10A13 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a10 : seventhBranchA02A03A12A10A13 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a11 : seventhBranchA02A03A12A10A13 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a12 : seventhBranchA02A03A12A10A13 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a13 : seventhBranchA02A03A12A10A13 a13 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a14 : seventhBranchA02A03A12A10A13 a14 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A13_a15 : seventhBranchA02A03A12A10A13 a15 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a13 : sixthBranchA02A03A12A10 a13 = true := by
  have hAll : (TNF.canonicalActions 4).all seventhBranchA02A03A12A10A13 = true :=
    bb4AllCanonical4 _
      seventhBranchA02A03A12A10A13_a00 seventhBranchA02A03A12A10A13_a01 seventhBranchA02A03A12A10A13_a02 seventhBranchA02A03A12A10A13_a03
      seventhBranchA02A03A12A10A13_a04 seventhBranchA02A03A12A10A13_a05 seventhBranchA02A03A12A10A13_a06 seventhBranchA02A03A12A10A13_a07
      seventhBranchA02A03A12A10A13_a08 seventhBranchA02A03A12A10A13_a09 seventhBranchA02A03A12A10A13_a10 seventhBranchA02A03A12A10A13_a11
      seventhBranchA02A03A12A10A13_a12 seventhBranchA02A03A12A10A13_a13 seventhBranchA02A03A12A10A13_a14 seventhBranchA02A03A12A10A13_a15
  unfold sixthBranchA02A03A12A10
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a14 : sixthBranchA02A03A12A10 a14 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
noncomputable def sixthTableA02A03A12A10A15 : PTable :=
  fifthTableA02A03A12A10.set a05.next true a15
noncomputable def beforeSeventhA02A03A12A10A15 : Config 4 :=
  stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (initial 4) a05) a02) a03) a12) a05) a02) a03) a10) a03) a12) a05) a15) a12) a05) a02) a03) a10
noncomputable def seventhBranchA02A03A12A10A15 (seventh : GoAction) : Bool :=
  TNF.checkFrom leaf 89
    (TNF.grow
      (TNF.grow
        (TNF.grow
          (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a12)
          a10)
        a15)
      seventh)
    (sixthTableA02A03A12A10A15.set a02.next true seventh)
    (stepGo beforeSeventhA02A03A12A10A15 seventh)
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a00 : seventhBranchA02A03A12A10A15 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
set_option maxRecDepth 10000 in
theorem seventhBranchA02A03A12A10A15_a01 : seventhBranchA02A03A12A10A15 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a02 : seventhBranchA02A03A12A10A15 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a03 : seventhBranchA02A03A12A10A15 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a04 : seventhBranchA02A03A12A10A15 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a05 : seventhBranchA02A03A12A10A15 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a06 : seventhBranchA02A03A12A10A15 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a07 : seventhBranchA02A03A12A10A15 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a08 : seventhBranchA02A03A12A10A15 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a09 : seventhBranchA02A03A12A10A15 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a10 : seventhBranchA02A03A12A10A15 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a11 : seventhBranchA02A03A12A10A15 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a12 : seventhBranchA02A03A12A10A15 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a13 : seventhBranchA02A03A12A10A15 a13 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a14 : seventhBranchA02A03A12A10A15 a14 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A10A15_a15 : seventhBranchA02A03A12A10A15 a15 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A10_a15 : sixthBranchA02A03A12A10 a15 = true := by
  have hAll : (TNF.canonicalActions 4).all seventhBranchA02A03A12A10A15 = true :=
    bb4AllCanonical4 _
      seventhBranchA02A03A12A10A15_a00 seventhBranchA02A03A12A10A15_a01 seventhBranchA02A03A12A10A15_a02 seventhBranchA02A03A12A10A15_a03
      seventhBranchA02A03A12A10A15_a04 seventhBranchA02A03A12A10A15_a05 seventhBranchA02A03A12A10A15_a06 seventhBranchA02A03A12A10A15_a07
      seventhBranchA02A03A12A10A15_a08 seventhBranchA02A03A12A10A15_a09 seventhBranchA02A03A12A10A15_a10 seventhBranchA02A03A12A10A15_a11
      seventhBranchA02A03A12A10A15_a12 seventhBranchA02A03A12A10A15_a13 seventhBranchA02A03A12A10A15_a14 seventhBranchA02A03A12A10A15_a15
  unfold sixthBranchA02A03A12A10
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a10 : fifthBranchA02A03A12 a10 = true := by
  have hAll : (TNF.canonicalActions 4).all sixthBranchA02A03A12A10 = true :=
    bb4AllCanonical4 _
      sixthBranchA02A03A12A10_a00 sixthBranchA02A03A12A10_a01 sixthBranchA02A03A12A10_a02 sixthBranchA02A03A12A10_a03
      sixthBranchA02A03A12A10_a04 sixthBranchA02A03A12A10_a05 sixthBranchA02A03A12A10_a06 sixthBranchA02A03A12A10_a07
      sixthBranchA02A03A12A10_a08 sixthBranchA02A03A12A10_a09 sixthBranchA02A03A12A10_a10 sixthBranchA02A03A12A10_a11
      sixthBranchA02A03A12A10_a12 sixthBranchA02A03A12A10_a13 sixthBranchA02A03A12A10_a14 sixthBranchA02A03A12A10_a15
  unfold fifthBranchA02A03A12
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
noncomputable def fifthTableA02A03A12A11 : PTable :=
  fourthTableA02A03A12.set a03.next true a11
noncomputable def beforeSixthA02A03A12A11 : Config 4 :=
  stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (initial 4) a05) a02) a03) a12) a05) a02) a03) a11) a12
noncomputable def sixthBranchA02A03A12A11 (sixth : GoAction) : Bool :=
  TNF.checkFrom leaf 97
    (TNF.grow
      (TNF.grow
        (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a12)
        a11)
      sixth)
    (fifthTableA02A03A12A11.set (0 : Fin 4) true sixth)
    (stepGo beforeSixthA02A03A12A11 sixth)
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a00 : sixthBranchA02A03A12A11 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a01 : sixthBranchA02A03A12A11 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a02 : sixthBranchA02A03A12A11 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a03 : sixthBranchA02A03A12A11 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a04 : sixthBranchA02A03A12A11 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a05 : sixthBranchA02A03A12A11 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a06 : sixthBranchA02A03A12A11 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a07 : sixthBranchA02A03A12A11 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a08 : sixthBranchA02A03A12A11 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a09 : sixthBranchA02A03A12A11 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a10 : sixthBranchA02A03A12A11 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a11 : sixthBranchA02A03A12A11 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a12 : sixthBranchA02A03A12A11 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a13 : sixthBranchA02A03A12A11 a13 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a14 : sixthBranchA02A03A12A11 a14 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A11_a15 : sixthBranchA02A03A12A11 a15 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a11 : fifthBranchA02A03A12 a11 = true := by
  have hAll : (TNF.canonicalActions 4).all sixthBranchA02A03A12A11 = true :=
    bb4AllCanonical4 _
      sixthBranchA02A03A12A11_a00 sixthBranchA02A03A12A11_a01 sixthBranchA02A03A12A11_a02 sixthBranchA02A03A12A11_a03
      sixthBranchA02A03A12A11_a04 sixthBranchA02A03A12A11_a05 sixthBranchA02A03A12A11_a06 sixthBranchA02A03A12A11_a07
      sixthBranchA02A03A12A11_a08 sixthBranchA02A03A12A11_a09 sixthBranchA02A03A12A11_a10 sixthBranchA02A03A12A11_a11
      sixthBranchA02A03A12A11_a12 sixthBranchA02A03A12A11_a13 sixthBranchA02A03A12A11_a14 sixthBranchA02A03A12A11_a15
  unfold fifthBranchA02A03A12
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a12 : fifthBranchA02A03A12 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
noncomputable def fifthTableA02A03A12A13 : PTable :=
  fourthTableA02A03A12.set a03.next true a13
noncomputable def beforeSixthA02A03A12A13 : Config 4 :=
  stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (initial 4) a05) a02) a03) a12) a05) a02) a03) a13) a02
noncomputable def sixthBranchA02A03A12A13 (sixth : GoAction) : Bool :=
  TNF.checkFrom leaf 97
    (TNF.grow
      (TNF.grow
        (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a12)
        a13)
      sixth)
    (fifthTableA02A03A12A13.set a02.next true sixth)
    (stepGo beforeSixthA02A03A12A13 sixth)
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a00 : sixthBranchA02A03A12A13 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a01 : sixthBranchA02A03A12A13 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a02 : sixthBranchA02A03A12A13 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a03 : sixthBranchA02A03A12A13 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a04 : sixthBranchA02A03A12A13 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a05 : sixthBranchA02A03A12A13 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a06 : sixthBranchA02A03A12A13 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a07 : sixthBranchA02A03A12A13 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a08 : sixthBranchA02A03A12A13 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a09 : sixthBranchA02A03A12A13 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
noncomputable def sixthTableA02A03A12A13A10 : PTable :=
  fifthTableA02A03A12A13.set a02.next true a10
noncomputable def beforeSeventhA02A03A12A13A10 : Config 4 :=
  stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (initial 4) a05) a02) a03) a12) a05) a02) a03) a13) a02) a10) a03) a12) a05
noncomputable def seventhBranchA02A03A12A13A10 (seventh : GoAction) : Bool :=
  TNF.checkFrom leaf 93
    (TNF.grow
      (TNF.grow
        (TNF.grow
          (TNF.grow (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a03) a12)
          a13)
        a10)
      seventh)
    (sixthTableA02A03A12A13A10.set a05.next true seventh)
    (stepGo beforeSeventhA02A03A12A13A10 seventh)
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A00 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a00 : seventhBranchA02A03A12A13A10 a00 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A01 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a01 : seventhBranchA02A03A12A13A10 a01 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A02 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a02 : seventhBranchA02A03A12A13A10 a02 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A03 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a03 : seventhBranchA02A03A12A13A10 a03 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A04 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem seventhBranchA02A03A12A13A10_a04 : seventhBranchA02A03A12A13A10 a04 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A05 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a05 : seventhBranchA02A03A12A13A10 a05 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A06 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a06 : seventhBranchA02A03A12A13A10 a06 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A07 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
set_option maxRecDepth 10000 in
theorem seventhBranchA02A03A12A13A10_a07 : seventhBranchA02A03A12A13A10 a07 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A08 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a08 : seventhBranchA02A03A12A13A10 a08 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A09 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a09 : seventhBranchA02A03A12A13A10 a09 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a10 : seventhBranchA02A03A12A13A10 a10 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a11 : seventhBranchA02A03A12A13A10 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a12 : seventhBranchA02A03A12A13A10 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a13 : seventhBranchA02A03A12A13A10 a13 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a14 : seventhBranchA02A03A12A13A10 a14 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem seventhBranchA02A03A12A13A10_a15 : seventhBranchA02A03A12A13A10 a15 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A10 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a10 : sixthBranchA02A03A12A13 a10 = true := by
  have hAll : (TNF.canonicalActions 4).all seventhBranchA02A03A12A13A10 = true :=
    bb4AllCanonical4 _
      seventhBranchA02A03A12A13A10_a00 seventhBranchA02A03A12A13A10_a01 seventhBranchA02A03A12A13A10_a02 seventhBranchA02A03A12A13A10_a03
      seventhBranchA02A03A12A13A10_a04 seventhBranchA02A03A12A13A10_a05 seventhBranchA02A03A12A13A10_a06 seventhBranchA02A03A12A13A10_a07
      seventhBranchA02A03A12A13A10_a08 seventhBranchA02A03A12A13A10_a09 seventhBranchA02A03A12A13A10_a10 seventhBranchA02A03A12A13A10_a11
      seventhBranchA02A03A12A13A10_a12 seventhBranchA02A03A12A13A10_a13 seventhBranchA02A03A12A13A10_a14 seventhBranchA02A03A12A13A10_a15
  unfold sixthBranchA02A03A12A13
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A11 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a11 : sixthBranchA02A03A12A13 a11 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A12 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a12 : sixthBranchA02A03A12A13 a12 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a13 : sixthBranchA02A03A12A13 a13 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A14 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a14 : sixthBranchA02A03A12A13 a14 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13.A15 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem sixthBranchA02A03A12A13_a15 : sixthBranchA02A03A12A13 a15 = true := by decide +kernel
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A03.A12.A13 -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
theorem fifthBranchA02A03A12_a13 : fifthBranchA02A03A12 a13 = true := by
  have hAll : (TNF.canonicalActions 4).all sixthBranchA02A03A12A13 = true :=
    bb4AllCanonical4 _
      sixthBranchA02A03A12A13_a00 sixthBranchA02A03A12A13_a01 sixthBranchA02A03A12A13_a02 sixthBranchA02A03A12A13_a03
      sixthBranchA02A03A12A13_a04 sixthBranchA02A03A12A13_a05 sixthBranchA02A03A12A13_a06 sixthBranchA02A03A12A13_a07
      sixthBranchA02A03A12A13_a08 sixthBranchA02A03A12A13_a09 sixthBranchA02A03A12A13_a10 sixthBranchA02A03A12A13_a11
      sixthBranchA02A03A12A13_a12 sixthBranchA02A03A12A13_a13 sixthBranchA02A03A12A13_a14 sixthBranchA02A03A12A13_a15
  unfold fifthBranchA02A03A12
  repeat (refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_)
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, hAll⟩
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end
