import OpenProofs.Lib.BBFourImported.BB4.Certificates.Common

/-! Explicit equations keep coverage proofs from evaluating entire search trees. -/

namespace OpenProofs.Lib.BBFourImported.BB4.TNF

theorem bb4SearchKnown {leaf : PTable → Config 4 → Bool} {fuel used : Nat}
    {table : PTable} {cfg : Config 4} {state : Fin 4} {action : GoAction}
    (hState : cfg.state = some state)
    (hLookup : table state (Tape.read cfg.tape cfg.head) = some action) :
    checkFrom leaf (fuel + 1) used table cfg =
      checkFrom leaf fuel used table (stepGo cfg action) := by
  simp only [checkFrom, hState, hLookup]

theorem bb4SearchFresh {leaf : PTable → Config 4 → Bool} {fuel used : Nat}
    {table : PTable} {cfg : Config 4} {state : Fin 4}
    (hState : cfg.state = some state)
    (hLookup : table state (Tape.read cfg.tape cfg.head) = none) :
    checkFrom leaf (fuel + 1) used table cfg =
      (haltWritesSafe cfg && (canonicalActions used).all fun action =>
        checkFrom leaf fuel (grow used action)
          (table.set state (Tape.read cfg.tape cfg.head) action) (stepGo cfg action)) := by
  simp only [checkFrom, hState, hLookup]

end OpenProofs.Lib.BBFourImported.BB4.TNF

namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem bb4AllCanonical1 (f : GoAction → Bool)
    (h00 : f a00 = true)
    (h01 : f a01 = true)
    (h04 : f a04 = true)
    (h05 : f a05 = true)
    (h08 : f a08 = true)
    (h09 : f a09 = true)
    (h12 : f a12 = true)
    (h13 : f a13 = true)
    : (TNF.canonicalActions 1).all f = true := by
  rw [canonicalActions_one_eq]
  simp only [List.all_cons, List.all_nil, h00, h01, h04, h05, h08, h09, h12, h13, Bool.and_true]

theorem bb4AllCanonical2 (f : GoAction → Bool)
    (h00 : f a00 = true)
    (h01 : f a01 = true)
    (h02 : f a02 = true)
    (h04 : f a04 = true)
    (h05 : f a05 = true)
    (h06 : f a06 = true)
    (h08 : f a08 = true)
    (h09 : f a09 = true)
    (h10 : f a10 = true)
    (h12 : f a12 = true)
    (h13 : f a13 = true)
    (h14 : f a14 = true)
    : (TNF.canonicalActions 2).all f = true := by
  rw [canonicalActions_two_eq]
  simp only [List.all_cons, List.all_nil, h00, h01, h02, h04, h05, h06, h08, h09, h10, h12, h13, h14, Bool.and_true]

theorem bb4AllCanonical3 (f : GoAction → Bool)
    (h00 : f a00 = true)
    (h01 : f a01 = true)
    (h02 : f a02 = true)
    (h03 : f a03 = true)
    (h04 : f a04 = true)
    (h05 : f a05 = true)
    (h06 : f a06 = true)
    (h07 : f a07 = true)
    (h08 : f a08 = true)
    (h09 : f a09 = true)
    (h10 : f a10 = true)
    (h11 : f a11 = true)
    (h12 : f a12 = true)
    (h13 : f a13 = true)
    (h14 : f a14 = true)
    (h15 : f a15 = true)
    : (TNF.canonicalActions 3).all f = true := by
  rw [canonicalActions_three_eq]
  simp only [List.all_cons, List.all_nil, h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, Bool.and_true]

theorem bb4AllCanonical4 (f : GoAction → Bool)
    (h00 : f a00 = true)
    (h01 : f a01 = true)
    (h02 : f a02 = true)
    (h03 : f a03 = true)
    (h04 : f a04 = true)
    (h05 : f a05 = true)
    (h06 : f a06 = true)
    (h07 : f a07 = true)
    (h08 : f a08 = true)
    (h09 : f a09 = true)
    (h10 : f a10 = true)
    (h11 : f a11 = true)
    (h12 : f a12 = true)
    (h13 : f a13 = true)
    (h14 : f a14 = true)
    (h15 : f a15 = true)
    : (TNF.canonicalActions 4).all f = true := by
  rw [canonicalActions_four_eq]
  simp only [List.all_cons, List.all_nil, h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, Bool.and_true]

end OpenProofs.Lib.BBFourImported.BB4.Certificates
