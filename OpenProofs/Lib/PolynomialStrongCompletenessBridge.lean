import FormalConjectures.ErdosProblems.«351»
import OpenProofs.Lib.P283Imported.Bundle13

/-! Relate the imported positive-leading corollary to the current problem 351 definitions. -/
namespace OpenProofs.Lib.PolynomialStrongCompletenessBridge
open Polynomial
lemma pe_complete_image (P : ℚ[X]) (h : 0 < P.leadingCoeff) :
    Erdos351.HasCompleteImage P := by
  simpa only [Erdos351.HasCompleteImage, Erdos351.IsStronglyComplete, Erdos351.imageSet,
    P283Imported.PolynomialEgyptianSums.IsStronglyComplete,
    P283Imported.PolynomialEgyptianSums.imageSet] using
    P283Imported.PolynomialEgyptianSums.corollary_7_pos_leading P h
end OpenProofs.Lib.PolynomialStrongCompletenessBridge
