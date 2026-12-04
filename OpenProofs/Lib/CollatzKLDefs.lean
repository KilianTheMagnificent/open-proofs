/-!
# Boolean checkers for Krasikov–Lagarias weight certificates (definitions only)

Kept free of imports so that the large certificate data files load quickly.  Soundness is proved
in `OpenProofs.Lib.CollatzKLCheck`.
-/

namespace OpenProofs.Lib.CollatzKLCheck

/-- Minimum, written with a kernel-friendly comparison. -/
def klMin (a b : Nat) : Nat := cond (Nat.ble a b) a b

/-- The certificate inequality at the residue `r`, as a boolean: with `q = ((2 r - 1) mod 3 M3) / 3`,
`D * w r ≤ A2 * w (2 r mod 3 M3) + A32 * d r`, where `d r` is the minimum of `w` over the three
lifts `q, q + M3, q + 2 M3` when `r ≡ 2 (mod 3)` and `0` otherwise.  Residues divisible by `3`
only need weight `0`. -/
def klChk (M3 D A2 A32 Wmax : Nat) (w : Nat → Nat) (r : Nat) : Bool :=
  cond (Nat.beq (r % 3) 0) (Nat.beq (w r) 0)
    (Nat.ble (w r) Wmax &&
      Nat.ble (D * w r)
        (A2 * w ((2 * r) % (3 * M3)) +
          A32 * cond (Nat.beq (r % 3) 2)
            (klMin (w (((2 * r - 1) % (3 * M3)) / 3))
              (klMin (w (((2 * r - 1) % (3 * M3)) / 3 + M3))
                (w (((2 * r - 1) % (3 * M3)) / 3 + 2 * M3))))
            0))

/-- `klRange P lo cnt`: `P` holds at `lo, lo + 1, …, lo + cnt - 1`. -/
def klRange (P : Nat → Bool) (lo : Nat) (cnt : Nat) : Bool :=
  Nat.rec true (fun i ih => P (lo + i) && ih) cnt

end OpenProofs.Lib.CollatzKLCheck
