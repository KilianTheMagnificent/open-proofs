import Mathlib

namespace OpenProofs.Lib.A92243

def limit : ℕ := 1833291

def stripe (c p : ℕ) : ℕ :=
  ((1 <<< (c * p)) - 1) / ((1 <<< p) - 1)

def strikes (base w p : ℕ) : ℕ :=
  let s := p * p / 2
  let phase := (base - s) % p
  if base + w ≤ s then 0 else
    (stripe ((w + phase) / p + 1) p >>> phase) <<< (s - base)

def smallPrime (p : ℕ) : Bool :=
  (List.range 21).all fun k => (p == 2*k+3) || (p % (2*k+3) != 0)

def divisorBlock (b : ℕ) : List ℕ :=
  ((List.range 32).map (fun j => 2 * (32 * b + j) + 3)).filter smallPrime

def blockMask (base w b : ℕ) : ℕ :=
  (divisorBlock b).foldl (fun m p => m ||| strikes base w p) 0

def primeMask (base w : ℕ) : ℕ :=
  let active := min w (limit - base)
  let ones := (1 <<< active) - 1
  let composite := (List.range 30).foldl (fun m b => m ||| blockMask base active b)
    (if base = 0 then 1 else 0)
  ones ^^^ (ones &&& composite)

inductive GapSum where
  | empty
  | single (p : ℕ)
  | many (count first second penult last pos neg : ℕ)

def up (a b c : ℕ) := if b - a < c - b then 1 else 0
def down (a b c : ℕ) := if c - b < b - a then 1 else 0

def merge : GapSum → GapSum → GapSum
  | .empty, r => r
  | l, .empty => l
  | .single p, .single q => .many 2 p q p q 0 0
  | .single p, .many c a b u v x y =>
    .many (1+c) p a u v (x+up p a b) (y+down p a b)
  | .many c a b u v x y, .single q =>
    .many (c+1) a b v q (x+up u v q) (y+down u v q)
  | .many c a b u v x y, .many d e f g h z t =>
    .many (c+d) a b g h (x+z+up u v e+up v e f) (y+t+down u v e+down v e f)

def evalChunk (d : ℕ) : ℕ → ℕ → GapSum :=
  Nat.rec (fun base mask => if mask.testBit 0 then .single (2*base+1) else .empty)
    (fun d ih base mask =>
      if mask = 0 then .empty else
        let w := 1 <<< d
        merge (ih base (mask &&& ((1 <<< w)-1))) (ih (base+w) (mask >>> w))) d

def slice (b : ℕ) : GapSum :=
  evalChunk 16 (65536*b) (primeMask (65536*b) 65536)

def tally (b : ℕ) := (List.range b).foldl (fun s i => merge s (slice i)) (.single 2)

end OpenProofs.Lib.A92243
