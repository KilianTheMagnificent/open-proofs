import Mathlib.Data.Int.Basic

/-! Integer-only certificates for panels of columns. Each binary digit of an input
word stores a sign. The widening operation and the two masks pack many inner
products into one exact integer identity. -/

namespace OpenProofs.Lib.Hadamard

def pickMask (w h : ℕ) : ℕ := (2^(w*h)-1)/(2^w-1)

def panelWord (n h s w : ℕ) : ℕ :=
  ((w >>> (11*s)) % 2^(11*h)) * pickMask (11*n-11) h

def panelSum (small window magic large off : ℕ) (ws : List ℕ) : ℤ :=
  ws.foldr (fun w rest =>
    let a := w &&& small
    let b := (((w >>> off) % window) * magic) &&& large
    (((2*a : ℕ) : ℤ) - small) * (((2*b : ℕ) : ℤ) - large) + rest) 0

def panelCheck (n h s : ℕ) (ws : List ℕ) : Bool :=
  panelSum (pickMask 11 n) (2^(11*h)) (pickMask (11*n-11) h) (pickMask (11*n) h) (11*s) ws ==
    ((n * 2^(11*s) * pickMask (11*(n+1)) h : ℕ) : ℤ)

/-- Consecutive checked panels, starting at column zero. -/
inductive PanelCover (n : ℕ) (ws : List ℕ) : ℕ → Prop where
  | empty : PanelCover n ws 0
  | next {s h : ℕ} : PanelCover n ws s → h+1 ≤ n → panelCheck n h s ws = true →
      PanelCover n ws (s+h)

/-- Insert ten zero bits between successive bits of a word of at most 1024 bits. -/
def widenWord (a : ℕ) : ℕ :=
  let a := (a ||| (a <<< 5120)) &&& ((2^512-1) * pickMask 5632 2)
  let a := (a ||| (a <<< 2560)) &&& ((2^256-1) * pickMask 2816 4)
  let a := (a ||| (a <<< 1280)) &&& ((2^128-1) * pickMask 1408 8)
  let a := (a ||| (a <<< 640)) &&& ((2^64-1) * pickMask 704 16)
  let a := (a ||| (a <<< 320)) &&& ((2^32-1) * pickMask 352 32)
  let a := (a ||| (a <<< 160)) &&& ((2^16-1) * pickMask 176 64)
  let a := (a ||| (a <<< 80)) &&& ((2^8-1) * pickMask 88 128)
  let a := (a ||| (a <<< 40)) &&& ((2^4-1) * pickMask 44 256)
  let a := (a ||| (a <<< 20)) &&& ((2^2-1) * pickMask 22 512)
  let a := (a ||| (a <<< 10)) &&& ((2^1-1) * pickMask 11 1024)
  a

end OpenProofs.Lib.Hadamard
