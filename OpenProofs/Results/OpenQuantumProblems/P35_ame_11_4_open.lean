import FormalConjectures.OpenQuantumProblems.«35»

/-!
# `OpenQuantumProblem35.ame_11_4_open`

Upstream: `OpenQuantumProblem35.ame_11_4_open` (category research solved), `FormalConjectures/OpenQuantumProblems/35.lean` line 859.
Proof idea: Construct the 11-ququart graph state over `GF(4)` defined by the symmetric circulant
adjacency matrix `G` with first row `(0, 0, 0, 1, ω, ω, ω, ω, 1, 0, 0)`. Each computational-basis
string `x : Fin 11 → Fin 4` gets amplitude `(± 1) / 2048` whose sign is `(-1)^phase(x)`, where
`phase(x) ∈ ZMod 2` is the `GF(4) → ZMod 2` trace of the upper-triangular quadratic form
`∑_{i < j} G i j * x_i * x_j`. Since `4^11 = 2048^2`, the state has unit `L²` norm and every
5-party reduced density matrix has diagonal entries `4^6 / 4^11 = 1 / 4^5`. For distinct
5-party configurations `x ≠ y`, shifting a traced-out party `k` by `a ∈ GF(4)` flips the
relative phase by `tr(a * ∑_m G k m * d_m)` where `d` is the difference supported on the 5
kept parties. By cyclic symmetry of `G`, every 5-subset of `Fin 11` shifts to one of 42
canonical subsets, each of which has an explicit `GF(4)` right-inverse across the 5-vs-6 cut,
guaranteeing some traced-out `k` with nonzero linear form and an involution on the traced-out
configurations that negates every summand, forcing all off-diagonal entries to vanish.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OpenProofs.OpenQuantumProblem35

/- ### Finite field `GF(4)` on `Fin 4` -/

private def gf4Add (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 1 => 2
  | 3, 2 => 1
  | _, _ => 0

private def gf4Mul (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 1, _ => b
  | _, 1 => a
  | 2, 2 => 3
  | 2, 3 => 1
  | 3, 2 => 1
  | 3, 3 => 2
  | _, _ => 0

private def gf4TrRaw (a : Fin 4) : ZMod 2 :=
  if a.1 = 2 ∨ a.1 = 3 then 1 else 0

@[ext]
private structure GF4 where
  val : Fin 4

private instance : Zero GF4 := ⟨⟨0⟩⟩
private instance : One GF4 := ⟨⟨1⟩⟩
private instance : Add GF4 := ⟨fun a b => ⟨gf4Add a.val b.val⟩⟩
private instance : Mul GF4 := ⟨fun a b => ⟨gf4Mul a.val b.val⟩⟩

private lemma gf4_add_assoc (a b c : GF4) : (a + b) + c = a + (b + c) := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
  apply GF4.ext; revert a b c; decide

private lemma gf4_zero_add (a : GF4) : 0 + a = a := by
  rcases a with ⟨a⟩; apply GF4.ext; revert a; decide

private lemma gf4_add_zero (a : GF4) : a + 0 = a := by
  rcases a with ⟨a⟩; apply GF4.ext; revert a; decide

private lemma gf4_add_comm (a b : GF4) : a + b = b + a := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; apply GF4.ext; revert a b; decide

private lemma gf4_add_self (a : GF4) : a + a = 0 := by
  rcases a with ⟨a⟩; apply GF4.ext; revert a; decide

private lemma gf4_add_cancel_right (a b : GF4) : (a + b) + b = a := by
  rw [gf4_add_assoc, gf4_add_self, gf4_add_zero]

private lemma gf4_add_eq_zero_iff (a b : GF4) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· + b) h
    simpa [gf4_add_cancel_right, gf4_zero_add] using this
  · rintro rfl
    exact gf4_add_self a

private lemma gf4_left_distrib (a b c : GF4) : a * (b + c) = a * b + a * c := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
  apply GF4.ext; revert a b c; decide

private lemma gf4_right_distrib (a b c : GF4) : (a + b) * c = a * c + b * c := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
  apply GF4.ext; revert a b c; decide

private lemma gf4_zero_mul (a : GF4) : 0 * a = 0 := by
  rcases a with ⟨a⟩; apply GF4.ext; revert a; decide

private lemma gf4_mul_zero (a : GF4) : a * 0 = 0 := by
  rcases a with ⟨a⟩; apply GF4.ext; revert a; decide

private lemma gf4_mul_assoc (a b c : GF4) : (a * b) * c = a * (b * c) := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
  apply GF4.ext; revert a b c; decide

private lemma gf4_one_mul (a : GF4) : 1 * a = a := by
  rcases a with ⟨a⟩; apply GF4.ext; revert a; decide

private lemma gf4_mul_one (a : GF4) : a * 1 = a := by
  rcases a with ⟨a⟩; apply GF4.ext; revert a; decide

private lemma gf4_mul_comm (a b : GF4) : a * b = b * a := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; apply GF4.ext; revert a b; decide

private instance : CommSemiring GF4 where
  add_assoc := gf4_add_assoc
  zero_add := gf4_zero_add
  add_zero := gf4_add_zero
  nsmul := nsmulRec
  add_comm := gf4_add_comm
  left_distrib := gf4_left_distrib
  right_distrib := gf4_right_distrib
  zero_mul := gf4_zero_mul
  mul_zero := gf4_mul_zero
  mul_assoc := gf4_mul_assoc
  one_mul := gf4_one_mul
  mul_one := gf4_mul_one
  mul_comm := gf4_mul_comm

private def gf4Tr : GF4 →+ ZMod 2 where
  toFun a := gf4TrRaw a.val
  map_zero' := by decide
  map_add' a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    revert a b; decide

private lemma exists_gf4Tr_mul (c : GF4) (hc : c ≠ 0) :
    ∃ a : GF4, gf4Tr (a * c) = 1 := by
  rcases c with ⟨c⟩
  have hc' : c ≠ 0 := fun h => hc (by rw [h]; rfl)
  clear hc
  have hex : ∃ a : Fin 4, gf4TrRaw (gf4Mul a c) = 1 := by
    revert c hc'; decide
  rcases hex with ⟨a, ha⟩
  exact ⟨⟨a⟩, ha⟩

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_add_cancel_left (x y : ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_add_self, zero_add]

/- ### Circulant adjacency matrix over `GF(4)` -/

private def row0 (k : Fin 11) : Fin 4 :=
  match k.1 with
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 1
  | _ => 0

private def graphRaw (i j : Fin 11) : Fin 4 :=
  row0 (j - i)

private def graphG (i j : Fin 11) : GF4 :=
  ⟨graphRaw i j⟩

private lemma graphG_self (i : Fin 11) : graphG i i = 0 := by
  apply GF4.ext; revert i; decide

private lemma graphG_symm (i j : Fin 11) : graphG i j = graphG j i := by
  apply GF4.ext; revert i j; decide

private lemma graphG_shift (i j s : Fin 11) : graphG (i + s) (j + s) = graphG i j := by
  simp [graphG, graphRaw]

private lemma fin11_univ :
    (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
  decide

private lemma sum_fin11 {α : Type*} [AddCommMonoid α] (g : Fin 11 → α) :
    (∑ k : Fin 11, g k) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 := by
  rw [fin11_univ]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ac_rfl

private def gf4Sum11 (f : Fin 11 → Fin 4) : Fin 4 :=
  gf4Add (gf4Add (gf4Add (gf4Add (f 0) (f 1)) (gf4Add (f 2) (f 3)))
                 (gf4Add (gf4Add (f 4) (f 5)) (gf4Add (f 6) (f 7))))
         (gf4Add (gf4Add (f 8) (f 9)) (f 10))

private lemma sum_fin11_gf4 (f : Fin 11 → Fin 4) :
    (∑ k : Fin 11, (⟨f k⟩ : GF4)) = ⟨gf4Sum11 f⟩ := by
  rw [sum_fin11]
  have hreassoc : ∀ g : Fin 11 → GF4,
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 =
        (((g 0 + g 1) + (g 2 + g 3)) + ((g 4 + g 5) + (g 6 + g 7))) + ((g 8 + g 9) + g 10) := by
    intro g; ac_rfl
  rw [hreassoc (fun k => ⟨f k⟩)]
  rfl

/- ### Bitmasks and cyclic orbit reduction for 5-subsets of `Fin 11` -/

private def pow2 (i : Fin 11) : Nat :=
  match i.1 with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32
  | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512 | _ => 1024

private def pow2Sub11 (s : Fin 11) : Nat :=
  match s.1 with
  | 0 => 2048 | 1 => 1024 | 2 => 512 | 3 => 256 | 4 => 128 | 5 => 64
  | 6 => 32 | 7 => 16 | 8 => 8 | 9 => 4 | _ => 2

private lemma pow2_eq (i : Fin 11) : pow2 i = 2 ^ i.1 := by
  fin_cases i <;> rfl

private lemma pow2Sub11_eq (s : Fin 11) : pow2Sub11 s = 2 ^ (11 - s.1) := by
  fin_cases s <;> rfl

private lemma pow2_mul_pow2Sub11 (s : Fin 11) : pow2 s * pow2Sub11 s = 2048 := by
  fin_cases s <;> rfl

private def bitAt (m : Fin 2048) (i : Fin 11) : Bool :=
  (m.1 / pow2 i) % 2 == 1

private def maskOfNat (S : Fin 11 → Bool) : Nat :=
  (if S 0 then 1 else 0) + (if S 1 then 2 else 0) + (if S 2 then 4 else 0) +
  (if S 3 then 8 else 0) + (if S 4 then 16 else 0) + (if S 5 then 32 else 0) +
  (if S 6 then 64 else 0) + (if S 7 then 128 else 0) + (if S 8 then 256 else 0) +
  (if S 9 then 512 else 0) + (if S 10 then 1024 else 0)

private lemma ite_bool_le (b : Bool) (c : Nat) : (if b then c else 0) ≤ c := by
  cases b <;> simp

private lemma maskOfNat_lt (S : Fin 11 → Bool) : maskOfNat S < 2048 := by
  unfold maskOfNat
  have h0 := ite_bool_le (S 0) 1
  have h1 := ite_bool_le (S 1) 2
  have h2 := ite_bool_le (S 2) 4
  have h3 := ite_bool_le (S 3) 8
  have h4 := ite_bool_le (S 4) 16
  have h5 := ite_bool_le (S 5) 32
  have h6 := ite_bool_le (S 6) 64
  have h7 := ite_bool_le (S 7) 128
  have h8 := ite_bool_le (S 8) 256
  have h9 := ite_bool_le (S 9) 512
  have h10 := ite_bool_le (S 10) 1024
  omega

private def maskOf (S : Fin 11 → Bool) : Fin 2048 :=
  ⟨maskOfNat S, maskOfNat_lt S⟩

private lemma bit_extract (L H p : Nat) (b : Bool) (hp : 0 < p) (hL : L < p) :
    ((L + (if b then p else 0) + 2 * p * H) / p % 2 == 1) = b := by
  cases b
  · have h1 : (L + 2 * p * H) / p = 2 * H := by
      rw [show 2 * p * H = p * (2 * H) by ring]
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hL, Nat.zero_add]
    simp [h1]
  · have h1 : (L + p + 2 * p * H) / p = 1 + 2 * H := by
      rw [show L + p + 2 * p * H = L + p * (1 + 2 * H) by ring]
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hL, Nat.zero_add]
    simp [h1]

private lemma bitAt_maskOf (S : Fin 11 → Bool) (i : Fin 11) :
    bitAt (maskOf S) i = S i := by
  let b : Fin 11 → Nat := fun j => if S j then 1 else 0
  have hb : ∀ j : Fin 11, b j ≤ 1 := fun j => by dsimp [b]; cases S j <;> simp
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  have h8 := hb 8; have h9 := hb 9; have h10 := hb 10
  have hsc : ∀ (j : Fin 11) (c : Nat), (if S j then c else 0) = c * b j := by
    intro j c; dsimp [b]; cases S j <;> simp
  have hmask : maskOfNat S =
      b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
      64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10 := by
    unfold maskOfNat
    rw [hsc 0 1, hsc 1 2, hsc 2 4, hsc 3 8, hsc 4 16, hsc 5 32,
      hsc 6 64, hsc 7 128, hsc 8 256, hsc 9 512, hsc 10 1024, one_mul]
  fin_cases i
  · dsimp only [bitAt, maskOf, pow2]; rw [hmask]
    have heq : b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
        64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10 =
        0 + (if S 0 then 1 else 0) + 2 * 1 * (b 1 + 2 * b 2 + 4 * b 3 + 8 * b 4 +
        16 * b 5 + 32 * b 6 + 64 * b 7 + 128 * b 8 + 256 * b 9 + 512 * b 10) := by
      rw [hsc 0 1]; omega
    rw [heq]; exact bit_extract _ _ 1 (S 0) (by decide) (by omega)
  · dsimp only [bitAt, maskOf, pow2]; rw [hmask]
    have heq : b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
        64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10 =
        b 0 + (if S 1 then 2 else 0) + 2 * 2 * (b 2 + 2 * b 3 + 4 * b 4 + 8 * b 5 +
        16 * b 6 + 32 * b 7 + 64 * b 8 + 128 * b 9 + 256 * b 10) := by
      rw [hsc 1 2]; omega
    rw [heq]; exact bit_extract _ _ 2 (S 1) (by decide) (by omega)
  · dsimp only [bitAt, maskOf, pow2]; rw [hmask]
    have heq : b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
        64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10 =
        (b 0 + 2 * b 1) + (if S 2 then 4 else 0) + 2 * 4 * (b 3 + 2 * b 4 + 4 * b 5 +
        8 * b 6 + 16 * b 7 + 32 * b 8 + 64 * b 9 + 128 * b 10) := by
      rw [hsc 2 4]; omega
    rw [heq]; exact bit_extract _ _ 4 (S 2) (by decide) (by omega)
  · dsimp only [bitAt, maskOf, pow2]; rw [hmask]
    have heq : b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
        64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10 =
        (b 0 + 2 * b 1 + 4 * b 2) + (if S 3 then 8 else 0) + 2 * 8 * (b 4 + 2 * b 5 +
        4 * b 6 + 8 * b 7 + 16 * b 8 + 32 * b 9 + 64 * b 10) := by
      rw [hsc 3 8]; omega
    rw [heq]; exact bit_extract _ _ 8 (S 3) (by decide) (by omega)
  · dsimp only [bitAt, maskOf, pow2]; rw [hmask]
    have heq : b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
        64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10 =
        (b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3) + (if S 4 then 16 else 0) + 2 * 16 *
        (b 5 + 2 * b 6 + 4 * b 7 + 8 * b 8 + 16 * b 9 + 32 * b 10) := by
      rw [hsc 4 16]; omega
    rw [heq]; exact bit_extract _ _ 16 (S 4) (by decide) (by omega)
  · dsimp only [bitAt, maskOf, pow2]; rw [hmask]
    have heq : b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
        64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10 =
        (b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4) + (if S 5 then 32 else 0) + 2 * 32 *
        (b 6 + 2 * b 7 + 4 * b 8 + 8 * b 9 + 16 * b 10) := by
      rw [hsc 5 32]; omega
    rw [heq]; exact bit_extract _ _ 32 (S 5) (by decide) (by omega)
  · dsimp only [bitAt, maskOf, pow2]; rw [hmask]
    have heq : b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
        64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10 =
        (b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5) +
        (if S 6 then 64 else 0) + 2 * 64 * (b 7 + 2 * b 8 + 4 * b 9 + 8 * b 10) := by
      rw [hsc 6 64]; omega
    rw [heq]; exact bit_extract _ _ 64 (S 6) (by decide) (by omega)
  · dsimp only [bitAt, maskOf, pow2]; rw [hmask]
    have heq : b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
        64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10 =
        (b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 + 64 * b 6) +
        (if S 7 then 128 else 0) + 2 * 128 * (b 8 + 2 * b 9 + 4 * b 10) := by
      rw [hsc 7 128]; omega
    rw [heq]; exact bit_extract _ _ 128 (S 7) (by decide) (by omega)
  · dsimp only [bitAt, maskOf, pow2]; rw [hmask]
    have heq : b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
        64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10 =
        (b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 + 64 * b 6 + 128 * b 7) +
        (if S 8 then 256 else 0) + 2 * 256 * (b 9 + 2 * b 10) := by
      rw [hsc 8 256]; omega
    rw [heq]; exact bit_extract _ _ 256 (S 8) (by decide) (by omega)
  · dsimp only [bitAt, maskOf, pow2]; rw [hmask]
    have heq : b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
        64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10 =
        (b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 + 64 * b 6 + 128 * b 7 +
        256 * b 8) + (if S 9 then 512 else 0) + 2 * 512 * b 10 := by
      rw [hsc 9 512]
    rw [heq]; exact bit_extract _ _ 512 (S 9) (by decide) (by omega)
  · dsimp only [bitAt, maskOf, pow2]; rw [hmask]
    have heq : b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
        64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10 =
        (b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 + 64 * b 6 + 128 * b 7 +
        256 * b 8 + 512 * b 9) + (if S 10 then 1024 else 0) + 2 * 1024 * 0 := by
      rw [hsc 10 1024]; omega
    rw [heq]; exact bit_extract _ _ 1024 (S 10) (by decide) (by omega)

private def popcount11 (m : Fin 2048) : Nat :=
  (if bitAt m 0 then 1 else 0) + (if bitAt m 1 then 1 else 0) +
  (if bitAt m 2 then 1 else 0) + (if bitAt m 3 then 1 else 0) +
  (if bitAt m 4 then 1 else 0) + (if bitAt m 5 then 1 else 0) +
  (if bitAt m 6 then 1 else 0) + (if bitAt m 7 then 1 else 0) +
  (if bitAt m 8 then 1 else 0) + (if bitAt m 9 then 1 else 0) +
  (if bitAt m 10 then 1 else 0)

private lemma popcount11_maskOf (S : Fin 11 → Bool) :
    popcount11 (maskOf S) = (Finset.univ.filter (fun x : Fin 11 => S x = true)).card := by
  rw [Finset.card_filter, sum_fin11]
  simp only [popcount11, bitAt_maskOf]

private def rotMaskNat (m : Fin 2048) (s : Fin 11) : Nat :=
  if s.1 = 0 then m.1 else m.1 / pow2 s + (m.1 % pow2 s) * pow2Sub11 s

private lemma rotMaskNat_lt (m : Fin 2048) (s : Fin 11) : rotMaskNat m s < 2048 := by
  unfold rotMaskNat
  split_ifs with hs
  · exact m.2
  · have hmul : pow2 s * pow2Sub11 s = 2048 := pow2_mul_pow2Sub11 s
    have hpos : 0 < pow2 s := by rw [pow2_eq]; positivity
    have hdiv : m.1 / pow2 s < pow2Sub11 s :=
      Nat.div_lt_of_lt_mul (by rw [hmul]; exact m.2)
    have hmod : m.1 % pow2 s < pow2 s := Nat.mod_lt _ hpos
    have hle : m.1 % pow2 s + 1 ≤ pow2 s := hmod
    have h1 : (m.1 % pow2 s + 1) * pow2Sub11 s ≤ pow2 s * pow2Sub11 s :=
      Nat.mul_le_mul_right _ hle
    rw [Nat.add_mul, Nat.one_mul, hmul] at h1
    omega

private def rotMask (m : Fin 2048) (s : Fin 11) : Fin 2048 :=
  ⟨rotMaskNat m s, rotMaskNat_lt m s⟩

private lemma bitAt_rotMask (m : Fin 2048) (s i : Fin 11) :
    bitAt (rotMask m s) i = bitAt m (i + s) := by
  by_cases hs : s.1 = 0
  · have hs0 : s = 0 := Fin.ext hs
    subst hs0
    simp [bitAt, rotMask, rotMaskNat]
  · simp only [bitAt, rotMask, rotMaskNat, if_neg hs, pow2_eq, pow2Sub11_eq]
    congr 1
    by_cases hi : i.1 < 11 - s.1
    · have hadd : (i + s).1 = i.1 + s.1 := by
        rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
      rw [hadd]
      have hsub : 11 - s.1 = i.1 + (11 - s.1 - i.1) := by omega
      have hsub1 : 11 - s.1 - i.1 = (11 - s.1 - i.1 - 1) + 1 := by omega
      have hpow : 2 ^ (11 - s.1) = 2 ^ i.1 * (2 * 2 ^ (11 - s.1 - i.1 - 1)) := by
        calc
          2 ^ (11 - s.1) = 2 ^ (i.1 + (11 - s.1 - i.1)) := by rw [← hsub]
          _ = 2 ^ i.1 * 2 ^ (11 - s.1 - i.1) := by rw [pow_add]
          _ = 2 ^ i.1 * 2 ^ ((11 - s.1 - i.1 - 1) + 1) := by rw [← hsub1]
          _ = 2 ^ i.1 * (2 * 2 ^ (11 - s.1 - i.1 - 1)) := by rw [pow_succ]; ring
      have hdiv :
          (m.1 / 2 ^ s.1 + m.1 % 2 ^ s.1 * 2 ^ (11 - s.1)) / 2 ^ i.1 =
            (m.1 / 2 ^ s.1) / 2 ^ i.1 + 2 * (m.1 % 2 ^ s.1 * 2 ^ (11 - s.1 - i.1 - 1)) := by
        rw [hpow, show m.1 % 2 ^ s.1 * (2 ^ i.1 * (2 * 2 ^ (11 - s.1 - i.1 - 1))) =
          2 ^ i.1 * (2 * (m.1 % 2 ^ s.1 * 2 ^ (11 - s.1 - i.1 - 1))) by ring]
        rw [Nat.add_mul_div_left _ _ (by positivity)]
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm s.1 i.1]
    · set t : Nat := i.1 - (11 - s.1)
      have hit : i.1 = (11 - s.1) + t := by omega
      have hts : t < s.1 := by omega
      have hadd : (i + s).1 = t := by
        rw [Fin.val_add]
        have heq : i.1 + s.1 = t + 11 := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hadd, hit, pow_add, ← Nat.div_div_eq_div_mul]
      have hm_lt : m.1 < 2 ^ s.1 * 2 ^ (11 - s.1) := by
        rw [← pow_add, show s.1 + (11 - s.1) = 11 by omega]
        exact m.2
      have hhi_lt : m.1 / 2 ^ s.1 < 2 ^ (11 - s.1) := Nat.div_lt_of_lt_mul hm_lt
      have hstep1 :
          (m.1 / 2 ^ s.1 + m.1 % 2 ^ s.1 * 2 ^ (11 - s.1)) / 2 ^ (11 - s.1) = m.1 % 2 ^ s.1 := by
        rw [Nat.mul_comm (m.1 % 2 ^ s.1), Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt hhi_lt, Nat.zero_add]
      rw [hstep1]
      have hs_eq : s.1 = t + ((s.1 - t - 1) + 1) := by omega
      have hpow_s : 2 ^ s.1 = 2 ^ t * (2 * 2 ^ (s.1 - t - 1)) := by
        calc
          2 ^ s.1 = 2 ^ (t + ((s.1 - t - 1) + 1)) := by rw [← hs_eq]
          _ = 2 ^ t * 2 ^ ((s.1 - t - 1) + 1) := by rw [pow_add]
          _ = 2 ^ t * (2 * 2 ^ (s.1 - t - 1)) := by rw [pow_succ]; ring
      have hdecomp : m.1 = m.1 % 2 ^ s.1 + 2 ^ t * (2 * (2 ^ (s.1 - t - 1) * (m.1 / 2 ^ s.1))) := by
        calc
          m.1 = m.1 % 2 ^ s.1 + 2 ^ s.1 * (m.1 / 2 ^ s.1) := (Nat.mod_add_div m.1 (2 ^ s.1)).symm
          _ = m.1 % 2 ^ s.1 + (2 ^ t * (2 * 2 ^ (s.1 - t - 1))) * (m.1 / 2 ^ s.1) := by
            rw [hpow_s]
          _ = m.1 % 2 ^ s.1 + 2 ^ t * (2 * (2 ^ (s.1 - t - 1) * (m.1 / 2 ^ s.1))) := by ring
      conv_rhs => rw [hdecomp]
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

/- ### 42 canonical 5-subsets and explicit `GF(4)` right-inverses -/

private def canonMaskVal (r : Fin 42) : Nat :=
  match r.1 with
  | 0 => 31
  | 1 => 47
  | 2 => 55
  | 3 => 59
  | 4 => 61
  | 5 => 79
  | 6 => 87
  | 7 => 91
  | 8 => 93
  | 9 => 103
  | 10 => 107
  | 11 => 109
  | 12 => 115
  | 13 => 117
  | 14 => 121
  | 15 => 143
  | 16 => 151
  | 17 => 155
  | 18 => 157
  | 19 => 167
  | 20 => 171
  | 21 => 173
  | 22 => 179
  | 23 => 181
  | 24 => 185
  | 25 => 199
  | 26 => 203
  | 27 => 205
  | 28 => 211
  | 29 => 213
  | 30 => 217
  | 31 => 229
  | 32 => 233
  | 33 => 295
  | 34 => 299
  | 35 => 301
  | 36 => 307
  | 37 => 309
  | 38 => 331
  | 39 => 333
  | 40 => 339
  | _ => 341

private lemma canonMaskVal_lt (r : Fin 42) : canonMaskVal r < 2048 := by
  revert r; decide

private def canonMask (r : Fin 42) : Fin 2048 :=
  ⟨canonMaskVal r, canonMaskVal_lt r⟩

private def orbitIdx (c : Nat) : Option (Fin 42) :=
  match c with
  | 31 => some 0
  | 47 => some 1
  | 55 => some 2
  | 59 => some 3
  | 61 => some 4
  | 79 => some 5
  | 87 => some 6
  | 91 => some 7
  | 93 => some 8
  | 103 => some 9
  | 107 => some 10
  | 109 => some 11
  | 115 => some 12
  | 117 => some 13
  | 121 => some 14
  | 143 => some 15
  | 151 => some 16
  | 155 => some 17
  | 157 => some 18
  | 167 => some 19
  | 171 => some 20
  | 173 => some 21
  | 179 => some 22
  | 181 => some 23
  | 185 => some 24
  | 199 => some 25
  | 203 => some 26
  | 205 => some 27
  | 211 => some 28
  | 213 => some 29
  | 217 => some 30
  | 229 => some 31
  | 233 => some 32
  | 295 => some 33
  | 299 => some 34
  | 301 => some 35
  | 307 => some 36
  | 309 => some 37
  | 331 => some 38
  | 333 => some 39
  | 339 => some 40
  | 341 => some 41
  | _ => none

private lemma orbitIdx_sound (c : Nat) (r : Fin 42) (h : orbitIdx c = some r) :
    c = canonMaskVal r := by
  unfold orbitIdx at h
  split at h <;> cases h <;> rfl

private def findOrbit (m : Fin 2048) : Option (Fin 11 × Fin 42) :=
  match orbitIdx (rotMaskNat m 0) with
  | some r => some (0, r)
  | none =>
  match orbitIdx (rotMaskNat m 1) with
  | some r => some (1, r)
  | none =>
  match orbitIdx (rotMaskNat m 2) with
  | some r => some (2, r)
  | none =>
  match orbitIdx (rotMaskNat m 3) with
  | some r => some (3, r)
  | none =>
  match orbitIdx (rotMaskNat m 4) with
  | some r => some (4, r)
  | none =>
  match orbitIdx (rotMaskNat m 5) with
  | some r => some (5, r)
  | none =>
  match orbitIdx (rotMaskNat m 6) with
  | some r => some (6, r)
  | none =>
  match orbitIdx (rotMaskNat m 7) with
  | some r => some (7, r)
  | none =>
  match orbitIdx (rotMaskNat m 8) with
  | some r => some (8, r)
  | none =>
  match orbitIdx (rotMaskNat m 9) with
  | some r => some (9, r)
  | none =>
  match orbitIdx (rotMaskNat m 10) with
  | some r => some (10, r)
  | none => none

private lemma findOrbit_sound (m : Fin 2048) (s : Fin 11) (r : Fin 42)
    (h : findOrbit m = some (s, r)) :
    rotMask m s = canonMask r := by
  unfold findOrbit at h
  rcases h0 : orbitIdx (rotMaskNat m 0) with _ | r0 <;> rw [h0] at h
  · rcases h1 : orbitIdx (rotMaskNat m 1) with _ | r1 <;> rw [h1] at h
    · rcases h2 : orbitIdx (rotMaskNat m 2) with _ | r2 <;> rw [h2] at h
      · rcases h3 : orbitIdx (rotMaskNat m 3) with _ | r3 <;> rw [h3] at h
        · rcases h4 : orbitIdx (rotMaskNat m 4) with _ | r4 <;> rw [h4] at h
          · rcases h5 : orbitIdx (rotMaskNat m 5) with _ | r5 <;> rw [h5] at h
            · rcases h6 : orbitIdx (rotMaskNat m 6) with _ | r6 <;> rw [h6] at h
              · rcases h7 : orbitIdx (rotMaskNat m 7) with _ | r7 <;> rw [h7] at h
                · rcases h8 : orbitIdx (rotMaskNat m 8) with _ | r8 <;> rw [h8] at h
                  · rcases h9 : orbitIdx (rotMaskNat m 9) with _ | r9 <;> rw [h9] at h
                    · rcases h10 : orbitIdx (rotMaskNat m 10) with _ | r10 <;> rw [h10] at h
                      · cases h
                      · cases h; exact Fin.ext (orbitIdx_sound _ _ h10)
                    · cases h; exact Fin.ext (orbitIdx_sound _ _ h9)
                  · cases h; exact Fin.ext (orbitIdx_sound _ _ h8)
                · cases h; exact Fin.ext (orbitIdx_sound _ _ h7)
              · cases h; exact Fin.ext (orbitIdx_sound _ _ h6)
            · cases h; exact Fin.ext (orbitIdx_sound _ _ h5)
          · cases h; exact Fin.ext (orbitIdx_sound _ _ h4)
        · cases h; exact Fin.ext (orbitIdx_sound _ _ h3)
      · cases h; exact Fin.ext (orbitIdx_sound _ _ h2)
    · cases h; exact Fin.ext (orbitIdx_sound _ _ h1)
  · cases h; exact Fin.ext (orbitIdx_sound _ _ h0)

private lemma findOrbit_isSome_aux :
    ∀ (a : Fin 16) (b : Fin 16) (c : Fin 8),
      let m : Fin 2048 := ⟨(a.1 * 16 + b.1) * 8 + c.1, by omega⟩
      popcount11 m = 5 → (findOrbit m).isSome = true := by decide

private lemma findOrbit_isSome (m : Fin 2048) (hp : popcount11 m = 5) :
    (findOrbit m).isSome = true := by
  let a : Fin 16 := ⟨m.1 / 128, by omega⟩
  let b : Fin 16 := ⟨(m.1 % 128) / 8, by omega⟩
  let c : Fin 8 := ⟨m.1 % 8, by omega⟩
  have hm : m = ⟨(a.1 * 16 + b.1) * 8 + c.1, by omega⟩ := Fin.ext (by dsimp [a, b, c]; omega)
  rw [hm] at hp ⊢
  exact findOrbit_isSome_aux a b c hp

private def col11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Fin 4) (k : Fin 11) : Fin 4 :=
  match k.1 with
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4
  | 5 => c5 | 6 => c6 | 7 => c7 | 8 => c8 | 9 => c9
  | _ => c10

private def cols5 (a0 a1 a2 a3 a4 : Fin 11)
    (c0 c1 c2 c3 c4 : Fin 11 → Fin 4) (k a : Fin 11) : Fin 4 :=
  if a = a0 then c0 k
  else if a = a1 then c1 k
  else if a = a2 then c2 k
  else if a = a3 then c3 k
  else if a = a4 then c4 k
  else 0

private def canonB (r : Fin 42) (k a : Fin 11) : Fin 4 :=
  match r.1 with
  | 0 => cols5 0 1 2 3 4
      (col11 0 0 0 0 0 2 3 1 1 2 0) (col11 0 0 0 0 0 3 1 2 0 1 0)
      (col11 0 0 0 0 0 3 3 1 2 1 0) (col11 0 0 0 0 0 3 3 3 1 3 0)
      (col11 0 0 0 0 0 2 3 3 3 2 0) k a
  | 1 => cols5 0 1 2 3 5
      (col11 0 0 0 0 2 0 0 2 1 3 0) (col11 0 0 0 0 2 0 0 3 2 1 0)
      (col11 0 0 0 0 0 0 2 0 3 2 0) (col11 0 0 0 0 0 0 2 2 0 0 0)
      (col11 0 0 0 0 1 0 0 0 2 2 0) k a
  | 2 => cols5 0 1 2 4 5
      (col11 0 0 0 1 0 0 0 0 0 0 0) (col11 0 0 0 1 0 0 3 2 3 2 0)
      (col11 0 0 0 0 0 0 0 2 3 2 0) (col11 0 0 0 0 0 0 1 1 0 0 0)
      (col11 0 0 0 3 0 0 3 2 1 0 0) k a
  | 3 => cols5 0 1 3 4 5
      (col11 0 0 2 0 0 0 1 2 0 1 0) (col11 0 0 2 0 0 0 2 3 2 0 0)
      (col11 0 0 0 0 0 0 0 2 3 2 0) (col11 0 0 0 0 0 0 1 0 2 1 0)
      (col11 0 0 1 0 0 0 0 0 0 0 0) k a
  | 4 => cols5 0 2 3 4 5
      (col11 0 1 0 0 0 0 0 2 2 0 0) (col11 0 3 0 0 0 0 2 2 0 3 0)
      (col11 0 3 0 0 0 0 2 0 3 1 0) (col11 0 2 0 0 0 0 0 1 2 3 0)
      (col11 0 2 0 0 0 0 0 3 1 2 0) k a
  | 5 => cols5 0 1 2 3 6
      (col11 0 0 0 0 0 0 0 2 2 0 0) (col11 0 0 0 0 1 0 0 3 3 0 0)
      (col11 0 0 0 0 2 1 0 2 2 0 0) (col11 0 0 0 0 3 1 0 0 3 0 0)
      (col11 0 0 0 0 3 0 0 0 1 1 0) k a
  | 6 => cols5 0 1 2 4 6
      (col11 0 0 0 1 0 1 0 1 0 0 3) (col11 0 0 0 0 0 2 0 3 2 0 0)
      (col11 0 0 0 2 0 0 0 3 3 0 1) (col11 0 0 0 1 0 1 0 3 2 0 3)
      (col11 0 0 0 0 0 1 0 1 0 0 3) k a
  | 7 => cols5 0 1 3 4 6
      (col11 0 0 2 0 0 1 0 0 3 3 0) (col11 0 0 2 0 0 2 0 0 3 3 0)
      (col11 0 0 1 0 0 0 0 2 3 2 0) (col11 0 0 2 0 0 1 0 2 1 3 0)
      (col11 0 0 3 0 0 0 0 0 0 0 0) k a
  | 8 => cols5 0 2 3 4 6
      (col11 0 2 0 0 0 0 0 3 0 3 0) (col11 0 3 0 0 0 1 0 1 0 1 0)
      (col11 0 0 0 0 0 1 0 2 1 0 0) (col11 0 2 0 0 0 0 0 1 2 3 0)
      (col11 0 2 0 0 0 0 0 3 1 2 0) k a
  | 9 => cols5 0 1 2 5 6
      (col11 0 0 0 2 1 0 0 1 3 2 0) (col11 0 0 0 3 3 0 0 2 1 3 0)
      (col11 0 0 0 1 2 0 0 0 2 1 0) (col11 0 0 0 1 3 0 0 2 3 1 0)
      (col11 0 0 0 3 1 0 0 1 3 2 0) k a
  | 10 => cols5 0 1 3 5 6
      (col11 0 0 2 0 3 0 0 3 1 0 2) (col11 0 0 3 0 0 0 0 1 2 0 3)
      (col11 0 0 1 0 3 0 0 1 3 0 1) (col11 0 0 1 0 2 0 0 3 2 0 1)
      (col11 0 0 0 0 1 0 0 2 1 0 3) k a
  | 11 => cols5 0 2 3 5 6
      (col11 0 0 0 0 3 0 0 0 0 0 0) (col11 0 2 0 0 2 0 0 2 0 0 2)
      (col11 0 2 0 0 1 0 0 1 0 0 2) (col11 0 0 0 0 2 0 0 1 1 0 0)
      (col11 0 3 0 0 2 0 0 1 1 0 0) k a
  | 12 => cols5 0 1 4 5 6
      (col11 0 0 0 1 0 0 0 1 2 1 0) (col11 0 0 1 2 0 0 0 2 1 0 0)
      (col11 0 0 2 1 0 0 0 0 1 2 0) (col11 0 0 1 0 0 0 0 2 3 2 0)
      (col11 0 0 0 0 0 0 0 1 2 1 0) k a
  | 13 => cols5 0 2 4 5 6
      (col11 0 2 0 3 0 0 0 3 3 0 0) (col11 0 3 0 3 0 0 0 3 2 2 0)
      (col11 0 2 0 0 0 0 0 1 2 3 0) (col11 0 0 0 2 0 0 0 0 2 2 0)
      (col11 0 2 0 2 0 0 0 3 3 0 0) k a
  | 14 => cols5 0 3 4 5 6
      (col11 0 0 3 0 0 0 0 0 1 1 0) (col11 0 1 3 0 0 0 0 0 0 3 0)
      (col11 0 2 0 0 0 0 0 1 2 3 0) (col11 0 1 2 0 0 0 0 2 3 1 0)
      (col11 0 3 2 0 0 0 0 1 2 3 0) k a
  | 15 => cols5 0 1 2 3 7
      (col11 0 0 0 0 0 1 2 0 0 1 0) (col11 0 0 0 0 0 2 3 0 2 0 0)
      (col11 0 0 0 0 0 0 2 0 3 2 0) (col11 0 0 0 0 0 1 0 0 2 1 0)
      (col11 0 0 0 0 1 0 0 0 2 2 0) k a
  | 16 => cols5 0 1 2 4 7
      (col11 0 0 0 0 0 3 2 0 3 3 0) (col11 0 0 0 0 0 1 3 0 3 3 0)
      (col11 0 0 0 0 0 2 2 0 0 0 0) (col11 0 0 0 0 0 1 0 0 2 1 0)
      (col11 0 0 0 3 0 2 1 0 2 2 0) k a
  | 17 => cols5 0 1 3 4 7
      (col11 0 0 0 0 0 1 0 0 3 3 0) (col11 0 0 0 0 0 2 0 0 3 3 0)
      (col11 0 0 0 0 0 1 1 0 0 0 0) (col11 0 0 0 0 0 0 1 0 2 1 0)
      (col11 0 0 3 0 0 0 0 0 0 0 0) k a
  | 18 => cols5 0 2 3 4 7
      (col11 0 0 0 0 0 0 0 0 1 1 0) (col11 0 0 0 0 0 1 0 0 2 2 0)
      (col11 0 0 0 0 0 2 1 0 1 1 0) (col11 0 0 0 0 0 3 1 0 3 0 0)
      (col11 0 3 0 0 0 2 3 0 2 0 0) k a
  | 19 => cols5 0 1 2 5 7
      (col11 0 0 0 0 3 0 3 0 1 0 3) (col11 0 0 0 3 2 0 3 0 1 0 3)
      (col11 0 0 0 3 1 0 3 0 0 0 0) (col11 0 0 0 0 2 0 3 0 2 0 2)
      (col11 0 0 0 3 2 0 2 0 3 0 2) k a
  | 20 => cols5 0 1 3 5 7
      (col11 0 0 0 0 3 0 3 0 1 0 3) (col11 0 0 2 0 2 0 2 0 0 0 1)
      (col11 0 0 3 0 2 0 3 0 2 0 3) (col11 0 0 2 0 3 0 1 0 3 0 0)
      (col11 0 0 2 0 2 0 3 0 2 0 0) k a
  | 21 => cols5 0 2 3 5 7
      (col11 0 0 0 0 3 0 3 0 1 0 3) (col11 0 3 0 0 1 0 2 0 1 0 0)
      (col11 0 1 0 0 3 0 3 0 0 0 1) (col11 0 3 0 0 0 0 1 0 2 0 1)
      (col11 0 0 0 0 0 0 1 0 2 0 1) k a
  | 22 => cols5 0 1 4 5 7
      (col11 0 0 3 3 0 0 2 0 1 1 0) (col11 0 0 3 3 0 0 1 0 1 1 0)
      (col11 0 0 0 0 0 0 1 0 2 1 0) (col11 0 0 2 2 0 0 2 0 1 1 0)
      (col11 0 0 2 1 0 0 1 0 3 3 0) k a
  | 23 => cols5 0 2 4 5 7
      (col11 0 1 0 1 0 0 3 0 1 2 0) (col11 0 1 0 1 0 0 0 0 1 2 0)
      (col11 0 3 0 3 0 0 1 0 1 0 0) (col11 0 2 0 2 0 0 1 0 0 1 0)
      (col11 0 3 0 0 0 0 2 0 3 1 0) k a
  | 24 => cols5 0 3 4 5 7
      (col11 0 1 1 0 0 0 1 0 3 0 0) (col11 0 2 2 0 0 0 3 0 1 0 0)
      (col11 0 0 0 0 0 0 1 0 2 1 0) (col11 0 2 2 0 0 0 2 0 3 2 0)
      (col11 0 1 2 0 0 0 1 0 2 1 0) k a
  | 25 => cols5 0 1 2 6 7
      (col11 0 0 0 1 2 2 0 0 0 1 0) (col11 0 0 0 2 3 1 0 0 1 2 0)
      (col11 0 0 0 1 2 0 0 0 2 1 0) (col11 0 0 0 0 0 1 0 0 2 1 0)
      (col11 0 0 0 0 1 2 0 0 1 0 0) k a
  | 26 => cols5 0 1 3 6 7
      (col11 0 0 3 0 1 1 0 0 1 1 0) (col11 0 0 3 0 1 2 0 0 1 1 0)
      (col11 0 0 1 0 2 1 0 0 1 2 0) (col11 0 0 1 0 2 0 0 0 3 3 0)
      (col11 0 0 2 0 2 0 0 0 3 3 0) k a
  | 27 => cols5 0 2 3 6 7
      (col11 0 1 0 0 2 0 0 0 2 2 0) (col11 0 2 0 0 3 1 0 0 3 3 0)
      (col11 0 1 0 0 2 1 0 0 1 2 0) (col11 0 1 0 0 2 0 0 0 3 3 0)
      (col11 0 2 0 0 2 0 0 0 3 3 0) k a
  | 28 => cols5 0 1 4 6 7
      (col11 0 0 1 3 0 3 0 0 3 0 3) (col11 0 0 1 3 0 0 0 0 3 0 3)
      (col11 0 0 2 1 0 2 0 0 2 0 1) (col11 0 0 0 3 0 1 0 0 1 0 1)
      (col11 0 0 3 3 0 1 0 0 1 0 1) k a
  | 29 => cols5 0 2 4 6 7
      (col11 0 2 0 2 0 2 0 0 0 1 0) (col11 0 3 0 3 0 2 0 0 0 2 0)
      (col11 0 2 0 2 0 3 0 0 3 1 0) (col11 0 2 0 2 0 2 0 0 1 0 0)
      (col11 0 0 0 3 0 0 0 0 3 3 0) k a
  | 30 => cols5 0 3 4 6 7
      (col11 0 0 0 0 0 3 0 0 0 0 0) (col11 0 1 1 0 0 2 0 0 3 0 0)
      (col11 0 1 1 0 0 0 0 0 0 0 0) (col11 0 0 0 0 0 3 0 0 1 1 0)
      (col11 0 0 3 0 0 3 0 0 1 1 0) k a
  | 31 => cols5 0 2 5 6 7
      (col11 0 3 0 3 0 0 0 0 2 2 0) (col11 0 0 0 1 2 0 0 0 2 1 0)
      (col11 0 3 0 1 3 0 0 0 0 0 0) (col11 0 1 0 0 2 0 0 0 3 3 0)
      (col11 0 1 0 1 1 0 0 0 3 3 0) k a
  | 32 => cols5 0 3 5 6 7
      (col11 0 0 1 0 2 0 0 0 2 2 0) (col11 0 1 2 0 1 0 0 0 2 1 0)
      (col11 0 2 2 0 0 0 0 0 0 0 0) (col11 0 1 0 0 2 0 0 0 3 3 0)
      (col11 0 0 2 0 2 0 0 0 3 3 0) k a
  | 33 => cols5 0 1 2 5 8
      (col11 0 0 0 1 1 0 1 0 0 3 3) (col11 0 0 0 2 2 0 3 0 0 2 2)
      (col11 0 0 0 3 3 0 1 0 0 1 1) (col11 0 0 0 2 2 0 3 0 0 3 0)
      (col11 0 0 0 0 3 0 3 0 0 2 2) k a
  | 34 => cols5 0 1 3 5 8
      (col11 0 0 2 0 2 0 0 1 0 0 1) (col11 0 0 2 0 2 0 2 0 0 0 1)
      (col11 0 0 0 0 0 0 2 2 0 0 0) (col11 0 0 0 0 0 0 2 2 0 0 3)
      (col11 0 0 3 0 0 0 1 1 0 0 2) k a
  | 35 => cols5 0 2 3 5 8
      (col11 0 2 0 0 2 0 2 3 0 0 2) (col11 0 2 0 0 2 0 0 2 0 0 2)
      (col11 0 0 0 0 0 0 2 2 0 0 0) (col11 0 1 0 0 1 0 2 3 0 0 2)
      (col11 0 2 0 0 1 0 2 3 0 0 2) k a
  | 36 => cols5 0 1 4 5 8
      (col11 0 0 3 3 0 0 2 3 0 2 0) (col11 0 0 3 3 0 0 1 3 0 2 0)
      (col11 0 0 0 0 0 0 1 1 0 0 0) (col11 0 0 2 2 0 0 2 3 0 2 0)
      (col11 0 0 2 1 0 0 1 2 0 1 0) k a
  | 37 => cols5 0 2 4 5 8
      (col11 0 2 0 2 0 0 3 1 0 2 0) (col11 0 2 0 2 0 0 0 1 0 2 0)
      (col11 0 0 0 0 0 0 1 1 0 0 0) (col11 0 2 0 2 0 0 1 0 0 1 0)
      (col11 0 1 0 2 0 0 2 3 0 1 0) k a
  | 38 => cols5 0 1 3 6 8
      (col11 0 0 1 0 1 0 0 2 0 2 0) (col11 0 0 3 0 0 1 0 1 0 1 0)
      (col11 0 0 2 0 1 1 0 0 0 3 0) (col11 0 0 0 0 2 3 0 1 0 1 0)
      (col11 0 0 3 0 2 3 0 1 0 1 0) k a
  | 39 => cols5 0 2 3 6 8
      (col11 0 1 0 0 1 0 0 2 0 2 0) (col11 0 3 0 0 0 1 0 1 0 1 0)
      (col11 0 2 0 0 1 1 0 0 0 3 0) (col11 0 2 0 0 2 0 0 2 0 2 0)
      (col11 0 1 0 0 2 0 0 2 0 2 0) k a
  | 40 => cols5 0 1 4 6 8
      (col11 0 0 3 0 0 1 0 2 0 1 0) (col11 0 0 3 1 0 3 0 0 0 0 0)
      (col11 0 0 0 2 0 3 0 2 0 2 0) (col11 0 0 3 2 0 2 0 3 0 2 0)
      (col11 0 0 0 2 0 2 0 3 0 2 0) k a
  | _ => cols5 0 2 4 6 8
      (col11 0 2 0 1 0 1 0 1 0 2 0) (col11 0 3 0 0 0 1 0 1 0 1 0)
      (col11 0 2 0 2 0 0 0 1 0 1 0) (col11 0 2 0 3 0 2 0 0 0 1 0)
      (col11 0 0 0 2 0 2 0 3 0 2 0) k a

private lemma canonB_all :
    ∀ (q : Fin 7) (t : Fin 6) (a₁ a₂ : Fin 11),
      let r : Fin 42 := ⟨q.1 * 6 + t.1, by omega⟩
      bitAt (canonMask r) a₁ = true → bitAt (canonMask r) a₂ = true →
      gf4Sum11 (fun k => if bitAt (canonMask r) k then 0 else gf4Mul (graphRaw a₁ k) (canonB r k a₂)) =
        if a₁ = a₂ then 1 else 0 := by decide

private lemma canonB_right_inv (r : Fin 42) (a₁ a₂ : Fin 11)
    (h1 : bitAt (canonMask r) a₁ = true) (h2 : bitAt (canonMask r) a₂ = true) :
    (∑ k : Fin 11, if bitAt (canonMask r) k then (0 : GF4) else graphG a₁ k * ⟨canonB r k a₂⟩) =
      if a₁ = a₂ then 1 else 0 := by
  have hraw :
      gf4Sum11 (fun k => if bitAt (canonMask r) k then 0 else gf4Mul (graphRaw a₁ k) (canonB r k a₂)) =
        if a₁ = a₂ then 1 else 0 := by
    let q : Fin 7 := ⟨r.1 / 6, by omega⟩
    let t : Fin 6 := ⟨r.1 % 6, by omega⟩
    have hr : r = ⟨q.1 * 6 + t.1, by omega⟩ := Fin.ext (by dsimp [q, t]; omega)
    rw [hr] at h1 h2 ⊢
    exact canonB_all q t a₁ a₂ h1 h2
  have hsum :
      (∑ k : Fin 11, if bitAt (canonMask r) k then (0 : GF4) else graphG a₁ k * ⟨canonB r k a₂⟩) =
        ⟨gf4Sum11 (fun k => if bitAt (canonMask r) k then 0 else gf4Mul (graphRaw a₁ k) (canonB r k a₂))⟩ := by
    rw [← sum_fin11_gf4]
    refine Finset.sum_congr rfl ?_
    intro k _
    cases bitAt (canonMask r) k <;> rfl
  rw [hsum, hraw]
  split_ifs <;> rfl

private lemma exists_right_inv (S : Fin 11 → Bool)
    (hcard : (Finset.univ.filter (fun x : Fin 11 => S x = true)).card = 5) :
    ∃ B : Fin 11 → Fin 11 → GF4,
      ∀ a₁ a₂ : Fin 11, S a₁ = true → S a₂ = true →
        (∑ k : Fin 11, if S k then (0 : GF4) else graphG a₁ k * B k a₂) =
          if a₁ = a₂ then 1 else 0 := by
  have hp : popcount11 (maskOf S) = 5 := by
    rw [popcount11_maskOf, hcard]
  have hsome : (findOrbit (maskOf S)).isSome = true := findOrbit_isSome (maskOf S) hp
  rcases Option.isSome_iff_exists.mp hsome with ⟨⟨s, r⟩, hfind⟩
  have hrot : rotMask (maskOf S) s = canonMask r := findOrbit_sound _ s r hfind
  have hS : ∀ x : Fin 11, S (x + s) = bitAt (canonMask r) x := by
    intro x
    rw [← hrot, bitAt_rotMask, bitAt_maskOf]
  refine ⟨fun k a => ⟨canonB r (k - s) (a - s)⟩, ?_⟩
  intro a₁ a₂ ha₁ ha₂
  have hb₁ : bitAt (canonMask r) (a₁ - s) = true := by
    rw [← hS (a₁ - s), sub_add_cancel]
    exact ha₁
  have hb₂ : bitAt (canonMask r) (a₂ - s) = true := by
    rw [← hS (a₂ - s), sub_add_cancel]
    exact ha₂
  calc
    (∑ k : Fin 11, if S k then (0 : GF4) else graphG a₁ k * ⟨canonB r (k - s) (a₂ - s)⟩)
        = ∑ k : Fin 11,
            if S (k + s) then (0 : GF4) else graphG a₁ (k + s) * ⟨canonB r ((k + s) - s) (a₂ - s)⟩ :=
          (Equiv.sum_comp (Equiv.addRight s) _).symm
    _ = ∑ k : Fin 11,
            if bitAt (canonMask r) k then (0 : GF4)
            else graphG (a₁ - s) k * ⟨canonB r k (a₂ - s)⟩ := by
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [hS k, add_sub_cancel_right]
          have hg : graphG a₁ (k + s) = graphG (a₁ - s) k := by
            conv_lhs => rw [← sub_add_cancel a₁ s]
            exact graphG_shift (a₁ - s) k s
          rw [hg]
    _ = if a₁ - s = a₂ - s then 1 else 0 := canonB_right_inv r (a₁ - s) (a₂ - s) hb₁ hb₂
    _ = if a₁ = a₂ then 1 else 0 := by
          by_cases h : a₁ = a₂
          · subst h; simp
          · have h' : a₁ - s ≠ a₂ - s := fun heq => h (sub_left_injective heq)
            simp [h, h']

private lemma exists_nonzero_cut (S : Fin 11 → Bool)
    (hcard : (Finset.univ.filter (fun x : Fin 11 => S x = true)).card = 5)
    (d : Fin 11 → GF4)
    (hd_supp : ∀ x : Fin 11, S x = false → d x = 0)
    (hd_ne : ∃ a₀ : Fin 11, S a₀ = true ∧ d a₀ ≠ 0) :
    ∃ k : Fin 11, S k = false ∧ (∑ m : Fin 11, graphG k m * d m) ≠ 0 := by
  rcases exists_right_inv S hcard with ⟨B, hB⟩
  rcases hd_ne with ⟨a₀, ha₀, hda₀⟩
  by_contra h
  push Not at h
  have hzero :
      (∑ k : Fin 11,
        if S k then (0 : GF4) else (∑ m : Fin 11, graphG k m * d m) * B k a₀) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    cases hk : S k
    · simp [h k hk]
    · simp
  have heval :
      (∑ k : Fin 11,
        if S k then (0 : GF4) else (∑ m : Fin 11, graphG k m * d m) * B k a₀) = d a₀ := by
    calc
      (∑ k : Fin 11,
        if S k then (0 : GF4) else (∑ m : Fin 11, graphG k m * d m) * B k a₀)
          = ∑ k : Fin 11, ∑ m : Fin 11,
              if S k then (0 : GF4) else d m * (graphG m k * B k a₀) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            cases hk : S k
            · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_mul]
              refine Finset.sum_congr rfl ?_
              intro m _
              rw [graphG_symm k m]
              ring
            · simp
      _ = ∑ m : Fin 11, ∑ k : Fin 11,
            if S k then (0 : GF4) else d m * (graphG m k * B k a₀) := Finset.sum_comm
      _ = ∑ m : Fin 11,
            d m * (∑ k : Fin 11, if S k then (0 : GF4) else graphG m k * B k a₀) := by
            refine Finset.sum_congr rfl ?_
            intro m _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k _
            cases S k <;> simp
      _ = ∑ m : Fin 11, if m = a₀ then d m else 0 := by
            refine Finset.sum_congr rfl ?_
            intro m _
            cases hm : S m
            · have hne : m ≠ a₀ := by
                intro heq; subst heq; rw [ha₀] at hm; cases hm
              simp [hd_supp m hm, hne]
            · rw [hB m a₀ hm ha₀]
              split_ifs <;> simp
      _ = d a₀ := by simp
  exact hda₀ (heval.symm.trans hzero)

/- ### The 11-ququart graph state and phase shift law -/

private def phaseTerm (w : Config 11 4) (i j : Fin 11) : ZMod 2 :=
  gf4Tr (graphG i j * ⟨w i⟩ * ⟨w j⟩)

private def graphPhase (w : Config 11 4) : ZMod 2 :=
  ∑ i : Fin 11, ∑ j ∈ Finset.univ.filter (fun j : Fin 11 => i < j), phaseTerm w i j

private def graphSign (w : Config 11 4) : ℂ :=
  if graphPhase w = 1 then -1 else 1

private noncomputable def graphState11 : StateVector 11 4 :=
  mkStateVector fun w => graphSign w * (1 / 2048 : ℂ)

private lemma graphState11_apply (w : Config 11 4) :
    graphState11 w = graphSign w * (1 / 2048 : ℂ) := by
  rw [graphState11, mkStateVector_apply]

private lemma graphSign_norm (w : Config 11 4) : ‖graphSign w‖ = 1 := by
  unfold graphSign
  split_ifs <;> simp

private lemma graphSign_star (w : Config 11 4) : star (graphSign w) = graphSign w := by
  unfold graphSign
  split_ifs <;> simp

private lemma graphSign_mul_self (w : Config 11 4) : graphSign w * graphSign w = 1 := by
  unfold graphSign
  split_ifs <;> simp

private lemma zmod2_cases (p : ZMod 2) : p = 0 ∨ p = 1 := by
  fin_cases p
  · left; rfl
  · right; rfl

private lemma graphSign_mul (w₁ w₂ : Config 11 4) :
    graphSign w₁ * graphSign w₂ = if graphPhase w₁ + graphPhase w₂ = 1 then (-1 : ℂ) else 1 := by
  unfold graphSign
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (graphPhase w₁) with h1 | h1 <;>
    rcases zmod2_cases (graphPhase w₂) with h2 | h2 <;>
    rw [h1, h2]
  · simp [h01]
  · simp [h01]
  · simp [h01]
  · simp [h11, h01]

private def shiftAt (k : Fin 11) (a : Fin 4) (w : Config 11 4) : Config 11 4 :=
  Function.update w k (gf4Add (w k) a)

private lemma graphPhase_shiftAt (k : Fin 11) (a : Fin 4) (w : Config 11 4) :
    graphPhase (shiftAt k a w) =
      graphPhase w + gf4Tr (⟨a⟩ * ∑ m : Fin 11, graphG k m * ⟨w m⟩) := by
  have hdiff :
      graphPhase (shiftAt k a w) + graphPhase w =
        gf4Tr (⟨a⟩ * ∑ m : Fin 11, graphG k m * ⟨w m⟩) := by
    let lin : Fin 11 → ZMod 2 := fun m => gf4Tr (⟨a⟩ * (graphG k m * ⟨w m⟩))
    have hlin_k : lin k = 0 := by
      simp [lin, graphG_self]
    have hterm : ∀ i j : Fin 11, i < j →
        phaseTerm (shiftAt k a w) i j + phaseTerm w i j =
          if i = k then lin j else if j = k then lin i else 0 := by
      intro i j hij
      unfold phaseTerm
      rw [← map_add]
      by_cases hik : i = k
      · subst hik
        have hjk : j ≠ i := ne_of_gt hij
        have hwi : (⟨shiftAt i a w i⟩ : GF4) = ⟨w i⟩ + ⟨a⟩ := by
          simp [shiftAt]; rfl
        have hwj : (⟨shiftAt i a w j⟩ : GF4) = ⟨w j⟩ := by
          simp [shiftAt, hjk]
        rw [hwi, hwj, if_pos rfl]
        have halg :
            graphG i j * (⟨w i⟩ + ⟨a⟩) * ⟨w j⟩ + graphG i j * ⟨w i⟩ * ⟨w j⟩ =
              ⟨a⟩ * (graphG i j * ⟨w j⟩) := by
          have h1 :
              graphG i j * (⟨w i⟩ + ⟨a⟩) * ⟨w j⟩ + graphG i j * ⟨w i⟩ * ⟨w j⟩ =
                (graphG i j * ⟨w i⟩ * ⟨w j⟩ + graphG i j * ⟨w i⟩ * ⟨w j⟩) +
                  ⟨a⟩ * (graphG i j * ⟨w j⟩) := by ring
          rw [h1, gf4_add_self, zero_add]
        rw [halg]
      · by_cases hjk : j = k
        · subst hjk
          have hwi : (⟨shiftAt j a w i⟩ : GF4) = ⟨w i⟩ := by
            simp [shiftAt, hik]
          have hwj : (⟨shiftAt j a w j⟩ : GF4) = ⟨w j⟩ + ⟨a⟩ := by
            simp [shiftAt]; rfl
          rw [hwi, hwj, if_neg hik, if_pos rfl]
          have halg :
              graphG i j * ⟨w i⟩ * (⟨w j⟩ + ⟨a⟩) + graphG i j * ⟨w i⟩ * ⟨w j⟩ =
                ⟨a⟩ * (graphG j i * ⟨w i⟩) := by
            rw [graphG_symm i j]
            have h1 :
                graphG j i * ⟨w i⟩ * (⟨w j⟩ + ⟨a⟩) + graphG j i * ⟨w i⟩ * ⟨w j⟩ =
                  (graphG j i * ⟨w i⟩ * ⟨w j⟩ + graphG j i * ⟨w i⟩ * ⟨w j⟩) +
                    ⟨a⟩ * (graphG j i * ⟨w i⟩) := by ring
            rw [h1, gf4_add_self, zero_add]
          rw [halg]
        · have hwi : (⟨shiftAt k a w i⟩ : GF4) = ⟨w i⟩ := by
            simp [shiftAt, hik]
          have hwj : (⟨shiftAt k a w j⟩ : GF4) = ⟨w j⟩ := by
            simp [shiftAt, hjk]
          rw [hwi, hwj, if_neg hik, if_neg hjk, gf4_add_self, map_zero]
    have hsum_combine :
        graphPhase (shiftAt k a w) + graphPhase w =
          ∑ i : Fin 11, ∑ j ∈ Finset.univ.filter (fun j : Fin 11 => i < j),
            (if i = k then lin j else if j = k then lin i else 0) := by
      unfold graphPhase
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      exact hterm i j (Finset.mem_filter.mp hj).2
    rw [hsum_combine]
    have hsplit :
        (∑ i : Fin 11, ∑ j ∈ Finset.univ.filter (fun j : Fin 11 => i < j),
          (if i = k then lin j else if j = k then lin i else 0)) =
          (∑ m : Fin 11, if k < m then lin m else 0) +
            (∑ m : Fin 11, if m < k then lin m else 0) := by
      have houter :
          (∑ i : Fin 11, ∑ j ∈ Finset.univ.filter (fun j : Fin 11 => i < j),
            (if i = k then lin j else if j = k then lin i else 0)) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin 11 => k < j), lin j) +
              (∑ i ∈ Finset.univ.erase k,
                ∑ j ∈ Finset.univ.filter (fun j : Fin 11 => i < j),
                  if j = k then lin i else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        congr 1
        · simp
        · refine Finset.sum_congr rfl ?_
          intro i hi
          have hik : i ≠ k := Finset.ne_of_mem_erase hi
          refine Finset.sum_congr rfl ?_
          intro j _
          simp [hik]
      rw [houter]
      congr 1
      · rw [Finset.sum_filter]
      · calc
          (∑ i ∈ Finset.univ.erase k,
            ∑ j ∈ Finset.univ.filter (fun j : Fin 11 => i < j),
              if j = k then lin i else 0)
              = ∑ i ∈ Finset.univ.erase k, if i < k then lin i else 0 := by
                refine Finset.sum_congr rfl ?_
                intro i _
                rw [Finset.sum_ite_eq']
                by_cases hik : i < k
                · simp [hik]
                · simp [hik]
          _ = ∑ i : Fin 11, if i < k then lin i else 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
                simp
    rw [hsplit, ← Finset.sum_add_distrib]
    have hmerge :
        (∑ m : Fin 11, ((if k < m then lin m else 0) + (if m < k then lin m else 0))) =
          ∑ m : Fin 11, lin m := by
      refine Finset.sum_congr rfl ?_
      intro m _
      rcases lt_trichotomy m k with hlt | rfl | hgt
      · have hnot : ¬ k < m := not_lt.mpr (le_of_lt hlt)
        simp [hlt, hnot]
      · simp [hlin_k]
      · have hnot : ¬ m < k := not_lt.mpr (le_of_lt hgt)
        simp [hgt, hnot]
    rw [hmerge]
    rw [Finset.mul_sum, map_sum]
  have := congrArg (graphPhase w + ·) hdiff
  rw [add_comm (graphPhase (shiftAt k a w)) (graphPhase w), zmod2_add_cancel_left] at this
  exact this

/- ### Normalization and maximally mixed 5-party reductions -/

private def shiftConfig6 (j : Fin 6) (a : Fin 4) : Equiv.Perm (Config 6 4) where
  toFun z := Function.update z j (gf4Add (z j) a)
  invFun z := Function.update z j (gf4Add (z j) a)
  left_inv z := by
    funext i
    by_cases hi : i = j
    · subst hi
      have hcancel : gf4Add (gf4Add (z i) a) a = z i :=
        congrArg GF4.val (gf4_add_cancel_right ⟨z i⟩ ⟨a⟩)
      simp [hcancel]
    · simp [hi]
  right_inv z := by
    funext i
    by_cases hi : i = j
    · subst hi
      have hcancel : gf4Add (gf4Add (z i) a) a = z i :=
        congrArg GF4.val (gf4_add_cancel_right ⟨z i⟩ ⟨a⟩)
      simp [hcancel]
    · simp [hi]

private lemma permuteConfig_combineFirst_shiftConfig6
    (π : Equiv.Perm (Fin 11)) (x : Config 5 4) (z : Config 6 4)
    (k : Fin 11) (hk : ¬ (π k).1 < 5) (a : Fin 4) :
    let j : Fin 6 := ⟨(π k).1 - 5, by omega⟩
    permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) x (shiftConfig6 j a z)) =
      shiftAt k a (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) x z)) := by
  intro j
  funext i
  by_cases hik : i = k
  · subst hik
    simp [permuteConfig, combineFirst, shiftAt, shiftConfig6, hk, j]
  · have hpi_ne : π i ≠ π k := fun h => hik (π.injective h)
    by_cases hlt : (π i).1 < 5
    · simp [permuteConfig, combineFirst, shiftAt, hik, hlt]
    · have hj_ne : (⟨(π i).1 - 5, by omega⟩ : Fin 6) ≠ j := by
        intro hEq
        have hval : (π i).1 - 5 = (π k).1 - 5 := congrArg Fin.val hEq
        have hval_eq : (π i).1 = (π k).1 := by omega
        exact hpi_ne (Fin.ext hval_eq)
      simp [permuteConfig, combineFirst, shiftAt, shiftConfig6, hik, hlt, hj_ne]

private lemma graphState11_isNormalized : IsNormalized graphState11 := by
  have hnorm_sq : ‖graphState11‖ ^ 2 = 1 := by
    calc
      ‖graphState11‖ ^ 2 = ∑ w : Config 11 4, ‖graphState11 w‖ ^ 2 := by
        simpa using (EuclideanSpace.norm_sq_eq graphState11)
      _ = ∑ _w : Config 11 4, ((1 / 2048 : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl ?_
        intro w _
        rw [graphState11_apply, norm_mul, graphSign_norm, one_mul]
        norm_num
      _ = (Fintype.card (Config 11 4) : ℝ) * ((1 / 2048 : ℝ) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
        rw [card_config]
        norm_num
  exact (isNormalized_iff_norm_sq_eq_one graphState11).2 hnorm_sq

private lemma graphState11_reducedDensity_entry
    (π : Equiv.Perm (Fin 11)) (x y : Config 5 4) :
    reducedDensityFirst (n := 11) (d := 4) 5 (by decide) (permuteState π graphState11) x y =
      ((1 / 4194304 : ℂ)) * ∑ z : Config 6 4,
        graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) x z)) *
          graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) y z)) := by
  rw [reducedDensityFirst, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [permuteState_apply, permuteState_apply, graphState11_apply, graphState11_apply]
  rw [star_mul', graphSign_star]
  have hc : (1 / 2048 : ℂ) * star (1 / 2048 : ℂ) = (1 / 4194304 : ℂ) := by
    norm_num
  calc
    graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) x z)) *
        (1 / 2048 : ℂ) *
      (graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) y z)) *
        star (1 / 2048 : ℂ))
        = ((1 / 2048 : ℂ) * star (1 / 2048 : ℂ)) *
            (graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) x z)) *
              graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) y z))) := by
            ring
    _ = (1 / 4194304 : ℂ) *
          (graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) x z)) *
            graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) y z))) := by
          rw [hc]

private lemma graphSign_sum_eq_zero_of_ne
    (π : Equiv.Perm (Fin 11)) {x y : Config 5 4} (hxy : x ≠ y) :
    (∑ z : Config 6 4,
      graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) x z)) *
        graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) y z))) = 0 := by
  let S : Fin 11 → Bool := fun i => decide ((π i).1 < 5)
  have hcard : (Finset.univ.filter (fun i : Fin 11 => S i = true)).card = 5 := by
    have hbij :
        (Finset.univ.filter (fun i : Fin 11 => S i = true)).card =
          (Finset.univ.filter (fun j : Fin 11 => decide (j.1 < 5) = true)).card := by
      refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h
        exact π.injective h
      · intro j hj
        refine ⟨π.symm j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj ⊢
        simpa using hj
    rw [hbij]
    decide
  let d : Fin 11 → GF4 := fun i =>
    if h : (π i).1 < 5 then ⟨x ⟨(π i).1, h⟩⟩ + ⟨y ⟨(π i).1, h⟩⟩ else 0
  have hd_supp : ∀ i : Fin 11, S i = false → d i = 0 := by
    intro i hi
    have hnot : ¬ (π i).1 < 5 := by
      simpa [S] using hi
    simp [d, hnot]
  have hd_ne : ∃ a₀ : Fin 11, S a₀ = true ∧ d a₀ ≠ 0 := by
    have hex : ∃ p : Fin 5, x p ≠ y p := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨p, hp⟩
    let a₀ : Fin 11 := π.symm ⟨p.1, by omega⟩
    have hpa₀ : π a₀ = ⟨p.1, by omega⟩ := by simp [a₀]
    have hlt : (π a₀).1 < 5 := by rw [hpa₀]; exact p.2
    refine ⟨a₀, by simp [S, hlt], ?_⟩
    have hda₀ : d a₀ = ⟨x p⟩ + ⟨y p⟩ := by
      simp only [d, dif_pos hlt]
      have hidx : (⟨(π a₀).1, hlt⟩ : Fin 5) = p := Fin.ext (by simp [hpa₀])
      rw [hidx]
    rw [hda₀]
    intro hzero
    have heq : (⟨x p⟩ : GF4) = ⟨y p⟩ := (gf4_add_eq_zero_iff _ _).mp hzero
    exact hp (congrArg GF4.val heq)
  rcases exists_nonzero_cut S hcard d hd_supp hd_ne with ⟨k, hkS, hLne⟩
  have hk_not : ¬ (π k).1 < 5 := by simpa [S] using hkS
  rcases exists_gf4Tr_mul (∑ m : Fin 11, graphG k m * d m) hLne with ⟨⟨a⟩, ha⟩
  let j : Fin 6 := ⟨(π k).1 - 5, by omega⟩
  let w1 : Config 6 4 → Config 11 4 :=
    fun z => permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) x z)
  let w2 : Config 6 4 → Config 11 4 :=
    fun z => permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) y z)
  have hcoord : ∀ (z : Config 6 4) (m : Fin 11),
      (⟨w1 z m⟩ : GF4) + ⟨w2 z m⟩ = d m := by
    intro z m
    by_cases hlt : (π m).1 < 5
    · simp [w1, w2, d, permuteConfig, combineFirst, hlt]
    · have heq : w1 z m = w2 z m := by
        simp [w1, w2, permuteConfig, combineFirst, hlt]
      rw [heq, gf4_add_self]
      simp [d, hlt]
  let f : Config 6 4 → ℂ := fun z => graphSign (w1 z) * graphSign (w2 z)
  have hneg : ∀ z : Config 6 4, f (shiftConfig6 j a z) = -f z := by
    intro z
    have hf1 : w1 (shiftConfig6 j a z) = shiftAt k a (w1 z) :=
      permuteConfig_combineFirst_shiftConfig6 π x z k hk_not a
    have hf2 : w2 (shiftConfig6 j a z) = shiftAt k a (w2 z) :=
      permuteConfig_combineFirst_shiftConfig6 π y z k hk_not a
    have hphase :
        graphPhase (w1 (shiftConfig6 j a z)) + graphPhase (w2 (shiftConfig6 j a z)) =
          graphPhase (w1 z) + graphPhase (w2 z) + 1 := by
      rw [hf1, hf2, graphPhase_shiftAt, graphPhase_shiftAt]
      have hlin :
          gf4Tr (⟨a⟩ * ∑ m : Fin 11, graphG k m * ⟨w1 z m⟩) +
            gf4Tr (⟨a⟩ * ∑ m : Fin 11, graphG k m * ⟨w2 z m⟩) = 1 := by
        rw [← map_add, ← mul_add, ← Finset.sum_add_distrib]
        have hinner :
            (∑ m : Fin 11, (graphG k m * ⟨w1 z m⟩ + graphG k m * ⟨w2 z m⟩)) =
              ∑ m : Fin 11, graphG k m * d m := by
          refine Finset.sum_congr rfl ?_
          intro m _
          rw [← mul_add, hcoord z m]
        rw [hinner]
        exact ha
      calc
        (graphPhase (w1 z) + gf4Tr (⟨a⟩ * ∑ m : Fin 11, graphG k m * ⟨w1 z m⟩)) +
          (graphPhase (w2 z) + gf4Tr (⟨a⟩ * ∑ m : Fin 11, graphG k m * ⟨w2 z m⟩))
            = (graphPhase (w1 z) + graphPhase (w2 z)) +
                (gf4Tr (⟨a⟩ * ∑ m : Fin 11, graphG k m * ⟨w1 z m⟩) +
                  gf4Tr (⟨a⟩ * ∑ m : Fin 11, graphG k m * ⟨w2 z m⟩)) := by ring
        _ = graphPhase (w1 z) + graphPhase (w2 z) + 1 := by rw [hlin]
    dsimp only [f]
    rw [graphSign_mul, graphSign_mul, hphase]
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_cases (graphPhase (w1 z) + graphPhase (w2 z)) with hp | hp <;> rw [hp]
    · simp [h01]
    · simp [h11, h01]
  have hsum : (∑ z : Config 6 4, f z) = -(∑ z : Config 6 4, f z) := by
    calc
      ∑ z : Config 6 4, f z = ∑ z : Config 6 4, f (shiftConfig6 j a z) :=
        (Equiv.sum_comp (shiftConfig6 j a) f).symm
      _ = ∑ z : Config 6 4, (-f z) := Finset.sum_congr rfl (fun z _ => hneg z)
      _ = -(∑ z : Config 6 4, f z) := Finset.sum_neg_distrib (f := f)
  have h2 : (2 : ℂ) * (∑ z : Config 6 4, f z) = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma graphState11_hasMaximallyMixedFirstReduction (π : Equiv.Perm (Fin 11)) :
    HasMaximallyMixedFirstReduction (n := 11) (d := 4) 5 (by decide)
      (permuteState π graphState11) := by
  rw [HasMaximallyMixedFirstReduction]
  ext x y
  rw [graphState11_reducedDensity_entry, maximallyMixed_apply]
  by_cases hxy : x = y
  · subst hxy
    have hsum :
        (∑ z : Config 6 4,
          graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) x z)) *
            graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) x z))) =
          4096 := by
      calc
        (∑ z : Config 6 4,
          graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) x z)) *
            graphSign (permuteConfig π (combineFirst (n := 11) (d := 4) 5 (by decide) x z)))
            = ∑ _z : Config 6 4, (1 : ℂ) := by
              refine Finset.sum_congr rfl ?_
              intro z _
              exact graphSign_mul_self _
        _ = (Fintype.card (Config 6 4) : ℂ) := by
              simp [Finset.sum_const]
        _ = 4096 := by
              rw [card_config]
              norm_num
    rw [hsum, if_pos rfl, card_config]
    norm_num
  · rw [graphSign_sum_eq_zero_of_ne π hxy, if_neg hxy]
    simp

theorem ame_11_4_open :
    ExistsAME 11 4 := by
  refine ⟨graphState11, graphState11_isNormalized, ?_⟩
  intro π
  exact graphState11_hasMaximallyMixedFirstReduction π

end OpenProofs.OpenQuantumProblem35
