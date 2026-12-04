import FormalConjectures.ErdosProblems.«427»

/-!
# `Erdos427.erdos_427.variants.of_shiu`

Upstream: `Erdos427.erdos_427.variants.of_shiu` (category research solved), `FormalConjectures/ErdosProblems/427.lean` line 86.
Proof idea: Given `n` and `d ≠ 0`, apply Shiu's theorem with length `d`, residue `1`, and modulus `d`
to obtain an index `m > n` such that `p_m, …, p_{m + d - 1}` are all congruent to `1 (mod d)`. Let
`S = ∑_{i=n}^{m-1} p_i` and `r = d - S % d ∈ {1, …, d}`. Then the block of `(m - n) + r ≥ 1`
consecutive primes starting at `p_n` sums to `S + r ≡ 0 (mod d)`.
-/

open Erdos427

namespace OpenProofs.Erdos427

theorem erdos_427.variants.of_shiu (H : ShiuTheorem) : erdos427 := by
  intro n d hd
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hinf := H d 1 d hd1 hd1 (Nat.gcd_one_left d)
  obtain ⟨m, hm, hmn⟩ := hinf.exists_gt n
  let S := ∑ i ∈ Finset.Ico n m, i.nth Nat.Prime
  let r := d - S % d
  have hmod_lt : S % d < d := Nat.mod_lt S (Nat.pos_of_ne_zero hd)
  have hr_pos : 1 ≤ r := by dsimp only [r]; omega
  have hr_le : r ≤ d := Nat.sub_le d (S % d)
  refine ⟨(m - n) + r, by omega, ?_⟩
  have hsplit : Finset.Ico n (n + ((m - n) + r)) =
      Finset.Ico n m ∪ Finset.Ico m (m + r) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico n m) (Finset.Ico m (m + r)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ((∑ i ∈ Finset.Ico n m, i.nth Nat.Prime +
      ∑ i ∈ Finset.Ico m (m + r), i.nth Nat.Prime : ℕ) : ZMod d) = 0 := by
    rw [Nat.cast_add]
    have htail : ((∑ i ∈ Finset.Ico m (m + r), i.nth Nat.Prime : ℕ) : ZMod d) = (r : ZMod d) := by
      rw [Nat.cast_sum]
      have hterm : ∀ i ∈ Finset.Ico m (m + r), ((i.nth Nat.Prime : ℕ) : ZMod d) = 1 := by
        intro i hi
        have hi' : i ∈ Finset.Ico m (m + d) := by
          simp only [Finset.mem_Ico] at hi ⊢
          omega
        have hmod : i.nth Nat.Prime ≡ 1 [MOD d] :=
          hm (i.nth Nat.Prime) (Finset.mem_image.mpr ⟨i, hi', rfl⟩)
        simpa using (ZMod.natCast_eq_natCast_iff (i.nth Nat.Prime) 1 d).mpr hmod
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
        show m + r - m = r by omega, nsmul_eq_mul, mul_one]
    rw [htail]
    have hS : ((∑ i ∈ Finset.Ico n m, i.nth Nat.Prime : ℕ) : ZMod d) = ((S % d : ℕ) : ZMod d) :=
      (ZMod.natCast_eq_natCast_iff S (S % d) d).mpr (Nat.mod_modEq S d).symm
    rw [hS, ← Nat.cast_add, show S % d + r = d by dsimp only [r]; omega, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ d).mp hzero

end OpenProofs.Erdos427
