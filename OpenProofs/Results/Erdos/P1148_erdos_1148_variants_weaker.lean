import FormalConjectures.ErdosProblems.«1148»

/-!
# `Erdos1148.erdos_1148.variants.weaker`

Upstream: `Erdos1148.erdos_1148.variants.weaker` (category research solved), `FormalConjectures/ErdosProblems/1148.lean` line 94.
Proof idea: let m be the integer square root of n. Use the gap above m squared
when it is odd; otherwise use the odd gap below (m+1) squared. Each odd gap
is the difference of consecutive squares. All three witnesses are at most m+1,
whose square satisfies the relaxed bound unless n is already a square.
This is an original direct construction, with the square case handled separately.
-/

open Filter
open Erdos1148

namespace OpenProofs.Erdos1148

theorem erdos_1148.variants.weaker : ∀ n, erdos_1148_weaker_prop n := by
  intro n
  let m := Nat.sqrt n
  have hsq : m^2 ≤ n := by exact Nat.sqrt_le' n
  have hupper : n < (m+1)^2 := by exact Nat.lt_succ_sqrt' n
  by_cases heq : n = m^2
  · refine ⟨m,0,0,?_,?_,?_,?_⟩
    · simpa using heq
    · have hm : (m^2:ℝ) ≤ n := by exact_mod_cast hsq
      have := Real.sqrt_nonneg (n:ℝ)
      linarith
    · have hz : (0:ℝ) ≤ n+2*Real.sqrt n := by positivity
      simpa using hz
    · have hz : (0:ℝ) ≤ n+2*Real.sqrt n := by positivity
      simpa using hz
  have hstrict : m^2 < n := by omega
  have hmr : (m:ℝ) ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast hsq
  have hbound : ((m+1)^2:ℝ) ≤ n+2*Real.sqrt n := by
    have hs : (m:ℝ)^2+1 ≤ n := by exact_mod_cast hstrict
    nlinarith
  have hbound_each : ∀ a : ℕ, a ≤ m+1 → (a^2:ℝ) ≤ n+2*Real.sqrt n := by
    intro a ha
    have hh : a^2 ≤ (m+1)^2 := Nat.pow_le_pow_left ha 2
    exact (by exact_mod_cast hh : (a^2:ℝ) ≤ (m+1)^2).trans hbound
  let d := n-m^2
  have hd : 0 < d := by dsimp [d]; omega
  have hd_eq : n = m^2+d := by dsimp [d]; omega
  have hdle : d ≤ 2*m := by nlinarith
  by_cases hod : d % 2 = 1
  · let t := d/2
    have hdt : d = 2*t+1 := by dsimp [t]; omega
    have ht : t+1 ≤ m+1 := by omega
    refine ⟨m,t+1,t,?_,hbound_each m (by omega),hbound_each (t+1) ht,hbound_each t (by omega)⟩
    have hn : n = m^2+d := by dsimp [d]; omega
    have hid : m^2+(t+1)^2 = n+t^2 := by nlinarith
    omega
  · have hde : d % 2 = 0 := by omega
    let e := (m+1)^2-n
    have hepos : 0 < e := by dsimp [e]; omega
    have he_eq : (m+1)^2 = n+e := by dsimp [e]; omega
    have hel : e ≤ 2*m+1 := by nlinarith
    have heodd : e % 2 = 1 := by
      have hid : e+d = 2*m+1 := by nlinarith
      omega
    let t := e/2
    have het : e = 2*t+1 := by dsimp [t]; omega
    have ht : t+1 ≤ m+1 := by omega
    refine ⟨m+1,t,t+1,?_,hbound_each (m+1) le_rfl,hbound_each t (by omega),hbound_each (t+1) ht⟩
    have hn : (m+1)^2 = n+e := by dsimp [e]; omega
    have hid : (m+1)^2+t^2 = n+(t+1)^2 := by nlinarith
    omega


end OpenProofs.Erdos1148
