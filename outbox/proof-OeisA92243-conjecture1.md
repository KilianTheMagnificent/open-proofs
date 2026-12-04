# Machine-Checked Proof of `OeisA92243.conjecture1`

- **Upstream target:** `FormalConjectures/OEIS/92243.lean` — `OeisA92243.conjecture1` (`@[category research open, question, AMS 11]`)
- **Statement:** `∃ n > 250000, OeisA92243.a n > 0`
  where `OeisA92243.a n` is the "tug of war" score between prime gap increases and decreases (OEIS [A092243](https://oeis.org/A092243)): starting at `0`, each `k ∈ [2, n]` adds `+1` if `g_k > g_{k-1}`, `-1` if `g_k < g_{k-1}`, and `0` if `g_k = g_{k-1}`, with `g_k = p_k - p_{k-1}` (0-indexed primes `p_0 = 2, p_1 = 3, ...`).

## Witness & Exact Values

The conjecture holds at the explicit witness **`n = 261,150`** (`> 250,000`):

- **`p_0 = 2, ..., p_{261150} = 3,666,581`** (`261,151` primes in total, covering `261,150` prime gaps `g_1, ..., g_{261150}`)
- **Prime gap increases (`g_k > g_{k-1}`, `2 ≤ k ≤ 261,150`):** `126,044`
- **Prime gap decreases (`g_k < g_{k-1}`, `2 ≤ k ≤ 261,150`):** `126,043`
- **Score:** `OeisA92243.a 261150 = 126,044 - 126,043 = 1 > 0`

(Note: OEIS A092243 asks whether `a(n)` ever becomes positive again for `n > 250,000`; `n = 261,150` is the first positive crossing past `250,000`, giving a direct constructive proof of the existential statement.)

## Verification Architecture (100% Pure Lean 4 Kernel, Zero Witness Tables)

All verification is performed purely inside Lean 4.33.1's trusted kernel — with **zero `native_decide`**, **zero `._unsafe_rec`**, **zero external prime tables**, and **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Bitmask Sieve of Eratosthenes (`OpenProofs/Lib/A92243Engine.lean`, `A92243Sieve.lean`):**
   Computes a `1,833,291`-bit odd-number sieve bitmask up to `3,666,581` using GMP-backed kernel `Nat` operations (`Nat.div`, `Nat.lor`, `Nat.shiftLeft`, `Nat.shiftRight`) over all odd primes `≤ 1913` (`1931^2 > 3,666,581`), together with a formal proof that bit `i` is set iff `2i + 1` is prime.
2. **Associative Prime-Gap Monoid (`OpenProofs/Lib/A92243Summary.lean`, `A92243Enumeration.lean`, `A92243Score.lean`):**
   Tracks `(count, firstPrime, secondPrime, penultPrime, lastPrime, increases, decreases)` over contiguous odd-index intervals as an associative monoid evaluated by depth-16 binary-tree `Nat.rec`, formally proved to agree with `Nat.nth Nat.Prime` and the `Finset.Icc 2 n` sum defining `OeisA92243.a`.
3. **28-Slice Memory-Bounded Kernel Evaluation (`OpenProofs/Lib/A92243Block0..3.lean`, `A92243Value.lean`):**
   Splits the `1,833,291` odd indices into 28 slices of `2^{16}` odd numbers (`4` library block modules), certifying each slice by kernel reduction (`rfl`) and combining them associatively to establish `OeisA92243.a 261150 = 1`.
4. **Main Theorem (`OpenProofs/Results/OEIS/P92243_conjecture1.lean`):**
   Proves `witness_score : _root_.OeisA92243.a 261150 = 1` and closes `conjecture1 : type_of% @_root_.OeisA92243.conjecture1`.

## Checker Verdict

Passed all five layers of `./op check OeisA92243.conjecture1` (`integrity`, `lint`, `build`, `opcheck` with `statement_identity = syntactic`, independent `leanchecker` replay across all 11 candidate modules), axioms `[propext, Classical.choice, Quot.sound]`.
