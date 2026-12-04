import FormalConjectures.Other.SuffixPrefixAvoidance

/-!
# `SuffixPrefixAvoidance.suffix_prefix_avoidance_weaker_bound`

Upstream: `SuffixPrefixAvoidance.suffix_prefix_avoidance_weaker_bound` (category research solved), `FormalConjectures/Other/SuffixPrefixAvoidance.lean` line 90.
Proof idea: Map each triple `(a, b, k) ∈ A × B × Fin n` to the length-`2n` word obtained by
cyclically shifting the concatenation `a ‖ b` left by `k` positions. If two triples `(a₁, b₁, k₁)`
and `(a₂, b₂, k₂)` yield the same shifted word with `k₁ < k₂`, then comparing the `k₂ - k₁`
positions starting at `n - k₂` forces the suffix of `a₁` of length `k₂ - k₁` to equal the prefix
of `b₂` of length `k₂ - k₁`, contradicting `IsSuffixPrefixAvoiding A B`. Hence `k₁ = k₂`, which
forces `a₁ = a₂` and `b₁ = b₂`. Injectivity into `Fin (2 * n) → Fin q` gives
`A.card * B.card * n ≤ q ^ (2 * n)`, and dividing by `n > 0` in `ℚ` finishes the proof.
-/

open Finset Real
open SuffixPrefixAvoidance

namespace OpenProofs.SuffixPrefixAvoidance

variable {n q : ℕ}

private def spaConcat (a b : Fin n → Fin q) (idx : Fin (2 * n)) : Fin q :=
  if h : idx.1 < n then a ⟨idx.1, h⟩ else b ⟨idx.1 - n, by omega⟩

private def spaShiftConcat (a b : Fin n → Fin q) (k : Fin n) (j : Fin (2 * n)) : Fin q :=
  spaConcat a b (if h : j.1 + k.1 < 2 * n then ⟨j.1 + k.1, h⟩ else ⟨j.1 + k.1 - 2 * n, by omega⟩)

private lemma spaShiftConcat_lt_false {A B : Finset (Fin n → Fin q)}
    (h : IsSuffixPrefixAvoiding A B)
    {a₁ a₂ b₁ b₂ : Fin n → Fin q} {k₁ k₂ : Fin n}
    (ha₁ : a₁ ∈ A) (hb₂ : b₂ ∈ B) (hk : k₁.1 < k₂.1)
    (hEq : spaShiftConcat a₁ b₁ k₁ = spaShiftConcat a₂ b₂ k₂) : False := by
  apply h a₁ ha₁ b₂ hb₂ ⟨k₂.1 - k₁.1 - 1, by omega⟩
  funext i
  have hi_lt : i.1 < k₂.1 - k₁.1 := by
    have hi := i.2
    dsimp at hi
    omega
  have hj_lt : n - k₂.1 + i.1 < 2 * n := by omega
  have hEval := congr_fun hEq ⟨n - k₂.1 + i.1, hj_lt⟩
  have h1_lt2 : (n - k₂.1 + i.1) + k₁.1 < 2 * n := by omega
  have h1_ltn : (n - k₂.1 + i.1) + k₁.1 < n := by omega
  have h2_lt2 : (n - k₂.1 + i.1) + k₂.1 < 2 * n := by omega
  have h2_nlt : ¬ (n - k₂.1 + i.1) + k₂.1 < n := by omega
  simp only [spaShiftConcat, spaConcat, dif_pos h1_lt2, dif_pos h1_ltn,
    dif_pos h2_lt2, dif_neg h2_nlt] at hEval
  simp only [wordSuffix, wordPrefix]
  exact (congr_arg a₁ (Fin.ext (by dsimp; omega))).trans
    (hEval.trans (congr_arg b₂ (Fin.ext (by dsimp; omega))))

private lemma spaShiftConcat_eq_inj
    {a₁ a₂ b₁ b₂ : Fin n → Fin q} {k : Fin n}
    (hEq : spaShiftConcat a₁ b₁ k = spaShiftConcat a₂ b₂ k) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · funext i
    by_cases hki : k.1 ≤ i.1
    · have hj_lt : i.1 - k.1 < 2 * n := by omega
      have hEval := congr_fun hEq ⟨i.1 - k.1, hj_lt⟩
      have h_lt2 : (i.1 - k.1) + k.1 < 2 * n := by omega
      have h_ltn : (i.1 - k.1) + k.1 < n := by omega
      simp only [spaShiftConcat, spaConcat, dif_pos h_lt2, dif_pos h_ltn] at hEval
      exact (congr_arg a₁ (Fin.ext (by dsimp; omega))).trans
        (hEval.trans (congr_arg a₂ (Fin.ext (by dsimp; omega))))
    · have hj_lt : 2 * n + i.1 - k.1 < 2 * n := by omega
      have hEval := congr_fun hEq ⟨2 * n + i.1 - k.1, hj_lt⟩
      have h_nlt2 : ¬ (2 * n + i.1 - k.1) + k.1 < 2 * n := by omega
      have h_ltn : (2 * n + i.1 - k.1) + k.1 - 2 * n < n := by omega
      simp only [spaShiftConcat, spaConcat, dif_neg h_nlt2, dif_pos h_ltn] at hEval
      exact (congr_arg a₁ (Fin.ext (by dsimp; omega))).trans
        (hEval.trans (congr_arg a₂ (Fin.ext (by dsimp; omega))))
  · funext i
    have hj_lt : n + i.1 - k.1 < 2 * n := by omega
    have hEval := congr_fun hEq ⟨n + i.1 - k.1, hj_lt⟩
    have h_lt2 : (n + i.1 - k.1) + k.1 < 2 * n := by omega
    have h_nltn : ¬ (n + i.1 - k.1) + k.1 < n := by omega
    simp only [spaShiftConcat, spaConcat, dif_pos h_lt2, dif_neg h_nltn] at hEval
    exact (congr_arg b₁ (Fin.ext (by dsimp; omega))).trans
      (hEval.trans (congr_arg b₂ (Fin.ext (by dsimp; omega))))

theorem suffix_prefix_avoidance_weaker_bound
    (A B : Finset (Fin n → Fin q))
    (_hq : 0 < q) (hn : 0 < n)
    (h : IsSuffixPrefixAvoiding A B) :
    (A.card : ℚ) * B.card ≤ (q : ℚ) ^ (2 * n) / n := by
  have hCard : A.card * B.card * n ≤ q ^ (2 * n) := by
    let S : Finset (((Fin n → Fin q) × (Fin n → Fin q)) × Fin n) :=
      (A ×ˢ B) ×ˢ (Finset.univ : Finset (Fin n))
    have hle : S.card ≤ (Finset.univ : Finset (Fin (2 * n) → Fin q)).card := by
      refine Finset.card_le_card_of_injOn (fun p => spaShiftConcat p.1.1 p.1.2 p.2)
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
      rintro ⟨⟨a₁, b₁⟩, k₁⟩ hp₁ ⟨⟨a₂, b₂⟩, k₂⟩ hp₂ hEq
      simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hp₁ hp₂
      rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
      · exact (spaShiftConcat_lt_false h hp₁.1 hp₂.2 hlt hEq).elim
      · have hk : k₁ = k₂ := Fin.ext heq
        subst hk
        obtain ⟨rfl, rfl⟩ := spaShiftConcat_eq_inj hEq
        rfl
      · exact (spaShiftConcat_lt_false h hp₂.1 hp₁.2 hgt hEq.symm).elim
    simpa only [S, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin] using hle
  have hnQ : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hnQ]
  exact_mod_cast hCard

end OpenProofs.SuffixPrefixAvoidance
