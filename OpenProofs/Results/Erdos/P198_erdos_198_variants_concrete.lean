import FormalConjectures.ErdosProblems.«198»

/-!
# `Erdos198.erdos_198.variants.concrete`

Upstream: `Erdos198.erdos_198.variants.concrete` (category research solved), `FormalConjectures/ErdosProblems/198.lean` line 87.
Proof idea: Take `A = {n ! + n | n : ℕ}`. The sequence `f n = n ! + n` is strictly increasing and
satisfies `2 * f k < f m` for `k < m` and `m ≥ 4` (with `m ≤ 3` checked finitely), so `A` is a
Sidon set. For any infinite arithmetic progression `Y = {a + k * d | k : ℕ}` (`d > 0`), taking
`n = a + d` gives `d ∣ n !`, so `n ! + n = a + (n ! / d + 1) * d ∈ A ∩ Y`.
-/

open Function Set Nat
open Erdos198

namespace OpenProofs.Erdos198

private def p198_f (n : ℕ) : ℕ := n.factorial + n

private lemma p198_f_strictMono : StrictMono p198_f := by
  intro a b hab
  unfold p198_f
  have hfac : a.factorial ≤ b.factorial := Nat.factorial_le hab.le
  omega

private lemma p198_two_mul_le_fac : ∀ n : ℕ, 3 ≤ n → 2 * n ≤ n.factorial := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 3 ≤ k
    · have h1 := ih hk
      have h2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have h3 : 2 ≤ k.factorial := by omega
      nlinarith
    · have hk2 : k = 2 := by omega
      subst hk2
      decide

private lemma p198_two_mul_lt {k m : ℕ} (hm : 4 ≤ m) (hkm : k < m) :
    2 * p198_f k < p198_f m := by
  have hle : p198_f k ≤ p198_f (m - 1) := p198_f_strictMono.monotone (by omega)
  have hm1 : 3 ≤ m - 1 := by omega
  have hfac_bound : 2 * (m - 1) ≤ (m - 1).factorial := p198_two_mul_le_fac (m - 1) hm1
  have hsucc : m.factorial = m * (m - 1).factorial := by
    have hmeq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hmeq, Nat.factorial_succ]
    rw [← hmeq]
  have hpos : 0 < (m - 1).factorial := Nat.factorial_pos (m - 1)
  have h4 : 4 * (m - 1).factorial ≤ m * (m - 1).factorial := Nat.mul_le_mul_right _ hm
  unfold p198_f at hle ⊢
  omega

private lemma p198_small_sidon :
    ∀ a b c d : Fin 4,
      a.1 ≤ b.1 → c.1 ≤ d.1 →
      p198_f a.1 + p198_f b.1 = p198_f c.1 + p198_f d.1 → a.1 = c.1 ∧ b.1 = d.1 := by
  decide

private lemma p198_sidon_ordered {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (heq : p198_f a + p198_f b = p198_f c + p198_f d) : a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases hd4 : 4 ≤ d
      · have ha : p198_f a ≤ p198_f b := p198_f_strictMono.monotone hab
        have hbig : 2 * p198_f b < p198_f d := p198_two_mul_lt hd4 hlt
        omega
      · have h := p198_small_sidon ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩
          hab hcd heq
        dsimp only at h
        omega
    · by_cases hb4 : 4 ≤ b
      · have hc : p198_f c ≤ p198_f d := p198_f_strictMono.monotone hcd
        have hbig : 2 * p198_f d < p198_f b := p198_two_mul_lt hb4 hgt
        omega
      · have h := p198_small_sidon ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩
          hab hcd heq
        dsimp only at h
        omega
  subst hbd
  have hfa : p198_f a = p198_f c := by omega
  exact ⟨p198_f_strictMono.injective hfa, rfl⟩

theorem erdos_198.variants.concrete :  ∃ (A : Set ℕ), A = {n ! + n | n} ∧
    IsSidon A ∧ (∀ Y, IsAPOfLength Y ⊤ → (A ∩ Y).Nonempty) := by
  refine ⟨{n ! + n | n}, rfl, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ _ ⟨b, rfl⟩ _ ⟨d, rfl⟩ hsum
    change p198_f a + p198_f b = p198_f c + p198_f d at hsum
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · obtain ⟨rfl, rfl⟩ := p198_sidon_ordered hab hcd hsum
      exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := p198_sidon_ordered hab hdc (by omega)
      exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := p198_sidon_ordered hba hcd (by omega)
      exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := p198_sidon_ordered hba hdc (by omega)
      exact Or.inl ⟨rfl, rfl⟩
  · intro Y hY
    obtain ⟨a, d, hcard, hYeq⟩ := hY
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have hsub : Y ⊆ {a} := by
        rw [hYeq]
        rintro x ⟨n, -, rfl⟩
        simp
      have hfin : Finite Y := ((Set.finite_singleton a).subset hsub).to_subtype
      exact (ENat.card_lt_top.mpr hfin).ne hcard
    let n : ℕ := a + d
    have hdvd : d ∣ n.factorial := Nat.dvd_factorial hd_pos (by omega)
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨n ! + n, ⟨n, rfl⟩, ?_⟩
    rw [hYeq]
    refine ⟨q + 1, WithTop.coe_lt_top (q + 1), ?_⟩
    show a + (q + 1) * d = n.factorial + n
    rw [hq]
    dsimp only [n]
    ring

end OpenProofs.Erdos198
