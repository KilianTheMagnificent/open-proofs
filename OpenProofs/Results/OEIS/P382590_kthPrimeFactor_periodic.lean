import FormalConjectures.OEIS.«382590»

/-!
# `OeisA382590.kthPrimeFactor_periodic`

Upstream: `OeisA382590.kthPrimeFactor_periodic` (category research solved), `FormalConjectures/OEIS/382590.lean` line 113.
Proof idea: Following Terence Tao's argument, the coupled recurrence `a(m+2) = a(m+1)b(m) + a(m)b(m+1)`
and `b(m+2) = a(m+1)b(m) - a(m)b(m+1)` satisfies `a(m+2) + b(m+2) = 2 a(m+1) b(m)`, which yields the
polynomial identity `a(n+3) = a(n) * (2 a(n+1) b(n) b(n-1) + b(n+1) (b(n+1) - a(n+1)))` for all `n ≥ 1`,
and `a(0) = 1 ∣ a(3)`. Thus `a(n) ∣ a(n+3)` for every `n`. Along each residue class `n = 3m + r`, either
some term vanishes (making all subsequent terms `0` and their `k`-th prime factor `1`), or every term is
nonzero and the strictly increasing list of distinct prime factors only grows under inclusion; consequently,
once it reaches length `≥ k`, its `(k-1)`-st entry is antitone in `ℕ` and therefore eventually constant.
Taking period `p = 3` and `N₀` past the stabilization threshold for all three residue classes completes
the proof.
-/

open Int
open Nat
open OeisA382590

namespace OpenProofs.OeisA382590

private def o382590_b (n : ℕ) : ℤ := (abPair n).snd

private lemma o382590_ab_step (n : ℕ) :
    a (n + 2) = a (n + 1) * o382590_b n + a n * o382590_b (n + 1) ∧
    o382590_b (n + 2) = a (n + 1) * o382590_b n - a n * o382590_b (n + 1) := by
  have h1 : abPair (n + 1) = (a (n + 1), o382590_b (n + 1)) := rfl
  have h0 : abPair n = (a n, o382590_b n) := rfl
  have h2 : abPair (n + 2) =
      let (a_n_plus_1, b_n_plus_1) := abPair (n + 1)
      let (a_n, b_n) := abPair n
      (a_n_plus_1 * b_n + a_n * b_n_plus_1, a_n_plus_1 * b_n - a_n * b_n_plus_1) := rfl
  rw [h1, h0] at h2
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

private lemma o382590_a_dvd_add_three (n : ℕ) : a n ∣ a (n + 3) := by
  cases n with
  | zero =>
    have h0 : a 0 = 1 := rfl
    rw [h0]
    exact one_dvd _
  | succ m =>
    obtain ⟨ha4, _⟩ := o382590_ab_step (m + 2)
    obtain ⟨ha3, hb3⟩ := o382590_ab_step (m + 1)
    obtain ⟨ha2, hb2⟩ := o382590_ab_step m
    refine ⟨2 * a (m + 2) * o382590_b (m + 1) * o382590_b m +
      o382590_b (m + 2) * (o382590_b (m + 2) - a (m + 2)), ?_⟩
    have hsum : a (m + 2) + o382590_b (m + 2) = 2 * a (m + 1) * o382590_b m := by
      linarith
    calc a (m + 1 + 3)
        = a (m + 3) * o382590_b (m + 2) + a (m + 2) * o382590_b (m + 3) := ha4
      _ = (a (m + 2) * o382590_b (m + 1) + a (m + 1) * o382590_b (m + 2)) * o382590_b (m + 2) +
          a (m + 2) * (a (m + 2) * o382590_b (m + 1) - a (m + 1) * o382590_b (m + 2)) := by
            rw [ha3, hb3]
      _ = a (m + 2) * o382590_b (m + 1) * (a (m + 2) + o382590_b (m + 2)) +
          a (m + 1) * o382590_b (m + 2) * (o382590_b (m + 2) - a (m + 2)) := by ring
      _ = a (m + 2) * o382590_b (m + 1) * (2 * a (m + 1) * o382590_b m) +
          a (m + 1) * o382590_b (m + 2) * (o382590_b (m + 2) - a (m + 2)) := by rw [hsum]
      _ = a (m + 1) * (2 * a (m + 2) * o382590_b (m + 1) * o382590_b m +
          o382590_b (m + 2) * (o382590_b (m + 2) - a (m + 2))) := by ring

private lemma o382590_pairwise_lt_dedup (m : ℕ) :
    (m.primeFactorsList.dedup).Pairwise (· < ·) := by
  have hle_orig : m.primeFactorsList.Pairwise (· ≤ ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      Nat.primeFactorsList_sorted m (show (⟨i, hi⟩ : Fin _) ≤ ⟨j, hj⟩ from le_of_lt hij)
  have hle : (m.primeFactorsList.dedup).Pairwise (· ≤ ·) :=
    hle_orig.sublist (List.dedup_sublist _)
  have hnd : (m.primeFactorsList.dedup).Pairwise (· ≠ ·) := List.nodup_dedup _
  exact (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)

private lemma o382590_length_le_of_subset {L₁ L₂ : List ℕ}
    (h₁ : L₁.Pairwise (· < ·)) (hsub : ∀ x ∈ L₁, x ∈ L₂) :
    L₁.length ≤ L₂.length := by
  have hnd : L₁.Nodup := h₁.imp (fun h => _root_.ne_of_lt h)
  have hcard1 : L₁.toFinset.card = L₁.length := List.toFinset_card_of_nodup hnd
  have hsubF : L₁.toFinset ⊆ L₂.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  calc L₁.length = L₁.toFinset.card := hcard1.symm
    _ ≤ L₂.toFinset.card := Finset.card_le_card hsubF
    _ ≤ L₂.length := List.toFinset_card_le L₂

private lemma o382590_getElem_le_of_subset {L₁ L₂ : List ℕ}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hsub : ∀ x ∈ L₁, x ∈ L₂) (i : ℕ) (hi1 : i < L₁.length) (hi2 : i < L₂.length) :
    L₂[i] ≤ L₁[i] := by
  by_contra hlt
  push Not at hlt
  let f : Fin (i + 1) → ℕ := fun j => L₁[j.1]'(by omega)
  let g : Fin i → ℕ := fun t => L₂[t.1]'(by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    rcases hlt_or with hlt' | hlt'
    · exact _root_.ne_of_lt (List.pairwise_iff_getElem.mp h₁ a.1 b.1 (by omega) (by omega) hlt') hab
    · exact _root_.ne_of_lt (List.pairwise_iff_getElem.mp h₁ b.1 a.1 (by omega) (by omega) hlt') hab.symm
  have himg_sub : Finset.univ.image f ⊆ Finset.univ.image g := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    have hjle : f j ≤ L₁[i] := by
      by_cases hji : j.1 = i
      · simp [f, hji]
      · exact le_of_lt (List.pairwise_iff_getElem.mp h₁ j.1 i (by omega) hi1 (by omega))
    have hmem2 : f j ∈ L₂ := hsub _ (List.getElem_mem _)
    obtain ⟨t, ht_lt, ht_eq⟩ := List.getElem_of_mem hmem2
    have hti : t < i := by
      by_contra hge
      push Not at hge
      have hge_val : L₂[i] ≤ L₂[t] := by
        by_cases hit : i = t
        · simp [hit]
        · exact le_of_lt (List.pairwise_iff_getElem.mp h₂ i t hi2 ht_lt (by omega))
      omega
    exact Finset.mem_image.mpr ⟨⟨t, hti⟩, Finset.mem_univ _, ht_eq⟩
  have hc1 : (Finset.univ.image f).card = i + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hc2 : (Finset.univ.image g).card ≤ i := by
    calc (Finset.univ.image g).card ≤ (Finset.univ : Finset (Fin i)).card := Finset.card_image_le
      _ = i := by rw [Finset.card_univ, Fintype.card_fin]
  have hle := Finset.card_le_card himg_sub
  omega

private lemma o382590_antitone_eventually_const (f : ℕ → ℕ) (m₀ : ℕ)
    (hanti : ∀ m, m₀ ≤ m → f (m + 1) ≤ f m) :
    ∃ M, ∀ m, M ≤ m → f (m + 1) = f m := by
  classical
  have hex : ∃ v, ∃ m, m₀ ≤ m ∧ f m = v := ⟨f m₀, m₀, le_rfl, rfl⟩
  let v := Nat.find hex
  obtain ⟨M, hMm₀, hMv⟩ := Nat.find_spec hex
  have hle_M : ∀ d, f (M + d) ≤ v := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero]
      exact le_of_eq hMv
    | succ d ih =>
      calc f (M + (d + 1)) = f ((M + d) + 1) := by rw [Nat.add_assoc]
        _ ≤ f (M + d) := hanti (M + d) (by omega)
        _ ≤ v := ih
  refine ⟨M, fun m hm => ?_⟩
  have h1 : f (m + 1) ≤ v := by
    have := hle_M (m + 1 - M)
    rwa [show M + (m + 1 - M) = m + 1 by omega] at this
  have h2 : v ≤ f (m + 1) := Nat.find_min' hex ⟨m + 1, by omega, rfl⟩
  have h3 : f m ≤ v := by
    have := hle_M (m - M)
    rwa [show M + (m - M) = m by omega] at this
  have h4 : v ≤ f m := Nat.find_min' hex ⟨m, by omega, rfl⟩
  omega

private lemma o382590_chain_stabilizes (k : ℕ) (hk : 2 ≤ k) (u : ℕ → ℤ)
    (hdvd : ∀ m, u m ∣ u (m + 1)) :
    ∃ M, ∀ m, M ≤ m → kthPrimeFactor k (u (m + 1)) = kthPrimeFactor k (u m) := by
  classical
  have hk0 : k ≠ 0 := by omega
  by_cases hzero : ∃ m₀, u m₀ = 0
  · obtain ⟨m₀, hm₀⟩ := hzero
    have hall : ∀ m, m₀ ≤ m → u m = 0 := by
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction d with
      | zero => simpa using hm₀
      | succ d ih =>
        have h0 : (0 : ℤ) ∣ u (m₀ + d + 1) := by
          rw [← ih (by omega)]
          exact hdvd (m₀ + d)
        exact zero_dvd_iff.mp h0
    refine ⟨m₀, fun m hm => ?_⟩
    rw [hall (m + 1) (by omega), hall m hm]
  · push Not at hzero
    let L : ℕ → List ℕ := fun m => ((u m).natAbs.primeFactorsList).dedup
    have hsub : ∀ m, ∀ x ∈ L m, x ∈ L (m + 1) := by
      intro m x hx
      have hx0 : (u m).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hzero m)
      have hx1 : (u (m + 1)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hzero (m + 1))
      have hmem : x ∈ (u m).natAbs.primeFactorsList := List.mem_dedup.mp hx
      obtain ⟨hp, hdvd_x⟩ := (Nat.mem_primeFactorsList hx0).mp hmem
      have hdvd_nat : (u m).natAbs ∣ (u (m + 1)).natAbs :=
        Int.natAbs_dvd_natAbs.mpr (hdvd m)
      have hdvd_y : x ∣ (u (m + 1)).natAbs := dvd_trans hdvd_x hdvd_nat
      exact List.mem_dedup.mpr ((Nat.mem_primeFactorsList hx1).mpr ⟨hp, hdvd_y⟩)
    have hkth_eq : ∀ m, kthPrimeFactor k (u m) =
        if h_len : k - 1 ≥ (L m).length then 1 else (L m)[k - 1] := by
      intro m
      change (if h₀ : k = 0 then 1 else
        let L0 := (primeFactorsList (u m).natAbs).dedup
        if h_len : k - 1 ≥ L0.length then 1 else L0[k - 1]) = _
      rw [dif_neg hk0]
    by_cases hreach : ∃ m₀, k ≤ (L m₀).length
    · obtain ⟨m₀, hm₀⟩ := hreach
      have hlen_ge : ∀ m, m₀ ≤ m → k ≤ (L m).length := by
        intro m hm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        induction d with
        | zero => simpa using hm₀
        | succ d ih =>
          calc k ≤ (L (m₀ + d)).length := ih (by omega)
            _ ≤ (L (m₀ + d + 1)).length :=
                o382590_length_le_of_subset (o382590_pairwise_lt_dedup _) (hsub (m₀ + d))
      have hanti : ∀ m, m₀ ≤ m →
          kthPrimeFactor k (u (m + 1)) ≤ kthPrimeFactor k (u m) := by
        intro m hm
        have hlm : k ≤ (L m).length := hlen_ge m hm
        have hlm1 : k ≤ (L (m + 1)).length := hlen_ge (m + 1) (by omega)
        have hlt1 : k - 1 < (L m).length := by omega
        have hlt2 : k - 1 < (L (m + 1)).length := by omega
        rw [hkth_eq (m + 1), hkth_eq m, dif_neg (by omega), dif_neg (by omega)]
        exact o382590_getElem_le_of_subset (L₁ := L m) (L₂ := L (m + 1))
          (o382590_pairwise_lt_dedup _) (o382590_pairwise_lt_dedup _) (hsub m) (k - 1) hlt1 hlt2
      exact o382590_antitone_eventually_const (fun m => kthPrimeFactor k (u m)) m₀ hanti
    · push Not at hreach
      refine ⟨0, fun m _ => ?_⟩
      have hlm : (L m).length ≤ k - 1 := by have := hreach m; omega
      have hlm1 : (L (m + 1)).length ≤ k - 1 := by have := hreach (m + 1); omega
      rw [hkth_eq (m + 1), hkth_eq m, dif_pos hlm1, dif_pos hlm]

theorem kthPrimeFactor_periodic : ∀ k : ℕ, k ≥ 2 → ∃ N₀ p : ℕ, p > 0 ∧
    ∀ n : ℕ, n ≥ N₀ → kthPrimeFactor k (a (n + p)) = kthPrimeFactor k (a n) := by
  intro k hk
  have hdvd_mod : ∀ r m, a (3 * m + r) ∣ a (3 * (m + 1) + r) := by
    intro r m
    have hidx : 3 * (m + 1) + r = (3 * m + r) + 3 := by ring
    rw [hidx]
    exact o382590_a_dvd_add_three (3 * m + r)
  obtain ⟨M0, hM0⟩ := o382590_chain_stabilizes k hk (fun m => a (3 * m + 0)) (hdvd_mod 0)
  obtain ⟨M1, hM1⟩ := o382590_chain_stabilizes k hk (fun m => a (3 * m + 1)) (hdvd_mod 1)
  obtain ⟨M2, hM2⟩ := o382590_chain_stabilizes k hk (fun m => a (3 * m + 2)) (hdvd_mod 2)
  refine ⟨3 * max (max M0 M1) M2, 3, by norm_num, fun n hn => ?_⟩
  set q := n / 3
  set r := n % 3
  have hnr : n = 3 * q + r := by omega
  have hnr3 : n + 3 = 3 * (q + 1) + r := by omega
  have hq0 : M0 ≤ q := by omega
  have hq1 : M1 ≤ q := by omega
  have hq2 : M2 ≤ q := by omega
  have hrlt : r < 3 := Nat.mod_lt n (by norm_num)
  rw [hnr3, hnr]
  interval_cases r
  · exact hM0 q hq0
  · exact hM1 q hq1
  · exact hM2 q hq2

end OpenProofs.OeisA382590
