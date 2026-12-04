import FormalConjectures.OEIS.«375439»

/-!
# `OeisA375439.conjecture`

Upstream: `OeisA375439.conjecture` (category research solved), `FormalConjectures/OEIS/375439.lean` line 114.
Proof idea: For any sequence `b : ℕ → ℕ`, write `conv3 b n` as a sum of `b i * b j * b k` over
all triples `(i, j, k)` with `i + j + k = n`. Off-diagonal triples (`¬ (i = j ∧ j = k)`) partition
into 3-element cyclic orbits `{(i, j, k), (j, k, i), (k, i, j)}` of equal weight, contributing
`0 (mod 3)`; the diagonal triple `(n/3, n/3, n/3)` (when `3 ∣ n`) contributes `(b (n / 3)) ^ 3 ≡
b (n / 3) (mod 3)`. Thus `conv3 b n ≡ subst3 b n [MOD 3]`, so `3 ∣ rhs b n = 2 * conv3 b n +
subst3 b n`, giving `3 * a n = 2 * conv3 b n + subst3 b n` for `n ≥ 3`. Taking modulo `2` shows
`a n % 2 = subst3 b n % 2`, so `a n` is even whenever `3 ∤ n` (`n ≥ 3`) and `Odd (a (3 * m)) ↔
Odd (a m)` for `m ≥ 1`. Together with `a 1 = a 2 = 1`, strong induction gives
`Odd (a n) ↔ ∃ k, n = 3 ^ k ∨ n = 2 * 3 ^ k`.
-/

open OeisA375439

namespace OpenProofs.OeisA375439

private lemma o375439_three_dvd_sum_of_order3 {α : Type*} [DecidableEq α]
    (S : Finset α) (σ : α → α) (w : α → ℕ)
    (hmem : ∀ x ∈ S, σ x ∈ S)
    (hord : ∀ x ∈ S, σ (σ (σ x)) = x)
    (hne : ∀ x ∈ S, σ x ≠ x)
    (hw : ∀ x ∈ S, w (σ x) = w x) : 3 ∣ ∑ x ∈ S, w x := by
  suffices ∀ k : ℕ, ∀ S : Finset α, S.card = k →
      (∀ x ∈ S, σ x ∈ S) → (∀ x ∈ S, σ (σ (σ x)) = x) →
      (∀ x ∈ S, σ x ≠ x) → (∀ x ∈ S, w (σ x) = w x) → 3 ∣ ∑ x ∈ S, w x from
    this S.card S rfl hmem hord hne hw
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hcard hmem hord hne hw
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · set y := σ x
      set z := σ y
      have hy : y ∈ S := hmem x hx
      have hz : z ∈ S := hmem y hy
      have hσz : σ z = x := hord x hx
      have hxy : y ≠ x := hne x hx
      have hyz : z ≠ y := hne y hy
      have hzx : z ≠ x := by
        intro heq
        have : σ z = σ x := congrArg σ heq
        rw [hσz] at this
        exact hxy this.symm
      let T : Finset α := ((S.erase x).erase y).erase z
      have hy_er1 : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy, hy⟩
      have hz_er2 : z ∈ (S.erase x).erase y :=
        Finset.mem_erase.mpr ⟨hyz, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
      have hT_card : T.card + 3 = S.card := by
        have c1 := Finset.card_erase_add_one hz_er2
        change T.card + 1 = ((S.erase x).erase y).card at c1
        have c2 := Finset.card_erase_add_one hy_er1
        have c3 := Finset.card_erase_add_one hx
        omega
      have hS_sum : ∑ t ∈ S, w t = w x + w y + w z + ∑ t ∈ T, w t := by
        have s1 := Finset.add_sum_erase S w hx
        have s2 := Finset.add_sum_erase (S.erase x) w hy_er1
        have s3 := Finset.add_sum_erase ((S.erase x).erase y) w hz_er2
        linarith
      have hT_mem : ∀ t ∈ T, σ t ∈ T := by
        intro t ht
        simp only [T, Finset.mem_erase] at ht ⊢
        obtain ⟨htz, hty, htx, htS⟩ := ht
        refine ⟨?_, ?_, ?_, hmem t htS⟩
        · intro heq
          have h1 : σ (σ t) = x := by rw [heq, hσz]
          have h2 : σ (σ (σ t)) = y := by rw [h1]
          rw [hord t htS] at h2
          exact hty h2
        · intro heq
          have h1 : σ (σ t) = σ y := congrArg σ heq
          have h2 : σ (σ (σ t)) = σ z := congrArg σ h1
          rw [hord t htS, hσz] at h2
          exact htx h2
        · intro heq
          have h1 : σ (σ t) = y := congrArg σ heq
          have h2 : σ (σ (σ t)) = z := congrArg σ h1
          rw [hord t htS] at h2
          exact htz h2
      have hT_ord : ∀ t ∈ T, σ (σ (σ t)) = t := by
        intro t ht; simp only [T, Finset.mem_erase] at ht; exact hord t ht.2.2.2
      have hT_ne : ∀ t ∈ T, σ t ≠ t := by
        intro t ht; simp only [T, Finset.mem_erase] at ht; exact hne t ht.2.2.2
      have hT_w : ∀ t ∈ T, w (σ t) = w t := by
        intro t ht; simp only [T, Finset.mem_erase] at ht; exact hw t ht.2.2.2
      have hT_dvd := ih T.card (by omega) T rfl hT_mem hT_ord hT_ne hT_w
      have hwy : w y = w x := hw x hx
      have hwz : w z = w x := (hw y hy).trans hwy
      rw [hS_sum, hwy, hwz]
      exact dvd_add ⟨w x, by ring⟩ hT_dvd

private lemma o375439_conv3_eq_triples (b : ℕ → ℕ) (n : ℕ) :
    conv3 b n =
      ∑ t ∈ (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
        (fun t => t.1.1 + t.1.2 + t.2 = n)), b t.1.1 * b t.1.2 * b t.2 := by
  change (∑ k ∈ Finset.range (n + 1),
    (∑ i ∈ Finset.range (k + 1), b i * b (k - i)) * b (n - k)) = _
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  have h1 : ∀ k ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.range (k + 1), b i * b (k - i)) * b (n - k) =
      ∑ i ∈ Finset.range (k + 1), b i * b (k - i) * b (n - k) := fun k _ => Finset.sum_mul ..
  rw [Finset.sum_congr rfl h1]
  have hrhs : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
      if i + j + l = n then b i * b j * b l else 0) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        if i + j ≤ n then b i * b j * b (n - (i + j)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i + j ≤ n
    · rw [if_pos hij, Finset.sum_eq_single (n - (i + j))]
      · rw [if_pos (by omega)]
      · intro l _ hne; rw [if_neg (by omega)]
      · intro hnot; simp only [Finset.mem_range] at hnot; omega
    · rw [if_neg hij]
      exact Finset.sum_eq_zero fun l _ => if_neg (by omega)
  rw [hrhs]
  -- Reindex left side (k, i) -> (i, j) where j = k - i
  have hlhs : (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
      b i * b (k - i) * b (n - k)) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
        b p.1 * b p.2 * b (n - (p.1 + p.2)) := by
    have hprod : (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        b i * b (k - i) * b (n - k)) =
        ∑ q ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun q => q.2 ≤ q.1),
          b q.2 * b (q.1 - q.2) * b (n - q.1) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (by simp only [Finset.mem_range] at hk; omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := by simp only [Finset.mem_range] at hi; omega
        rw [if_pos hik]
      · intro i _ hinot
        have : ¬ i ≤ k := by simp only [Finset.mem_range] at hinot; omega
        rw [if_neg this]
    rw [hprod]
    refine Finset.sum_bij (fun q _ => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
    · rintro ⟨k, i⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
      omega
    · rintro ⟨k₁, i₁⟩ hq₁ ⟨k₂, i₂⟩ hq₂ heq
      simp only [Finset.mem_filter] at hq₁ hq₂
      have h1 : i₁ = i₂ := congrArg Prod.fst heq
      have h2 : k₁ - i₁ = k₂ - i₂ := congrArg Prod.snd heq
      ext <;> omega
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨(i + j, i), ?_, by ext <;> omega⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨k, i⟩ hq
      simp only [Finset.mem_filter] at hq
      rw [show i + (k - i) = k by omega]
  rw [hlhs, Finset.sum_filter, Finset.sum_product]

private lemma o375439_three_dvd_rhs (b : ℕ → ℕ) (n : ℕ) : 3 ∣ rhs b n := by
  change 3 ∣ (2 * conv3 b n + subst3 b n)
  rw [o375439_conv3_eq_triples]
  let T := ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
    (fun t => t.1.1 + t.1.2 + t.2 = n)
  let T_diag := T.filter (fun t => t.1.1 = t.1.2 ∧ t.1.2 = t.2)
  let T_off := T.filter (fun t => ¬ (t.1.1 = t.1.2 ∧ t.1.2 = t.2))
  let w : (ℕ × ℕ) × ℕ → ℕ := fun t => b t.1.1 * b t.1.2 * b t.2
  have hpart : T = T_diag ∪ T_off := by
    ext t; simp only [T_diag, T_off, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint T_diag T_off := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [T_diag, T_off, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hsum : ∑ t ∈ T, w t = (∑ t ∈ T_diag, w t) + ∑ t ∈ T_off, w t := by
    rw [hpart, Finset.sum_union hdisj]
  have hoff_dvd : 3 ∣ ∑ t ∈ T_off, w t := by
    let σ : (ℕ × ℕ) × ℕ → (ℕ × ℕ) × ℕ := fun t => ((t.1.2, t.2), t.1.1)
    refine o375439_three_dvd_sum_of_order3 T_off σ w ?_ ?_ ?_ ?_
    · rintro ⟨⟨i, j⟩, k⟩ ht
      simp only [T_off, T, σ, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      refine ⟨⟨⟨⟨ht.1.1.1.2, ht.1.1.2⟩, ht.1.1.1.1⟩, by omega⟩, ?_⟩
      intro ⟨h1, h2⟩; exact ht.2 ⟨h2.symm.trans h1.symm, h1⟩
    · rintro ⟨⟨i, j⟩, k⟩ _; rfl
    · rintro ⟨⟨i, j⟩, k⟩ ht heq
      simp only [T_off, Finset.mem_filter] at ht
      have h1 : j = i := congrArg (fun t => t.1.1) heq
      have h2 : k = j := congrArg (fun t => t.1.2) heq
      exact ht.2 ⟨h1.symm, h2.symm⟩
    · rintro ⟨⟨i, j⟩, k⟩ _; dsimp only [w, σ]; ring
  have hdiag_mod : (2 * ∑ t ∈ T_diag, w t) + subst3 b n ≡ 0 [MOD 3] := by
    change (2 * ∑ t ∈ T_diag, w t) + (if 3 ∣ n then b (n / 3) else 0) ≡ 0 [MOD 3]
    by_cases h3 : 3 ∣ n
    · rw [if_pos h3]
      obtain ⟨m, rfl⟩ := h3
      have hsing : T_diag = {((m, m), m)} := by
        ext ⟨⟨i, j⟩, k⟩
        simp only [T_diag, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton, Prod.mk.injEq]
        omega
      rw [hsing, Finset.sum_singleton, Nat.mul_div_cancel_left m (by norm_num)]
      dsimp only [w]
      have hcube : (b m * b m * b m) % 3 = b m % 3 := by
        have hmod : (b m * b m * b m) % 3 = ((b m % 3) * (b m % 3) * (b m % 3)) % 3 := by
          simp [Nat.mul_mod]
        rw [hmod]
        have hlt : b m % 3 < 3 := Nat.mod_lt _ (by norm_num)
        interval_cases (b m % 3) <;> norm_num
      change (2 * (b m * b m * b m) + b m) % 3 = 0
      omega
    · rw [if_neg h3, add_zero]
      have hemp : T_diag = ∅ := by
        ext ⟨⟨i, j⟩, k⟩
        simp only [T_diag, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hsum3⟩, h1, h2⟩
        exact h3 ⟨i, by omega⟩
      rw [hemp, Finset.sum_empty, mul_zero]
  have hdiag_dvd : 3 ∣ (2 * ∑ t ∈ T_diag, w t) + subst3 b n := Nat.dvd_of_mod_eq_zero hdiag_mod
  change 3 ∣ 2 * (∑ t ∈ T, w t) + subst3 b n
  rw [hsum]
  have heq : 2 * ((∑ t ∈ T_diag, w t) + ∑ t ∈ T_off, w t) + subst3 b n =
      ((2 * ∑ t ∈ T_diag, w t) + subst3 b n) + 2 * ∑ t ∈ T_off, w t := by ring
  rw [heq]
  exact dvd_add hdiag_dvd (dvd_mul_of_dvd_right hoff_dvd 2)

theorem conjecture (n : ℕ) (hn : 1 ≤ n) :
    Odd (a n) ↔ ∃ k : ℕ, n = 3 ^ k ∨ n = 2 * 3 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      rw [a_1]
      exact ⟨fun _ => ⟨0, Or.inl rfl⟩, fun _ => odd_one⟩
    · by_cases hn2 : n = 2
      · subst hn2
        rw [a_2]
        exact ⟨fun _ => ⟨0, Or.inr rfl⟩, fun _ => odd_one⟩
      · have hn3 : 3 ≤ n := by omega
        let b : ℕ → ℕ := fun m => if m < n then a m else 0
        have ha_eq : a n = rhs b n / 3 := by
          rw [a_eq]
          have h0 : n ≠ 0 := by omega
          simp only [h0, hn1, hn2, ↓reduceIte]
          rfl
        have h3a : 3 * a n = rhs b n := by
          rw [ha_eq]
          exact Nat.mul_div_cancel' (o375439_three_dvd_rhs b n)
        have hpar : a n % 2 = subst3 b n % 2 := by
          have hrhs : rhs b n = 2 * conv3 b n + subst3 b n := rfl
          omega
        by_cases h3 : 3 ∣ n
        · obtain ⟨m, rfl⟩ := h3
          have hm1 : 1 ≤ m := by omega
          have hsub : subst3 b (3 * m) = a m := by
            change (if 3 ∣ 3 * m then b ((3 * m) / 3) else 0) = a m
            rw [if_pos (dvd_mul_right 3 m), Nat.mul_div_cancel_left m (by norm_num)]
            dsimp only [b]
            rw [if_pos (by omega)]
          have hodd_iff : Odd (a (3 * m)) ↔ Odd (a m) := by
            rw [Nat.odd_iff, Nat.odd_iff, hpar, hsub]
          rw [hodd_iff, ih m (by omega) hm1]
          constructor
          · rintro ⟨k, rfl | rfl⟩
            · exact ⟨k + 1, Or.inl (by rw [pow_succ]; ring)⟩
            · exact ⟨k + 1, Or.inr (by rw [pow_succ]; ring)⟩
          · rintro ⟨k, hk | hk⟩
            · cases k with
              | zero => simp at hk
              | succ k =>
                rw [pow_succ] at hk
                exact ⟨k, Or.inl (by omega)⟩
            · cases k with
              | zero => simp at hk; omega
              | succ k =>
                rw [pow_succ] at hk
                exact ⟨k, Or.inr (by omega)⟩
        · have hsub0 : subst3 b n = 0 := by
            change (if 3 ∣ n then b (n / 3) else 0) = 0
            rw [if_neg h3]
          rw [hsub0] at hpar
          constructor
          · intro hodd
            rw [Nat.odd_iff] at hodd
            omega
          · rintro ⟨k, hk | hk⟩
            · cases k with
              | zero => simp at hk; omega
              | succ k =>
                exact absurd ⟨3 ^ k, by rw [hk, pow_succ']⟩ h3
            · cases k with
              | zero => simp at hk; omega
              | succ k =>
                exact absurd ⟨2 * 3 ^ k, by rw [hk, pow_succ']; ring⟩ h3

end OpenProofs.OeisA375439
