import FormalConjectures.OEIS.«331631»

/-!
# Proof of `OeisA331631.conjecture`

We prove that the greedy tripling sequence of OEIS A331631 exists as a total sequence following
`OeisA331631.FollowsRule` and is a bijection from `ℕ` onto `{k : ℕ | 0 < k}` (injective and
surjective onto the positive integers).

Key steps:
1. For every `k : ℕ`, `3 ^ (4 * 10 ^ k) ≡ 1 [MOD 10 ^ (k + 1)]`, proved directly by induction on `k`.
   Hence for any positive seed `s` with `d` decimal digits, `s * 3 ^ (4 * 10 ^ (d - 1))` has the
   decimal digits of `s` as its least-significant `d` digits (via `Nat.digits_append_digits`), so
   every positive seed stops at a finite positive exponent `o331631_stopOf s`.
2. We build the finite prefix history `o331631_hist b` non-recursively via `Nat.iterate`, define
   `o331631_a n := ((o331631_hist (n + 1))[n]?).getD 0`, and verify `OeisA331631.FollowsRule`.
3. Strict monotonicity of seeds (`b + 1 ≤ o331631_seed b`) gives surjectivity onto `ℕ_{>0}`.
4. Induction on `b` gives `(o331631_hist b).Nodup` (no overlap within a block since `j ↦ s * 3 ^ j`
   is injective, and no overlap with an earlier block since `s' < s` and `s ∉ o331631_hist b`),
   yielding injectivity.
-/

namespace OpenProofs.OeisA331631

private lemma o331631_pow3_mod_pow10 :
    ∀ k : ℕ, ∃ m : ℕ, 3 ^ (4 * 10 ^ k) = 1 + 10 ^ (k + 1) * m := by
  intro k
  induction k with
  | zero => exact ⟨8, by decide⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    let b : ℕ := 10 ^ k * m
    let u : ℕ := b * (1 + 20 * b + 200 * b ^ 2 + 1000 * b ^ 3 + 2000 * b ^ 4)
    refine ⟨m * (1 + 20 * b + 200 * b ^ 2 + 1000 * b ^ 3 + 2000 * b ^ 4) * (1 + 25 * u), ?_⟩
    have hexp : 4 * 10 ^ (k + 1) = (4 * 10 ^ k) * 10 := by
      rw [pow_succ]; ring
    have hbase : 3 ^ (4 * 10 ^ k) = 1 + 10 * b := by
      dsimp only [b]; rw [hm, pow_succ]; ring
    have hpow5 : (1 + 10 * b) ^ 5 = 1 + 50 * u := by
      dsimp only [u]; ring
    have hpow10 : (1 + 10 * b) ^ 10 = 1 + 100 * u * (1 + 25 * u) := by
      have h10 : (1 + 10 * b) ^ 10 = ((1 + 10 * b) ^ 5) ^ 2 := by ring
      rw [h10, hpow5]; ring
    have hpow10_k2 : 10 ^ (k + 1 + 1) = 10 ^ k * 100 := by
      rw [pow_succ, pow_succ]; ring
    rw [hexp, pow_mul, hbase, hpow10, hpow10_k2]
    dsimp only [u, b]
    ring

private lemma o331631_exists_containsSeed (s : ℕ) (hs : 0 < s) :
    ∃ e : ℕ, 0 < e ∧ OeisA331631.ContainsSeed s (s * 3 ^ e) := by
  have hne : Nat.digits 10 s ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hs.ne'
  have hd_pos : 0 < (Nat.digits 10 s).length := List.length_pos_iff.mpr hne
  set k : ℕ := (Nat.digits 10 s).length - 1
  have hdk : k + 1 = (Nat.digits 10 s).length := Nat.sub_add_cancel hd_pos
  obtain ⟨m, hm⟩ := o331631_pow3_mod_pow10 k
  refine ⟨4 * 10 ^ k, Nat.mul_pos (by decide) (Nat.pow_pos (by decide)), ?_⟩
  have hval : s * 3 ^ (4 * 10 ^ k) = s + 10 ^ (Nat.digits 10 s).length * (s * m) := by
    rw [hm, hdk]; ring
  refine ⟨[], Nat.digits 10 (s * m), ?_⟩
  rw [List.nil_append, hval]
  exact Nat.digits_append_digits (by decide : 0 < 10)

private lemma o331631_le_sum_of_mem : ∀ (L : List ℕ) (x : ℕ), x ∈ L → x ≤ L.sum := by
  intro L
  induction L with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    simp only [List.mem_cons, List.sum_cons] at hx ⊢
    rcases hx with rfl | ht
    · omega
    · have := ih x ht; omega

private lemma o331631_exists_missing (L : List ℕ) : ∃ m : ℕ, 0 < m ∧ m ∉ L := by
  refine ⟨L.sum + 1, Nat.succ_pos _, ?_⟩
  intro hmem
  have := o331631_le_sum_of_mem L (L.sum + 1) hmem
  omega

private noncomputable def o331631_leastMissing (L : List ℕ) : ℕ :=
  @Nat.find (fun m => 0 < m ∧ m ∉ L) (Classical.decPred _) (o331631_exists_missing L)

private lemma o331631_leastMissing_spec (L : List ℕ) :
    0 < o331631_leastMissing L ∧ o331631_leastMissing L ∉ L :=
  @Nat.find_spec (fun m => 0 < m ∧ m ∉ L) (Classical.decPred _) (o331631_exists_missing L)

private lemma o331631_leastMissing_le (L : List ℕ) {m : ℕ} (hm : 0 < m) (hnot : m ∉ L) :
    o331631_leastMissing L ≤ m :=
  @Nat.find_min' (fun x => 0 < x ∧ x ∉ L) (Classical.decPred _)
    (o331631_exists_missing L) m ⟨hm, hnot⟩

private noncomputable def o331631_stopOf (s : ℕ) : ℕ :=
  if h : 0 < s then
    @Nat.find (fun e => 0 < e ∧ OeisA331631.ContainsSeed s (s * 3 ^ e))
      (Classical.decPred _) (o331631_exists_containsSeed s h)
  else 1

private lemma o331631_stopsAt_stopOf {s : ℕ} (hs : 0 < s) :
    OeisA331631.StopsAt s (o331631_stopOf s) := by
  have hdef : o331631_stopOf s =
      @Nat.find (fun e => 0 < e ∧ OeisA331631.ContainsSeed s (s * 3 ^ e))
        (Classical.decPred _) (o331631_exists_containsSeed s hs) := by
    simp only [o331631_stopOf, dif_pos hs]
  rw [hdef]
  have hspec := @Nat.find_spec (fun e => 0 < e ∧ OeisA331631.ContainsSeed s (s * 3 ^ e))
    (Classical.decPred _) (o331631_exists_containsSeed s hs)
  refine ⟨hspec.1, hspec.2, ?_⟩
  intro j hj hlt hc
  exact @Nat.find_min (fun e => 0 < e ∧ OeisA331631.ContainsSeed s (s * 3 ^ e))
    (Classical.decPred _) (o331631_exists_containsSeed s hs) j hlt ⟨hj, hc⟩

private noncomputable def o331631_step (L : List ℕ) : List ℕ :=
  let s := o331631_leastMissing L
  L ++ OeisA331631.blockValues s (o331631_stopOf s)

private noncomputable def o331631_hist (b : ℕ) : List ℕ :=
  o331631_step^[b] []

private noncomputable def o331631_seed (b : ℕ) : ℕ :=
  o331631_leastMissing (o331631_hist b)

private noncomputable def o331631_stop (b : ℕ) : ℕ :=
  o331631_stopOf (o331631_seed b)

private noncomputable def o331631_boundary (b : ℕ) : ℕ :=
  (o331631_hist b).length

private noncomputable def o331631_a (n : ℕ) : ℕ :=
  ((o331631_hist (n + 1))[n]?).getD 0

private lemma o331631_hist_zero : o331631_hist 0 = [] := rfl

private lemma o331631_hist_succ (b : ℕ) :
    o331631_hist (b + 1) =
      o331631_hist b ++ OeisA331631.blockValues (o331631_seed b) (o331631_stop b) := by
  rw [o331631_hist, Function.iterate_succ_apply']
  rfl

private lemma o331631_boundary_zero : o331631_boundary 0 = 0 := rfl

private lemma o331631_boundary_succ (b : ℕ) :
    o331631_boundary (b + 1) = o331631_boundary b + o331631_stop b + 1 := by
  simp only [o331631_boundary, o331631_hist_succ, List.length_append,
    OeisA331631.block_values_length]
  omega

private lemma o331631_le_boundary : ∀ b : ℕ, b ≤ o331631_boundary b := by
  intro b
  induction b with
  | zero => simp [o331631_boundary_zero]
  | succ b ih => rw [o331631_boundary_succ]; omega

private lemma o331631_hist_prefix {b c : ℕ} (hbc : b ≤ c) :
    o331631_hist b <+: o331631_hist c := by
  induction c with
  | zero =>
    have hb : b = 0 := by omega
    subst hb
    exact List.prefix_refl _
  | succ c ih =>
    rcases Nat.eq_or_lt_of_le hbc with rfl | hlt
    · exact List.prefix_refl _
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
        ⟨OeisA331631.blockValues (o331631_seed c) (o331631_stop c), (o331631_hist_succ c).symm⟩

private lemma o331631_a_eq_getElem {b i : ℕ} (hi : i < o331631_boundary b) :
    o331631_a i = (o331631_hist b)[i] := by
  unfold o331631_a
  have hget : (o331631_hist (i + 1))[i]? = some (o331631_hist b)[i] := by
    rcases le_total b (i + 1) with hle | hle
    · obtain ⟨t, ht⟩ := o331631_hist_prefix hle
      rw [← ht, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    · obtain ⟨t, ht⟩ := o331631_hist_prefix hle
      have hi1 : i < (o331631_hist (i + 1)).length :=
        lt_of_lt_of_le (Nat.lt_succ_self i) (o331631_le_boundary (i + 1))
      have heq : (o331631_hist b)[i]? = (o331631_hist (i + 1))[i]? := by
        rw [← ht, List.getElem?_append_left hi1]
      rw [← heq, List.getElem?_eq_getElem hi]
  rw [hget]
  rfl

private lemma o331631_mem_hist_iff {b v : ℕ} :
    v ∈ o331631_hist b ↔ ∃ i < o331631_boundary b, o331631_a i = v := by
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨i, hi, o331631_a_eq_getElem hi⟩
  · rintro ⟨i, hi, rfl⟩
    rw [o331631_a_eq_getElem hi]
    exact List.getElem_mem hi

private lemma o331631_a_block (b j : ℕ) (hj : j ≤ o331631_stop b) :
    o331631_a (o331631_boundary b + j) = o331631_seed b * 3 ^ j := by
  have hi : o331631_boundary b + j < o331631_boundary (b + 1) := by
    rw [o331631_boundary_succ]; omega
  rw [o331631_a_eq_getElem hi]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi, o331631_hist_succ]
  have hle : (o331631_hist b).length ≤ o331631_boundary b + j := Nat.le_add_right _ _
  rw [List.getElem?_append_right hle]
  have hsub : o331631_boundary b + j - (o331631_hist b).length = j := Nat.add_sub_cancel_left _ _
  rw [hsub]
  dsimp only [OeisA331631.blockValues]
  rw [List.getElem?_map, List.getElem?_range (by omega : j < o331631_stop b + 1)]
  rfl

private lemma o331631_a_boundary (b : ℕ) :
    o331631_a (o331631_boundary b) = o331631_seed b := by
  simpa using o331631_a_block b 0 (Nat.zero_le _)

private lemma o331631_followsRule : OeisA331631.FollowsRule o331631_a := by
  refine ⟨o331631_boundary, o331631_stop, o331631_boundary_zero, ?_⟩
  intro b
  dsimp only
  rw [o331631_a_boundary b]
  refine ⟨⟨⟨(o331631_leastMissing_spec _).1, ?_⟩, ?_⟩,
    o331631_stopsAt_stopOf (o331631_leastMissing_spec _).1,
    o331631_a_block b,
    o331631_boundary_succ b⟩
  · intro i hi heq
    exact (o331631_leastMissing_spec (o331631_hist b)).2
      (o331631_mem_hist_iff.mpr ⟨i, hi, heq⟩)
  · intro v ⟨hv_pos, hv_miss⟩
    apply o331631_leastMissing_le (o331631_hist b) hv_pos
    intro hv_mem
    obtain ⟨i, hi, heq⟩ := o331631_mem_hist_iff.mp hv_mem
    exact hv_miss i hi heq

private lemma o331631_seed_lt_succ (b : ℕ) :
    o331631_seed b < o331631_seed (b + 1) := by
  have hspec_next := o331631_leastMissing_spec (o331631_hist (b + 1))
  have hnot_b : o331631_seed (b + 1) ∉ o331631_hist b := by
    intro hmem
    obtain ⟨t, ht⟩ := o331631_hist_prefix (Nat.le_succ b)
    have hmem' : o331631_seed (b + 1) ∈ o331631_hist b ++ t := List.mem_append_left t hmem
    rw [ht] at hmem'
    exact hspec_next.2 hmem'
  have hle : o331631_seed b ≤ o331631_seed (b + 1) :=
    o331631_leastMissing_le (o331631_hist b) hspec_next.1 hnot_b
  have hmem_next : o331631_seed b ∈ o331631_hist (b + 1) := by
    rw [o331631_mem_hist_iff]
    refine ⟨o331631_boundary b, ?_, o331631_a_boundary b⟩
    rw [o331631_boundary_succ]; omega
  have hne : o331631_seed b ≠ o331631_seed (b + 1) := by
    intro heq
    rw [heq] at hmem_next
    exact hspec_next.2 hmem_next
  omega

private lemma o331631_seed_lt_of_lt {b₁ b₂ : ℕ} (h : b₁ < b₂) :
    o331631_seed b₁ < o331631_seed b₂ :=
  strictMono_nat_of_lt_succ o331631_seed_lt_succ h

private lemma o331631_succ_le_seed : ∀ b : ℕ, b + 1 ≤ o331631_seed b := by
  intro b
  induction b with
  | zero => exact (o331631_leastMissing_spec _).1
  | succ b ih =>
    have := o331631_seed_lt_succ b
    omega

private lemma o331631_a_surjective : ∀ k > 0, ∃ n, o331631_a n = k := by
  intro k hk
  have hmem : k ∈ o331631_hist k := by
    by_contra hnot
    have h1 : o331631_seed k ≤ k := o331631_leastMissing_le (o331631_hist k) hk hnot
    have h2 : k + 1 ≤ o331631_seed k := o331631_succ_le_seed k
    omega
  obtain ⟨n, _, hn⟩ := o331631_mem_hist_iff.mp hmem
  exact ⟨n, hn⟩

private lemma o331631_pow3_inj : ∀ j₁ j₂ : ℕ, 3 ^ j₁ = 3 ^ j₂ → j₁ = j₂ := by
  intro j₁
  induction j₁ with
  | zero =>
    intro j₂ h
    cases j₂ with
    | zero => rfl
    | succ k =>
      have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      rw [pow_zero, pow_succ] at h
      omega
  | succ j₁ ih =>
    intro j₂ h
    cases j₂ with
    | zero =>
      have : 1 ≤ 3 ^ j₁ := Nat.one_le_pow j₁ 3 (by decide)
      rw [pow_zero, pow_succ] at h
      omega
    | succ k =>
      rw [pow_succ, pow_succ] at h
      have h1 : 3 ^ j₁ = 3 ^ k := by omega
      exact congrArg Nat.succ (ih k h1)

private lemma o331631_mem_hist_exists_block :
    ∀ (b x : ℕ), x ∈ o331631_hist b →
      ∃ b' < b, ∃ j' ≤ o331631_stop b', x = o331631_seed b' * 3 ^ j' := by
  intro b
  induction b with
  | zero => intro x hx; cases hx
  | succ b ih =>
    intro x hx
    rw [o331631_hist_succ, List.mem_append] at hx
    rcases hx with hprev | hblk
    · obtain ⟨b', hb', j', hj', rfl⟩ := ih x hprev
      exact ⟨b', Nat.lt_succ_of_lt hb', j', hj', rfl⟩
    · dsimp only [OeisA331631.blockValues] at hblk
      rw [List.mem_map] at hblk
      obtain ⟨j, hj_mem, rfl⟩ := hblk
      rw [List.mem_range] at hj_mem
      exact ⟨b, Nat.lt_succ_self b, j, by omega, rfl⟩

private lemma o331631_block_mem_hist {b' b j' : ℕ} (hb : b' < b) (hj : j' ≤ o331631_stop b') :
    o331631_seed b' * 3 ^ j' ∈ o331631_hist b := by
  have h1 : o331631_seed b' * 3 ^ j' ∈
      OeisA331631.blockValues (o331631_seed b') (o331631_stop b') := by
    dsimp only [OeisA331631.blockValues]
    exact List.mem_map.mpr ⟨j', List.mem_range.mpr (by omega), rfl⟩
  have h2 : o331631_seed b' * 3 ^ j' ∈ o331631_hist (b' + 1) := by
    rw [o331631_hist_succ]
    exact List.mem_append_right _ h1
  obtain ⟨t, ht⟩ := o331631_hist_prefix (Nat.succ_le_of_lt hb)
  rw [← ht]
  exact List.mem_append_left t h2

private lemma o331631_hist_nodup : ∀ b : ℕ, (o331631_hist b).Nodup := by
  intro b
  induction b with
  | zero => exact List.nodup_nil
  | succ b ih =>
    rw [o331631_hist_succ, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · dsimp only [OeisA331631.blockValues]
      apply List.Nodup.map _ List.nodup_range
      intro j₁ j₂ heq
      have hs : 0 < o331631_seed b := (o331631_leastMissing_spec _).1
      exact o331631_pow3_inj j₁ j₂ (Nat.eq_of_mul_eq_mul_left hs heq)
    · intro x hx y hy heq
      subst heq
      obtain ⟨b', hb', j', hj', hxeq⟩ := o331631_mem_hist_exists_block b x hx
      dsimp only [OeisA331631.blockValues] at hy
      rw [List.mem_map] at hy
      obtain ⟨j, _, hyeq⟩ := hy
      have hprod : o331631_seed b' * 3 ^ j' = o331631_seed b * 3 ^ j :=
        hxeq.symm.trans hyeq.symm
      have hseed_lt : o331631_seed b' < o331631_seed b := o331631_seed_lt_of_lt hb'
      rcases le_or_gt j' j with hle | hlt
      · set d : ℕ := j - j'
        have hjd : j = j' + d := (Nat.add_sub_of_le hle).symm
        have hmul : o331631_seed b' * 3 ^ j' = (o331631_seed b * 3 ^ d) * 3 ^ j' := by
          rw [hprod, hjd, pow_add]; ring
        have hcancel : o331631_seed b' = o331631_seed b * 3 ^ d :=
          Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3)) hmul
        have h1le : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
        have hle_seed : o331631_seed b ≤ o331631_seed b * 3 ^ d :=
          Nat.le_mul_of_pos_right _ h1le
        omega
      · set d : ℕ := j' - j
        have hjd : j' = j + d := (Nat.add_sub_of_le (Nat.le_of_lt hlt)).symm
        have hmul : (o331631_seed b' * 3 ^ d) * 3 ^ j = o331631_seed b * 3 ^ j := by
          rw [← hprod, hjd, pow_add]; ring
        have hcancel : o331631_seed b' * 3 ^ d = o331631_seed b :=
          Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3)) hmul
        have hd_le : d ≤ o331631_stop b' := by omega
        have hmem : o331631_seed b ∈ o331631_hist b := by
          rw [← hcancel]
          exact o331631_block_mem_hist hb' hd_le
        exact (o331631_leastMissing_spec (o331631_hist b)).2 hmem

private lemma o331631_a_injective : Function.Injective o331631_a := by
  intro i j hij
  set b : ℕ := max i j + 1
  have hi : i < o331631_boundary b :=
    lt_of_lt_of_le (by omega) (o331631_le_boundary b)
  have hj : j < o331631_boundary b :=
    lt_of_lt_of_le (by omega) (o331631_le_boundary b)
  have hget : (o331631_hist b)[i] = (o331631_hist b)[j] := by
    rw [← o331631_a_eq_getElem hi, ← o331631_a_eq_getElem hj, hij]
  exact ((o331631_hist_nodup b).getElem_inj_iff).mp hget

/--
[OEIS A331631](https://oeis.org/A331631) states:
The sequence is conjectured to be a permutation of the positive integers.
-/
theorem conjecture :
    ∃ a : ℕ → ℕ, OeisA331631.FollowsRule a ∧ Function.Injective a ∧
      ∀ k > 0, ∃ n, a n = k :=
  ⟨o331631_a, o331631_followsRule, o331631_a_injective, o331631_a_surjective⟩

end OpenProofs.OeisA331631
