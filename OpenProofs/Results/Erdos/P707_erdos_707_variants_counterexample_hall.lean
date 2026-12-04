import FormalConjectures.ErdosProblems.«707»

/-!
# `Erdos707.erdos_707.variants.counterexample_hall`

Upstream: `Erdos707.erdos_707.variants.counterexample_hall` (category research solved),
`FormalConjectures/ErdosProblems/707.lean` line 118 ([Ha47], [arxiv/2510.19804]).
Proof idea: Disprove extendability of Hall's Sidon set `A = {1, 3, 9, 10, 13}` (a translate of
`{-8, -6, 0, 1, 4}`) to any perfect difference set `B` modulo `n > 0` by splitting on the parity
of the order `m = |D| - 1` (where `D ⊆ ZMod n` is the injective image of `B`, `n = m^2 + m + 1`
is odd, and `m ≥ 4`, `n ≥ 21`):
1. **Odd `m` (Baer 1946 polarity theorem):** For the polarity `x ↔ L(-x)` (`L t = D + t`), the
   set of absolute points `Abs = {x | 2*x ∈ D}` has size `m + 1`. Each absolute line `L(-a)` meets
   `Abs` only at `a`; each non-absolute line `L t` carries a fixed-point-free involution on
   `L t \ Abs`, so `|L t ∩ Abs|` is even. Partitioning `Abs \ {a}` over the `m` non-absolute lines
   through `a` forces `|L t ∩ Abs| ≤ 2` for every `t`. Taking `s = -17`, the three distinct
   elements `9, 10, 13 ∈ D` satisfy `2*d + (-17) ∈ {1, 3, 9} ⊆ D`, contradiction.
2. **Even `m` (Hall 1947 multiplier theorem for `p = 2`):** Let
   `c(g) = |{(a, b) ∈ D × D | 2*a - b = g}|`. Counting `{(a₁, a₂, b) ∈ D³ | a₁ + a₂ - b = g}`
   two ways (swap involution on `a₁ ≠ a₂` vs. fibering over `a₁ ∈ D`) shows `c(g)` is odd, so
   `a(g) = c(g) - 1 ≥ 0`. Counting pairs and quadruples gives `∑ a(g) = m` and `∑ a(g)² = m²`,
   forcing a unique `g₀` with `c(g₀) = m + 1`, i.e., `∀ x ∈ D, 2*x - g₀ ∈ D`. Comparing
   differences `2*(10 - 9) = 3 - 1` and `2*(3 - 1) = 13 - 9` yields `g₀ = 17` and `g₀ = -7` in
   `ZMod n`, so `n ∣ 24`, contradicting `n ≥ 21` and `n` odd.
-/

open Function Set
open Erdos707

namespace OpenProofs.Erdos707

/-- Generic kernel-decidable Sidon checker for finite lists of natural numbers. -/
theorem erdos707_isSidon_of_list_all (l : List ℕ)
    (h : l.all (fun i₁ => l.all (fun j₁ => l.all (fun i₂ => l.all (fun j₂ =>
      decide (i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)))))) = true) :
    IsSidon { x : ℕ | x ∈ l } := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  have h1 := List.all_eq_true.mp h i₁ hi₁
  have h2 := List.all_eq_true.mp h1 j₁ hj₁
  have h3 := List.all_eq_true.mp h2 i₂ hi₂
  have h4 := List.all_eq_true.mp h3 j₂ hj₂
  exact of_decide_eq_true h4 hsum

/-- A finite perfect difference set in `ZMod v`: every nonzero residue is uniquely `a - b`
with `a, b ∈ D`. -/
def Erdos707PDS {v : ℕ} (D : Finset (ZMod v)) : Prop :=
  ∀ x : ZMod v, x ≠ 0 → ∃! p : ZMod v × ZMod v, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 - p.2 = x

theorem Erdos707PDS.uniq {v : ℕ} {D : Finset (ZMod v)} (hD : Erdos707PDS D)
    {a₁ b₁ a₂ b₂ : ZMod v} (ha₁ : a₁ ∈ D) (hb₁ : b₁ ∈ D) (ha₂ : a₂ ∈ D) (hb₂ : b₂ ∈ D)
    (hne : a₁ - b₁ ≠ 0) (heq : a₁ - b₁ = a₂ - b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨p, _, hp⟩ := hD (a₁ - b₁) hne
  have h1 : (a₁, b₁) = p := hp (a₁, b₁) ⟨ha₁, hb₁, rfl⟩
  have h2 : (a₂, b₂) = p := hp (a₂, b₂) ⟨ha₂, hb₂, heq.symm⟩
  have h12 : (a₁, b₁) = (a₂, b₂) := h1.trans h2.symm
  exact ⟨congrArg Prod.fst h12, congrArg Prod.snd h12⟩

theorem Erdos707PDS.card_eq {v : ℕ} [NeZero v] {D : Finset (ZMod v)} (hD : Erdos707PDS D) :
    D.card * (D.card - 1) + 1 = v := by
  have hbij : D.offDiag.card = ((Finset.univ : Finset (ZMod v)).erase 0).card := by
    refine Finset.card_bij (fun p _ => p.1 - p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_offDiag] at hp
      exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hp.2.2, Finset.mem_univ _⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_offDiag] at hp₁ hp₂
      obtain ⟨h1, h2⟩ := hD.uniq hp₁.1 hp₁.2.1 hp₂.1 hp₂.2.1 (sub_ne_zero.mpr hp₁.2.2) heq
      exact Prod.ext h1 h2
    · intro x hx
      rw [Finset.mem_erase] at hx
      obtain ⟨p, ⟨hp1, hp2, hsub⟩, _⟩ := hD x hx.1
      refine ⟨p, Finset.mem_offDiag.mpr ⟨hp1, hp2, ?_⟩, hsub⟩
      intro heq; rw [heq, sub_self] at hsub; exact hx.1 hsub.symm
  have hoff : D.offDiag.card = D.card * (D.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have herase : ((Finset.univ : Finset (ZMod v)).erase 0).card = v - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hv : 1 ≤ v := Nat.pos_of_ne_zero (NeZero.ne v)
  omega

/-- Convert `IsPerfectDifferenceSet B v` (`v > 0`) into a `Finset (ZMod v)` satisfying
`Erdos707PDS`, together with injectivity of `Nat.cast` on `B`. -/
theorem erdos707_pds_of_isPerfectDifferenceSet {B : Set ℕ} {v : ℕ} [NeZero v]
    (hB : IsPerfectDifferenceSet B v) :
    ∃ D : Finset (ZMod v), Erdos707PDS D ∧
      (∀ a ∈ B, (a : ZMod v) ∈ D) ∧
      Set.InjOn (Nat.cast : ℕ → ZMod v) B := by
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod v) B := by
    intro a ha b hb hab
    by_contra hne
    have hmem : ((a : ZMod v) - (b : ZMod v)) ∈ { x : ZMod v | x ≠ 0 } :=
      hB.mapsTo (show (a, b) ∈ B.offDiag from ⟨ha, hb, hne⟩)
    exact hmem (sub_eq_zero.mpr hab)
  have hB_fin : B.Finite := (Set.toFinite ((Nat.cast : ℕ → ZMod v) '' B)).of_finite_image hinj
  let Bfin : Finset ℕ := hB_fin.toFinset
  let D : Finset (ZMod v) := Bfin.image (Nat.cast : ℕ → ZMod v)
  have hmemD : ∀ a ∈ B, (a : ZMod v) ∈ D := fun a ha =>
    Finset.mem_image_of_mem _ (hB_fin.mem_toFinset.mpr ha)
  refine ⟨D, ?_, hmemD, hinj⟩
  intro x hx
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hne⟩, hsub⟩ := hB.surjOn hx
  refine ⟨((a : ZMod v), (b : ZMod v)), ⟨hmemD a ha, hmemD b hb, hsub⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hc, hd, hcd⟩
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hd
  rw [hB_fin.mem_toFinset] at ha' hb'
  have hne' : a' ≠ b' := by
    intro heq; subst heq; rw [sub_self] at hcd; exact hx hcd.symm
  have heq : (a', b') = (a, b) :=
    hB.injOn ⟨ha', hb', hne'⟩ ⟨ha, hb, hne⟩ (hcd.trans hsub.symm)
  have h1 : a' = a := congrArg Prod.fst heq
  have h2 : b' = b := congrArg Prod.snd heq
  subst h1; subst h2; rfl

theorem erdos707_v_odd {v m : ℕ} (hv : v = m ^ 2 + m + 1) : v % 2 = 1 := by
  have hev : (m ^ 2 + m) % 2 = 0 := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; ring_nf; omega
    · rw [hk]; ring_nf; omega
  omega

private lemma erdos707_two_mul_inv2 {v : ℕ} (hodd : v % 2 = 1) :
    (2 : ZMod v) * (((v + 1) / 2 : ℕ) : ZMod v) = 1 := by
  rw [← Nat.cast_two, ← Nat.cast_mul, show 2 * ((v + 1) / 2) = v + 1 by omega,
    Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma erdos707_mul_two_inj {v : ℕ} (hodd : v % 2 = 1) :
    Function.Injective fun x : ZMod v => 2 * x := by
  intro x y hxy; dsimp only at hxy
  have hinv := erdos707_two_mul_inv2 hodd
  let c : ZMod v := (((v + 1) / 2 : ℕ) : ZMod v)
  calc x = 1 * x := (one_mul x).symm
    _ = (2 * c) * x := by rw [hinv]
    _ = c * (2 * x) := by ring
    _ = c * (2 * y) := by rw [hxy]
    _ = (2 * c) * y := by ring
    _ = 1 * y := by rw [hinv]
    _ = y := one_mul y

/-- Any finite set admitting a fixed-point-free involution has even cardinality. -/
theorem erdos707_even_card_of_fpf_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S)
    (hfpf : ∀ x ∈ S, f x ≠ x)
    (hinv : ∀ x ∈ S, f (f x) = x) : S.card % 2 = 0 := by
  suffices ∀ k : ℕ, ∀ T : Finset α, T.card = k →
      (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f x ≠ x) → (∀ x ∈ T, f (f x) = x) →
      T.card % 2 = 0 from this S.card S rfl hmem hfpf hinv
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T hTk hm hf hi
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ T := hm x hx
      have hne : f x ≠ x := hf x hx
      have hfx_er : f x ∈ T.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      let T' := (T.erase x).erase (f x)
      have hge2 : 2 ≤ T.card := by
        have hsub : ({x, f x} : Finset α) ⊆ T := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne.symm] at hc
        exact hc
      have hT'_card : T'.card = k - 2 := by
        have h1 : (T.erase x).card = T.card - 1 := Finset.card_erase_of_mem hx
        have h2 : T'.card = (T.erase x).card - 1 := Finset.card_erase_of_mem hfx_er
        omega
      have hT'_even : T'.card % 2 = 0 := by
        refine ih (k - 2) (by omega) T' hT'_card ?_ ?_ ?_
        · intro y hy
          have hy1 := Finset.mem_erase.mp hy
          have hy2 := Finset.mem_erase.mp hy1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hm y hy2.2⟩⟩
          · intro heq; exact hy2.1 (by rw [← hi y hy2.2, heq, hi x hx])
          · intro heq; exact hy1.1 (by rw [← hi y hy2.2, heq])
        · intro y hy; exact hf y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
        · intro y hy; exact hi y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      omega

private lemma erdos707_sum_mod_two_of_odd {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) (h : ∀ x ∈ S, f x % 2 = 1) :
    (∑ x ∈ S, f x) % 2 = S.card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := h x (Finset.mem_insert_self x s)
    have h2 := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    omega

private lemma erdos707_sum_sq_le_sq_sum {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) : ∑ x ∈ S, f x ^ 2 ≤ (∑ x ∈ S, f x) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hexp : (f x + ∑ y ∈ s, f y) ^ 2 =
        f x ^ 2 + 2 * f x * (∑ y ∈ s, f y) + (∑ y ∈ s, f y) ^ 2 := by ring
    omega

/-- Baer's polarity theorem (1946) for cyclic planar difference sets of odd order `m`:
for every `s : ZMod v`, at most `2` elements `d ∈ D` satisfy `2 * d + s ∈ D`. -/
theorem erdos707_baer_abs_le_two_of_odd {v m : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : Erdos707PDS D) (hcard : D.card = m + 1) (hv : v = m ^ 2 + m + 1)
    (hm_odd : m % 2 = 1) (s : ZMod v) :
    (D.filter fun d => 2 * d + s ∈ D).card ≤ 2 := by
  have hodd : v % 2 = 1 := erdos707_v_odd hv
  have hmul2_inj := erdos707_mul_two_inj hodd
  let inv2 : ZMod v := (((v + 1) / 2 : ℕ) : ZMod v)
  have h2inv : 2 * inv2 = 1 := erdos707_two_mul_inv2 hodd
  let Abs : Finset (ZMod v) := Finset.univ.filter fun x => 2 * x ∈ D
  let L : ZMod v → Finset (ZMod v) := fun t => Finset.univ.filter fun x => x - t ∈ D
  have hAbs_card : Abs.card = m + 1 := by
    rw [← hcard]
    refine Finset.card_bij (fun x _ => 2 * x) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ h; exact hmul2_inj h
    · intro d hd
      have hmul : 2 * (inv2 * d) = d := by
        calc 2 * (inv2 * d) = (2 * inv2) * d := by ring
          _ = d := by rw [h2inv, one_mul]
      refine ⟨inv2 * d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hmul]⟩, hmul⟩
  have hL_card : ∀ t : ZMod v, (L t).card = m + 1 := fun t => by
    rw [← hcard]
    refine Finset.card_bij (fun x _ => x - t) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ h; exact sub_left_inj.mp h
    · intro d hd
      refine ⟨d + t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hd⟩,
        add_sub_cancel_right d t⟩
  have habs_line : ∀ a ∈ Abs, ∀ b ∈ Abs, b ∈ L (-a) → b = a := by
    intro a ha b hb hab
    have haD : 2 * a ∈ D := (Finset.mem_filter.mp ha).2
    have hbD : 2 * b ∈ D := (Finset.mem_filter.mp hb).2
    have habD : b + a ∈ D := by
      have h := (Finset.mem_filter.mp hab).2
      simpa only [sub_neg_eq_add] using h
    by_contra hne
    have hdiff_ne : (b + a) - 2 * a ≠ 0 := by
      rw [show (b + a) - 2 * a = b - a by ring]
      exact sub_ne_zero.mpr hne
    have hdiff_eq : (b + a) - 2 * a = 2 * b - (b + a) := by ring
    obtain ⟨heq, _⟩ := hD.uniq habD haD hbD habD hdiff_ne hdiff_eq
    exact hne (sub_eq_zero.mp (by calc b - a = 2 * b - (b + a) := by ring
      _ = 0 := by rw [heq, sub_self]))
  have hnonabs_even : ∀ t : ZMod v, -t ∉ Abs → (L t \ Abs).card % 2 = 0 := by
    intro t ht
    have hxt_ne : ∀ x ∈ L t \ Abs, x + t ≠ 0 := by
      intro x hx h0
      have hx_eq : x = -t := eq_neg_of_add_eq_zero_left h0
      have hxD : x - t ∈ D := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      rw [hx_eq, show (-t) - t = 2 * (-t) by ring] at hxD
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD⟩)
    let f : ZMod v → ZMod v := fun x =>
      if h : x + t ≠ 0 then (hD (x + t) h).choose.2 + t else x
    have hf_spec : ∀ (x : ZMod v) (h : x + t ≠ 0), f x - t ∈ D ∧ f x + x ∈ D := by
      intro x h
      have hfx : f x = (hD (x + t) h).choose.2 + t := dif_pos h
      have hp := (hD (x + t) h).choose_spec.1
      refine ⟨?_, ?_⟩
      · rw [hfx, add_sub_cancel_right]; exact hp.2.1
      · rw [hfx]
        have heq : (hD (x + t) h).choose.2 + t + x = (hD (x + t) h).choose.1 := by
          calc (hD (x + t) h).choose.2 + t + x
              = (hD (x + t) h).choose.2 + (x + t) := by ring
            _ = (hD (x + t) h).choose.2 + ((hD (x + t) h).choose.1 - (hD (x + t) h).choose.2) := by
                rw [hp.2.2]
            _ = (hD (x + t) h).choose.1 := by ring
        rw [heq]; exact hp.1
    have hf_uniq : ∀ x y : ZMod v, x + t ≠ 0 → y - t ∈ D → y + x ∈ D → y = f x := by
      intro x y h hy1 hy2
      obtain ⟨hf1, hf2⟩ := hf_spec x h
      have heq : (y + x) - (y - t) = (f x + x) - (f x - t) := by ring
      have hne : (y + x) - (y - t) ≠ 0 := by rwa [show (y + x) - (y - t) = x + t by ring]
      obtain ⟨_, hsub⟩ := hD.uniq hy2 hy1 hf2 hf1 hne heq
      exact sub_left_inj.mp hsub
    refine erdos707_even_card_of_fpf_involution (L t \ Abs) f ?_ ?_ ?_
    · intro x hx
      have hne0 := hxt_ne x hx
      obtain ⟨hf1, hf2⟩ := hf_spec x hne0
      have hxL : x - t ∈ D := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      have hxNA : x ∉ Abs := (Finset.mem_sdiff.mp hx).2
      have hfy_ne_x : f x ≠ x := by
        intro heq; rw [heq, show x + x = 2 * x by ring] at hf2
        exact hxNA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2⟩)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1⟩, fun hfyA => ?_⟩
      have h2yD : 2 * f x ∈ D := (Finset.mem_filter.mp hfyA).2
      have hxy_ne : (f x + x) - 2 * f x ≠ 0 := by
        rw [show (f x + x) - 2 * f x = x - f x by ring]
        exact sub_ne_zero.mpr hfy_ne_x.symm
      have hxy_eq : (f x + x) - 2 * f x = (x - t) - (f x - t) := by ring
      obtain ⟨_, heq2⟩ := hD.uniq hf2 h2yD hxL hf1 hxy_ne hxy_eq
      have hyt : f x = -t := eq_neg_of_add_eq_zero_left
        (by calc f x + t = 2 * f x - (f x - t) := by ring
          _ = 0 := by rw [heq2, sub_self])
      exact ht (hyt ▸ hfyA)
    · intro x hx heq
      have hf2 := (hf_spec x (hxt_ne x hx)).2
      rw [heq, show x + x = 2 * x by ring] at hf2
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2⟩)
    · intro x hx
      have hne0 := hxt_ne x hx
      obtain ⟨hf1, hf2⟩ := hf_spec x hne0
      have hxL : x - t ∈ D := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      have hfx_mem : f x ∈ L t \ Abs := by
        have hfy_ne_x : f x ≠ x := by
          intro heq; rw [heq, show x + x = 2 * x by ring] at hf2
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2⟩)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1⟩, fun hfyA => ?_⟩
        have h2yD : 2 * f x ∈ D := (Finset.mem_filter.mp hfyA).2
        have hxy_ne : (f x + x) - 2 * f x ≠ 0 := by
          rw [show (f x + x) - 2 * f x = x - f x by ring]
          exact sub_ne_zero.mpr hfy_ne_x.symm
        obtain ⟨_, heq2⟩ := hD.uniq hf2 h2yD hxL hf1 hxy_ne (by ring : (f x + x) - 2 * f x = (x - t) - (f x - t))
        have hyt : f x = -t := eq_neg_of_add_eq_zero_left
          (by calc f x + t = 2 * f x - (f x - t) := by ring
            _ = 0 := by rw [heq2, sub_self])
        exact ht (hyt ▸ hfyA)
      exact (hf_uniq (f x) x (hxt_ne (f x) hfx_mem) hxL (by rwa [add_comm])).symm
  have hLAbs_le : ∀ t : ZMod v, (L t ∩ Abs).card ≤ 2 := by
    intro t
    by_cases ht : -t ∈ Abs
    · have hsub : L t ∩ Abs ⊆ {-t} := by
        intro x hx
        rw [Finset.mem_singleton]
        have hx1 := (Finset.mem_inter.mp hx).1
        have hx2 := (Finset.mem_inter.mp hx).2
        exact habs_line (-t) ht x hx2 (by rwa [neg_neg])
      exact (Finset.card_le_card hsub).trans (by simp)
    · by_contra hgt
      have hge3 : 3 ≤ (L t ∩ Abs).card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (L t ∩ Abs).card by omega)
      have haL : a ∈ L t := (Finset.mem_inter.mp ha).1
      have haA : a ∈ Abs := (Finset.mem_inter.mp ha).2
      have ht_ne : t ≠ -a := fun heq => ht (by rw [heq, neg_neg]; exact haA)
      let allLinesA : Finset (ZMod v) := Finset.univ.filter fun u => a ∈ L u
      have hnega_mem : -a ∈ allLinesA := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [sub_neg_eq_add, show a + a = 2 * a by ring]
        exact (Finset.mem_filter.mp haA).2
      have hall_card : allLinesA.card = m + 1 := by
        rw [← hcard]
        refine Finset.card_bij (fun u _ => a - u) ?_ ?_ ?_
        · intro u hu; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2
        · intro u₁ _ u₂ _ h; exact sub_right_inj.mp h
        · intro d hd
          refine ⟨a - d, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hd⟩⟩, by ring⟩
      let LinesA := allLinesA.erase (-a)
      have hLinesA_card : LinesA.card = m := by
        rw [Finset.card_erase_of_mem hnega_mem, hall_card]; omega
      have ht_mem : t ∈ LinesA :=
        Finset.mem_erase.mpr ⟨ht_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haL⟩⟩
      let fiber : ZMod v → Finset (ZMod v) := fun u => L u ∩ Abs.erase a
      have hdisj : Set.PairwiseDisjoint (LinesA : Set (ZMod v)) fiber := by
        intro u₁ hu₁ u₂ hu₂ hne
        change Disjoint (fiber u₁) (fiber u₂); rw [Finset.disjoint_left]
        intro b hb₁ hb₂
        have hb_ne : b ≠ a := (Finset.mem_erase.mp (Finset.mem_inter.mp hb₁).2).1
        have ha1 : a - u₁ ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_erase.mp (Finset.mem_coe.mp hu₁)).2).2).2
        have ha2 : a - u₂ ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_erase.mp (Finset.mem_coe.mp hu₂)).2).2).2
        have hb1 : b - u₁ ∈ D := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₁).1).2
        have hb2 : b - u₂ ∈ D := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₂).1).2
        have hdiff_ne : (a - u₁) - (b - u₁) ≠ 0 := by
          rw [show (a - u₁) - (b - u₁) = a - b by ring]
          exact sub_ne_zero.mpr hb_ne.symm
        obtain ⟨heq, _⟩ := hD.uniq ha1 hb1 ha2 hb2 hdiff_ne (by ring)
        exact hne (sub_right_inj.mp heq)
      have hunion : LinesA.biUnion fiber = Abs.erase a := by
        ext b
        simp only [Finset.mem_biUnion, fiber, Finset.mem_inter]
        constructor
        · rintro ⟨_, _, _, hb⟩; exact hb
        · intro hb
          have hb_ne : b ≠ a := (Finset.mem_erase.mp hb).1
          have hbA : b ∈ Abs := (Finset.mem_erase.mp hb).2
          obtain ⟨p, ⟨hp1, hp2, hsub⟩, _⟩ := hD (a - b) (sub_ne_zero.mpr hb_ne.symm)
          let u : ZMod v := a - p.1
          have hau : a ∈ L u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rwa [show a - u = p.1 by dsimp only [u]; ring]⟩
          have hbu : b ∈ L u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have heq : b - u = p.2 := by
              dsimp only [u]
              calc b - (a - p.1) = p.1 - (a - b) := by ring
                _ = p.1 - (p.1 - p.2) := by rw [hsub]
                _ = p.2 := by ring
            rwa [heq]⟩
          have hu_ne : u ≠ -a := fun heq => hb_ne (habs_line a haA b hbA (heq ▸ hbu))
          exact ⟨u, Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau⟩⟩,
            hbu, hb⟩
      have hsum_eq : ∑ u ∈ LinesA, (fiber u).card = m := by
        rw [← Finset.card_biUnion hdisj, hunion, Finset.card_erase_of_mem haA, hAbs_card]; omega
      have hfib_eq : ∀ u ∈ LinesA, (fiber u).card = (L u ∩ Abs).card - 1 := fun u hu => by
        have hau : a ∈ L u ∩ Abs := Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2, haA⟩
        have hset : fiber u = (L u ∩ Abs).erase a := by
          ext x; simp only [fiber, Finset.mem_inter, Finset.mem_erase]; tauto
        rw [hset, Finset.card_erase_of_mem hau]
      have hfib_ge1 : ∀ u ∈ LinesA, 1 ≤ (fiber u).card := fun u hu => by
        have hu_ne : u ≠ -a := (Finset.mem_erase.mp hu).1
        have hau : a ∈ L u := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
        have hnu : -u ∉ Abs := fun h =>
          hu_ne (by have heq := habs_line (-u) h a haA (by rwa [neg_neg]); rw [heq, neg_neg])
        have hev := hnonabs_even u hnu
        have hpart : (L u ∩ Abs).card + (L u \ Abs).card = (L u).card := by
          have hd : Disjoint (L u ∩ Abs) (L u \ Abs) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
          have hu' : (L u ∩ Abs) ∪ (L u \ Abs) = L u := by
            ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu']
        rw [hL_card u] at hpart
        have hpos : 1 ≤ (L u ∩ Abs).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨hau, haA⟩⟩
        rw [hfib_eq u hu]
        omega
      have ht_ge2 : 2 ≤ (fiber t).card := by rw [hfib_eq t ht_mem]; omega
      have hsplit := Finset.add_sum_erase LinesA (fun u => (fiber u).card) ht_mem
      have hrest : m - 1 ≤ ∑ u ∈ LinesA.erase t, (fiber u).card := by
        calc m - 1 = (LinesA.erase t).card := by
              rw [Finset.card_erase_of_mem ht_mem, hLinesA_card]
          _ = ∑ _u ∈ LinesA.erase t, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ u ∈ LinesA.erase t, (fiber u).card :=
              Finset.sum_le_sum fun u hu => hfib_ge1 u (Finset.erase_subset _ _ hu)
      omega
  let t : ZMod v := inv2 * s
  have h2t : 2 * t = s := by
    dsimp only [t]
    calc 2 * (inv2 * s) = (2 * inv2) * s := by ring
      _ = s := by rw [h2inv, one_mul]
  have hsub_le : (D.filter fun d => 2 * d + s ∈ D).card ≤ (L t ∩ Abs).card := by
    have himg : ((D.filter fun d => 2 * d + s ∈ D).image fun d => d + t) ⊆ L t ∩ Abs := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      have hd1 := (Finset.mem_filter.mp hd).1
      have hd2 := (Finset.mem_filter.mp hd).2
      refine Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hd1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rwa [show 2 * (d + t) = 2 * d + s by rw [mul_add, h2t]]
    have hinj : Function.Injective (fun d : ZMod v => d + t) := fun _ _ h => add_right_cancel h
    rw [← Finset.card_image_of_injective _ hinj]
    exact Finset.card_le_card himg
  exact hsub_le.trans (hLAbs_le t)

/-- Hall's multiplier theorem (1947) for `p = 2`: if `D ⊆ ZMod v` is a perfect difference set
of even order `m` (`|D| = m + 1`, `v = m^2 + m + 1`), then `2` is a multiplier of `D`. -/
theorem erdos707_two_multiplier_of_even {v m : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : Erdos707PDS D) (hcard : D.card = m + 1) (hv : v = m ^ 2 + m + 1)
    (hm_even : m % 2 = 0) :
    ∃ g₀ : ZMod v, ∀ a ∈ D, 2 * a - g₀ ∈ D := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hv1 : v = 1 := by omega
    subst hv1
    exact ⟨0, fun a ha => by rwa [Subsingleton.elim (2 * a - 0) a]⟩
  have hodd : v % 2 = 1 := erdos707_v_odd hv
  have hmul2_inj := erdos707_mul_two_inj hodd
  let c : ZMod v → ℕ := fun g => ((D ×ˢ D).filter fun p => 2 * p.1 - p.2 = g).card
  have hc_pos : ∀ g : ZMod v, 1 ≤ c g := fun g => by
    let X : Finset ((ZMod v × ZMod v) × ZMod v) :=
      ((D ×ˢ D) ×ˢ D).filter fun q => q.1.1 + q.1.2 - q.2 = g
    let Xdiag := X.filter fun q => q.1.1 = q.1.2
    let Xoff := X.filter fun q => q.1.1 ≠ q.1.2
    have hX_split : X.card = Xdiag.card + Xoff.card := by
      have hd : Disjoint Xdiag Xoff := by
        rw [Finset.disjoint_left]; intro q h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu : Xdiag ∪ Xoff = X := by
        ext q; simp only [Xdiag, Xoff, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hdiag_eq : Xdiag.card = c g := by
      refine Finset.card_bij (fun q _ => (q.1.1, q.2)) ?_ ?_ ?_
      · intro q hq
        have hq1 := Finset.mem_filter.mp hq
        have hq2 := Finset.mem_filter.mp hq1.1
        have hmem := Finset.mem_product.mp hq2.1
        have hmem1 := Finset.mem_product.mp hmem.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem1.1, hmem.2⟩, ?_⟩
        dsimp only; rw [← hq1.2] at hq2; rw [two_mul]
        exact hq2.2
      · intro q₁ hq₁ q₂ hq₂ heq
        have he1 : q₁.1.1 = q₁.1.2 := (Finset.mem_filter.mp hq₁).2
        have he2 : q₂.1.1 = q₂.1.2 := (Finset.mem_filter.mp hq₂).2
        have hf : q₁.1.1 = q₂.1.1 := (Prod.mk.inj heq).1
        have hs : q₁.2 = q₂.2 := (Prod.mk.inj heq).2
        exact Prod.ext (Prod.ext hf (by rw [← he1, hf, he2])) hs
      · intro p hp
        have hp1 := Finset.mem_filter.mp hp
        have hp2 := Finset.mem_product.mp hp1.1
        refine ⟨((p.1, p.1), p.2), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨hp2.1, hp2.1⟩, hp2.2⟩,
            by rw [← two_mul]; exact hp1.2⟩, rfl⟩, rfl⟩
    have hoff_even : Xoff.card % 2 = 0 := by
      refine erdos707_even_card_of_fpf_involution Xoff (fun q => ((q.1.2, q.1.1), q.2)) ?_ ?_ ?_
      · intro q hq
        have hq1 := Finset.mem_filter.mp hq
        have hq2 := Finset.mem_filter.mp hq1.1
        have hmem := Finset.mem_product.mp hq2.1
        have hmem1 := Finset.mem_product.mp hmem.1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨hmem1.2, hmem1.1⟩, hmem.2⟩,
            by rw [add_comm]; exact hq2.2⟩, hq1.2.symm⟩
      · intro q hq heq
        exact (Finset.mem_filter.mp hq).2 (congrArg (fun z => z.1.1) heq).symm
      · intro q _; rfl
    have hX_odd : X.card % 2 = 1 := by
      have hfib : X.card = ∑ a₁ ∈ D, (X.filter fun q => q.1.1 = a₁).card :=
        Finset.card_eq_sum_card_fiberwise fun q hq =>
          (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).1
      rw [hfib, erdos707_sum_mod_two_of_odd D _ ?_, hcard]
      · omega
      · intro a₁ ha₁
        let F := (D ×ˢ D).filter fun p => p.1 - p.2 = g - a₁
        have hFeq : (X.filter fun q => q.1.1 = a₁).card = F.card := by
          refine Finset.card_bij (fun q _ => (q.1.2, q.2)) ?_ ?_ ?_
          · intro q hq
            have hq1 := Finset.mem_filter.mp hq
            have hq2 := Finset.mem_filter.mp hq1.1
            have hmem := Finset.mem_product.mp hq2.1
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hmem.1).2, hmem.2⟩, ?_⟩
            have hsum : a₁ + q.1.2 - q.2 = g := hq1.2 ▸ hq2.2
            rw [← hsum]; ring
          · intro q₁ hq₁ q₂ hq₂ heq
            exact Prod.ext
              (Prod.ext ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm)
                (Prod.mk.inj heq).1)
              (Prod.mk.inj heq).2
          · intro p hp
            have hp1 := Finset.mem_filter.mp hp
            have hp2 := Finset.mem_product.mp hp1.1
            refine ⟨((a₁, p.1), p.2), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_product.mpr ⟨ha₁, hp2.1⟩, hp2.2⟩,
                by calc a₁ + p.1 - p.2 = a₁ + (p.1 - p.2) := by ring
                  _ = a₁ + (g - a₁) := by rw [hp1.2]
                  _ = g := by ring⟩, rfl⟩, rfl⟩
        rw [hFeq]
        by_cases h0 : g - a₁ = 0
        · have hcardF : F.card = D.card := by
            refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
            · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
            · intro p₁ hp₁ p₂ hp₂ heq
              have h1 : p₁.1 = p₁.2 := sub_eq_zero.mp ((Finset.mem_filter.mp hp₁).2.trans h0)
              have h2 : p₂.1 = p₂.2 := sub_eq_zero.mp ((Finset.mem_filter.mp hp₂).2.trans h0)
              exact Prod.ext heq (by rw [← h1, heq, h2])
            · intro d hd
              exact ⟨(d, d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd, hd⟩,
                by rw [sub_self, h0]⟩, rfl⟩
          rw [hcardF, hcard]; omega
        · obtain ⟨p, hp, hpu⟩ := hD (g - a₁) h0
          have hF_sing : F = {p} := by
            ext q
            simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => hpu q ⟨h1, h2, h3⟩, fun h => h ▸ ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩⟩
          rw [hF_sing, Finset.card_singleton]
    omega
  have hsum_c : ∑ g : ZMod v, c g = v + m := by
    have h := Finset.card_eq_sum_card_fiberwise (s := D ×ˢ D) (t := Finset.univ)
      (f := fun p : ZMod v × ZMod v => 2 * p.1 - p.2) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_product, hcard] at h
    have heq : (m + 1) * (m + 1) = v + m := by rw [hv]; ring
    exact h.symm.trans heq
  have hsum_c_sq : ∑ g : ZMod v, c g ^ 2 = v + m ^ 2 + 2 * m := by
    let Q : Finset ((ZMod v × ZMod v) × (ZMod v × ZMod v)) :=
      ((D ×ˢ D) ×ˢ (D ×ˢ D)).filter fun q => 2 * q.1.1 - q.1.2 = 2 * q.2.1 - q.2.2
    have hQ1 : Q.card = ∑ g : ZMod v, c g ^ 2 := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := Q) (t := Finset.univ)
        (f := fun q : (ZMod v × ZMod v) × (ZMod v × ZMod v) => 2 * q.1.1 - q.1.2)
        (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hset : (Q.filter fun q => 2 * q.1.1 - q.1.2 = g) =
          ((D ×ˢ D).filter fun p => 2 * p.1 - p.2 = g) ×ˢ
          ((D ×ˢ D).filter fun p => 2 * p.1 - p.2 = g) := by
        ext ⟨p₁, p₂⟩
        simp only [Q, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hg⟩; exact ⟨⟨h1, hg⟩, ⟨h2, heq.symm.trans hg⟩⟩
        · rintro ⟨⟨h1, hg1⟩, ⟨h2, hg2⟩⟩; exact ⟨⟨⟨h1, h2⟩, hg1.trans hg2.symm⟩, hg1⟩
      rw [hset, Finset.card_product, pow_two]
    let Qdiag := Q.filter fun q => q.1.1 = q.2.1
    let Qoff := Q.filter fun q => q.1.1 ≠ q.2.1
    have hQ_split : Q.card = Qdiag.card + Qoff.card := by
      have hd : Disjoint Qdiag Qoff := by
        rw [Finset.disjoint_left]; intro q h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu : Qdiag ∪ Qoff = Q := by
        ext q; simp only [Qdiag, Qoff, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hQd_card : Qdiag.card = (m + 1) ^ 2 := by
      have hbij : Qdiag.card = (D ×ˢ D).card := by
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq; exact (Finset.mem_product.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hq).1).1).1
        · intro q₁ hq₁ q₂ hq₂ heq
          have ha1 : q₁.1.1 = q₁.2.1 := (Finset.mem_filter.mp hq₁).2
          have ha2 : q₂.1.1 = q₂.2.1 := (Finset.mem_filter.mp hq₂).2
          have hb1 : q₁.1.2 = q₁.2.2 := by
            have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
            rw [ha1] at h; exact sub_right_inj.mp h
          have hb2 : q₂.1.2 = q₂.2.2 := by
            have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
            rw [ha2] at h; exact sub_right_inj.mp h
          exact Prod.ext heq (Prod.ext (by rw [← ha1, heq, ha2]) (by rw [← hb1, heq, hb2]))
        · intro p hp
          exact ⟨(p, p), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, rfl⟩, rfl⟩, rfl⟩
      rw [hbij, Finset.card_product, hcard, pow_two]
    have hQo_card : Qoff.card = (m + 1) * m := by
      have hbij : Qoff.card = D.offDiag.card := by
        refine Finset.card_bij (fun q _ => (q.1.1, q.2.1)) ?_ ?_ ?_
        · intro q hq
          have hq1 := Finset.mem_filter.mp hq
          have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hq1.1).1
          exact Finset.mem_offDiag.mpr
            ⟨(Finset.mem_product.mp hmem.1).1, (Finset.mem_product.mp hmem.2).1, hq1.2⟩
        · intro q₁ hq₁ q₂ hq₂ heq
          have ha1 : q₁.1.1 = q₂.1.1 := (Prod.mk.inj heq).1
          have ha2 : q₁.2.1 = q₂.2.1 := (Prod.mk.inj heq).2
          have hne : q₁.1.1 ≠ q₁.2.1 := (Finset.mem_filter.mp hq₁).2
          have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1
          have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1
          have hb1_eq : q₁.1.2 - q₁.2.2 = 2 * (q₁.1.1 - q₁.2.1) := by
            calc q₁.1.2 - q₁.2.2
                = (2 * q₁.1.1 - 2 * q₁.2.1) - ((2 * q₁.1.1 - q₁.1.2) - (2 * q₁.2.1 - q₁.2.2)) := by
                    ring
              _ = 2 * (q₁.1.1 - q₁.2.1) := by rw [h1.2, sub_self, sub_zero]; ring
          have hb2_eq : q₂.1.2 - q₂.2.2 = 2 * (q₁.1.1 - q₁.2.1) := by
            rw [ha1, ha2]
            calc q₂.1.2 - q₂.2.2
                = (2 * q₂.1.1 - 2 * q₂.2.1) - ((2 * q₂.1.1 - q₂.1.2) - (2 * q₂.2.1 - q₂.2.2)) := by
                    ring
              _ = 2 * (q₂.1.1 - q₂.2.1) := by rw [h2.2, sub_self, sub_zero]; ring
          have h2ne : q₁.1.2 - q₁.2.2 ≠ 0 := by
            rw [hb1_eq]; intro h0
            have : q₁.1.1 - q₁.2.1 = 0 := hmul2_inj (by dsimp only; rwa [mul_zero])
            exact hne (sub_eq_zero.mp this)
          obtain ⟨hb1, hb2⟩ := hD.uniq
            (Finset.mem_product.mp (Finset.mem_product.mp h1.1).1).2
            (Finset.mem_product.mp (Finset.mem_product.mp h1.1).2).2
            (Finset.mem_product.mp (Finset.mem_product.mp h2.1).1).2
            (Finset.mem_product.mp (Finset.mem_product.mp h2.1).2).2
            h2ne (hb1_eq.trans hb2_eq.symm)
          exact Prod.ext (Prod.ext ha1 hb1) (Prod.ext ha2 hb2)
        · intro p hp
          rw [Finset.mem_offDiag] at hp
          have h2ne : 2 * (p.1 - p.2) ≠ 0 := fun h0 =>
            hp.2.2 (sub_eq_zero.mp (hmul2_inj (by dsimp only; rwa [mul_zero])))
          obtain ⟨b, ⟨hb1, hb2, hsub⟩, _⟩ := hD (2 * (p.1 - p.2)) h2ne
          refine ⟨((p.1, b.1), (p.2, b.2)), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨hp.1, hb1⟩, Finset.mem_product.mpr ⟨hp.2.1, hb2⟩⟩, ?_⟩,
              hp.2.2⟩, rfl⟩
          exact sub_eq_zero.mp (by
            calc (2 * p.1 - b.1) - (2 * p.2 - b.2) = 2 * (p.1 - p.2) - (b.1 - b.2) := by ring
              _ = 0 := by rw [hsub, sub_self])
      rw [hbij, Finset.offDiag_card, hcard,
        show (m + 1) * (m + 1) = (m + 1) * m + (m + 1) by ring, Nat.add_sub_cancel]
    rw [← hQ1, hQ_split, hQd_card, hQo_card, hv]; ring
  let a : ZMod v → ℕ := fun g => c g - 1
  have hc_eq : ∀ g : ZMod v, c g = a g + 1 := fun g => by dsimp only [a]; have := hc_pos g; omega
  have hsum_a : ∑ g : ZMod v, a g = m := by
    have h : ∑ g : ZMod v, c g = ∑ g : ZMod v, a g + v := by
      calc ∑ g : ZMod v, c g = ∑ g : ZMod v, (a g + 1) :=
            Finset.sum_congr rfl fun g _ => hc_eq g
        _ = ∑ g : ZMod v, a g + ∑ _g : ZMod v, 1 := Finset.sum_add_distrib
        _ = ∑ g : ZMod v, a g + v := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
    omega
  have hsum_a_sq : ∑ g : ZMod v, a g ^ 2 = m ^ 2 := by
    have h : ∑ g : ZMod v, c g ^ 2 = ∑ g : ZMod v, a g ^ 2 + 2 * ∑ g : ZMod v, a g + v := by
      calc ∑ g : ZMod v, c g ^ 2 = ∑ g : ZMod v, (a g ^ 2 + 2 * a g + 1) :=
            Finset.sum_congr rfl fun g _ => by rw [hc_eq g]; ring
        _ = (∑ g : ZMod v, a g ^ 2 + ∑ g : ZMod v, 2 * a g) + ∑ _g : ZMod v, 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = ∑ g : ZMod v, a g ^ 2 + 2 * ∑ g : ZMod v, a g + v := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
              mul_one]
    omega
  have hex_pos : ∃ g₀ : ZMod v, 1 ≤ a g₀ := by
    by_contra h0
    push Not at h0
    have hzero : ∑ g : ZMod v, a g = 0 :=
      Finset.sum_eq_zero fun g _ => by have := h0 g; omega
    omega
  obtain ⟨g₀, hg₀⟩ := hex_pos
  let R : ℕ := ∑ g ∈ (Finset.univ : Finset (ZMod v)).erase g₀, a g
  have hm_eq : a g₀ + R = m := by
    have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ g₀)
    omega
  have hR_sq : ∑ g ∈ (Finset.univ : Finset (ZMod v)).erase g₀, a g ^ 2 ≤ R ^ 2 :=
    erdos707_sum_sq_le_sq_sum _ a
  have hsplit_sq := Finset.add_sum_erase Finset.univ (fun g => a g ^ 2) (Finset.mem_univ g₀)
  have hR_zero : R = 0 := by
    have hexp : m ^ 2 = a g₀ ^ 2 + 2 * a g₀ * R + R ^ 2 := by rw [← hm_eq]; ring
    have hprod : 2 * a g₀ * R = 0 := by omega
    nlinarith
  have hcg₀ : c g₀ = D.card := by have := hc_eq g₀; omega
  let S := (D ×ˢ D).filter fun p => 2 * p.1 - p.2 = g₀
  have hS_inj : Set.InjOn Prod.fst (S : Set (ZMod v × ZMod v)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : 2 * p₁.1 - p₁.2 = g₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    have h2 : 2 * p₂.1 - p₂.2 = g₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    exact Prod.ext heq (sub_right_inj.mp (by rw [← heq] at h2; exact h1.trans h2.symm))
  have hS_sub : S.image Prod.fst ⊆ D := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hS_eq : S.image Prod.fst = D :=
    Finset.eq_of_subset_of_card_le hS_sub
      (by rw [Finset.card_image_of_injOn hS_inj]; exact hcg₀.ge)
  refine ⟨g₀, fun x hx => ?_⟩
  rw [← hS_eq] at hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  have hp1 := Finset.mem_filter.mp hp
  have hbD : p.2 ∈ D := (Finset.mem_product.mp hp1.1).2
  rwa [show 2 * p.1 - g₀ = p.2 by rw [← hp1.2]; ring]

theorem erdos_707.variants.counterexample_hall (A : Set ℕ) (hA : A = {1, 3, 9, 10, 13}) :
   Finite A ∧ IsSidon A ∧
   ∀ (B : Set ℕ) (n : ℕ), 0 < n → A ⊆ B → ¬IsPerfectDifferenceSet B n := by
  subst hA
  refine ⟨(((Set.finite_singleton 13).insert 10 |>.insert 9 |>.insert 3).insert 1).to_subtype,
    ?_, ?_⟩
  · have hset : ({1, 3, 9, 10, 13} : Set ℕ) = { x : ℕ | x ∈ ([1, 3, 9, 10, 13] : List ℕ) } := by
      ext x; simp
    rw [hset]
    exact erdos707_isSidon_of_list_all [1, 3, 9, 10, 13] (by decide)
  · intro B n hn hAB hPDS
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨D, hD, hmemD, hinj⟩ := erdos707_pds_of_isPerfectDifferenceSet hPDS
    have h1B : 1 ∈ B := hAB (by simp)
    have h3B : 3 ∈ B := hAB (by simp)
    have h9B : 9 ∈ B := hAB (by simp)
    have h10B : 10 ∈ B := hAB (by simp)
    have h13B : 13 ∈ B := hAB (by simp)
    have h1D : (1 : ZMod n) ∈ D := by simpa only [Nat.cast_one] using hmemD 1 h1B
    have h3D : (3 : ZMod n) ∈ D := by simpa only [Nat.cast_ofNat] using hmemD 3 h3B
    have h9D : (9 : ZMod n) ∈ D := by simpa only [Nat.cast_ofNat] using hmemD 9 h9B
    have h10D : (10 : ZMod n) ∈ D := by simpa only [Nat.cast_ofNat] using hmemD 10 h10B
    have h13D : (13 : ZMod n) ∈ D := by simpa only [Nat.cast_ofNat] using hmemD 13 h13B
    have hD_ge5 : 5 ≤ D.card := by
      let S5 : Finset ℕ := {1, 3, 9, 10, 13}
      have hS5_sub : (S5 : Set ℕ) ⊆ B := by
        intro x hx; apply hAB; simpa [S5] using hx
      have himg_sub : S5.image (Nat.cast : ℕ → ZMod n) ⊆ D := by
        intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact hmemD a (hS5_sub ha)
      have hc : (S5.image (Nat.cast : ℕ → ZMod n)).card = 5 := by
        rw [Finset.card_image_of_injOn (hinj.mono hS5_sub)]; decide
      exact hc ▸ Finset.card_le_card himg_sub
    let m : ℕ := D.card - 1
    have hDcard : D.card = m + 1 := by omega
    have hn_eq : n = m ^ 2 + m + 1 := by
      have hc := hD.card_eq
      rw [hDcard, Nat.add_sub_cancel] at hc
      nlinarith
    have hn_ge21 : 21 ≤ n := by nlinarith [show 4 ≤ m by omega]
    have hn_odd : n % 2 = 1 := erdos707_v_odd hn_eq
    rcases Nat.mod_two_eq_zero_or_one m with hm_even | hm_odd
    · obtain ⟨g₀, hg₀⟩ := erdos707_two_multiplier_of_even hD hDcard hn_eq hm_even
      have h31_ne : (3 : ZMod n) - 1 ≠ 0 := fun h =>
        (by decide : (3 : ℕ) ≠ 1) (hinj h3B h1B (by simpa using sub_eq_zero.mp h))
      have hg1 : 2 * (10 : ZMod n) - g₀ = 3 :=
        (hD.uniq (hg₀ 10 h10D) (hg₀ 9 h9D) h3D h1D
          (by rwa [show (2 * (10 : ZMod n) - g₀) - (2 * 9 - g₀) = 3 - 1 by ring])
          (by ring)).1
      have h139_ne : (13 : ZMod n) - 9 ≠ 0 := fun h =>
        (by decide : (13 : ℕ) ≠ 9) (hinj h13B h9B (by simpa using sub_eq_zero.mp h))
      have hg2 : 2 * (3 : ZMod n) - g₀ = 13 :=
        (hD.uniq (hg₀ 3 h3D) (hg₀ 1 h1D) h13D h9D
          (by rwa [show (2 * (3 : ZMod n) - g₀) - (2 * 1 - g₀) = 13 - 9 by ring])
          (by ring)).1
      have h24 : ((24 : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_ofNat]
        calc (24 : ZMod n)
            = ((2 * (10 : ZMod n) - g₀) - 3) - ((2 * 3 - g₀) - 13) := by ring
          _ = 0 := by rw [hg1, hg2, sub_self, sub_self, sub_self]
      have hdvd : n ∣ 24 := (ZMod.natCast_eq_zero_iff 24 n).mp h24
      have hle24 : n ≤ 24 := Nat.le_of_dvd (by norm_num) hdvd
      obtain ⟨k, hk⟩ := hdvd
      have hk1 : k ≤ 1 := by nlinarith
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> omega
    · have hle2 := erdos707_baer_abs_le_two_of_odd hD hDcard hn_eq hm_odd (-17)
      let S3 : Finset ℕ := {9, 10, 13}
      have hS3_sub : (S3 : Set ℕ) ⊆ B := by
        intro x hx; apply hAB; simp only [S3, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp
      have himg_sub : S3.image (Nat.cast : ℕ → ZMod n) ⊆
          D.filter fun d => 2 * d + (-17) ∈ D := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        simp only [S3, Finset.mem_insert, Finset.mem_singleton] at ha
        refine Finset.mem_filter.mpr ⟨hmemD a (hS3_sub (by simp [S3, ha])), ?_⟩
        rcases ha with rfl | rfl | rfl
        · simpa only [show 2 * ((9 : ℕ) : ZMod n) + (-17) = 1 by push_cast; ring] using h1D
        · simpa only [show 2 * ((10 : ℕ) : ZMod n) + (-17) = 3 by push_cast; ring] using h3D
        · simpa only [show 2 * ((13 : ℕ) : ZMod n) + (-17) = 9 by push_cast; ring] using h9D
      have hc3 : (S3.image (Nat.cast : ℕ → ZMod n)).card = 3 := by
        rw [Finset.card_image_of_injOn (hinj.mono hS3_sub)]; decide
      have := Finset.card_le_card himg_sub
      omega

end OpenProofs.Erdos707
