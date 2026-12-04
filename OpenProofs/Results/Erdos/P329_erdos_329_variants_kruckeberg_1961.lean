import FormalConjectures.ErdosProblems.«329»
import OpenProofs.Results.Erdos.P30_erdos_30_variants_lindstrom

/-!
# `Erdos329.erdos_329.variants.kruckeberg_1961`

Upstream: `Erdos329.erdos_329.variants.kruckeberg_1961` (category research solved), `FormalConjectures/ErdosProblems/329.lean` line 75.
Proof idea: We construct an infinite Sidon set `A = ⋃ k, A_k` by stacking pruned Bose finite-field
Sidon blocks `C_k = S_k + B'_k` on rapidly growing primes `p_k`. For each prime `p_k`, Bose's
construction in `GaloisField p_k 2` yields a `p_k`-element Sidon subset `B_k ⊆ {1, …, p_k^2}`.
Removing the larger endpoint of every pair in `B_k` with difference at most `M_{k-1} = max A_{k-1}`
deletes at most `M_{k-1}` elements (by injectivity of positive differences in a Sidon set), leaving
`B'_k` of size at least `p_k - M_{k-1}`. Translating `B'_k` by `S_k = p_k^2 + M_{k-1}` separates
the sum ranges of `0`, `1`, and `2` elements from `C_k` and rules out mixed collisions via the
difference gap, so `A_k = A_{k-1} ∪ C_k` remains Sidon. At `N_k = 2 p_k^2 + M_{k-1}`, we get
`|A ∩ [1, N_k]| / √N_k ≥ (p_k - M_{k-1}) / √(2 p_k^2 + M_{k-1}) → 1 / √2`, giving
`sidonUpperDensity A ≥ 1 / √2`. Conversely, for every `N ∈ (S_k, S_{k+1}]`, writing
`t = min (N - S_k) (p_k^2)` gives `2 t ≤ N`, and applying the verified Lindström bound to the
shifted Sidon subset `B'_k ∩ [1, t]` yields
`|A ∩ [1, N]| / √N ≤ 1 / √2 + |A_{k-1}| / p_k + 2 / √p_k → 1 / √2`, hence
`sidonUpperDensity A = 1 / √2`.
-/

open Function Set Filter
open Erdos329

namespace OpenProofs.Erdos329

private lemma e329Kruck_bose_set (p : ℕ) (hp : p.Prime) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (p ^ 2) ∧ B.card = p ∧ IsSidon (B : Set ℕ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p 2
  let : Fintype K := Fintype.ofFinite K
  have hcardK_nat : Nat.card K = p ^ 2 := GaloisField.card p 2 (by norm_num)
  have hcardK : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardK_nat
  have hcardUnits : Fintype.card Kˣ = p ^ 2 - 1 := by
    rw [Fintype.card_units, hcardK]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardUnits]
  have hp2 : 2 ≤ p := hp.two_le
  have hord_pos : 0 < orderOf g := by
    rw [hord]
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  have hg_not_base : ∀ c : ZMod p, (g : K) ≠ algebraMap (ZMod p) K c := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact g.ne_zero hc
    have hpowc : c ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc0
    have hpowg : g ^ (p - 1) = 1 := by
      apply Units.ext
      push_cast
      rw [hc, ← map_pow, hpowc, map_one]
    have hdvd : orderOf g ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpowg
    have hle : orderOf g ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    rw [hord] at hle
    have hsq_gt : p < p ^ 2 := by nlinarith
    omega
  have hadd_ne : ∀ c : ZMod p, (g : K) + algebraMap (ZMod p) K c ≠ 0 := by
    intro c h0
    apply hg_not_base (-c)
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left h0
  have hex_exp : ∀ c : ZMod p, ∃ m : ℕ, m < p ^ 2 - 1 ∧
      (g : K) ^ m = (g : K) + algebraMap (ZMod p) K c := by
    intro c
    let u : Kˣ := Units.mk0 ((g : K) + algebraMap (ZMod p) K c) (hadd_ne c)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hord_int : (0 : ℤ) < (orderOf g : ℤ) := by exact_mod_cast hord_pos
    let r : ℤ := k % (orderOf g : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k hord_int.ne'
    have hrlt : r < (orderOf g : ℤ) := Int.emod_lt_of_pos k hord_int
    refine ⟨r.toNat, ?_, ?_⟩
    · rw [← hord]
      omega
    · have hk_eq : k = (orderOf g : ℤ) * (k / (orderOf g : ℤ)) + r :=
        (Int.mul_ediv_add_emod k (orderOf g : ℤ)).symm
      have hu_eq : g ^ r.toNat = u := by
        have h1 : g ^ k = g ^ r := by
          rw [hk_eq, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
        have h2 : g ^ (r.toNat : ℤ) = g ^ r := by rw [Int.toNat_of_nonneg hr0]
        rw [← zpow_natCast, h2, ← h1, hk]
      have hval := congrArg Units.val hu_eq
      simpa [u] using hval
  choose e he_lt he_pow using hex_exp
  let f : ZMod p → ℕ := fun c => e c + 1
  have hf_inj : Function.Injective f := by
    intro a b hab
    have heab : e a = e b := by
      dsimp only [f] at hab
      omega
    have hK : (g : K) + algebraMap (ZMod p) K a = (g : K) + algebraMap (ZMod p) K b := by
      rw [← he_pow a, ← he_pow b, heab]
    have hmap : algebraMap (ZMod p) K a = algebraMap (ZMod p) K b := add_left_cancel hK
    exact (algebraMap (ZMod p) K).injective hmap
  let B : Finset ℕ := Finset.univ.image f
  have hB_sub : B ⊆ Finset.Icc 1 (p ^ 2) := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
    have hlt := he_lt c
    simp only [Finset.mem_Icc, f]
    omega
  have hB_card : B.card = p := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card]
  have hB_sidon : IsSidon (B : Set ℕ) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    simp only [B, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a, rfl⟩ := hi₁
    obtain ⟨c, rfl⟩ := hj₁
    obtain ⟨b, rfl⟩ := hi₂
    obtain ⟨d, rfl⟩ := hj₂
    have he_eq : e a + e b = e c + e d := by
      dsimp only [f] at hsum
      omega
    have hmulK : ((g : K) + algebraMap (ZMod p) K a) * ((g : K) + algebraMap (ZMod p) K b) =
        ((g : K) + algebraMap (ZMod p) K c) * ((g : K) + algebraMap (ZMod p) K d) := by
      rw [← he_pow a, ← he_pow b, ← he_pow c, ← he_pow d, ← pow_add, ← pow_add, he_eq]
    have hlin : algebraMap (ZMod p) K (a + b - (c + d)) * (g : K) +
        algebraMap (ZMod p) K (a * b - c * d) = 0 := by
      simp only [map_sub, map_add, map_mul]
      linear_combination hmulK
    have hsum_eq : a + b = c + d := by
      by_contra hne
      have hsub_ne : a + b - (c + d) ≠ 0 := sub_ne_zero.mpr hne
      have hmap_ne : algebraMap (ZMod p) K (a + b - (c + d)) ≠ 0 :=
        (map_ne_zero (algebraMap (ZMod p) K)).mpr hsub_ne
      apply hg_not_base (-(a * b - c * d) / (a + b - (c + d)))
      rw [map_div₀, map_neg]
      apply mul_left_cancel₀ hmap_ne
      rw [mul_div_cancel₀ _ hmap_ne]
      exact eq_neg_of_add_eq_zero_left hlin
    have hprod_eq : a * b = c * d := by
      rw [hsum_eq, sub_self, map_zero, zero_mul, zero_add] at hlin
      exact sub_eq_zero.mp ((algebraMap (ZMod p) K).injective (by simpa using hlin))
    have hpoly : (a - c) * (a - d) = 0 := by
      linear_combination a * hsum_eq - hprod_eq
    rcases mul_eq_zero.mp hpoly with hac | had
    · have ha : a = c := sub_eq_zero.mp hac
      have hb : b = d := by
        rw [ha] at hsum_eq
        exact add_left_cancel hsum_eq
      exact Or.inl ⟨congrArg f ha, congrArg f hb⟩
    · have ha : a = d := sub_eq_zero.mp had
      have hb : b = c := by
        rw [ha] at hsum_eq
        rw [add_comm c d] at hsum_eq
        exact add_left_cancel hsum_eq
      exact Or.inr ⟨congrArg f ha, congrArg f hb⟩
  exact ⟨B, hB_sub, hB_card, hB_sidon⟩

private lemma e329Kruck_prune (B : Finset ℕ) (hB : IsSidon (B : Set ℕ)) (M : ℕ) :
    ∃ B' : Finset ℕ, B' ⊆ B ∧ B.card ≤ B'.card + M ∧
      ∀ x ∈ B', ∀ y ∈ B', x < y → M < y - x := by
  classical
  let B' : Finset ℕ := B.filter (fun b => ∀ b' ∈ B, b' < b → M < b - b')
  have hsub : B' ⊆ B := Finset.filter_subset _ _
  have hgap : ∀ x ∈ B', ∀ y ∈ B', x < y → M < y - x := by
    intro x hx y hy hxy
    have hy' := (Finset.mem_filter.mp hy).2
    exact hy' x (hsub hx) hxy
  have hbad_card : (B \ B').card ≤ M := by
    have hex : ∀ b : ℕ, b ∈ B \ B' → ∃ b' ∈ B, b' < b ∧ b - b' ≤ M := by
      intro b hb
      rw [Finset.mem_sdiff] at hb
      have hnot : ¬ ∀ b' ∈ B, b' < b → M < b - b' := by
        intro hall
        exact hb.2 (Finset.mem_filter.mpr ⟨hb.1, hall⟩)
      push Not at hnot
      exact hnot
    let wit : ℕ → ℕ := fun b =>
      if h : b ∈ B \ B' then Classical.choose (hex b h) else 0
    have hwit_spec : ∀ b (h : b ∈ B \ B'),
        wit b ∈ B ∧ wit b < b ∧ b - wit b ≤ M := by
      intro b h
      simp only [wit, dif_pos h]
      exact Classical.choose_spec (hex b h)
    let diff : ℕ → ℕ := fun b => b - wit b
    have hdiff_mem : (B \ B').image diff ⊆ Finset.Icc 1 M := by
      intro d hd
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨_, hlt, hle⟩ := hwit_spec b hb
      simp only [Finset.mem_Icc, diff]
      omega
    have hdiff_inj : Set.InjOn diff ((B \ B' : Finset ℕ) : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ hEq
      have hb₁' : b₁ ∈ B \ B' := Finset.mem_coe.mp hb₁
      have hb₂' : b₂ ∈ B \ B' := Finset.mem_coe.mp hb₂
      obtain ⟨hw₁, hlt₁, _⟩ := hwit_spec b₁ hb₁'
      obtain ⟨hw₂, hlt₂, _⟩ := hwit_spec b₂ hb₂'
      have hB₁ : b₁ ∈ B := (Finset.mem_sdiff.mp hb₁').1
      have hB₂ : b₂ ∈ B := (Finset.mem_sdiff.mp hb₂').1
      have hsum : b₁ + wit b₂ = b₂ + wit b₁ := by
        dsimp only [diff] at hEq
        omega
      rcases hB b₁ hB₁ b₂ hB₂ (wit b₂) hw₂ (wit b₁) hw₁ hsum with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · omega
    calc
      (B \ B').card = ((B \ B').image diff).card :=
        (Finset.card_image_of_injOn hdiff_inj).symm
      _ ≤ (Finset.Icc 1 M).card := Finset.card_le_card hdiff_mem
      _ = M := by simp
  have hsplit : (B \ B').card + B'.card = B.card := Finset.card_sdiff_add_card_eq_card hsub
  exact ⟨B', hsub, by omega, hgap⟩

private lemma e329Kruck_step_sidon {A B' : Finset ℕ} {M p : ℕ}
    (hA : IsSidon (A : Set ℕ)) (hAle : ∀ a ∈ A, a ≤ M)
    (hB' : IsSidon (B' : Set ℕ)) (hB'sub : B' ⊆ Finset.Icc 1 (p ^ 2))
    (hB'gap : ∀ x ∈ B', ∀ y ∈ B', x < y → M < y - x)
    (hMp : M ≤ p ^ 2) :
    IsSidon (((A ∪ B'.image (· + (p ^ 2 + M))) : Finset ℕ) : Set ℕ) := by
  set S := p ^ 2 + M
  set C := B'.image (· + S)
  have hC_bounds : ∀ c ∈ C, S + 1 ≤ c ∧ c ≤ S + p ^ 2 := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    have hIcc := Finset.mem_Icc.mp (hB'sub hb)
    omega
  have hmixed : ∀ a₁ ∈ A, ∀ c₁ ∈ C, ∀ a₂ ∈ A, ∀ c₂ ∈ C,
      a₁ + c₁ = a₂ + c₂ → a₁ = a₂ ∧ c₁ = c₂ := by
    intro a₁ ha₁ c₁ hc₁ a₂ ha₂ c₂ hc₂ heq
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hc₂
    have ha₁le := hAle a₁ ha₁
    have ha₂le := hAle a₂ ha₂
    have hb_eq : b₁ = b₂ := by
      rcases lt_trichotomy b₁ b₂ with hlt | heqb | hgt
      · have := hB'gap b₁ hb₁ b₂ hb₂ hlt; omega
      · exact heqb
      · have := hB'gap b₂ hb₂ b₁ hb₁ hgt; omega
    subst hb_eq
    exact ⟨by omega, rfl⟩
  intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsum
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx₁ hy₁ hx₂ hy₂
  rcases hx₁ with hx₁A | hx₁C <;> rcases hx₂ with hx₂A | hx₂C <;>
    rcases hy₁ with hy₁A | hy₁C <;> rcases hy₂ with hy₂A | hy₂C
  · exact hA x₁ hx₁A y₁ hy₁A x₂ hx₂A y₂ hy₂A hsum
  · have := hAle x₁ hx₁A; have := hAle x₂ hx₂A; have := hAle y₁ hy₁A
    have := hC_bounds y₂ hy₂C; omega
  · have := hAle x₁ hx₁A; have := hAle x₂ hx₂A; have := hAle y₂ hy₂A
    have := hC_bounds y₁ hy₁C; omega
  · have := hAle x₁ hx₁A; have := hAle x₂ hx₂A
    have := hC_bounds y₁ hy₁C; have := hC_bounds y₂ hy₂C; omega
  · have := hAle x₁ hx₁A; have := hAle y₁ hy₁A; have := hAle y₂ hy₂A
    have := hC_bounds x₂ hx₂C; omega
  · exact Or.inl (hmixed x₁ hx₁A x₂ hx₂C y₁ hy₁A y₂ hy₂C hsum)
  · have h := hmixed x₁ hx₁A x₂ hx₂C y₂ hy₂A y₁ hy₁C (by omega)
    exact Or.inr ⟨h.1, h.2⟩
  · have := hAle x₁ hx₁A; have := hC_bounds x₂ hx₂C
    have := hC_bounds y₁ hy₁C; have := hC_bounds y₂ hy₂C; omega
  · have := hAle x₂ hx₂A; have := hAle y₁ hy₁A; have := hAle y₂ hy₂A
    have := hC_bounds x₁ hx₁C; omega
  · have h := hmixed x₂ hx₂A x₁ hx₁C y₁ hy₁A y₂ hy₂C (by omega)
    exact Or.inr ⟨h.2, h.1⟩
  · have h := hmixed x₂ hx₂A x₁ hx₁C y₂ hy₂A y₁ hy₁C (by omega)
    exact Or.inl ⟨h.2, h.1⟩
  · have := hAle x₂ hx₂A; have := hC_bounds x₁ hx₁C
    have := hC_bounds y₁ hy₁C; have := hC_bounds y₂ hy₂C; omega
  · have := hAle y₁ hy₁A; have := hAle y₂ hy₂A
    have := hC_bounds x₁ hx₁C; have := hC_bounds x₂ hx₂C; omega
  · have := hAle y₁ hy₁A; have := hC_bounds x₁ hx₁C
    have := hC_bounds x₂ hx₂C; have := hC_bounds y₂ hy₂C; omega
  · have := hAle y₂ hy₂A; have := hC_bounds x₁ hx₁C
    have := hC_bounds x₂ hx₂C; have := hC_bounds y₁ hy₁C; omega
  · obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hx₁C
    obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hx₂C
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hy₁C
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hy₂C
    rcases hB' b₁ hb₁ c₁ hc₁ b₂ hb₂ c₂ hc₂ (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private structure KruckBlock where
  A : Finset ℕ
  M : ℕ
  p : ℕ
  S : ℕ
  B' : Finset ℕ
  C : Finset ℕ
  hA_sidon : IsSidon (A : Set ℕ)
  hA_bounds : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M

private noncomputable def kruckStep (k : ℕ) (prev : KruckBlock) : KruckBlock :=
  let target := max (k + 2) ((k + 2) * (prev.M + prev.A.card + 1))
  let hexp := Nat.exists_infinite_primes target
  let p := Classical.choose hexp
  let hp_spec := Classical.choose_spec hexp
  let hp_ge : target ≤ p := hp_spec.1
  let hp_prime : p.Prime := hp_spec.2
  let hbose := e329Kruck_bose_set p hp_prime
  let B := Classical.choose hbose
  let hB_spec := Classical.choose_spec hbose
  let hprune := e329Kruck_prune B hB_spec.2.2 prev.M
  let B' := Classical.choose hprune
  let hB'_spec := Classical.choose_spec hprune
  let S := p ^ 2 + prev.M
  let C := B'.image (· + S)
  let M_new := 2 * p ^ 2 + prev.M
  { A := prev.A ∪ C
    M := M_new
    p := p
    S := S
    B' := B'
    C := C
    hA_sidon := by
      have hB'_sidon : IsSidon (B' : Set ℕ) := by
        intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsum
        exact hB_spec.2.2 x₁ (hB'_spec.1 hx₁) y₁ (hB'_spec.1 hy₁)
          x₂ (hB'_spec.1 hx₂) y₂ (hB'_spec.1 hy₂) hsum
      have hMp : prev.M ≤ p ^ 2 := by
        have h1 : (k + 2) * (prev.M + prev.A.card + 1) ≤ p := le_trans (le_max_right _ _) hp_ge
        have h2 : prev.M ≤ p := by nlinarith
        nlinarith [hp_prime.two_le]
      exact e329Kruck_step_sidon prev.hA_sidon (fun a ha => (prev.hA_bounds a ha).2)
        hB'_sidon (hB'_spec.1.trans hB_spec.1) hB'_spec.2.2 hMp
    hA_bounds := by
      intro a ha
      rcases Finset.mem_union.mp ha with haA | haC
      · have h := prev.hA_bounds a haA
        exact ⟨h.1, by dsimp only [M_new]; omega⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp haC
        have hIcc := Finset.mem_Icc.mp (hB_spec.1 (hB'_spec.1 hb))
        dsimp only [S, M_new]
        omega }

private noncomputable def kruckSeq : ℕ → KruckBlock
  | 0 =>
    { A := ∅
      M := 0
      p := 2
      S := 0
      B' := ∅
      C := ∅
      hA_sidon := by intro x hx; exact False.elim (Finset.notMem_empty x hx)
      hA_bounds := by intro a ha; exact False.elim (Finset.notMem_empty a ha) }
  | k + 1 => kruckStep k (kruckSeq k)

private lemma kruckSeq_step_props (k : ℕ) :
    let prev := kruckSeq k
    let cur := kruckSeq (k + 1)
    cur.p.Prime ∧
    max (k + 2) ((k + 2) * (prev.M + prev.A.card + 1)) ≤ cur.p ∧
    cur.S = cur.p ^ 2 + prev.M ∧
    cur.M = 2 * cur.p ^ 2 + prev.M ∧
    cur.A = prev.A ∪ cur.C ∧
    cur.B' ⊆ Finset.Icc 1 (cur.p ^ 2) ∧
    IsSidon (cur.B' : Set ℕ) ∧
    cur.C = cur.B'.image (· + cur.S) ∧
    cur.p ≤ cur.B'.card + prev.M := by
  dsimp only [kruckSeq, kruckStep]
  set prev := kruckSeq k
  set target := max (k + 2) ((k + 2) * (prev.M + prev.A.card + 1))
  have hp_spec := Classical.choose_spec (Nat.exists_infinite_primes target)
  set p := Classical.choose (Nat.exists_infinite_primes target)
  have hB_spec := Classical.choose_spec (e329Kruck_bose_set p hp_spec.2)
  set B := Classical.choose (e329Kruck_bose_set p hp_spec.2)
  have hB'_spec := Classical.choose_spec (e329Kruck_prune B hB_spec.2.2 prev.M)
  refine ⟨hp_spec.2, hp_spec.1, rfl, rfl, rfl, hB'_spec.1.trans hB_spec.1, ?_, rfl, ?_⟩
  · intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsum
    exact hB_spec.2.2 x₁ (hB'_spec.1 hx₁) y₁ (hB'_spec.1 hy₁)
      x₂ (hB'_spec.1 hx₂) y₂ (hB'_spec.1 hy₂) hsum
  · exact hB_spec.2.1.symm.le.trans hB'_spec.2.1

private lemma kruckSeq_A_mono {i j : ℕ} (hij : i ≤ j) :
    (kruckSeq i).A ⊆ (kruckSeq j).A := by
  induction j, hij using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ k _ ih =>
    have hA := (kruckSeq_step_props k).2.2.2.2.1
    rw [hA]
    exact ih.trans Finset.subset_union_left

private lemma kruckSeq_M_lt_S (k : ℕ) : (kruckSeq k).M < (kruckSeq (k + 1)).S := by
  have hp := kruckSeq_step_props k
  have hp2 : 2 ≤ (kruckSeq (k + 1)).p := hp.1.two_le
  have hS := hp.2.2.1
  nlinarith

private lemma kruckSeq_S_lt_M (k : ℕ) : (kruckSeq (k + 1)).S < (kruckSeq (k + 1)).M := by
  have hp := kruckSeq_step_props k
  have hp2 : 2 ≤ (kruckSeq (k + 1)).p := hp.1.two_le
  have hS := hp.2.2.1
  have hM := hp.2.2.2.1
  nlinarith

private lemma kruckSeq_S_strictMono : StrictMono (fun k => (kruckSeq (k + 1)).S) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  exact lt_trans (kruckSeq_S_lt_M k) (kruckSeq_M_lt_S (k + 1))

private lemma kruckSeq_C_gt_S (k : ℕ) {c : ℕ} (hc : c ∈ (kruckSeq (k + 1)).C) :
    (kruckSeq (k + 1)).S < c := by
  have hp := kruckSeq_step_props k
  rw [hp.2.2.2.2.2.2.2.1] at hc
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
  have h1 := (Finset.mem_Icc.mp (hp.2.2.2.2.2.1 hb)).1
  omega

private lemma kruckSeq_cut (k : ℕ) {N : ℕ} (hN : N ≤ (kruckSeq (k + 1)).S) :
    ∀ j : ℕ, k ≤ j → ∀ x ∈ (kruckSeq j).A, x ≤ N → x ∈ (kruckSeq k).A := by
  intro j hkj
  induction j, hkj using Nat.le_induction with
  | base => intro x hx _; exact hx
  | succ m hm ih =>
    intro x hx hxN
    have hA := (kruckSeq_step_props m).2.2.2.2.1
    rw [hA] at hx
    rcases Finset.mem_union.mp hx with hxA | hxC
    · exact ih x hxA hxN
    · exfalso
      have hgt : (kruckSeq (m + 1)).S < x := kruckSeq_C_gt_S m hxC
      have hSle : (kruckSeq (k + 1)).S ≤ (kruckSeq (m + 1)).S :=
        kruckSeq_S_strictMono.monotone hm
      omega

private noncomputable def kruckSet : Set ℕ := ⋃ k : ℕ, ((kruckSeq k).A : Set ℕ)

private lemma kruckSet_isSidon : IsSidon kruckSet := by
  intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsum
  simp only [kruckSet, Set.mem_iUnion, Finset.mem_coe] at hx₁ hy₁ hx₂ hy₂
  obtain ⟨k₁, hk₁⟩ := hx₁
  obtain ⟨l₁, hl₁⟩ := hy₁
  obtain ⟨k₂, hk₂⟩ := hx₂
  obtain ⟨l₂, hl₂⟩ := hy₂
  let K := max (max k₁ l₁) (max k₂ l₂)
  exact (kruckSeq K).hA_sidon
    x₁ (kruckSeq_A_mono (le_trans (le_max_left _ _) (le_max_left _ _)) hk₁)
    y₁ (kruckSeq_A_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hl₁)
    x₂ (kruckSeq_A_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hk₂)
    y₂ (kruckSeq_A_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hl₂)
    hsum

private lemma kruckSet_inter_eq (k : ℕ) {N : ℕ} (hN : N ≤ (kruckSeq (k + 1)).S) :
    kruckSet ∩ Set.Icc 1 N = (((kruckSeq k).A.filter (· ≤ N) : Finset ℕ) : Set ℕ) := by
  ext x
  simp only [kruckSet, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe, Set.mem_Icc,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨j, hj⟩, hx1, hxN⟩
    refine ⟨?_, hxN⟩
    rcases le_total j k with hjk | hkj
    · exact kruckSeq_A_mono hjk hj
    · exact kruckSeq_cut k hN j hkj x hj hxN
  · rintro ⟨hx, hxN⟩
    exact ⟨⟨k, hx⟩, ((kruckSeq k).hA_bounds x hx).1, hxN⟩

private lemma kruckSet_ncard_at_M (k : ℕ) :
    (kruckSeq (k + 1)).p - (kruckSeq k).M ≤
      (kruckSet ∩ Set.Icc 1 (kruckSeq (k + 1)).M).ncard := by
  have hle : (kruckSeq (k + 1)).M ≤ (kruckSeq (k + 2)).S := (kruckSeq_M_lt_S (k + 1)).le
  rw [kruckSet_inter_eq (k + 1) hle, Set.ncard_coe_finset]
  have hfilt : (kruckSeq (k + 1)).A.filter (· ≤ (kruckSeq (k + 1)).M) = (kruckSeq (k + 1)).A := by
    apply Finset.filter_true_of_mem
    intro a ha
    exact ((kruckSeq (k + 1)).hA_bounds a ha).2
  rw [hfilt]
  have hp := kruckSeq_step_props k
  have hCsub : (kruckSeq (k + 1)).C ⊆ (kruckSeq (k + 1)).A := by
    rw [hp.2.2.2.2.1]
    exact Finset.subset_union_right
  have hCcard : (kruckSeq (k + 1)).C.card = (kruckSeq (k + 1)).B'.card := by
    rw [hp.2.2.2.2.2.2.2.1]
    exact Finset.card_image_of_injective _ (fun a b h => by omega)
  have hcard_ge := hp.2.2.2.2.2.2.2.2
  have hAle := Finset.card_le_card hCsub
  omega

private lemma e329Kruck_lower_alg {ε : ℝ} (hε : 0 < ε) {K k p Mprev N cnt : ℕ}
    (hK : 2 / ε < (K : ℝ)) (hkK : K ≤ k) (hp1 : 1 ≤ p)
    (hpM : (k + 2) * Mprev ≤ p) (hN : N = 2 * p ^ 2 + Mprev) (hcnt : p - Mprev ≤ cnt) :
    1 / Real.sqrt 2 - ε ≤ (cnt : ℝ) / (N : ℝ).sqrt := by
  have hMprev_le_p : Mprev ≤ p := by nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have h1_le_p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hN_pos_nat : 0 < N := by
    have : 0 < p ^ 2 := pow_pos hp1 2
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtN_pos : (0 : ℝ) < (N : ℝ).sqrt := Real.sqrt_pos.mpr hN_pos
  have hk2_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
  have hMprevR : (k + 2 : ℝ) * (Mprev : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpM
  have hM_le_div : (Mprev : ℝ) ≤ (p : ℝ) / (k + 2 : ℝ) := by
    rw [le_div_iff₀ hk2_pos]
    linarith
  have hsqrtN_le : (N : ℝ).sqrt ≤ Real.sqrt 2 * (p : ℝ) * (1 + 1 / (k + 2 : ℝ)) := by
    have hR_nonneg : 0 ≤ Real.sqrt 2 * (p : ℝ) * (1 + 1 / (k + 2 : ℝ)) := by positivity
    rw [Real.sqrt_le_left hR_nonneg]
    have hNcast : (N : ℝ) = 2 * (p : ℝ) ^ 2 + (Mprev : ℝ) := by exact_mod_cast hN
    rw [hNcast]
    have hsq : (Real.sqrt 2 * (p : ℝ) * (1 + 1 / (k + 2 : ℝ))) ^ 2 =
        2 * (p : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 / (k + 2 : ℝ) +
          2 * (p : ℝ) ^ 2 / (k + 2 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      field_simp [hk2_pos.ne']
      ring
    rw [hsq]
    have hterm1 : (p : ℝ) / (k + 2 : ℝ) ≤ 4 * (p : ℝ) ^ 2 / (k + 2 : ℝ) := by
      apply div_le_div_of_nonneg_right _ hk2_pos.le
      nlinarith
    have hterm2 : 0 ≤ 2 * (p : ℝ) ^ 2 / (k + 2 : ℝ) ^ 2 := by positivity
    linarith
  have hnum_ge : (p : ℝ) * (1 - 1 / (k + 2 : ℝ)) ≤ (cnt : ℝ) := by
    have h1 : ((p - Mprev : ℕ) : ℝ) ≤ (cnt : ℝ) := by exact_mod_cast hcnt
    rw [Nat.cast_sub hMprev_le_p] at h1
    have h2 : (p : ℝ) * (1 - 1 / (k + 2 : ℝ)) = (p : ℝ) - (p : ℝ) / (k + 2 : ℝ) := by ring
    linarith
  have h1_sub_pos : 0 < 1 - 1 / (k + 2 : ℝ) := by
    have : 1 / (k + 2 : ℝ) < 1 := by
      rw [div_lt_one hk2_pos]
      linarith
    linarith
  have hratio : (1 - 1 / (k + 2 : ℝ)) / (Real.sqrt 2 * (1 + 1 / (k + 2 : ℝ))) ≤
      (cnt : ℝ) / (N : ℝ).sqrt := by
    calc
      (1 - 1 / (k + 2 : ℝ)) / (Real.sqrt 2 * (1 + 1 / (k + 2 : ℝ)))
          = ((p : ℝ) * (1 - 1 / (k + 2 : ℝ))) /
              (Real.sqrt 2 * (p : ℝ) * (1 + 1 / (k + 2 : ℝ))) := by
            field_simp [hp_pos.ne']
      _ ≤ (cnt : ℝ) / (N : ℝ).sqrt :=
            div_le_div₀ (by positivity) hnum_ge hsqrtN_pos hsqrtN_le
  have heps_bound : 1 / Real.sqrt 2 - ε ≤
      (1 - 1 / (k + 2 : ℝ)) / (Real.sqrt 2 * (1 + 1 / (k + 2 : ℝ))) := by
    have h1_add_pos : 0 < 1 + 1 / (k + 2 : ℝ) := by positivity
    have hdiff : 1 / Real.sqrt 2 -
        (1 - 1 / (k + 2 : ℝ)) / (Real.sqrt 2 * (1 + 1 / (k + 2 : ℝ))) =
        (2 / (k + 2 : ℝ)) / (Real.sqrt 2 * (1 + 1 / (k + 2 : ℝ))) := by
      field_simp [hsqrt2_pos.ne', h1_add_pos.ne', hk2_pos.ne']
      ring
    have hgt1 : 1 ≤ Real.sqrt 2 * (1 + 1 / (k + 2 : ℝ)) := by
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [div_nonneg zero_le_one hk2_pos.le]
    have hle1 : (2 / (k + 2 : ℝ)) / (Real.sqrt 2 * (1 + 1 / (k + 2 : ℝ))) ≤ 2 / (k + 2 : ℝ) :=
      div_le_self (by positivity) hgt1
    have hle2 : 2 / (k + 2 : ℝ) ≤ ε := by
      rw [div_le_iff₀ hk2_pos]
      have hK_le : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
      have h2e : 2 / ε < (k + 2 : ℝ) := by linarith
      have := (div_lt_iff₀ hε).mp h2e
      linarith
    linarith
  exact le_trans heps_bound hratio

private lemma kruckSet_density_lower_bound :
    1 / Real.sqrt 2 ≤ sidonUpperDensity kruckSet := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N => sqrtPartialDensity kruckSet N) := by
    refine ⟨3, Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
    classical
    let F : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ kruckSet)
    have hFset : (F : Set ℕ) = kruckSet ∩ Set.Icc 1 N := by
      ext x
      simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
        Set.mem_Icc]
      tauto
    have hFcard : (kruckSet ∩ Set.Icc 1 N).ncard = F.card := by
      rw [← hFset, Set.ncard_coe_finset]
    have hFSidon : IsSidon (F : Set ℕ) := by
      intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
      rw [hFset] at ha₁ ha₂ hb₁ hb₂
      exact kruckSet_isSidon a₁ ha₁.1 a₂ ha₂.1 b₁ hb₁.1 b₂ hb₂.1 heq
    have hFle : F.card ≤ Erdos30.h N := by
      unfold Erdos30.h Finset.maxSidonSubsetCard
      exact Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hFSidon⟩)
    have hlind := OpenProofs.Erdos30.erdos_30.variants.lindstrom N
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsqrt_pos : (0 : ℝ) < (N : ℝ).sqrt := Real.sqrt_pos.mpr hNpos
    have hsqrt_ge1 : (1 : ℝ) ≤ (N : ℝ).sqrt := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hN1
    have hrpow_le : (N : ℝ) ^ (4⁻¹ : ℝ) ≤ (N : ℝ).sqrt := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hFleR : (F.card : ℝ) ≤ (Erdos30.h N : ℝ) := by exact_mod_cast hFle
    change sqrtPartialDensity kruckSet N ≤ 3
    unfold sqrtPartialDensity
    rw [hFcard, div_le_iff₀ hsqrt_pos]
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hsub : 1 / Real.sqrt 2 - ε ≤ sidonUpperDensity kruckSet := by
    refine Filter.le_limsup_of_frequently_le ?_ hbdd
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    let k := max K N₀
    have hk_ge_N0 : N₀ ≤ k := le_max_right _ _
    have hk_ge_K : K ≤ k := le_max_left _ _
    have hp := kruckSeq_step_props k
    have hp_ge_k : k + 2 ≤ (kruckSeq (k + 1)).p := le_trans (le_max_left _ _) hp.2.1
    have hp_ge_M : (k + 2) * (kruckSeq k).M ≤ (kruckSeq (k + 1)).p := by
      have h1 := le_trans (le_max_right _ _) hp.2.1
      nlinarith
    have hM_eq : (kruckSeq (k + 1)).M = 2 * (kruckSeq (k + 1)).p ^ 2 + (kruckSeq k).M :=
      hp.2.2.2.1
    have hN_ge : N₀ ≤ (kruckSeq (k + 1)).M := by
      have hp2 : 2 ≤ (kruckSeq (k + 1)).p := hp.1.two_le
      have : (kruckSeq (k + 1)).p ≤ (kruckSeq (k + 1)).M := by rw [hM_eq]; nlinarith
      omega
    refine ⟨(kruckSeq (k + 1)).M, hN_ge, ?_⟩
    unfold sqrtPartialDensity
    exact e329Kruck_lower_alg hε hK hk_ge_K hp.1.one_le hp_ge_M hM_eq (kruckSet_ncard_at_M k)
  linarith

private lemma e329Kruck_upper_alg {ε : ℝ} (hε : 0 < ε) {K k p Aprev t N cnt : ℕ}
    (hK1 : 3 / ε < (K : ℝ)) (hK2 : (6 / ε) ^ 2 < (K : ℝ))
    (hkK : K ≤ k) (hp1 : 1 ≤ p) (hpk : k + 2 ≤ p)
    (hpA : (k + 2) * Aprev ≤ p) (hNp2 : p ^ 2 < N) (h2t : 2 * t ≤ N)
    (hcnt : cnt ≤ Aprev + Erdos30.h t) :
    (cnt : ℝ) / (N : ℝ).sqrt ≤ 1 / Real.sqrt 2 + ε := by
  have hlind := OpenProofs.Erdos30.erdos_30.variants.lindstrom t
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hN_pos_nat : 0 < N := by
    have : 0 < p ^ 2 := pow_pos hp1 2
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hsqrtN_pos : (0 : ℝ) < (N : ℝ).sqrt := Real.sqrt_pos.mpr hN_pos
  have hp_le_sqrtN : (p : ℝ) ≤ (N : ℝ).sqrt := by
    rw [Real.le_sqrt hp_pos.le hN_pos.le]
    exact_mod_cast hNp2.le
  have ht_le_N2 : (t : ℝ) ≤ (N : ℝ) / 2 := by
    have h2tR : 2 * (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2t
    linarith
  have hsqrt_t : (t : ℝ).sqrt ≤ (N : ℝ).sqrt / Real.sqrt 2 := by
    rw [← Real.sqrt_div hN_pos.le]
    exact Real.sqrt_le_sqrt ht_le_N2
  have hrpow_t : (t : ℝ) ^ (4⁻¹ : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := by
    refine Real.rpow_le_rpow (Nat.cast_nonneg t) ?_ (by norm_num)
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos_nat
  have h1_le_rpow : (1 : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ (4⁻¹ : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hrpow_sq : (N : ℝ) ^ (4⁻¹ : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) = (N : ℝ).sqrt := by
    rw [← Real.rpow_add hN_pos, Real.sqrt_eq_rpow]
    norm_num
  have htotal : (cnt : ℝ) ≤
      (Aprev : ℝ) + (N : ℝ).sqrt / Real.sqrt 2 + 2 * (N : ℝ) ^ (4⁻¹ : ℝ) := by
    have h1 : (cnt : ℝ) ≤ (Aprev : ℝ) + (Erdos30.h t : ℝ) := by exact_mod_cast hcnt
    linarith
  have hterm_A : (Aprev : ℝ) / (N : ℝ).sqrt ≤ ε / 3 := by
    have h1R : (k + 2 : ℝ) * (Aprev : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpA
    have hk2_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    calc
      (Aprev : ℝ) / (N : ℝ).sqrt ≤ (Aprev : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp_pos hp_le_sqrtN
      _ ≤ 1 / (k + 2 : ℝ) := by
        rw [div_le_div_iff₀ hp_pos hk2_pos]
        linarith
      _ ≤ ε / 3 := by
        rw [div_le_div_iff₀ hk2_pos (by norm_num : (0 : ℝ) < 3)]
        have hKR : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
        have h3e := (div_lt_iff₀ hε).mp hK1
        nlinarith
  have hterm_rpow : 2 * (N : ℝ) ^ (4⁻¹ : ℝ) / (N : ℝ).sqrt ≤ ε / 3 := by
    have hrew : 2 * (N : ℝ) ^ (4⁻¹ : ℝ) / (N : ℝ).sqrt = 2 / (N : ℝ) ^ (4⁻¹ : ℝ) := by
      rw [← hrpow_sq]
      field_simp [hrpow_pos.ne']
    rw [hrew]
    have hK_lt_p : (K : ℝ) < (p : ℝ) := by
      have h1 : K < p := by omega
      exact_mod_cast h1
    have h6e_pos : (0 : ℝ) < 6 / ε := div_pos (by norm_num) hε
    have hsqrtp_gt : 6 / ε < (p : ℝ).sqrt := by
      rw [← Real.sqrt_sq h6e_pos.le]
      exact Real.sqrt_lt_sqrt (by positivity) (lt_trans hK2 hK_lt_p)
    have hsqrtp_le : (p : ℝ).sqrt ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have h1 : (p : ℝ) ^ (1 / 2 : ℝ) = ((p : ℝ) ^ (2 : ℝ)) ^ (4⁻¹ : ℝ) := by
        rw [← Real.rpow_mul hp_pos.le]
        norm_num
      rw [h1]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have h2 : (p : ℝ) ^ (2 : ℝ) = ((p ^ 2 : ℕ) : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_cast
      rw [h2]
      exact_mod_cast hNp2.le
    have hgt : 6 / ε < (N : ℝ) ^ (4⁻¹ : ℝ) := lt_of_lt_of_le hsqrtp_gt hsqrtp_le
    rw [div_le_div_iff₀ hrpow_pos (by norm_num : (0 : ℝ) < 3)]
    have h6 := (div_lt_iff₀ hε).mp hgt
    linarith
  have hdiv : (cnt : ℝ) / (N : ℝ).sqrt ≤
      (Aprev : ℝ) / (N : ℝ).sqrt +
      ((N : ℝ).sqrt / Real.sqrt 2) / (N : ℝ).sqrt +
      (2 * (N : ℝ) ^ (4⁻¹ : ℝ)) / (N : ℝ).sqrt := by
    have h1 := div_le_div_of_nonneg_right htotal hsqrtN_pos.le
    refine h1.trans_eq ?_
    ring
  have hmid : ((N : ℝ).sqrt / Real.sqrt 2) / (N : ℝ).sqrt = 1 / Real.sqrt 2 := by
    field_simp [hsqrtN_pos.ne']
  rw [hmid] at hdiv
  linarith

private lemma kruckSet_density_upper_bound :
    sidonUpperDensity kruckSet ≤ 1 / Real.sqrt 2 := by
  have hnonneg : ∀ N : ℕ, 0 ≤ sqrtPartialDensity kruckSet N := fun N => by
    unfold sqrtPartialDensity
    positivity
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun N => sqrtPartialDensity kruckSet N) :=
    isCoboundedUnder_le_of_le atTop hnonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (max (3 / ε) ((6 / ε) ^ 2))
  have hK1 : 3 / ε < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
  have hK2 : (6 / ε) ^ 2 < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
  have hev : ∀ᶠ N : ℕ in atTop, sqrtPartialDensity kruckSet N ≤ 1 / Real.sqrt 2 + ε := by
    refine Filter.eventually_atTop.mpr ⟨(kruckSeq (K + 1)).S + 1, fun N hN => ?_⟩
    classical
    have hexS : ∃ j : ℕ, N ≤ (kruckSeq (j + 1)).S :=
      ⟨N, kruckSeq_S_strictMono.id_le N⟩
    let j := Nat.find hexS
    have hj_le : N ≤ (kruckSeq (j + 1)).S := Nat.find_spec hexS
    have hj_gt_K : K < j := by
      by_contra hle
      push Not at hle
      have hSmono : (kruckSeq (j + 1)).S ≤ (kruckSeq (K + 1)).S :=
        kruckSeq_S_strictMono.monotone hle
      omega
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hk_ge_K : K ≤ k := by omega
    have hN_le_Snext : N ≤ (kruckSeq (k + 2)).S := by
      rw [hk_eq] at hj_le
      exact hj_le
    have hS_lt_N : (kruckSeq (k + 1)).S < N := by
      have hnot := Nat.find_min hexS (show k < j by omega)
      omega
    have hp := kruckSeq_step_props k
    have hS_eq : (kruckSeq (k + 1)).S = (kruckSeq (k + 1)).p ^ 2 + (kruckSeq k).M := hp.2.2.1
    have hcut := kruckSet_inter_eq (k + 1) hN_le_Snext
    have hncard_eq : (kruckSet ∩ Set.Icc 1 N).ncard =
        ((kruckSeq (k + 1)).A.filter (· ≤ N)).card := by
      rw [hcut, Set.ncard_coe_finset]
    have hsplit_card : ((kruckSeq (k + 1)).A.filter (· ≤ N)).card ≤
        (kruckSeq k).A.card + ((kruckSeq (k + 1)).C.filter (· ≤ N)).card := by
      rw [hp.2.2.2.2.1, Finset.filter_union]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_filter_le _ _) _)
    let t := min (N - (kruckSeq (k + 1)).S) ((kruckSeq (k + 1)).p ^ 2)
    let D : Finset ℕ := (kruckSeq (k + 1)).B'.filter (· ≤ t)
    have hC_card_le : ((kruckSeq (k + 1)).C.filter (· ≤ N)).card ≤ D.card := by
      have hsub : (kruckSeq (k + 1)).C.filter (· ≤ N) ⊆ D.image (· + (kruckSeq (k + 1)).S) := by
        intro c hc
        rw [Finset.mem_filter] at hc
        rw [hp.2.2.2.2.2.2.2.1] at hc
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc.1
        refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩
        have hb_le : b ≤ (kruckSeq (k + 1)).p ^ 2 :=
          (Finset.mem_Icc.mp (hp.2.2.2.2.2.1 hb)).2
        dsimp only [t]
        exact le_min (by omega) hb_le
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hD_sub : D ⊆ Finset.Icc 1 t := by
      intro b hb
      rw [Finset.mem_filter] at hb
      have h1 := (Finset.mem_Icc.mp (hp.2.2.2.2.2.1 hb.1)).1
      exact Finset.mem_Icc.mpr ⟨h1, hb.2⟩
    have hD_sidon : IsSidon (D : Set ℕ) := by
      intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsum
      exact hp.2.2.2.2.2.2.1 x₁ (Finset.mem_filter.mp hx₁).1 y₁ (Finset.mem_filter.mp hy₁).1
        x₂ (Finset.mem_filter.mp hx₂).1 y₂ (Finset.mem_filter.mp hy₂).1 hsum
    have hD_le_h : D.card ≤ Erdos30.h t := by
      unfold Erdos30.h Finset.maxSidonSubsetCard
      exact Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD_sub, hD_sidon⟩)
    have hcnt : (kruckSet ∩ Set.Icc 1 N).ncard ≤ (kruckSeq k).A.card + Erdos30.h t := by
      rw [hncard_eq]
      exact hsplit_card.trans (Nat.add_le_add_left (hC_card_le.trans hD_le_h) _)
    have h2t : 2 * t ≤ N := by
      have ht1 : t ≤ N - (kruckSeq (k + 1)).S := min_le_left _ _
      have ht2 : t ≤ (kruckSeq (k + 1)).p ^ 2 := min_le_right _ _
      omega
    have hNp2 : (kruckSeq (k + 1)).p ^ 2 < N := by omega
    have hpk : k + 2 ≤ (kruckSeq (k + 1)).p := le_trans (le_max_left _ _) hp.2.1
    have hpA : (k + 2) * (kruckSeq k).A.card ≤ (kruckSeq (k + 1)).p := by
      have hsubA : (kruckSeq k).A.card ≤ (kruckSeq k).M + (kruckSeq k).A.card + 1 :=
        Nat.le_succ_of_le (Nat.le_add_left _ _)
      exact (Nat.mul_le_mul_left (k + 2) hsubA).trans (le_trans (le_max_right _ _) hp.2.1)
    unfold sqrtPartialDensity
    exact e329Kruck_upper_alg hε hK1 hK2 hk_ge_K hp.1.one_le hpk hpA hNp2 h2t hcnt
  exact Filter.limsup_le_of_le hcobdd hev

theorem erdos_329.variants.kruckeberg_1961 : ∃ (A : Set ℕ), IsSidon A ∧
    sidonUpperDensity A = 1 / Real.sqrt 2 :=
  ⟨kruckSet, kruckSet_isSidon,
    le_antisymm kruckSet_density_upper_bound kruckSet_density_lower_bound⟩

end OpenProofs.Erdos329
