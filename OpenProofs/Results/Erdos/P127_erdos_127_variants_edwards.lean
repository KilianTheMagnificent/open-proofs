import FormalConjectures.ErdosProblems.«127»

/-!
# `Erdos127.erdos_127.variants.edwards`

Upstream: `Erdos127.erdos_127.variants.edwards` (category research solved), `FormalConjectures/ErdosProblems/127.lean` line 65.
Proof idea: Following Edwards (1973), we prove the max-cut lower bound for any symmetric
non-negative integer edge weights with zero diagonal on a finite vertex set `T` by strong
induction on `T.card`. If two distinct vertices have zero weight between them, merging them
preserves total weight and every cut of the contracted graph lifts to a cut of identical
weight on `T`. Otherwise every pair of distinct vertices has weight at least `1`, so
`n (n - 1) ≤ 2 m`, giving `2 n ≤ √(8 m + 1) + 1`. Averaging cut weights over all `⌊n / 2⌋`-element
subsets yields a cut of weight at least `m (n + 1) / (2 n) ≥ m / 2 + (√(8 m + 1) - 1) / 8`.
Applying this to the indicator weight of `G` and taking `H = G.between S (univ \ S)` gives
the desired bipartite subgraph.
-/

open Filter Asymptotics SimpleGraph
open Erdos127

namespace OpenProofs.Erdos127

private lemma edwards_choose_identity (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    n * (n - 1) * (n - 2).choose (k - 1) = k * (n - k) * n.choose k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hle : k' ≤ n' := by omega
  have h1 := Nat.choose_mul_factorial_mul_factorial hle
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k' + 1 ≤ n' + 2 by omega)
  have hsub : n' + 2 - (k' + 1) = n' - k' + 1 := by omega
  rw [hsub] at h2
  have hpos : 0 < k'.factorial * (n' - k').factorial :=
    Nat.mul_pos (Nat.factorial_pos k') (Nat.factorial_pos (n' - k'))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hf1 : (k' + 1).factorial = (k' + 1) * k'.factorial := Nat.factorial_succ k'
  have hf2 : (n' - k' + 1).factorial = (n' - k' + 1) * (n' - k').factorial :=
    Nat.factorial_succ (n' - k')
  have hf3 : (n' + 2).factorial = (n' + 2) * ((n' + 1) * n'.factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
  have hLHS :
      ((n' + 2) * (n' + 2 - 1) * (n' + 2 - 2).choose (k' + 1 - 1)) *
        (k'.factorial * (n' - k').factorial) = (n' + 2).factorial := by
    have hsimp1 : n' + 2 - 1 = n' + 1 := by omega
    have hsimp2 : n' + 2 - 2 = n' := by omega
    have hsimp3 : k' + 1 - 1 = k' := by omega
    rw [hsimp1, hsimp2, hsimp3, hf3]
    calc
      (n' + 2) * (n' + 1) * n'.choose k' * (k'.factorial * (n' - k').factorial)
          = (n' + 2) * ((n' + 1) * (n'.choose k' * k'.factorial * (n' - k').factorial)) := by
              ring
      _ = (n' + 2) * ((n' + 1) * n'.factorial) := by rw [h1]
  have hRHS :
      ((k' + 1) * (n' + 2 - (k' + 1)) * (n' + 2).choose (k' + 1)) *
        (k'.factorial * (n' - k').factorial) = (n' + 2).factorial := by
    rw [hsub]
    calc
      (k' + 1) * (n' - k' + 1) * (n' + 2).choose (k' + 1) * (k'.factorial * (n' - k').factorial)
          = (n' + 2).choose (k' + 1) * ((k' + 1) * k'.factorial) *
              ((n' - k' + 1) * (n' - k').factorial) := by ring
      _ = (n' + 2).choose (k' + 1) * (k' + 1).factorial * (n' - k' + 1).factorial := by
            rw [← hf1, ← hf2]
      _ = (n' + 2).factorial := h2
  rw [hLHS, hRHS]

private lemma edwards_choose_bound (n : ℕ) (hn : 2 ≤ n) :
    (n + 1) * n.choose (n / 2) ≤ 4 * n * (n - 2).choose (n / 2 - 1) := by
  set k := n / 2
  have hk1 : 1 ≤ k := by omega
  have hkn : k + 1 ≤ n := by omega
  have hid := edwards_choose_identity n k hk1 hkn
  have hquad : (n + 1) * (n - 1) ≤ 4 * k * (n - k) := by
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hn2k : n = 2 * k := by omega
      have hnk : n - k = k := by omega
      have hn1 : n - 1 = 2 * k - 1 := by omega
      have h2k1 : (2 * k + 1) * (2 * k - 1) + 1 = 4 * k * k := by
        zify [show 1 ≤ 2 * k by omega]
        ring
      rw [hnk, hn1, hn2k]
      linarith
    · have hn2k : n = 2 * k + 1 := by omega
      have hnk : n - k = k + 1 := by omega
      have hn1 : n - 1 = 2 * k := by omega
      rw [hnk, hn1, hn2k]
      ring_nf
      exact le_rfl
  have hmul : (n + 1) * (n - 1) * n.choose k ≤ 4 * n * (n - 1) * (n - 2).choose (k - 1) := by
    calc
      (n + 1) * (n - 1) * n.choose k
          ≤ 4 * k * (n - k) * n.choose k := Nat.mul_le_mul_right _ hquad
      _ = 4 * (k * (n - k) * n.choose k) := by ring
      _ = 4 * (n * (n - 1) * (n - 2).choose (k - 1)) := by rw [hid]
      _ = 4 * n * (n - 1) * (n - 2).choose (k - 1) := by ring
  have hpos : 0 < n - 1 := by omega
  exact Nat.le_of_mul_le_mul_right
    (by
      calc
        (n + 1) * n.choose k * (n - 1) = (n + 1) * (n - 1) * n.choose k := by ring
        _ ≤ 4 * n * (n - 1) * (n - 2).choose (k - 1) := hmul
        _ = 4 * n * (n - 2).choose (k - 1) * (n - 1) := by ring)
    hpos

private lemma edwards_weighted_cut {V : Type*} [DecidableEq V] :
    ∀ (n : ℕ) (T : Finset V), T.card = n →
      ∀ (w : V → V → ℕ),
        (∀ x ∈ T, w x x = 0) →
        (∀ x ∈ T, ∀ y ∈ T, w x y = w y x) →
        ∀ (m : ℕ),
          (∑ x ∈ T, ∑ y ∈ T, w x y = 2 * m) →
          ∃ S ⊆ T,
            (m : ℝ) / 2 + (√(8 * (m : ℝ) + 1) - 1) / 8 ≤
              ((∑ x ∈ S, ∑ y ∈ T \ S, w x y : ℕ) : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hcard w hdiag hsym m hm
    by_cases hm0 : m = 0
    · refine ⟨∅, Finset.empty_subset T, ?_⟩
      subst hm0
      simp
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hle1 : T.card ≤ 1 := by omega
        have hzero_sum : ∑ x ∈ T, ∑ y ∈ T, w x y = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          apply Finset.sum_eq_zero
          intro y hy
          have hxy : x = y := Finset.card_le_one.mp hle1 x hx y hy
          subst hxy
          exact hdiag x hx
        omega
      by_cases hzero : ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ w a b = 0
      · rcases hzero with ⟨a, ha, b, hb, hab, hwab⟩
        let T' : Finset V := T.erase b
        let f : V → V := fun u => if u = b then a else u
        let fiber : V → Finset V := fun x => T.filter (fun u => f u = x)
        let w' : V → V → ℕ := fun x y => ∑ u ∈ fiber x, ∑ v ∈ fiber y, w u v
        have haT' : a ∈ T' := Finset.mem_erase.mpr ⟨hab, ha⟩
        have hmaps : ∀ u ∈ T, f u ∈ T' := by
          intro u hu
          by_cases hub : u = b
          · simpa [f, hub] using haT'
          · simp only [f, if_neg hub, T', Finset.mem_erase]
            exact ⟨hub, hu⟩
        have hfiber_sub : ∀ x : V, fiber x ⊆ T := fun x => Finset.filter_subset _ T
        have hfiber_a : fiber a = {a, b} := by
          ext u
          simp only [fiber, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, f]
          constructor
          · rintro ⟨_, hfu⟩
            by_cases hub : u = b
            · exact Or.inr hub
            · simp [hub] at hfu
              exact Or.inl hfu
          · rintro (rfl | rfl)
            · exact ⟨ha, by simp [hab]⟩
            · exact ⟨hb, by simp⟩
        have hfiber_ne : ∀ x ∈ T', x ≠ a → fiber x = {x} := by
          intro x hx hxa
          have hxT : x ∈ T := Finset.mem_of_mem_erase hx
          have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
          ext u
          simp only [fiber, Finset.mem_filter, Finset.mem_singleton, f]
          constructor
          · rintro ⟨_, hfu⟩
            by_cases hub : u = b
            · simp [hub] at hfu
              exact absurd hfu.symm hxa
            · simpa [hub] using hfu
          · rintro rfl
            exact ⟨hxT, by simp [hxb]⟩
        have hdiag' : ∀ x ∈ T', w' x x = 0 := by
          intro x hx
          by_cases hxa : x = a
          · rw [hxa]
            have hba : w b a = 0 := by rw [hsym b hb a ha, hwab]
            simp [w', hfiber_a, hab, hdiag a ha, hdiag b hb, hwab, hba]
          · simp [w', hfiber_ne x hx hxa, hdiag x (Finset.mem_of_mem_erase hx)]
        have hsym' : ∀ x ∈ T', ∀ y ∈ T', w' x y = w' y x := by
          intro x _ y _
          dsimp only [w']
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u hu => ?_
          exact hsym u (hfiber_sub x hu) v (hfiber_sub y hv)
        have hlift_sum : ∀ A ⊆ T', ∀ B ⊆ T',
            ∑ x ∈ A, ∑ y ∈ B, w' x y =
              ∑ u ∈ T.filter (fun u => f u ∈ A), ∑ v ∈ T.filter (fun v => f v ∈ B), w u v := by
          intro A _ B _
          have hfiber_pull : ∀ (C : Finset V) (g : V → ℕ),
              ∑ x ∈ C, ∑ u ∈ fiber x, g u = ∑ u ∈ T.filter (fun u => f u ∈ C), g u := by
            intro C g
            have hmapsC : ∀ u ∈ T.filter (fun u => f u ∈ C), f u ∈ C :=
              fun u hu => (Finset.mem_filter.mp hu).2
            rw [← Finset.sum_fiberwise_of_maps_to hmapsC g]
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr ?_ fun _ _ => rfl
            ext u
            simp only [fiber, Finset.mem_filter]
            exact ⟨fun ⟨huT, hfu⟩ => ⟨⟨huT, hfu ▸ hx⟩, hfu⟩, fun ⟨⟨huT, _⟩, hfu⟩ => ⟨huT, hfu⟩⟩
          calc
            ∑ x ∈ A, ∑ y ∈ B, w' x y
                = ∑ x ∈ A, ∑ u ∈ fiber x, ∑ y ∈ B, ∑ v ∈ fiber y, w u v := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    dsimp only [w']
                    exact Finset.sum_comm
            _ = ∑ x ∈ A, ∑ u ∈ fiber x, ∑ v ∈ T.filter (fun v => f v ∈ B), w u v := by
                    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
                    exact hfiber_pull B (fun v => w u v)
            _ = ∑ u ∈ T.filter (fun u => f u ∈ A), ∑ v ∈ T.filter (fun v => f v ∈ B), w u v :=
                    hfiber_pull A (fun u => ∑ v ∈ T.filter (fun v => f v ∈ B), w u v)
        have hfilter_T' : T.filter (fun u => f u ∈ T') = T := by
          ext u
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          exact hmaps u
        have hm' : ∑ x ∈ T', ∑ y ∈ T', w' x y = 2 * m := by
          rw [hlift_sum T' (Finset.Subset.refl _) T' (Finset.Subset.refl _), hfilter_T', hm]
        have hcard' : T'.card = n - 1 := by
          rw [Finset.card_erase_of_mem hb, hcard]
        have hlt : n - 1 < n := by omega
        obtain ⟨S', hS'sub, hS'bound⟩ := ih (n - 1) hlt T' hcard' w' hdiag' hsym' m hm'
        let S : Finset V := T.filter (fun u => f u ∈ S')
        have hSsub : S ⊆ T := Finset.filter_subset _ T
        have hcompl : T \ S = T.filter (fun v => f v ∈ T' \ S') := by
          ext v
          simp only [S, Finset.mem_sdiff, Finset.mem_filter]
          constructor
          · rintro ⟨hvT, hnot⟩
            exact ⟨hvT, hmaps v hvT, fun hfS => hnot ⟨hvT, hfS⟩⟩
          · rintro ⟨hvT, _, hnot⟩
            exact ⟨hvT, fun ⟨_, hfS⟩ => hnot hfS⟩
        refine ⟨S, hSsub, ?_⟩
        have hcut_eq :
            ∑ u ∈ S, ∑ v ∈ T \ S, w u v = ∑ x ∈ S', ∑ y ∈ T' \ S', w' x y := by
          rw [hcompl, ← hlift_sum S' hS'sub (T' \ S') Finset.sdiff_subset]
        rw [hcut_eq]
        exact hS'bound
      · have hpos_edge : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ w x y := by
          intro x hx y hy hxy
          by_contra hlt
          have hw0 : w x y = 0 := by omega
          exact hzero ⟨x, hx, y, hy, hxy, hw0⟩
        have h2m_ge : n * (n - 1) ≤ 2 * m := by
          have hsum_ge : ∑ x ∈ T, (n - 1) ≤ ∑ x ∈ T, ∑ y ∈ T, w x y := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hsub : T.erase x ⊆ T := Finset.erase_subset x T
            have h1 : ∑ y ∈ T.erase x, (1 : ℕ) ≤ ∑ y ∈ T.erase x, w x y := by
              refine Finset.sum_le_sum fun y hy => ?_
              rcases Finset.mem_erase.mp hy with ⟨hyx, hyT⟩
              exact hpos_edge x hx y hyT hyx.symm
            have h2 : ∑ y ∈ T.erase x, w x y ≤ ∑ y ∈ T, w x y :=
              Finset.sum_le_sum_of_subset hsub
            have hcard_er : ∑ y ∈ T.erase x, (1 : ℕ) = n - 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hx, hcard]
            omega
          rw [Finset.sum_const, smul_eq_mul, hcard, hm] at hsum_ge
          exact hsum_ge
        set k := n / 2
        have hk1 : 1 ≤ k := by omega
        have hkn : k ≤ n := by omega
        let F : Finset (Finset V) := T.powersetCard k
        have hFcard : F.card = n.choose k := by
          rw [Finset.card_powersetCard, hcard]
        have hFpos : 0 < F.card := by
          rw [hFcard]
          exact Nat.choose_pos hkn
        have hFne : F.Nonempty := Finset.card_pos.mp hFpos
        have hpair_count : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
            (F.filter (fun S => x ∈ S ∧ y ∉ S)).card = (n - 2).choose (k - 1) := by
          intro x hx y hy hxy
          have hcard_er : ((T.erase x).erase y).card = n - 2 := by
            have hyer : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
            rw [Finset.card_erase_of_mem hyer, Finset.card_erase_of_mem hx, hcard]
            omega
          rw [← hcard_er, ← Finset.card_powersetCard]
          symm
          refine Finset.card_bij (fun U _ => insert x U) ?_ ?_ ?_
          · intro U hU
            rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
            have hxU : x ∉ U := fun hx' => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hUsub hx'))).1 rfl
            have hyU : y ∉ U := fun hy' => (Finset.mem_erase.mp (hUsub hy')).1 rfl
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self x U, ?_⟩
            · intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzU
              · exact hx
              · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hUsub hzU))
            · rw [Finset.card_insert_of_notMem hxU, hUcard]
              omega
            · simp [hxy.symm, hyU]
          · intro U₁ hU₁ U₂ hU₂ heq
            have hxU₁ : x ∉ U₁ := fun hx' =>
              (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp hU₁).1 hx'))).1 rfl
            have hxU₂ : x ∉ U₂ := fun hx' =>
              (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp hU₂).1 hx'))).1 rfl
            have := congrArg (fun S => S.erase x) heq
            simpa [Finset.erase_insert hxU₁, Finset.erase_insert hxU₂] using this
          · intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hSF, hxS, hyS⟩
            rcases Finset.mem_powersetCard.mp hSF with ⟨hSsub, hScard⟩
            refine ⟨S.erase x, ?_, Finset.insert_erase hxS⟩
            rw [Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro z hz
              rcases Finset.mem_erase.mp hz with ⟨hzx, hzS⟩
              have hzy : z ≠ y := fun h => hyS (h ▸ hzS)
              exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hSsub hzS⟩⟩
            · rw [Finset.card_erase_of_mem hxS, hScard]
        have htotal_cut :
            ∑ S ∈ F, ∑ x ∈ S, ∑ y ∈ T \ S, w x y = (n - 2).choose (k - 1) * (2 * m) := by
          have hrewrite : ∀ S ∈ F,
              ∑ x ∈ S, ∑ y ∈ T \ S, w x y =
                ∑ x ∈ T, ∑ y ∈ T, if x ∈ S ∧ y ∉ S then w x y else 0 := by
            intro S hS
            have hSsub : S ⊆ T := (Finset.mem_powersetCard.mp hS).1
            have hinner : ∀ x : V,
                ∑ y ∈ T \ S, w x y = ∑ y ∈ T, if y ∉ S then w x y else 0 := by
              intro x
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext y
              simp [Finset.mem_sdiff, Finset.mem_filter]
            calc
              ∑ x ∈ S, ∑ y ∈ T \ S, w x y
                  = ∑ x ∈ T, if x ∈ S then ∑ y ∈ T \ S, w x y else 0 := by
                      rw [← Finset.sum_filter]
                      refine Finset.sum_congr ?_ fun _ _ => rfl
                      ext x
                      simp only [Finset.mem_filter]
                      exact ⟨fun hx => ⟨hSsub hx, hx⟩, fun h => h.2⟩
              _ = ∑ x ∈ T, ∑ y ∈ T, if x ∈ S ∧ y ∉ S then w x y else 0 := by
                      refine Finset.sum_congr rfl fun x _ => ?_
                      by_cases hxS : x ∈ S
                      · simp [hxS, hinner x]
                      · simp [hxS]
          rw [Finset.sum_congr rfl hrewrite]
          rw [Finset.sum_comm]
          have hswap :
              ∑ x ∈ T, ∑ S ∈ F, ∑ y ∈ T, (if x ∈ S ∧ y ∉ S then w x y else 0) =
                ∑ x ∈ T, ∑ y ∈ T, ∑ S ∈ F, (if x ∈ S ∧ y ∉ S then w x y else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hswap]
          have hterm :
              ∑ x ∈ T, ∑ y ∈ T, ∑ S ∈ F, (if x ∈ S ∧ y ∉ S then w x y else 0) =
                ∑ x ∈ T, ∑ y ∈ T, (n - 2).choose (k - 1) * w x y := by
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
            by_cases hxy : x = y
            · subst hxy
              simp [hdiag x hx]
            · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hpair_count x hx y hy hxy]
          rw [hterm]
          have hfactor :
              ∑ x ∈ T, ∑ y ∈ T, (n - 2).choose (k - 1) * w x y =
                (n - 2).choose (k - 1) * ∑ x ∈ T, ∑ y ∈ T, w x y := by
            simp_rw [← Finset.mul_sum]
          rw [hfactor, hm]
        have hchoose := edwards_choose_bound n hn2
        have havg_sum :
            ∑ S ∈ F, (m * (n + 1)) ≤ ∑ S ∈ F, (2 * n * ∑ x ∈ S, ∑ y ∈ T \ S, w x y) := by
          rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, htotal_cut, hFcard]
          calc
            n.choose k * (m * (n + 1))
                = m * ((n + 1) * n.choose k) := by ring
            _ ≤ m * (4 * n * (n - 2).choose (k - 1)) := Nat.mul_le_mul_left m hchoose
            _ = 2 * n * ((n - 2).choose (k - 1) * (2 * m)) := by ring
        have hex : ∃ S ∈ F, m * (n + 1) ≤ 2 * n * ∑ x ∈ S, ∑ y ∈ T \ S, w x y := by
          by_contra hcontra
          push Not at hcontra
          have hlt := Finset.sum_lt_sum_of_nonempty hFne hcontra
          omega
        rcases hex with ⟨S, hSF, hS_ineq⟩
        refine ⟨S, (Finset.mem_powersetCard.mp hSF).1, ?_⟩
        set cut : ℕ := ∑ x ∈ S, ∑ y ∈ T \ S, w x y
        set s : ℝ := √(8 * (m : ℝ) + 1)
        have hm_nonneg : (0 : ℝ) ≤ 8 * (m : ℝ) + 1 := by positivity
        have hs_sq : s ^ 2 = 8 * (m : ℝ) + 1 := Real.sq_sqrt hm_nonneg
        have hs_ge1 : 1 ≤ s := by
          have : (1 : ℝ) ≤ 8 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          calc
            (1 : ℝ) = √1 := Real.sqrt_one.symm
            _ ≤ √(8 * (m : ℝ) + 1) := Real.sqrt_le_sqrt this
        have h2m_real : (n : ℝ) * ((n : ℝ) - 1) ≤ 2 * (m : ℝ) := by
          have hcast : ((n * (n - 1) : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_le.mpr h2m_ge
          push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hcast
          exact hcast
        have h2n_le : 2 * (n : ℝ) ≤ s + 1 := by
          have hsq : (2 * (n : ℝ) - 1) ^ 2 ≤ 8 * (m : ℝ) + 1 := by nlinarith
          have hle_s : 2 * (n : ℝ) - 1 ≤ s := Real.le_sqrt_of_sq_le hsq
          linarith
        have hcut_real : (m : ℝ) * ((n : ℝ) + 1) ≤ 2 * (n : ℝ) * (cut : ℝ) := by
          have hcast : ((m * (n + 1) : ℕ) : ℝ) ≤ ((2 * n * cut : ℕ) : ℝ) :=
            Nat.cast_le.mpr hS_ineq
          push_cast at hcast
          exact hcast
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hmul_le : 2 * (n : ℝ) * ((m : ℝ) / 2 + (s - 1) / 8) ≤ 2 * (n : ℝ) * (cut : ℝ) := by
          have hprod : 2 * (n : ℝ) * (s - 1) ≤ (s + 1) * (s - 1) := by nlinarith
          have hdiff : (s + 1) * (s - 1) = 8 * (m : ℝ) := by nlinarith [hs_sq]
          linarith
        nlinarith

theorem erdos_127.variants.edwards {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeSet.ncard : ℝ) / 2 + (√(8 * G.edgeSet.ncard + 1) - 1) / 8 ≤ H.edgeSet.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let w : V → V → ℕ := fun u v => if G.Adj u v then 1 else 0
  have hdiag : ∀ x ∈ (Finset.univ : Finset V), w x x = 0 := by
    intro x _
    simp [w]
  have hsym : ∀ x ∈ (Finset.univ : Finset V), ∀ y ∈ (Finset.univ : Finset V), w x y = w y x := by
    intro x _ y _
    simp [w, G.adj_comm]
  have hGcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hm : ∑ x ∈ (Finset.univ : Finset V), ∑ y ∈ (Finset.univ : Finset V), w x y =
      2 * G.edgeSet.ncard := by
    rw [hGcard, ← G.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset x = Finset.univ.filter (fun y => G.Adj x y) := by
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    rw [hnf, Finset.card_filter]
  obtain ⟨S, _, hSbound⟩ :=
    edwards_weighted_cut (Fintype.card V) Finset.univ rfl w hdiag hsym G.edgeSet.ncard hm
  let H : SimpleGraph V := G.between (S : Set V) ((Finset.univ \ S : Finset V) : Set V)
  have hdisj : Disjoint (S : Set V) ((Finset.univ \ S : Finset V) : Set V) := by
    rw [Finset.disjoint_coe]
    exact disjoint_sdiff_self_right
  have hbipWith : H.IsBipartiteWith (S : Set V) ((Finset.univ \ S : Finset V) : Set V) :=
    G.between_isBipartiteWith hdisj
  refine ⟨H, G.between_le, hbipWith.isBipartite, ?_⟩
  have hHcard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hHsum : ∑ x ∈ S, H.degree x = ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, w x y := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : H.neighborFinset x = (Finset.univ \ S).filter (fun y => G.Adj x y) := by
      ext y
      simp [H, SimpleGraph.mem_neighborFinset, SimpleGraph.between_adj, hx, and_comm]
    rw [hnf, Finset.card_filter]
  have hHedges : H.edgeSet.ncard = ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, w x y := by
    have h2 : 2 * H.edgeFinset.card = ∑ v : V, H.degree v :=
      H.sum_degrees_eq_twice_card_edges.symm
    have hsplit : ∑ v ∈ Finset.univ \ S, H.degree v + ∑ v ∈ S, H.degree v = ∑ v : V, H.degree v :=
      Finset.sum_sdiff (Finset.subset_univ S)
    have hbal : ∑ v ∈ S, H.degree v = ∑ v ∈ Finset.univ \ S, H.degree v :=
      SimpleGraph.isBipartiteWith_sum_degrees_eq hbipWith
    rw [hHcard, ← hHsum]
    omega
  rw [hHedges]
  exact hSbound

end OpenProofs.Erdos127
