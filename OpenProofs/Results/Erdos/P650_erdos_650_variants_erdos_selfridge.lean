import FormalConjectures.ErdosProblems.«650»

/-!
# `Erdos650.erdos_650.variants.erdos_selfridge`

Upstream: `Erdos650.erdos_650.variants.erdos_selfridge` (category research solved),
`FormalConjectures/ErdosProblems/650.lean` line 101.
Proof idea: For `m = 0`, any `r` in the defining set of `f 0` must be `0` since `A = ∅` has no
elements. For `m ≥ 1`, set `D = (m ^ 2)!`, `B₀ = 5 * m ^ 2 * D + 1`, `N = B₀ + m ^ 2 * D`,
`y i = (2 * m ^ 2 + (m - i)) * D`, `z j = B₀ + (2 * m ^ 2 + m + m * j) * D`, and
`a_{i,j} = B₀ + (m * j + i) * D = z j - y i` for `i, j : Fin m`. The `m ^ 2` numbers `a_{i,j}`
lie in `{1, ..., N}` and are pairwise coprime: any prime dividing two distinct values divides
`(t₂ - t₁) * D` with `1 ≤ t₂ - t₁ < m ^ 2` dividing `D`, hence divides `D` and therefore `1`.
By the Chinese Remainder Theorem there exists `X ≥ 1` with `a_{i,j} ∣ X + y i` for all `i, j`.
Because `y i ≤ a_{i,j}` and `2 * N ≤ y i + 2 * a_{i,j}`, every multiple of `a_{i,j}` in the open
interval `(X, X + 2 * N)` is either `X + y i` or `X + y i + a_{i,j} = X + z j`. Thus at most
`2 * m` integers in `(X, X + 2 * N)` are divisible by any element of `A`, forcing `f (m ^ 2) ≤ 2 * m`.
-/

open Erdos650

namespace OpenProofs.Erdos650

private lemma erdos650_coprime_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℕ) (f : ι → ℕ) (h : ∀ x ∈ s, a.Coprime (f x)) :
    a.Coprime (∏ x ∈ s, f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b t)).mul_right
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma erdos650_crt_finset {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (rem mod : ι → ℕ)
    (hcop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (mod x).Coprime (mod y)) :
    ∃ X : ℕ, ∀ x ∈ S, X ≡ rem x [MOD mod x] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    have hcop_s : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (mod x).Coprime (mod y) := fun x hx y hy hxy =>
      hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    obtain ⟨X₀, hX₀⟩ := ih hcop_s
    have hcop_prod : (mod a).Coprime (∏ y ∈ s, mod y) :=
      erdos650_coprime_prod s (mod a) mod fun y hy =>
        hcop a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy) (fun h => ha (h ▸ hy))
    let res := Nat.chineseRemainder hcop_prod (rem a) X₀
    refine ⟨res.1, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact res.2.1
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem mod hxs
      have h2 : res.1 ≡ X₀ [MOD mod x * k] := hk ▸ res.2.2
      exact (h2.of_mul_right k).trans (hX₀ x hxs)

private lemma erdos650_coprime_step {m t₁ t₂ : ℕ}
    (hlt : t₁ < t₂) (ht₂ : t₂ < m ^ 2) :
    (5 * m ^ 2 * (m ^ 2).factorial + 1 + t₁ * (m ^ 2).factorial).Coprime
      (5 * m ^ 2 * (m ^ 2).factorial + 1 + t₂ * (m ^ 2).factorial) := by
  set D := (m ^ 2).factorial
  set B₀ := 5 * m ^ 2 * D + 1
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hp1 : p ∣ B₀ + t₁ * D := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ B₀ + t₂ * D := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  set d := t₂ - t₁
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ m ^ 2 := by omega
  have ht₂_eq : t₂ = t₁ + d := by omega
  have heq : B₀ + t₂ * D = (B₀ + t₁ * D) + d * D := by rw [ht₂_eq]; ring
  rw [heq] at hp2
  have hp_dvd_dD : p ∣ d * D := (Nat.dvd_add_right hp1).mp hp2
  have hd_dvd_D : d ∣ D := Nat.dvd_factorial hd_pos hd_le
  have hp_dvd_DD : p ∣ D * D := dvd_trans hp_dvd_dD (Nat.mul_dvd_mul_right hd_dvd_D D)
  have hp_dvd_D : p ∣ D := (hp.dvd_mul.mp hp_dvd_DD).elim id id
  have heq1 : B₀ + t₁ * D = (5 * m ^ 2 + t₁) * D + 1 := by dsimp [B₀]; ring
  rw [heq1] at hp1
  have hp_dvd_1 : p ∣ 1 :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right hp_dvd_D (5 * m ^ 2 + t₁))).mp hp1
  exact hp.not_dvd_one hp_dvd_1

theorem erdos_650.variants.erdos_selfridge (m : ℕ) : f (m ^ 2) ≤ 2 * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]
    unfold f
    apply csSup_le
    · refine ⟨0, fun _ _ _ _ _ _ => ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · intro i; exact i.elim0
    · intro r hr
      obtain ⟨a, _, _, _, haA, _, _⟩ := hr 1 ∅ (Finset.empty_subset _) (by simp) 1 le_rfl
      by_contra hr0
      have hmem := haA ⟨0, by omega⟩
      simp at hmem
  · unfold f
    apply csSup_le
    · refine ⟨0, fun _ _ _ _ _ _ => ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · intro i; exact i.elim0
    · intro r hr
      let D : ℕ := (m ^ 2).factorial
      have hD_pos : 0 < D := Nat.factorial_pos _
      let B₀ : ℕ := 5 * m ^ 2 * D + 1
      let N : ℕ := B₀ + m ^ 2 * D
      let y : ℕ → ℕ := fun i => (2 * m ^ 2 + (m - i)) * D
      let z : ℕ → ℕ := fun j => B₀ + (2 * m ^ 2 + m + m * j) * D
      let aVal : ℕ → ℕ → ℕ := fun i j => B₀ + (m * j + i) * D
      have ha_inj : Function.Injective (fun p : Fin m × Fin m => aVal p.1.1 p.2.1) := by
        intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        have h1 : (m * j₁.1 + i₁.1) * D = (m * j₂.1 + i₂.1) * D := Nat.add_left_cancel h
        have h2 : m * j₁.1 + i₁.1 = m * j₂.1 + i₂.1 := Nat.eq_of_mul_eq_mul_right hD_pos h1
        have hj : j₁.1 = j₂.1 := by nlinarith [i₁.2, i₂.2]
        have hi : i₁.1 = i₂.1 := by nlinarith [hj]
        exact Prod.ext (Fin.ext hi) (Fin.ext hj)
      let A : Finset ℕ := Finset.univ.image (fun p : Fin m × Fin m => aVal p.1.1 p.2.1)
      have hAcard : A.card = m ^ 2 := by
        rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, sq]
      have hAN : A ⊆ Finset.Icc 1 N := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨⟨i, j⟩, -, rfl⟩ := hx
        rw [Finset.mem_Icc]
        have ht_lt : m * j.1 + i.1 < m ^ 2 := by nlinarith [i.2, j.2]
        refine ⟨by dsimp [aVal, B₀]; omega, ?_⟩
        dsimp [aVal, N]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right D ht_lt.le) B₀
      have hcop : ∀ p₁ ∈ (Finset.univ : Finset (Fin m × Fin m)),
          ∀ p₂ ∈ (Finset.univ : Finset (Fin m × Fin m)), p₁ ≠ p₂ →
            (aVal p₁.1.1 p₁.2.1).Coprime (aVal p₂.1.1 p₂.2.1) := by
        intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
        have ht1 : m * j₁.1 + i₁.1 < m ^ 2 := by nlinarith [i₁.2, j₁.2]
        have ht2 : m * j₂.1 + i₂.1 < m ^ 2 := by nlinarith [i₂.2, j₂.2]
        have ht_ne : m * j₁.1 + i₁.1 ≠ m * j₂.1 + i₂.1 := by
          intro h
          have hj : j₁.1 = j₂.1 := by nlinarith [i₁.2, i₂.2]
          have hi : i₁.1 = i₂.1 := by nlinarith [hj]
          exact hne (Prod.ext (Fin.ext hi) (Fin.ext hj))
        rcases lt_or_gt_of_ne ht_ne with hlt | hgt
        · exact erdos650_coprime_step hlt ht2
        · exact (erdos650_coprime_step hgt ht1).symm
      have hy_le : ∀ p : Fin m × Fin m, y p.1.1 ≤ aVal p.1.1 p.2.1 := by
        intro ⟨i, j⟩
        have hm_le : m ≤ m ^ 2 := by nlinarith
        have h1 : 2 * m ^ 2 + (m - i.1) ≤ 5 * m ^ 2 := by omega
        have h2 : y i.1 ≤ 5 * m ^ 2 * D := Nat.mul_le_mul_right D h1
        dsimp [aVal, B₀]
        omega
      obtain ⟨X₀, hX₀⟩ := erdos650_crt_finset (Finset.univ : Finset (Fin m × Fin m))
        (fun p => aVal p.1.1 p.2.1 - y p.1.1) (fun p => aVal p.1.1 p.2.1) hcop
      let P : ℕ := ∏ p : Fin m × Fin m, aVal p.1.1 p.2.1
      have hP_pos : 0 < P := Finset.prod_pos fun p _ => by dsimp [aVal, B₀]; omega
      let X : ℕ := X₀ + P
      have hX_pos : 1 ≤ X := by omega
      have hX_dvd : ∀ p : Fin m × Fin m, aVal p.1.1 p.2.1 ∣ X + y p.1.1 := by
        intro p
        have hmod : X₀ + y p.1.1 ≡ (aVal p.1.1 p.2.1 - y p.1.1) + y p.1.1 [MOD aVal p.1.1 p.2.1] :=
          (hX₀ p (Finset.mem_univ p)).add_right (y p.1.1)
        rw [Nat.sub_add_cancel (hy_le p)] at hmod
        have hdvd_X0 : aVal p.1.1 p.2.1 ∣ X₀ + y p.1.1 :=
          Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod)
        have hdvd_P : aVal p.1.1 p.2.1 ∣ P :=
          Finset.dvd_prod_of_mem (fun q : Fin m × Fin m => aVal q.1.1 q.2.1) (Finset.mem_univ p)
        have heq : X + y p.1.1 = (X₀ + y p.1.1) + P := by dsimp [X]; ring
        rw [heq]
        exact dvd_add hdvd_X0 hdvd_P
      have hX_pos_real : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_pos
      obtain ⟨a, b, _, hb_inj, haA, hbIoo, hdvd⟩ := hr N A hAN hAcard (X : ℝ) hX_pos_real
      let S : Finset ℕ :=
        (Finset.univ.image (fun i : Fin m => X + y i.1)) ∪
        (Finset.univ.image (fun j : Fin m => X + z j.1))
      have hScard : S.card ≤ 2 * m := by
        have h1 : (Finset.univ.image (fun i : Fin m => X + y i.1)).card ≤ m := by
          simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
            (f := fun i : Fin m => X + y i.1)
        have h2 : (Finset.univ.image (fun j : Fin m => X + z j.1)).card ≤ m := by
          simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
            (f := fun j : Fin m => X + z j.1)
        have hu := Finset.card_union_le
          (Finset.univ.image (fun i : Fin m => X + y i.1))
          (Finset.univ.image (fun j : Fin m => X + z j.1))
        dsimp only [S]
        omega
      have hb_mem_S : ∀ idx : Fin r, b idx ∈ S := by
        intro idx
        have ha_mem := haA idx
        rw [Finset.mem_image] at ha_mem
        obtain ⟨⟨i, j⟩, -, hij⟩ := ha_mem
        have hdiv_b : aVal i.1 j.1 ∣ b idx := hij ▸ hdvd idx
        have hlo : X < b idx := Nat.cast_lt.mp (hbIoo idx).1
        have hhi_cast : ((b idx : ℕ) : ℝ) < ((X + 2 * N : ℕ) : ℝ) := by
          push_cast; exact (hbIoo idx).2
        have hhi : b idx < X + 2 * N := Nat.cast_lt.mp hhi_cast
        have hdiv_xy : aVal i.1 j.1 ∣ X + y i.1 := hX_dvd ⟨i, j⟩
        obtain ⟨k, hk⟩ := hdiv_b
        obtain ⟨q, hq⟩ := hdiv_xy
        have hy_le_a : y i.1 ≤ aVal i.1 j.1 := hy_le ⟨i, j⟩
        have h2N_le : 2 * N ≤ y i.1 + 2 * aVal i.1 j.1 := by
          have hy_ge : 2 * m ^ 2 * D ≤ y i.1 := by
            dsimp [y]
            exact Nat.mul_le_mul_right D (by omega)
          have ha_ge : B₀ ≤ aVal i.1 j.1 := by dsimp [aVal]; omega
          have h2N_eq : 2 * N = 2 * B₀ + 2 * m ^ 2 * D := by dsimp [N]; ring
          omega
        have hk_ge : q ≤ k := by
          by_contra hlt
          have hk1 : k + 1 ≤ q := by omega
          have h1 : b idx + aVal i.1 j.1 ≤ X + y i.1 := by
            rw [hk, hq]; nlinarith
          omega
        have hk_le : k ≤ q + 1 := by
          by_contra hgt
          have hq2 : q + 2 ≤ k := by omega
          have h1 : X + y i.1 + 2 * aVal i.1 j.1 ≤ b idx := by
            rw [hk, hq]; nlinarith
          omega
        have hcases : k = q ∨ k = q + 1 := by omega
        rcases hcases with rfl | rfl
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩)
          rw [hk, hq]
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
          have hyaz : y i.1 + aVal i.1 j.1 = z j.1 := by
            have hi : (m - i.1) + i.1 = m := Nat.sub_add_cancel i.2.le
            calc y i.1 + aVal i.1 j.1
                = B₀ + ((2 * m ^ 2 + (m - i.1)) + (m * j.1 + i.1)) * D := by
                    dsimp [y, aVal]; ring
              _ = B₀ + (2 * m ^ 2 + m + m * j.1) * D := by
                    congr 2; omega
              _ = z j.1 := rfl
          rw [hk, mul_add, mul_one, ← hq, ← hyaz]
          ring
      have hcard_le : (Finset.univ : Finset (Fin r)).card ≤ S.card :=
        Finset.card_le_card_of_injOn b (fun idx _ => hb_mem_S idx)
          (fun idx₁ _ idx₂ _ h => hb_inj h)
      simp only [Finset.card_univ, Fintype.card_fin] at hcard_le
      omega

end OpenProofs.Erdos650
