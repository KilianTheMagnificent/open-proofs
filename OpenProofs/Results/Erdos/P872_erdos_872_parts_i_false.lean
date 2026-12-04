import FormalConjectures.ErdosProblems.«872»
import OpenProofs.Lib.Erdos872Cones
import OpenProofs.Lib.Erdos872Coverage
import OpenProofs.Lib.Erdos872Game

/-!
# Disproof of `Erdos872.erdos_872.parts.i` (`L(n) = o(n)`)

Reference: `OpenProofs.Statements.Erdos872Neg.erdos_872_parts_i_false`, the negation of the
upstream open problem `Erdos872.erdos_872.parts.i` (Erdős Problem #872, part i).

Om Buddhdev proved the sublinear game-length bound in July 2026. This clean-room Lean 4
formalization combines the coverage of descending-prime cones with bounds for an auxiliary
game. Their combination shows that the infimum of the eventual linear upper bounds is zero.
-/

namespace OpenProofs.Erdos872

open Finset Filter OpenProofs.Lib.Erdos872Cones OpenProofs.Lib.Erdos872Coverage
  OpenProofs.Lib.Erdos872Game

/-- `F n 1 = o(n)`: for every `ε > 0`, eventually `F n 1 ≤ ε * n`. -/
theorem F_one_little_o (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (F n 1 : ℝ) ≤ ε * (n : ℝ) := by
  let S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∃ N : ℕ, ∀ n ≥ N, (F n 1 : ℝ) ≤ c * (n : ℝ)}
  have h1S : (1 : ℝ) ∈ S := ⟨by norm_num, 0, fun n _ => by
    have : (F n 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast F_le_n n 1
    linarith⟩
  have hbdd : BddBelow S := ⟨0, fun _ hc => hc.1⟩
  set α := sInf S
  have hα_nonneg : 0 ≤ α := le_csInf ⟨1, h1S⟩ fun _ hc => hc.1
  have hα_zero : α = 0 := by
    by_contra hne
    have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hne)
    set η := min (α / 20) (1 / 20)
    have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
    obtain ⟨c, hcS, hc_lt⟩ := exists_lt_of_csInf_lt ⟨1, h1S⟩ (by linarith : α < α + η)
    obtain ⟨hc0, K₀, hK₀⟩ := hcS
    set Q := Nat.ceil (1 / η) + 1
    have hQpos : 0 < Q := by omega
    have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
    have hinvQ : 1 / (Q : ℝ) ≤ η := by
      have h1 : 1 / η ≤ (Q : ℝ) := by
        have := Nat.le_ceil (1 / η)
        have h2 : (Nat.ceil (1 / η) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_succ _
        linarith
      rw [div_le_iff₀ hQr]; linarith [(div_le_iff₀ hη_pos).mp h1]
    set p := Nat.ceil (c * (Q : ℝ))
    have hcp : c * (Q : ℝ) ≤ (p : ℝ) := Nat.le_ceil _
    have hp_ub : (p : ℝ) / (Q : ℝ) ≤ α + 2 * η := by
      have hp1 : (p : ℝ) ≤ c * (Q : ℝ) + 1 := by
        have := Nat.ceil_lt_add_one (mul_nonneg hc0 hQr.le); linarith
      have hdiv : (p : ℝ) / (Q : ℝ) ≤ c + 1 / (Q : ℝ) := by
        rw [div_le_iff₀ hQr]; field_simp at hp1 ⊢; linarith
      linarith
    set K := max (max K₀ 2) (Nat.ceil (1 / η) + 1)
    have hK2 : 2 ≤ K := le_trans (le_max_right K₀ 2) (le_max_left _ _)
    have hK_ge : K₀ ≤ K := le_trans (le_max_left K₀ 2) (le_max_left _ _)
    have hinvK : 1 / (K : ℝ) ≤ η := by
      have h1 : 1 / η ≤ (K : ℝ) := by
        have := Nat.le_ceil (1 / η)
        have h2 : (Nat.ceil (1 / η) + 1 : ℕ) ≤ K := le_max_right _ _
        have h3 : ((Nat.ceil (1 / η) : ℕ) : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (1 / η) ≤ K)
        linarith
      have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      rw [div_le_iff₀ hKr]; linarith [(div_le_iff₀ hη_pos).mp h1]
    obtain ⟨N₁, hN₁⟩ := exists_canonicalRoots_coverage K hK2 η hη_pos
    set N₂ := max N₁ (Nat.ceil (1 / η ^ 2) + 4)
    have hnewS : (9 / 10 : ℝ) * α ∈ S := by
      refine ⟨by linarith, N₂, fun n hn => ?_⟩
      have hF_bd : ∀ r ∈ canonicalRoots n K, Q * F (n / r) 1 ≤ p * (n / r) := fun r hr => by
        have hqK : K₀ ≤ n / r := le_trans hK_ge (K_le_div_of_mem_canonicalRoots (by omega) hr)
        have hmul : (Q : ℝ) * (F (n / r) 1 : ℝ) ≤ (p : ℝ) * ((n / r : ℕ) : ℝ) := by
          calc (Q : ℝ) * (F (n / r) 1 : ℝ)
              ≤ (Q : ℝ) * (c * ((n / r : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left (hK₀ (n / r) hqK) hQr.le
            _ = (c * (Q : ℝ)) * ((n / r : ℕ) : ℝ) := by ring
            _ ≤ (p : ℝ) * ((n / r : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hcp (Nat.cast_nonneg _)
        exact_mod_cast hmul
      have hbound := F_one_quotient_cone_bound hK2 hQpos hF_bd
      have hW_sub : (Icc 2 n) \ (canonicalRoots n K).biUnion (cone n) ⊆
          (Icc 2 n).filter (fun x => ∀ r ∈ canonicalRoots n K, ¬ r ∣ x) := fun x hx => by
        obtain ⟨hxIcc, hnotU⟩ := mem_sdiff.mp hx
        refine mem_filter.mpr ⟨hxIcc, fun r hrR hrx => hnotU ?_⟩
        have hrpos : 0 < r := by have := (mem_canonicalRoots.mp hrR).1; omega
        exact mem_biUnion.mpr ⟨r, hrR, (mem_cone_iff hrpos).mpr ⟨hrx, by have := (mem_Icc.mp hxIcc).1; omega, (mem_Icc.mp hxIcc).2⟩⟩
      have hW_le : (((Icc 2 n) \ (canonicalRoots n K).biUnion (cone n)).card : ℝ) ≤ η * (n : ℝ) :=
        le_trans (by exact_mod_cast Finset.card_le_card hW_sub) (hN₁ n (le_trans (le_max_left _ _) hn))
      have hR_le : ((canonicalRoots n K).card : ℝ) ≤ η * (n : ℝ) := by
        have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
        have h2 : ((canonicalRoots n K).card : ℝ) ≤ (n : ℝ) / (K : ℝ) := by
          rw [le_div_iff₀ hKr]; exact_mod_cast card_canonicalRoots_mul_K_le (n := n) (K := K) (by omega)
        calc ((canonicalRoots n K).card : ℝ) ≤ (1 / (K : ℝ)) * (n : ℝ) := by
              linarith [show (n : ℝ) / (K : ℝ) = (1 / (K : ℝ)) * (n : ℝ) by ring]
          _ ≤ η * (n : ℝ) := mul_le_mul_of_nonneg_right hinvK (Nat.cast_nonneg n)
      have hsqrt_le : ((Nat.sqrt n : ℕ) : ℝ) ≤ η * (n : ℝ) := by
        have hn_ge : 1 / η ^ 2 ≤ (n : ℝ) := by
          have h1 := Nat.le_ceil (1 / η ^ 2)
          have h2 : Nat.ceil (1 / η ^ 2) ≤ n := le_trans (Nat.le_add_right _ 4) (le_trans (le_max_right _ _) hn)
          have h3 : (Nat.ceil (1 / η ^ 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
          linarith
        have hsq : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (η * (n : ℝ)) ^ 2 := by
          have hns_r : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le n
          have hmul := (div_le_iff₀ (sq_pos_of_pos hη_pos)).mp hn_ge
          nlinarith only [hns_r, mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        exact le_of_sq_le_sq hsq (mul_nonneg hη_pos.le (Nat.cast_nonneg n))
      have hdiv_le : (((p * (n + Nat.sqrt n)) / (2 * Q) : ℕ) : ℝ) ≤
          ((α + 2 * η) / 2) * ((n : ℝ) + η * (n : ℝ)) := by
        have h1 : (((p * (n + Nat.sqrt n)) / (2 * Q) : ℕ) : ℝ) ≤
            ((p * (n + Nat.sqrt n) : ℕ) : ℝ) / ((2 * Q : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < 2 * Q))]
          exact_mod_cast Nat.div_mul_le_self _ _
        have h2 : ((p * (n + Nat.sqrt n) : ℕ) : ℝ) / ((2 * Q : ℕ) : ℝ) =
            ((p : ℝ) / (Q : ℝ) / 2) * ((n : ℝ) + (Nat.sqrt n : ℝ)) := by push_cast; ring
        rw [h2] at h1
        exact le_trans h1 (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
      have hbound_r : (F n 1 : ℝ) ≤
          (((Icc 2 n) \ (canonicalRoots n K).biUnion (cone n)).card : ℝ) +
          ((canonicalRoots n K).card : ℝ) + ((Nat.sqrt n : ℕ) : ℝ) +
          (((p * (n + Nat.sqrt n)) / (2 * Q) : ℕ) : ℝ) := by exact_mod_cast hbound
      have hα_le1 : α ≤ 1 := csInf_le hbdd h1S
      have hη_le1 : η ≤ α / 20 := min_le_left _ _
      have hη_le2 : η ≤ 1 / 20 := min_le_right _ _
      have hcoef : 3 * η + ((α + 2 * η) / 2) * (1 + η) ≤ 9 / 10 * α := by
        nlinarith only [hη_le1, mul_le_mul_of_nonneg_left hη_le2 (show 0 ≤ α + 2 * η by linarith), hη_pos, hα_pos]
      have hscaled := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      nlinarith only [hbound_r, hW_le, hR_le, hsqrt_le, hdiv_le, hscaled]
    linarith [csInf_le hbdd hnewS]
  obtain ⟨c, ⟨_, N₀, hN₀⟩, hc_lt⟩ := exists_lt_of_csInf_lt ⟨1, h1S⟩ (show α < ε by rw [hα_zero]; exact hε)
  exact ⟨N₀, fun n hn => le_trans (hN₀ n hn) (mul_le_mul_of_nonneg_right hc_lt.le (Nat.cast_nonneg n))⟩

/-- Disproof of `Erdos872.erdos_872.parts.i`: `L(n) = o(n)`, so no `ε > 0` satisfies
eventually `L(n) ≥ ε * n`. -/
theorem erdos_872.parts.i_false : ¬ (type_of% _root_.Erdos872.erdos_872.parts.i) := by
  rintro ⟨ε, hε, hev⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨N₂, hN₂⟩ := F_one_little_o (ε / 2) (by linarith)
  set n := max (max N₁ N₂) 1
  have hge : ε * (n : ℝ) ≤ (_root_.Erdos872.L n : ℝ) := hN₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
  have hle1 : (_root_.Erdos872.L n : ℝ) ≤ (F n 1 : ℝ) := by exact_mod_cast L_le_F_one n
  have hle2 : (F n 1 : ℝ) ≤ (ε / 2) * (n : ℝ) := hN₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
  have hn : 1 ≤ n := le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  nlinarith

end OpenProofs.Erdos872
