/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Linmiao Xu.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib
/-!
Selected proof declarations adapted from linrock/math-proofs, erdos-107/Proofs,
commit cd3cf0b176e95209584bf35555a7c0e501255f6e.
Changes: selected the dependency closure for the general convex-polygon upper
bound, moved it into a project library namespace, and removed custom surface
syntax and diagnostic commands. Mathematical proofs retain their attribution.
-/
set_option maxHeartbeats 800000
noncomputable section
open scoped BigOperators
open Filter EuclideanGeometry Set
namespace OpenProofs.Lib.ConvexPolygons

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def NonTrilinear (A : Set Plane) : Prop :=
  ∀ ⦃x : Plane⦄, x ∈ A → ∀ ⦃y : Plane⦄, y ∈ A → ∀ ⦃z : Plane⦄, z ∈ A →
    x ≠ y → y ≠ z → x ≠ z → ¬ Collinear ℝ ({x, y, z} : Set Plane)

def ConvexIndep (S : Set Plane) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ (S \ {a})

def HasConvexNGon (n : ℕ) (P : Set Plane) : Prop :=
  ∃ S : Finset Plane, S.card = n ∧ (S : Set Plane) ⊆ P ∧ ConvexIndep (S : Set Plane)

def cardSet (n : ℕ) : Set ℕ :=
  { N | ∀ (pts : Finset Plane), pts.card = N → NonTrilinear (pts : Set Plane) → HasConvexNGon n pts }

noncomputable def f (n : ℕ) : ℕ :=
  sInf (cardSet n)

def mkPt (x y : ℝ) : Plane :=
  EuclideanSpace.single (0 : Fin 2) x + EuclideanSpace.single (1 : Fin 2) y

@[simp]
theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := by
  simp [mkPt]

@[simp]
theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := by
  simp [mkPt]

theorem cross_eq_zero_of_collinear {a b c : Plane} (h : Collinear ℝ ({a, b, c} : Set Plane)) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Plane))] at h
  rcases h with ⟨v, hv⟩
  obtain ⟨rb, hrb⟩ := hv b (by simp)
  obtain ⟨rc, hrc⟩ := hv c (by simp)
  have hb0 : b 0 = rb * v 0 + a 0 := by
    have := congrArg (fun w : Plane => w 0) hrb
    simpa using this
  have hb1 : b 1 = rb * v 1 + a 1 := by
    have := congrArg (fun w : Plane => w 1) hrb
    simpa using this
  have hc0 : c 0 = rc * v 0 + a 0 := by
    have := congrArg (fun w : Plane => w 0) hrc
    simpa using this
  have hc1 : c 1 = rc * v 1 + a 1 := by
    have := congrArg (fun w : Plane => w 1) hrc
    simpa using this
  rw [hb0, hb1, hc0, hc1]
  ring

def parabolaPt (i : ℕ) : Plane :=
  mkPt (i : ℝ) ((i : ℝ) ^ 2)

theorem parabolaPt_injective : Function.Injective parabolaPt := by
  intro i j hij
  have h0 := congrArg (fun w : Plane => w 0) hij
  simp [parabolaPt] at h0
  exact h0

def parabolaFinset (N : ℕ) : Finset Plane :=
  (Finset.range N).image parabolaPt

theorem parabolaFinset_card (N : ℕ) : (parabolaFinset N).card = N := by
  simp [parabolaFinset, Finset.card_image_of_injOn parabolaPt_injective.injOn]

theorem parabolaFinset_nonTrilinear (N : ℕ) :
    NonTrilinear ((parabolaFinset N : Finset Plane) : Set Plane) := by
  intro a ha b hb c hc hab hbc hac hcoll
  simp only [parabolaFinset, Finset.coe_image, Set.mem_image] at ha hb hc
  rcases ha with ⟨i, _, rfl⟩
  rcases hb with ⟨j, _, rfl⟩
  rcases hc with ⟨k, _, rfl⟩
  have hij : (j : ℝ) - (i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast fun h : j = i => hab (congrArg parabolaPt h.symm))
  have hjk : (k : ℝ) - (j : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast fun h : k = j => hbc (congrArg parabolaPt h.symm))
  have hik : (k : ℝ) - (i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast fun h : k = i => hac (congrArg parabolaPt h.symm))
  have hcross := cross_eq_zero_of_collinear hcoll
  simp only [parabolaPt, mkPt_zero, mkPt_one] at hcross
  have hfac : ((j : ℝ) - i) * ((k : ℝ) ^ 2 - (i : ℝ) ^ 2) -
      ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) * ((k : ℝ) - i) =
      ((j : ℝ) - i) * ((k : ℝ) - i) * ((k : ℝ) - j) := by ring
  rw [hfac] at hcross
  exact mul_ne_zero (mul_ne_zero hij hik) hjk hcross

theorem le_of_mem_cardSet {n N : ℕ} (hN : N ∈ cardSet n) : n ≤ N := by
  obtain ⟨S, hScard, hSsub, _⟩ :=
    hN (parabolaFinset N) (parabolaFinset_card N) (parabolaFinset_nonTrilinear N)
  have hle : S.card ≤ (parabolaFinset N).card :=
    Finset.card_le_card (Finset.coe_subset.mp hSsub)
  have hNcard := parabolaFinset_card N
  omega

theorem le_f_of_nonempty {n : ℕ} (hne : (cardSet n).Nonempty) : n ≤ f n :=
  le_csInf hne fun _ hN => le_of_mem_cardSet hN

theorem convexIndep_of_card_le_two {S : Finset Plane} (hcard : S.card ≤ 2) :
    ConvexIndep (S : Set Plane) := by
  intro x hx hmem
  have hsub : ((S : Set Plane) \ {x}) = ((S.erase x : Finset Plane) : Set Plane) := by
    ext y
    simp [and_comm]
  rw [hsub] at hmem
  have herase : (S.erase x).card ≤ 1 := by
    have hxS : x ∈ S := Finset.mem_coe.mp hx
    have := Finset.card_erase_of_mem hxS
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp herase with h0 | h1
  · rw [Finset.card_eq_zero.mp h0] at hmem
    simp at hmem
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
    have hy_ne : x ≠ y := by
      intro hxy
      subst hxy
      have hmem_erase : x ∈ S.erase x := hy ▸ Finset.mem_singleton_self x
      simp at hmem_erase
    rw [hy] at hmem
    simp [convexHull_singleton] at hmem
    exact hy_ne hmem

theorem convexIndep_triple_of_not_collinear {a b c : Plane}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcoll : ¬ Collinear ℝ ({a, b, c} : Set Plane)) :
    ConvexIndep ({a, b, c} : Set Plane) := by
  intro x hx hmem
  apply hcoll
  have hx_aff : x ∈ affineSpan ℝ (({a, b, c} : Set Plane) \ {x}) :=
    convexHull_subset_affineSpan _ hmem
  rw [show ({a, b, c} : Set Plane) = insert x (({a, b, c} : Set Plane) \ {x}) from
        (Set.insert_sdiff_self_of_mem hx).symm,
      collinear_insert_iff_of_mem_affineSpan hx_aff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · rw [show ({x, b, c} : Set Plane) \ {x} = ({b, c} : Set Plane) by ext; aesop]
    exact collinear_pair ℝ b c
  · rw [show ({a, x, c} : Set Plane) \ {x} = ({a, c} : Set Plane) by ext; aesop]
    exact collinear_pair ℝ a c
  · rw [show ({a, b, x} : Set Plane) \ {x} = ({a, b} : Set Plane) by ext; aesop]
    exact collinear_pair ℝ a b

theorem self_mem_cardSet_of_le_three {n : ℕ} (hn : n ≤ 3) : n ∈ cardSet n := by
  intro pts hpts hnontri
  rcases le_or_gt n 2 with hn2 | hn3
  · exact ⟨pts, hpts, subset_refl _, convexIndep_of_card_le_two (hpts ▸ hn2)⟩
  · have hn_eq : n = 3 := by omega
    subst hn_eq
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hpts
    refine ⟨{a, b, c}, by simp [hab, hac, hbc], subset_refl _, ?_⟩
    have hcoerce : (({a, b, c} : Finset Plane) : Set Plane) = ({a, b, c} : Set Plane) := by simp
    have hmem : ∀ {y : Plane}, y ∈ ({a, b, c} : Set Plane) →
        y ∈ (({a, b, c} : Finset Plane) : Set Plane) := fun h => hcoerce ▸ h
    have hnc : ¬ Collinear ℝ ({a, b, c} : Set Plane) :=
      hnontri (hmem (by simp)) (hmem (by simp)) (hmem (by simp)) hab hbc hac
    rw [hcoerce]
    exact convexIndep_triple_of_not_collinear hab hac hbc hnc

def slopeLt (a b c : Plane) : Prop :=
  (b 1 - a 1) * (c 0 - b 0) < (c 1 - b 1) * (b 0 - a 0)

def slopeGt (a b c : Plane) : Prop :=
  (c 1 - b 1) * (b 0 - a 0) < (b 1 - a 1) * (c 0 - b 0)

theorem collinear_of_cross_eq_zero {a b c : Plane} (hab : a 0 ≠ b 0)
    (hcross : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) :
    Collinear ℝ ({a, b, c} : Set Plane) := by
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Plane))]
  refine ⟨b - a, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have hba0 : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      have h0 : (p 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) = p 0 - a 0 :=
        div_mul_cancel₀ _ hba0
      linarith
    · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      have h1 : (p 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) = p 1 - a 1 := by
        rw [div_mul_eq_mul_div, div_eq_iff hba0]
        linarith
      linarith

theorem slopeLt_or_slopeGt_of_not_collinear {a b c : Plane}
    (hab : a 0 ≠ b 0) (hnc : ¬ Collinear ℝ ({a, b, c} : Set Plane)) :
    slopeLt a b c ∨ slopeGt a b c := by
  rcases lt_trichotomy ((b 1 - a 1) * (c 0 - b 0)) ((c 1 - b 1) * (b 0 - a 0)) with hlt | heq | hgt
  · exact Or.inl hlt
  · exfalso
    apply hnc
    apply collinear_of_cross_eq_zero hab
    linarith
  · exact Or.inr hgt

def IsXMonotone (P : ℕ → Plane) : Prop :=
  StrictMono (fun i => P i 0)

noncomputable def CupChainEnding (P : ℕ → Plane) (S : Finset ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, a, b => a ∈ S ∧ b ∈ S ∧ a < b
  | m + 1, b, c => b ∈ S ∧ c ∈ S ∧ b < c ∧ ∃ a, CupChainEnding P S m a b ∧ slopeLt (P a) (P b) (P c)

noncomputable def CapChainStarting (P : ℕ → Plane) (S : Finset ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, b, c => b ∈ S ∧ c ∈ S ∧ b < c
  | k + 1, a, b => a ∈ S ∧ b ∈ S ∧ a < b ∧ ∃ c, slopeGt (P a) (P b) (P c) ∧ CapChainStarting P S k b c

def HasCup (P : ℕ → Plane) (S : Finset ℕ) (m : ℕ) : Prop :=
  ∃ a b, CupChainEnding P S m a b

def HasCap (P : ℕ → Plane) (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃ b c, CapChainStarting P S k b c

theorem cupChainEnding_left_mem {P : ℕ → Plane} {S : Finset ℕ} {m a b : ℕ}
    (h : CupChainEnding P S m a b) : a ∈ S := by
  cases m with
  | zero => exact h.1
  | succ _ => exact h.1

theorem cupChainEnding_right_mem {P : ℕ → Plane} {S : Finset ℕ} {m a b : ℕ}
    (h : CupChainEnding P S m a b) : b ∈ S := by
  cases m with
  | zero => exact h.2.1
  | succ _ => exact h.2.1

theorem cupChainEnding_lt {P : ℕ → Plane} {S : Finset ℕ} {m a b : ℕ}
    (h : CupChainEnding P S m a b) : a < b := by
  cases m with
  | zero => exact h.2.2
  | succ _ => exact h.2.2.1

theorem capChainStarting_left_mem {P : ℕ → Plane} {S : Finset ℕ} {k b c : ℕ}
    (h : CapChainStarting P S k b c) : b ∈ S := by
  cases k with
  | zero => exact h.1
  | succ _ => exact h.1

theorem capChainStarting_right_mem {P : ℕ → Plane} {S : Finset ℕ} {k b c : ℕ}
    (h : CapChainStarting P S k b c) : c ∈ S := by
  cases k with
  | zero => exact h.2.1
  | succ _ => exact h.2.1

theorem capChainStarting_lt {P : ℕ → Plane} {S : Finset ℕ} {k b c : ℕ}
    (h : CapChainStarting P S k b c) : b < c := by
  cases k with
  | zero => exact h.2.2
  | succ _ => exact h.2.2.1

theorem cupChainEnding_mono {P : ℕ → Plane} {S T : Finset ℕ} (hST : S ⊆ T) :
    ∀ {m a b : ℕ}, CupChainEnding P S m a b → CupChainEnding P T m a b
  | 0, _, _, ⟨ha, hb, hab⟩ => ⟨hST ha, hST hb, hab⟩
  | _ + 1, _, _, ⟨hb, hc, hbc, a, hcup, hsl⟩ =>
      ⟨hST hb, hST hc, hbc, a, cupChainEnding_mono hST hcup, hsl⟩

theorem capChainStarting_mono {P : ℕ → Plane} {S T : Finset ℕ} (hST : S ⊆ T) :
    ∀ {k b c : ℕ}, CapChainStarting P S k b c → CapChainStarting P T k b c
  | 0, _, _, ⟨hb, hc, hbc⟩ => ⟨hST hb, hST hc, hbc⟩
  | _ + 1, _, _, ⟨ha, hb, hab, c, hsg, hcap⟩ =>
      ⟨hST ha, hST hb, hab, c, hsg, capChainStarting_mono hST hcap⟩

theorem hasCup_mono {P : ℕ → Plane} {S T : Finset ℕ} {m : ℕ}
    (hST : S ⊆ T) (h : HasCup P S m) : HasCup P T m := by
  rcases h with ⟨a, b, hab⟩
  exact ⟨a, b, cupChainEnding_mono hST hab⟩

theorem hasCap_mono {P : ℕ → Plane} {S T : Finset ℕ} {k : ℕ}
    (hST : S ⊆ T) (h : HasCap P S k) : HasCap P T k := by
  rcases h with ⟨b, c, hbc⟩
  exact ⟨b, c, capChainStarting_mono hST hbc⟩

def erdosSzekeresUpper (n : ℕ) : ℕ :=
  (2 * n - 4).choose (n - 2) + 1

def halfPlaneLe (u v c : ℝ) : Set Plane :=
  { p : Plane | u * p 0 + v * p 1 ≤ c }

theorem convex_halfPlaneLe (u v c : ℝ) : Convex ℝ (halfPlaneLe u v c) := by
  intro x hx y hy a b ha hb hab
  change u * x 0 + v * x 1 ≤ c at hx
  change u * y 0 + v * y 1 ≤ c at hy
  change u * (a • x + b • y) 0 + v * (a • x + b • y) 1 ≤ c
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
  rw [h0, h1]
  have hax : a * (u * x 0 + v * x 1) ≤ a * c := mul_le_mul_of_nonneg_left hx ha
  have hby : b * (u * y 0 + v * y 1) ≤ b * c := mul_le_mul_of_nonneg_left hy hb
  have hc : a * c + b * c = c := by linear_combination c * hab
  linarith

theorem convexHull_subset_halfPlaneLe {u v c : ℝ} {S : Set Plane}
    (hS : ∀ y ∈ S, u * y 0 + v * y 1 ≤ c) :
    convexHull ℝ S ⊆ halfPlaneLe u v c :=
  convexHull_min hS (convex_halfPlaneLe u v c)

theorem not_mem_convexHull_of_strict_linear_sep {u v c : ℝ} {S : Set Plane} {x : Plane}
    (hS : ∀ y ∈ S, u * y 0 + v * y 1 ≤ c)
    (hx : c < u * x 0 + v * x 1) :
    x ∉ convexHull ℝ S := by
  intro hmem
  have hle : u * x 0 + v * x 1 ≤ c := convexHull_subset_halfPlaneLe hS hmem
  linarith

theorem convexIndep_of_pointwise_strict_sep {S : Set Plane}
    (hsep : ∀ x ∈ S, ∃ u v c : ℝ,
      (∀ y ∈ S \ {x}, u * y 0 + v * y 1 ≤ c) ∧ c < u * x 0 + v * x 1) :
    ConvexIndep S := by
  intro x hx
  rcases hsep x hx with ⟨u, v, c, hle, hlt⟩
  exact not_mem_convexHull_of_strict_linear_sep hle hlt

theorem xMonotone_ne_of_lt {P : ℕ → Plane} (hmono : IsXMonotone P) {i j : ℕ} (hij : i < j) :
    P i ≠ P j := by
  intro h
  have h0 := congrArg (fun w : Plane => w 0) h
  exact (ne_of_lt (hmono hij)) h0

theorem f_le_erdosSzekeresUpper_of_mem_cardSet {n : ℕ}
    (hmem : erdosSzekeresUpper n ∈ cardSet n) :
    f n ≤ erdosSzekeresUpper n :=
  Nat.sInf_le hmem

def lineSide (p q r : Plane) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

def lineNormX (p q : Plane) : ℝ :=
  -(q 1 - p 1)

def lineNormY (p q : Plane) : ℝ :=
  q 0 - p 0

def lineConst (p q : Plane) : ℝ :=
  p 1 * q 0 - p 0 * q 1

theorem lineSide_self_left (p q : Plane) : lineSide p q p = 0 := by
  dsimp [lineSide]
  ring

theorem lineSide_self_right (p q : Plane) : lineSide p q q = 0 := by
  dsimp [lineSide]
  ring

theorem lineSide_swap_left (p q r : Plane) : lineSide q p r = - lineSide p q r := by
  dsimp [lineSide]
  ring

theorem lineSide_affine_decomp (p q r : Plane) :
    lineNormX p q * r 0 + lineNormY p q * r 1 = lineConst p q + lineSide p q r := by
  dsimp [lineNormX, lineNormY, lineConst, lineSide]
  ring

theorem collinear_of_lineSide_eq_zero {p q r : Plane} (h : lineSide p q r = 0) :
    Collinear ℝ ({p, q, r} : Set Plane) := by
  by_cases hpq0 : p 0 = q 0
  · by_cases hpq1 : p 1 = q 1
    · have hpq : p = q := by
        ext i
        fin_cases i
        · exact hpq0
        · exact hpq1
      subst hpq
      have hpair : ({p, p, r} : Set Plane) = ({p, r} : Set Plane) := by ext; simp
      rw [hpair]
      exact collinear_pair ℝ p r
    · rw [collinear_iff_of_mem (by simp : p ∈ ({p, q, r} : Set Plane))]
      refine ⟨q - p, fun x hx => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have hqp1 : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq1)
      have hr0 : r 0 = p 0 := by
        dsimp [lineSide] at h
        have h0 : q 0 - p 0 = 0 := by linarith
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
        rcases mul_eq_zero.mp h with h1 | h2
        · exact False.elim (hqp1 h1)
        · linarith
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul]
          have hsub0 : q 0 - p 0 = 0 := by linarith
          rw [hsub0, mul_zero, zero_add]
          linarith
        · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul]
          have hmul : (x 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) = x 1 - p 1 :=
            div_mul_cancel₀ _ hqp1
          linarith
  · exact collinear_of_cross_eq_zero hpq0 h

theorem slopeLt_iff_lineSide_pos (a b c : Plane) :
    slopeLt a b c ↔ 0 < lineSide a b c := by
  dsimp [slopeLt, lineSide]
  constructor <;> intro h <;> linarith

theorem slopeGt_iff_lineSide_neg (a b c : Plane) :
    slopeGt a b c ↔ lineSide a b c < 0 := by
  dsimp [slopeGt, lineSide]
  constructor <;> intro h <;> linarith

theorem lineSide_four_step_syzygy_left (a b c d : Plane) :
    (c 0 - b 0) * lineSide a b d =
      (d 0 - b 0) * lineSide a b c + (b 0 - a 0) * lineSide b c d := by
  dsimp [lineSide]
  ring

theorem lineSide_four_step_syzygy_right (a b c d : Plane) :
    (c 0 - b 0) * lineSide a c d =
      (d 0 - c 0) * lineSide a b c + (c 0 - a 0) * lineSide b c d := by
  dsimp [lineSide]
  ring

theorem slopeLt_trans_left_and_right {a b c d : Plane}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h₁ : slopeLt a b c) (h₂ : slopeLt b c d) :
    slopeLt a b d ∧ slopeLt a c d := by
  rw [slopeLt_iff_lineSide_pos] at h₁ h₂ ⊢
  rw [slopeLt_iff_lineSide_pos]
  have hcb : 0 < c 0 - b 0 := sub_pos.mpr hbc
  have hdb : 0 < d 0 - b 0 := by linarith
  have hba : 0 < b 0 - a 0 := sub_pos.mpr hab
  have hdc : 0 < d 0 - c 0 := sub_pos.mpr hcd
  have hca : 0 < c 0 - a 0 := by linarith
  have hsyz₁ := lineSide_four_step_syzygy_left a b c d
  have hsyz₂ := lineSide_four_step_syzygy_right a b c d
  have hpos₁ : 0 < (c 0 - b 0) * lineSide a b d := by
    rw [hsyz₁]
    positivity
  have hpos₂ : 0 < (c 0 - b 0) * lineSide a c d := by
    rw [hsyz₂]
    positivity
  exact ⟨pos_of_mul_pos_right hpos₁ (le_of_lt hcb),
    pos_of_mul_pos_right hpos₂ (le_of_lt hcb)⟩

theorem slopeGt_trans_left_and_right {a b c d : Plane}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h₁ : slopeGt a b c) (h₂ : slopeGt b c d) :
    slopeGt a b d ∧ slopeGt a c d := by
  rw [slopeGt_iff_lineSide_neg] at h₁ h₂ ⊢
  rw [slopeGt_iff_lineSide_neg]
  have hcb : 0 < c 0 - b 0 := sub_pos.mpr hbc
  have hdb : 0 < d 0 - b 0 := by linarith
  have hba : 0 < b 0 - a 0 := sub_pos.mpr hab
  have hdc : 0 < d 0 - c 0 := sub_pos.mpr hcd
  have hca : 0 < c 0 - a 0 := by linarith
  have hsyz₁ := lineSide_four_step_syzygy_left a b c d
  have hsyz₂ := lineSide_four_step_syzygy_right a b c d
  have hneg₁ : (c 0 - b 0) * lineSide a b d < 0 := by rw [hsyz₁]; nlinarith
  have hneg₂ : (c 0 - b 0) * lineSide a c d < 0 := by rw [hsyz₂]; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

def IsCupSet (P : ℕ → Plane) (C : Finset ℕ) : Prop :=
  ∀ ⦃x y z : ℕ⦄, x ∈ C → y ∈ C → z ∈ C → x < y → y < z → 0 < lineSide (P x) (P y) (P z)

def IsCapSet (P : ℕ → Plane) (C : Finset ℕ) : Prop :=
  ∀ ⦃x y z : ℕ⦄, x ∈ C → y ∈ C → z ∈ C → x < y → y < z → lineSide (P x) (P y) (P z) < 0

theorem isCupSet_pair (P : ℕ → Plane) (a b : ℕ) : IsCupSet P ({a, b} : Finset ℕ) := by
  intro x y z hx hy hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> omega

theorem isCapSet_pair (P : ℕ → Plane) (b c : ℕ) : IsCapSet P ({b, c} : Finset ℕ) := by
  intro x y z hx hy hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> omega

theorem isCupSet_insert_right {P : ℕ → Plane} (hmono : IsXMonotone P) {C : Finset ℕ} {a b c : ℕ}
    (haC : a ∈ C) (hbC : b ∈ C) (hab : a < b) (hbc : b < c)
    (hle_b : ∀ x ∈ C, x ≤ b) (hle_a : ∀ x ∈ C, x < b → x ≤ a)
    (hcup : IsCupSet P C) (hturn : slopeLt (P a) (P b) (P c)) :
    IsCupSet P (insert c C) := by
  have h_ubc : ∀ u ∈ C, u < b → slopeLt (P u) (P b) (P c) := by
    intro u hu hub
    have hua : u ≤ a := hle_a u hu hub
    rcases lt_or_eq_of_le hua with hlt | rfl
    · have huab : slopeLt (P u) (P a) (P b) :=
        (slopeLt_iff_lineSide_pos _ _ _).mpr (hcup hu haC hbC hlt hab)
      exact (slopeLt_trans_left_and_right (hmono hlt) (hmono hab) (hmono hbc) huab hturn).2
    · exact hturn
  intro x y z hx hy hz hxy hyz
  have hxC : x ∈ C := by
    rcases Finset.mem_insert.mp hx with rfl | hxC
    · exfalso
      rcases Finset.mem_insert.mp hz with rfl | hzC
      · omega
      · have := hle_b z hzC; omega
    · exact hxC
  have hyC : y ∈ C := by
    rcases Finset.mem_insert.mp hy with rfl | hyC
    · exfalso
      rcases Finset.mem_insert.mp hz with rfl | hzC
      · omega
      · have := hle_b z hzC; omega
    · exact hyC
  rcases Finset.mem_insert.mp hz with hzc | hzC
  · rw [hzc]
    have hyb : y ≤ b := hle_b y hyC
    rcases lt_or_eq_of_le hyb with hyb_lt | rfl
    · have hxyb : slopeLt (P x) (P y) (P b) :=
        (slopeLt_iff_lineSide_pos _ _ _).mpr (hcup hxC hyC hbC hxy hyb_lt)
      have hybc : slopeLt (P y) (P b) (P c) := h_ubc y hyC hyb_lt
      have hxyc : slopeLt (P x) (P y) (P c) :=
        (slopeLt_trans_left_and_right (hmono hxy) (hmono hyb_lt) (hmono hbc) hxyb hybc).1
      exact (slopeLt_iff_lineSide_pos _ _ _).mp hxyc
    · exact (slopeLt_iff_lineSide_pos _ _ _).mp (h_ubc x hxC hxy)
  · exact hcup hxC hyC hzC hxy hyz

theorem isCapSet_insert_left {P : ℕ → Plane} (hmono : IsXMonotone P) {C : Finset ℕ} {a b c : ℕ}
    (hbC : b ∈ C) (hcC : c ∈ C) (hab : a < b) (hbc : b < c)
    (hge_b : ∀ x ∈ C, b ≤ x) (hge_c : ∀ x ∈ C, b < x → c ≤ x)
    (hcap : IsCapSet P C) (hturn : slopeGt (P a) (P b) (P c)) :
    IsCapSet P (insert a C) := by
  have h_abw : ∀ w ∈ C, b < w → slopeGt (P a) (P b) (P w) := by
    intro w hw hbw
    have hcw : c ≤ w := hge_c w hw hbw
    rcases lt_or_eq_of_le hcw with hlt | rfl
    · have hbcw : slopeGt (P b) (P c) (P w) :=
        (slopeGt_iff_lineSide_neg _ _ _).mpr (hcap hbC hcC hw hbc hlt)
      exact (slopeGt_trans_left_and_right (hmono hab) (hmono hbc) (hmono hlt) hturn hbcw).1
    · exact hturn
  intro x y z hx hy hz hxy hyz
  have hzC : z ∈ C := by
    rcases Finset.mem_insert.mp hz with rfl | hzC
    · exfalso
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · omega
      · have := hge_b x hxC; omega
    · exact hzC
  have hyC : y ∈ C := by
    rcases Finset.mem_insert.mp hy with rfl | hyC
    · exfalso
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · omega
      · have := hge_b x hxC; omega
    · exact hyC
  rcases Finset.mem_insert.mp hx with hxa | hxC
  · rw [hxa]
    have hby : b ≤ y := hge_b y hyC
    rcases lt_or_eq_of_le hby with hby_lt | rfl
    · have haby : slopeGt (P a) (P b) (P y) := h_abw y hyC hby_lt
      have hbyz : slopeGt (P b) (P y) (P z) :=
        (slopeGt_iff_lineSide_neg _ _ _).mpr (hcap hbC hyC hzC hby_lt hyz)
      have hayz : slopeGt (P a) (P y) (P z) :=
        (slopeGt_trans_left_and_right (hmono hab) (hmono hby_lt) (hmono hyz) haby hbyz).2
      exact (slopeGt_iff_lineSide_neg _ _ _).mp hayz
    · exact (slopeGt_iff_lineSide_neg _ _ _).mp (h_abw z hzC hyz)
  · exact hcap hxC hyC hzC hxy hyz

theorem isCupSet_skipped_chord_sep {P : ℕ → Plane} {C : Finset ℕ} (hcup : IsCupSet P C)
    {l v r : ℕ} (hlC : l ∈ C) (hvC : v ∈ C) (hrC : r ∈ C)
    (hlv : l < v) (hvr : v < r) (hgap : ∀ z ∈ C, z ≠ v → z ≤ l ∨ r ≤ z) :
    (∀ z ∈ C, z ≠ v → lineSide (P r) (P l) (P z) ≤ 0) ∧ 0 < lineSide (P r) (P l) (P v) := by
  have hlr : l < r := lt_trans hlv hvr
  refine ⟨?_, ?_⟩
  · intro z hzC hzv
    rcases hgap z hzC hzv with hzl | hrz
    · rcases lt_or_eq_of_le hzl with hlt | rfl
      · have hpos : 0 < lineSide (P z) (P l) (P r) := hcup hzC hlC hrC hlt hlr
        have hrel : lineSide (P r) (P l) (P z) = - lineSide (P z) (P l) (P r) := by
          dsimp [lineSide]; ring
        linarith
      · rw [lineSide_self_right]
    · rcases lt_or_eq_of_le hrz with hlt | rfl
      · have hpos : 0 < lineSide (P l) (P r) (P z) := hcup hlC hrC hzC hlr hlt
        have hrel : lineSide (P r) (P l) (P z) = - lineSide (P l) (P r) (P z) :=
          lineSide_swap_left _ _ _
        linarith
      · rw [lineSide_self_left]
  · have hpos : 0 < lineSide (P l) (P v) (P r) := hcup hlC hvC hrC hlv hvr
    have hrel : lineSide (P r) (P l) (P v) = lineSide (P l) (P v) (P r) := by
      dsimp [lineSide]; ring
    linarith

theorem isCapSet_skipped_chord_sep {P : ℕ → Plane} {C : Finset ℕ} (hcap : IsCapSet P C)
    {l v r : ℕ} (hlC : l ∈ C) (hvC : v ∈ C) (hrC : r ∈ C)
    (hlv : l < v) (hvr : v < r) (hgap : ∀ z ∈ C, z ≠ v → z ≤ l ∨ r ≤ z) :
    (∀ z ∈ C, z ≠ v → lineSide (P l) (P r) (P z) ≤ 0) ∧ 0 < lineSide (P l) (P r) (P v) := by
  have hlr : l < r := lt_trans hlv hvr
  refine ⟨?_, ?_⟩
  · intro z hzC hzv
    rcases hgap z hzC hzv with hzl | hrz
    · rcases lt_or_eq_of_le hzl with hlt | rfl
      · have hneg : lineSide (P z) (P l) (P r) < 0 := hcap hzC hlC hrC hlt hlr
        have hrel : lineSide (P l) (P r) (P z) = lineSide (P z) (P l) (P r) := by
          dsimp [lineSide]; ring
        linarith
      · rw [lineSide_self_left]
    · rcases lt_or_eq_of_le hrz with hlt | rfl
      · exact le_of_lt (hcap hlC hrC hzC hlr hlt)
      · rw [lineSide_self_right]
  · have hneg : lineSide (P l) (P v) (P r) < 0 := hcap hlC hvC hrC hlv hvr
    have hrel : lineSide (P l) (P r) (P v) = - lineSide (P l) (P v) (P r) := by
      dsimp [lineSide]; ring
    linarith

theorem convexIndep_of_isCupSet {P : ℕ → Plane} (hmono : IsXMonotone P) {C : Finset ℕ}
    (hcup : IsCupSet P C) : ConvexIndep (P '' (C : Set ℕ)) := by
  apply convexIndep_of_pointwise_strict_sep
  rintro x ⟨v, hvC_coe, rfl⟩
  have hvC : v ∈ C := hvC_coe
  let L := C.filter (fun z => z < v)
  let R := C.filter (fun z => v < z)
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · let l := L.max' hL
      let r := R.min' hR
      have hlL : l ∈ L := Finset.max'_mem L hL
      have hrR : r ∈ R := Finset.min'_mem R hR
      have hlC : l ∈ C := (Finset.mem_filter.mp hlL).1
      have hlv : l < v := (Finset.mem_filter.mp hlL).2
      have hrC : r ∈ C := (Finset.mem_filter.mp hrR).1
      have hvr : v < r := (Finset.mem_filter.mp hrR).2
      have hgap : ∀ z ∈ C, z ≠ v → z ≤ l ∨ r ≤ z := by
        intro z hzC hzv
        rcases lt_or_gt_of_ne hzv with hlt | hgt
        · left
          exact Finset.le_max' L z (Finset.mem_filter.mpr ⟨hzC, hlt⟩)
        · right
          exact Finset.min'_le R z (Finset.mem_filter.mpr ⟨hzC, hgt⟩)
      obtain ⟨h_le, h_pos⟩ := isCupSet_skipped_chord_sep hcup hlC hvC hrC hlv hvr hgap
      refine ⟨lineNormX (P r) (P l), lineNormY (P r) (P l), lineConst (P r) (P l), ?_, ?_⟩
      · rintro y ⟨⟨z, hzC_coe, rfl⟩, hy_ne⟩
        have hzv : z ≠ v := fun h => hy_ne (congrArg P h)
        have h_side := h_le z hzC_coe hzv
        rw [lineSide_affine_decomp]
        linarith
      · rw [lineSide_affine_decomp]
        linarith
    · let l := L.max' hL
      have hlL : l ∈ L := Finset.max'_mem L hL
      have hlv : l < v := (Finset.mem_filter.mp hlL).2
      have hxlv : P l 0 < P v 0 := hmono hlv
      refine ⟨1, 0, P l 0, ?_, by linarith⟩
      rintro y ⟨⟨z, hzC_coe, rfl⟩, hy_ne⟩
      have hzv : z ≠ v := fun h => hy_ne (congrArg P h)
      rcases lt_or_gt_of_ne hzv with hlt | hgt
      · have hzl : z ≤ l := Finset.le_max' L z (Finset.mem_filter.mpr ⟨hzC_coe, hlt⟩)
        have hxz : P z 0 ≤ P l 0 := hmono.monotone hzl
        linarith
      · exfalso
        exact hR ⟨z, Finset.mem_filter.mpr ⟨hzC_coe, hgt⟩⟩
  · by_cases hR : R.Nonempty
    · let r := R.min' hR
      have hrR : r ∈ R := Finset.min'_mem R hR
      have hvr : v < r := (Finset.mem_filter.mp hrR).2
      have hxvr : P v 0 < P r 0 := hmono hvr
      refine ⟨-1, 0, -P r 0, ?_, by linarith⟩
      rintro y ⟨⟨z, hzC_coe, rfl⟩, hy_ne⟩
      have hzv : z ≠ v := fun h => hy_ne (congrArg P h)
      rcases lt_or_gt_of_ne hzv with hlt | hgt
      · exfalso
        exact hL ⟨z, Finset.mem_filter.mpr ⟨hzC_coe, hlt⟩⟩
      · have hrz : r ≤ z := Finset.min'_le R z (Finset.mem_filter.mpr ⟨hzC_coe, hgt⟩)
        have hxz : P r 0 ≤ P z 0 := hmono.monotone hrz
        linarith
    · refine ⟨0, 0, -1, ?_, by linarith⟩
      rintro y ⟨⟨z, hzC_coe, rfl⟩, hy_ne⟩
      have hzv : z ≠ v := fun h => hy_ne (congrArg P h)
      rcases lt_or_gt_of_ne hzv with hlt | hgt
      · exfalso
        exact hL ⟨z, Finset.mem_filter.mpr ⟨hzC_coe, hlt⟩⟩
      · exfalso
        exact hR ⟨z, Finset.mem_filter.mpr ⟨hzC_coe, hgt⟩⟩

theorem convexIndep_of_isCapSet {P : ℕ → Plane} (hmono : IsXMonotone P) {C : Finset ℕ}
    (hcap : IsCapSet P C) : ConvexIndep (P '' (C : Set ℕ)) := by
  apply convexIndep_of_pointwise_strict_sep
  rintro x ⟨v, hvC_coe, rfl⟩
  have hvC : v ∈ C := hvC_coe
  let L := C.filter (fun z => z < v)
  let R := C.filter (fun z => v < z)
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · let l := L.max' hL
      let r := R.min' hR
      have hlL : l ∈ L := Finset.max'_mem L hL
      have hrR : r ∈ R := Finset.min'_mem R hR
      have hlC : l ∈ C := (Finset.mem_filter.mp hlL).1
      have hlv : l < v := (Finset.mem_filter.mp hlL).2
      have hrC : r ∈ C := (Finset.mem_filter.mp hrR).1
      have hvr : v < r := (Finset.mem_filter.mp hrR).2
      have hgap : ∀ z ∈ C, z ≠ v → z ≤ l ∨ r ≤ z := by
        intro z hzC hzv
        rcases lt_or_gt_of_ne hzv with hlt | hgt
        · left
          exact Finset.le_max' L z (Finset.mem_filter.mpr ⟨hzC, hlt⟩)
        · right
          exact Finset.min'_le R z (Finset.mem_filter.mpr ⟨hzC, hgt⟩)
      obtain ⟨h_le, h_pos⟩ := isCapSet_skipped_chord_sep hcap hlC hvC hrC hlv hvr hgap
      refine ⟨lineNormX (P l) (P r), lineNormY (P l) (P r), lineConst (P l) (P r), ?_, ?_⟩
      · rintro y ⟨⟨z, hzC_coe, rfl⟩, hy_ne⟩
        have hzv : z ≠ v := fun h => hy_ne (congrArg P h)
        have h_side := h_le z hzC_coe hzv
        rw [lineSide_affine_decomp]
        linarith
      · rw [lineSide_affine_decomp]
        linarith
    · let l := L.max' hL
      have hlL : l ∈ L := Finset.max'_mem L hL
      have hlv : l < v := (Finset.mem_filter.mp hlL).2
      have hxlv : P l 0 < P v 0 := hmono hlv
      refine ⟨1, 0, P l 0, ?_, by linarith⟩
      rintro y ⟨⟨z, hzC_coe, rfl⟩, hy_ne⟩
      have hzv : z ≠ v := fun h => hy_ne (congrArg P h)
      rcases lt_or_gt_of_ne hzv with hlt | hgt
      · have hzl : z ≤ l := Finset.le_max' L z (Finset.mem_filter.mpr ⟨hzC_coe, hlt⟩)
        have hxz : P z 0 ≤ P l 0 := hmono.monotone hzl
        linarith
      · exfalso
        exact hR ⟨z, Finset.mem_filter.mpr ⟨hzC_coe, hgt⟩⟩
  · by_cases hR : R.Nonempty
    · let r := R.min' hR
      have hrR : r ∈ R := Finset.min'_mem R hR
      have hvr : v < r := (Finset.mem_filter.mp hrR).2
      have hxvr : P v 0 < P r 0 := hmono hvr
      refine ⟨-1, 0, -P r 0, ?_, by linarith⟩
      rintro y ⟨⟨z, hzC_coe, rfl⟩, hy_ne⟩
      have hzv : z ≠ v := fun h => hy_ne (congrArg P h)
      rcases lt_or_gt_of_ne hzv with hlt | hgt
      · exfalso
        exact hL ⟨z, Finset.mem_filter.mpr ⟨hzC_coe, hlt⟩⟩
      · have hrz : r ≤ z := Finset.min'_le R z (Finset.mem_filter.mpr ⟨hzC_coe, hgt⟩)
        have hxz : P r 0 ≤ P z 0 := hmono.monotone hrz
        linarith
    · refine ⟨0, 0, -1, ?_, by linarith⟩
      rintro y ⟨⟨z, hzC_coe, rfl⟩, hy_ne⟩
      have hzv : z ≠ v := fun h => hy_ne (congrArg P h)
      rcases lt_or_gt_of_ne hzv with hlt | hgt
      · exfalso
        exact hL ⟨z, Finset.mem_filter.mpr ⟨hzC_coe, hlt⟩⟩
      · exfalso
        exact hR ⟨z, Finset.mem_filter.mpr ⟨hzC_coe, hgt⟩⟩

theorem cupChainEnding_exists_isCupSet {P : ℕ → Plane} (hmono : IsXMonotone P) {S : Finset ℕ} :
    ∀ {m a b : ℕ}, CupChainEnding P S m a b →
      ∃ C : Finset ℕ, C ⊆ S ∧ C.card = m + 2 ∧ a ∈ C ∧ b ∈ C ∧
        (∀ x ∈ C, x ≤ b) ∧ (∀ x ∈ C, x < b → x ≤ a) ∧ IsCupSet P C
  | 0, a, b, ⟨ha, hb, hab⟩ => by
      refine ⟨{a, b}, ?_, ?_, by simp, by simp, ?_, ?_, isCupSet_pair P a b⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · have hne : a ≠ b := ne_of_lt hab
        simp [hne]
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
      · intro x hx hxb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
  | _ + 1, b, c, ⟨_, hc, hbc, a, hcup, hsl⟩ => by
      obtain ⟨C₀, hC₀sub, hC₀card, haC₀, hbC₀, hC₀le_b, hC₀le_a, hC₀cup⟩ :=
        cupChainEnding_exists_isCupSet hmono hcup
      have hab : a < b := cupChainEnding_lt hcup
      have hc_not_mem : c ∉ C₀ := fun hcC₀ => by
        have := hC₀le_b c hcC₀
        omega
      refine ⟨insert c C₀, ?_, ?_, by simp [hbC₀], by simp, ?_, ?_,
        isCupSet_insert_right hmono haC₀ hbC₀ hab hbc hC₀le_b hC₀le_a hC₀cup hsl⟩
      · exact Finset.insert_subset_iff.mpr ⟨hc, hC₀sub⟩
      · rw [Finset.card_insert_of_notMem hc_not_mem, hC₀card]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx₀
        · exact le_rfl
        · exact le_trans (hC₀le_b x hx₀) (le_of_lt hbc)
      · intro x hx hxc
        rcases Finset.mem_insert.mp hx with rfl | hx₀
        · omega
        · exact hC₀le_b x hx₀

theorem capChainStarting_exists_isCapSet {P : ℕ → Plane} (hmono : IsXMonotone P) {S : Finset ℕ} :
    ∀ {k b c : ℕ}, CapChainStarting P S k b c →
      ∃ C : Finset ℕ, C ⊆ S ∧ C.card = k + 2 ∧ b ∈ C ∧ c ∈ C ∧
        (∀ x ∈ C, b ≤ x) ∧ (∀ x ∈ C, b < x → c ≤ x) ∧ IsCapSet P C
  | 0, b, c, ⟨hb, hc, hbc⟩ => by
      refine ⟨{b, c}, ?_, ?_, by simp, by simp, ?_, ?_, isCapSet_pair P b c⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · have hne : b ≠ c := ne_of_lt hbc
        simp [hne]
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
      · intro x hx hbx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
  | _ + 1, a, b, ⟨ha, _, hab, c, hsg, hcap⟩ => by
      obtain ⟨C₀, hC₀sub, hC₀card, hbC₀, hcC₀, hC₀ge_b, hC₀ge_c, hC₀cap⟩ :=
        capChainStarting_exists_isCapSet hmono hcap
      have hbc : b < c := capChainStarting_lt hcap
      have ha_not_mem : a ∉ C₀ := fun haC₀ => by
        have := hC₀ge_b a haC₀
        omega
      refine ⟨insert a C₀, ?_, ?_, by simp, by simp [hbC₀], ?_, ?_,
        isCapSet_insert_left hmono hbC₀ hcC₀ hab hbc hC₀ge_b hC₀ge_c hC₀cap hsg⟩
      · exact Finset.insert_subset_iff.mpr ⟨ha, hC₀sub⟩
      · rw [Finset.card_insert_of_notMem ha_not_mem, hC₀card]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx₀
        · exact le_rfl
        · exact le_trans (le_of_lt hab) (hC₀ge_b x hx₀)
      · intro x hx hax
        rcases Finset.mem_insert.mp hx with rfl | hx₀
        · omega
        · exact hC₀ge_b x hx₀

theorem xMonotone_injective {P : ℕ → Plane} (hmono : IsXMonotone P) :
    Function.Injective P := by
  intro i j hij
  have h0 : P i 0 = P j 0 := congrArg (fun w : Plane => w 0) hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := hmono hlt; linarith
  · rfl
  · have := hmono hgt; linarith

theorem hasConvexNGon_of_hasCup {P : ℕ → Plane} {S : Finset ℕ} {m : ℕ}
    (hmono : IsXMonotone P) (hcup : HasCup P S m) :
    HasConvexNGon (m + 2) (P '' (S : Set ℕ)) := by
  rcases hcup with ⟨a, b, hab⟩
  obtain ⟨C, hCS, hCcard, _, _, _, _, hCcup⟩ := cupChainEnding_exists_isCupSet hmono hab
  refine ⟨C.image P, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective C (xMonotone_injective hmono), hCcard]
  · rw [Finset.coe_image]
    exact Set.image_mono (Finset.coe_subset.mpr hCS)
  · rw [Finset.coe_image]
    exact convexIndep_of_isCupSet hmono hCcup

theorem hasConvexNGon_of_hasCap {P : ℕ → Plane} {S : Finset ℕ} {k : ℕ}
    (hmono : IsXMonotone P) (hcap : HasCap P S k) :
    HasConvexNGon (k + 2) (P '' (S : Set ℕ)) := by
  rcases hcap with ⟨b, c, hbc⟩
  obtain ⟨C, hCS, hCcard, _, _, _, _, hCcap⟩ := capChainStarting_exists_isCapSet hmono hbc
  refine ⟨C.image P, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective C (xMonotone_injective hmono), hCcard]
  · rw [Finset.coe_image]
    exact Set.image_mono (Finset.coe_subset.mpr hCS)
  · rw [Finset.coe_image]
    exact convexIndep_of_isCapSet hmono hCcap

theorem hasConvexNGon_of_hasCup_or_hasCap {P : ℕ → Plane} {S : Finset ℕ} {k : ℕ}
    (hmono : IsXMonotone P) (hk : 2 ≤ k)
    (h : HasCup P S (k - 2) ∨ HasCap P S (k - 2)) :
    HasConvexNGon k (P '' (S : Set ℕ)) := by
  have hk_eq : k - 2 + 2 = k := Nat.sub_add_cancel hk
  rcases h with hcup | hcap
  · rw [← hk_eq]
    exact hasConvexNGon_of_hasCup hmono hcup
  · rw [← hk_eq]
    exact hasConvexNGon_of_hasCap hmono hcap

def shearPt (m : ℝ) (p : Plane) : Plane :=
  mkPt (p 0 + m * p 1) (p 1)

@[simp]
theorem shearPt_zero (m : ℝ) (p : Plane) : shearPt m p 0 = p 0 + m * p 1 := by
  simp [shearPt]

theorem shearPt_neg_cancel (m : ℝ) (p : Plane) : shearPt (-m) (shearPt m p) = p := by
  ext i; fin_cases i
  · simp [shearPt]
  · simp [shearPt]

theorem shearPt_injective (m : ℝ) : Function.Injective (shearPt m) := by
  intro p q hpq
  have h := congrArg (shearPt (-m)) hpq
  simpa [shearPt_neg_cancel] using h

theorem lineSide_shearPt (m : ℝ) (p q r : Plane) :
    lineSide (shearPt m p) (shearPt m q) (shearPt m r) = lineSide p q r := by
  dsimp [lineSide, shearPt]
  simp only [mkPt_zero, mkPt_one]
  ring

theorem collinear_shearPt_iff (m : ℝ) (p q r : Plane) :
    Collinear ℝ ({shearPt m p, shearPt m q, shearPt m r} : Set Plane) ↔
      Collinear ℝ ({p, q, r} : Set Plane) := by
  constructor
  · intro h
    apply collinear_of_lineSide_eq_zero
    rw [← lineSide_shearPt m]
    exact cross_eq_zero_of_collinear h
  · intro h
    apply collinear_of_lineSide_eq_zero
    rw [lineSide_shearPt m]
    exact cross_eq_zero_of_collinear h

theorem nonTrilinear_image_shearPt {A : Set Plane} (m : ℝ) (hA : NonTrilinear A) :
    NonTrilinear (shearPt m '' A) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz hxz
  have hxy' : x ≠ y := fun h => hxy (congrArg (shearPt m) h)
  have hyz' : y ≠ z := fun h => hyz (congrArg (shearPt m) h)
  have hxz' : x ≠ z := fun h => hxz (congrArg (shearPt m) h)
  rw [collinear_shearPt_iff]
  exact hA hx hy hz hxy' hyz' hxz'

def shearLinearMap (m : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun := shearPt m
  map_add' p q := by
    ext i; fin_cases i
    · simp [shearPt]; ring
    · simp [shearPt]
  map_smul' c p := by
    ext i; fin_cases i
    · simp [shearPt]; ring
    · simp [shearPt]

theorem image_shearPt_convexHull (m : ℝ) (s : Set Plane) :
    shearPt m '' convexHull ℝ s = convexHull ℝ (shearPt m '' s) :=
  LinearMap.image_convexHull (shearLinearMap m) s

theorem convexIndep_image_shearPt {S : Set Plane} (m : ℝ) (hS : ConvexIndep S) :
    ConvexIndep (shearPt m '' S) := by
  rintro _ ⟨a, ha, rfl⟩ hmem
  have hdiff : (shearPt m '' S) \ {shearPt m a} = shearPt m '' (S \ {a}) :=
    (Set.image_sdiff (shearPt_injective m) S {a}).symm ▸ by simp
  rw [hdiff, ← image_shearPt_convexHull] at hmem
  rcases hmem with ⟨b, hb, hba⟩
  have hab : b = a := shearPt_injective m hba
  subst hab
  exact hS b ha hb

theorem hasConvexNGon_image_shearPt_iff (m : ℝ) (n : ℕ) (A : Set Plane) :
    HasConvexNGon n (shearPt m '' A) ↔ HasConvexNGon n A := by
  constructor
  · rintro ⟨T, hTcard, hTsub, hTconv⟩
    refine ⟨T.image (shearPt (-m)), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (shearPt_injective (-m)), hTcard]
    · intro x hx
      rw [Finset.coe_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rcases hTsub hy with ⟨z, hz, rfl⟩
      simpa [shearPt_neg_cancel] using hz
    · rw [Finset.coe_image]
      exact convexIndep_image_shearPt (-m) hTconv
  · rintro ⟨S, hScard, hSsub, hSconv⟩
    refine ⟨S.image (shearPt m), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (shearPt_injective m), hScard]
    · rw [Finset.coe_image]
      exact Set.image_mono hSsub
    · rw [Finset.coe_image]
      exact convexIndep_image_shearPt m hSconv

def avoidFinsetReal (B : Finset ℝ) : ℝ :=
  if h : B.Nonempty then B.max' h + 1 else 0

theorem avoidFinsetReal_not_mem (B : Finset ℝ) : avoidFinsetReal B ∉ B := by
  dsimp [avoidFinsetReal]
  split_ifs with h
  · intro hmem
    have hle := Finset.le_max' B (B.max' h + 1) hmem
    linarith
  · intro hmem
    exact h ⟨0, hmem⟩

def forbiddenShearSlopes (pts : Finset Plane) : Finset ℝ :=
  (pts ×ˢ pts).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))

def goodShearSlope (pts : Finset Plane) : ℝ :=
  avoidFinsetReal (forbiddenShearSlopes pts)

theorem shearPt_x_injOn_goodShearSlope (pts : Finset Plane) :
    Set.InjOn (fun p => shearPt (goodShearSlope pts) p 0) (pts : Set Plane) := by
  intro p hp q hq heq
  simp only [shearPt_zero] at heq
  by_cases hpq1 : p 1 = q 1
  · have hpq0 : p 0 = q 0 := by rw [hpq1] at heq; linarith
    ext i; fin_cases i
    · exact hpq0
    · exact hpq1
  · exfalso
    have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hpq1
    have hm : goodShearSlope pts = (q 0 - p 0) / (p 1 - q 1) := by
      rw [eq_div_iff hsub]
      linarith
    have hmem : goodShearSlope pts ∈ forbiddenShearSlopes pts := by
      rw [hm]
      exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
    exact avoidFinsetReal_not_mem (forbiddenShearSlopes pts) hmem

def pointOfX (T : Finset Plane) (x : ℝ) : Plane :=
  if hx : x ∈ T.image (fun p : Plane => p 0) then
    Classical.choose (Finset.mem_image.mp hx)
  else
    mkPt x 0

@[simp]
theorem pointOfX_zero (T : Finset Plane) (x : ℝ) : pointOfX T x 0 = x := by
  dsimp [pointOfX]
  split_ifs with hx
  · exact (Classical.choose_spec (Finset.mem_image.mp hx)).2
  · simp

theorem pointOfX_mem (T : Finset Plane) {x : ℝ} (hx : x ∈ T.image (fun p : Plane => p 0)) :
    pointOfX T x ∈ T := by
  dsimp [pointOfX]
  rw [dif_pos hx]
  exact (Classical.choose_spec (Finset.mem_image.mp hx)).1

theorem pointOfX_self {T : Finset Plane} (hinj : Set.InjOn (fun p : Plane => p 0) (T : Set Plane))
    {p : Plane} (hp : p ∈ T) : pointOfX T (p 0) = p := by
  have hx : p 0 ∈ T.image (fun q : Plane => q 0) := Finset.mem_image_of_mem _ hp
  exact hinj (pointOfX_mem T hx) hp (pointOfX_zero T (p 0))

def xSortedX (T : Finset Plane) (i : ℕ) : ℝ :=
  let X := T.image (fun p : Plane => p 0)
  if hi : i < X.card then
    X.orderEmbOfFin rfl ⟨i, hi⟩
  else
    (if hX : X.Nonempty then X.max' hX else 0) + ((i - X.card + 1 : ℕ) : ℝ)

def xSortedSeq (T : Finset Plane) (i : ℕ) : Plane :=
  pointOfX T (xSortedX T i)

theorem isXMonotone_xSortedSeq (T : Finset Plane) : IsXMonotone (xSortedSeq T) := by
  intro i j hij
  simp only [xSortedSeq, pointOfX_zero, xSortedX]
  let X := T.image (fun p : Plane => p 0)
  by_cases hj : j < X.card
  · have hi : i < X.card := lt_trans hij hj
    rw [dif_pos hi, dif_pos hj]
    exact (X.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
  · rw [dif_neg hj]
    by_cases hi : i < X.card
    · rw [dif_pos hi]
      have hmem : X.orderEmbOfFin rfl ⟨i, hi⟩ ∈ X := Finset.orderEmbOfFin_mem X rfl ⟨i, hi⟩
      have hX : X.Nonempty := ⟨_, hmem⟩
      rw [dif_pos hX]
      have hle : X.orderEmbOfFin rfl ⟨i, hi⟩ ≤ X.max' hX := Finset.le_max' X _ hmem
      have hpos : (0 : ℝ) < ((j - X.card + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      linarith
    · rw [dif_neg hi]
      have hlt_nat : i - X.card + 1 < j - X.card + 1 := by omega
      have hlt_real : ((i - X.card + 1 : ℕ) : ℝ) < ((j - X.card + 1 : ℕ) : ℝ) := by
        exact_mod_cast hlt_nat
      linarith

theorem image_xSortedSeq_range {T : Finset Plane}
    (hinj : Set.InjOn (fun p : Plane => p 0) (T : Set Plane)) :
    xSortedSeq T '' ((Finset.range T.card : Finset ℕ) : Set ℕ) = (T : Set Plane) := by
  let X := T.image (fun p : Plane => p 0)
  have hXcard : X.card = T.card := Finset.card_image_of_injOn hinj
  ext p
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hiX : i < X.card := by omega
    have hxmem : xSortedX T i ∈ X := by
      dsimp [xSortedX]
      rw [dif_pos hiX]
      exact Finset.orderEmbOfFin_mem X rfl ⟨i, hiX⟩
    exact pointOfX_mem T hxmem
  · intro hp
    have hpX : p 0 ∈ (X : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp)
    rw [← Finset.range_orderEmbOfFin X rfl] at hpX
    rcases hpX with ⟨⟨i, hiX⟩, hi_eq⟩
    refine ⟨i, by omega, ?_⟩
    dsimp [xSortedSeq, xSortedX]
    rw [dif_pos hiX, hi_eq]
    exact pointOfX_self hinj hp

def IsSeqNonTrilinearOn (P : ℕ → Plane) (S : Finset ℕ) : Prop :=
  ∀ ⦃i j k : ℕ⦄, i ∈ S → j ∈ S → k ∈ S → i < j → j < k →
    ¬ Collinear ℝ ({P i, P j, P k} : Set Plane)

theorem isSeqNonTrilinearOn_mono {P : ℕ → Plane} {S T : Finset ℕ}
    (hST : S ⊆ T) (hT : IsSeqNonTrilinearOn P T) :
    IsSeqNonTrilinearOn P S :=
  fun _ _ _ hi hj hk hij hjk => hT (hST hi) (hST hj) (hST hk) hij hjk

theorem isSeqNonTrilinearOn_xSortedSeq {T : Finset Plane}
    (hinj : Set.InjOn (fun p : Plane => p 0) (T : Set Plane))
    (hnt : NonTrilinear (T : Set Plane)) :
    IsSeqNonTrilinearOn (xSortedSeq T) (Finset.range T.card) := by
  intro i j k hi hj hk hij hjk
  have hmono := isXMonotone_xSortedSeq T
  have himg := image_xSortedSeq_range hinj
  have hiT : xSortedSeq T i ∈ (T : Set Plane) := by
    rw [← himg]; exact ⟨i, hi, rfl⟩
  have hjT : xSortedSeq T j ∈ (T : Set Plane) := by
    rw [← himg]; exact ⟨j, hj, rfl⟩
  have hkT : xSortedSeq T k ∈ (T : Set Plane) := by
    rw [← himg]; exact ⟨k, hk, rfl⟩
  exact hnt hiT hjT hkT
    (xMonotone_ne_of_lt hmono hij)
    (xMonotone_ne_of_lt hmono hjk)
    (xMonotone_ne_of_lt hmono (lt_trans hij hjk))

theorem cup_end_meets_cap_start_on {P : ℕ → Plane} {S : Finset ℕ} {m k a b c : ℕ}
    (hmono : IsXMonotone P) (hnontri : IsSeqNonTrilinearOn P S)
    (hcup : CupChainEnding P S m a b) (hcap : CapChainStarting P S k b c) :
    HasCup P S (m + 1) ∨ HasCap P S (k + 1) := by
  have hab : a < b := cupChainEnding_lt hcup
  have hbc : b < c := capChainStarting_lt hcap
  have haS : a ∈ S := cupChainEnding_left_mem hcup
  have hbS : b ∈ S := cupChainEnding_right_mem hcup
  have hcS : c ∈ S := capChainStarting_right_mem hcap
  have hxne : P a 0 ≠ P b 0 := ne_of_lt (hmono hab)
  have hnc : ¬ Collinear ℝ ({P a, P b, P c} : Set Plane) := hnontri haS hbS hcS hab hbc
  rcases slopeLt_or_slopeGt_of_not_collinear hxne hnc with hsl | hsg
  · exact Or.inl ⟨b, c, hbS, hcS, hbc, a, hcup, hsl⟩
  · exact Or.inr ⟨a, b, haS, hbS, hab, c, hsg, hcap⟩

theorem erdos_szekeres_cup_cap_theorem_on {P : ℕ → Plane} (hmono : IsXMonotone P) :
    ∀ (m k : ℕ) (S : Finset ℕ),
      IsSeqNonTrilinearOn P S →
      (m + k).choose m + 1 ≤ S.card → HasCup P S m ∨ HasCap P S k
  | 0, _, S, _, hcard => by
      simp only [Nat.zero_add, Nat.choose_zero_right] at hcard
      obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact Or.inl ⟨x, y, hx, hy, hlt⟩
      · exact Or.inl ⟨y, x, hy, hx, hgt⟩
  | _ + 1, 0, S, _, hcard => by
      simp only [Nat.add_zero, Nat.choose_self] at hcard
      obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact Or.inr ⟨x, y, hx, hy, hlt⟩
      · exact Or.inr ⟨y, x, hy, hx, hgt⟩
  | m + 1, k + 1, S, hnontri, hcard => by
      classical
      let E : Finset ℕ := S.filter (fun b => ∃ a, CupChainEnding P S m a b)
      have hES : E ⊆ S := Finset.filter_subset _ _
      have hpart : (S \ E).card + E.card = S.card := Finset.card_sdiff_add_card_eq_card hES
      have hchoose : ((m + 1) + (k + 1)).choose (m + 1) =
          (m + (k + 1)).choose m + ((m + 1) + k).choose (m + 1) := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          Nat.choose_succ_succ (m + k + 1) m
      by_cases hSE : (m + (k + 1)).choose m + 1 ≤ (S \ E).card
      · rcases erdos_szekeres_cup_cap_theorem_on hmono m (k + 1) (S \ E)
            (isSeqNonTrilinearOn_mono Finset.sdiff_subset hnontri) hSE with hcup | hcap
        · rcases hcup with ⟨a, b, hab⟩
          have hb_mem : b ∈ S \ E := cupChainEnding_right_mem hab
          have hb_cup : CupChainEnding P S m a b := cupChainEnding_mono Finset.sdiff_subset hab
          rw [Finset.mem_sdiff, Finset.mem_filter] at hb_mem
          exact False.elim (hb_mem.2 ⟨hb_mem.1, a, hb_cup⟩)
        · exact Or.inr (hasCap_mono Finset.sdiff_subset hcap)
      · have hE_card : ((m + 1) + k).choose (m + 1) + 1 ≤ E.card := by omega
        rcases erdos_szekeres_cup_cap_theorem_on hmono (m + 1) k E
            (isSeqNonTrilinearOn_mono hES hnontri) hE_card with hcupE | hcapE
        · exact Or.inl (hasCup_mono hES hcupE)
        · rcases hcapE with ⟨b, c, hcap⟩
          have hbE : b ∈ E := capChainStarting_left_mem hcap
          rw [Finset.mem_filter] at hbE
          rcases hbE.2 with ⟨a, hcup⟩
          have hcapS : CapChainStarting P S k b c := capChainStarting_mono hES hcap
          exact cup_end_meets_cap_start_on hmono hnontri hcup hcapS

theorem hasConvexNGon_of_x_injOn_and_nonTrilinear {T : Finset Plane} {k : ℕ}
    (hk : 2 ≤ k) (hinj : Set.InjOn (fun p : Plane => p 0) (T : Set Plane))
    (hnt : NonTrilinear (T : Set Plane)) (hcard : erdosSzekeresUpper k ≤ T.card) :
    HasConvexNGon k (T : Set Plane) := by
  have hmono := isXMonotone_xSortedSeq T
  have hnt_seq := isSeqNonTrilinearOn_xSortedSeq hinj hnt
  have hcard_range : (Finset.range T.card).card = T.card := Finset.card_range T.card
  have hbound : ((k - 2) + (k - 2)).choose (k - 2) + 1 ≤ (Finset.range T.card).card := by
    have hsum : (k - 2) + (k - 2) = 2 * k - 4 := by omega
    rw [hsum, hcard_range]
    exact hcard
  have hcupcap := erdos_szekeres_cup_cap_theorem_on hmono (k - 2) (k - 2)
    (Finset.range T.card) hnt_seq hbound
  have hngon := hasConvexNGon_of_hasCup_or_hasCap hmono hk hcupcap
  rwa [image_xSortedSeq_range hinj] at hngon

theorem hasConvexNGon_of_nonTrilinear_and_card_ge {pts : Finset Plane} {k : ℕ}
    (hk : 2 ≤ k) (hnt : NonTrilinear (pts : Set Plane))
    (hcard : erdosSzekeresUpper k ≤ pts.card) :
    HasConvexNGon k (pts : Set Plane) := by
  let m := goodShearSlope pts
  let T := pts.image (shearPt m)
  have hTcoe : (T : Set Plane) = shearPt m '' (pts : Set Plane) := Finset.coe_image
  have hTcard : T.card = pts.card :=
    Finset.card_image_of_injective _ (shearPt_injective m)
  have hinj : Set.InjOn (fun p : Plane => p 0) (T : Set Plane) := by
    intro a ha b hb hab
    rw [hTcoe] at ha hb
    rcases ha with ⟨pa, hpa, rfl⟩
    rcases hb with ⟨pb, hpb, rfl⟩
    have hpab : pa = pb := shearPt_x_injOn_goodShearSlope pts hpa hpb hab
    rw [hpab]
  have hntT : NonTrilinear (T : Set Plane) := by
    rw [hTcoe]
    exact nonTrilinear_image_shearPt m hnt
  have hTngon : HasConvexNGon k (T : Set Plane) :=
    hasConvexNGon_of_x_injOn_and_nonTrilinear hk hinj hntT (hTcard.symm ▸ hcard)
  rw [hTcoe, hasConvexNGon_image_shearPt_iff] at hTngon
  exact hTngon

theorem erdosSzekeresUpper_mem_cardSet {k : ℕ} (hk : 2 ≤ k) :
    erdosSzekeresUpper k ∈ cardSet k := by
  intro pts hcard hnt
  exact hasConvexNGon_of_nonTrilinear_and_card_ge hk hnt (le_of_eq hcard.symm)

theorem nonempty_cardSet_all (n : ℕ) : (cardSet n).Nonempty := by
  rcases le_or_gt n 3 with hn | hn
  · exact ⟨n, self_mem_cardSet_of_le_three hn⟩
  · exact ⟨erdosSzekeresUpper n, erdosSzekeresUpper_mem_cardSet (by omega)⟩

theorem f_le_erdosSzekeresUpper {k : ℕ} (hk : 2 ≤ k) :
    f k ≤ erdosSzekeresUpper k :=
  f_le_erdosSzekeresUpper_of_mem_cardSet (erdosSzekeresUpper_mem_cardSet hk)

theorem le_f_all (n : ℕ) : n ≤ f n :=
  le_f_of_nonempty (nonempty_cardSet_all n)

end OpenProofs.Lib.ConvexPolygons
