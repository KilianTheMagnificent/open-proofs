import Mathlib

/-! Exact finite certificates for square sums of distinct unit-fraction denominators. -/
namespace OpenProofs.Lib.SquareEgyptianCertificates
open Finset

noncomputable def ae_rep (m : ℕ) (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, 2 ≤ x) ∧ (∑ x ∈ S, (1 : ℚ)/x) = 1 ∧ (∑ x ∈ S, x^2) = m

noncomputable def ae_good (m : ℕ) (S : Finset ℕ) : Prop :=
  ae_rep m S ∧ 21 ∉ S ∧ 39 ∉ S

noncomputable def ae_case (m : ℕ) : Prop :=
  ∃ S : Finset ℕ, ae_rep m S ∧ (9498 ≤ m → 21 ∉ S ∧ 39 ∉ S)

noncomputable def ae_checkRow (m : ℕ) (xs : List ℕ) : Bool :=
  decide ((∀ x ∈ xs.toFinset, 2 ≤ x) ∧
    (∑ x ∈ xs.toFinset, (1 : ℚ)/x) = 1 ∧
    (∑ x ∈ xs.toFinset, x^2) = m ∧
    (9498 ≤ m → 21 ∉ xs.toFinset ∧ 39 ∉ xs.toFinset))

noncomputable def ae_checkBlock (m : ℕ) : List (List ℕ) → Bool
  | [] => true
  | xs :: rest => ae_checkRow m xs && ae_checkBlock (m+1) rest

lemma ae_checkRow_sound (m : ℕ) (xs : List ℕ) (h : ae_checkRow m xs = true) :
    ae_case m := by
  have hh := of_decide_eq_true h
  exact ⟨xs.toFinset, ⟨hh.1,hh.2.1,hh.2.2.1⟩,hh.2.2.2⟩

lemma ae_checkBlock_sound (start : ℕ) (rows : List (List ℕ))
    (h : ae_checkBlock start rows = true) :
    ∀ m : ℕ, start ≤ m → m < start + rows.length → ae_case m := by
  induction rows generalizing start with
  | nil =>
    intro m hm ht
    simp only [List.length_nil] at ht
    omega
  | cons xs rows ih =>
    intro m hm ht
    have hh : ae_checkRow start xs = true ∧ ae_checkBlock (start+1) rows = true := by
      simpa only [ae_checkBlock, Bool.and_eq_true] using h
    by_cases he : m = start
    · subst m
      exact ae_checkRow_sound _ _ hh.1
    · apply ih (start+1) hh.2 m
      · omega
      · simp only [List.length_cons] at ht
        omega

lemma ae_interval_combine {a b c : ℕ}
    (h₁ : ∀ m : ℕ, a ≤ m → m < b → ae_case m)
    (h₂ : ∀ m : ℕ, b ≤ m → m < c → ae_case m) :
    ∀ m : ℕ, a ≤ m → m < c → ae_case m := by
  intro m hm ht
  by_cases hb : m < b
  · exact h₁ m hm hb
  · exact h₂ m (by omega) ht

end OpenProofs.Lib.SquareEgyptianCertificates

namespace OpenProofs.Lib.SquareEgyptianCertificates
open Finset

noncomputable def ae_extend (A S : Finset ℕ) : Finset ℕ :=
  A ∪ S.image (fun x => 2*x)

noncomputable def ae_translation (A : Finset ℕ) (c : ℕ) : Prop :=
  (∀ x ∈ A, 2 ≤ x) ∧ 21 ∉ A ∧ 39 ∉ A ∧
    (∀ x ∈ A, 2 ∣ x → x/2 = 1 ∨ x/2 = 21 ∨ x/2 = 39) ∧
    (∑ x ∈ A, (1 : ℚ)/x) = 1/2 ∧ (∑ x ∈ A, x^2) = c

lemma ae_disjoint {m : ℕ} {A S : Finset ℕ} (hS : ae_good m S)
    (hA : ∀ x ∈ A, 2 ∣ x → x/2 = 1 ∨ x/2 = 21 ∨ x/2 = 39) :
    Disjoint A (S.image (fun x => 2*x)) := by
  apply Finset.disjoint_left.mpr
  intro x hxA hxS
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hxS
  have hh := hA (2*y) hxA (dvd_mul_right 2 y)
  have ht : y = 1 ∨ y = 21 ∨ y = 39 := by simpa using hh
  rcases ht with ht | ht | ht
  · have hmin := hS.1.1 y hy
    omega
  · exact hS.2.1 (by simpa only [ht] using hy)
  · exact hS.2.2 (by simpa only [ht] using hy)

lemma ae_extend_good {m c : ℕ} {A S : Finset ℕ}
    (hA : ae_translation A c) (hS : ae_good m S) :
    ae_good (4*m+c) (ae_extend A S) := by
  obtain ⟨hAmin,hA21,hA39,hAeven,hAr,hAsq⟩ := hA
  have hdis := ae_disjoint hS hAeven
  have hinj : ∀ x ∈ S, ∀ y ∈ S, 2*x = 2*y → x = y := by
    intro x hx y hy hxy
    omega
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact hAmin x hx
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have hh := hS.1.1 y hy
      omega
  · change (∑ x ∈ A ∪ S.image (fun x => 2*x), (1 : ℚ)/x) = 1
    rw [sum_union hdis, sum_image hinj]
    have hh : (∑ x ∈ S, (1 : ℚ)/(2*x : ℕ)) =
        (1/2 : ℚ)*(∑ x ∈ S, (1 : ℚ)/x) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      simp only [Nat.cast_mul,Nat.cast_ofNat,one_div,mul_inv_rev]
      ring
    rw [hh,hAr,hS.1.2.1]
    norm_num
  · change (∑ x ∈ A ∪ S.image (fun x => 2*x), x^2) = 4*m+c
    rw [sum_union hdis, sum_image hinj]
    have hh : (∑ x ∈ S, (2*x)^2) = 4*(∑ x ∈ S, x^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      ring
    rw [hh,hAsq,hS.1.2.2]
    omega
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · exact hA21 hx
    · obtain ⟨y,_,hy⟩ := mem_image.mp hx
      omega
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · exact hA39 hx
    · obtain ⟨y,_,hy⟩ := mem_image.mp hx
      omega

noncomputable def ae_A0 : Finset ℕ := {2}
noncomputable def ae_A1 : Finset ℕ := {5,7,9,45,78,91}
noncomputable def ae_A2 : Finset ℕ := {3,7,42}
noncomputable def ae_A3 : Finset ℕ := {3,7,78,91}

lemma ae_A0_valid : ae_translation ae_A0 4 := by
  unfold ae_translation ae_A0
  decide +kernel
lemma ae_A1_valid : ae_translation ae_A1 16545 := by
  unfold ae_translation ae_A1
  decide +kernel
lemma ae_A2_valid : ae_translation ae_A2 1822 := by
  unfold ae_translation ae_A2
  decide +kernel
lemma ae_A3_valid : ae_translation ae_A3 14423 := by
  unfold ae_translation ae_A3
  decide +kernel

lemma ae_good_eventually
    (hbase : ∀ m : ℕ, 9498 ≤ m → m < 54534 → ∃ S, ae_good m S) :
    ∀ m : ℕ, 9498 ≤ m → ∃ S, ae_good m S := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hs : m < 54534
    · exact hbase m hm hs
    have hmod : m % 4 < 4 := Nat.mod_lt _ (by decide)
    have hc : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hc with hc | hc | hc | hc
    · obtain ⟨S,hS⟩ := ih ((m-4)/4) (by omega) (by omega)
      refine ⟨ae_extend ae_A0 S,?_⟩
      have he : m = 4*((m-4)/4)+4 := by omega
      simpa only [←he] using ae_extend_good ae_A0_valid hS
    · obtain ⟨S,hS⟩ := ih ((m-16545)/4) (by omega) (by omega)
      refine ⟨ae_extend ae_A1 S,?_⟩
      have he : m = 4*((m-16545)/4)+16545 := by omega
      simpa only [←he] using ae_extend_good ae_A1_valid hS
    · obtain ⟨S,hS⟩ := ih ((m-1822)/4) (by omega) (by omega)
      refine ⟨ae_extend ae_A2 S,?_⟩
      have he : m = 4*((m-1822)/4)+1822 := by omega
      simpa only [←he] using ae_extend_good ae_A2_valid hS
    · obtain ⟨S,hS⟩ := ih ((m-14423)/4) (by omega) (by omega)
      refine ⟨ae_extend ae_A3 S,?_⟩
      have he : m = 4*((m-14423)/4)+14423 := by omega
      simpa only [←he] using ae_extend_good ae_A3_valid hS

lemma ae_main_from_certificates
    (hcert : ∀ m : ℕ, 8543 ≤ m → m < 54534 → ae_case m) :
    ∀ m : ℕ, m > 8542 → ∃ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) ∧
      (∑ n ∈ S, (1 / (n : ℚ))) = 1 ∧
      (∑ n ∈ S, (n : ℤ)^2) = (m : ℤ) := by
  have hbase : ∀ m : ℕ, 9498 ≤ m → m < 54534 → ∃ S, ae_good m S := by
    intro m hm ht
    obtain ⟨S,hS,ha⟩ := hcert m (by omega) ht
    exact ⟨S,hS,ha hm⟩
  intro m hm
  have hrep : ∃ S, ae_rep m S := by
    by_cases hsmall : m < 9498
    · obtain ⟨S,hS,_⟩ := hcert m (by omega) (by omega)
      exact ⟨S,hS⟩
    · obtain ⟨S,hS⟩ := ae_good_eventually hbase m (by omega)
      exact ⟨S,hS.1⟩
  obtain ⟨S,hS⟩ := hrep
  refine ⟨S,?_,hS.2.1,?_⟩
  · intro n hn
    have hh := hS.1 n hn
    omega
  · exact_mod_cast hS.2.2

end OpenProofs.Lib.SquareEgyptianCertificates
