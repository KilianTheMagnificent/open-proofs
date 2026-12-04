import FormalConjectures.ErdosProblems.«692»

/-!
# `Erdos692.erdos_692.variants.cambie_three`

Upstream: `Erdos692.erdos_692.variants.cambie_three` (category research solved), `FormalConjectures/ErdosProblems/692.lean` line 103.
Proof idea: Any periodic set `S : Set ℕ` of period `P > 0` has natural density `(S ∩ Iio P).ncard / P`,
proved by splitting `Iio (q * P)` into `q` shifted copies of `Iio P` and sandwiching `(S ∩ Iio n).ncard / n`
between `c / P - c / n` and `c / P + c / n`. For any `a, b : ℕ`, `exactlyOneDivisorIn a b` is periodic
modulo any common multiple `P` of `Set.Ioo a b`, which gives both `erdos692_exists_density` for all `a, b`
and exact densities for `(3, 6)` (period `20`, count `7`), `(3, 7)` (period `60`, count `20`), and `(3, 8)`
(period `420`, count `152`), verified by kernel `decide` (splitting `420 = 7 * 60` into blocks of `60`).
By uniqueness of limits in `ℝ`, `δ 3 7 = 20 / 60 < 7 / 20 = δ 3 6` and `δ 3 7 = 20 / 60 < 152 / 420 = δ 3 8`.
-/

open Filter
open scoped Topology
open Erdos692

namespace OpenProofs.Erdos692

private lemma erdos692_periodic_mul {S : Set ℕ} {P : ℕ}
    (hper : ∀ x : ℕ, x + P ∈ S ↔ x ∈ S) :
    ∀ (k x : ℕ), x + k * P ∈ S ↔ x ∈ S := by
  intro k
  induction k with
  | zero =>
    intro x
    simp
  | succ k ih =>
    intro x
    have hrew : x + (k + 1) * P = (x + k * P) + P := by ring
    rw [hrew, hper, ih]

private lemma erdos692_ncard_mul_period {S : Set ℕ} {P : ℕ}
    (hper : ∀ x : ℕ, x + P ∈ S ↔ x ∈ S) :
    ∀ q : ℕ, (S ∩ Set.Iio (q * P)).ncard = q * (S ∩ Set.Iio P).ncard := by
  intro q
  induction q with
  | zero =>
    have h0 : S ∩ Set.Iio (0 * P) = ∅ := by
      ext x
      simp
    rw [h0, Set.ncard_empty, zero_mul]
  | succ q ih =>
    have hsplit : S ∩ Set.Iio ((q + 1) * P) =
        (S ∩ Set.Iio (q * P)) ∪ (S ∩ Set.Ico (q * P) ((q + 1) * P)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ico]
      constructor
      · intro ⟨hxS, hxlt⟩
        by_cases hlt : x < q * P
        · exact Or.inl ⟨hxS, hlt⟩
        · exact Or.inr ⟨hxS, Nat.le_of_not_lt hlt, hxlt⟩
      · rintro (⟨hxS, hlt⟩ | ⟨hxS, -, hxlt⟩)
        · exact ⟨hxS, lt_of_lt_of_le hlt (Nat.mul_le_mul_right P (Nat.le_succ q))⟩
        · exact ⟨hxS, hxlt⟩
    have hdisj : Disjoint (S ∩ Set.Iio (q * P)) (S ∩ Set.Ico (q * P) ((q + 1) * P)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 : x < q * P := hx1.2
      have h2 : q * P ≤ x := hx2.2.1
      omega
    have himg : S ∩ Set.Ico (q * P) ((q + 1) * P) =
        (fun x => x + q * P) '' (S ∩ Set.Iio P) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_image, Set.mem_Iio]
      constructor
      · intro ⟨hyS, hlo, hhi⟩
        have hmul : (q + 1) * P = q * P + P := by ring
        refine ⟨y - q * P, ⟨?_, by omega⟩, by omega⟩
        have hy_eq : (y - q * P) + q * P = y := by omega
        exact (erdos692_periodic_mul hper q (y - q * P)).mp (by rwa [hy_eq])
      · rintro ⟨x, ⟨hxS, hxlt⟩, rfl⟩
        have hmul : (q + 1) * P = q * P + P := by ring
        exact ⟨(erdos692_periodic_mul hper q x).mpr hxS, by omega, by omega⟩
    have hfin1 : (S ∩ Set.Iio (q * P)).Finite := (Set.finite_Iio (q * P)).inter_of_right S
    have hfin2 : (S ∩ Set.Ico (q * P) ((q + 1) * P)).Finite :=
      (Set.finite_Iio ((q + 1) * P)).subset (fun _ hx => hx.2.2)
    rw [hsplit, Set.ncard_union_eq hdisj hfin1 hfin2, ih, himg,
      Set.ncard_image_of_injective _ (fun x₁ x₂ h => by omega)]
    ring

theorem erdos692_hasDensity_of_periodic {S : Set ℕ} {P : ℕ} (hP : 0 < P)
    (hper : ∀ x : ℕ, x + P ∈ S ↔ x ∈ S) :
    S.HasDensity (((S ∩ Set.Iio P).ncard : ℝ) / (P : ℝ)) := by
  let c : ℕ := (S ∩ Set.Iio P).ncard
  have hden : ∀ n : ℕ, S.partialDensity Set.univ n =
      ((S ∩ Set.Iio n).ncard : ℝ) / (n : ℝ) := by
    intro n
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  rw [Set.HasDensity]
  simp_rw [hden]
  have hlim_lo : Tendsto (fun n : ℕ => (c : ℝ) / (P : ℝ) - (c : ℝ) / (n : ℝ))
      atTop (𝓝 ((c : ℝ) / (P : ℝ))) := by
    have h1 : Tendsto (fun n : ℕ => (c : ℝ) / (P : ℝ) - (c : ℝ) / (n : ℝ))
        atTop (𝓝 ((c : ℝ) / (P : ℝ) - 0)) :=
      (tendsto_const_nhds (x := (c : ℝ) / (P : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))
    simpa only [sub_zero] using h1
  have hlim_hi : Tendsto (fun n : ℕ => (c : ℝ) / (P : ℝ) + (c : ℝ) / (n : ℝ))
      atTop (𝓝 ((c : ℝ) / (P : ℝ))) := by
    have h1 : Tendsto (fun n : ℕ => (c : ℝ) / (P : ℝ) + (c : ℝ) / (n : ℝ))
        atTop (𝓝 ((c : ℝ) / (P : ℝ) + 0)) :=
      (tendsto_const_nhds (x := (c : ℝ) / (P : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))
    simpa only [add_zero] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    let q : ℕ := n / P
    have hdiv : P * q + n % P = n := Nat.div_add_mod n P
    have hmod : n % P < P := Nat.mod_lt n hP
    have hcomm : q * P = P * q := mul_comm q P
    have hmul : (q + 1) * P = P * q + P := by ring
    have hq_le : q * P ≤ n := by omega
    have hle_succ : n ≤ (q + 1) * P := by omega
    have hcard_ge : q * c ≤ (S ∩ Set.Iio n).ncard := by
      rw [← erdos692_ncard_mul_period hper q]
      exact Set.ncard_le_ncard
        (Set.inter_subset_inter_right S (Set.Iio_subset_Iio hq_le))
        ((Set.finite_Iio n).inter_of_right S)
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqP_ge : (n : ℝ) - (P : ℝ) ≤ (q : ℝ) * (P : ℝ) := by
      have h1R : (n : ℝ) ≤ (((q + 1) * P : ℕ) : ℝ) := by exact_mod_cast hle_succ
      push_cast at h1R
      linarith
    have hcard_geR : (q : ℝ) * (c : ℝ) ≤ ((S ∩ Set.Iio n).ncard : ℝ) := by
      have h' : ((q * c : ℕ) : ℝ) ≤ ((S ∩ Set.Iio n).ncard : ℝ) := by
        exact_mod_cast hcard_ge
      push_cast at h'
      exact h'
    have hmul_le : ((c : ℝ) / (P : ℝ) - (c : ℝ) / (n : ℝ)) * ((P : ℝ) * (n : ℝ)) ≤
        (((S ∩ Set.Iio n).ncard : ℝ) / (n : ℝ)) * ((P : ℝ) * (n : ℝ)) := by
      have hP_ne : (P : ℝ) ≠ 0 := ne_of_gt hP_pos
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hlhs : ((c : ℝ) / (P : ℝ) - (c : ℝ) / (n : ℝ)) * ((P : ℝ) * (n : ℝ)) =
          (c : ℝ) * ((n : ℝ) - (P : ℝ)) := by
        field_simp <;> ring
      have hrhs : (((S ∩ Set.Iio n).ncard : ℝ) / (n : ℝ)) * ((P : ℝ) * (n : ℝ)) =
          ((S ∩ Set.Iio n).ncard : ℝ) * (P : ℝ) := by
        field_simp <;> ring
      rw [hlhs, hrhs]
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hstep1 : (c : ℝ) * ((n : ℝ) - (P : ℝ)) ≤ (c : ℝ) * ((q : ℝ) * (P : ℝ)) :=
        mul_le_mul_of_nonneg_left hqP_ge hc_nn
      have hstep2 : (c : ℝ) * ((q : ℝ) * (P : ℝ)) = ((q : ℝ) * (c : ℝ)) * (P : ℝ) := by ring
      have hstep3 : ((q : ℝ) * (c : ℝ)) * (P : ℝ) ≤ ((S ∩ Set.Iio n).ncard : ℝ) * (P : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_geR (le_of_lt hP_pos)
      linarith
    exact le_of_mul_le_mul_right hmul_le (mul_pos hP_pos hn_pos)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    let q : ℕ := n / P
    have hdiv : P * q + n % P = n := Nat.div_add_mod n P
    have hmod : n % P < P := Nat.mod_lt n hP
    have hcomm : q * P = P * q := mul_comm q P
    have hmul : (q + 1) * P = P * q + P := by ring
    have hq_le : q * P ≤ n := by omega
    have hle_succ : n ≤ (q + 1) * P := by omega
    have hcard_le : (S ∩ Set.Iio n).ncard ≤ (q + 1) * c := by
      rw [← erdos692_ncard_mul_period hper (q + 1)]
      exact Set.ncard_le_ncard
        (Set.inter_subset_inter_right S (Set.Iio_subset_Iio hle_succ))
        ((Set.finite_Iio ((q + 1) * P)).inter_of_right S)
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqP_le : ((q : ℝ) + 1) * (P : ℝ) ≤ (n : ℝ) + (P : ℝ) := by
      have h1R : ((q * P : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq_le
      push_cast at h1R
      linarith
    have hcard_leR : ((S ∩ Set.Iio n).ncard : ℝ) ≤ ((q : ℝ) + 1) * (c : ℝ) := by
      have h' : ((S ∩ Set.Iio n).ncard : ℝ) ≤ (((q + 1) * c : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      push_cast at h'
      exact h'
    have hmul_le : (((S ∩ Set.Iio n).ncard : ℝ) / (n : ℝ)) * ((P : ℝ) * (n : ℝ)) ≤
        ((c : ℝ) / (P : ℝ) + (c : ℝ) / (n : ℝ)) * ((P : ℝ) * (n : ℝ)) := by
      have hP_ne : (P : ℝ) ≠ 0 := ne_of_gt hP_pos
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hlhs : (((S ∩ Set.Iio n).ncard : ℝ) / (n : ℝ)) * ((P : ℝ) * (n : ℝ)) =
          ((S ∩ Set.Iio n).ncard : ℝ) * (P : ℝ) := by
        field_simp <;> ring
      have hrhs : ((c : ℝ) / (P : ℝ) + (c : ℝ) / (n : ℝ)) * ((P : ℝ) * (n : ℝ)) =
          (c : ℝ) * ((n : ℝ) + (P : ℝ)) := by
        field_simp <;> ring
      rw [hlhs, hrhs]
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hstep1 : ((S ∩ Set.Iio n).ncard : ℝ) * (P : ℝ) ≤
          (((q : ℝ) + 1) * (c : ℝ)) * (P : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_leR (le_of_lt hP_pos)
      have hstep2 : (((q : ℝ) + 1) * (c : ℝ)) * (P : ℝ) =
          (c : ℝ) * (((q : ℝ) + 1) * (P : ℝ)) := by ring
      have hstep3 : (c : ℝ) * (((q : ℝ) + 1) * (P : ℝ)) ≤ (c : ℝ) * ((n : ℝ) + (P : ℝ)) :=
        mul_le_mul_of_nonneg_left hqP_le hc_nn
      linarith
    exact le_of_mul_le_mul_right hmul_le (mul_pos hP_pos hn_pos)

private lemma erdos692_exactlyOneDivisorIn_periodic {a b P : ℕ}
    (hdvd : ∀ d : ℕ, a < d → d < b → d ∣ P) :
    ∀ x : ℕ, x + P ∈ exactlyOneDivisorIn a b ↔ x ∈ exactlyOneDivisorIn a b := by
  intro x
  simp only [exactlyOneDivisorIn, Set.mem_setOf_eq]
  have hset : {d ∈ Set.Ioo a b | d ∣ x + P} = {d ∈ Set.Ioo a b | d ∣ x} := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_Ioo]
    constructor
    · intro ⟨⟨ha, hb⟩, hdx⟩
      refine ⟨⟨ha, hb⟩, ?_⟩
      obtain ⟨k, hk⟩ := hdvd d ha hb
      obtain ⟨m, hm⟩ := hdx
      refine ⟨m - k, ?_⟩
      have h1 : d * m = x + d * k := by rw [← hk, ← hm]
      have hle : k ≤ m := by
        by_contra hlt
        have hkm : m < k := Nat.lt_of_not_le hlt
        have : d * m < d * k := Nat.mul_lt_mul_of_pos_left hkm (by omega)
        omega
      rw [Nat.mul_sub_left_distrib]
      omega
    · intro ⟨⟨ha, hb⟩, hdx⟩
      exact ⟨⟨ha, hb⟩, dvd_add hdx (hdvd d ha hb)⟩
  rw [hset]

theorem erdos692_exists_density (a b : ℕ) : ∃ d : ℝ, IsDelta₁ a b d := by
  let P : ℕ := (Finset.Ioo a b).prod (fun d => d)
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun d hd => ?_
    rw [Finset.mem_Ioo] at hd
    omega
  have hper : ∀ x : ℕ, x + P ∈ exactlyOneDivisorIn a b ↔ x ∈ exactlyOneDivisorIn a b :=
    erdos692_exactlyOneDivisorIn_periodic fun d ha hb =>
      Finset.dvd_prod_of_mem (fun d => d) (Finset.mem_Ioo.mpr ⟨ha, hb⟩)
  exact ⟨((exactlyOneDivisorIn a b ∩ Set.Iio P).ncard : ℝ) / (P : ℝ),
    erdos692_hasDensity_of_periodic hP_pos hper⟩

private def erdos692_count (p : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => acc + if p k then 1 else 0) n

private def erdos692_countShift (p : ℕ → Bool) (a n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => acc + if p (a + k) then 1 else 0) n

private def erdos692_countBlocks (p : ℕ → Bool) (B k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc + erdos692_countShift p (j * B) B) k

private lemma erdos692_count_succ (p : ℕ → Bool) (n : ℕ) :
    erdos692_count p (n + 1) = erdos692_count p n + if p n then 1 else 0 := rfl

private lemma erdos692_countShift_succ (p : ℕ → Bool) (a n : ℕ) :
    erdos692_countShift p a (n + 1) = erdos692_countShift p a n + if p (a + n) then 1 else 0 := rfl

private lemma erdos692_count_add (p : ℕ → Bool) (a b : ℕ) :
    erdos692_count p (a + b) = erdos692_count p a + erdos692_countShift p a b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, erdos692_count_succ, erdos692_countShift_succ, ih, Nat.add_assoc]

private lemma erdos692_count_mul (p : ℕ → Bool) (B : ℕ) :
    ∀ k : ℕ, erdos692_count p (k * B) = erdos692_countBlocks p B k := by
  intro k
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ k ih =>
    rw [Nat.succ_mul, erdos692_count_add, ih]
    rfl

private lemma erdos692_ncard_Iio_eq_count {S : Set ℕ} (p : ℕ → Bool)
    (hp : ∀ x : ℕ, x ∈ S ↔ p x = true) :
    ∀ n : ℕ, (S ∩ Set.Iio n).ncard = erdos692_count p n := by
  intro n
  induction n with
  | zero =>
    have h0 : S ∩ Set.Iio 0 = ∅ := by
      ext x
      simp
    rw [h0, Set.ncard_empty]
    rfl
  | succ n ih =>
    have hfin : (S ∩ Set.Iio n).Finite := (Set.finite_Iio n).inter_of_right S
    cases hpn : p n
    · have hnot : n ∉ S := by
        rw [hp n, hpn]
        decide
      have heq : S ∩ Set.Iio (n + 1) = S ∩ Set.Iio n := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio]
        constructor
        · intro ⟨hxS, hxlt⟩
          refine ⟨hxS, ?_⟩
          by_cases hxn : x = n
          · subst hxn
            exact False.elim (hnot hxS)
          · omega
        · intro ⟨hxS, hxlt⟩
          exact ⟨hxS, by omega⟩
      rw [heq, ih, erdos692_count_succ, hpn]
      simp
    · have hmem : n ∈ S := (hp n).mpr hpn
      have heq : S ∩ Set.Iio (n + 1) = insert n (S ∩ Set.Iio n) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_insert_iff]
        constructor
        · intro ⟨hxS, hxlt⟩
          by_cases hxn : x = n
          · exact Or.inl hxn
          · exact Or.inr ⟨hxS, by omega⟩
        · rintro (rfl | ⟨hxS, hxlt⟩)
          · exact ⟨hmem, by omega⟩
          · exact ⟨hxS, by omega⟩
      have hnotmem : n ∉ S ∩ Set.Iio n := fun h => by
        have hlt : n < n := h.2
        omega
      rw [heq, Set.ncard_insert_of_notMem hnotmem hfin, ih, erdos692_count_succ, hpn]
      rfl

private def erdos692_p36 (x : ℕ) : Bool :=
  ((if x % 4 == 0 then 1 else 0) + (if x % 5 == 0 then 1 else 0)) == 1

private def erdos692_p37 (x : ℕ) : Bool :=
  ((if x % 4 == 0 then 1 else 0) + (if x % 5 == 0 then 1 else 0) +
   (if x % 6 == 0 then 1 else 0)) == 1

private def erdos692_p38 (x : ℕ) : Bool :=
  ((if x % 4 == 0 then 1 else 0) + (if x % 5 == 0 then 1 else 0) +
   (if x % 6 == 0 then 1 else 0) + (if x % 7 == 0 then 1 else 0)) == 1

private lemma erdos692_dvd_ite (d x : ℕ) :
    (if d ∣ x then (1 : ℕ) else 0) = if (x % d == 0) then 1 else 0 := by
  by_cases h : d ∣ x
  · have hm : x % d = 0 := Nat.mod_eq_zero_of_dvd h
    simp [h, hm]
  · have hm : x % d ≠ 0 := fun hm => h (Nat.dvd_of_mod_eq_zero hm)
    simp [h, hm]

private lemma erdos692_mem_36_iff (x : ℕ) :
    x ∈ exactlyOneDivisorIn 3 6 ↔ erdos692_p36 x = true := by
  have hset : {d ∈ Set.Ioo 3 6 | d ∣ x} =
      (({4, 5} : Finset ℕ).filter (fun d => d ∣ x) : Set ℕ) := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  have hcard : {d ∈ Set.Ioo 3 6 | d ∣ x}.ncard =
      (if x % 4 == 0 then 1 else 0) + (if x % 5 == 0 then 1 else 0) := by
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [erdos692_dvd_ite 4 x, erdos692_dvd_ite 5 x]
  simp only [exactlyOneDivisorIn, Set.mem_setOf_eq, hcard, erdos692_p36, beq_iff_eq]

private lemma erdos692_mem_37_iff (x : ℕ) :
    x ∈ exactlyOneDivisorIn 3 7 ↔ erdos692_p37 x = true := by
  have hset : {d ∈ Set.Ioo 3 7 | d ∣ x} =
      (({4, 5, 6} : Finset ℕ).filter (fun d => d ∣ x) : Set ℕ) := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  have hcard : {d ∈ Set.Ioo 3 7 | d ∣ x}.ncard =
      (if x % 4 == 0 then 1 else 0) + (if x % 5 == 0 then 1 else 0) +
      (if x % 6 == 0 then 1 else 0) := by
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [erdos692_dvd_ite 4 x, erdos692_dvd_ite 5 x, erdos692_dvd_ite 6 x]
    ring
  simp only [exactlyOneDivisorIn, Set.mem_setOf_eq, hcard, erdos692_p37, beq_iff_eq]

private lemma erdos692_mem_38_iff (x : ℕ) :
    x ∈ exactlyOneDivisorIn 3 8 ↔ erdos692_p38 x = true := by
  have hset : {d ∈ Set.Ioo 3 8 | d ∣ x} =
      (({4, 5, 6, 7} : Finset ℕ).filter (fun d => d ∣ x) : Set ℕ) := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  have hcard : {d ∈ Set.Ioo 3 8 | d ∣ x}.ncard =
      (if x % 4 == 0 then 1 else 0) + (if x % 5 == 0 then 1 else 0) +
      (if x % 6 == 0 then 1 else 0) + (if x % 7 == 0 then 1 else 0) := by
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [erdos692_dvd_ite 4 x, erdos692_dvd_ite 5 x,
      erdos692_dvd_ite 6 x, erdos692_dvd_ite 7 x]
    ring
  simp only [exactlyOneDivisorIn, Set.mem_setOf_eq, hcard, erdos692_p38, beq_iff_eq]

theorem erdos_692.variants.cambie_three :
    ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) →
      δ 3 7 < δ 3 6 ∧ δ 3 7 < δ 3 8 := by
  intro δ hδ
  have h36 : IsDelta₁ 3 6 ((7 : ℝ) / (20 : ℝ)) := by
    have hper := erdos692_exactlyOneDivisorIn_periodic (a := 3) (b := 6) (P := 20)
      (fun d ha hb => by interval_cases d <;> decide)
    have hd := erdos692_hasDensity_of_periodic (by decide : 0 < 20) hper
    have hc : (exactlyOneDivisorIn 3 6 ∩ Set.Iio 20).ncard = 7 := by
      rw [erdos692_ncard_Iio_eq_count erdos692_p36 erdos692_mem_36_iff 20]
      decide
    rw [hc] at hd
    simp only [IsDelta₁, Nat.cast_ofNat] at hd ⊢
    exact hd
  have h37 : IsDelta₁ 3 7 ((20 : ℝ) / (60 : ℝ)) := by
    have hper := erdos692_exactlyOneDivisorIn_periodic (a := 3) (b := 7) (P := 60)
      (fun d ha hb => by interval_cases d <;> decide)
    have hd := erdos692_hasDensity_of_periodic (by decide : 0 < 60) hper
    have hc : (exactlyOneDivisorIn 3 7 ∩ Set.Iio 60).ncard = 20 := by
      rw [erdos692_ncard_Iio_eq_count erdos692_p37 erdos692_mem_37_iff 60]
      decide
    rw [hc] at hd
    simp only [IsDelta₁, Nat.cast_ofNat] at hd ⊢
    exact hd
  have h38 : IsDelta₁ 3 8 ((152 : ℝ) / (420 : ℝ)) := by
    have hper := erdos692_exactlyOneDivisorIn_periodic (a := 3) (b := 8) (P := 420)
      (fun d ha hb => by interval_cases d <;> decide)
    have hd := erdos692_hasDensity_of_periodic (by decide : 0 < 420) hper
    have hc : (exactlyOneDivisorIn 3 8 ∩ Set.Iio 420).ncard = 152 := by
      rw [erdos692_ncard_Iio_eq_count erdos692_p38 erdos692_mem_38_iff 420]
      have h420 : (420 : ℕ) = 7 * 60 := by decide
      rw [h420, erdos692_count_mul]
      decide
    rw [hc] at hd
    simp only [IsDelta₁, Nat.cast_ofNat] at hd ⊢
    exact hd
  have eq36 : δ 3 6 = (7 : ℝ) / (20 : ℝ) := tendsto_nhds_unique (hδ 3 6) h36
  have eq37 : δ 3 7 = (20 : ℝ) / (60 : ℝ) := tendsto_nhds_unique (hδ 3 7) h37
  have eq38 : δ 3 8 = (152 : ℝ) / (420 : ℝ) := tendsto_nhds_unique (hδ 3 8) h38
  rw [eq36, eq37, eq38]
  norm_num

end OpenProofs.Erdos692
