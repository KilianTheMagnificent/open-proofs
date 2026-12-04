import FormalConjectures.ErdosProblems.«138»
import Mathlib.Combinatorics.HalesJewett

/-! Finite progression guarantees and their numerical consequences. -/
namespace OpenProofs.Lib.VanDerWaerdenNumbers
open Finset Combinatorics Erdos138

theorem vdw_finite (r k : ℕ) (hk : 0<k) :
    ∃ W : ℕ, 0<W ∧ ∀ c : ℕ → Fin r, ∃ a d : ℕ,
      0<a ∧ 0<d ∧ a+(k-1)*d≤W ∧ ∀ i<k, c (a+i*d)=c a := by
  classical
  obtain ⟨ι,inst,hι⟩ := Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let := inst
  let W := 1+Fintype.card ι*(k-1)
  have hbound (v : ι → Fin k) : 1+∑ i, (v i).val ≤ W := by
    dsimp [W]
    gcongr
    calc
      _ ≤ ∑ _i : ι, (k-1) := sum_le_sum (fun i _ => by have := (v i).isLt; omega)
      _ = _ := by simp
  refine ⟨W,by dsimp [W]; omega,?_⟩
  intro c
  obtain ⟨l,b,hl⟩ := hι (fun v => c (1+∑ i, (v i).val))
  let z : Fin k := ⟨0,hk⟩
  let s : Finset ι := univ.filter (fun i => l.idxFun i=none)
  let a := 1+∑ i, (l z i).val
  let d := s.card
  have hd : 0<d := by
    apply card_pos.mpr
    obtain ⟨i,hi⟩ := l.proper
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hsum (j : Fin k) : ∑ i, (l j i).val = (∑ i, (l z i).val)+d*j.val := by
    calc
      _ = ∑ i, ((l z i).val+if l.idxFun i=none then j.val else 0) := by
        apply sum_congr rfl
        intro i _
        cases hi : l.idxFun i with
        | none => simp [hi,z]
        | some x => simp [hi]
      _ = _ := by simp [sum_add_distrib,sum_ite,s,d,Nat.mul_comm]
  refine ⟨a,d,by dsimp [a]; omega,hd,?_,?_⟩
  · have hh := hbound (l ⟨k-1,by omega⟩)
    rw [hsum] at hh
    simpa [a,d,Nat.mul_comm,Nat.add_assoc] using hh
  · intro i hi
    have hh := hl ⟨i,hi⟩
    change c (1+∑ j, (l ⟨i,hi⟩ j).val)=b at hh
    rw [hsum] at hh
    have hh' : c (a+i*d)=b := by simpa [a,Nat.mul_comm,Nat.add_assoc] using hh
    have hz : c a=b := by simpa [a] using hl z
    exact hh'.trans hz.symm


theorem vdw_ap_range (a d k : ℕ) (hd : 0 < d) :
    (Set.range (fun i : Fin k => a + i.val * d)).IsAPOfLength k := by
  refine ⟨a, d, ?_, ?_⟩
  · have hi : Function.Injective (fun i : Fin k => a + i.val * d) := by
      intro i j h
      apply Fin.ext
      nlinarith
    rw [← Set.image_univ, ENat.card_image_of_injective _ _ hi]
    simp
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, by exact_mod_cast i.isLt, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      have hik : i < k := by exact_mod_cast hi
      exact ⟨⟨i, hik⟩, by simp⟩

theorem vdw_guarantee_nonempty (r k : ℕ) : (monoAP_guarantee_set r k).Nonempty := by
  classical
  by_cases hr : r = 0
  · subst r
    refine ⟨1, ?_⟩
    intro c
    exact Fin.elim0 (c ⟨1, by simp⟩)
  have hr0 : 0 < r := by omega
  by_cases hk : k = 0
  · subst k
    refine ⟨0, fun c => ⟨⟨0, hr0⟩, ∅, ?_, ?_⟩⟩ <;> simp
  obtain ⟨W, hW, hforall⟩ := vdw_finite r k (by omega)
  refine ⟨W, ?_⟩
  intro coloring
  let c : ℕ → Fin r := fun n => if h : n ∈ Finset.Icc 1 W then coloring ⟨n, h⟩
    else ⟨0, hr0⟩
  obtain ⟨a, d, ha, hd, hbound, hmono⟩ := hforall c
  have hmem (i : Fin k) : a + i.val * d ∈ Finset.Icc 1 W := by
    apply Finset.mem_Icc.mpr
    constructor
    · omega
    · apply le_trans _ hbound
      gcongr
      have := i.isLt
      omega
  let f : Fin k → Finset.Icc 1 W := fun i => ⟨a + i.val * d, hmem i⟩
  refine ⟨c a, Set.range f, ?_, ?_⟩
  · change (Subtype.val '' Set.range f).IsAPOfLength (k : ℕ∞)
    have he : Subtype.val '' Set.range f = Set.range (fun i : Fin k => a + i.val * d) := by
      ext x
      constructor
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨f i, ⟨i, rfl⟩, rfl⟩
    rw [he]
    exact vdw_ap_range a d k hd
  · rintro x ⟨i, rfl⟩
    have hc := hmono i.val i.isLt
    change c (a + i.val * d) = c a at hc
    rw [show c (a + i.val * d) = coloring (f i) by dsimp [c]; rw [dif_pos (hmem i)]] at hc
    exact hc

theorem vdw_member (r k : ℕ) : monoAPNumber r k ∈ monoAP_guarantee_set r k :=
  Nat.sInf_mem (vdw_guarantee_nonempty r k)

theorem vdw_upper_of_guarantee {r k N : ℕ} (h : N ∈ monoAP_guarantee_set r k) :
    monoAPNumber r k ≤ N := Nat.sInf_le h

theorem vdw_mono_interval {r k M N : ℕ} (hMN : M ≤ N)
    (hM : M ∈ monoAP_guarantee_set r k) : N ∈ monoAP_guarantee_set r k := by
  intro c
  let f : Finset.Icc 1 M → Finset.Icc 1 N := fun x =>
    ⟨x.val, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp x.property).1,
      (Finset.mem_Icc.mp x.property).2.trans hMN⟩⟩
  obtain ⟨b, S, hAP, hc⟩ := hM (c ∘ f)
  refine ⟨b, f '' S, ?_, ?_⟩
  · change (Subtype.val '' (f '' S)).IsAPOfLength (k : ℕ∞)
    change (Subtype.val '' S).IsAPOfLength (k : ℕ∞) at hAP
    have he : Subtype.val '' (f '' S) = Subtype.val '' S := by
      ext x
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨f y, ⟨y, hy, rfl⟩, rfl⟩
    rw [he]
    exact hAP
  · rintro x ⟨y, hy, rfl⟩
    exact hc y hy

theorem vdw_lower_of_bad {r k N : ℕ} (c : Finset.Icc 1 N → Fin r)
    (hc : ¬ ContainsMonoAPofLength c k) : N < monoAPNumber r k := by
  by_contra h
  have hm : monoAPNumber r k ≤ N := by omega
  exact hc (vdw_mono_interval hm (vdw_member r k) c)

theorem vdw_numeric_obstruction {r k N : ℕ} (hk : 2 ≤ k) (c : ℕ → Fin r)
    (hbad : ∀ a d : ℕ, 0 < a → 0 < d → a + (k - 1) * d ≤ N →
      ¬ ∀ i < k, c (a + i * d) = c a) : N < monoAPNumber r k := by
  apply vdw_lower_of_bad (fun x => c x.val)
  rintro ⟨b, S, ⟨a, d, hcard, heq⟩, hcolor⟩
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ Subtype.val '' S := by
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hinterval (i : ℕ) (hi : i < k) : a + i * d ∈ Finset.Icc 1 N := by
    obtain ⟨x, hx, hv⟩ := hmem i hi
    rw [← hv]
    exact x.property
  have ha : 0 < a := by
    have h := Finset.mem_Icc.mp (hinterval 0 (by omega))
    simp only [zero_mul, add_zero] at h
    omega
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    have hs : Subtype.val '' S = ({a} : Set ℕ) := by
      rw [heq]
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp [hd0]
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
    rw [hs] at hcard
    have he : (1 : ℕ∞) = k := by simpa using hcard
    have : 1 = k := by exact_mod_cast he
    omega
  have hb : a + (k - 1) * d ≤ N := (Finset.mem_Icc.mp (hinterval (k - 1) (by omega))).2
  apply hbad a d ha hd hb
  intro i hi
  obtain ⟨x, hx, hv⟩ := hmem i hi
  obtain ⟨y, hy, hyv⟩ := hmem 0 (by omega)
  have hxcol := hcolor x hx
  have hycol := hcolor y hy
  change c x.val = b at hxcol
  change c y.val = b at hycol
  rw [hv] at hxcol
  simp only [zero_mul, add_zero] at hyv
  rw [hyv] at hycol
  exact hxcol.trans hycol.symm

theorem vdw_finite_certificate {r k N : ℕ} (hk : 2 ≤ k) (c : ℕ → Fin r)
    (hcert : ∀ a : Fin (N + 1), ∀ d : Fin (N / (k - 1) + 1),
      0 < a.val → 0 < d.val → a.val + (k - 1) * d.val ≤ N →
      ∃ i : Fin k, c (a.val + i.val * d.val) ≠ c a.val) :
    N < monoAPNumber r k := by
  apply vdw_numeric_obstruction hk c
  intro a d ha hd hb hm
  have haN : a < N + 1 := by omega
  have hdN : d < N / (k - 1) + 1 := by
    have hmul : d * (k - 1) ≤ N := by nlinarith
    have h := (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mpr hmul
    omega
  obtain ⟨i, hi⟩ := hcert ⟨a, haN⟩ ⟨d, hdN⟩ ha hd hb
  exact hi (hm i.val i.isLt)

end OpenProofs.Lib.VanDerWaerdenNumbers
