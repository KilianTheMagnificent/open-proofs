import OpenProofs.Lib.ProgressionDensity
/-!
# Positive density of monochromatic arithmetic progressions

An original counting proof using Mathlib's Hales-Jewett theorem. Extract a
finite interval length W, apply it to a rectangle of translated and scaled
intervals, and encode every occurrence by one short progression and two
indices below W. This gives a bound with coefficient 1/(16*W^3).
-/
namespace OpenProofs.Lib.ProgressionLowerBounds
open Finset Combinatorics

theorem ap_vdw_finite (k : ℕ) (hk : 0<k) :
    ∃ W : ℕ, 0<W ∧ ∀ c : ℕ → Bool, ∃ a d : ℕ,
      0<a ∧ 0<d ∧ a+(k-1)*d≤W ∧ ∀ i<k, c (a+i*d)=c a := by
  classical
  obtain ⟨ι,inst,hι⟩ := Line.exists_mono_in_high_dimension (Fin k) Bool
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


theorem ap_rectangle_cover_count (S Q : Finset (ℕ×ℕ)) (W : ℕ)
    (hcover : ∀ p : S, ∃ q : Q, ∃ b e : Fin W,
      q.val.1=p.val.1+b.val*p.val.2 ∧ q.val.2=(e.val+1)*p.val.2) :
    S.card ≤ Q.card*W^2 := by
  classical
  choose q b e heq using hcover
  let f : S → Q×Fin W×Fin W := fun p => (q p,b p,e p)
  have hf : Function.Injective f := by
    intro p p' hh
    have hq : (q p).val=(q p').val := congrArg (fun z : Q×Fin W×Fin W => z.1.val) hh
    have hb : (b p).val=(b p').val := congrArg (fun z : Q×Fin W×Fin W => z.2.1.val) hh
    have he : (e p).val=(e p').val := congrArg (fun z : Q×Fin W×Fin W => z.2.2.val) hh
    have hqd : ((e p).val+1)*p.val.2=((e p').val+1)*p'.val.2 := by
      rw [← (heq p).2,← (heq p').2]
      exact congrArg Prod.snd hq
    rw [he] at hqd
    have hd : p.val.2=p'.val.2 := Nat.eq_of_mul_eq_mul_left (by omega) hqd
    have hqa := congrArg Prod.fst hq
    rw [(heq p).1,(heq p').1,hb,hd] at hqa
    apply Subtype.ext
    exact Prod.ext (by omega) hd
  have hc := Fintype.card_le_of_injective f hf
  simpa [pow_two,Nat.mul_assoc] using hc


open Erdos1186

theorem ap_vdw_rectangle (k n W : ℕ) (hk : 2≤k) (hW0 : 0<W)
    (hW : ∀ c : ℕ → Bool, ∃ a d : ℕ, 0<a ∧ 0<d ∧ a+(k-1)*d≤W ∧
      ∀ i<k, c (a+i*d)=c a) (c : ℕ → Bool) :
    (n/2)*(n/(2*W)) ≤ W^2*monoCount k n c := by
  classical
  let S : Finset (ℕ×ℕ) := Icc 1 (n/2) ×ˢ Icc 1 (n/(2*W))
  let Q : Finset (ℕ×ℕ) := (Icc 1 n ×ˢ Icc 1 n).filter (fun q =>
    q.1+(k-1)*q.2≤n ∧ ∀ i<k, c (q.1+i*q.2)=c q.1)
  have hcover : ∀ p : S, ∃ q : Q, ∃ b e : Fin W,
      q.val.1=p.val.1+b.val*p.val.2 ∧ q.val.2=(e.val+1)*p.val.2 := by
    intro p
    let a := p.val.1
    let d := p.val.2
    have hmem := mem_product.mp p.property
    have ha : 1≤a ∧ a≤n/2 := mem_Icc.mp hmem.1
    have hd : 1≤d ∧ d≤n/(2*W) := mem_Icc.mp hmem.2
    have h2a : 2*a≤n := (Nat.mul_le_mul_left 2 ha.2).trans (Nat.mul_div_le n 2)
    have h2d : (2*W)*d≤n := (Nat.mul_le_mul_left (2*W) hd.2).trans (Nat.mul_div_le n (2*W))
    have hlong : a+(W-1)*d≤n := by
      have hmul := Nat.mul_le_mul_right d (Nat.sub_le W 1)
      nlinarith
    let C : ℕ → Bool := fun j => c (a+(j-1)*d)
    obtain ⟨b,e,hb,he,hend,hm⟩ := hW C
    have hbW : b≤W := by omega
    have heW : e≤W := by
      have hh : e≤(k-1)*e := by
        calc e = 1*e := by simp
             _ ≤ (k-1)*e := Nat.mul_le_mul_right e (by omega)
      omega
    have hsub : b-1+(k-1)*e≤W-1 := by omega
    have hqend : a+(b-1)*d+(k-1)*(e*d)≤n := by
      calc
        _ = a+((b-1)+(k-1)*e)*d := by ring
        _ ≤ a+(W-1)*d := Nat.add_le_add_left (Nat.mul_le_mul_right d hsub) a
        _ ≤ n := hlong
    have hqd : 0<e*d := Nat.mul_pos he (by omega)
    have hqdle : e*d≤n := by
      have hh : e*d≤(k-1)*(e*d) := by
        calc e*d = 1*(e*d) := by simp
             _ ≤ (k-1)*(e*d) := Nat.mul_le_mul_right (e*d) (by omega)
      omega
    have hq : (a+(b-1)*d,e*d)∈Q := by
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        mem_Icc.mpr ⟨by omega,hqdle⟩⟩,hqend,?_⟩
      intro i hi
      have hh := hm i hi
      change c (a+(b+i*e-1)*d)=c (a+(b-1)*d) at hh
      have hid : b+i*e-1=(b-1)+i*e := by omega
      rw [hid] at hh
      convert hh using 1
      congr 1
      ring
    refine ⟨⟨(a+(b-1)*d,e*d),hq⟩,⟨b-1,by omega⟩,⟨e-1,by omega⟩,rfl,?_⟩
    simp only [Nat.sub_add_cancel (by omega : 1≤e)]
    rfl
  have hh := ap_rectangle_cover_count S Q W hcover
  simpa [S,Q,monoCount,Nat.mul_comm] using hh


theorem ap_rectangle_large {n W : ℕ} (hW : 0<W) (hn : 4*W≤n) :
    n^2 ≤ 16*W*((n/2)*(n/(2*W))) := by
  have hA : n≤4*(n/2) := by omega
  have hDpos : 0<n/(2*W) := Nat.div_pos (by omega) (by omega)
  have hmod := Nat.mod_lt n (by omega : 0<2*W)
  have hdiv := Nat.div_add_mod n (2*W)
  have hmul : 2*W≤2*W*(n/(2*W)) := by
    simpa using Nat.mul_le_mul_left (2*W) (by omega : 1≤n/(2*W))
  have hD : n≤4*W*(n/(2*W)) := by nlinarith
  calc
    n^2 = n*n := by ring
    _ ≤ (4*(n/2))*(4*W*(n/(2*W))) := Nat.mul_le_mul hA hD
    _ = _ := by ring

theorem ap_vdw_numeric (k n W : ℕ) (hk : 2≤k) (hW0 : 0<W)
    (hW : ∀ c : ℕ → Bool, ∃ a d : ℕ, 0<a ∧ 0<d ∧ a+(k-1)*d≤W ∧
      ∀ i<k, c (a+i*d)=c a) (hn : 4*W≤n) (c : ℕ → Bool) :
    n^2≤16*W^3*monoCount k n c := by
  calc
    _ ≤ 16*W*((n/2)*(n/(2*W))) := ap_rectangle_large hW0 hn
    _ ≤ 16*W*(W^2*monoCount k n c) :=
      Nat.mul_le_mul_left (16*W) (ap_vdw_rectangle k n W hk hW0 hW c)
    _ = _ := by ring


open Filter OpenProofs.Lib.ProgressionDensity

theorem ap_minimum_attained (k n : ℕ) : ∃ c : ℕ → Bool, monoCount k n c=minMonoCount k n := by
  unfold minMonoCount
  exact Nat.sInf_mem (s:={m : ℕ | ∃ c : ℕ → Bool, monoCount k n c=m})
    ⟨monoCount k n (fun _ => false),fun _ => false,rfl⟩

theorem ap_vdw_density (k : ℕ) (hk : 2≤k) : 0<δ k := by
  obtain ⟨W,hW0,hW⟩ := ap_vdw_finite k (by omega)
  have hpos : 0<(16:ℝ)*(W:ℝ)^3 := by positivity
  have hlower : 1/((16:ℝ)*(W:ℝ)^3)≤δ k := by
    apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (ap_normalized_le_one k))
    filter_upwards [eventually_ge_atTop (4*W)] with n hn
    obtain ⟨c,hc⟩ := ap_minimum_attained k n
    have hnumeric := ap_vdw_numeric k n W hk hW0 hW hn c
    rw [hc] at hnumeric
    have hr : (n:ℝ)^2≤16*(W:ℝ)^3*(minMonoCount k n:ℝ) := by exact_mod_cast hnumeric
    have hnpos : 0<(n:ℝ)^2 := by
      have : 0<n := by omega
      positivity
    apply (le_div_iff₀ hnpos).mpr
    calc
      _ = (n:ℝ)^2/(16*(W:ℝ)^3) := by ring
      _ ≤ (minMonoCount k n:ℝ) := (div_le_iff₀ hpos).mpr (by nlinarith only [hr])
  exact (one_div_pos.mpr hpos).trans_le hlower

end OpenProofs.Lib.ProgressionLowerBounds
