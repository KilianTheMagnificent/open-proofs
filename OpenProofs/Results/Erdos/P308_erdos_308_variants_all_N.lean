import FormalConjectures.ErdosProblems.«308»

/-!
# Proof of Erdős Problem 308 (`erdos_308.variants.all_N`)

Proves `∀ N ≥ 1, ∃ m, Erdos308.representable N = Set.Icc 1 m` uniformly for every `N ≥ 1`
using pure rational and elementary integer arithmetic (no real analysis, no prime number bounds,
and no finite casework).
-/

open Erdos308 Finset

namespace OpenProofs.Erdos308

/- ## Section 1: Core definitions -/

private def unitSum (S : Finset ℕ) : ℚ := ∑ n ∈ S, (1 : ℚ) / (n : ℚ)

private def DenCoprime (p : ℕ) (x : ℚ) : Prop := ¬ p ∣ x.den

private def oddPrimesLe (m : ℕ) : Finset ℕ := (Finset.Icc 3 m).filter Nat.Prime

private def eMax (N q : ℕ) : ℕ := Nat.log q (N / (q - 1))

private def aVal (N q e : ℕ) : ℕ := Nat.log 2 (N / (q ^ e * (q - 1)))

private def ctrlSet (N q e : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q - 1)).image (fun r => q ^ e * 2 ^ aVal N q e * r)

private def primeCtrls (N q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (eMax N q)).biUnion (fun e => ctrlSet N q e)

private def allCtrls (N : ℕ) : Finset ℕ :=
  (oddPrimesLe (Nat.sqrt N)).biUnion (fun q => primeCtrls N q)

private def P2pos (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.log 2 N)).image (fun i => 2 ^ i)

private def P2 (N : ℕ) : Finset ℕ := insert 1 (P2pos N)

private def CSet (N : ℕ) : Finset ℕ := P2 N ∪ allCtrls N

private def A0 (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n =>
    (∀ p ∈ n.primeFactors, p ≤ max 2 (Nat.sqrt N)) ∧
    (∀ q ∈ oddPrimesLe (Nat.sqrt N), q ^ (n.factorization q) * (q - 1) ≤ N))

private def badSmooth (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n =>
    (∀ p ∈ n.primeFactors, p ≤ max 2 (Nat.sqrt N)) ∧ n ∉ A0 N)

private def oddPrimesList (m : ℕ) : List ℕ :=
  (List.range (m + 1)).filter (fun q => decide (3 ≤ q ∧ q.Prime))

private def ctrlPairs (N : ℕ) : List (ℕ × ℕ) :=
  (oddPrimesList (Nat.sqrt N)).flatMap fun q =>
    (List.range (eMax N q)).map fun j => (q, j + 1)

private def countP (P : List (ℕ × ℕ)) (p : ℕ) : ℕ :=
  (P.filter (fun x => decide (x.1 = p))).length

/- ## Section 2: `unitSum` and `DenCoprime` arithmetic -/

private lemma unitSum_nonneg (S : Finset ℕ) : 0 ≤ unitSum S :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma unitSum_mono {S T : Finset ℕ} (h : S ⊆ T) : unitSum S ≤ unitSum T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

private lemma unitSum_union_disjoint {S T : Finset ℕ} (h : Disjoint S T) :
    unitSum (S ∪ T) = unitSum S + unitSum T :=
  Finset.sum_union h

private lemma unitSum_sdiff {S T : Finset ℕ} (h : T ⊆ S) :
    unitSum (S \ T) = unitSum S - unitSum T := by
  have h1 := Finset.sum_sdiff h (f := fun n : ℕ => (1 : ℚ) / (n : ℚ))
  unfold unitSum
  linarith

private lemma unitSum_erase {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) :
    unitSum (S.erase a) = unitSum S - (1 : ℚ) / (a : ℚ) := by
  have h1 := Finset.add_sum_erase S (fun n : ℕ => (1 : ℚ) / (n : ℚ)) ha
  unfold unitSum
  linarith

private lemma unitSum_biUnion_le {ι : Type*} [DecidableEq ι] (I : Finset ι) (F : ι → Finset ℕ) :
    unitSum (I.biUnion F) ≤ ∑ i ∈ I, unitSum (F i) := by
  induction I using Finset.induction_on with
  | empty => simp [unitSum]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : unitSum (F a ∪ s.biUnion F) ≤ unitSum (F a) + unitSum (s.biUnion F) := by
      unfold unitSum
      have h1 := Finset.sum_union_inter (s₁ := F a) (s₂ := s.biUnion F)
        (f := fun n : ℕ => (1 : ℚ) / (n : ℚ))
      have hnn : 0 ≤ ∑ n ∈ F a ∩ s.biUnion F, (1 : ℚ) / (n : ℚ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    linarith

private lemma list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℚ) :
    (L.flatMap f).sum = (L.map (fun a => (f a).sum)).sum := by
  induction L with
  | nil => simp
  | cons a s ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (f : α → ℚ) :
    (L.map f).sum = ∑ a ∈ L.toFinset, f a := by
  induction L with
  | nil => simp
  | cons a s ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hs⟩
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using ha), ih hs]

private lemma denCoprime_zero {p : ℕ} (hp : p.Prime) : DenCoprime p 0 := by
  simpa [DenCoprime] using hp.not_dvd_one

private lemma denCoprime_natCast {p : ℕ} (hp : p.Prime) (k : ℕ) : DenCoprime p (k : ℚ) := by
  simpa [DenCoprime] using hp.not_dvd_one

private lemma denCoprime_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : DenCoprime p x) (hy : DenCoprime p y) : DenCoprime p (x + y) := by
  intro h
  rcases hp.dvd_mul.mp (h.trans (Rat.add_den_dvd x y)) with h1 | h2
  · exact hx h1
  · exact hy h2

private lemma denCoprime_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : DenCoprime p x) (hy : DenCoprime p y) : DenCoprime p (x - y) := by
  intro h
  rcases hp.dvd_mul.mp (h.trans (Rat.sub_den_dvd x y)) with h1 | h2
  · exact hx h1
  · exact hy h2

private lemma denCoprime_mul_nat {p : ℕ} (_hp : p.Prime) (m : ℕ) {x : ℚ}
    (hx : DenCoprime p x) : DenCoprime p ((m : ℚ) * x) := by
  intro h
  have hd : ((m : ℚ) * x).den ∣ x.den := by
    simpa using Rat.mul_den_dvd (m : ℚ) x
  exact hx (h.trans hd)

private lemma denCoprime_one_div_nat {p n : ℕ} (hn : 0 < n) (hnd : ¬ p ∣ n) :
    DenCoprime p ((1 : ℚ) / (n : ℚ)) := by
  rw [DenCoprime, one_div, Rat.inv_natCast_den_of_pos hn]
  exact hnd

private lemma denCoprime_sum {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ i ∈ S, DenCoprime p (f i)) : DenCoprime p (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using denCoprime_zero hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact denCoprime_add hp (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma denCoprime_pow_mul_one_div {p e n : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hfac : n.factorization p ≤ e) :
    DenCoprime p ((p : ℚ) ^ e * ((1 : ℚ) / (n : ℚ))) := by
  set k := n.factorization p
  set m := ordCompl[p] n
  have hm_pos : 0 < m := Nat.ordCompl_pos p hn.ne'
  have hm_ndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
  have hn_eq : n = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hterm : (p : ℚ) ^ e * ((1 : ℚ) / (n : ℚ)) = ((p ^ (e - k) : ℕ) : ℚ) * ((1 : ℚ) / (m : ℚ)) := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hpk0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k hp0
    have he_eq : e = (e - k) + k := (Nat.sub_add_cancel hfac).symm
    rw [hn_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    conv_lhs => rw [he_eq, pow_add]
    field_simp
  rw [hterm]
  exact denCoprime_mul_nat hp (p ^ (e - k)) (denCoprime_one_div_nat hm_pos hm_ndvd)

private lemma denCoprime_pow_mul_unitSum {p e : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hpos : ∀ n ∈ S, 0 < n) (hfac : ∀ n ∈ S, n.factorization p ≤ e) :
    DenCoprime p ((p : ℚ) ^ e * unitSum S) := by
  rw [unitSum, Finset.mul_sum]
  exact denCoprime_sum hp S _ fun n hn => denCoprime_pow_mul_one_div hp (hpos n hn) (hfac n hn)

private lemma denCoprime_div_of_dvd_num {p : ℕ} (hp : p.Prime) {X : ℚ}
    (hden : DenCoprime p X) (hnum : (p : ℤ) ∣ X.num) :
    DenCoprime p (X / (p : ℚ)) := by
  obtain ⟨k, hk⟩ := hnum
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hd0 : (X.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr X.den_nz
  set d : ℕ := X.den
  have hX : X = ((p : ℚ) * (k : ℚ)) / (d : ℚ) := by
    have h0 : X = (X.num : ℚ) / (d : ℚ) := (Rat.num_div_den X).symm
    rw [hk] at h0
    simpa using h0
  have heq : X / (p : ℚ) = Rat.divInt k (d : ℤ) := by
    rw [Rat.divInt_eq_div, hX]
    push_cast
    field_simp
  rw [DenCoprime, heq]
  intro hd
  have hd1 : ((Rat.divInt k (X.den : ℤ)).den : ℤ) ∣ (X.den : ℤ) := Rat.den_dvd k (X.den : ℤ)
  exact hden (hd.trans (Int.ofNat_dvd.mp hd1))

private lemma den_eq_one_of_denCoprime_all {x : ℚ} (h : ∀ p, p.Prime → DenCoprime p x) : x.den = 1 := by
  by_contra hne
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  exact h p hp hd

/-- Single-element modular elimination step at `(p, e)`. -/
private lemma denCoprime_mul_pow_elim {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ e)
    (a : ℕ) (S : ℚ) (hS : DenCoprime p ((p : ℚ) ^ e * S)) :
    DenCoprime p ((p : ℚ) ^ (e - 1) * S) ∨
      ∃ r ∈ Finset.Icc 1 (p - 1),
        DenCoprime p ((p : ℚ) ^ (e - 1) * (S - (1 : ℚ) / ((p ^ e * 2 ^ a * r : ℕ) : ℚ))) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set X : ℚ := (p : ℚ) ^ e * S
  have hpow : (p : ℚ) ^ e = (p : ℚ) ^ (e - 1) * (p : ℚ) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  have hdiv_S : (p : ℚ) ^ (e - 1) * S = X / (p : ℚ) := by
    rw [show X = (p : ℚ) ^ (e - 1) * (p : ℚ) * S by rw [← hpow]]
    field_simp
  by_cases hnum : (p : ℤ) ∣ X.num
  · left
    rw [hdiv_S]
    exact denCoprime_div_of_dvd_num hp hS hnum
  · right
    have : Fact p.Prime := ⟨hp⟩
    have hXnum_ne : (X.num : ZMod p) ≠ 0 :=
      fun h => hnum ((CharP.intCast_eq_zero_iff (ZMod p) p X.num).mp h)
    have hXden_ne : (X.den : ZMod p) ≠ 0 :=
      fun h => hS ((CharP.cast_eq_zero_iff (ZMod p) p X.den).mp h)
    have h2a_ndvd : ¬ p ∣ 2 ^ a := by
      intro h
      have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
      omega
    have h2a_ne : ((2 ^ a : ℕ) : ZMod p) ≠ 0 :=
      fun h => h2a_ndvd ((CharP.cast_eq_zero_iff (ZMod p) p (2 ^ a)).mp h)
    set t : ZMod p := (X.num : ZMod p) * (X.den : ZMod p)⁻¹
    have ht_ne : t ≠ 0 := mul_ne_zero hXnum_ne (inv_ne_zero hXden_ne)
    set u : ZMod p := ((2 ^ a : ℕ) : ZMod p)⁻¹ * t⁻¹
    have hu_ne : u ≠ 0 := mul_ne_zero (inv_ne_zero h2a_ne) (inv_ne_zero ht_ne)
    set r : ℕ := u.val
    have hr_lt : r < p := ZMod.val_lt u
    have hr_pos : 0 < r := by
      by_contra h
      have hr0 : u.val = 0 := by omega
      apply hu_ne
      rw [← ZMod.natCast_zmod_val u, hr0, Nat.cast_zero]
    refine ⟨r, Finset.mem_Icc.mpr ⟨hr_pos, by omega⟩, ?_⟩
    set D : ℕ := 2 ^ a * r
    have hD_pos : 0 < D := Nat.mul_pos (by positivity) hr_pos
    have hr_ndvd : ¬ p ∣ r := Nat.not_dvd_of_pos_of_lt hr_pos hr_lt
    have hD_ndvd : ¬ p ∣ D := fun h => (hp.dvd_mul.mp h).elim h2a_ndvd hr_ndvd
    have hD_ne : (D : ZMod p) ≠ 0 :=
      fun h => hD_ndvd ((CharP.cast_eq_zero_iff (ZMod p) p D).mp h)
    set X' : ℚ := X - ((D : ℚ))⁻¹
    have hX'_eq : (p : ℚ) ^ e * (S - (1 : ℚ) / ((p ^ e * 2 ^ a * r : ℕ) : ℚ)) = X' := by
      have h2a0 : (2 : ℚ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
      have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      have hpe0 : (p : ℚ) ^ e ≠ 0 := pow_ne_zero e hp0
      simp only [X', X, D]
      push_cast
      field_simp
    have hdiv_S' :
        (p : ℚ) ^ (e - 1) * (S - (1 : ℚ) / ((p ^ e * 2 ^ a * r : ℕ) : ℚ)) = X' / (p : ℚ) := by
      rw [← hX'_eq, hpow]
      field_simp
    have hX'_den : DenCoprime p X' := by
      refine denCoprime_sub hp hS ?_
      rw [DenCoprime, Rat.inv_natCast_den_of_pos hD_pos]
      exact hD_ndvd
    have hX'_num : (p : ℤ) ∣ X'.num := by
      have hsub := Rat.substr_num_den' X ((D : ℚ)⁻¹)
      rw [Rat.inv_natCast_num_of_pos hD_pos, Rat.inv_natCast_den_of_pos hD_pos] at hsub
      have hcast := congr_arg (Int.cast : ℤ → ZMod p) hsub
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast] at hcast
      have hDu : (D : ZMod p) = ((2 ^ a : ℕ) : ZMod p) * u := by
        simp only [D, Nat.cast_mul, r, ZMod.natCast_zmod_val]
      have hcancel : (X.num : ZMod p) * (D : ZMod p) = (X.den : ZMod p) := by
        rw [hDu, show u = ((2 ^ a : ℕ) : ZMod p)⁻¹ * t⁻¹ from rfl]
        have h1 : ((2 ^ a : ℕ) : ZMod p) * (((2 ^ a : ℕ) : ZMod p)⁻¹ * t⁻¹) = t⁻¹ := by
          rw [← mul_assoc, mul_inv_cancel₀ h2a_ne, one_mul]
        rw [h1]
        simp only [t, mul_inv, inv_inv]
        rw [← mul_assoc, mul_inv_cancel₀ hXnum_ne, one_mul]
      rw [hcancel, one_mul, sub_self, zero_mul] at hcast
      have hzero : (X'.num : ZMod p) = 0 := by
        rcases mul_eq_zero.mp hcast with h1 | h2
        · rcases mul_eq_zero.mp h1 with h1a | h1b
          · exact h1a
          · exact (hXden_ne h1b).elim
        · exact (hD_ne h2).elim
      exact (CharP.intCast_eq_zero_iff (ZMod p) p X'.num).mp hzero
    rw [hdiv_S']
    exact denCoprime_div_of_dvd_num hp hX'_den hX'_num

/- ## Section 3: Structural properties of `ctrlSet`, `P2`, `A0`, and `ctrlPairs` -/

private lemma mem_oddPrimesLe {m q : ℕ} : q ∈ oddPrimesLe m ↔ 3 ≤ q ∧ q ≤ m ∧ q.Prime := by
  simp only [oddPrimesLe, Finset.mem_filter, Finset.mem_Icc]
  tauto

private lemma eMax_pos {N q : ℕ} (hq : q ∈ oddPrimesLe (Nat.sqrt N)) : 1 ≤ eMax N q := by
  obtain ⟨hq3, hqy, hqp⟩ := mem_oddPrimesLe.mp hq
  have hqq : q * q ≤ N := (Nat.mul_self_le_mul_self hqy).trans (Nat.sqrt_le N)
  have hq1 : q * (q - 1) ≤ N := (Nat.mul_le_mul_left q (by omega)).trans hqq
  have hdiv : q ≤ N / (q - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hq1
  rw [eMax]
  exact Nat.le_log_of_pow_le hqp.one_lt (by simpa using hdiv)

private lemma pow_mul_sub_one_le_iff {N q e : ℕ} (hq : q ∈ oddPrimesLe (Nat.sqrt N)) :
    q ^ e * (q - 1) ≤ N ↔ e ≤ eMax N q := by
  obtain ⟨hq3, hqy, hqp⟩ := mem_oddPrimesLe.mp hq
  have hqq : q * q ≤ N := (Nat.mul_self_le_mul_self hqy).trans (Nat.sqrt_le N)
  have hdiv_pos : 0 < N / (q - 1) := by
    have : q ≤ N / (q - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr
      ((Nat.mul_le_mul_left q (by omega)).trans hqq)
    omega
  rw [eMax, Nat.le_log_iff_pow_le hqp.one_lt hdiv_pos.ne', Nat.le_div_iff_mul_le (by omega)]

private lemma ctrl_le_N {N q e r : ℕ} (hq : q ∈ oddPrimesLe (Nat.sqrt N))
    (he : e ≤ eMax N q) (hr : r ≤ q - 1) :
    q ^ e * 2 ^ aVal N q e * r ≤ N := by
  obtain ⟨hq3, _, hqp⟩ := mem_oddPrimesLe.mp hq
  have hbase : q ^ e * (q - 1) ≤ N := (pow_mul_sub_one_le_iff hq).mpr he
  have hbase_pos : 0 < q ^ e * (q - 1) := Nat.mul_pos (pow_pos hqp.pos e) (by omega)
  have hdiv_ne : N / (q ^ e * (q - 1)) ≠ 0 := (Nat.div_pos hbase hbase_pos).ne'
  have h2a : 2 ^ aVal N q e ≤ N / (q ^ e * (q - 1)) := Nat.pow_log_le_self 2 hdiv_ne
  have hmul : 2 ^ aVal N q e * (q ^ e * (q - 1)) ≤ N :=
    (Nat.le_div_iff_mul_le hbase_pos).mp h2a
  calc
    q ^ e * 2 ^ aVal N q e * r ≤ q ^ e * 2 ^ aVal N q e * (q - 1) :=
      Nat.mul_le_mul_left _ hr
    _ = 2 ^ aVal N q e * (q ^ e * (q - 1)) := by ring
    _ ≤ N := hmul

private lemma ctrl_elem_prime_le {q e a r p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hr1 : 1 ≤ r) (hr2 : r ≤ q - 1) (hp : p.Prime) (hd : p ∣ q ^ e * 2 ^ a * r) :
    p ≤ q := by
  rcases hp.dvd_mul.mp hd with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h1a | h1b
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1a); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h1b); omega
  · have := Nat.le_of_dvd (by omega) h2; omega

private lemma ctrl_elem_factorization_self {q e a r : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hr1 : 1 ≤ r) (hr2 : r ≤ q - 1) :
    (q ^ e * 2 ^ a * r).factorization q = e := by
  have hqe_ne : q ^ e ≠ 0 := (pow_pos hq.pos e).ne'
  have h2a_ne : 2 ^ a ≠ 0 := by positivity
  have hr_ne : r ≠ 0 := by omega
  rw [Nat.factorization_mul (mul_ne_zero hqe_ne h2a_ne) hr_ne,
    Nat.factorization_mul hqe_ne h2a_ne]
  simp only [Finsupp.add_apply, hq.factorization_pow, Finsupp.single_eq_same]
  have h2a_z : (2 ^ a).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h); omega
  have hr_z : r.factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  omega

private lemma ctrl_elem_factorization_lt {q e a r l : ℕ} (hq : q.Prime) (_hq3 : 3 ≤ q)
    (hr1 : 1 ≤ r) (_hr2 : r ≤ q - 1) (hl : l.Prime) (hl3 : 3 ≤ l) (hlq : l < q) :
    (q ^ e * 2 ^ a * r).factorization l = r.factorization l := by
  have hqe_ne : q ^ e ≠ 0 := (pow_pos hq.pos e).ne'
  have h2a_ne : 2 ^ a ≠ 0 := by positivity
  have hr_ne : r ≠ 0 := by omega
  rw [Nat.factorization_mul (mul_ne_zero hqe_ne h2a_ne) hr_ne,
    Nat.factorization_mul hqe_ne h2a_ne]
  simp only [Finsupp.add_apply]
  have hqe_z : (q ^ e).factorization l = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hl hq).mp (hl.dvd_of_dvd_pow h); omega
  have h2a_z : (2 ^ a).factorization l = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h); omega
  omega

private lemma mem_ctrlSet_dvd {N q e c : ℕ} (he : 1 ≤ e) (hc : c ∈ ctrlSet N q e) : q ∣ c := by
  rcases Finset.mem_image.mp hc with ⟨r, _, rfl⟩
  exact (dvd_pow_self q (by omega)).trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))

private lemma mem_ctrlSet_prime_le {N q e c p : ℕ} (hq : q ∈ oddPrimesLe (Nat.sqrt N))
    (hc : c ∈ ctrlSet N q e) (hp : p.Prime) (hd : p ∣ c) : p ≤ q := by
  obtain ⟨hq3, _, hqp⟩ := mem_oddPrimesLe.mp hq
  rcases Finset.mem_image.mp hc with ⟨r, hr, rfl⟩
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  exact ctrl_elem_prime_le hqp hq3 hr1 hr2 hp hd

private lemma mem_ctrlSet_pos {N q e c : ℕ} (hq : q ∈ oddPrimesLe (Nat.sqrt N))
    (hc : c ∈ ctrlSet N q e) : 0 < c := by
  obtain ⟨_, _, hqp⟩ := mem_oddPrimesLe.mp hq
  rcases Finset.mem_image.mp hc with ⟨r, hr, rfl⟩
  obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
  exact Nat.mul_pos (Nat.mul_pos (pow_pos hqp.pos e) (by positivity)) (by omega)

private lemma mem_ctrlSet_factorization_self {N q e c : ℕ} (hq : q ∈ oddPrimesLe (Nat.sqrt N))
    (hc : c ∈ ctrlSet N q e) : c.factorization q = e := by
  obtain ⟨hq3, _, hqp⟩ := mem_oddPrimesLe.mp hq
  rcases Finset.mem_image.mp hc with ⟨r, hr, rfl⟩
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  exact ctrl_elem_factorization_self hqp hq3 hr1 hr2

private lemma disjoint_ctrlSet {N q₁ e₁ q₂ e₂ : ℕ}
    (hq1 : q₁ ∈ oddPrimesLe (Nat.sqrt N)) (hq2 : q₂ ∈ oddPrimesLe (Nat.sqrt N))
    (he1 : 1 ≤ e₁) (he2 : 1 ≤ e₂) (hne : (q₁, e₁) ≠ (q₂, e₂)) :
    Disjoint (ctrlSet N q₁ e₁) (ctrlSet N q₂ e₂) := by
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · have hqp2 := (mem_oddPrimesLe.mp hq2).2.2
    have hle := mem_ctrlSet_prime_le hq1 hc1 hqp2 (mem_ctrlSet_dvd he2 hc2)
    omega
  · have he_ne : e₁ ≠ e₂ := fun h => hne (by rw [h])
    have hf1 := mem_ctrlSet_factorization_self hq1 hc1
    have hf2 := mem_ctrlSet_factorization_self hq2 hc2
    omega
  · have hqp1 := (mem_oddPrimesLe.mp hq1).2.2
    have hle := mem_ctrlSet_prime_le hq2 hc2 hqp1 (mem_ctrlSet_dvd he1 hc1)
    omega

private lemma disjoint_P2_allCtrls (N : ℕ) : Disjoint (P2 N) (allCtrls N) := by
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  rcases Finset.mem_biUnion.mp hc2 with ⟨q, hq, hcq⟩
  rcases Finset.mem_biUnion.mp hcq with ⟨e, he, hce⟩
  obtain ⟨hq3, _, hqp⟩ := mem_oddPrimesLe.mp hq
  have hdvd : q ∣ c := mem_ctrlSet_dvd (Finset.mem_Icc.mp he).1 hce
  rcases Finset.mem_insert.mp hc1 with rfl | hpos
  · exact hqp.not_dvd_one hdvd
  · rcases Finset.mem_image.mp hpos with ⟨i, _, rfl⟩
    have := Nat.le_of_dvd (by norm_num) (hqp.dvd_of_dvd_pow hdvd)
    omega

private lemma sum_inv_two_pow_Icc (E : ℕ) :
    ∑ i ∈ Finset.Icc 1 E, (1 : ℚ) / ((2 ^ i : ℕ) : ℚ) = 1 - (1 : ℚ) / ((2 ^ E : ℕ) : ℚ) := by
  induction E with
  | zero => simp
  | succ E ih =>
    have hsplit : Finset.Icc 1 (E + 1) = insert (E + 1) (Finset.Icc 1 E) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : E + 1 ∉ Finset.Icc 1 E := by simp
    rw [hsplit, Finset.sum_insert hmem, ih]
    push_cast
    have h2 : (2 : ℚ) ^ E ≠ 0 := pow_ne_zero E (by norm_num)
    rw [pow_succ]
    field_simp
    ring

private lemma one_not_mem_P2pos (N : ℕ) : 1 ∉ P2pos N := by
  intro h
  rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have h2 : 2 ≤ 2 ^ i := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) hi1
  omega

private lemma unitSum_P2_lt_two (N : ℕ) : unitSum (P2 N) < 2 := by
  have hEq : unitSum (P2 N) = 2 - (1 : ℚ) / ((2 ^ Nat.log 2 N : ℕ) : ℚ) := by
    unfold unitSum P2
    rw [Finset.sum_insert (one_not_mem_P2pos N)]
    unfold P2pos
    rw [Finset.sum_image]
    · rw [sum_inv_two_pow_Icc]; norm_num; ring
    · intro i _ j _ hij; exact Nat.pow_right_injective (by norm_num) hij
  rw [hEq]
  have : (0 : ℚ) < (1 : ℚ) / ((2 ^ Nat.log 2 N : ℕ) : ℚ) := by positivity
  linarith

private lemma one_mem_A0 {N : ℕ} (hN : 1 ≤ N) : 1 ∈ A0 N := by
  simp only [A0, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨le_rfl, hN⟩, by simp, fun q hq => ?_⟩
  obtain ⟨_, hqy, _⟩ := mem_oddPrimesLe.mp hq
  simp only [Nat.factorization_one, Finsupp.zero_apply, pow_zero, one_mul]
  have : q ≤ N := hqy.trans (Nat.sqrt_le_self N)
  omega

private lemma P2_subset_A0 {N : ℕ} (hN : 1 ≤ N) : P2 N ⊆ A0 N := by
  intro n hn
  rcases Finset.mem_insert.mp hn with rfl | hpos
  · exact one_mem_A0 hN
  · rcases Finset.mem_image.mp hpos with ⟨i, hi, rfl⟩
    obtain ⟨_, hi2⟩ := Finset.mem_Icc.mp hi
    have h2i_le : 2 ^ i ≤ N := Nat.pow_le_of_le_log (by omega) hi2
    simp only [A0, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_pow i 2 (by norm_num), h2i_le⟩, ?_, ?_⟩
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow hdvd)
      omega
    · intro q hq
      obtain ⟨hq3, hqy, hqp⟩ := mem_oddPrimesLe.mp hq
      have hfz : (2 ^ i).factorization q = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h
        have := Nat.le_of_dvd (by norm_num) (hqp.dvd_of_dvd_pow h)
        omega
      rw [hfz, pow_zero, one_mul]
      have : q ≤ N := hqy.trans (Nat.sqrt_le_self N)
      omega

private lemma allCtrls_subset_A0 (N : ℕ) : allCtrls N ⊆ A0 N := by
  intro c hc
  rcases Finset.mem_biUnion.mp hc with ⟨q, hq, hcq⟩
  rcases Finset.mem_biUnion.mp hcq with ⟨e, he, hce⟩
  obtain ⟨_, he2⟩ := Finset.mem_Icc.mp he
  obtain ⟨hq3, hqy, hqp⟩ := mem_oddPrimesLe.mp hq
  rcases Finset.mem_image.mp hce with ⟨r, hr, rfl⟩
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  have hc_pos : 1 ≤ q ^ e * 2 ^ aVal N q e * r :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hqp.pos e) (by positivity)) (by omega)
  have hc_le : q ^ e * 2 ^ aVal N q e * r ≤ N := ctrl_le_N hq he2 hr2
  simp only [A0, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hc_pos, hc_le⟩, ?_, ?_⟩
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have := (ctrl_elem_prime_le hqp hq3 hr1 hr2 hpp hdvd).trans hqy
    omega
  · intro l hl
    obtain ⟨hl3, hly, hlp⟩ := mem_oddPrimesLe.mp hl
    rcases lt_trichotomy l q with hlq | rfl | hql
    · rw [ctrl_elem_factorization_lt hqp hq3 hr1 hr2 hlp hl3 hlq]
      have hord : l ^ (r.factorization l) ≤ r := Nat.ordProj_le l (by omega)
      have hqq : q * q ≤ N := (Nat.mul_self_le_mul_self hqy).trans (Nat.sqrt_le N)
      calc
        l ^ (r.factorization l) * (l - 1) ≤ r * (l - 1) := Nat.mul_le_mul_right _ hord
        _ ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ N := hqq
    · rw [ctrl_elem_factorization_self hqp hq3 hr1 hr2]
      exact (pow_mul_sub_one_le_iff hq).mpr he2
    · have hfz : (q ^ e * 2 ^ aVal N q e * r).factorization l = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h
        have := ctrl_elem_prime_le hqp hq3 hr1 hr2 hlp h
        omega
      rw [hfz, pow_zero, one_mul]
      have : l ≤ N := hly.trans (Nat.sqrt_le_self N)
      omega

private lemma CSet_subset_A0 {N : ℕ} (hN : 1 ≤ N) : CSet N ⊆ A0 N :=
  Finset.union_subset (P2_subset_A0 hN) (allCtrls_subset_A0 N)

private lemma A0_subset_Icc (N : ℕ) : A0 N ⊆ Finset.Icc 1 N := Finset.filter_subset _ _


/- ## Section 4: `ctrlPairs` ordering, `countP`, and prefix elimination -/

private lemma mem_oddPrimesList {m q : ℕ} : q ∈ oddPrimesList m ↔ q ∈ oddPrimesLe m := by
  simp only [oddPrimesList, List.mem_filter, List.mem_range, decide_eq_true_eq, mem_oddPrimesLe]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, by omega, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨by omega, h1, h3⟩⟩

private lemma oddPrimesList_pairwise_lt (m : ℕ) : (oddPrimesList m).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private lemma oddPrimesList_nodup (m : ℕ) : (oddPrimesList m).Nodup :=
  (oddPrimesList_pairwise_lt m).imp fun h => ne_of_lt h

private lemma mem_ctrlPairs {N : ℕ} {x : ℕ × ℕ} :
    x ∈ ctrlPairs N ↔ x.1 ∈ oddPrimesLe (Nat.sqrt N) ∧ 1 ≤ x.2 ∧ x.2 ≤ eMax N x.1 := by
  rcases x with ⟨q, e⟩
  simp only [ctrlPairs, List.mem_flatMap, List.mem_map, List.mem_range, mem_oddPrimesList]
  constructor
  · rintro ⟨q', hq', j, hj, heq⟩
    injection heq with hq_eq he_eq
    subst hq_eq; subst he_eq
    exact ⟨hq', by omega, by omega⟩
  · rintro ⟨hq, he1, he2⟩
    exact ⟨q, hq, e - 1, by omega, by simp [Nat.sub_add_cancel he1]⟩

private lemma ctrlPairs_pairwise_lex (N : ℕ) :
    (ctrlPairs N).Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := by
  unfold ctrlPairs
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro q _
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => Or.inr ⟨rfl, by omega⟩
  · exact (oddPrimesList_pairwise_lt (Nat.sqrt N)).imp fun hlt a ha b hb => by
      rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
      exact Or.inl hlt

private lemma ctrlPairs_nodup (N : ℕ) : (ctrlPairs N).Nodup :=
  (ctrlPairs_pairwise_lex N).imp fun h heq => by
    subst heq
    rcases h with h1 | ⟨_, h2⟩ <;> omega

private lemma list_flatMap_eq_single_of_nodup {α β : Type*} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (a : α) (ha : a ∈ L) (f : α → List β)
    (hzero : ∀ x ∈ L, x ≠ a → f x = []) :
    L.flatMap f = f a := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hxa, hxs⟩
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hrest : xs.flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro y hy
        exact hzero y (List.mem_cons_of_mem a hy) (fun h => hxa (h ▸ hy))
      rw [hrest, List.append_nil]
    · have hfx : f x = [] := hzero x (List.mem_cons_self ..) (fun h => hxa (h ▸ hmem))
      rw [hfx, List.nil_append]
      exact ih hxs hmem fun y hy hne => hzero y (List.mem_cons_of_mem x hy) hne

private lemma ctrlPairs_filter_eq {N q : ℕ} (hq : q ∈ oddPrimesLe (Nat.sqrt N)) :
    (ctrlPairs N).filter (fun x => decide (x.1 = q)) =
      (List.range (eMax N q)).map (fun j => (q, j + 1)) := by
  unfold ctrlPairs
  rw [List.filter_flatMap]
  rw [list_flatMap_eq_single_of_nodup (oddPrimesList (Nat.sqrt N)) (oddPrimesList_nodup _) q
    (mem_oddPrimesList.mpr hq)]
  · rw [List.filter_eq_self.mpr]
    intro x hx
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    simp
  · intro q' _ hne
    rw [List.filter_eq_nil_iff]
    intro x hx
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    simp [hne]

private lemma countP_ctrlPairs {N q : ℕ} (hq : q ∈ oddPrimesLe (Nat.sqrt N)) :
    countP (ctrlPairs N) q = eMax N q := by
  unfold countP
  rw [ctrlPairs_filter_eq hq, List.length_map, List.length_range]

private lemma countP_append_singleton (P' : List (ℕ × ℕ)) (q e p : ℕ) :
    countP (P' ++ [(q, e)]) p = if q = p then countP P' p + 1 else countP P' p := by
  unfold countP
  rw [List.filter_append, List.length_append]
  by_cases h : q = p <;> simp [h]

private lemma list_prefix_range_map_last {q e M : ℕ} {R' : List (ℕ × ℕ)}
    (hpref : R' ++ [(q, e)] <+: (List.range M).map (fun j => (q, j + 1))) :
    R'.length + 1 = e := by
  rcases hpref with ⟨T, hT⟩
  have hlen : R'.length < M := by
    have := congr_arg List.length hT
    simp only [List.length_append, List.length_singleton, List.length_map, List.length_range] at this
    omega
  have hget := congr_arg (fun l => l[R'.length]?) hT
  rw [List.append_assoc, List.getElem?_append_right (le_refl R'.length)] at hget
  simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero,
    List.getElem?_map, List.getElem?_range hlen, Option.map_some] at hget
  injection hget with hp
  injection hp with _ he
  omega

private lemma countP_eq_snd_of_prefix_append {N q e : ℕ} {P' : List (ℕ × ℕ)}
    (hP : P' ++ [(q, e)] <+: ctrlPairs N) :
    countP (P' ++ [(q, e)]) q = e := by
  have hmem : (q, e) ∈ ctrlPairs N := hP.subset (by simp)
  have hq : q ∈ oddPrimesLe (Nat.sqrt N) := (mem_ctrlPairs.mp hmem).1
  have hfilt : (P' ++ [(q, e)]).filter (fun x => decide (x.1 = q)) <+:
      (ctrlPairs N).filter (fun x => decide (x.1 = q)) := hP.filter _
  rw [ctrlPairs_filter_eq hq, List.filter_append] at hfilt
  simp only [List.filter_cons, decide_true, List.filter_nil] at hfilt
  have hlen := list_prefix_range_map_last hfilt
  rw [countP_append_singleton, if_pos rfl]
  exact hlen

private lemma countP_eq_eMax_of_lt_of_prefix_append {N q e p : ℕ} {P' : List (ℕ × ℕ)}
    (hP : P' ++ [(q, e)] <+: ctrlPairs N)
    (hp : p ∈ oddPrimesLe (Nat.sqrt N)) (hlt : p < q) :
    countP P' p = eMax N p := by
  rcases hP with ⟨S, hS⟩
  have hpw := ctrlPairs_pairwise_lex N
  rw [← hS, List.append_assoc, List.pairwise_append] at hpw
  have hS_nil : S.filter (fun x => decide (x.1 = p)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have hrel := hpw.2.1
    rw [List.singleton_append, List.pairwise_cons] at hrel
    have hqx := hrel.1 x hx
    have hle : q ≤ x.1 := by rcases hqx with h1 | ⟨h2, _⟩ <;> omega
    simp only [decide_eq_true_eq]
    omega
  have htot := countP_ctrlPairs hp
  unfold countP at htot ⊢
  rw [← hS, List.filter_append, List.filter_append, hS_nil, List.append_nil] at htot
  have hqne : q ≠ p := by omega
  simp [hqne] at htot
  exact htot

private lemma le_countP_of_mem_prefix {N q e : ℕ} {P : List (ℕ × ℕ)}
    (hP : P <+: ctrlPairs N) (hmem : (q, e) ∈ P) : e ≤ countP P q := by
  have hq : q ∈ oddPrimesLe (Nat.sqrt N) := (mem_ctrlPairs.mp (hP.subset hmem)).1
  have hfilt : P.filter (fun x => decide (x.1 = q)) <+:
      (List.range (eMax N q)).map (fun j => (q, j + 1)) := by
    rw [← ctrlPairs_filter_eq hq]
    exact hP.filter _
  set R := P.filter (fun x => decide (x.1 = q))
  have hmemR : (q, e) ∈ R := List.mem_filter.mpr ⟨hmem, by simp⟩
  rcases List.mem_iff_getElem.mp hmemR with ⟨i, hi, hget⟩
  rcases hfilt with ⟨T, hT⟩
  have hlen : R.length ≤ eMax N q := by
    have := congr_arg List.length hT
    simp only [List.length_append, List.length_map, List.length_range] at this
    omega
  have hiM : i < eMax N q := lt_of_lt_of_le hi hlen
  have hqget := congr_arg (fun l => l[i]?) hT
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hget,
    List.getElem?_map, List.getElem?_range hiM, Option.map_some] at hqget
  injection hqget with hp
  injection hp with _ he
  change e ≤ R.length
  omega

private lemma countP_eq_eMax_of_lt_mem_prefix {N q e p : ℕ} {P : List (ℕ × ℕ)}
    (hP : P <+: ctrlPairs N) (hmem : (q, e) ∈ P)
    (hp : p ∈ oddPrimesLe (Nat.sqrt N)) (hlt : p < q) :
    countP P p = eMax N p := by
  rcases List.append_of_mem hmem with ⟨L₁, L₂, rfl⟩
  have hP1 : L₁ ++ [(q, e)] <+: ctrlPairs N := by
    rcases hP with ⟨S, hS⟩
    refine ⟨L₂ ++ S, ?_⟩
    simpa [List.append_assoc] using hS
  have hle1 : eMax N p ≤ countP (L₁ ++ (q, e) :: L₂) p := by
    rw [← countP_eq_eMax_of_lt_of_prefix_append hP1 hp hlt]
    unfold countP
    rw [List.filter_append, List.length_append]
    omega
  have hle2 : countP (L₁ ++ (q, e) :: L₂) p ≤ eMax N p := by
    rw [← countP_ctrlPairs hp]
    unfold countP
    exact (hP.filter _).length_le
  omega

/-- Prefix odd-prime elimination via single-element modular erasure in reverse lex order. -/
private lemma eliminate_odd_prefix (N : ℕ) :
    ∀ P : List (ℕ × ℕ), P <+: ctrlPairs N →
    ∀ U : Finset ℕ,
      (∀ x ∈ P, ctrlSet N x.1 x.2 ⊆ U) →
      (∀ p, p.Prime → 2 < p → DenCoprime p ((p : ℚ) ^ (countP P p) * unitSum U)) →
      ∃ D ⊆ P.foldr (fun x acc => ctrlSet N x.1 x.2 ∪ acc) ∅,
        D ⊆ U ∧
        unitSum D ≤ (P.map (fun x => (1 : ℚ) / ((x.1 ^ x.2 * 2 ^ aVal N x.1 x.2 : ℕ) : ℚ))).sum ∧
        (∀ p, p.Prime → 2 < p → DenCoprime p (unitSum (U \ D))) := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ U _ hcop
    refine ⟨∅, Finset.empty_subset _, Finset.empty_subset _, by simp [unitSum], ?_⟩
    intro p hp hp2
    simpa [countP] using hcop p hp hp2
  | append_singleton P' x ih =>
    rcases x with ⟨q, e⟩
    intro hP U hctrl hcop
    have hP' : P' <+: ctrlPairs N := (List.prefix_append P' [(q, e)]).trans hP
    have hmem_qe : (q, e) ∈ ctrlPairs N := hP.subset (by simp)
    obtain ⟨hq_mem, he1, he2⟩ := mem_ctrlPairs.mp hmem_qe
    obtain ⟨hq3, hqy, hqp⟩ := mem_oddPrimesLe.mp hq_mem
    have hcnt_q : countP (P' ++ [(q, e)]) q = e := countP_eq_snd_of_prefix_append hP
    have hcnt'_q : countP P' q = e - 1 := by
      have := countP_append_singleton P' q e q
      rw [if_pos rfl, hcnt_q] at this
      omega
    have hfold_sub : P'.foldr (fun y acc => ctrlSet N y.1 y.2 ∪ acc) ∅ ⊆
        (P' ++ [(q, e)]).foldr (fun y acc => ctrlSet N y.1 y.2 ∪ acc) ∅ := by
      intro a ha
      clear hP hP' hctrl hcop ih hcnt_q hcnt'_q
      induction P' with
      | nil => simp at ha
      | cons z zs ihz =>
        simp only [List.cons_append, List.foldr_cons, Finset.mem_union] at ha ⊢
        rcases ha with hz | hzs
        · exact Or.inl hz
        · exact Or.inr (ihz hzs)
    have hctrl_mem_fold : ctrlSet N q e ⊆
        (P' ++ [(q, e)]).foldr (fun y acc => ctrlSet N y.1 y.2 ∪ acc) ∅ := by
      intro a ha
      clear hP hP' hctrl hcop ih hfold_sub hcnt_q hcnt'_q
      induction P' with
      | nil => simpa using ha
      | cons z zs ihz =>
        simp only [List.cons_append, List.foldr_cons, Finset.mem_union]
        exact Or.inr ihz
    have hcop_q : DenCoprime q ((q : ℚ) ^ e * unitSum U) := by
      rw [← hcnt_q]
      exact hcop q hqp (by omega)
    rcases denCoprime_mul_pow_elim hqp hq3 he1 (aVal N q e) (unitSum U) hcop_q with hno | ⟨r, hr, hyes⟩
    · have hcop' : ∀ p, p.Prime → 2 < p → DenCoprime p ((p : ℚ) ^ (countP P' p) * unitSum U) := by
        intro p hp hp2
        by_cases hpq : p = q
        · subst hpq; rw [hcnt'_q]; exact hno
        · have hc_eq : countP (P' ++ [(q, e)]) p = countP P' p := by
            rw [countP_append_singleton, if_neg (Ne.symm hpq)]
          rw [← hc_eq]; exact hcop p hp hp2
      obtain ⟨D, hDfold, hDU, hDsum, hDcop⟩ :=
        ih hP' U (fun y hy => hctrl y (List.mem_append_left _ hy)) hcop'
      refine ⟨D, hDfold.trans hfold_sub, hDU, ?_, hDcop⟩
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hnn : (0 : ℚ) ≤ (1 : ℚ) / ((q ^ e * 2 ^ aVal N q e : ℕ) : ℚ) := by positivity
      linarith
    · set c : ℕ := q ^ e * 2 ^ aVal N q e * r
      have hc_ctrl : c ∈ ctrlSet N q e := Finset.mem_image.mpr ⟨r, hr, rfl⟩
      have hc_U : c ∈ U := hctrl (q, e) (by simp) hc_ctrl
      set U₁ : Finset ℕ := U.erase c
      have hsum_U1 : unitSum U₁ = unitSum U - (1 : ℚ) / (c : ℚ) := unitSum_erase hc_U
      have hctrl1 : ∀ y ∈ P', ctrlSet N y.1 y.2 ⊆ U₁ := by
        intro y hy a ha
        have haU : a ∈ U := hctrl y (List.mem_append_left _ hy) ha
        have hne : a ≠ c := by
          intro hac
          subst hac
          have hnd : (P' ++ [(q, e)]).Nodup := (ctrlPairs_nodup N).sublist hP.sublist
          have hy_ne : y ≠ (q, e) := by
            rw [List.nodup_append] at hnd
            exact fun h => hnd.2.2 y hy (q, e) (by simp) h
          obtain ⟨hy_q, hy_e1, _⟩ := mem_ctrlPairs.mp (hP'.subset hy)
          have hdisj := disjoint_ctrlSet hy_q hq_mem hy_e1 he1 hy_ne
          exact Finset.disjoint_left.mp hdisj ha hc_ctrl
        exact Finset.mem_erase.mpr ⟨hne, haU⟩
      have hcop1 : ∀ p, p.Prime → 2 < p → DenCoprime p ((p : ℚ) ^ (countP P' p) * unitSum U₁) := by
        intro p hp hp2
        by_cases hpq : p = q
        · subst hpq
          rw [hcnt'_q, hsum_U1]
          exact hyes
        · have hc_eq : countP (P' ++ [(q, e)]) p = countP P' p := by
            rw [countP_append_singleton, if_neg (Ne.symm hpq)]
          have hU_p : DenCoprime p ((p : ℚ) ^ (countP P' p) * unitSum U) := by
            rw [← hc_eq]; exact hcop p hp hp2
          rw [hsum_U1, mul_sub]
          refine denCoprime_sub hp hU_p ?_
          refine denCoprime_pow_mul_one_div hp (mem_ctrlSet_pos hq_mem hc_ctrl) ?_
          rcases lt_or_gt_of_ne hpq with hlt | hgt
          · have hp_mem : p ∈ oddPrimesLe (Nat.sqrt N) :=
              mem_oddPrimesLe.mpr ⟨by omega, by omega, hp⟩
            rw [countP_eq_eMax_of_lt_of_prefix_append hP hp_mem hlt]
            have hc_all : c ∈ allCtrls N :=
              Finset.mem_biUnion.mpr ⟨q, hq_mem, Finset.mem_biUnion.mpr ⟨e, Finset.mem_Icc.mpr ⟨he1, he2⟩, hc_ctrl⟩⟩
            have hc_A0 : c ∈ A0 N := allCtrls_subset_A0 N hc_all
            exact (pow_mul_sub_one_le_iff hp_mem).mp ((Finset.mem_filter.mp hc_A0).2.2 p hp_mem)
          · have hndvd : ¬ p ∣ c := fun hd => by
              have := mem_ctrlSet_prime_le hq_mem hc_ctrl hp hd; omega
            rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
            exact Nat.zero_le _
      obtain ⟨D₁, hD1fold, hD1U1, hD1sum, hD1cop⟩ := ih hP' U₁ hctrl1 hcop1
      have hc_not_D1 : c ∉ D₁ := fun h => (Finset.mem_erase.mp (hD1U1 h)).1 rfl
      refine ⟨insert c D₁, Finset.insert_subset (hctrl_mem_fold hc_ctrl) (hD1fold.trans hfold_sub),
        Finset.insert_subset hc_U (hD1U1.trans (Finset.erase_subset c U)), ?_, ?_⟩
      · have hins : unitSum (insert c D₁) = (1 : ℚ) / (c : ℚ) + unitSum D₁ := by
          unfold unitSum; exact Finset.sum_insert hc_not_D1
        have hcle : (1 : ℚ) / (c : ℚ) ≤ (1 : ℚ) / ((q ^ e * 2 ^ aVal N q e : ℕ) : ℚ) := by
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hpos_base : 0 < q ^ e * 2 ^ aVal N q e := Nat.mul_pos (pow_pos hqp.pos e) (by positivity)
          have hle_nat : q ^ e * 2 ^ aVal N q e ≤ c := Nat.le_mul_of_pos_right _ (by omega)
          rw [one_div, one_div]
          exact inv_anti₀ (by exact_mod_cast hpos_base) (by exact_mod_cast hle_nat)
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        linarith
      · have hsdiff : U \ insert c D₁ = U₁ \ D₁ := by
          ext a; simp only [U₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        simpa only [hsdiff] using hD1cop

/- ## Section 5: Pure rational bounds (`bad < 1` and `odd-erasure < 1`) -/

/-- Telescoping rational bound: `∑_{q=3}^y H_{q-2} / q^2 ≤ 1 - (H_{y-1} + 1) / y`. -/
private lemma sum_harmonic_div_sq_le (y : ℕ) (hy : 2 ≤ y) :
    ∑ q ∈ Finset.Icc 3 y, (harmonic (q - 2) : ℚ) / ((q : ℚ) ^ 2) ≤
      1 - ((harmonic (y - 1) : ℚ) + 1) / (y : ℚ) := by
  induction y, hy using Nat.le_induction with
  | base =>
    simp [harmonic]
  | succ y hy ih =>
    have hsplit : Finset.Icc 3 (y + 1) = insert (y + 1) (Finset.Icc 3 y) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : y + 1 ∉ Finset.Icc 3 y := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hsub1 : y + 1 - 2 = y - 1 := by omega
    have hsub2 : y + 1 - 1 = y := by omega
    rw [hsub1, hsub2]
    have hy_pos : (0 : ℚ) < (y : ℚ) := by exact_mod_cast (by omega : 0 < y)
    have hy1_pos : (0 : ℚ) < (y : ℚ) + 1 := by positivity
    have hH_nn : (0 : ℚ) ≤ (harmonic (y - 1) : ℚ) := by
      rw [harmonic_eq_sum_Icc]
      exact Finset.sum_nonneg fun _ _ => by positivity
    have hH_succ : (harmonic y : ℚ) = (harmonic (y - 1) : ℚ) + ((y : ℚ))⁻¹ := by
      conv_lhs => rw [show y = (y - 1) + 1 by omega, harmonic_succ, Nat.sub_add_cancel (by omega)]
    have hstep : (harmonic (y - 1) : ℚ) / (((y + 1 : ℕ) : ℚ) ^ 2) ≤
        (harmonic (y - 1) : ℚ) / ((y : ℚ) * ((y : ℚ) + 1)) := by
      push_cast
      apply div_le_div_of_nonneg_left hH_nn (by positivity)
      nlinarith
    have hid :
        (1 - ((harmonic (y - 1) : ℚ) + 1) / (y : ℚ)) +
          (harmonic (y - 1) : ℚ) / ((y : ℚ) * ((y : ℚ) + 1)) =
        1 - ((harmonic y : ℚ) + 1) / ((y + 1 : ℕ) : ℚ) := by
      rw [hH_succ]
      push_cast
      field_simp
      ring
    linarith

private lemma unitSum_badSmooth_lt_one (N : ℕ) : unitSum (badSmooth N) < 1 := by
  set y := Nat.sqrt N
  have hsub : badSmooth N ⊆ (oddPrimesLe y).biUnion (fun q =>
      (Finset.Icc 1 (q - 2)).image (fun m => q ^ (eMax N q + 1) * m)) := by
    intro n hn
    simp only [badSmooth, A0, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hsmooth, hnotA0⟩ := hn
    have hex : ∃ q ∈ oddPrimesLe y, ¬ q ^ (n.factorization q) * (q - 1) ≤ N := by
      by_contra hall
      push Not at hall
      exact hnotA0 ⟨⟨hn1, hnN⟩, hsmooth, hall⟩
    obtain ⟨q, hq, hgt⟩ := hex
    obtain ⟨hq3, _, hqp⟩ := mem_oddPrimesLe.mp hq
    have hfac_gt : eMax N q < n.factorization q := by
      by_contra hle
      exact hgt ((pow_mul_sub_one_le_iff hq).mpr (by omega))
    have hdvd : q ^ (eMax N q + 1) ∣ n :=
      (hqp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      by_contra h; have : m = 0 := by omega
      subst this; simp at hm; omega
    have hgt_N : N < q ^ (eMax N q + 1) * (q - 1) := by
      by_contra hle
      have := (pow_mul_sub_one_le_iff (e := eMax N q + 1) hq).mp (by omega)
      omega
    have hm_le : m ≤ q - 2 := by
      by_contra h
      have hge : q ^ (eMax N q + 1) * (q - 1) ≤ q ^ (eMax N q + 1) * m :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    exact Finset.mem_biUnion.mpr ⟨q, hq,
      Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm.symm⟩⟩
  have h1 : unitSum (badSmooth N) ≤
      ∑ q ∈ oddPrimesLe y, (harmonic (q - 2) : ℚ) / ((q : ℚ) ^ 2) := by
    calc
      unitSum (badSmooth N) ≤
          ∑ q ∈ oddPrimesLe y, unitSum ((Finset.Icc 1 (q - 2)).image (fun m => q ^ (eMax N q + 1) * m)) :=
        (unitSum_mono hsub).trans (unitSum_biUnion_le _ _)
      _ ≤ ∑ q ∈ oddPrimesLe y, (harmonic (q - 2) : ℚ) / ((q : ℚ) ^ 2) := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hq3, _, hqp⟩ := mem_oddPrimesLe.mp hq
        have he_ge2 : 2 ≤ eMax N q + 1 := by have := eMax_pos hq; omega
        have hq2_le : q ^ 2 ≤ q ^ (eMax N q + 1) := Nat.pow_le_pow_right hqp.pos he_ge2
        unfold unitSum
        rw [Finset.sum_image]
        · rw [harmonic_eq_sum_Icc, Finset.sum_div]
          apply Finset.sum_le_sum
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hpos_l : (0 : ℚ) < ((q ^ 2 * m : ℕ) : ℚ) := by positivity
          have hle_m : ((q ^ 2 * m : ℕ) : ℚ) ≤ ((q ^ (eMax N q + 1) * m : ℕ) : ℚ) := by
            exact_mod_cast Nat.mul_le_mul_right m hq2_le
          have hinv := inv_anti₀ hpos_l hle_m
          have hrhs : (m : ℚ)⁻¹ / (q : ℚ) ^ 2 = (((q ^ 2 * m : ℕ) : ℚ))⁻¹ := by
            push_cast; rw [div_eq_mul_inv, mul_inv_rev, mul_comm]
          rw [one_div, hrhs]
          exact hinv
        · intro m₁ _ m₂ _ heq
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hqp.pos _) heq
  have h2 : ∑ q ∈ oddPrimesLe y, (harmonic (q - 2) : ℚ) / ((q : ℚ) ^ 2) ≤
      ∑ q ∈ Finset.Icc 3 y, (harmonic (q - 2) : ℚ) / ((q : ℚ) ^ 2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro q _ _
    have : (0 : ℚ) ≤ (harmonic (q - 2) : ℚ) := by
      rw [harmonic_eq_sum_Icc]; exact Finset.sum_nonneg fun _ _ => by positivity
    positivity
  by_cases hy2 : 2 ≤ y
  · have h3 := sum_harmonic_div_sq_le y hy2
    have hpos_sub : (0 : ℚ) < ((harmonic (y - 1) : ℚ) + 1) / (y : ℚ) := by
      have : (0 : ℚ) ≤ (harmonic (y - 1) : ℚ) := by
        rw [harmonic_eq_sum_Icc]; exact Finset.sum_nonneg fun _ _ => by positivity
      have : (0 : ℚ) < (y : ℚ) := by exact_mod_cast (by omega : 0 < y)
      positivity
    linarith
  · have hemp : Finset.Icc 3 y = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty] at h2
    linarith

private lemma sum_four_mul_Icc (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (4 * j : ℕ) = 2 * k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    ring

private lemma sum_inv_pow_Icc_two_eq {q : ℕ} (hq : 2 ≤ q) (E : ℕ) (hE : 1 ≤ E) :
    ∑ e ∈ Finset.Icc 2 E, (1 : ℚ) / ((q : ℚ) ^ e) =
      (1 - (1 : ℚ) / ((q : ℚ) ^ (E - 1))) / ((q : ℚ) * ((q : ℚ) - 1)) := by
  induction E, hE using Nat.le_induction with
  | base => simp
  | succ E hE ih =>
    have hsplit : Finset.Icc 2 (E + 1) = insert (E + 1) (Finset.Icc 2 E) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    have hq0 : (q : ℚ) ≠ 0 := by positivity
    have hq1 : (q : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      linarith
    have hqE : (q : ℚ) ^ (E - 1) ≠ 0 := pow_ne_zero _ hq0
    have hpowE : (q : ℚ) ^ E = (q : ℚ) ^ (E - 1) * (q : ℚ) := by
      conv_lhs => rw [show E = (E - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ, hpowE]
    field_simp
    ring

private lemma sum_telescoping_Icc_three (y : ℕ) (hy : 2 ≤ y) :
    ∑ m ∈ Finset.Icc 3 y, (1 : ℚ) / ((m : ℚ) * ((m : ℚ) - 1)) = 1 / 2 - 1 / (y : ℚ) := by
  induction y, hy using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    have hsplit : Finset.Icc 3 (y + 1) = insert (y + 1) (Finset.Icc 3 y) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    have hy0 : (y : ℚ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
    have hy1 : (y : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

/-- Total single-element odd-elimination mass over all `(q, e) ∈ ctrlPairs N` is `< 1`. -/
private lemma sum_ctrl_inv_lt_one {N : ℕ} (hN : 1 ≤ N) :
    ((ctrlPairs N).map (fun x => (1 : ℚ) / ((x.1 ^ x.2 * 2 ^ aVal N x.1 x.2 : ℕ) : ℚ))).sum < 1 := by
  set y := Nat.sqrt N
  let f : ℕ → ℕ → ℚ := fun q e => (1 : ℚ) / ((q ^ e * 2 ^ aVal N q e : ℕ) : ℚ)
  have hsum_eq :
      ((ctrlPairs N).map (fun x => f x.1 x.2)).sum =
        ∑ q ∈ oddPrimesLe y, ∑ e ∈ Finset.Icc 1 (eMax N q), f q e := by
    unfold ctrlPairs
    rw [List.map_flatMap, list_sum_flatMap]
    have h1 : ∀ q : ℕ, (((List.range (eMax N q)).map (fun j => (q, j + 1))).map
        (fun x => f x.1 x.2)).sum = ∑ e ∈ Finset.Icc 1 (eMax N q), f q e := by
      intro q
      rw [List.map_map]
      have hrange : ∀ M : ℕ, ((List.range M).map (fun j => f q (j + 1))).sum =
          ∑ e ∈ Finset.Icc 1 M, f q e := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          have hsp : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          simp [add_comm]
      exact hrange (eMax N q)
    have hlist_to_fin : (oddPrimesList y).toFinset = oddPrimesLe y := by
      ext q; simp [mem_oddPrimesList]
    rw [list_map_sum_eq_toFinset_sum (oddPrimesList y) (oddPrimesList_nodup y),
      hlist_to_fin]
    refine Finset.sum_congr rfl fun q _ => h1 q
  rw [hsum_eq]
  have hsplit_e :
      ∑ q ∈ oddPrimesLe y, ∑ e ∈ Finset.Icc 1 (eMax N q), f q e =
        (∑ q ∈ oddPrimesLe y, f q 1) +
        (∑ q ∈ oddPrimesLe y, ∑ e ∈ Finset.Icc 2 (eMax N q), f q e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have he1 : 1 ≤ eMax N q := eMax_pos hq
    have hsp : Finset.Icc 1 (eMax N q) = insert 1 (Finset.Icc 2 (eMax N q)) := by
      ext e; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
  rw [hsplit_e]
  have hpartA : ∑ q ∈ oddPrimesLe y, f q 1 < 1 / 2 := by
    have hterm_le : ∀ q ∈ oddPrimesLe y, f q 1 ≤ ((2 * (q - 1) : ℕ) : ℚ) / (N : ℚ) := by
      intro q hq
      obtain ⟨hq3, _, hqp⟩ := mem_oddPrimesLe.mp hq
      have hbase_pos : 0 < q * (q - 1) := Nat.mul_pos hqp.pos (by omega)
      have hlog_lt : N / (q ^ 1 * (q - 1)) < 2 ^ (aVal N q 1 + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have hN_lt : N < 2 ^ (aVal N q 1 + 1) * (q ^ 1 * (q - 1)) :=
        (Nat.div_lt_iff_lt_mul (by simpa using hbase_pos)).mp hlog_lt
      have hN_le : N ≤ (q ^ 1 * 2 ^ aVal N q 1) * (2 * (q - 1)) := by
        have : 2 ^ (aVal N q 1 + 1) * (q ^ 1 * (q - 1)) =
            (q ^ 1 * 2 ^ aVal N q 1) * (2 * (q - 1)) := by rw [pow_succ]; ring
        omega
      dsimp only [f]
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hN)]
      exact_mod_cast (by simpa [one_mul, mul_comm] using hN_le)
    have hsum1 : ∑ q ∈ oddPrimesLe y, f q 1 ≤
        ((∑ q ∈ oddPrimesLe y, 2 * (q - 1) : ℕ) : ℚ) / (N : ℚ) := by
      rw [Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum hterm_le
    set k := (y - 1) / 2
    have hsub_odd : oddPrimesLe y ⊆ (Finset.Icc 1 k).image (fun j => 2 * j + 1) := by
      intro q hq
      obtain ⟨hq3, hqy, hqp⟩ := mem_oddPrimesLe.mp hq
      have hqodd : q % 2 = 1 := by
        rcases hqp.eq_two_or_odd with h2 | ho
        · omega
        · exact ho
      refine Finset.mem_image.mpr ⟨(q - 1) / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hsum_nat : ∑ q ∈ oddPrimesLe y, 2 * (q - 1) ≤ 2 * k * (k + 1) := by
      calc
        ∑ q ∈ oddPrimesLe y, 2 * (q - 1) ≤
            ∑ q ∈ (Finset.Icc 1 k).image (fun j => 2 * j + 1), 2 * (q - 1) :=
          Finset.sum_le_sum_of_subset hsub_odd
        _ = ∑ j ∈ Finset.Icc 1 k, 4 * j := by
          rw [Finset.sum_image (fun a _ b _ h => by omega)]
          refine Finset.sum_congr rfl fun j _ => by omega
        _ = 2 * k * (k + 1) := sum_four_mul_Icc k
    have h4k_lt : 4 * k * (k + 1) < N := by
      have hy1 : 1 ≤ y := Nat.le_sqrt.mpr (by omega)
      have h2k1 : 2 * k + 1 ≤ y := by omega
      have hsq : (2 * k + 1) * (2 * k + 1) ≤ N :=
        (Nat.mul_self_le_mul_self h2k1).trans (Nat.sqrt_le N)
      nlinarith
    have hfrac_lt : ((2 * k * (k + 1) : ℕ) : ℚ) / (N : ℚ) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hN) (by norm_num)]
      have : (2 * (2 * k * (k + 1)) : ℕ) < N := by linarith
      exact_mod_cast (by simpa [mul_comm, one_mul] using this)
    calc
      ∑ q ∈ oddPrimesLe y, f q 1 ≤ ((∑ q ∈ oddPrimesLe y, 2 * (q - 1) : ℕ) : ℚ) / (N : ℚ) := hsum1
      _ ≤ ((2 * k * (k + 1) : ℕ) : ℚ) / (N : ℚ) := by gcongr
      _ < 1 / 2 := hfrac_lt
  have hpartB : ∑ q ∈ oddPrimesLe y, ∑ e ∈ Finset.Icc 2 (eMax N q), f q e < 1 / 2 := by
    have hinner : ∀ q ∈ oddPrimesLe y,
        ∑ e ∈ Finset.Icc 2 (eMax N q), f q e ≤ (1 : ℚ) / ((q : ℚ) * ((q : ℚ) - 1)) := by
      intro q hq
      obtain ⟨hq3, _, hqp⟩ := mem_oddPrimesLe.mp hq
      have hle1 : ∑ e ∈ Finset.Icc 2 (eMax N q), f q e ≤
          ∑ e ∈ Finset.Icc 2 (eMax N q), (1 : ℚ) / ((q : ℚ) ^ e) := by
        apply Finset.sum_le_sum
        intro e _
        dsimp only [f]
        have h1 : q ^ e ≤ q ^ e * 2 ^ aVal N q e := Nat.le_mul_of_pos_right _ (by positivity)
        rw [one_div, one_div]
        exact inv_anti₀ (by positivity) (by exact_mod_cast h1)
      rw [sum_inv_pow_Icc_two_eq (by omega) (eMax N q) (eMax_pos hq)] at hle1
      have hden_pos : (0 : ℚ) < (q : ℚ) * ((q : ℚ) - 1) := by
        have : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3
        nlinarith
      have hsub_le : (1 - (1 : ℚ) / ((q : ℚ) ^ (eMax N q - 1))) / ((q : ℚ) * ((q : ℚ) - 1)) ≤
          (1 : ℚ) / ((q : ℚ) * ((q : ℚ) - 1)) := by
        apply div_le_div_of_nonneg_right _ hden_pos.le
        have : (0 : ℚ) ≤ (1 : ℚ) / ((q : ℚ) ^ (eMax N q - 1)) := by positivity
        linarith
      exact hle1.trans hsub_le
    have hsum1 : ∑ q ∈ oddPrimesLe y, ∑ e ∈ Finset.Icc 2 (eMax N q), f q e ≤
        ∑ m ∈ Finset.Icc 3 y, (1 : ℚ) / ((m : ℚ) * ((m : ℚ) - 1)) := by
      calc
        _ ≤ ∑ q ∈ oddPrimesLe y, (1 : ℚ) / ((q : ℚ) * ((q : ℚ) - 1)) := Finset.sum_le_sum hinner
        _ ≤ ∑ m ∈ Finset.Icc 3 y, (1 : ℚ) / ((m : ℚ) * ((m : ℚ) - 1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro m hm _
          have hm3 : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          have : (0 : ℚ) < (m : ℚ) * ((m : ℚ) - 1) := by nlinarith
          positivity
    by_cases hy2 : 2 ≤ y
    · rw [sum_telescoping_Icc_three y hy2] at hsum1
      have : (0 : ℚ) < 1 / (y : ℚ) := by
        have : (0 : ℚ) < (y : ℚ) := by exact_mod_cast (by omega : 0 < y)
        positivity
      linarith
    · have hemp : Finset.Icc 3 y = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty] at hsum1
      linarith
  linarith

/- ## Section 6: Dyadic clearing and unified prefix elimination to integer -/

private lemma exists_dyadic_sub_sum (E : ℕ) :
    ∀ r : ℕ, r < 2 ^ E → ∃ D ⊆ (Finset.Icc 1 E).image (fun i => 2 ^ i),
      unitSum D = (r : ℚ) / ((2 ^ E : ℕ) : ℚ) := by
  induction E with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    exact ⟨∅, Finset.empty_subset _, by simp [unitSum]⟩
  | succ E ih =>
    intro r hr
    have hdiv_lt : r / 2 < 2 ^ E := by rw [pow_succ] at hr; omega
    obtain ⟨D₀, hD0_sub, hD0_sum⟩ := ih (r / 2) hdiv_lt
    have hsub_ext : (Finset.Icc 1 E).image (fun i => 2 ^ i) ⊆
        (Finset.Icc 1 (E + 1)).image (fun i => 2 ^ i) :=
      Finset.image_subset_image fun i hi =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by have := (Finset.mem_Icc.mp hi).2; omega⟩
    have hnotmem : 2 ^ (E + 1) ∉ D₀ := by
      intro hmem
      rcases Finset.mem_image.mp (hD0_sub hmem) with ⟨i, hi, heq⟩
      have hi_le : i ≤ E := (Finset.mem_Icc.mp hi).2
      have hlt : 2 ^ i < 2 ^ (E + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have h2E0 : (2 : ℚ) ^ E ≠ 0 := pow_ne_zero E (by norm_num)
    by_cases hmod : r % 2 = 0
    · refine ⟨D₀, hD0_sub.trans hsub_ext, ?_⟩
      rw [hD0_sum]
      have hr_eq : r = 2 * (r / 2) := by omega
      conv_rhs => rw [hr_eq]
      push_cast; rw [pow_succ]; field_simp
    · refine ⟨insert (2 ^ (E + 1)) D₀, ?_, ?_⟩
      · exact Finset.insert_subset
          (Finset.mem_image.mpr ⟨E + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩)
          (hD0_sub.trans hsub_ext)
      · unfold unitSum
        rw [Finset.sum_insert hnotmem]
        change (1 : ℚ) / ((2 ^ (E + 1) : ℕ) : ℚ) + unitSum D₀ = (r : ℚ) / ((2 ^ (E + 1) : ℕ) : ℚ)
        rw [hD0_sum]
        have hr_eq : r = 2 * (r / 2) + 1 := by omega
        conv_rhs => rw [hr_eq]
        push_cast; rw [pow_succ]; field_simp; ring

private lemma eliminate_to_int_prefix {N : ℕ} (hN : 1 ≤ N)
    (P : List (ℕ × ℕ)) (hP : P <+: ctrlPairs N) {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 1 N)
    (hP2_sub : P2 N ⊆ U)
    (hP_ctrl : ∀ x ∈ P, ctrlSet N x.1 x.2 ⊆ U)
    (hcop : ∀ p, p.Prime → 2 < p → DenCoprime p ((p : ℚ) ^ (countP P p) * unitSum U)) :
    ∃ U_fin ⊆ U, ∃ val : ℕ,
      1 ∈ U_fin ∧
      unitSum U_fin = (val : ℚ) ∧
      (val : ℚ) ≤ unitSum U ∧
      unitSum U - 2 < (val : ℚ) := by
  obtain ⟨D_odd, hD_odd_fold, hD_odd_U, hD_odd_sum, hp_odd⟩ :=
    eliminate_odd_prefix N P hP U hP_ctrl hcop
  have hD_odd_allCtrls : D_odd ⊆ allCtrls N := by
    intro a ha
    have hmem_fold := hD_odd_fold ha
    have hex : ∃ x ∈ P, a ∈ ctrlSet N x.1 x.2 := by
      clear hP hU_sub hP2_sub hP_ctrl hcop hD_odd_fold hD_odd_U hD_odd_sum hp_odd
      induction P with
      | nil => simp at hmem_fold
      | cons z zs ih =>
        simp only [List.foldr_cons, Finset.mem_union] at hmem_fold
        rcases hmem_fold with h1 | h2
        · exact ⟨z, List.mem_cons_self .., h1⟩
        · obtain ⟨x, hx, hax⟩ := ih h2
          exact ⟨x, List.mem_cons_of_mem z hx, hax⟩
    obtain ⟨⟨q, e⟩, hxP, hax⟩ := hex
    obtain ⟨hq, he1, he2⟩ := mem_ctrlPairs.mp (hP.subset hxP)
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_biUnion.mpr ⟨e, Finset.mem_Icc.mpr ⟨he1, he2⟩, hax⟩⟩
  have hD_odd_lt1 : unitSum D_odd < 1 := by
    have hpref_sum :
        (P.map (fun x => (1 : ℚ) / ((x.1 ^ x.2 * 2 ^ aVal N x.1 x.2 : ℕ) : ℚ))).sum ≤
        ((ctrlPairs N).map (fun x => (1 : ℚ) / ((x.1 ^ x.2 * 2 ^ aVal N x.1 x.2 : ℕ) : ℚ))).sum := by
      rcases hP with ⟨T, hT⟩
      rw [← hT, List.map_append, List.sum_append]
      have hnn : (0 : ℚ) ≤ (T.map (fun x => (1 : ℚ) / ((x.1 ^ x.2 * 2 ^ aVal N x.1 x.2 : ℕ) : ℚ))).sum :=
        List.sum_nonneg fun y hy => by
          rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; positivity
      linarith
    exact lt_of_le_of_lt (hD_odd_sum.trans hpref_sum) (sum_ctrl_inv_lt_one hN)
  set U_odd : Finset ℕ := U \ D_odd
  set E : ℕ := Nat.log 2 N
  have hP2_Uodd : P2 N ⊆ U_odd := by
    intro a ha
    refine Finset.mem_sdiff.mpr ⟨hP2_sub ha, fun haD => ?_⟩
    exact Finset.disjoint_left.mp (disjoint_P2_allCtrls N) ha (hD_odd_allCtrls haD)
  have hodd_sum : unitSum U_odd = unitSum U - unitSum D_odd := unitSum_sdiff hD_odd_U
  have h2E_den1 : (((2 ^ E : ℕ) : ℚ) * unitSum U_odd).den = 1 := by
    apply den_eq_one_of_denCoprime_all
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      have hfac2 : ∀ n ∈ U_odd, n.factorization 2 ≤ E := by
        intro n hn
        have hnI := Finset.mem_Icc.mp (hU_sub (Finset.mem_sdiff.mp hn).1)
        exact Nat.le_log_of_pow_le (by norm_num) ((Nat.ordProj_le 2 (by omega)).trans hnI.2)
      have hpos_odd : ∀ n ∈ U_odd, 0 < n :=
        fun n hn => (Finset.mem_Icc.mp (hU_sub (Finset.mem_sdiff.mp hn).1)).1
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        denCoprime_pow_mul_unitSum Nat.prime_two U_odd hpos_odd hfac2
    · have hp_gt2 : 2 < p := by have := hp.two_le; omega
      exact denCoprime_mul_nat hp (2 ^ E) (hp_odd p hp hp_gt2)
  set Q_val : ℚ := ((2 ^ E : ℕ) : ℚ) * unitSum U_odd
  have hQ_num_nn : 0 ≤ Q_val.num := Rat.num_nonneg.mpr (mul_nonneg (by positivity) (unitSum_nonneg U_odd))
  set m : ℕ := Q_val.num.toNat
  have hm_eq : Q_val = (m : ℚ) := by
    have h1 : Q_val = (Q_val.num : ℚ) / (Q_val.den : ℚ) := (Rat.num_div_den Q_val).symm
    rw [h1, h2E_den1, Nat.cast_one, div_one]
    have h2 : (m : ℤ) = Q_val.num := Int.toNat_of_nonneg hQ_num_nn
    rw [← h2, Int.cast_natCast]
  set r : ℕ := m % 2 ^ E
  set val : ℕ := m / 2 ^ E
  have hr_lt : r < 2 ^ E := Nat.mod_lt m (by positivity)
  obtain ⟨D₂, hD2_sub, hD2_sum⟩ := exists_dyadic_sub_sum E r hr_lt
  have hD2_Uodd : D₂ ⊆ U_odd :=
    hD2_sub.trans ((Finset.subset_insert 1 (P2pos N)).trans hP2_Uodd)
  set U_fin : Finset ℕ := U_odd \ D₂
  have hUfin_val : unitSum U_fin = (val : ℚ) := by
    rw [unitSum_sdiff hD2_Uodd, hD2_sum]
    have h2E_ne : ((2 ^ E : ℕ) : ℚ) ≠ 0 := by positivity
    have hUodd_eq : unitSum U_odd = (m : ℚ) / ((2 ^ E : ℕ) : ℚ) :=
      eq_div_of_mul_eq h2E_ne (by linarith [hm_eq])
    rw [hUodd_eq]
    have hmr : (m : ℚ) - (r : ℚ) = (val : ℚ) * ((2 ^ E : ℕ) : ℚ) := by
      have hm_sp : m = val * 2 ^ E + r := by
        rw [mul_comm]
        exact (Nat.div_add_mod m (2 ^ E)).symm
      have : (m : ℚ) = (val : ℚ) * ((2 ^ E : ℕ) : ℚ) + (r : ℚ) := by exact_mod_cast hm_sp
      linarith
    rw [← sub_div, hmr, mul_div_cancel_right₀ _ h2E_ne]
  have hD2_lt1 : unitSum D₂ < 1 := by
    rw [hD2_sum, div_lt_one (by positivity : (0 : ℚ) < ((2 ^ E : ℕ) : ℚ))]
    exact_mod_cast hr_lt
  refine ⟨U_fin, Finset.sdiff_subset.trans Finset.sdiff_subset, val, ?_, hUfin_val, ?_, ?_⟩
  · exact Finset.mem_sdiff.mpr ⟨hP2_Uodd (Finset.mem_insert_self 1 _),
      fun h => one_not_mem_P2pos N (hD2_sub h)⟩
  · rw [← hUfin_val]
    exact unitSum_mono (Finset.sdiff_subset.trans Finset.sdiff_subset)
  · have : (val : ℚ) = unitSum U_odd - unitSum D₂ := by rw [← hUfin_val, unitSum_sdiff hD2_Uodd]
    linarith


/- ## Section 7: Chunk windowing, uniform downstep, and main theorem -/

private lemma list_prefix_in_window_lt {α : Type*} (w : α → ℚ) (T : ℚ) (L : List α) :
    ∀ s₀ : ℚ, s₀ < T → T ≤ s₀ + (L.map w).sum → (∀ x ∈ L, w x < 1) →
      ∃ L' : List α, L' <+: L ∧ T ≤ s₀ + (L'.map w).sum ∧ s₀ + (L'.map w).sum < T + 1 := by
  induction L with
  | nil =>
    intro s₀ hs hT _
    simp at hT; linarith
  | cons x xs ih =>
    intro s₀ hs hT hw
    simp only [List.map_cons, List.sum_cons] at hT
    by_cases h1 : T ≤ s₀ + w x
    · refine ⟨[x], ⟨xs, rfl⟩, by simpa using h1, ?_⟩
      have hwx := hw x (List.mem_cons_self ..)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      linarith
    · push Not at h1
      obtain ⟨L₁, hpref, hlo, hhi⟩ := ih (s₀ + w x) h1 (by linarith)
        (fun y hy => hw y (List.mem_cons_of_mem x hy))
      refine ⟨x :: L₁, List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, ?_, ?_⟩ <;>
        (simp only [List.map_cons, List.sum_cons]; linarith)

private lemma mem_foldr_union_iff {a : ℕ} {L : List (Finset ℕ)} :
    a ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ L, a ∈ s := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

private lemma unitSum_foldr_union_of_pairwise (L : List (Finset ℕ))
    (hdisj : L.Pairwise Disjoint) :
    unitSum (L.foldr (· ∪ ·) ∅) = (L.map unitSum).sum := by
  induction L with
  | nil => simp [unitSum]
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hx, hxs⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have hdx : Disjoint x (xs.foldr (· ∪ ·) ∅) := by
      rw [Finset.disjoint_right]
      intro a ha hax
      obtain ⟨s, hs, has⟩ := mem_foldr_union_iff.mp ha
      exact Finset.disjoint_left.mp (hx s hs) hax has
    rw [unitSum_union_disjoint hdx, ih hxs]

private lemma denCoprime_foldr_union {p : ℕ} (hp : p.Prime) (L : List (Finset ℕ))
    (hdisj : L.Pairwise Disjoint) (h : ∀ s ∈ L, DenCoprime p (unitSum s)) :
    DenCoprime p (unitSum (L.foldr (· ∪ ·) ∅)) := by
  induction L with
  | nil => simpa [unitSum] using denCoprime_zero hp
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hx, hxs⟩
    have hdx : Disjoint x (xs.foldr (· ∪ ·) ∅) := by
      rw [Finset.disjoint_right]
      intro a ha hax
      obtain ⟨s, hs, has⟩ := mem_foldr_union_iff.mp ha
      exact Finset.disjoint_left.mp (hx s hs) hax has
    rw [List.foldr_cons, unitSum_union_disjoint hdx]
    exact denCoprime_add hp (h x (List.mem_cons_self ..))
      (ih hxs fun s hs => h s (List.mem_cons_of_mem x hs))

private lemma prefix_append_cases {α : Type*} {L' A B : List α} (h : L' <+: A ++ B) :
    L' <+: A ∨ ∃ B', B' <+: B ∧ L' = A ++ B' := by
  rcases h with ⟨T, hT⟩
  by_cases hlen : L'.length ≤ A.length
  · left
    have htake := congr_arg (List.take A.length) hT
    rw [List.take_append, List.take_of_length_le hlen, List.take_left] at htake
    exact ⟨T.take (A.length - L'.length), htake⟩
  · right
    have hA_le : A.length ≤ L'.length := by omega
    have h1 := congr_arg (List.take A.length) hT
    rw [List.take_append_of_le_length hA_le, List.take_left] at h1
    have h2 := congr_arg (List.drop A.length) hT
    rw [List.drop_append_of_le_length hA_le, List.drop_left] at h2
    refine ⟨L'.drop A.length, ⟨T, h2⟩, ?_⟩
    have hsplit : L' = L'.take A.length ++ L'.drop A.length := (List.take_append_drop A.length L').symm
    rw [h1] at hsplit
    exact hsplit

/-- Uniform downstep: for every `N ≥ 1` and `k ≥ 1`, `IsRepresentable N (k + 1) → IsRepresentable N k`. -/
private lemma downstep_all {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hrep : Erdos308.IsRepresentable N (k + 1)) :
    Erdos308.IsRepresentable N k := by
  rcases hrep with ⟨B, hBsub, hBsum⟩
  by_cases h1B : 1 ∈ B
  · refine ⟨B.erase 1, (Finset.erase_subset 1 B).trans hBsub, ?_⟩
    have h1 := unitSum_erase h1B
    unfold unitSum at h1
    rw [hBsum] at h1
    push_cast at h1 ⊢
    linarith
  · set y : ℕ := Nat.sqrt N
    have hN_lt_sq : N < (y + 1) * (y + 1) := Nat.lt_succ_sqrt N
    set bigPrimes : Finset ℕ := (Finset.Icc (max 2 y + 1) N).filter Nat.Prime
    let Bp : ℕ → Finset ℕ := fun p => B.filter (fun n => p ∣ n)
    have huniq_big : ∀ n ∈ B, ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime →
        y < p₁ → y < p₂ → p₁ ∣ n → p₂ ∣ n → p₁ = p₂ := by
      intro n hn p₁ p₂ hp1 hp2 h1 h2 hd1 hd2
      by_contra hne
      have hmul : p₁ * p₂ ∣ n := ((Nat.coprime_primes hp1 hp2).mpr hne).mul_dvd_of_dvd_of_dvd hd1 hd2
      have hnI := Finset.mem_Icc.mp (hBsub hn)
      have hle : p₁ * p₂ ≤ n := Nat.le_of_dvd (by omega) hmul
      have hge : (y + 1) * (y + 1) ≤ p₁ * p₂ := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hBp_disj : ∀ p₁ ∈ bigPrimes, ∀ p₂ ∈ bigPrimes, p₁ ≠ p₂ → Disjoint (Bp p₁) (Bp p₂) := by
      intro p₁ hp1 p₂ hp2 hne
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have hp1' := (Finset.mem_filter.mp hp1).2
      have hp2' := (Finset.mem_filter.mp hp2).2
      have hy1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
      have hy2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
      exact hne (huniq_big n (Finset.mem_filter.mp hn1).1 p₁ p₂ hp1' hp2' (by omega) (by omega)
        (Finset.mem_filter.mp hn1).2 (Finset.mem_filter.mp hn2).2)
    have hBp_coprime : ∀ p ∈ bigPrimes, ∀ p' : ℕ, p'.Prime → max 2 y < p' →
        DenCoprime p' (unitSum (Bp p)) := by
      intro p hp p' hp' hgt
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hp_gt : y < p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
      by_cases heq : p' = p
      · subst heq
        have hpart : unitSum (Bp p') + unitSum (B.filter (fun n => ¬ p' ∣ n)) = (k + 1 : ℚ) := by
          unfold unitSum Bp
          rw [Finset.sum_filter_add_sum_filter_not]
          exact_mod_cast hBsum
        have hEq : unitSum (Bp p') = ((k + 1 : ℕ) : ℚ) - unitSum (B.filter (fun n => ¬ p' ∣ n)) := by
          push_cast; linarith
        rw [hEq]
        refine denCoprime_sub hp' (denCoprime_natCast hp' (k + 1)) (denCoprime_sum hp' _ _ fun n hn => ?_)
        obtain ⟨hnB, hndvd⟩ := Finset.mem_filter.mp hn
        exact denCoprime_one_div_nat (Finset.mem_Icc.mp (hBsub hnB)).1 hndvd
      · refine denCoprime_sum hp' _ _ fun n hn => ?_
        obtain ⟨hnB, hpdvd⟩ := Finset.mem_filter.mp hn
        refine denCoprime_one_div_nat (Finset.mem_Icc.mp (hBsub hnB)).1 fun hp'dvd => ?_
        exact heq (huniq_big n hnB p' p hp' hp_pr (by omega) hp_gt hp'dvd hpdvd)
    have hBp_fac : ∀ p ∈ bigPrimes, ∀ n ∈ Bp p, ∀ q ∈ oddPrimesLe y,
        n.factorization q ≤ eMax N q := by
      intro p hp n hn q hq
      obtain ⟨hnB, hpdvd⟩ := Finset.mem_filter.mp hn
      obtain ⟨hq3, hqy, hqp⟩ := mem_oddPrimesLe.mp hq
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hp_ge : y + 1 ≤ p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
      have hnI := Finset.mem_Icc.mp (hBsub hnB)
      obtain ⟨m, rfl⟩ := hpdvd
      have hm_pos : 0 < m := by
        by_contra h
        have hm0 : m = 0 := by omega
        subst hm0; simp at hnI
      have hm_le : m ≤ y := by
        by_contra h; have : (y + 1) * (y + 1) ≤ p * m := Nat.mul_le_mul hp_ge (by omega); omega
      have hfac_eq : (p * m).factorization q = m.factorization q := by
        rw [Nat.factorization_mul hp_pr.ne_zero hm_pos.ne']
        simp only [Finsupp.add_apply]
        have : p.factorization q = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hd; have := (Nat.prime_dvd_prime_iff_eq hqp hp_pr).mp hd; omega
        omega
      rw [hfac_eq, ← pow_mul_sub_one_le_iff hq]
      have hord : q ^ (m.factorization q) ≤ m := Nat.ordProj_le q hm_pos.ne'
      calc
        q ^ (m.factorization q) * (q - 1) ≤ m * (q - 1) := Nat.mul_le_mul_right _ hord
        _ ≤ y * y := Nat.mul_le_mul hm_le (by omega)
        _ ≤ N := Nat.sqrt_le N
    have hBp_lt1 : ∀ p ∈ bigPrimes, unitSum (Bp p) < 1 := by
      intro p hp
      have hp_ge : y + 1 ≤ p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
      have hp_pos : 0 < p := by omega
      have hcard_le : (Bp p).card ≤ N / p := by
        have himg : (Bp p).image (· / p) ⊆ Finset.Icc 1 (N / p) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
          obtain ⟨hnB, hpdvd⟩ := Finset.mem_filter.mp hn
          have hnI := Finset.mem_Icc.mp (hBsub hnB)
          obtain ⟨k', rfl⟩ := hpdvd
          rw [Nat.mul_div_cancel_left k' hp_pos]
          refine Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith)⟩
          by_contra h
          have hk0 : k' = 0 := by omega
          subst hk0; simp at hnI
        have hinj : Set.InjOn (· / p) (Bp p : Set ℕ) := by
          intro n₁ hn1 n₂ hn2 heq
          obtain ⟨k₁, rfl⟩ := (Finset.mem_filter.mp hn1).2
          obtain ⟨k₂, rfl⟩ := (Finset.mem_filter.mp hn2).2
          dsimp only at heq
          rw [Nat.mul_div_cancel_left k₁ hp_pos, Nat.mul_div_cancel_left k₂ hp_pos] at heq
          rw [heq]
        calc
          (Bp p).card = ((Bp p).image (· / p)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 (N / p)).card := Finset.card_le_card himg
          _ = N / p := by rw [Nat.card_Icc]; simp
      have hterm_le : ∀ n ∈ Bp p, (1 : ℚ) / (n : ℚ) ≤ (1 : ℚ) / (p : ℚ) := by
        intro n hn
        obtain ⟨hnB, hpdvd⟩ := Finset.mem_filter.mp hn
        have hnI := Finset.mem_Icc.mp (hBsub hnB)
        have hple : p ≤ n := Nat.le_of_dvd (by omega) hpdvd
        rw [one_div, one_div]
        exact inv_anti₀ (by exact_mod_cast hp_pos) (by exact_mod_cast hple)
      have h1 : unitSum (Bp p) ≤ ((N / p : ℕ) : ℚ) * ((1 : ℚ) / (p : ℚ)) := by
        calc
          unitSum (Bp p) ≤ ∑ _n ∈ Bp p, (1 : ℚ) / (p : ℚ) := Finset.sum_le_sum hterm_le
          _ = ((Bp p).card : ℚ) * ((1 : ℚ) / (p : ℚ)) := by simp
          _ ≤ ((N / p : ℕ) : ℚ) * ((1 : ℚ) / (p : ℚ)) := by gcongr
      have h2 : (N / p) < p := by
        rw [Nat.div_lt_iff_lt_mul hp_pos]
        have : (y + 1) * (y + 1) ≤ p * p := Nat.mul_le_mul hp_ge hp_ge
        omega
      calc
        unitSum (Bp p) ≤ ((N / p : ℕ) : ℚ) / (p : ℚ) := by rw [← mul_one_div]; exact h1
        _ < 1 := by
          rw [div_lt_one (by exact_mod_cast hp_pos)]
          exact_mod_cast h2
    set B_big : Finset ℕ := bigPrimes.biUnion Bp
    set B_small : Finset ℕ := B \ B_big
    have hBbig_sub_B : B_big ⊆ B := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
    have hBbig_disj_A0 : Disjoint B_big (A0 N) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rcases Finset.mem_biUnion.mp hn1 with ⟨p, hp, hnp⟩
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hp_gt : max 2 y < p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
      have hpdvd := (Finset.mem_filter.mp hnp).2
      have hn_pos : 0 < n := (Finset.mem_Icc.mp (hBsub (Finset.mem_filter.mp hnp).1)).1
      have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hpdvd, hn_pos.ne'⟩
      have hle := (Finset.mem_filter.mp hn2).2.1 p hp_mem
      omega
    have hBsmall_smooth : ∀ n ∈ B_small, ∀ p ∈ n.primeFactors, p ≤ max 2 y := by
      intro n hn p hp
      obtain ⟨hnB, hn_not_big⟩ := Finset.mem_sdiff.mp hn
      by_contra hgt
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpdvd := Nat.dvd_of_mem_primeFactors hp
      have hnI := Finset.mem_Icc.mp (hBsub hnB)
      have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hpdvd).trans hnI.2
      have hp_big : p ∈ bigPrimes := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpN⟩, hpp⟩
      exact hn_not_big (Finset.mem_biUnion.mpr ⟨p, hp_big, Finset.mem_filter.mpr ⟨hnB, hpdvd⟩⟩)
    have hBsmall_sub : B_small ⊆ (A0 N).erase 1 ∪ badSmooth N := by
      intro n hn
      have hnB := (Finset.mem_sdiff.mp hn).1
      have hn_ne1 : n ≠ 1 := fun h => h1B (h ▸ hnB)
      by_cases hnA0 : n ∈ A0 N
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hn_ne1, hnA0⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hBsub hnB, hBsmall_smooth n hn, hnA0⟩)
    have hBsmall_bound : unitSum B_small + 1 ≤ unitSum (A0 N) + unitSum (badSmooth N) := by
      have hdisj : Disjoint ((A0 N).erase 1) (badSmooth N) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        exact (Finset.mem_filter.mp hn2).2.2 (Finset.mem_erase.mp hn1).2
      have h1 : unitSum B_small ≤ unitSum ((A0 N).erase 1) + unitSum (badSmooth N) :=
        (unitSum_mono hBsmall_sub).trans (by rw [unitSum_union_disjoint hdisj])
      have h2 := unitSum_erase (one_mem_A0 hN)
      simp only [Nat.cast_one, div_one] at h2
      linarith
    have hB_total : unitSum B_big + unitSum B_small = (k + 1 : ℚ) := by
      have h1 := unitSum_sdiff hBbig_sub_B
      change unitSum B_small = unitSum B - unitSum B_big at h1
      have hB' : unitSum B = (k + 1 : ℚ) := by exact_mod_cast hBsum
      linarith
    set restA0 : Finset ℕ := A0 N \ CSet N
    set L_ctrl : List (Finset ℕ) := (ctrlPairs N).map (fun x => ctrlSet N x.1 x.2)
    set L_big : List (Finset ℕ) := bigPrimes.toList.map Bp
    set L_rest : List (Finset ℕ) := restA0.toList.map (fun x => ({x} : Finset ℕ))
    set L_tail : List (Finset ℕ) := L_big ++ L_rest
    set L : List (Finset ℕ) := L_ctrl ++ L_tail
    have hLctrl_pw : L_ctrl.Pairwise Disjoint := by
      rw [List.pairwise_map]
      refine (ctrlPairs_nodup N).imp_of_mem fun {x y} hx hy hne => ?_
      obtain ⟨hxq, hxe, _⟩ := mem_ctrlPairs.mp hx
      obtain ⟨hyq, hye, _⟩ := mem_ctrlPairs.mp hy
      exact disjoint_ctrlSet hxq hyq hxe hye hne
    have hLbig_pw : L_big.Pairwise Disjoint := by
      rw [List.pairwise_map]
      exact bigPrimes.nodup_toList.imp_of_mem fun {p₁ p₂} hp1 hp2 hne =>
        hBp_disj p₁ (Finset.mem_toList.mp hp1) p₂ (Finset.mem_toList.mp hp2) hne
    have hLrest_pw : L_rest.Pairwise Disjoint := by
      rw [List.pairwise_map]
      exact restA0.nodup_toList.imp_of_mem fun {_ _} _ _ hne => Finset.disjoint_singleton.mpr hne
    have hLtail_pw : L_tail.Pairwise Disjoint := by
      rw [List.pairwise_append]
      refine ⟨hLbig_pw, hLrest_pw, fun s₁ hs1 s₂ hs2 => ?_⟩
      rcases List.mem_map.mp hs1 with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hs2 with ⟨x, hx, rfl⟩
      exact Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem Bp (Finset.mem_toList.mp hp))
        (Finset.disjoint_singleton_right.mpr
          (Finset.disjoint_right.mp hBbig_disj_A0 (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1))
    have hLctrl_fold : L_ctrl.foldr (· ∪ ·) ∅ = allCtrls N := by
      ext a
      rw [mem_foldr_union_iff]
      simp only [L_ctrl, List.mem_map, allCtrls, primeCtrls, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨⟨q, e⟩, hqe, rfl⟩, ha⟩
        obtain ⟨hq, he1, he2⟩ := mem_ctrlPairs.mp hqe
        exact ⟨q, hq, e, ⟨he1, he2⟩, ha⟩
      · rintro ⟨q, hq, e, ⟨he1, he2⟩, ha⟩
        exact ⟨ctrlSet N q e, ⟨(q, e), mem_ctrlPairs.mpr ⟨hq, he1, he2⟩, rfl⟩, ha⟩
    have hLtail_disj_C : ∀ s ∈ L_tail, Disjoint (CSet N) s := by
      intro s hs
      rcases List.mem_append.mp hs with hs1 | hs2
      · rcases List.mem_map.mp hs1 with ⟨p, hp, rfl⟩
        exact (Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem Bp (Finset.mem_toList.mp hp))
          (Finset.disjoint_of_subset_right (CSet_subset_A0 hN) hBbig_disj_A0)).symm
      · rcases List.mem_map.mp hs2 with ⟨x, hx, rfl⟩
        exact Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
    have hL_pw : L.Pairwise Disjoint := by
      rw [List.pairwise_append]
      refine ⟨hLctrl_pw, hLtail_pw, fun s₁ hs1 s₂ hs2 => ?_⟩
      have hs1_sub : s₁ ⊆ CSet N := fun a ha =>
        Finset.mem_union_right _ (hLctrl_fold ▸ mem_foldr_union_iff.mpr ⟨s₁, hs1, ha⟩)
      exact Finset.disjoint_of_subset_left hs1_sub (hLtail_disj_C s₂ hs2)
    have hL_disj_P2 : ∀ s ∈ L, Disjoint (P2 N) s := by
      intro s hs
      rcases List.mem_append.mp hs with hs1 | hs2
      · have hs1_sub : s ⊆ allCtrls N := fun a ha => hLctrl_fold ▸ mem_foldr_union_iff.mpr ⟨s, hs1, ha⟩
        exact Finset.disjoint_of_subset_right hs1_sub (disjoint_P2_allCtrls N)
      · exact Finset.disjoint_of_subset_left Finset.subset_union_left (hLtail_disj_C s hs2)
    have hL_lt1 : ∀ s ∈ L, unitSum s < 1 := by
      intro s hs
      rcases List.mem_append.mp hs with hs1 | hs2
      · rcases List.mem_map.mp hs1 with ⟨⟨q, e⟩, hqe, rfl⟩
        obtain ⟨hq, he1, _⟩ := mem_ctrlPairs.mp hqe
        obtain ⟨hq3, _, hqp⟩ := mem_oddPrimesLe.mp hq
        have hterm : ∀ c ∈ ctrlSet N q e, (1 : ℚ) / (c : ℚ) ≤ (1 : ℚ) / (q : ℚ) := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨r, hr, rfl⟩
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hq_le : q ≤ q ^ e * 2 ^ aVal N q e * r := by
            have h1 : q ≤ q ^ e := by simpa using Nat.pow_le_pow_right hqp.pos he1
            have h2 : q ^ e ≤ q ^ e * (2 ^ aVal N q e * r) :=
              Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) (by omega))
            simpa [mul_assoc] using h1.trans h2
          rw [one_div, one_div]
          exact inv_anti₀ (by exact_mod_cast hqp.pos) (by exact_mod_cast hq_le)
        have hcard : (ctrlSet N q e).card ≤ q - 1 := by
          calc (ctrlSet N q e).card ≤ (Finset.Icc 1 (q - 1)).card := Finset.card_image_le
            _ = q - 1 := by rw [Nat.card_Icc]; simp
        calc
          unitSum (ctrlSet N q e) ≤ ∑ _c ∈ ctrlSet N q e, (1 : ℚ) / (q : ℚ) := Finset.sum_le_sum hterm
          _ = ((ctrlSet N q e).card : ℚ) * ((1 : ℚ) / (q : ℚ)) := by simp
          _ ≤ ((q - 1 : ℕ) : ℚ) / (q : ℚ) := by rw [mul_one_div]; gcongr
          _ < 1 := by
            rw [div_lt_one (by exact_mod_cast hqp.pos)]
            exact_mod_cast (by omega : q - 1 < q)
      · rcases List.mem_append.mp hs2 with hs2a | hs2b
        · rcases List.mem_map.mp hs2a with ⟨p, hp, rfl⟩
          exact hBp_lt1 p (Finset.mem_toList.mp hp)
        · rcases List.mem_map.mp hs2b with ⟨x, hx, rfl⟩
          have hx' := Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)
          have hxI := Finset.mem_Icc.mp (A0_subset_Icc N hx'.1)
          have hx_ne1 : x ≠ 1 := fun h => hx'.2 (h ▸ Finset.mem_union_left _ (Finset.mem_insert_self 1 _))
          unfold unitSum
          rw [Finset.sum_singleton, div_lt_one (by exact_mod_cast hxI.1)]
          exact_mod_cast (by omega : 1 < x)
    have hL_total : unitSum (P2 N) + (L.map unitSum).sum = unitSum (A0 N) + unitSum B_big := by
      have h1 : (L_ctrl.map unitSum).sum = unitSum (allCtrls N) := by
        rw [← hLctrl_fold, unitSum_foldr_union_of_pairwise L_ctrl hLctrl_pw]
      have h2 : (L_big.map unitSum).sum = unitSum B_big := by
        simp only [L_big, List.map_map]
        rw [list_map_sum_eq_toFinset_sum bigPrimes.toList bigPrimes.nodup_toList, Finset.toList_toFinset]
        unfold unitSum B_big
        exact (Finset.sum_biUnion hBp_disj).symm
      have h3 : (L_rest.map unitSum).sum = unitSum restA0 := by
        simp only [L_rest, List.map_map]
        rw [list_map_sum_eq_toFinset_sum restA0.toList restA0.nodup_toList, Finset.toList_toFinset]
        unfold unitSum
        refine Finset.sum_congr rfl fun x _ => by simp
      have hC_sum : unitSum (P2 N) + unitSum (allCtrls N) = unitSum (CSet N) :=
        (unitSum_union_disjoint (disjoint_P2_allCtrls N)).symm
      have hA0_sp : unitSum (CSet N) + unitSum restA0 = unitSum (A0 N) := by
        have := unitSum_sdiff (CSet_subset_A0 hN); linarith
      simp only [L, L_tail, List.map_append, List.sum_append]
      linarith
    have hs0_lt : unitSum (P2 N) < (k : ℚ) + 1 := by
      have hP2 := unitSum_P2_lt_two N
      have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
    have hT_le : (k : ℚ) + 1 ≤ unitSum (P2 N) + (L.map unitSum).sum := by
      have hbad := unitSum_badSmooth_lt_one N
      linarith
    obtain ⟨L', hpref, hlo, hhi⟩ :=
      list_prefix_in_window_lt unitSum ((k : ℚ) + 1) L (unitSum (P2 N)) hs0_lt hT_le hL_lt1
    set U : Finset ℕ := P2 N ∪ L'.foldr (· ∪ ·) ∅
    have hL'_pw : L'.Pairwise Disjoint := hL_pw.sublist hpref.sublist
    have hdisj_P2_L' : Disjoint (P2 N) (L'.foldr (· ∪ ·) ∅) := by
      rw [Finset.disjoint_right]
      intro a ha haP2
      obtain ⟨s, hs, has⟩ := mem_foldr_union_iff.mp ha
      exact Finset.disjoint_left.mp (hL_disj_P2 s (hpref.subset hs)) haP2 has
    have hU_sum : unitSum U = unitSum (P2 N) + (L'.map unitSum).sum := by
      rw [unitSum_union_disjoint hdisj_P2_L', unitSum_foldr_union_of_pairwise L' hL'_pw]
    have hL_sub_Icc : ∀ s ∈ L, s ⊆ Finset.Icc 1 N := by
      intro s hs
      rcases List.mem_append.mp hs with hs1 | hs2
      · intro a ha
        exact A0_subset_Icc N (allCtrls_subset_A0 N (hLctrl_fold ▸ mem_foldr_union_iff.mpr ⟨s, hs1, ha⟩))
      · rcases List.mem_append.mp hs2 with hs2a | hs2b
        · rcases List.mem_map.mp hs2a with ⟨p, _, rfl⟩
          exact (Finset.filter_subset _ _).trans hBsub
        · rcases List.mem_map.mp hs2b with ⟨x, hx, rfl⟩
          exact Finset.singleton_subset_iff.mpr
            (A0_subset_Icc N (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1)
    have hU_sub : U ⊆ Finset.Icc 1 N := by
      refine Finset.union_subset ((P2_subset_A0 hN).trans (A0_subset_Icc N)) fun a ha => ?_
      obtain ⟨s, hs, has⟩ := mem_foldr_union_iff.mp ha
      exact hL_sub_Icc s (hpref.subset hs) has
    have hex_P : ∃ P : List (ℕ × ℕ), P <+: ctrlPairs N ∧
        (∀ x ∈ P, ctrlSet N x.1 x.2 ⊆ U) ∧
        (∀ p, p.Prime → 2 < p → DenCoprime p ((p : ℚ) ^ (countP P p) * unitSum U)) := by
      rcases prefix_append_cases hpref with hcase1 | ⟨L_tail', hpref_tail, hL'_eq⟩
      · set P : List (ℕ × ℕ) := (ctrlPairs N).take L'.length
        have hP : P <+: ctrlPairs N := List.take_prefix _ _
        have hL'_map : L' = P.map (fun x => ctrlSet N x.1 x.2) := by
          rcases hcase1 with ⟨T, hT⟩
          have h1 := congr_arg (List.take L'.length) hT
          rw [List.take_left, ← List.map_take] at h1
          exact h1
        refine ⟨P, hP, ?_, ?_⟩
        · intro x hx a ha
          refine Finset.mem_union_right _ (mem_foldr_union_iff.mpr ⟨ctrlSet N x.1 x.2, ?_, ha⟩)
          rw [hL'_map]
          exact List.mem_map.mpr ⟨x, hx, rfl⟩
        · intro p hp hp2
          refine denCoprime_pow_mul_unitSum hp U (fun n hn => (Finset.mem_Icc.mp (hU_sub hn)).1) ?_
          intro n hn
          rcases Finset.mem_union.mp hn with hnP2 | hnL'
          · have hndvd : ¬ p ∣ n := by
              rcases Finset.mem_insert.mp hnP2 with rfl | hpos
              · exact hp.not_dvd_one
              · rcases Finset.mem_image.mp hpos with ⟨i, _, rfl⟩
                intro hd; have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hd); omega
            rw [Nat.factorization_eq_zero_of_not_dvd hndvd]; exact Nat.zero_le _
          · obtain ⟨s, hs, hns⟩ := mem_foldr_union_iff.mp hnL'
            rw [hL'_map] at hs
            rcases List.mem_map.mp hs with ⟨⟨q, e⟩, hqeP, rfl⟩
            obtain ⟨hq, he1, he2⟩ := mem_ctrlPairs.mp (hP.subset hqeP)
            obtain ⟨hq3, hqy, _⟩ := mem_oddPrimesLe.mp hq
            rcases lt_trichotomy p q with hlt | rfl | hgt
            · have hp_mem : p ∈ oddPrimesLe y := mem_oddPrimesLe.mpr ⟨by omega, by omega, hp⟩
              rw [countP_eq_eMax_of_lt_mem_prefix hP hqeP hp_mem hlt]
              have hn_all : n ∈ allCtrls N :=
                Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_biUnion.mpr ⟨e, Finset.mem_Icc.mpr ⟨he1, he2⟩, hns⟩⟩
              exact (pow_mul_sub_one_le_iff hp_mem).mp
                ((Finset.mem_filter.mp (allCtrls_subset_A0 N hn_all)).2.2 p hp_mem)
            · rw [mem_ctrlSet_factorization_self hq hns]
              exact le_countP_of_mem_prefix hP hqeP
            · have hndvd : ¬ p ∣ n := fun hd => by
                have := mem_ctrlSet_prime_le hq hns hp hd; omega
              rw [Nat.factorization_eq_zero_of_not_dvd hndvd]; exact Nat.zero_le _
      · refine ⟨ctrlPairs N, List.prefix_refl _, ?_, ?_⟩
        · intro x hx a ha
          refine Finset.mem_union_right _ (mem_foldr_union_iff.mpr ⟨ctrlSet N x.1 x.2, ?_, ha⟩)
          rw [hL'_eq]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
        · intro p hp hp2
          by_cases hpy : p ≤ y
          · have hp_mem : p ∈ oddPrimesLe y := mem_oddPrimesLe.mpr ⟨by omega, hpy, hp⟩
            rw [countP_ctrlPairs hp_mem]
            refine denCoprime_pow_mul_unitSum hp U (fun n hn => (Finset.mem_Icc.mp (hU_sub hn)).1) ?_
            intro n hn
            rcases Finset.mem_union.mp hn with hnP2 | hnL'
            · exact (pow_mul_sub_one_le_iff hp_mem).mp
                ((Finset.mem_filter.mp (P2_subset_A0 hN hnP2)).2.2 p hp_mem)
            · obtain ⟨s, hs, hns⟩ := mem_foldr_union_iff.mp hnL'
              have hsL := hpref.subset hs
              rcases List.mem_append.mp hsL with hs1 | hs2
              · have hnA0 : n ∈ A0 N :=
                  allCtrls_subset_A0 N (hLctrl_fold ▸ mem_foldr_union_iff.mpr ⟨s, hs1, hns⟩)
                exact (pow_mul_sub_one_le_iff hp_mem).mp ((Finset.mem_filter.mp hnA0).2.2 p hp_mem)
              · rcases List.mem_append.mp hs2 with hs2a | hs2b
                · rcases List.mem_map.mp hs2a with ⟨p', hp', rfl⟩
                  exact hBp_fac p' (Finset.mem_toList.mp hp') n hns p hp_mem
                · rcases List.mem_map.mp hs2b with ⟨x, hx, rfl⟩
                  rw [Finset.mem_singleton.mp hns]
                  have hxA0 := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1
                  exact (pow_mul_sub_one_le_iff hp_mem).mp ((Finset.mem_filter.mp hxA0).2.2 p hp_mem)
          · have hcnt0 : countP (ctrlPairs N) p = 0 := by
              unfold countP
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro x hx
              have hxy := (mem_oddPrimesLe.mp (mem_ctrlPairs.mp hx).1).2.1
              simp only [decide_eq_true_eq]; omega
            rw [hcnt0, pow_zero, one_mul]
            have hU_eq : U = CSet N ∪ L_tail'.foldr (· ∪ ·) ∅ := by
              ext a
              change a ∈ P2 N ∪ L'.foldr (· ∪ ·) ∅ ↔ a ∈ (P2 N ∪ allCtrls N) ∪ L_tail'.foldr (· ∪ ·) ∅
              rw [Finset.mem_union, Finset.mem_union, Finset.mem_union,
                mem_foldr_union_iff, mem_foldr_union_iff, ← hLctrl_fold, mem_foldr_union_iff, hL'_eq]
              constructor
              · rintro (h | ⟨s, hs, has⟩)
                · exact Or.inl (Or.inl h)
                · rcases List.mem_append.mp hs with hs1 | hs2
                  · exact Or.inl (Or.inr ⟨s, hs1, has⟩)
                  · exact Or.inr ⟨s, hs2, has⟩
              · rintro ((h | ⟨s, hs1, has⟩) | ⟨s, hs2, has⟩)
                · exact Or.inl h
                · exact Or.inr ⟨s, List.mem_append_left _ hs1, has⟩
                · exact Or.inr ⟨s, List.mem_append_right _ hs2, has⟩
            have hdisj_C_tail' : Disjoint (CSet N) (L_tail'.foldr (· ∪ ·) ∅) := by
              rw [Finset.disjoint_right]
              intro a ha haC
              obtain ⟨s, hs, has⟩ := mem_foldr_union_iff.mp ha
              exact Finset.disjoint_left.mp (hLtail_disj_C s (hpref_tail.subset hs)) haC has
            rw [hU_eq, unitSum_union_disjoint hdisj_C_tail']
            refine denCoprime_add hp ?_ ?_
            · refine denCoprime_sum hp _ _ fun n hn => ?_
              have hnA0 := CSet_subset_A0 hN hn
              have hn_pos : 0 < n := (Finset.mem_Icc.mp (A0_subset_Icc N hnA0)).1
              refine denCoprime_one_div_nat hn_pos fun hd => ?_
              have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn_pos.ne'⟩
              have hle := (Finset.mem_filter.mp hnA0).2.1 p hp_mem
              omega
            · refine denCoprime_foldr_union hp L_tail' (hLtail_pw.sublist hpref_tail.sublist) fun s hs => ?_
              rcases List.mem_append.mp (hpref_tail.subset hs) with hs1 | hs2
              · rcases List.mem_map.mp hs1 with ⟨p', hp', rfl⟩
                exact hBp_coprime p' (Finset.mem_toList.mp hp') p hp (by omega)
              · rcases List.mem_map.mp hs2 with ⟨x, hx, rfl⟩
                have hxA0 := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1
                have hx_pos : 0 < x := (Finset.mem_Icc.mp (A0_subset_Icc N hxA0)).1
                unfold unitSum
                rw [Finset.sum_singleton]
                refine denCoprime_one_div_nat hx_pos fun hd => ?_
                have hp_mem : p ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hx_pos.ne'⟩
                have hle := (Finset.mem_filter.mp hxA0).2.1 p hp_mem
                omega
    obtain ⟨P, hP, hP_ctrl, hP_cop⟩ := hex_P
    obtain ⟨U_fin, hUfin_U, val, h1_fin, hval_sum, hval_le, hval_gt⟩ :=
      eliminate_to_int_prefix hN P hP hU_sub Finset.subset_union_left hP_ctrl hP_cop
    have hval_lt : (val : ℚ) < (k : ℚ) + 2 := by linarith
    have hval_gt' : (k : ℚ) - 1 < (val : ℚ) := by linarith
    have hval_le_nat : val ≤ k + 1 := by
      have : val < k + 2 := by exact_mod_cast hval_lt
      omega
    have hval_ge_nat : k ≤ val := by
      have : (k : ℤ) - 1 < (val : ℤ) := by exact_mod_cast hval_gt'
      omega
    rcases (show val = k ∨ val = k + 1 by omega) with rfl | rfl
    · exact ⟨U_fin, hUfin_U.trans hU_sub, hval_sum⟩
    · refine ⟨U_fin.erase 1, (Finset.erase_subset 1 U_fin).trans (hUfin_U.trans hU_sub), ?_⟩
      have h1 := unitSum_erase h1_fin
      rw [hval_sum] at h1
      unfold unitSum at h1
      push_cast at h1 ⊢
      linarith

/--
Erdős Problem 308 (`variants.all_N`): For every `N ≥ 1`, the set of positive integers
representable as a sum of distinct unit fractions with denominators in `{1, ..., N}`
is an initial interval `{1, ..., m}`.
-/
theorem erdos_308.variants.all_N :
    ∀ N ≥ 1, ∃ m, Erdos308.representable N = Set.Icc 1 m := by
  classical
  intro N hN
  have h1_rep : Erdos308.IsRepresentable N 1 :=
    ⟨{1}, Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩), by simp⟩
  have hle_N : ∀ k, Erdos308.IsRepresentable N k → k ≤ N := by
    rintro k ⟨A, hAsub, hAsum⟩
    have hsum_le : (k : ℚ) ≤ (N : ℚ) := by
      calc
        (k : ℚ) = ∑ n ∈ A, (1 : ℚ) / (n : ℚ) := hAsum.symm
        _ ≤ ∑ _n ∈ A, (1 : ℚ) := Finset.sum_le_sum fun n hn => by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hAsub hn)).1
          rw [div_le_one (by exact_mod_cast hn1)]
          exact_mod_cast hn1
        _ = (A.card : ℚ) := by simp
        _ ≤ ((Finset.Icc 1 N).card : ℚ) := by exact_mod_cast Finset.card_le_card hAsub
        _ = (N : ℚ) := by rw [Nat.card_Icc]; simp
    exact_mod_cast hsum_le
  set S : Finset ℕ := (Finset.Icc 1 N).filter (fun k => Erdos308.IsRepresentable N k)
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, h1_rep⟩
  have hne : S.Nonempty := ⟨1, h1S⟩
  set m : ℕ := S.max' hne
  have hm_mem : m ∈ S := Finset.max'_mem S hne
  have hm_rep : Erdos308.IsRepresentable N m := (Finset.mem_filter.mp hm_mem).2
  have hm_ge1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
  refine ⟨m, Set.ext fun k => ?_⟩
  constructor
  · rintro ⟨hk_pos, hk_rep⟩
    have hk_S : k ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hle_N k hk_rep⟩, hk_rep⟩
    exact ⟨hk_pos, Finset.le_max' S k hk_S⟩
  · rintro ⟨hk1, hkm⟩
    refine ⟨hk1, ?_⟩
    have hdown : ∀ d ≤ m - 1, Erdos308.IsRepresentable N (m - d) := by
      intro d
      induction d with
      | zero => intro _; simpa using hm_rep
      | succ d ih =>
        intro hd
        have hstep := ih (by omega)
        have hsub : m - d = (m - (d + 1)) + 1 := by omega
        rw [hsub] at hstep
        exact downstep_all hN (by omega) hstep
    have hkeq : m - (m - k) = k := by omega
    rw [← hkeq]
    exact hdown (m - k) (by omega)

end OpenProofs.Erdos308
