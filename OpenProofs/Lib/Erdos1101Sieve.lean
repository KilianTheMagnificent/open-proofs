import OpenProofs.Lib.Erdos1101Primes
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import OpenProofs.Lib.Erdos1101Blocks
import OpenProofs.Lib.Erdos1101Reduction

/-! Finite divisor bounds and the integers surviving the small and medium primes. -/

namespace OpenProofs.Lib.Erdos1101

open Finset

/-- A whole number of periods counts exactly, independently of the starting point. -/
theorem count_periods (P : ℕ → Prop) [DecidablePred P] (Q C : ℕ)
    (h : ∀ a, ((Ico a (a+Q)).filter P).card = C) (a k : ℕ) :
    ((Ico a (a+Q*k)).filter P).card = C*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← Ico_union_Ico_eq_Ico
      (show a ≤ a+Q*k by omega) (show a+Q*k ≤ a+Q*k+Q by omega),
      filter_union, card_union_of_disjoint (disjoint_filter_filter
        (Ico_disjoint_Ico_consecutive _ _ _)), ih, h, Nat.mul_succ]

theorem small_block_count (a len Q : ℕ) :
    Q.totient * (len / Q) ≤ ((Ico a (a+len)).filter (Nat.Coprime Q)).card := by
  rw [← count_periods _ Q _ (Nat.filter_coprime_Ico_eq_totient Q) a (len/Q)]
  apply card_le_card
  apply filter_subset_filter
  exact Ico_subset_Ico le_rfl (Nat.add_le_add_left (Nat.mul_div_le len Q) _)

theorem small_block_density (a L Q : ℕ) (hQ : 0 < Q) (hL : 1 ≤ L) :
    ((L:ℝ) - Q - 1) * (Q.totient / (Q:ℝ)) ≤
      (((Ico (a+1) (a+L)).filter (Nat.Coprime Q)).card : ℝ) := by
  let k := (L-1)/Q
  have h1 := small_block_count (a+1) (L-1) Q
  rw [show a+1+(L-1) = a+L by omega] at h1
  have h2 : L-1 < Q*(k+1) := (Nat.div_lt_iff_lt_mul hQ).1 (Nat.lt_succ_self k) |>.trans_eq (Nat.mul_comm _ _)
  have h3 : (L:ℝ)-Q-1 ≤ (Q:ℝ)*k := by
    have : ((L-1:ℕ):ℝ) < (Q:ℝ)*(k+1) := by exact_mod_cast h2
    rw [Nat.cast_sub hL, Nat.cast_one] at this
    linarith
  have h4 : 0 < (Q:ℝ) := by exact_mod_cast hQ
  calc
    _ ≤ (Q*k : ℝ) * (Q.totient / (Q:ℝ)) := by gcongr
    _ = Q.totient * (k:ℝ) := by field_simp
    _ ≤ _ := by exact_mod_cast h1

theorem medium_multiples (a len p : ℕ) (hp : 0 < p) :
    ((Ico a (a+len)).filter (p ∣ ·)).card ≤ len/p+1 := by
  have hperiod (d : ℕ) : ((Ico d (d+p)).filter (p ∣ ·)).card = 1 := by
    rw [Nat.filter_Ico_card_eq_of_periodic d p (p ∣ ·)
      (fun x => propext Nat.dvd_add_self_right)]
    rw [Nat.count_eq_card_filter_range]
    have hset : (range p).filter (p ∣ ·) = {0} := by
      ext x
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hx,hpx⟩
        by_contra hn
        exact hx.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpx)
      · rintro rfl; exact ⟨hp, dvd_zero p⟩
    simp [hset]
  have hlen : len ≤ p*(len/p+1) :=
    ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (len/p))).le.trans_eq (Nat.mul_comm _ _)
  calc
    _ ≤ ((Ico a (a+p*(len/p+1))).filter (p ∣ ·)).card :=
      card_le_card (filter_subset_filter _ (Ico_subset_Ico le_rfl (Nat.add_le_add_left hlen a)))
    _ = _ := by simpa using count_periods _ p 1 hperiod a (len/p+1)

def divisorsInBlock (b n : ℕ) : Finset ℕ := (primeBlock b).filter (· ∣ n)

theorem divisor_sets_disjoint {i j b : ℕ} (hij : i < j) (hsmall : j-i < 2^b) :
    Disjoint (divisorsInBlock b i) (divisorsInBlock b j) := by
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨hB, hpi⟩ := mem_filter.mp hi
  have hlo := (mem_Ico.mp (mem_filter.mp hB).1).1
  have hp := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) (Nat.dvd_sub (mem_filter.mp hj).2 hpi)
  omega

theorem divisor_card_bound {b n R : ℕ} (hn : 0 < n) (hR : n < 2^(R+2)) :
    b * (divisorsInBlock b n).card < R+2 := by
  let D := divisorsInBlock b n
  have hsub : D ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hB,hd⟩ := mem_filter.mp hp
    exact (mem_filter.mp hB).2.mem_primeFactors hd hn.ne'
  have hle : 2^(b*D.card) ≤ n := by
    calc
      _ = ∏ _p ∈ D, 2^b := by simp [pow_mul]
      _ ≤ ∏ p ∈ D, p := prod_le_prod' fun p hp => (mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      _ ≤ n := Nat.le_of_dvd hn ((prod_dvd_prod_of_subset D n.primeFactors id hsub).trans n.prod_primeFactors_dvd)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hle.trans_lt hR)

/-- Sampling a fixed-size subset of a block. The integer inequality retains its denominators. -/
theorem forced_choice_bound {B T : Finset ℕ} {b : ℕ} (hTB : T ⊆ B) (hd : T.card ≤ b)
    (hb : 2*b ≤ B.card) :
    ((B.powersetCard b).filter (T ⊆ ·)).card * ((B.card+1) / 2)^T.card ≤
      (B.powersetCard b).card * b.descFactorial T.card := by
  rw [card_filter_powersetCard_subset _ _ _ hTB hd, card_powersetCard]
  have hpow : ((B.card+1)/2)^T.card ≤ B.card.descFactorial T.card :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial _ _)
  refine (Nat.mul_le_mul_left _ hpow).trans_eq ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.choose_mul (n := B.card) hd
  calc
    _ = T.card.factorial * (B.card.choose T.card * (B.card-T.card).choose (b-T.card)) := by ac_rfl
    _ = _ := by rw [← h]; ac_rfl

end OpenProofs.Lib.Erdos1101

namespace OpenProofs.Lib.Erdos1101

open Finset

def period (s : (d : ℕ) → Slot d) (k : ℕ) := ∏ i ∈ range k, chosen s i

noncomputable def prefixDensity (s : (d : ℕ) → Slot d) (k : ℕ) : ℝ :=
  ∏ i ∈ range k, (1-1/(chosen s i : ℝ))

theorem period_pos (s : (d : ℕ) → Slot d) (k : ℕ) : 0 < period s k :=
  prod_pos fun i _ => (chosen_info s i).2.pos

theorem period_ratio (s : (d : ℕ) → Slot d) (k : ℕ) :
    ((period s k).totient : ℝ) / (period s k : ℝ) = prefixDensity s k := by
  induction k with
  | zero => simp [period, prefixDensity]
  | succ k ih =>
    have hcop : (period s k).Coprime (chosen s k) :=
      Nat.coprime_prod_left_iff.mpr (fun i hi => chosen_coprime s i k (mem_range.mp hi).ne)
    have hr : period s (k+1) = period s k * chosen s k := prod_range_succ _ _
    have hh := (chosen_info s k).2
    have hc : (chosen s k : ℝ) ≠ 0 := by exact_mod_cast hh.ne_zero
    rw [hr, Nat.totient_mul hcop, Nat.totient_prime hh, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hh.one_le, Nat.cast_one, mul_div_mul_comm, ih]
    simp only [prefixDensity, prod_range_succ]
    change prefixDensity s k * _ = prefixDensity s k * _
    congr 1
    field_simp

theorem prefixDensity_bounds (s : (d : ℕ) → Slot d) (k : ℕ) :
    1/2 ≤ prefixDensity s k ∧ prefixDensity s k ≤ 1 := by
  have h1 := (density_bounds s).2.1.trans ((density_bounds s).2.2 (range k))
  refine ⟨h1, ?_⟩
  apply prod_le_one
  · intro i _
    have h : (1:ℝ) ≤ chosen s i := by exact_mod_cast (chosen_info s i).2.one_le
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (chosen s i : ℝ))).mpr h)
  · intro i _; exact sub_le_self _ (by positivity)

theorem reciprocal_between (s : (d : ℕ) → Slot d) (r K : ℕ) (hr : r ≤ K) :
    (∑ i ∈ Ico (blockStart r) (blockStart K), 1 / (chosen s i : ℝ)) ≤ tailBound r := by
  have h (d : ℕ) (hd : r ≤ d) :
      (∑ i ∈ Ico (blockStart r) (blockStart d), 1 / (chosen s i : ℝ)) + tailBound d ≤ tailBound r := by
    induction d, hd using Nat.le_induction with
    | base => simp
    | succ d hd ih =>
      rw [← sum_Ico_consecutive (f := fun i => 1/(chosen s i : ℝ))
        (start_increasing.monotone hd) (start_increasing.monotone (Nat.le_succ _))]
      have hblock : (∑ i ∈ Ico (blockStart d) (blockStart (d+1)), 1/(chosen s i : ℝ)) ≤
          (20+(d:ℝ))/2^(20+d) := by
        calc
          _ ≤ ∑ _i ∈ Ico (blockStart d) (blockStart (d+1)), (1:ℝ)/2^(20+d) := by
            apply sum_le_sum
            intro i hi
            obtain ⟨h1,h2⟩ := mem_Ico.mp hi
            have hh := (chosen_info s i).1.1
            change 2^(20+blockIndex i) ≤ _ at hh
            rw [index_at h1 h2] at hh
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast hh
          _ = _ := by simp [start_succ, div_eq_mul_inv]
      have he : tailBound d = (20+(d:ℝ))/2^(20+d) + tailBound (d+1) := by
        unfold tailBound
        simp only [Nat.cast_add, Nat.cast_one, show 20+(d+1) = 20+d+1 by omega, pow_succ (2:ℝ) (20+d)]
        field_simp
        ring
      linarith
  exact (le_add_of_nonneg_right (show 0 ≤ tailBound K by unfold tailBound; positivity)).trans (h K hr)

theorem interval_survivors (s : (d : ℕ) → Slot d) (a L r K : ℕ)
    (hL : 1 ≤ L) (hr : r ≤ K) :
    let F := range (blockStart K)
    let I := Ico (a+1) (a+L)
    ((L:ℝ)-period s (blockStart r)-1)*prefixDensity s (blockStart r) -
        ((L:ℝ)*tailBound r + blockStart K) ≤
      ((I.filter (fun x => ∀ i ∈ F, ¬chosen s i ∣ x)).card : ℝ) := by
  let I := Ico (a+1) (a+L)
  let D := Ico (blockStart r) (blockStart K)
  let small := I.filter (Nat.Coprime (period s (blockStart r)))
  let mid := D.biUnion fun i => I.filter (chosen s i ∣ ·)
  have hsmall := small_block_density a L _ (period_pos s (blockStart r)) hL
  rw [period_ratio] at hsmall
  change _ ≤ (small.card : ℝ) at hsmall
  have hmid : (mid.card : ℝ) ≤ L*tailBound r+blockStart K := by
    calc
      _ ≤ ∑ i ∈ D, ((I.filter (chosen s i ∣ ·)).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := D) (t := fun i => I.filter (chosen s i ∣ ·)))
      _ ≤ ∑ i ∈ D, ((L:ℝ)*(1/(chosen s i : ℝ))+1) := by
        apply sum_le_sum
        intro i _
        have hI : I ⊆ Ico (a+1) (a+1+L) := Ico_subset_Ico le_rfl (by omega)
        have hh := (card_le_card (filter_subset_filter (chosen s i ∣ ·) hI)).trans
          (medium_multiples (a+1) L _ (chosen_info s i).2.pos)
        calc
          _ ≤ ((L/chosen s i:ℕ):ℝ)+1 := by exact_mod_cast hh
          _ ≤ _ := by simpa [div_eq_mul_inv] using (add_le_add_right
              (Nat.cast_div_le (α := ℝ) (m := L) (n := chosen s i)) (1:ℝ))
      _ = L*(∑ i ∈ D, 1/(chosen s i : ℝ))+D.card := by simp [sum_add_distrib, mul_sum]
      _ ≤ _ := by
        apply add_le_add (mul_le_mul_of_nonneg_left (reciprocal_between s r K hr) (by positivity))
        exact_mod_cast (show D.card ≤ blockStart K by simp [D])
  have hsub : small \ mid ⊆ I.filter (fun x => ∀ i ∈ range (blockStart K), ¬ chosen s i ∣ x) := by
    intro x hx
    obtain ⟨hs,hm⟩ := mem_sdiff.mp hx
    obtain ⟨hxI,hc⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨hxI, fun i hi hdiv => ?_⟩
    by_cases h : i < blockStart r
    · exact (chosen_info s i).2.coprime_iff_not_dvd.mp
        (Nat.coprime_prod_left_iff.mp hc i (mem_range.mpr h)) hdiv
    · apply hm
      exact mem_biUnion.mpr ⟨i, mem_Ico.mpr ⟨by omega, mem_range.mp hi⟩, mem_filter.mpr ⟨hxI,hdiv⟩⟩
  have hcover := (card_le_card_sdiff_add_card (s := small) (t := mid)).trans
    (Nat.add_le_add_right (card_le_card hsub) _)
  change _ ≤ (((I.filter (fun x => ∀ i ∈ range (blockStart K), ¬chosen s i ∣ x)).card) : ℝ)
  linarith [show (small.card : ℝ) ≤ ((I.filter (fun x => ∀ i ∈ range (blockStart K),
    ¬chosen s i ∣ x)).card : ℝ)+mid.card by exact_mod_cast hcover]

end OpenProofs.Lib.Erdos1101

/- A fixed choice in the small blocks leaves a fixed set of targets in each interval. -/

namespace OpenProofs.Lib.Erdos1101

open Finset Filter

def middleEnd (t : ℕ) := Nat.log 2 (4*t)+1

noncomputable def gapLength (s : (d : ℕ) → Slot d) (r t : ℕ) (δ : ℝ) :=
  ⌊(1+δ)*t / prefixDensity s (blockStart r)⌋₊

noncomputable def targetCount (t : ℕ) (δ : ℝ) := ⌈(1+4*δ/5)*t⌉₊

theorem gapLength_bounds (s : (d : ℕ) → Slot d) (r t : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    t ≤ gapLength s r t δ ∧ gapLength s r t δ ≤ 4*t := by
  have ⟨hp,hp1⟩ := prefixDensity_bounds s (blockStart r)
  let P := prefixDensity s (blockStart r)
  change (1:ℝ)/2 ≤ P at hp
  change P ≤ 1 at hp1
  have hp0 : 0 < P := by linarith
  change t ≤ ⌊(1+δ)*t/P⌋₊ ∧ ⌊(1+δ)*t/P⌋₊ ≤ 4*t
  constructor
  · apply Nat.le_floor
    apply (le_div_iff₀ hp0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg (α := ℝ) t),
      mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) t)]
  · apply Nat.floor_le_of_le
    apply (div_le_iff₀ hp0).mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg (α := ℝ) t),
      mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) t)]

theorem survivor_set (s : (d : ℕ) → Slot d) (a r t : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (ht : 1 ≤ t) (hr : r ≤ middleEnd t)
    (htail : tailBound r ≤ δ/200)
    (hperiod : (period s (blockStart r) : ℝ)+2 ≤ δ*t/10)
    (hmid : (blockStart (middleEnd t) : ℝ) ≤ δ*t/50) :
    ∃ T : Finset ℕ, T.card = targetCount t δ ∧
      ∀ x ∈ T, (a < x ∧ x < a+gapLength s r t δ) ∧
        ∀ i < blockStart (middleEnd t), ¬ chosen s i ∣ x := by
  classical
  let L := gapLength s r t δ
  let K := middleEnd t
  let P := prefixDensity s (blockStart r)
  let Q := period s (blockStart r)
  let S := (Ico (a+1) (a+L)).filter (fun x => ∀ i ∈ range (blockStart K), ¬chosen s i ∣ x)
  have hs := interval_survivors s a L r K (ht.trans (gapLength_bounds s r t hδ.le hδ1).1) hr
  change (L-Q-1 : ℝ)*P - ((L:ℝ)*tailBound r + blockStart K) ≤ (S.card : ℝ) at hs
  have hp := prefixDensity_bounds s (blockStart r)
  change (1:ℝ)/2 ≤ P ∧ P ≤ 1 at hp
  have hp0 : 0 < P := by linarith [hp.1]
  have hfloor := Nat.lt_floor_add_one ((1+δ)*t/P)
  change (1+δ)*t/P < (L:ℝ)+1 at hfloor
  have hx := (div_lt_iff₀ hp0).mp hfloor
  have hL : (L:ℝ) ≤ 4*t := by exact_mod_cast (gapLength_bounds s r t hδ.le hδ1).2
  have hLtail : (L:ℝ)*tailBound r ≤ 4*t*(δ/200) :=
    (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hL (by positivity))
  have hQ : (Q:ℝ)+2 ≤ δ*t/10 := hperiod
  have hm : (blockStart K:ℝ) ≤ δ*t/50 := hmid
  have hcard : targetCount t δ ≤ S.card := by
    apply Nat.ceil_le.mpr
    nlinarith [mul_le_mul_of_nonneg_left hp.2 (show 0 ≤ (Q:ℝ)+2 by positivity),
      mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) t)]
  obtain ⟨T,hT⟩ := (powersetCard_nonempty.mpr hcard)
  obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hT
  refine ⟨T, hsize, fun x hx => ?_⟩
  obtain ⟨hi, hf⟩ := mem_filter.mp (hsub hx)
  exact ⟨⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2⟩, fun i h => hf i (mem_range.mpr h)⟩

theorem block_occurs (s : (d : ℕ) → Slot d) {d p : ℕ} (hp : p ∈ (s d).1) :
    ∃ i, blockIndex i = d ∧ chosen s i = p := by
  let e := (s d).1.orderIsoOfFin (mem_powersetCard.mp (s d).2).2
  let j := e.symm ⟨p,hp⟩
  have hj : j.val < 20+d := j.isLt
  let i := blockStart d+j.val
  have hi : blockIndex i = d := index_at (by dsimp [i]; omega)
    (by rw [start_succ]; dsimp [i]; omega)
  have aux {i d : ℕ} (h : blockIndex i = d) :
      chosen s i = (s d).1.orderEmbOfFin (mem_powersetCard.mp (s d).2).2
        ⟨i - blockStart d, by subst d; exact (blockOffset i).isLt⟩ := by subst d; rfl
  refine ⟨i,hi,?_⟩
  rw [aux hi]
  have he : (⟨i-blockStart d, by dsimp [i]; omega⟩ : Fin (20+d)) = j := by ext; dsimp [i]; omega
  rw [he]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨p,hp⟩)

theorem agrees_chosen {s v : (d : ℕ) → Slot d} {N i : ℕ}
    (h : ∀ d < N, s d = v d) (hi : i < blockStart N) : chosen s i = chosen v i := by
  have hd : blockIndex i < N := by
    by_contra! hn
    exact hi.not_ge ((start_increasing.monotone hn).trans (index_lower i))
  simp only [chosen, h _ hd]

theorem prefix_antitone (s : (d : ℕ) → Slot d) : Antitone (prefixDensity s) := by
  intro j k h
  apply prod_le_prod_of_subset_of_le_one (range_mono h)
  · intro i _
    have hp : (1:ℝ) ≤ chosen s i := by exact_mod_cast (chosen_info s i).2.one_le
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (chosen s i : ℝ))).mpr hp)
  · intro i _ _; exact sub_le_self _ (by positivity)

end OpenProofs.Lib.Erdos1101
