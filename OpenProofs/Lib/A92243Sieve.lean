import OpenProofs.Lib.A92243Engine

namespace OpenProofs.Lib.A92243

private def geom (p c : ℕ) : ℕ := Nat.rec 0 (fun _ g => 2^p * g + 1) c

private theorem geom_mul (p c : ℕ) :
    (2^p - 1) * geom p c + 1 = 2^(c*p) := by
  have h : 2^p - 1 + 1 = (2:ℕ)^p := by have := Nat.two_pow_pos p; omega
  induction c with
  | zero => simp [geom]
  | succ c ih =>
    change (2^p - 1) * (2^p * geom p c + 1) + 1 = _
    rw [Nat.succ_mul, pow_add, ← ih]
    nlinarith only [h, congrArg (fun x : ℕ => x * geom p c * 2^p) h]

theorem stripe_bit (p c j : ℕ) (hp : 0 < p) :
    (stripe c p).testBit j = true ↔ j < c*p ∧ p ∣ j := by
  have hpow : 1 < (2:ℕ)^p := Nat.one_lt_two_pow (by omega)
  have he : stripe c p = geom p c := by
    unfold stripe
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft, ← geom_mul]
    simp [Nat.zero_lt_sub_of_lt hpow]
  rw [he]
  clear he
  induction c generalizing j with
  | zero => simp [geom]
  | succ c ih =>
    change (2^p * geom p c + 1).testBit j = true ↔ _
    rw [Nat.testBit_two_pow_mul_add _ hpow, Nat.succ_mul]
    by_cases hj : j < p
    · rw [if_pos hj, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl; simp; omega
      · rintro ⟨_, hd⟩
        by_contra hn
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
        omega
    · rw [if_neg hj]
      refine (ih (j-p)).trans ?_
      rw [Nat.dvd_sub_iff_left (by omega : p ≤ j) (dvd_refl p)]
      omega

theorem strikes_bit (base w p j : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hj : j < w) :
    (strikes base w p).testBit j = true ↔
      p*p ≤ 2*(base+j)+1 ∧ p ∣ 2*(base+j)+1 := by
  let s := p*p/2
  let phase := (base-s)%p
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega : p ≠ 2)
  have hsq : p*p % 2 = 1 := by rw [Nat.mul_mod, hodd]
  have hs : 2*s+1 = p*p := by dsimp [s]; omega
  change (if base + w ≤ s then 0 else
    (stripe ((w+phase)/p+1) p >>> phase) <<< (s-base)).testBit j = true ↔ _
  split_ifs with hz
  · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    omega
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_shiftRight, stripe_bit _ _ _ hp.pos]
  have hbound := Nat.lt_mul_div_succ (w+phase) hp.pos
  rw [Nat.mul_comm p] at hbound
  by_cases h : s-base ≤ j
  · have hk : (base-s)+(j-(s-base)) = base+j-s := by omega
    have hd : p ∣ phase + (j-(s-base)) ↔ p ∣ base+j-s := by
      simp only [Nat.dvd_iff_mod_eq_zero, phase, Nat.mod_add_mod, hk]
    have he : 2*(base+j)+1 = 2*(base+j-s) + p*p := by omega
    have hn : ¬ p ∣ 2 := fun hh => by have := Nat.le_of_dvd (by decide : 0 < 2) hh; omega
    rw [hd, he, Nat.dvd_add_left (dvd_mul_right p p), hp.dvd_mul, or_iff_right hn]
    omega
  · omega

private theorem foldBits (f : ℕ → ℕ) (l : List ℕ) (m j : ℕ) :
    (l.foldl (fun acc p => acc ||| f p) m).testBit j = true ↔
      m.testBit j = true ∨ ∃ p ∈ l, (f p).testBit j = true := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih => simp [ih, Nat.testBit_or, or_assoc]

private theorem smallPrime_spec (p : ℕ) (h3 : 3 ≤ p) (hmax : p ≤ 1921) (hodd : p % 2 = 1) :
    smallPrime p = true ↔ p.Prime := by
  simp only [smallPrime, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne]
  constructor
  · intro hh
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hlt := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ p)).mp hn
    have hd := Nat.minFac_dvd p
    have hq := Nat.minFac_prime (by omega : p ≠ 1)
    have hne : p.minFac ≠ 2 := by
      rintro he
      rw [he, Nat.dvd_iff_mod_eq_zero] at hd
      omega
    have h2 := hq.two_le
    have hqodd := hq.mod_two_eq_one_iff_ne_two.mpr hne
    have h44 : p.minFac < 44 := by
      by_contra! hh
      nlinarith [Nat.mul_self_le_mul_self hh]
    have he : 2*((p.minFac-3)/2)+3 = p.minFac := by omega
    have ht := hh ((p.minFac-3)/2) (by omega)
    rw [he] at ht
    rcases ht with ht | ht
    · omega
    · exact ht (Nat.dvd_iff_mod_eq_zero.mp hd)
  · intro hp k hk
    by_cases hd : 2*k+3 ∣ p
    · exact Or.inl ((Nat.dvd_prime_two_le hp (by omega)).mp hd).symm
    · exact Or.inr (fun he => hd (Nat.dvd_iff_mod_eq_zero.mpr he))

private theorem inBlocks (p : ℕ) :
    (∃ b < 30, p ∈ divisorBlock b) ↔ p.Prime ∧ 3 ≤ p ∧ p ≤ 1921 := by
  simp only [divisorBlock, List.mem_filter, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨b, hb, ⟨j, hj, rfl⟩, hp⟩
    exact ⟨(smallPrime_spec _ (by omega) (by omega) (by omega)).mp hp, by omega, by omega⟩
  · rintro ⟨hp, hlo, hhi⟩
    have hodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega : p ≠ 2)
    let k := (p-3)/2
    refine ⟨k/32, ?_, ⟨k%32, Nat.mod_lt _ (by decide), ?_⟩, (smallPrime_spec _ hlo hhi hodd).mpr hp⟩ <;> dsimp [k] <;> omega

private theorem exists_strike (base j : ℕ) (hb : base+j < limit) (hn : 0 < base+j) :
    (∃ p, (p.Prime ∧ 3 ≤ p ∧ p ≤ 1921) ∧ p*p ≤ 2*(base+j)+1 ∧ p ∣ 2*(base+j)+1) ↔
      ¬ (2*(base+j)+1).Prime := by
  let n := 2*(base+j)+1
  constructor
  · rintro ⟨p, ⟨_, hp, _⟩, hs, hd⟩ h
    have := (Nat.dvd_prime_two_le h (by omega : 2 ≤ p)).mp hd
    nlinarith
  · intro h
    have hprime := Nat.minFac_prime (by dsimp [n]; omega : n ≠ 1)
    have hd := Nat.minFac_dvd n
    have hsq := Nat.minFac_sq_le_self (by dsimp [n]; omega : 0 < n) h
    have h3 : 3 ≤ n.minFac := by
      have := hprime.two_le
      by_contra! hh
      have he : n.minFac = 2 := by omega
      rw [he] at hd
      dsimp [n] at hd
      omega
    have hlim : n ≤ 3666581 := by dsimp [limit] at hb; dsimp [n]; omega
    have hhi : n.minFac ≤ 1921 := by
      by_contra! hh
      have hh' : 1922 ≤ n.minFac := hh
      nlinarith [Nat.mul_self_le_mul_self hh']
    exact ⟨n.minFac, ⟨hprime, h3, hhi⟩, by simpa [pow_two] using hsq, hd⟩

theorem primeMask_bit (base w j : ℕ) :
    (primeMask base w).testBit j = true ↔
    j < w ∧ base+j < limit ∧ (2*(base+j)+1).Prime := by
  let a := min w (limit-base)
  let bad := (List.range 30).foldl (fun m b => m ||| blockMask base a b)
    (if base = 0 then 1 else 0)
  change ((((1 <<< a)-1) ^^^ (((1 <<< a)-1) &&& bad))).testBit j = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  have ha : j < a ↔ j < w ∧ base+j < limit := by simp [a]; omega
  by_cases hj : j < a
  · have hb := (ha.mp hj).2
    simp [hj, (ha.mp hj).1, hb]
    have hf : bad.testBit j = true ↔
        (base + j = 0 ∨ ∃ p, (p.Prime ∧ 3 ≤ p ∧ p ≤ 1921) ∧
          p*p ≤ 2*(base+j)+1 ∧ p ∣ 2*(base+j)+1) := by
      dsimp only [bad]
      rw [foldBits]
      apply or_congr
      · split_ifs with hz <;> simp [hz, Nat.testBit_one_eq_true_iff_self_eq_zero]
      · simp only [List.mem_range, blockMask, foldBits, Nat.zero_testBit, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨b, hb', p, hm, hs⟩
          have h := (inBlocks p).mp ⟨b,hb',hm⟩
          exact ⟨p,h,(strikes_bit _ _ _ _ h.1 h.2.1 hj).mp hs⟩
        · rintro ⟨p,h,hs⟩
          obtain ⟨b,hb',hm⟩ := (inBlocks p).mpr h
          exact ⟨b,hb',p,hm,(strikes_bit _ _ _ _ h.1 h.2.1 hj).mpr hs⟩
    by_cases hz : base+j = 0
    · have hbad := hf.mpr (Or.inl hz)
      simp [hz, hbad, Nat.not_prime_one]
    · rw [exists_strike _ _ hb (by omega), or_iff_right hz] at hf
      cases hbit : bad.testBit j <;> simp_all
  · simp [hj]
    omega

end OpenProofs.Lib.A92243
