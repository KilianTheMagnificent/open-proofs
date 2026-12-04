import FormalConjectures.ErdosProblems.«123»
/-! Primitive sums with three prime bases and a finite-seed reduction.
The induction follows the strategy of Erdos and Lewin, Mathematics of Computation
65 (1996), Proposition 4. The residue bounds and finite-certificate framework below
are a direct implementation; no external Lean proof source is used. -/
namespace OpenProofs.Lib.PrimitiveThreePrime
open Finset Erdos123 Filter Submonoid
open scoped Pointwise

def pc357_smooth (n : ℕ) : Prop := ∃ i j k : ℕ, n = 3^i*5^j*7^k

def pc357_rep (n : ℕ) : Prop := ∃ s : Finset ℕ,
  (∀ x ∈ s, pc357_smooth x) ∧ IsAntichain (· ∣ ·) (s : Set ℕ) ∧ s.sum id = n

theorem pc357_positive {n : ℕ} (h : pc357_smooth n) : 0 < n := by
  obtain ⟨i,j,k,rfl⟩ := h
  positivity

theorem pc357_triple_smooth {n : ℕ} (h : pc357_smooth n) : pc357_smooth (3*n) := by
  obtain ⟨i,j,k,rfl⟩ := h
  exact ⟨i+1,j,k,by rw [pow_succ]; ring⟩

theorem pc357_triple_antichain (s : Finset ℕ)
    (hs : IsAntichain (· ∣ ·) (s : Set ℕ)) :
    IsAntichain (· ∣ ·) ((s.image (fun x => 3*x)) : Set ℕ) := by
  rw [Finset.coe_image]
  exact hs.image _ (fun {_ _} h => (Nat.mul_dvd_mul_iff_left (by omega : 0 < 3)).mp h)

theorem pc357_triple_sum (s : Finset ℕ) :
    (s.image (fun x => 3*x)).sum id = 3*s.sum id := by
  rw [sum_image (by intro a ha b hb hab; change 3*a = 3*b at hab; omega)]
  simp only [id_eq]
  rw [Finset.mul_sum]

theorem pc357_triple {m : ℕ} (h : pc357_rep m) : pc357_rep (3*m) := by
  obtain ⟨s,hs,ha,hm⟩ := h
  refine ⟨s.image (fun x => 3*x),?_,pc357_triple_antichain s ha,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact pc357_triple_smooth (hs x hx)
  · rw [pc357_triple_sum,hm]

theorem pc357_insert {m p : ℕ} (hm : pc357_rep m) (hp : pc357_smooth p)
    (hc : Nat.Coprime p 3) (hlt : m < p) : pc357_rep (p+3*m) := by
  obtain ⟨s,hs,ha,hsm⟩ := hm
  let t := s.image (fun x => 3*x)
  have hant : IsAntichain (· ∣ ·) (t : Set ℕ) := pc357_triple_antichain s ha
  have hnotdiv : ¬ 3 ∣ p := by
    intro hd
    have h := hc.symm.eq_one_of_dvd hd
    omega
  have hnot : p ∉ t := by
    intro hp
    obtain ⟨x,_,hh⟩ := mem_image.mp hp
    exact hnotdiv ⟨x,hh.symm⟩
  refine ⟨insert p t,?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hp
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact pc357_triple_smooth (hs y hy)
  · rw [coe_insert]
    apply hant.insert
    · intro z hz _ hdiv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact hnotdiv (dvd_trans (dvd_mul_right 3 x) hdiv)
    · intro z hz _ hdiv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have hpx : p ∣ x := hc.dvd_of_dvd_mul_left hdiv
      have hxpos := pc357_positive (hs x hx)
      have hpxle := Nat.le_of_dvd hxpos hpx
      have hxle : x ≤ m := by
        rw [← hsm]
        exact single_le_sum (fun y hy => Nat.zero_le y) hx
      omega
  · rw [sum_insert hnot]
    change p+(s.image (fun x => 3*x)).sum id = p+3*m
    rw [pc357_triple_sum,hsm]

theorem pc357_induction (B : ℕ)
    (hseed : ∀ n, B ≤ n → n ≤ 30*B → pc357_rep n)
    (hgate : ∀ n, 30*B < n → n%3 ≠ 0 →
      ∃ p, pc357_smooth p ∧ Nat.Coprime p 3 ∧ p ≤ n ∧ n%3 = p%3 ∧
        B ≤ (n-p)/3 ∧ (n-p)/3 < p) :
    ∀ n, B ≤ n → pc357_rep n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 30*B
    · exact hseed n hn hsmall
    by_cases hdiv : n%3 = 0
    · have hlt : n/3 < n := by omega
      have hge : B ≤ n/3 := by omega
      have heq : 3*(n/3) = n := by omega
      rw [← heq]
      exact pc357_triple (ih (n/3) hlt hge)
    obtain ⟨p,hp,hcop,hple,hmod,hge,hplt⟩ := hgate n (by omega) hdiv
    have heq : n = p+3*((n-p)/3) := by omega
    have hlt : (n-p)/3 < n := by omega
    rw [heq]
    exact pc357_insert (ih ((n-p)/3) hlt hge) hp hcop hplt

theorem pc357_complete_of_induction (B : ℕ)
    (hseed : ∀ n, B ≤ n → n ≤ 30*B → pc357_rep n)
    (hgate : ∀ n, 30*B < n → n%3 ≠ 0 →
      ∃ p, pc357_smooth p ∧ Nat.Coprime p 3 ∧ p ≤ n ∧ n%3 = p%3 ∧
        B ≤ (n-p)/3 ∧ (n-p)/3 < p) :
    IsDComplete (↑(powers 3)*↑(powers 5)*↑(powers 7)) := by
  filter_upwards [eventually_ge_atTop B] with n hn
  obtain ⟨s,hs,ha,hn⟩ := pc357_induction B hseed hgate n hn
  refine ⟨s,?_,ha,hn⟩
  intro x hx
  obtain ⟨i,j,k,rfl⟩ := hs x hx
  apply Set.mem_mul.mpr
  exact ⟨3^i*5^j,Set.mem_mul.mpr ⟨3^i,⟨i,rfl⟩,5^j,⟨j,rfl⟩,rfl⟩,
    7^k,⟨k,rfl⟩,rfl⟩

theorem pc357_residue_gate (n c : ℕ) (hc : c = 1 ∨ c = 5)
    (hn : 5580 < n) :
    ∃ p, pc357_smooth p ∧ Nat.Coprime p 3 ∧ p % 3 = c % 3 ∧
      p ≤ n ∧ 186 ≤ (n-p)/3 ∧ (n-p)/3 < p := by
  have hcpos : 0 < 70*c := by rcases hc with rfl|rfl <;> norm_num
  have hquot : 9*n/(70*c) ≠ 0 := by rcases hc with rfl|rfl <;> omega
  let k := Nat.log 7 (9*n/(70*c))
  let q := 7^k
  have hqle : q*(70*c) ≤ 9*n :=
    (Nat.le_div_iff_mul_le hcpos).mp (Nat.pow_log_le_self 7 hquot)
  have hqgt : 9*n < (7*q)*(70*c) := by
    apply (Nat.div_lt_iff_lt_mul hcpos).mp
    simpa [q,k,pow_succ,Nat.mul_comm] using
      Nat.lt_pow_succ_log_self (by omega : 1 < 7) (9*n/(70*c))
  have hqmod : q%3 = 1 := by simp [q,Nat.pow_mod]
  have hqcop : Nat.Coprime q 3 := (by decide : Nat.Coprime 7 3).pow_left k
  have hccop : Nat.Coprime c 3 := by rcases hc with rfl|rfl <;> decide
  by_cases hsmall : n < 28*c*q
  · refine ⟨7*c*q,?_,?_,?_,?_,?_,?_⟩
    · rcases hc with rfl|rfl
      · exact ⟨0,0,k+1,by dsimp [q]; simp [pow_succ]; ring⟩
      · exact ⟨0,1,k+1,by dsimp [q]; simp [pow_succ]; ring⟩
    · exact ((by decide : Nat.Coprime 7 3).mul_left hccop).mul_left hqcop
    · simp [Nat.mul_mod,hqmod]
    · nlinarith
    · have h : 10*(7*c*q) ≤ 9*n := by nlinarith
      omega
    · have h : n < 4*(7*c*q) := by nlinarith
      omega
  · refine ⟨25*c*q,?_,?_,?_,?_,?_,?_⟩
    · rcases hc with rfl|rfl
      · exact ⟨0,2,k,by dsimp [q]⟩
      · exact ⟨0,3,k,by dsimp [q]⟩
    · exact ((by decide : Nat.Coprime 25 3).mul_left hccop).mul_left hqcop
    · simp [Nat.mul_mod,hqmod]
    · nlinarith
    · have h : 10*(25*c*q) ≤ 9*n := by nlinarith
      omega
    · have h : n < 4*(25*c*q) := by nlinarith
      omega

theorem pc357_gate : ∀ n, 30*186 < n → n%3 ≠ 0 →
    ∃ p, pc357_smooth p ∧ Nat.Coprime p 3 ∧ p ≤ n ∧ n%3 = p%3 ∧
      186 ≤ (n-p)/3 ∧ (n-p)/3 < p := by
  intro n hn hmod
  by_cases h1 : n%3 = 1
  · obtain ⟨p,hp,hc,hr,hl,hm,hh⟩ := pc357_residue_gate n 1 (Or.inl rfl) hn
    exact ⟨p,hp,hc,hl,by omega,hm,hh⟩
  · obtain ⟨p,hp,hc,hr,hl,hm,hh⟩ := pc357_residue_gate n 5 (Or.inr rfl) hn
    exact ⟨p,hp,hc,hl,by omega,hm,hh⟩

abbrev pc357_exponents := ℕ × ℕ × ℕ

def pc357_value (t : pc357_exponents) : ℕ := 3^t.1*5^t.2.1*7^t.2.2

def pc357_terms (l : List pc357_exponents) : Finset ℕ := (l.map pc357_value).toFinset

def pc357_valid (n : ℕ) (l : List pc357_exponents) : Prop :=
  (∀ x ∈ pc357_terms l, ∀ y ∈ pc357_terms l, x ≠ y → ¬ x ∣ y) ∧
    (pc357_terms l).sum id = n

instance pc357_valid_decidable (n : ℕ) (l : List pc357_exponents) :
    Decidable (pc357_valid n l) := by unfold pc357_valid; infer_instance

noncomputable def pc357_check (n : ℕ) : List (List pc357_exponents) → Bool
  | [] => true
  | l::ls => decide (pc357_valid n l) && pc357_check (n+1) ls

theorem pc357_checked_at {n m : ℕ} {ls : List (List pc357_exponents)}
    (h : pc357_check n ls = true) (hlo : n ≤ m) (hhi : m < n+ls.length) :
    ∃ l, pc357_valid m l := by
  induction ls generalizing n with
  | nil => simp only [List.length_nil,add_zero] at hhi; omega
  | cons l ls ih =>
    simp only [pc357_check,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases he : m = n
    · exact ⟨l,he ▸ h.1⟩
    · apply ih h.2 (by omega)
      simp only [List.length_cons] at hhi
      omega

theorem pc357_witness_sound {n : ℕ} {l : List pc357_exponents}
    (h : pc357_valid n l) : ∃ s : Finset ℕ,
    (∀ x ∈ s, ∃ i j k : ℕ, x = 3^i*5^j*7^k) ∧
      IsAntichain (· ∣ ·) (s : Set ℕ) ∧ s.sum id = n := by
  refine ⟨pc357_terms l,?_,?_,h.2⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact ⟨t.1,t.2.1,t.2.2,rfl⟩
  · intro x hx y hy hne
    exact h.1 x hx y hy hne

end OpenProofs.Lib.PrimitiveThreePrime
