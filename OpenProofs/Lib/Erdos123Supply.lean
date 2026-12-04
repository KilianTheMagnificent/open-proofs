import OpenProofs.Lib.Erdos123Layers
import OpenProofs.Lib.Erdos123Counting
import Mathlib.Analysis.PSeries

/-! Uniform path constants and counts of bad points on distinct prime-exponent layers. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset Filter

def triad (s p q : ℕ) : Prop :=
  (s = 2 ∧ p = 3 ∧ q = 5) ∨ (s = 3 ∧ p = 2 ∧ q = 5) ∨ (s = 5 ∧ p = 2 ∧ q = 3)

def supplies (ε : ℝ) (C D : ℕ) : Prop :=
  ∀ s p q, triad s p q → ∀ N : ℕ, ∀ Z : ℝ, 0 < Z → C*(N+1:ℝ) ≤ Real.log Z →
    Nonempty (StripPath p q N Z (1+ε) D)

theorem have_supplies {ε : ℝ} (hε : 0 < ε) :
    ∃ C D, 0 < C ∧ 0 < D ∧ supplies ε C D := by
  have hw : 1 < 1+ε := by linarith
  obtain ⟨C1,D1,hC1,hD1,H1⟩ := path_exists (p:=3) (q:=5) (by decide) (by decide) (by decide) hw
  obtain ⟨C2,D2,_,_,H2⟩ := path_exists (p:=2) (q:=5) (by decide) (by decide) (by decide) hw
  obtain ⟨C3,D3,_,_,H3⟩ := path_exists (p:=2) (q:=3) (by decide) (by decide) (by decide) hw
  refine ⟨C1+C2+C3,D1+D2+D3,by omega,by omega,?_⟩
  intro s p q tri N Z hZ h
  have weaken {p q c d : ℕ} (hc : c ≤ C1+C2+C3) (hd : d ≤ D1+D2+D3)
      (H : ∀ n : ℕ, ∀ z : ℝ, 0 < z → c*(n+1:ℝ) ≤ Real.log z →
        Nonempty (StripPath p q n z (1+ε) d)) : Nonempty (StripPath p q N Z (1+ε) (D1+D2+D3)) := by
    obtain ⟨P⟩ := H N Z hZ (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)) h)
    exact ⟨{ P with a_step := fun i hi => ⟨(P.a_step i hi).1,by have := (P.a_step i hi).2; omega⟩
                    b_step := fun i hi => ⟨(P.b_step i hi).1,by have := (P.b_step i hi).2; omega⟩ }⟩
  rcases tri with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact weaken (by omega) (by omega) H1
  · exact weaken (by omega) (by omega) H2
  · exact weaken (by omega) (by omega) H3

theorem triad_info {s p q : ℕ} (h : triad s p q) :
    s.Prime ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ s.Coprime p ∧ s.Coprime q ∧ p.Coprime q ∧
      s ≤ 5 ∧ p ≤ 5 ∧ q ≤ 5 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem smooth_mul {x y : ℕ} (hx : smooth x) (hy : smooth y) : smooth (x*y) := by
  obtain ⟨a,b,c,rfl⟩ := hx
  obtain ⟨d,e,f,rfl⟩ := hy
  exact ⟨a+d,b+e,c+f,by simp only [pow_add]; ring⟩

theorem triad_smooth {s p q : ℕ} (h : triad s p q) (a b : ℕ) : smooth (p^a*q^b) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨0,a,b,by simp⟩
  · exact ⟨a,0,b,by simp⟩
  · exact ⟨a,b,0,by simp⟩

noncomputable def bad (ε : ℝ) (Y : ℕ) (α η : ℝ) : Finset ℕ := by
  classical exact (band ε Y).filter (fun x => η ≤ distInt (α*x))

theorem bad_budget {ε α η : ℝ} {Y : ℕ} (hη : 0 ≤ η) :
    ((bad ε Y α η).card:ℝ)*η^2 ≤ ∑ x ∈ band ε Y, (distInt (α*x))^2 := by
  classical
  calc
    _ = ∑ _x ∈ bad ε Y α η, η^2 := by simp
    _ ≤ ∑ x ∈ bad ε Y α η, (distInt (α*x))^2 := by
      apply sum_le_sum; intro x hx; gcongr; exact (mem_filter.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

def fibre (B : Finset ℕ) (s e : ℕ) := B.filter (fun x => x.factorization s = e)

theorem fibre_sum_le (B : Finset ℕ) (s : ℕ) (E : Finset ℕ) :
    ∑ e ∈ E, (fibre B s e).card ≤ B.card := by
  unfold fibre
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

theorem scaled_path {s p q Y H N D : ℕ} {ε : ℝ} (ht : triad s p q) (hε : ε ≤ 1)
    (hH : 0 < H) (hsm : smooth H)
    (P : StripPath p q N ((Y:ℝ)/H) (1+ε) D) :
    ∀ i ≤ N, H*P.value i ∈ band ε Y ∧ (H*P.value i).factorization s = H.factorization s := by
  obtain ⟨hs,hp,hq,_,hsp,hsq,_⟩ := triad_info ht
  intro i hi
  have hv : 0 < P.value i := by dsimp [StripPath.value]; exact Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)
  have cop : s.Coprime (P.value i) := (hsp.pow_right _).mul_right (hsq.pow_right _)
  constructor
  · apply (band_mem hε).2
    refine ⟨smooth_mul hsm (triad_smooth ht _ _),?_,?_⟩
    · have hw := (div_le_iff₀ (show 0 < (H:ℝ) by exact_mod_cast hH)).mp (P.lower i hi)
      exact_mod_cast hw.trans_eq (mul_comm _ _)
    · have hw := P.upper i hi
      have he := mul_lt_mul_of_pos_left hw (show 0 < (H:ℝ) by exact_mod_cast hH)
      rw [Nat.cast_mul]
      apply he.trans_eq
      field_simp
  · rw [Nat.factorization_mul hH.ne' hv.ne',Finsupp.add_apply]
    have hn : ¬s ∣ P.value i := fun h => hs.ne_one (Nat.eq_one_of_dvd_coprimes cop (dvd_refl s) h)
    simp [Nat.factorization_eq_zero_of_not_dvd hn]

theorem tight_layer {s p q Y H N D M : ℕ} {ε α η : ℝ} {r : ℤ} {d : ℕ}
    (ht : triad s p q) (hε : ε ≤ 1) (hH : 0 < H) (hsm : smooth H)
    (P : StripPath p q N ((Y:ℝ)/H) (1+ε) D)
    (hM : 2*(M:ℝ)*η < 1) (_hη : 0 ≤ η) (hη1 : 3*η ≤ 1) (hcap : 5^D ≤ M)
    (hd : 0 < d) (hr : s.Coprime r.natAbs)
    (hnear : |α-(r:ℝ)/((H*s^d:ℕ):ℝ)| * Y < η) :
    (N+1)/(3*d+1) ≤ (fibre (bad ε Y α η) s (H.factorization s)).card := by
  classical
  obtain ⟨hs,hp,hq,hpq,hsp,hsq,hcop,hs5,hp5,hq5⟩ := triad_info ht
  have hmem := scaled_path ht hε hH hsm P
  apply block_witnesses (b:=3*d+1) (L:=N) (P:=fun i => H*P.value i) (by omega) ?_
    (Nat.div_mul_le_self _ _)
  · intro a ha
    by_contra! hnone
    have hgood (i : ℕ) (hai : a ≤ i) (hi : i ≤ a+3*d) : distInt (α*(H*P.value i:ℕ)) < η := by
      have hm := hmem i (by omega)
      have hn := hnone i hai (by omega)
      unfold fibre bad at hn
      simp only [mem_filter,hm.1,hm.2,true_and,and_true,not_le] at hn
      exact hn
    have hx := (band_mem hε).mp (hmem a (by omega)).1
    have hX : ((H*P.value a:ℕ):ℝ) ≤ 2*Y := hx.2.2.le.trans (by gcongr; linarith)
    have hins : |α-(r:ℝ)/((H*s^d:ℕ):ℝ)| * ((H*P.value a:ℕ):ℝ) ≤ 2*η := by
      linarith [mul_le_mul_of_nonneg_left hX (abs_nonneg (α-(r:ℝ)/((H*s^d:ℕ):ℝ)))]
    have hd' : 1 < s^d := one_lt_pow₀ hs.one_lt hd.ne'
    have hunit : (s^d).Coprime (r.natAbs*P.value a) :=
      (hr.mul_right ((hsp.pow_right _).mul_right (hsq.pow_right _))).pow_left _
    exact length_contradiction hp.two_le hs5 (P.layer_run hp.one_lt hq.pos hcop hH hd'
      ((Nat.pow_le_pow_left hp5 D).trans hcap) ((Nat.pow_le_pow_left hq5 D).trans hcap)
      hM hη1 (by omega : a+3*d ≤ N) hunit hgood hins)
  · intro i hi j hj he
    exact P.inj hp hq hpq hi hj (Nat.eq_of_mul_eq_mul_left hH he)

end OpenProofs.Lib.Erdos123Snug
