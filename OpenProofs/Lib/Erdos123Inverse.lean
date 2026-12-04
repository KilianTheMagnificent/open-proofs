import OpenProofs.Lib.Erdos123Rows
import OpenProofs.Lib.Erdos123Denominators

/-! Inverse estimate at dyadic scales: low energy forces proximity to a bounded fraction. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset Filter

noncomputable def energy (ε : ℝ) (Y : ℕ) (α : ℝ) : ℝ :=
  ∑ x ∈ band ε Y, (distInt (α*x))^2

theorem inverse_estimate {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ G S : ℕ, ∃ η : ℝ, 0 < G ∧ 0 < η ∧ η ≤ 1/100 ∧
    ∀ᶠ N : ℕ in atTop, ∀ α : ℝ,
      energy ε (2^(G*N)) α < (G:ℝ)*N →
      ∃ Q : ℚ, Q.den ≤ S ∧ |α-(Q:ℝ)| * (2^(G*N):ℕ) < η ∧
        (Q.den ≠ 1 → (N:ℝ)/8 * η^2 ≤ energy ε (2^(G*N)) α) := by
  obtain ⟨C,D,hC,hD,hsup⟩ := have_supplies hε
  let M := 5^D+100
  let η : ℝ := 1/(100*M)
  have hMpos : (1:ℝ) ≤ M := by dsimp [M]; push_cast; linarith [show (0:ℝ) ≤ 5^D by positivity]
  have hη : 0 < η := by dsimp [η]; positivity
  have hηsmall : η ≤ 1/100 := by dsimp [η]; gcongr; linarith
  have hM : 2*(M:ℝ)*η < 1 := by dsimp [η]; field_simp; linarith
  let A := 10*(C+1)
  let J := ⌈(A:ℝ)/η^2⌉₊+1
  let b := (J+1)*(4*(C+1))
  let G := A*b
  let K := J*b
  obtain ⟨U,hU⟩ := harmonic_budget K
  refine ⟨G,30^U,η,by dsimp [G,A,b]; positivity,hη,hηsmall,?_⟩
  filter_upwards [eventually_ge_atTop (max U 8)] with N hN
  have hNpos : 0 < N := by omega
  intro α hlow
  let Y := 2^(G*N)
  let n := b*N
  let t := 4*(C+1)*N-1
  have hpos : 0 < Y := by dsimp [Y]; positivity
  have hn : 0 < n := by dsimp [n,b]; positivity
  have hJN : A*n = G*N := by dsimp [n,G]; ring
  have hJ : (A:ℝ) ≤ J*η^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hη)).mp
    exact (Nat.le_ceil _).trans (by dsimp [J]; push_cast; linarith)
  have hbd := bad_budget (ε:=ε) (Y:=Y) (α:=α) hη.le
  have hlow' : energy ε Y α < (A:ℝ)*n := by
    have hE : (A:ℝ)*n = (G:ℝ)*N := by exact_mod_cast hJN
    simpa only [hE] using hlow
  have hB : (bad ε Y α η).card < J*n := by
    by_contra! hfail
    have hreal : (J:ℝ)*n ≤ (bad ε Y α η).card := by exact_mod_cast hfail
    have hmul := mul_le_mul_of_nonneg_right hreal (sq_nonneg η)
    change ((bad ε Y α η).card:ℝ)*η^2 ≤ energy ε Y α at hbd
    have h := hbd.trans_lt hlow'
    linarith [mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg (α:=ℝ) n)]
  have hslots : (J+1)*(t+1) ≤ n+1 := by
    have h' : 0 < 4*(C+1)*N := by positivity
    have ht' : t+1=4*(C+1)*N := by dsimp [t]; omega
    rw [ht']; dsimp [b,n]; ring_nf; omega
  have hrows : ∀ j < n, (C:ℝ)*(n+1) ≤ Real.log ((Y:ℝ)/5^j) := by
    dsimp [Y]; rw [← hJN]; exact log_rows hC le_rfl hn
  have hcap : 5^D ≤ M := by dsimp [M]; omega
  obtain ⟨Q,hden,hsmall,hnear⟩ := clean_fraction hsup he hpos hM hcap hrows hslots
    (hB.trans_le (by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_right n (Nat.le_succ _)))
  have hN1 : 1 ≤ N := by omega
  have ht : 2*C*(N+1)+2 ≤ t := by
    dsimp [t]
    have h := Nat.mul_le_mul_left C hN1
    simp only [Nat.mul_one] at h
    apply Nat.le_sub_of_add_le
    nlinarith
  have hspace := log_room Q.den_pos hpos ht hsmall
  have hK : J*n = K*N := by dsimp [n,K]; ring
  have ⟨hS,hdec⟩ := denominator_and_decay hsup he hpos hη.le (by linarith) hM hcap hden
    hspace hnear (hK ▸ hB.le) (hU N (by omega))
  refine ⟨Q,hS,hnear,fun hq => ?_⟩
  have hnat := hdec hq
  have hN8 : N ≤ 8*((N+1)/4) := by omega
  have h8 := hN8.trans (Nat.mul_le_mul_left 8 hnat)
  have hr : (N:ℝ)/8 ≤ (bad ε Y α η).card := by
    have h : (N:ℝ) ≤ 8*(bad ε Y α η).card := by exact_mod_cast h8
    linarith
  exact (mul_le_mul_of_nonneg_right hr (sq_nonneg η)).trans hbd

end OpenProofs.Lib.Erdos123Snug
