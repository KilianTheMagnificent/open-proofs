import FormalConjectures.ErdosProblems.«888»
import Mathlib.NumberTheory.Chebyshev
import OpenProofs.Lib.PrimeNumberTheorem

/-!
# `Erdos888.erdos_888.variants.semiprimes`

Upstream: `Erdos888.erdos_888.variants.semiprimes` (category research solved), `FormalConjectures/ErdosProblems/888.lean` line 88.
Proof idea: Take the set `A` of squarefree semiprimes `p * q ≤ n` with primes `p ≤ N = ⌊n^(1/4)⌋`
and `p < q ≤ n / p`. To check `RequiredCondition A n` for `a = u * v ≤ b ≤ c ≤ d = w * z` with
`a * b * c * d` a square: if `{u, v}` and `{w, z}` are disjoint, all four distinct primes divide
`b * c`, so `a * d ∣ b * c` and comparing prime-factor counts yields `a * d = b * c`; if
`{u, v} = {w, z}`, then `a = b = c = d`; if they share a single prime `r` (`a = r * s`,
`d = r * t` with `s < t`), squarefreeness of `b, c` forbids both `s, t` dividing the same factor,
so `{b, c} = {s * y, t * y}` for some prime `y`, and `a ≤ b ≤ c ≤ d` forces `y = r` and `a = b`,
`c = d`. For the count, `|A| ≥ ∑_{p ≤ N} (π(n / p) - N) ≥ ∑_{p ≤ N} π(n / p) - N²`. An elementary
Euler-product bound proves Mertens' lower bound `log (log (N + 1)) - 2 ≤ ∑_{p ≤ N} 1 / p`, while
`OpenProofs.Lib.PrimeNumberTheorem.eventually_le_psi` and `Chebyshev.psi_le_primeCounting_mul_log`
yield `π(n / p) ≥ (1 - η)² * (n / (p * log n))` uniformly for `p ≤ N`, giving
`|A| ≥ (1 - ε) * n * log (log n) / log n` eventually for every `ε > 0`.
-/

open Filter
open Erdos888

namespace OpenProofs.Erdos888

private lemma e888s_even_fact {m q : ℕ} (hm : m ≠ 0) (hsq : IsSquare m) :
    Even (m.factorization q) := by
  obtain ⟨k, rfl⟩ := hsq
  have hk : k ≠ 0 := fun h => hm (by simp [h])
  rw [Nat.factorization_mul hk hk, Finsupp.add_apply]
  exact ⟨k.factorization q, rfl⟩

private lemma e888s_prime_dvd_list_prod {x : ℕ} (hx : x.Prime) :
    ∀ {l : List ℕ}, (∀ y ∈ l, y.Prime) → x ∣ l.prod →
      ∃ pre post : List ℕ, l = pre ++ x :: post
  | [], _, hd => (hx.not_dvd_one hd).elim
  | y :: ys, hall, hd => by
    rw [List.prod_cons] at hd
    rcases hx.dvd_mul.mp hd with hxy | hys
    · rw [(Nat.prime_dvd_prime_iff_eq hx (hall y List.mem_cons_self)).mp hxy]
      exact ⟨[], ys, rfl⟩
    · obtain ⟨pre, post, hys_eq⟩ := e888s_prime_dvd_list_prod hx
        (fun z hz => hall z (List.mem_cons_of_mem _ hz)) hys
      exact ⟨y :: pre, post, by simp [hys_eq]⟩

private lemma e888s_prime_list_dvd_eq :
    ∀ {l₁ l₂ : List ℕ}, (∀ x ∈ l₁, x.Prime) → (∀ y ∈ l₂, y.Prime) →
      l₁.length = l₂.length → l₁.prod ∣ l₂.prod → l₁.prod = l₂.prod
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | x :: xs, l₂, h1, h2, hlen, hd => by
    have hx : x.Prime := h1 x List.mem_cons_self
    rw [List.prod_cons] at hd
    obtain ⟨pre, post, rfl⟩ := e888s_prime_dvd_list_prod hx h2 (dvd_trans (dvd_mul_right x _) hd)
    have hprod : (pre ++ x :: post).prod = x * (pre ++ post).prod := by
      simp only [List.prod_append, List.prod_cons]; ring
    rw [hprod] at hd ⊢
    have hxs_dvd : xs.prod ∣ (pre ++ post).prod :=
      (Nat.mul_dvd_mul_iff_left hx.pos).mp hd
    have hlen' : xs.length = (pre ++ post).length := by
      simp only [List.length_cons, List.length_append] at hlen ⊢; omega
    have h2' : ∀ y ∈ pre ++ post, y.Prime := fun y hy => by
      apply h2
      rcases List.mem_append.mp hy with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    rw [List.prod_cons, e888s_prime_list_dvd_eq
      (fun z hz => h1 z (List.mem_cons_of_mem _ hz)) h2' hlen' hxs_dvd]

private lemma e888s_not_isSquare_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ IsSquare (p * q) := by
  intro hsq
  have hev := e888s_even_fact (q := p) (mul_ne_zero hp.ne_zero hq.ne_zero) hsq
  rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
    hp.factorization, hq.factorization, Finsupp.single_eq_same,
    Finsupp.single_apply, if_neg hne.symm, add_zero] at hev
  obtain ⟨k, hk⟩ := hev
  omega

private lemma e888s_prime_dvd_semiprime {s p q : ℕ} (hs : s.Prime) (hp : p.Prime) (hq : q.Prime)
    (h : s ∣ p * q) : ∃ y : ℕ, y.Prime ∧ p * q = s * y := by
  rcases hs.dvd_mul.mp h with h1 | h2
  · rw [(Nat.prime_dvd_prime_iff_eq hs hp).mp h1]; exact ⟨q, hq, rfl⟩
  · rw [(Nat.prime_dvd_prime_iff_eq hs hq).mp h2]; exact ⟨p, hp, mul_comm p q⟩

private lemma e888s_isSquare_cancel {m k : ℕ} (hm : m ≠ 0) (_hk : k ≠ 0)
    (hsq : IsSquare (m * m * k)) : IsSquare k := by
  obtain ⟨t, ht⟩ := hsq
  have hmdvd : m ∣ t := by
    have : m ^ 2 ∣ t ^ 2 := ⟨k, by rw [sq, sq]; exact ht.symm⟩
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp this
  obtain ⟨q, rfl⟩ := hmdvd
  refine ⟨q, ?_⟩
  have heq : (m * m) * k = (m * m) * (q * q) := by
    calc (m * m) * k = (m * q) * (m * q) := ht
      _ = (m * m) * (q * q) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hm)) heq

private lemma e888s_coprime_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime p q :=
  hp.coprime_iff_not_dvd.mpr fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private lemma e888s_one_shared {r s t b c p₂ q₂ p₃ q₃ : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (h2ne : p₂ ≠ q₂)
    (hp₃ : p₃.Prime) (hq₃ : q₃.Prime) (h3ne : p₃ ≠ q₃)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hb : b = p₂ * q₂) (hc : c = p₃ * q₃)
    (hab : r * s ≤ b) (hbc : b ≤ c) (hcd : c ≤ r * t)
    (hsq : IsSquare (r * s * b * c * (r * t))) :
    (r * s) * (r * t) = b * c := by
  have hst_lt : s < t := by
    have : r * s ≤ r * t := hab.trans (hbc.trans hcd)
    have : s ≤ t := Nat.le_of_mul_le_mul_left this hr.pos
    omega
  have hb_ne : b ≠ 0 := hb ▸ mul_ne_zero hp₂.ne_zero hq₂.ne_zero
  have hc_ne : c ≠ 0 := hc ▸ mul_ne_zero hp₃.ne_zero hq₃.ne_zero
  have hred : IsSquare (s * t * (b * c)) := by
    apply e888s_isSquare_cancel hr.ne_zero (mul_ne_zero (mul_ne_zero hs.ne_zero ht.ne_zero)
      (mul_ne_zero hb_ne hc_ne))
    have : r * r * (s * t * (b * c)) = r * s * b * c * (r * t) := by ring
    rwa [this]
  have hstbc_ne : s * t * (b * c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs.ne_zero ht.ne_zero) (mul_ne_zero hb_ne hc_ne)
  have hs_dvd : s ∣ b * c := by
    have hev := e888s_even_fact (q := s) hstbc_ne hred
    rw [Nat.factorization_mul (mul_ne_zero hs.ne_zero ht.ne_zero) (mul_ne_zero hb_ne hc_ne),
      Nat.factorization_mul hs.ne_zero ht.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
      hs.factorization, ht.factorization, Finsupp.single_eq_same,
      Finsupp.single_apply, if_neg hst.symm, add_zero] at hev
    have hpos : 0 < (b * c).factorization s := by obtain ⟨k, hk⟩ := hev; omega
    exact (hs.dvd_iff_one_le_factorization (mul_ne_zero hb_ne hc_ne)).mpr hpos
  have ht_dvd : t ∣ b * c := by
    have hev := e888s_even_fact (q := t) hstbc_ne hred
    rw [Nat.factorization_mul (mul_ne_zero hs.ne_zero ht.ne_zero) (mul_ne_zero hb_ne hc_ne),
      Nat.factorization_mul hs.ne_zero ht.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
      hs.factorization, ht.factorization, Finsupp.single_eq_same,
      Finsupp.single_apply, if_neg hst, zero_add] at hev
    have hpos : 0 < (b * c).factorization t := by obtain ⟨k, hk⟩ := hev; omega
    exact (ht.dvd_iff_one_le_factorization (mul_ne_zero hb_ne hc_ne)).mpr hpos
  have hnot_both_b : ¬ (s ∣ b ∧ t ∣ b) := by
    rintro ⟨hsb, htb⟩
    have hstb : s * t ∣ b := (e888s_coprime_of_ne hs ht hst).mul_dvd_of_dvd_of_dvd hsb htb
    have hbeq : s * t = b := by
      have := e888s_prime_list_dvd_eq (l₁ := [s, t]) (l₂ := [p₂, q₂])
        (by simp [hs, ht]) (by simp [hp₂, hq₂]) rfl (by simpa [hb, mul_assoc] using hstb)
      simpa [hb] using this
    have hc_sq : IsSquare c := by
      apply e888s_isSquare_cancel (mul_ne_zero hs.ne_zero ht.ne_zero) hc_ne
      rw [show s * t * (s * t) * c = s * t * (b * c) by rw [← hbeq]; ring]
      exact hred
    exact e888s_not_isSquare_semiprime hp₃ hq₃ h3ne (hc ▸ hc_sq)
  have hnot_both_c : ¬ (s ∣ c ∧ t ∣ c) := by
    rintro ⟨hsc, htc⟩
    have hstc : s * t ∣ c := (e888s_coprime_of_ne hs ht hst).mul_dvd_of_dvd_of_dvd hsc htc
    have hceq : s * t = c := by
      have := e888s_prime_list_dvd_eq (l₁ := [s, t]) (l₂ := [p₃, q₃])
        (by simp [hs, ht]) (by simp [hp₃, hq₃]) rfl (by simpa [hc, mul_assoc] using hstc)
      simpa [hc] using this
    have hb_sq : IsSquare b := by
      apply e888s_isSquare_cancel (mul_ne_zero hs.ne_zero ht.ne_zero) hb_ne
      rw [show s * t * (s * t) * b = s * t * (b * c) by rw [← hceq]; ring]
      exact hred
    exact e888s_not_isSquare_semiprime hp₂ hq₂ h2ne (hb ▸ hb_sq)
  have _ := hrs; have _ := hrt
  rcases hs.dvd_mul.mp hs_dvd with hsb | hsc <;> rcases ht.dvd_mul.mp ht_dvd with htb | htc
  · exact (hnot_both_b ⟨hsb, htb⟩).elim
  · obtain ⟨y, hy, hby⟩ := e888s_prime_dvd_semiprime hs hp₂ hq₂ (hb ▸ hsb)
    obtain ⟨x, hx, hcx⟩ := e888s_prime_dvd_semiprime ht hp₃ hq₃ (hc ▸ htc)
    have hyx_sq : IsSquare (y * x) := by
      apply e888s_isSquare_cancel (mul_ne_zero hs.ne_zero ht.ne_zero) (mul_ne_zero hy.ne_zero hx.ne_zero)
      rw [show s * t * (s * t) * (y * x) = s * t * (b * c) by rw [hb, hc, hby, hcx]; ring]
      exact hred
    have hyx : y = x := by
      by_contra hne; exact e888s_not_isSquare_semiprime hy hx hne hyx_sq
    subst hyx
    have hry1 : r ≤ y := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hby, ← hb]; exact hab) hs.pos
    have hry2 : y ≤ r := Nat.le_of_mul_le_mul_left (by rw [← hcx, ← hc, mul_comm t r]; exact hcd) ht.pos
    have hyr : y = r := by omega
    rw [hb, hc, hby, hcx, hyr]; ring
  · obtain ⟨y, hy, hby⟩ := e888s_prime_dvd_semiprime ht hp₂ hq₂ (hb ▸ htb)
    obtain ⟨x, hx, hcx⟩ := e888s_prime_dvd_semiprime hs hp₃ hq₃ (hc ▸ hsc)
    have hyx_sq : IsSquare (y * x) := by
      apply e888s_isSquare_cancel (mul_ne_zero hs.ne_zero ht.ne_zero) (mul_ne_zero hy.ne_zero hx.ne_zero)
      rw [show s * t * (s * t) * (y * x) = s * t * (b * c) by rw [hb, hc, hby, hcx]; ring]
      exact hred
    have hyx : y = x := by
      by_contra hne; exact e888s_not_isSquare_semiprime hy hx hne hyx_sq
    subst hyx
    have : t ≤ s := Nat.le_of_mul_le_mul_right (by rw [← hby, ← hb, ← hcx, ← hc]; exact hbc) hy.pos
    omega
  · exact (hnot_both_c ⟨hsc, htc⟩).elim

private lemma e888s_semiprime_quad {a b c d : ℕ}
    (ha : ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ a = p * q)
    (hb : ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ b = p * q)
    (hc : ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ c = p * q)
    (hd : ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ d = p * q)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hsq : IsSquare (a * b * c * d)) :
    a * d = b * c := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := ha
  obtain ⟨p₂, q₂, hp₂, hq₂, h2lt, hbeq⟩ := hb
  obtain ⟨p₃, q₃, hp₃, hq₃, h3lt, hceq⟩ := hc
  obtain ⟨w, z, hw, hz, hwz, rfl⟩ := hd
  by_cases huw : u = w
  · subst huw
    by_cases hvz : v = z
    · subst hvz; have : b = u * v := by omega
      have : c = u * v := by omega
      subst this; rw [‹b = u * v›]
    · exact e888s_one_shared hu hv hz hp₂ hq₂ h2lt.ne hp₃ hq₃ h3lt.ne huv.ne hwz.ne hvz
        hbeq hceq hab hbc hcd hsq
  · by_cases huz : u = z
    · subst huz
      have hvw : v ≠ w := by omega
      have h1 := e888s_one_shared hu hv hw hp₂ hq₂ h2lt.ne hp₃ hq₃ h3lt.ne huv.ne hwz.ne.symm hvw
        hbeq hceq hab hbc (by rw [mul_comm w u] at hcd; exact hcd)
        (by rw [mul_comm w u] at hsq; exact hsq)
      rw [mul_comm u w] at h1; exact h1
    · by_cases hvw : v = w
      · subst hvw
        have h1 := e888s_one_shared hv hu hz hp₂ hq₂ h2lt.ne hp₃ hq₃ h3lt.ne huv.ne.symm hwz.ne huz
          hbeq hceq (by rw [mul_comm u v] at hab; exact hab) hbc hcd
          (by rw [mul_comm u v] at hsq; exact hsq)
        rw [mul_comm v u] at h1; exact h1
      · by_cases hvz : v = z
        · subst hvz
          have h1 := e888s_one_shared hv hu hw hp₂ hq₂ h2lt.ne hp₃ hq₃ h3lt.ne huv.ne.symm
            hwz.ne.symm huw hbeq hceq (by rw [mul_comm u v] at hab; exact hab) hbc
            (by rw [mul_comm w v] at hcd; exact hcd)
            (by rw [mul_comm u v, mul_comm w v] at hsq; exact hsq)
          rw [mul_comm v u, mul_comm v w] at h1; exact h1
        · have hb_ne : b ≠ 0 := hbeq ▸ mul_ne_zero hp₂.ne_zero hq₂.ne_zero
          have hc_ne : c ≠ 0 := hceq ▸ mul_ne_zero hp₃.ne_zero hq₃.ne_zero
          have hdvd_bc : ∀ r : ℕ, r.Prime → (u * v * (w * z)).factorization r = 1 → r ∣ b * c := by
            intro r hr h1
            have htot : IsSquare (u * v * (w * z) * (b * c)) := by
              rwa [show u * v * (w * z) * (b * c) = u * v * b * c * (w * z) by ring]
            have huvwz_ne : u * v * (w * z) ≠ 0 :=
              mul_ne_zero (mul_ne_zero hu.ne_zero hv.ne_zero) (mul_ne_zero hw.ne_zero hz.ne_zero)
            have hev := e888s_even_fact (q := r)
              (mul_ne_zero huvwz_ne (mul_ne_zero hb_ne hc_ne)) htot
            rw [Nat.factorization_mul huvwz_ne (mul_ne_zero hb_ne hc_ne),
              Finsupp.add_apply, h1] at hev
            have hpos : 0 < (b * c).factorization r := by obtain ⟨k, hk⟩ := hev; omega
            exact (hr.dvd_iff_one_le_factorization (mul_ne_zero hb_ne hc_ne)).mpr hpos
          have hfact4 : ∀ r : ℕ, (u * v * (w * z)).factorization r =
              (if u = r then 1 else 0) + (if v = r then 1 else 0) +
                ((if w = r then 1 else 0) + (if z = r then 1 else 0)) := by
            intro r
            rw [Nat.factorization_mul (mul_ne_zero hu.ne_zero hv.ne_zero)
                (mul_ne_zero hw.ne_zero hz.ne_zero),
              Nat.factorization_mul hu.ne_zero hv.ne_zero,
              Nat.factorization_mul hw.ne_zero hz.ne_zero]
            simp only [Finsupp.add_apply, hu.factorization, hv.factorization, hw.factorization,
              hz.factorization, Finsupp.single_apply]
          have hud : u ∣ b * c := hdvd_bc u hu (by rw [hfact4]; simp [huv.ne.symm, Ne.symm huw, Ne.symm huz])
          have hvd : v ∣ b * c := hdvd_bc v hv (by rw [hfact4]; simp [huv.ne, Ne.symm hvw, Ne.symm hvz])
          have hwd : w ∣ b * c := hdvd_bc w hw (by rw [hfact4]; simp [huw, hvw, hwz.ne.symm])
          have hzd : z ∣ b * c := hdvd_bc z hz (by rw [hfact4]; simp [huz, hvz, hwz.ne])
          have huv_d : u * v ∣ b * c :=
            (e888s_coprime_of_ne hu hv huv.ne).mul_dvd_of_dvd_of_dvd hud hvd
          have hwz_d : w * z ∣ b * c :=
            (e888s_coprime_of_ne hw hz hwz.ne).mul_dvd_of_dvd_of_dvd hwd hzd
          have hcop_uv_wz : Nat.Coprime (u * v) (w * z) :=
            Nat.Coprime.mul_left
              (Nat.Coprime.mul_right (e888s_coprime_of_ne hu hw huw) (e888s_coprime_of_ne hu hz huz))
              (Nat.Coprime.mul_right (e888s_coprime_of_ne hv hw hvw) (e888s_coprime_of_ne hv hz hvz))
          have hall_d : u * v * (w * z) ∣ b * c := hcop_uv_wz.mul_dvd_of_dvd_of_dvd huv_d hwz_d
          have heq := e888s_prime_list_dvd_eq (l₁ := [u, v, w, z]) (l₂ := [p₂, q₂, p₃, q₃])
            (by simp [hu, hv, hw, hz]) (by simp [hp₂, hq₂, hp₃, hq₃]) rfl
            (by simpa [hbeq, hceq, mul_assoc] using hall_d)
          simpa [hbeq, hceq, mul_assoc] using heq

private lemma e888s_harmonic_ge_log :
    ∀ N : ℕ, Real.log ((N : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 N, ((m : ℝ)⁻¹)
  | 0 => by simp
  | N + 1 => by
    have hih := e888s_harmonic_ge_log N
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hstep : Real.log (((N + 1 : ℕ) : ℝ) + 1) - Real.log ((N : ℝ) + 1) ≤
        (((N + 1 : ℕ) : ℝ))⁻¹ := by
      have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [← Real.log_div hpos2.ne' hpos1.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have heq : (((N + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) - 1 = (((N + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast; field_simp; ring
      linarith
    push_cast at hstep ⊢
    linarith

private lemma e888s_sum_inv_sq_le :
    ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.Icc 2 N, (((k : ℝ)⁻¹) ^ 2) ≤ 1 - (N : ℝ)⁻¹
  | 0, h => by omega
  | 1, _ => by simp
  | N + 2, _ => by
    have hih := e888s_sum_inv_sq_le (N + 1) (by omega)
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 2)]
    have hstep : ((((N + 2 : ℕ) : ℝ)⁻¹) ^ 2) ≤
        (((N + 1 : ℕ) : ℝ))⁻¹ - (((N + 2 : ℕ) : ℝ))⁻¹ := by
      have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      push_cast
      rw [inv_pow, inv_sub_inv h1.ne' h2.ne',
        show (N : ℝ) + 2 - ((N : ℝ) + 1) = 1 by ring, one_div,
        inv_le_inv₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma e888s_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, r ^ k ≤ (1 - r)⁻¹ := by
  have hid : ∀ m : ℕ, (1 - r) * ∑ k ∈ Finset.range m, r ^ k = 1 - r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have h1r : 0 < 1 - r := by linarith
  rw [← one_div, le_div_iff₀ h1r, mul_comm, hid M]
  linarith [pow_nonneg hr0 M]

private lemma e888s_euler_prod (N : ℕ) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ S), ((m : ℝ)⁻¹) ≤
        ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      obtain ⟨hmI, hmf⟩ := Finset.mem_filter.mp hm
      have hm1 := (Finset.mem_Icc.mp hmI).1
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
      exact Finset.notMem_empty q (hmf (Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩))
    calc ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ ∅), ((m : ℝ)⁻¹)
        ≤ ∑ m ∈ ({1} : Finset ℕ), ((m : ℝ)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert p S hp_not ih =>
    intro hall
    have hp : p.Prime := hall p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hall q (Finset.mem_insert_of_mem hq)
    let T : Finset ℕ := (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ S)
    let U : Finset ℕ := (Finset.range (N + 1)).biUnion fun k => T.image (fun m' => p ^ k * m')
    have hnot_dvd_T : ∀ m' ∈ T, ¬ p ∣ m' := fun m' hm' hd => by
      obtain ⟨hm'I, hm'f⟩ := Finset.mem_filter.mp hm'
      have hm'1 := (Finset.mem_Icc.mp hm'I).1
      exact hp_not (hm'f (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
    have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ)
        (fun k => T.image (fun m' => p ^ k * m')) := by
      intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun m h1 h2 => ?_
      obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨m₂, hm₂, heq⟩ := Finset.mem_image.mp h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcancel : m₁ = p ^ (k₂ - k₁) * m₂ := by
          apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k₁)
          rw [← heq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
        exact hnot_dvd_T m₁ hm₁
          (dvd_trans (dvd_pow_self p (by omega)) ⟨m₂, hcancel⟩)
      · have hcancel : m₂ = p ^ (k₁ - k₂) * m₁ := by
          apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k₂)
          rw [heq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]
        exact hnot_dvd_T m₂ hm₂
          (dvd_trans (dvd_pow_self p (by omega)) ⟨m₁, hcancel⟩)
    have hsub : (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ insert p S) ⊆ U := by
      intro m hm
      obtain ⟨hmI, hmf⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmI
      have hm0 : m ≠ 0 := by omega
      let k := m.factorization p
      have hdvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      have hk_lt : k < N + 1 := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have h3 : p ^ k ≤ m := Nat.le_of_dvd (by omega) hdvd
        omega
      let m' := m / p ^ k
      have hm_eq : p ^ k * m' = m := Nat.mul_div_cancel' hdvd
      have hm'1 : 1 ≤ m' :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_eq; omega
      have hm'N : m' ≤ N := (Nat.div_le_self m _).trans hmN
      have hm'f : m'.primeFactors ⊆ S := by
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqd : q ∣ m' := Nat.dvd_of_mem_primeFactors hq
        have hqm : q ∈ m.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqd ⟨p ^ k, by rw [mul_comm, hm_eq]⟩, hm0⟩
        rcases Finset.mem_insert.mp (hmf hqm) with hqp_eq | hqS
        · exfalso
          rw [hqp_eq] at hqd
          have hpk1 : p ^ (k + 1) ∣ m := by
            obtain ⟨t, ht⟩ := hqd
            exact ⟨t, by rw [← hm_eq, ht, pow_succ]; ring⟩
          have := (hp.pow_dvd_iff_le_factorization hm0).mp hpk1
          dsimp only [k] at this
          omega
        · exact hqS
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt,
        Finset.mem_image.mpr ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'1, hm'N⟩, hm'f⟩,
          hm_eq⟩⟩
    have hgeom : ∑ k ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ k ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      exact e888s_geom_sum_le (by positivity) (by rw [inv_lt_one_iff₀]; right; linarith) (N + 1)
    have hT_nonneg : 0 ≤ ∑ m' ∈ T, ((m' : ℝ)⁻¹) := Finset.sum_nonneg fun _ _ => by positivity
    have h1p_nonneg : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
      exact inv_nonneg.mpr (by linarith)
    calc ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ insert p S), ((m : ℝ)⁻¹)
        ≤ ∑ m ∈ U, ((m : ℝ)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ k ∈ Finset.range (N + 1), ∑ m ∈ T.image (fun m' => p ^ k * m'), ((m : ℝ)⁻¹) :=
          Finset.sum_biUnion hdisj
      _ = ∑ k ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ k * ∑ m' ∈ T, ((m' : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_image (fun a _ b _ hab =>
            Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) hab), Finset.mul_sum]
          refine Finset.sum_congr rfl fun m' _ => ?_
          rw [Nat.cast_mul, Nat.cast_pow, mul_inv, inv_pow]
      _ = (∑ k ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ k) * ∑ m' ∈ T, ((m' : ℝ)⁻¹) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ * ∏ q ∈ S, (1 - (q : ℝ)⁻¹)⁻¹ :=
          mul_le_mul hgeom (ih hS) hT_nonneg h1p_nonneg
      _ = ∏ q ∈ insert p S, (1 - (q : ℝ)⁻¹)⁻¹ := by rw [Finset.prod_insert hp_not]

private lemma e888s_mertens_lower {N : ℕ} (hN : 2 ≤ N) :
    Real.log (Real.log ((N : ℝ) + 1)) - 2 ≤ ∑ p ∈ Nat.primesLE N, ((p : ℝ)⁻¹) := by
  let P := Nat.primesLE N
  have hprod_ge : ∑ m ∈ Finset.Icc 1 N, ((m : ℝ)⁻¹) ≤
      ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have heq : (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ P) = Finset.Icc 1 N := by
      rw [Finset.filter_eq_self]
      intro m hm q hq
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hmN := (Finset.mem_Icc.mp hm).2
      exact Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)).trans hmN,
          Nat.prime_of_mem_primeFactors hq⟩
    rw [← heq]
    exact e888s_euler_prod N P (fun p hp => Nat.prime_of_mem_primesLE hp)
  have hlog_pos : 0 < Real.log ((N : ℝ) + 1) := by
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact Real.log_pos (by linarith)
  have hharm := e888s_harmonic_ge_log N
  have hlog_le : Real.log (Real.log ((N : ℝ) + 1)) ≤
      ∑ p ∈ P, Real.log ((1 - (p : ℝ)⁻¹)⁻¹) := by
    calc Real.log (Real.log ((N : ℝ) + 1))
        ≤ Real.log (∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹) := Real.log_le_log hlog_pos (hharm.trans hprod_ge)
      _ = ∑ p ∈ P, Real.log ((1 - (p : ℝ)⁻¹)⁻¹) := by
          refine Real.log_prod fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
          have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
          exact inv_ne_zero (by linarith)
  have hterm_log : ∀ p ∈ P,
      Real.log ((1 - (p : ℝ)⁻¹)⁻¹) ≤ (p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2 := by
    intro p hp
    let x : ℝ := (p : ℝ)⁻¹
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 / 2 := by
      dsimp only [x]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
    have h1x : 0 < 1 - x := by linarith
    have hexp : (1 - x)⁻¹ ≤ Real.exp (x + 2 * x ^ 2) := by
      calc (1 - x)⁻¹ = x + x ^ 2 / (1 - x) + 1 := by field_simp; ring
        _ ≤ (x + 2 * x ^ 2) + 1 := by
            have : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by rw [div_le_iff₀ h1x]; nlinarith
            linarith
        _ ≤ Real.exp (x + 2 * x ^ 2) := Real.add_one_le_exp _
    calc Real.log ((1 - x)⁻¹)
        ≤ Real.log (Real.exp (x + 2 * x ^ 2)) := Real.log_le_log (inv_pos.mpr h1x) hexp
      _ = x + 2 * x ^ 2 := Real.log_exp _
  have hsq_sum : ∑ p ∈ P, ((p : ℝ)⁻¹) ^ 2 ≤ 1 := by
    have hsub : P ⊆ Finset.Icc 2 N := fun p hp =>
      Finset.mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
    calc ∑ p ∈ P, ((p : ℝ)⁻¹) ^ 2
        ≤ ∑ k ∈ Finset.Icc 2 N, ((k : ℝ)⁻¹) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 - (N : ℝ)⁻¹ := e888s_sum_inv_sq_le N (by omega)
      _ ≤ 1 := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)]
  have hsum_le : ∑ p ∈ P, Real.log ((1 - (p : ℝ)⁻¹)⁻¹) ≤
      (∑ p ∈ P, (p : ℝ)⁻¹) + 2 * ∑ p ∈ P, ((p : ℝ)⁻¹) ^ 2 := by
    calc ∑ p ∈ P, Real.log ((1 - (p : ℝ)⁻¹)⁻¹)
        ≤ ∑ p ∈ P, ((p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2) := Finset.sum_le_sum hterm_log
      _ = (∑ p ∈ P, (p : ℝ)⁻¹) + 2 * ∑ p ∈ P, ((p : ℝ)⁻¹) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  linarith

open scoped Classical in
private lemma e888s_eventually_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤
        (Nat.findGreatest (p n) n : ℝ) := by
  let η : ℝ := ε / 4
  have hη : 0 < η := by dsimp only [η]; linarith
  have hη1 : η < 1 := by dsimp only [η]; linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (OpenProofs.Lib.PrimeNumberTheorem.eventually_le_psi hη)
  let K : ℝ := max 1 ((Real.log 4 + 2) / η)
  let KN : ℕ := max 2 (max (Nat.ceil M₀) (Nat.ceil (8 / η)))
  let n₀ : ℕ := max (KN ^ 4) (Nat.ceil (Real.exp (Real.exp K)) + 1)
  rw [eventually_atTop]
  refine ⟨n₀, fun n hn => ?_⟩
  let N : ℕ := Nat.sqrt (Nat.sqrt n)
  have hKN_le_n : KN ^ 4 ≤ n := le_trans (le_max_left _ _) hn
  have hKN_le_N : KN ≤ N := by
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    have : (KN * KN) * (KN * KN) = KN ^ 4 := by ring
    omega
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hKN_le_N
  have hN_pow4 : N ^ 4 ≤ n := by
    have h1 : N * N ≤ Nat.sqrt n := Nat.sqrt_le _
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le _
    calc N ^ 4 = (N * N) * (N * N) := by ring
      _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
      _ ≤ n := h2
  have hn_lt_N1 : n < (N + 1) ^ 4 := by
    have h1 : Nat.sqrt n < (N + 1) * (N + 1) := Nat.lt_succ_sqrt _
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt _
    have h3 : Nat.sqrt n + 1 ≤ (N + 1) * (N + 1) := h1
    calc n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := h2
      _ ≤ ((N + 1) * (N + 1)) * ((N + 1) * (N + 1)) := Nat.mul_le_mul h3 h3
      _ = (N + 1) ^ 4 := by ring
  have hN_ge_M0 : M₀ ≤ (N : ℝ) := by
    have : Nat.ceil M₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hKN_le_N
    exact le_trans (Nat.le_ceil M₀) (by exact_mod_cast this)
  have hN_ge_8 : 8 / η ≤ (N : ℝ) := by
    have : Nat.ceil (8 / η) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hKN_le_N
    exact le_trans (Nat.le_ceil (8 / η)) (by exact_mod_cast this)
  have hll_ge_K : K ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 : Nat.ceil (Real.exp (Real.exp K)) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : Real.exp (Real.exp K) ≤ (n : ℝ) := by
      have h3 : (Nat.ceil (Real.exp (Real.exp K)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (Real.exp (Real.exp K))]
    have hlog1 : Real.exp K ≤ Real.log (n : ℝ) := by
      calc Real.exp K = Real.log (Real.exp (Real.exp K)) := (Real.log_exp _).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) h2
    calc K = Real.log (Real.exp K) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log (n : ℝ)) := Real.log_le_log (Real.exp_pos _) hlog1
  have hll_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := le_trans (le_max_left _ _) hll_ge_K
  have hn16 : 16 ≤ n :=
    le_trans (by decide : 16 ≤ 2 ^ 4) (le_trans (Nat.pow_le_pow_left hN2 4) hN_pow4)
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.exp_le_exp] at hll_ge1
      have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rwa [Real.exp_log hpos] at hll_ge1
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_lt : Real.log (n : ℝ) < 4 * Real.log ((N : ℝ) + 1) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by have := Nat.pow_le_pow_left hN2 4; omega
      exact_mod_cast this
    have hlt_r : (n : ℝ) < ((N : ℝ) + 1) ^ (4 : ℕ) := by exact_mod_cast hn_lt_N1
    calc Real.log (n : ℝ) < Real.log (((N : ℝ) + 1) ^ (4 : ℕ)) := Real.log_lt_log hn_pos hlt_r
      _ = 4 * Real.log ((N : ℝ) + 1) := by rw [Real.log_pow, Nat.cast_ofNat]
  have hmert : (1 - η) * Real.log (Real.log (n : ℝ)) ≤
      ∑ p ∈ Nat.primesLE N, ((p : ℝ)⁻¹) := by
    have h1 := e888s_mertens_lower hN2
    have h2 : Real.log (Real.log (n : ℝ)) - Real.log 4 ≤ Real.log (Real.log ((N : ℝ) + 1)) := by
      rw [← Real.log_div hlog_pos.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) (by linarith)
    have h3 : Real.log 4 + 2 ≤ η * Real.log (Real.log (n : ℝ)) := by
      have : (Real.log 4 + 2) / η ≤ Real.log (Real.log (n : ℝ)) :=
        le_trans (le_max_right _ _) hll_ge_K
      rwa [div_le_iff₀ hη, mul_comm] at this
    linarith
  let A : Finset ℕ := (Nat.primesLE N).biUnion fun p =>
    ((Nat.primesLE (n / p)).filter (fun q => p < q)).image (fun q => p * q)
  have hA_semi : ∀ m ∈ A, ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = p * q := by
    intro m hm
    obtain ⟨p, hp, hm'⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm'
    obtain ⟨hqP, hpq⟩ := Finset.mem_filter.mp hq
    exact ⟨p, q, Nat.prime_of_mem_primesLE hp, Nat.prime_of_mem_primesLE hqP, hpq, rfl⟩
  have hA_sub : A ⊆ Finset.Ioc 0 n := by
    intro m hm
    obtain ⟨p, hp, hm'⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm'
    obtain ⟨hqP, _⟩ := Finset.mem_filter.mp hq
    have hpp := Nat.prime_of_mem_primesLE hp
    have hqp := Nat.prime_of_mem_primesLE hqP
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hpp.pos hqp.pos,
      le_trans (Nat.mul_le_mul_left p (Nat.le_of_mem_primesLE hqP)) (Nat.mul_div_le n p)⟩
  have hA_req : RequiredCondition A n :=
    ⟨hA_sub, fun a ha b hb c hc d hd hab hbc hcd hsq =>
      e888s_semiprime_quad (hA_semi a ha) (hA_semi b hb) (hA_semi c hc) (hA_semi d hd)
        hab hbc hcd hsq⟩
  have hA_fg : A.card ≤ Nat.findGreatest (p n) n := by
    have hle : A.card ≤ n := by
      calc A.card ≤ (Finset.Ioc 0 n).card := Finset.card_le_card hA_sub
        _ = n := by rw [Nat.card_Ioc, Nat.sub_zero]
    exact Nat.le_findGreatest hle ⟨A, hA_req, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Nat.primesLE N : Set ℕ) fun p =>
      ((Nat.primesLE (n / p)).filter (fun q => p < q)).image (fun q => p * q) := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Finset.disjoint_left.mpr fun m hm₁ hm₂ => ?_
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hm₁
    obtain ⟨q₂, hq₂, heq⟩ := Finset.mem_image.mp hm₂
    have hpp₁ := Nat.prime_of_mem_primesLE hp₁
    have hpp₂ := Nat.prime_of_mem_primesLE hp₂
    have hqp₁ := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq₁).1
    have hqp₂ := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq₂).1
    have hlt₁ := (Finset.mem_filter.mp hq₁).2
    have hlt₂ := (Finset.mem_filter.mp hq₂).2
    rcases hpp₁.dvd_mul.mp (show p₁ ∣ p₂ * q₂ from ⟨q₁, heq⟩) with h | h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hpp₁ hpp₂).mp h)
    · have hp1q2 : p₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hpp₁ hqp₂).mp h
      rcases hpp₂.dvd_mul.mp (show p₂ ∣ p₁ * q₁ from ⟨q₂, heq.symm⟩) with h' | h'
      · exact hne ((Nat.prime_dvd_prime_iff_eq hpp₂ hpp₁).mp h').symm
      · have hp2q1 : p₂ = q₁ := (Nat.prime_dvd_prime_iff_eq hpp₂ hqp₁).mp h'
        omega
  have hA_card_eq : A.card = ∑ p ∈ Nat.primesLE N,
      ((Nat.primesLE (n / p)).filter (fun q => p < q)).card := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun p hp =>
      Finset.card_image_of_injective _ fun _ _ hab =>
        Nat.eq_of_mul_eq_mul_left (Nat.prime_of_mem_primesLE hp).pos hab
  have hPN_card : (Nat.primesLE N).card ≤ N := by
    calc (Nat.primesLE N).card ≤ (Finset.Icc 1 N).card :=
          Finset.card_le_card fun q hq =>
            Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hq).one_le, Nat.le_of_mem_primesLE hq⟩
      _ = N := by rw [Nat.card_Icc]; omega
  have hpi_term : ∀ p ∈ Nat.primesLE N,
      (1 - η) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) * (p : ℝ)⁻¹ - (N : ℝ) ≤
        (((Nat.primesLE (n / p)).filter (fun q => p < q)).card : ℝ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hpN : p ≤ N := Nat.le_of_mem_primesLE hp
    have hnp_ge : N ^ 3 ≤ n / p := by
      refine (Nat.le_div_iff_mul_le hpp.pos).mpr ?_
      calc N ^ 3 * p ≤ N ^ 3 * N := Nat.mul_le_mul_left _ hpN
        _ = N ^ 4 := by ring
        _ ≤ n := hN_pow4
    have hN_le_N3 : (N : ℝ) ≤ ((n / p : ℕ) : ℝ) := by
      have : N ≤ N ^ 3 := by
        calc N = N * 1 := (mul_one N).symm
          _ ≤ N * (N * N) := Nat.mul_le_mul_left N (by nlinarith)
          _ = N ^ 3 := by ring
      exact_mod_cast le_trans this hnp_ge
    have hpsi : (1 - η) * ((n / p : ℕ) : ℝ) ≤ Chebyshev.psi ((n / p : ℕ) : ℝ) :=
      hM₀ _ (hN_ge_M0.trans hN_le_N3)
    have hpsi_pi : Chebyshev.psi ((n / p : ℕ) : ℝ) ≤
        (Nat.primeCounting (n / p) : ℝ) * Real.log (n : ℝ) := by
      have h1 := Chebyshev.psi_le_primeCounting_mul_log (n / p)
      have h2 : Real.log ((n / p : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
        have hpos : (0 : ℝ) < ((n / p : ℕ) : ℝ) := by
          have : 1 ≤ n / p := le_trans (one_le_pow₀ (by omega)) hnp_ge
          exact_mod_cast this
        exact Real.log_le_log hpos (by exact_mod_cast Nat.div_le_self n p)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have hfloor : (1 - η) * ((n : ℝ) / (p : ℝ)) ≤ ((n / p : ℕ) : ℝ) := by
      have hdiv_lt : (n : ℝ) / (p : ℝ) < ((n / p : ℕ) : ℝ) + 1 := by
        have hlt_n : n < p * (n / p + 1) := by
          have := Nat.div_add_mod n p
          have := Nat.mod_lt n hpp.pos
          rw [mul_add, mul_one]; omega
        have hlt_r : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt_n
        rwa [div_lt_iff₀ (by exact_mod_cast hpp.pos : (0 : ℝ) < p), mul_comm]
      have h1_le : 1 ≤ η * ((n : ℝ) / (p : ℝ)) := by
        have : 8 ≤ η * (N : ℝ) := by rwa [div_le_iff₀ hη, mul_comm] at hN_ge_8
        have hle_div : (N : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
          have : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hpp.pos : (0 : ℝ) < p)]
            exact_mod_cast Nat.div_mul_le_self n p
          linarith
        nlinarith
      nlinarith
    have hpi_ge : (1 - η) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) * (p : ℝ)⁻¹ ≤
        (Nat.primeCounting (n / p) : ℝ) := by
      have hmul : (1 - η) ^ 2 * ((n : ℝ) / (p : ℝ)) ≤
          (Nat.primeCounting (n / p) : ℝ) * Real.log (n : ℝ) := by
        calc (1 - η) ^ 2 * ((n : ℝ) / (p : ℝ))
            = (1 - η) * ((1 - η) * ((n : ℝ) / (p : ℝ))) := by ring
          _ ≤ (1 - η) * ((n / p : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hfloor (by linarith)
          _ ≤ (Nat.primeCounting (n / p) : ℝ) * Real.log (n : ℝ) := hpsi.trans hpsi_pi
      have : (1 - η) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) * (p : ℝ)⁻¹ =
          ((1 - η) ^ 2 * ((n : ℝ) / (p : ℝ))) / Real.log (n : ℝ) := by ring
      rw [this, div_le_iff₀ hlog_pos]
      exact hmul
    have hsub_card : Nat.primeCounting (n / p) ≤
        ((Nat.primesLE (n / p)).filter (fun q => p < q)).card + N := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      have hsub : Nat.primesLE (n / p) ⊆
          (Nat.primesLE (n / p)).filter (fun q => p < q) ∪ Nat.primesLE p := by
        intro q hq
        by_cases hlt : p < q
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hlt⟩)
        · exact Finset.mem_union_right _
            (Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_of_mem_primesLE hq⟩)
      have hPp : (Nat.primesLE p).card ≤ N := by
        calc (Nat.primesLE p).card ≤ (Finset.Icc 1 p).card :=
              Finset.card_le_card fun q hq =>
                Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hq).one_le, Nat.le_of_mem_primesLE hq⟩
          _ = p := by rw [Nat.card_Icc]; omega
          _ ≤ N := hpN
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hsub_r : (Nat.primeCounting (n / p) : ℝ) ≤
        (((Nat.primesLE (n / p)).filter (fun q => p < q)).card : ℝ) + (N : ℝ) := by
      exact_mod_cast hsub_card
    linarith
  have hsum_A : (1 - η) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) *
      (∑ p ∈ Nat.primesLE N, ((p : ℝ)⁻¹)) - (N : ℝ) ^ 2 ≤ (A.card : ℝ) := by
    have h1 := Finset.sum_le_sum hpi_term
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      ← Nat.cast_sum, ← hA_card_eq] at h1
    have hPN_r : ((Nat.primesLE N).card : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hPN_card) (Nat.cast_nonneg N)
    linarith
  have hN2_small : (N : ℝ) ^ 2 ≤
      η * ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
    have hlogN1 : Real.log ((N : ℝ) + 1) ≤ (N : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N : ℝ) + 1 by positivity); linarith
    have hlog_le_N2 : Real.log (n : ℝ) ≤ η * (N : ℝ) ^ 2 := by
      have h8 : 8 ≤ η * (N : ℝ) := by rwa [div_le_iff₀ hη, mul_comm] at hN_ge_8
      nlinarith
    have hN4_r : (N : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hN_pow4
    rw [mul_div_assoc', le_div_iff₀ hlog_pos]
    calc (N : ℝ) ^ 2 * Real.log (n : ℝ)
        ≤ (N : ℝ) ^ 2 * (η * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hlog_le_N2 (sq_nonneg _)
      _ = η * (N : ℝ) ^ 4 := by ring
      _ ≤ η * (n : ℝ) := mul_le_mul_of_nonneg_left hN4_r hη.le
      _ ≤ η * ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg n) hll_ge1) hη.le
  have hmain_term : (1 - η) ^ 3 * ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤
      (1 - η) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) * (∑ p ∈ Nat.primesLE N, ((p : ℝ)⁻¹)) := by
    calc (1 - η) ^ 3 * ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        = (1 - η) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) * ((1 - η) * Real.log (Real.log (n : ℝ))) := by
          ring
      _ ≤ (1 - η) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) * (∑ p ∈ Nat.primesLE N, ((p : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hmert (by positivity)
  have hcoef : 1 - ε ≤ (1 - η) ^ 3 - η := by
    have hε4 : ε = 4 * η := by dsimp only [η]; ring
    have hid : (1 - η) ^ 3 - η - (1 - 4 * η) = η ^ 2 * (3 - η) := by ring
    rw [hε4]; nlinarith [sq_nonneg η]
  have hfg_r : (A.card : ℝ) ≤ (Nat.findGreatest (p n) n : ℝ) := by exact_mod_cast hA_fg
  have hpos_g : 0 ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by positivity
  have hstep := mul_le_mul_of_nonneg_right hcoef hpos_g
  linarith

open scoped Classical in
theorem erdos_888.variants.semiprimes :
    ∃ c : ℕ → ℝ, c =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (1 + c n) * ((n : ℝ) * Real.log (Real.log n) / Real.log n) ≤ Nat.findGreatest (p n) n := by
  let g : ℕ → ℝ := fun n => (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
  let c : ℕ → ℝ := fun n => min 0 ((Nat.findGreatest (p n) n : ℝ) / g n - 1)
  have hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n := by
    rw [eventually_atTop]
    refine ⟨16, fun n hn => ?_⟩
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [one_div, Real.log_inv] at h; linarith
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_gt1 : 1 < Real.log (n : ℝ) := by
      calc (1 : ℝ) < 4 * Real.log 2 := by linarith
        _ = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by rw [Real.log_pow, Nat.cast_ofNat]
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by norm_num; linarith)
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
    dsimp only [g]
    positivity
  refine ⟨c, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let ε' : ℝ := min (ε / 2) (1 / 2)
    have hε' : 0 < ε' := lt_min (half_pos hε) (by norm_num)
    have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hε'_le : ε' ≤ ε := le_trans (min_le_left _ _) (by linarith)
    filter_upwards [hg_pos, e888s_eventually_lower hε' hε'1] with n hgn hlow
    have hdiv : 1 - ε' ≤ (Nat.findGreatest (p n) n : ℝ) / g n := (le_div_iff₀ hgn).mpr hlow
    have hc_le0 : c n ≤ 0 := min_le_left _ _
    have hc_ge : -ε' ≤ c n := le_min (by linarith) (by linarith)
    rw [Real.norm_of_nonpos hc_le0, Pi.one_apply, norm_one, mul_one]
    linarith
  · filter_upwards [hg_pos] with n hgn
    have hc_le : c n ≤ (Nat.findGreatest (p n) n : ℝ) / g n - 1 := min_le_right _ _
    have h1 : 1 + c n ≤ (Nat.findGreatest (p n) n : ℝ) / g n := by linarith
    exact (le_div_iff₀ hgn).mp h1

end OpenProofs.Erdos888
