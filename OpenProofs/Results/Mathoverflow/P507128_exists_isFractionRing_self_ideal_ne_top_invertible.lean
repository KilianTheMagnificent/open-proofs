import FormalConjectures.Mathoverflow.«507128»

/-!
# `Mathoverflow507128.exists_isFractionRing_self_ideal_ne_top_invertible`

Upstream: `Mathoverflow507128.exists_isFractionRing_self_ideal_ne_top_invertible` (category research solved), `FormalConjectures/Mathoverflow/507128.lean` line 45.
Proof idea: Realize the cuspidal cubic coordinate ring directly as the univariate polynomial subring
`D = {f : Polynomial ℂ | f.coeff 1 = 0}` (isomorphic to `ℂ[X, Y] / (Y^2 - X^3)` via `X ↦ T^2`,
`Y ↦ T^3`). Let `M = {r : ℂ // r ≠ 1} → ℂ` with `d ∈ D` acting pointwise by `d.eval r`, and form
the commutative idealization ring `R = D × M` with multiplication
`(d₁, m₁) * (d₂, m₂) = (d₁ * d₂, d₁ • m₂ + d₂ • m₁)`.
- Every non-zero-divisor `(d, m) ∈ R` satisfies `d.eval r ≠ 0` for all `r ≠ 1` (else it annihilates
  the indicator at `r`). Since `ℂ` is algebraically closed, `d = C c * (X - 1)^k` (`c ≠ 0`);
  `d.coeff 1 = 0` forces `k = 0`, so `(d, m)` is a unit with inverse `(C c⁻¹, -(c⁻¹)^2 • m)`.
  Hence `IsFractionRing R R` by `IsLocalization.of_le_isUnit`.
- The ideal `I = {(d, m) ∈ R | d.eval 1 = 0}` is proper (`(1, 0) ∉ I`). Taking
  `Q = {g : Polynomial ℂ | g.coeff 0 + g.coeff 1 = 0}` and `J = Q × M` as an `R`-module via
  `(d, n) • (g, w) = (d * g, d • w + n • g)`, the `R`-bilinear map
  `μ (f, m) (g, w) = ((f / (X - 1)) * g, r ↦ (f / (X - 1))(r) * w r + (m r / (r - 1)) * g(r))`
  induces an `R`-linear isomorphism `I ⊗[R] J ≃ₗ[R] R` with inverse
  `1 ↦ (X^2 - 1, 0) ⊗ₜ (h₁, 0) + (X^3 - 1, 0) ⊗ₜ (h₂, 0)` where
  `h₁ = (1 / 2) * (1 - X + X^2)` and `h₂ = (1 / 2) * (1 - X)`.
  Hence `Module.Invertible R I` via `Module.Invertible.left`.
-/

open Polynomial TensorProduct
open Mathoverflow507128

namespace OpenProofs.Mathoverflow507128

noncomputable section

private lemma mo_coeff_mul_one (f g : Polynomial ℂ) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have hant : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    simp
    omega
  rw [hant, Finset.sum_pair (by decide)]

private def moD : Subring (Polynomial ℂ) where
  carrier := {f : Polynomial ℂ | f.coeff 1 = 0}
  zero_mem' := Polynomial.coeff_zero 1
  one_mem' := by simp [Polynomial.coeff_one]
  add_mem' := fun {f g} hf hg => by
    change (f + g).coeff 1 = 0
    rw [Polynomial.coeff_add, hf, hg, add_zero]
  neg_mem' := fun {f} hf => by
    change (-f).coeff 1 = 0
    rw [Polynomial.coeff_neg, hf, neg_zero]
  mul_mem' := fun {f g} hf hg => by
    change (f * g).coeff 1 = 0
    rw [mo_coeff_mul_one, hf, hg, mul_zero, zero_mul, add_zero]

private abbrev MoIdx : Type := {r : ℂ // r ≠ 1}

private structure MoR : Type where
  fst : moD
  snd : MoIdx → ℂ

@[ext]
private lemma moR_ext {x y : MoR} (h1 : x.fst = y.fst) (h2 : ∀ r, x.snd r = y.snd r) : x = y := by
  cases x; cases y; congr 1; exact funext h2

private instance : Zero MoR := ⟨⟨0, fun _ => 0⟩⟩
private instance : One MoR := ⟨⟨1, fun _ => 0⟩⟩
private instance : Add MoR := ⟨fun x y => ⟨x.fst + y.fst, fun r => x.snd r + y.snd r⟩⟩
private instance : Neg MoR := ⟨fun x => ⟨-x.fst, fun r => -x.snd r⟩⟩
private instance : Sub MoR := ⟨fun x y => ⟨x.fst - y.fst, fun r => x.snd r - y.snd r⟩⟩
private instance : Mul MoR :=
  ⟨fun x y => ⟨x.fst * y.fst, fun r => x.fst.1.eval r.1 * y.snd r + y.fst.1.eval r.1 * x.snd r⟩⟩

private instance : CommRing MoR where
  add_assoc a b c := by ext r <;> [exact add_assoc _ _ _; exact add_assoc _ _ _]
  zero_add a := by ext r <;> [exact zero_add _; exact zero_add _]
  add_zero a := by ext r <;> [exact add_zero _; exact add_zero _]
  nsmul n x := ⟨n • x.fst, fun r => (n : ℂ) * x.snd r⟩
  nsmul_zero x := by
    apply moR_ext (zero_nsmul _)
    intro r; change ((0 : ℕ) : ℂ) * x.snd r = 0; simp
  nsmul_succ n x := by
    apply moR_ext (succ_nsmul _ _)
    intro r; change ((n + 1 : ℕ) : ℂ) * x.snd r = (n : ℂ) * x.snd r + x.snd r
    push_cast; ring
  zsmul z x := ⟨z • x.fst, fun r => (z : ℂ) * x.snd r⟩
  zsmul_zero' x := by
    apply moR_ext (zero_zsmul _)
    intro r; change ((0 : ℤ) : ℂ) * x.snd r = 0; simp
  zsmul_succ' n x := by
    apply moR_ext (by
      change ((n + 1 : ℕ) : ℤ) • x.fst = (n : ℤ) • x.fst + x.fst
      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    intro r
    change (((n + 1 : ℕ) : ℤ) : ℂ) * x.snd r = (((n : ℕ) : ℤ) : ℂ) * x.snd r + x.snd r
    push_cast; ring
  zsmul_neg' n x := by
    apply moR_ext (negSucc_zsmul _ _)
    intro r
    change ((Int.negSucc n : ℤ) : ℂ) * x.snd r = -((((n + 1 : ℕ) : ℤ) : ℂ) * x.snd r)
    push_cast; ring
  neg_add_cancel a := by ext r <;> [exact neg_add_cancel _; exact neg_add_cancel _]
  add_comm a b := by ext r <;> [exact add_comm _ _; exact add_comm _ _]
  sub_eq_add_neg a b := by ext r <;> [exact sub_eq_add_neg _ _; exact sub_eq_add_neg _ _]
  left_distrib a b c := by
    apply moR_ext (left_distrib _ _ _)
    intro r
    change a.fst.1.eval r.1 * (b.snd r + c.snd r) + (b.fst.1 + c.fst.1).eval r.1 * a.snd r =
      (a.fst.1.eval r.1 * b.snd r + b.fst.1.eval r.1 * a.snd r) +
        (a.fst.1.eval r.1 * c.snd r + c.fst.1.eval r.1 * a.snd r)
    rw [Polynomial.eval_add]; ring
  right_distrib a b c := by
    apply moR_ext (right_distrib _ _ _)
    intro r
    change (a.fst.1 + b.fst.1).eval r.1 * c.snd r + c.fst.1.eval r.1 * (a.snd r + b.snd r) =
      (a.fst.1.eval r.1 * c.snd r + c.fst.1.eval r.1 * a.snd r) +
        (b.fst.1.eval r.1 * c.snd r + c.fst.1.eval r.1 * b.snd r)
    rw [Polynomial.eval_add]; ring
  zero_mul a := by
    apply moR_ext (zero_mul _)
    intro r
    change (0 : Polynomial ℂ).eval r.1 * a.snd r + a.fst.1.eval r.1 * 0 = 0
    simp
  mul_zero a := by
    apply moR_ext (mul_zero _)
    intro r
    change a.fst.1.eval r.1 * 0 + (0 : Polynomial ℂ).eval r.1 * a.snd r = 0
    simp
  mul_assoc a b c := by
    apply moR_ext (mul_assoc _ _ _)
    intro r
    change (a.fst.1 * b.fst.1).eval r.1 * c.snd r +
        c.fst.1.eval r.1 * (a.fst.1.eval r.1 * b.snd r + b.fst.1.eval r.1 * a.snd r) =
      a.fst.1.eval r.1 * (b.fst.1.eval r.1 * c.snd r + c.fst.1.eval r.1 * b.snd r) +
        (b.fst.1 * c.fst.1).eval r.1 * a.snd r
    rw [Polynomial.eval_mul, Polynomial.eval_mul]; ring
  one_mul a := by
    apply moR_ext (one_mul _)
    intro r
    change (1 : Polynomial ℂ).eval r.1 * a.snd r + a.fst.1.eval r.1 * 0 = a.snd r
    simp
  mul_one a := by
    apply moR_ext (mul_one _)
    intro r
    change a.fst.1.eval r.1 * 0 + (1 : Polynomial ℂ).eval r.1 * a.snd r = a.snd r
    simp
  mul_comm a b := by
    apply moR_ext (mul_comm _ _)
    intro r
    change a.fst.1.eval r.1 * b.snd r + b.fst.1.eval r.1 * a.snd r =
      b.fst.1.eval r.1 * a.snd r + a.fst.1.eval r.1 * b.snd r
    ring

private lemma mo_X1_ne : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

private lemma mo_poly_eq_C_mul_pow :
    ∀ (n : ℕ) (f : Polynomial ℂ), f.natDegree ≤ n → f ≠ 0 →
      (∀ r : ℂ, r ≠ 1 → f.eval r ≠ 0) →
      ∃ (c : ℂ) (k : ℕ), c ≠ 0 ∧ f = Polynomial.C c * (Polynomial.X - 1) ^ k := by
  intro n
  induction n with
  | zero =>
    intro f hdeg hf0 _
    have h0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    refine ⟨f.coeff 0, 0, ?_, by rw [pow_zero, mul_one]; exact hC⟩
    intro hc
    rw [hc, map_zero] at hC
    exact hf0 hC
  | succ n ih =>
    intro f hdeg hf0 hno
    by_cases h0 : f.degree = 0
    · have hnd : f.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
      exact ih f (by omega) hf0 hno
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f h0
      have hr1 : r = 1 := by
        by_contra hne
        exact hno r hne hr
      subst hr1
      have hdvd : (Polynomial.X - Polynomial.C (1 : ℂ)) ∣ f := Polynomial.dvd_iff_isRoot.mpr hr
      rw [map_one] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hf0 hq
      have hnd_mul : f.natDegree = (Polynomial.X - 1 : Polynomial ℂ).natDegree + q.natDegree := by
        rw [hq]; exact Polynomial.natDegree_mul mo_X1_ne hq0
      have hnd_X1 : (Polynomial.X - 1 : Polynomial ℂ).natDegree = 1 := by
        simpa only [map_one] using Polynomial.natDegree_X_sub_C (1 : ℂ)
      have hq_deg : q.natDegree ≤ n := by omega
      have hq_no : ∀ s : ℂ, s ≠ 1 → q.eval s ≠ 0 := by
        intro s hs hqs
        apply hno s hs
        rw [hq, Polynomial.eval_mul, hqs, mul_zero]
      obtain ⟨c, k, hc, hqeq⟩ := ih q hq_deg hq0 hq_no
      refine ⟨c, k + 1, hc, ?_⟩
      rw [hq, hqeq, pow_succ]
      ring

private lemma mo_X_sub_one_pow_coeff (k : ℕ) :
    ((Polynomial.X - 1 : Polynomial ℂ) ^ k).coeff 0 = (-1 : ℂ) ^ k ∧
      ((Polynomial.X - 1 : Polynomial ℂ) ^ k).coeff 1 =
        if k = 0 then 0 else (-1 : ℂ) ^ (k - 1) * (k : ℂ) := by
  induction k with
  | zero => simp [Polynomial.coeff_one]
  | succ k ih =>
    have heq : (Polynomial.X - 1 : Polynomial ℂ) ^ (k + 1) =
        (Polynomial.X - 1 : Polynomial ℂ) ^ k * Polynomial.X -
          (Polynomial.X - 1 : Polynomial ℂ) ^ k := by
      rw [pow_succ]; ring
    rw [heq]
    constructor
    · have hx0 : ((Polynomial.X - 1 : Polynomial ℂ) ^ k * Polynomial.X).coeff 0 = 0 := by
        rw [Polynomial.mul_coeff_zero]; simp [Polynomial.coeff_X]
      rw [Polynomial.coeff_sub, hx0, ih.1, pow_succ]; ring
    · rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X, ih.1, ih.2,
        if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      by_cases hk : k = 0
      · subst hk; simp
      · rw [if_neg hk]
        have hpow : (-1 : ℂ) ^ k = -((-1 : ℂ) ^ (k - 1)) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [pow_succ]; ring
        rw [hpow]
        push_cast
        ring

private lemma moR_isFractionRing : IsFractionRing MoR MoR := by
  classical
  refine IsLocalization.of_le_isUnit ?_
  intro x hx
  have hno : ∀ r : ℂ, r ≠ 1 → x.fst.1.eval r ≠ 0 := by
    intro r hr heval
    let r' : MoIdx := ⟨r, hr⟩
    let y : MoR := ⟨0, fun s => if s = r' then 1 else 0⟩
    have hyx : y * x = 0 := by
      apply moR_ext (zero_mul _)
      intro s
      change (0 : Polynomial ℂ).eval s.1 * x.snd s +
          x.fst.1.eval s.1 * (if s = r' then 1 else 0) = 0
      rw [Polynomial.eval_zero, zero_mul, zero_add]
      by_cases hs : s = r'
      · subst hs; rw [if_pos rfl, mul_one]; exact heval
      · rw [if_neg hs, mul_zero]
    have hy0 : y = 0 := hx.2 y hyx
    have h1 : y.snd r' = 0 := congrArg (fun z : MoR => z.snd r') hy0
    dsimp only [y] at h1
    rw [if_pos rfl] at h1
    exact one_ne_zero h1
  have hf0 : x.fst.1 ≠ 0 := by
    intro h0
    have := hno 0 (by norm_num)
    rw [h0, Polynomial.eval_zero] at this
    exact this rfl
  obtain ⟨c, k, hc, hfeq⟩ := mo_poly_eq_C_mul_pow x.fst.1.natDegree x.fst.1 le_rfl hf0 hno
  have hk0 : k = 0 := by
    by_contra hkne
    have hc1 : x.fst.1.coeff 1 = 0 := x.fst.2
    rw [hfeq, Polynomial.coeff_C_mul, (mo_X_sub_one_pow_coeff k).2, if_neg hkne] at hc1
    have hne : c * ((-1 : ℂ) ^ (k - 1) * (k : ℂ)) ≠ 0 :=
      mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr hkne))
    exact hne hc1
  subst hk0
  rw [pow_zero, mul_one] at hfeq
  let cinvD : moD := ⟨Polynomial.C c⁻¹, by change (Polynomial.C c⁻¹).coeff 1 = 0; simp⟩
  let xinv : MoR := ⟨cinvD, fun r => -(c⁻¹ * c⁻¹) * x.snd r⟩
  have hmul : x * xinv = 1 := by
    apply moR_ext
    · apply Subtype.ext
      change x.fst.1 * Polynomial.C c⁻¹ = 1
      rw [hfeq, ← map_mul, mul_inv_cancel₀ hc, map_one]
    · intro r
      change x.fst.1.eval r.1 * (-(c⁻¹ * c⁻¹) * x.snd r) +
          (Polynomial.C c⁻¹).eval r.1 * x.snd r = 0
      rw [hfeq, Polynomial.eval_C, Polynomial.eval_C]
      field_simp [hc]
      ring
  exact ⟨⟨x, xinv, hmul, (mul_comm xinv x).trans hmul⟩, rfl⟩

private def moI : Ideal MoR where
  carrier := {x : MoR | x.fst.1.eval 1 = 0}
  zero_mem' := Polynomial.eval_zero
  add_mem' := fun {a b} ha hb => by
    change (a.fst.1 + b.fst.1).eval 1 = 0
    rw [Polynomial.eval_add, ha, hb, add_zero]
  smul_mem' := fun a {x} hx => by
    change (a.fst.1 * x.fst.1).eval 1 = 0
    rw [Polynomial.eval_mul, hx, mul_zero]

private lemma moI_ne_top : moI ≠ ⊤ := by
  intro htop
  have h1 : (1 : MoR) ∈ moI := htop ▸ Submodule.mem_top
  change (1 : Polynomial ℂ).eval 1 = 0 at h1
  rw [Polynomial.eval_one] at h1
  exact one_ne_zero h1

private def moQ (f : Polynomial ℂ) (hf : f.eval 1 = 0) : Polynomial ℂ :=
  Classical.choose (Polynomial.dvd_iff_isRoot.mpr hf : (Polynomial.X - Polynomial.C 1) ∣ f)

private lemma moQ_spec {f : Polynomial ℂ} (hf : f.eval 1 = 0) :
    (Polynomial.X - 1) * moQ f hf = f := by
  have h : (Polynomial.X - Polynomial.C 1) * moQ f hf = f :=
    (Classical.choose_spec
      (Polynomial.dvd_iff_isRoot.mpr hf : (Polynomial.X - Polynomial.C 1) ∣ f)).symm
  calc (Polynomial.X - 1) * moQ f hf
      = (Polynomial.X - Polynomial.C 1) * moQ f hf := by congr 2
    _ = f := h

private lemma moQ_unique {f q : Polynomial ℂ} (hf : f.eval 1 = 0)
    (hq : (Polynomial.X - 1) * q = f) : moQ f hf = q :=
  mul_left_cancel₀ mo_X1_ne ((moQ_spec hf).trans hq.symm)

private lemma moQ_add {f g : Polynomial ℂ} (hf : f.eval 1 = 0) (hg : g.eval 1 = 0)
    (hfg : (f + g).eval 1 = 0) :
    moQ (f + g) hfg = moQ f hf + moQ g hg :=
  moQ_unique hfg (by rw [mul_add, moQ_spec hf, moQ_spec hg])

private lemma moQ_mul_left (d : Polynomial ℂ) {f : Polynomial ℂ} (hf : f.eval 1 = 0)
    (hdf : (d * f).eval 1 = 0) :
    moQ (d * f) hdf = d * moQ f hf :=
  moQ_unique hdf (by rw [mul_left_comm, moQ_spec hf])

private lemma moQ_coeff_eq {f : Polynomial ℂ} (hf1 : f.coeff 1 = 0) (hfe : f.eval 1 = 0) :
    (moQ f hfe).coeff 1 = (moQ f hfe).coeff 0 := by
  have heq : f = moQ f hfe * Polynomial.X - moQ f hfe :=
    calc f = (Polynomial.X - 1) * moQ f hfe := (moQ_spec hfe).symm
      _ = moQ f hfe * Polynomial.X - moQ f hfe := by ring
  have hc : f.coeff 1 = (moQ f hfe * Polynomial.X - moQ f hfe).coeff 1 :=
    congrArg (fun p : Polynomial ℂ => p.coeff 1) heq
  rw [hf1, Polynomial.coeff_sub, Polynomial.coeff_mul_X] at hc
  exact (sub_eq_zero.mp hc.symm).symm

private lemma moQ_eval_eq {f : Polynomial ℂ} (hfe : f.eval 1 = 0) (r : MoIdx) :
    f.eval r.1 / (r.1 - 1) = (moQ f hfe).eval r.1 := by
  have hne : r.1 - 1 ≠ 0 := sub_ne_zero.mpr r.2
  have hev : (r.1 - 1) * (moQ f hfe).eval r.1 = f.eval r.1 := by
    have h := congrArg (Polynomial.eval r.1) (moQ_spec hfe)
    simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one] using h
  rw [div_eq_iff hne, mul_comm]
  exact hev.symm

private structure MoJ : Type where
  poly : Polynomial ℂ
  hcoeff : poly.coeff 0 + poly.coeff 1 = 0
  snd : MoIdx → ℂ

@[ext]
private lemma moJ_ext {x y : MoJ} (h1 : x.poly = y.poly) (h2 : ∀ r, x.snd r = y.snd r) : x = y := by
  cases x; cases y; congr 1; exact funext h2

private lemma moJ_mul_coeff {d g : Polynomial ℂ} (hd : d.coeff 1 = 0)
    (hg : g.coeff 0 + g.coeff 1 = 0) :
    (d * g).coeff 0 + (d * g).coeff 1 = 0 := by
  rw [Polynomial.mul_coeff_zero, mo_coeff_mul_one, hd, zero_mul, add_zero, ← mul_add, hg, mul_zero]

private instance : AddCommGroup MoJ where
  zero := ⟨0, by simp, fun _ => 0⟩
  add x y := ⟨x.poly + y.poly, by
    rw [Polynomial.coeff_add, Polynomial.coeff_add]
    linear_combination x.hcoeff + y.hcoeff, fun r => x.snd r + y.snd r⟩
  neg x := ⟨-x.poly, by
    rw [Polynomial.coeff_neg, Polynomial.coeff_neg]
    linear_combination -x.hcoeff, fun r => -x.snd r⟩
  sub x y := ⟨x.poly - y.poly, by
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub]
    linear_combination x.hcoeff - y.hcoeff, fun r => x.snd r - y.snd r⟩
  nsmul n x := ⟨n • x.poly, by
    rw [Polynomial.coeff_smul, Polynomial.coeff_smul, nsmul_eq_mul, nsmul_eq_mul, ← mul_add,
      x.hcoeff, mul_zero], fun r => (n : ℂ) * x.snd r⟩
  nsmul_zero x := by
    apply moJ_ext (zero_nsmul _); intro r; change ((0 : ℕ) : ℂ) * x.snd r = 0; simp
  nsmul_succ n x := by
    apply moJ_ext (succ_nsmul _ _)
    intro r; change ((n + 1 : ℕ) : ℂ) * x.snd r = (n : ℂ) * x.snd r + x.snd r
    push_cast; ring
  zsmul z x := ⟨z • x.poly, by
    rw [Polynomial.coeff_smul, Polynomial.coeff_smul, zsmul_eq_mul, zsmul_eq_mul, ← mul_add,
      x.hcoeff, mul_zero], fun r => (z : ℂ) * x.snd r⟩
  zsmul_zero' x := by
    apply moJ_ext (zero_zsmul _); intro r; change ((0 : ℤ) : ℂ) * x.snd r = 0; simp
  zsmul_succ' n x := by
    apply moJ_ext (by
      change ((n + 1 : ℕ) : ℤ) • x.poly = (n : ℤ) • x.poly + x.poly
      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    intro r
    change (((n + 1 : ℕ) : ℤ) : ℂ) * x.snd r = (((n : ℕ) : ℤ) : ℂ) * x.snd r + x.snd r
    push_cast; ring
  zsmul_neg' n x := by
    apply moJ_ext (negSucc_zsmul _ _)
    intro r
    change ((Int.negSucc n : ℤ) : ℂ) * x.snd r = -((((n + 1 : ℕ) : ℤ) : ℂ) * x.snd r)
    push_cast; ring
  add_assoc a b c := by apply moJ_ext (add_assoc _ _ _); intro r; exact add_assoc _ _ _
  zero_add a := by apply moJ_ext (zero_add _); intro r; exact zero_add _
  add_zero a := by apply moJ_ext (add_zero _); intro r; exact add_zero _
  neg_add_cancel a := by apply moJ_ext (neg_add_cancel _); intro r; exact neg_add_cancel _
  add_comm a b := by apply moJ_ext (add_comm _ _); intro r; exact add_comm _ _
  sub_eq_add_neg a b := by apply moJ_ext (sub_eq_add_neg _ _); intro r; exact sub_eq_add_neg _ _

private instance : Module MoR MoJ where
  smul a y := ⟨a.fst.1 * y.poly, moJ_mul_coeff a.fst.2 y.hcoeff,
    fun r => a.fst.1.eval r.1 * y.snd r + a.snd r * y.poly.eval r.1⟩
  one_smul y := by
    apply moJ_ext (one_mul _)
    intro r; change (1 : Polynomial ℂ).eval r.1 * y.snd r + 0 * y.poly.eval r.1 = y.snd r; simp
  mul_smul a b y := by
    apply moJ_ext (mul_assoc _ _ _)
    intro r
    change (a.fst.1 * b.fst.1).eval r.1 * y.snd r +
        (a.fst.1.eval r.1 * b.snd r + b.fst.1.eval r.1 * a.snd r) * y.poly.eval r.1 =
      a.fst.1.eval r.1 * (b.fst.1.eval r.1 * y.snd r + b.snd r * y.poly.eval r.1) +
        a.snd r * (b.fst.1 * y.poly).eval r.1
    rw [Polynomial.eval_mul, Polynomial.eval_mul]; ring
  smul_zero a := by
    apply moJ_ext (mul_zero _)
    intro r; change a.fst.1.eval r.1 * 0 + a.snd r * (0 : Polynomial ℂ).eval r.1 = 0; simp
  smul_add a y z := by
    apply moJ_ext (left_distrib _ _ _)
    intro r
    change a.fst.1.eval r.1 * (y.snd r + z.snd r) + a.snd r * (y.poly + z.poly).eval r.1 =
      (a.fst.1.eval r.1 * y.snd r + a.snd r * y.poly.eval r.1) +
        (a.fst.1.eval r.1 * z.snd r + a.snd r * z.poly.eval r.1)
    rw [Polynomial.eval_add]; ring
  add_smul a b y := by
    apply moJ_ext (right_distrib _ _ _)
    intro r
    change (a.fst.1 + b.fst.1).eval r.1 * y.snd r + (a.snd r + b.snd r) * y.poly.eval r.1 =
      (a.fst.1.eval r.1 * y.snd r + a.snd r * y.poly.eval r.1) +
        (b.fst.1.eval r.1 * y.snd r + b.snd r * y.poly.eval r.1)
    rw [Polynomial.eval_add]; ring
  zero_smul y := by
    apply moJ_ext (zero_mul _)
    intro r; change (0 : Polynomial ℂ).eval r.1 * y.snd r + 0 * y.poly.eval r.1 = 0; simp

private def moPair (x : moI) (y : MoJ) : MoR :=
  ⟨⟨moQ x.1.fst.1 x.2 * y.poly, by
      change (moQ x.1.fst.1 x.2 * y.poly).coeff 1 = 0
      rw [mo_coeff_mul_one, moQ_coeff_eq x.1.fst.2 x.2, ← mul_add, add_comm, y.hcoeff, mul_zero]⟩,
    fun r => (moQ x.1.fst.1 x.2).eval r.1 * y.snd r + (x.1.snd r / (r.1 - 1)) * y.poly.eval r.1⟩

private def moBilin : moI →ₗ[MoR] MoJ →ₗ[MoR] MoR where
  toFun x :=
    { toFun := fun y => moPair x y
      map_add' := fun y z => by
        apply moR_ext
        · exact Subtype.ext (mul_add _ _ _)
        · intro r
          change (moQ x.1.fst.1 x.2).eval r.1 * (y.snd r + z.snd r) +
              (x.1.snd r / (r.1 - 1)) * (y.poly + z.poly).eval r.1 =
            ((moQ x.1.fst.1 x.2).eval r.1 * y.snd r + (x.1.snd r / (r.1 - 1)) * y.poly.eval r.1) +
              ((moQ x.1.fst.1 x.2).eval r.1 * z.snd r + (x.1.snd r / (r.1 - 1)) * z.poly.eval r.1)
          rw [Polynomial.eval_add]; ring
      map_smul' := fun a y => by
        apply moR_ext
        · apply Subtype.ext
          change moQ x.1.fst.1 x.2 * (a.fst.1 * y.poly) = a.fst.1 * (moQ x.1.fst.1 x.2 * y.poly)
          ring
        · intro r
          change (moQ x.1.fst.1 x.2).eval r.1 *
                (a.fst.1.eval r.1 * y.snd r + a.snd r * y.poly.eval r.1) +
              (x.1.snd r / (r.1 - 1)) * (a.fst.1 * y.poly).eval r.1 =
            a.fst.1.eval r.1 * ((moQ x.1.fst.1 x.2).eval r.1 * y.snd r +
                (x.1.snd r / (r.1 - 1)) * y.poly.eval r.1) +
              (moQ x.1.fst.1 x.2 * y.poly).eval r.1 * a.snd r
          rw [Polynomial.eval_mul, Polynomial.eval_mul]; ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y
    have hq : moQ (x₁.1.fst.1 + x₂.1.fst.1) (moI.add_mem x₁.2 x₂.2) =
        moQ x₁.1.fst.1 x₁.2 + moQ x₂.1.fst.1 x₂.2 :=
      moQ_add x₁.2 x₂.2 (moI.add_mem x₁.2 x₂.2)
    apply moR_ext
    · apply Subtype.ext
      change moQ (x₁.1.fst.1 + x₂.1.fst.1) (moI.add_mem x₁.2 x₂.2) * y.poly =
        moQ x₁.1.fst.1 x₁.2 * y.poly + moQ x₂.1.fst.1 x₂.2 * y.poly
      rw [hq, add_mul]
    · intro r
      change (moQ (x₁.1.fst.1 + x₂.1.fst.1) (moI.add_mem x₁.2 x₂.2)).eval r.1 * y.snd r +
          ((x₁.1.snd r + x₂.1.snd r) / (r.1 - 1)) * y.poly.eval r.1 =
        ((moQ x₁.1.fst.1 x₁.2).eval r.1 * y.snd r + (x₁.1.snd r / (r.1 - 1)) * y.poly.eval r.1) +
          ((moQ x₂.1.fst.1 x₂.2).eval r.1 * y.snd r + (x₂.1.snd r / (r.1 - 1)) * y.poly.eval r.1)
      rw [hq, Polynomial.eval_add, add_div]; ring
  map_smul' a x := by
    apply LinearMap.ext; intro y
    have hq : moQ (a.fst.1 * x.1.fst.1) (moI.smul_mem a x.2) = a.fst.1 * moQ x.1.fst.1 x.2 :=
      moQ_mul_left a.fst.1 x.2 (moI.smul_mem a x.2)
    apply moR_ext
    · apply Subtype.ext
      change moQ (a.fst.1 * x.1.fst.1) (moI.smul_mem a x.2) * y.poly =
        a.fst.1 * (moQ x.1.fst.1 x.2 * y.poly)
      rw [hq, mul_assoc]
    · intro r
      have hev := moQ_eval_eq x.2 r
      change (moQ (a.fst.1 * x.1.fst.1) (moI.smul_mem a x.2)).eval r.1 * y.snd r +
          ((a.fst.1.eval r.1 * x.1.snd r + x.1.fst.1.eval r.1 * a.snd r) / (r.1 - 1)) *
            y.poly.eval r.1 =
        a.fst.1.eval r.1 * ((moQ x.1.fst.1 x.2).eval r.1 * y.snd r +
            (x.1.snd r / (r.1 - 1)) * y.poly.eval r.1) +
          (moQ x.1.fst.1 x.2 * y.poly).eval r.1 * a.snd r
      rw [hq, Polynomial.eval_mul, Polynomial.eval_mul, add_div, mul_div_assoc, mul_div_right_comm,
        hev]
      ring

private def moH1 : Polynomial ℂ :=
  Polynomial.C (1 / 2 : ℂ) * (1 - Polynomial.X + Polynomial.X ^ 2)

private def moH2 : Polynomial ℂ :=
  Polynomial.C (1 / 2 : ℂ) * (1 - Polynomial.X)

private lemma moH_id :
    (Polynomial.X + 1) * moH1 + (Polynomial.X ^ 2 + Polynomial.X + 1) * moH2 = 1 := by
  dsimp only [moH1, moH2]
  calc (Polynomial.X + 1) * (Polynomial.C (1 / 2 : ℂ) * (1 - Polynomial.X + Polynomial.X ^ 2)) +
        (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.C (1 / 2 : ℂ) * (1 - Polynomial.X))
      = Polynomial.C (1 / 2 : ℂ) * Polynomial.C (2 : ℂ) := by rw [map_ofNat]; ring
    _ = 1 := by rw [← map_mul]; norm_num

private def moP1 : moI :=
  ⟨⟨⟨Polynomial.X ^ 2 - 1, by change (Polynomial.X ^ 2 - 1 : Polynomial ℂ).coeff 1 = 0; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]⟩, fun _ => 0⟩,
    by change (Polynomial.X ^ 2 - 1 : Polynomial ℂ).eval 1 = 0; simp⟩

private def moP2 : moI :=
  ⟨⟨⟨Polynomial.X ^ 3 - 1, by change (Polynomial.X ^ 3 - 1 : Polynomial ℂ).coeff 1 = 0; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]⟩, fun _ => 0⟩,
    by change (Polynomial.X ^ 3 - 1 : Polynomial ℂ).eval 1 = 0; simp⟩

private def moQ1 : MoJ :=
  ⟨moH1, by
    dsimp only [moH1]
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow],
    fun _ => 0⟩

private def moQ2 : MoJ :=
  ⟨moH2, by
    dsimp only [moH2]
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_one, Polynomial.coeff_X],
    fun _ => 0⟩

private lemma mo_pair_smul_comm (x : moI) (y : MoJ) (q : MoJ) (hq : ∀ r, q.snd r = 0) :
    moPair x y • q = moPair x q • y := by
  apply moJ_ext
  · change (moQ x.1.fst.1 x.2 * y.poly) * q.poly = (moQ x.1.fst.1 x.2 * q.poly) * y.poly
    ring
  · intro r
    change (moQ x.1.fst.1 x.2 * y.poly).eval r.1 * q.snd r +
        ((moQ x.1.fst.1 x.2).eval r.1 * y.snd r + (x.1.snd r / (r.1 - 1)) * y.poly.eval r.1) *
          q.poly.eval r.1 =
      (moQ x.1.fst.1 x.2 * q.poly).eval r.1 * y.snd r +
        ((moQ x.1.fst.1 x.2).eval r.1 * q.snd r + (x.1.snd r / (r.1 - 1)) * q.poly.eval r.1) *
          y.poly.eval r.1
    rw [hq r, Polynomial.eval_mul, Polynomial.eval_mul]
    ring

private lemma mo_dual_basis (x : moI) :
    moPair x moQ1 • moP1 + moPair x moQ2 • moP2 = x := by
  apply Subtype.ext
  apply moR_ext
  · apply Subtype.ext
    change (moQ x.1.fst.1 x.2 * moH1) * (Polynomial.X ^ 2 - 1) +
        (moQ x.1.fst.1 x.2 * moH2) * (Polynomial.X ^ 3 - 1) = x.1.fst.1
    calc (moQ x.1.fst.1 x.2 * moH1) * (Polynomial.X ^ 2 - 1) +
          (moQ x.1.fst.1 x.2 * moH2) * (Polynomial.X ^ 3 - 1)
        = ((Polynomial.X - 1) * moQ x.1.fst.1 x.2) *
            ((Polynomial.X + 1) * moH1 + (Polynomial.X ^ 2 + Polynomial.X + 1) * moH2) := by ring
      _ = x.1.fst.1 * 1 := by rw [moQ_spec x.2, moH_id]
      _ = x.1.fst.1 := mul_one _
  · intro r
    have hne : r.1 - 1 ≠ 0 := sub_ne_zero.mpr r.2
    have hid : (r.1 + 1) * moH1.eval r.1 + (r.1 ^ 2 + r.1 + 1) * moH2.eval r.1 = 1 := by
      have h := congrArg (Polynomial.eval r.1) moH_id
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] using h
    change ((moQ x.1.fst.1 x.2 * moH1).eval r.1 * 0 +
          (Polynomial.X ^ 2 - 1 : Polynomial ℂ).eval r.1 *
            ((moQ x.1.fst.1 x.2).eval r.1 * 0 + (x.1.snd r / (r.1 - 1)) * moH1.eval r.1)) +
        ((moQ x.1.fst.1 x.2 * moH2).eval r.1 * 0 +
          (Polynomial.X ^ 3 - 1 : Polynomial ℂ).eval r.1 *
            ((moQ x.1.fst.1 x.2).eval r.1 * 0 + (x.1.snd r / (r.1 - 1)) * moH2.eval r.1)) =
      x.1.snd r
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      mul_zero, zero_add]
    calc (r.1 ^ 2 - 1) * (x.1.snd r / (r.1 - 1) * moH1.eval r.1) +
          (r.1 ^ 3 - 1) * (x.1.snd r / (r.1 - 1) * moH2.eval r.1)
        = x.1.snd r * ((r.1 - 1) / (r.1 - 1)) *
            ((r.1 + 1) * moH1.eval r.1 + (r.1 ^ 2 + r.1 + 1) * moH2.eval r.1) := by ring
      _ = x.1.snd r * 1 * 1 := by rw [div_self hne, hid]
      _ = x.1.snd r := by ring

private lemma moI_invertible : Module.Invertible MoR moI := by
  let moMul : moI ⊗[MoR] MoJ →ₗ[MoR] MoR := TensorProduct.lift moBilin
  let u : moI ⊗[MoR] MoJ := moP1 ⊗ₜ[MoR] moQ1 + moP2 ⊗ₜ[MoR] moQ2
  let moInv : MoR →ₗ[MoR] moI ⊗[MoR] MoJ :=
    { toFun := fun r => r • u
      map_add' := fun r s => add_smul r s u
      map_smul' := fun r s => mul_smul r s u }
  have hmul_u : moMul u = 1 := by
    dsimp only [moMul, u]
    rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    have hq1 : moQ moP1.1.fst.1 moP1.2 = Polynomial.X + 1 := moQ_unique _ (by change (Polynomial.X - 1) * (Polynomial.X + 1) = Polynomial.X ^ 2 - 1; ring)
    have hq2 : moQ moP2.1.fst.1 moP2.2 = Polynomial.X ^ 2 + Polynomial.X + 1 :=
      moQ_unique _ (by change (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) = Polynomial.X ^ 3 - 1; ring)
    apply moR_ext
    · apply Subtype.ext
      change moQ moP1.1.fst.1 moP1.2 * moH1 + moQ moP2.1.fst.1 moP2.2 * moH2 = 1
      rw [hq1, hq2]; exact moH_id
    · intro r
      change ((moQ moP1.1.fst.1 moP1.2).eval r.1 * 0 + (0 / (r.1 - 1)) * moH1.eval r.1) +
          ((moQ moP2.1.fst.1 moP2.2).eval r.1 * 0 + (0 / (r.1 - 1)) * moH2.eval r.1) = 0
      simp
  have hright : moMul.comp moInv = LinearMap.id := by
    apply LinearMap.ext; intro r
    change moMul (r • u) = r
    rw [map_smul, hmul_u, smul_eq_mul, mul_one]
  have hleft : moInv.comp moMul = LinearMap.id := by
    apply TensorProduct.ext'; intro x y
    change moPair x y • (moP1 ⊗ₜ[MoR] moQ1 + moP2 ⊗ₜ[MoR] moQ2) = x ⊗ₜ[MoR] y
    rw [smul_add, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul,
      mo_pair_smul_comm x y moQ1 (fun _ => rfl),
      mo_pair_smul_comm x y moQ2 (fun _ => rfl),
      TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      ← TensorProduct.add_tmul, mo_dual_basis x]
  exact Module.Invertible.left (LinearEquiv.ofLinearMap moMul moInv hright hleft)

end

theorem exists_isFractionRing_self_ideal_ne_top_invertible :
    ∃ (R : Type) (_ : CommRing R) (_ : IsFractionRing R R) (I : Ideal R),
      I ≠ ⊤ ∧ Module.Invertible R I :=
  ⟨MoR, inferInstance, moR_isFractionRing, moI, moI_ne_top, moI_invertible⟩

end OpenProofs.Mathoverflow507128
