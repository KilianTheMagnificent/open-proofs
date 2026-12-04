import OpenProofs.Lib.SquaresP1Chebyshev
import OpenProofs.Lib.SquaresP1Fourier
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

/-! Smooth-and-prime-square setup, lcm bounds, cube-reciprocal tail, and greedy pullback. -/

namespace OpenProofs.Lib.SquaresP1

open Finset Real

/-- `k` is positive and `N`-smooth (every prime factor is `≤ N`), computable via `primeFactors`. -/
def isSmooth (N k : ℕ) : Prop :=
  0 < k ∧ ∀ p ∈ k.primeFactors, p ≤ N

instance instDecidableIsSmooth (N k : ℕ) : Decidable (isSmooth N k) :=
  inferInstanceAs (Decidable (0 < k ∧ ∀ p ∈ k.primeFactors, p ≤ N))

lemma isSmooth_iff {N k : ℕ} :
    isSmooth N k ↔ 0 < k ∧ ∀ p, p.Prime → p ∣ k → p ≤ N := by
  unfold isSmooth
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun p hp hd => h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hk.ne'⟩)⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun p hp => h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1⟩

lemma isSmooth_one (N : ℕ) : isSmooth N 1 :=
  isSmooth_iff.mpr ⟨by omega, fun p hp hd => False.elim (hp.ne_one (Nat.dvd_one.mp hd))⟩

lemma isSmooth_mul {N a b : ℕ} (ha : isSmooth N a) (hb : isSmooth N b) :
    isSmooth N (a * b) := by
  rw [isSmooth_iff] at ha hb ⊢
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with h1 | h2
  · exact ha.2 p hp h1
  · exact hb.2 p hp h2

lemma isSmooth_sq {N k : ℕ} (hk : isSmooth N k) : isSmooth N (k ^ 2) := by
  simpa [sq] using isSmooth_mul hk hk

lemma isSmooth_of_le {N k : ℕ} (hk : 0 < k) (hle : k ≤ N) : isSmooth N k :=
  isSmooth_iff.mpr ⟨hk, fun _ _ hd => (Nat.le_of_dvd hk hd).trans hle⟩

lemma nat_le_four_pow (n : ℕ) : n ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    rw [pow_succ]
    omega

/-- Scale `M_i = N * 4^i`. -/
def blockScale (N i : ℕ) : ℕ := N * 4 ^ i

/-- Square scale `y_i = M_i^2 = N^2 * 16^i`. -/
def yScale (N i : ℕ) : ℕ := (blockScale N i) ^ 2

/-- Upper square-root bound `U = N * 4^N`. -/
def upperRoot (N : ℕ) : ℕ := N * 4 ^ N

/-- Upper square bound `z = U^2`. -/
def upperZ (N : ℕ) : ℕ := (upperRoot N) ^ 2

/-- `B`: `N`-smooth squares `k^2` with `1 ≤ k ≤ U`. -/
def BSet (N : ℕ) : Finset ℕ :=
  ((Icc 1 (upperRoot N)).filter (isSmooth N)).image (fun x : ℕ => x ^ 2)

/-- `Q_i`: squares of primes in `(M_i, 4 M_i]`. -/
def QBlock (N i : ℕ) : Finset ℕ :=
  (primesIoc (blockScale N i) (4 * blockScale N i)).image (fun x : ℕ => x ^ 2)

/-- `Q_{≤ i}`: squares of primes in `(N, 4 M_i]`. -/
def QPrefix (N i : ℕ) : Finset ℕ :=
  (primesIoc N (4 * blockScale N i)).image (fun x : ℕ => x ^ 2)

/-- Full set `Q`: squares of primes in `(N, U]`. -/
def QSet (N : ℕ) : Finset ℕ :=
  (primesIoc N (upperRoot N)).image (fun x : ℕ => x ^ 2)

/-- Divisors of `∏_{q ∈ Q} q` (products of subsets of `Q`). -/
def DivQ (N : ℕ) : Finset ℕ :=
  (QSet N).powerset.image (fun A => ∏ q ∈ A, q)

/-- Product set `B · Div(Q)`. -/
def BDSet (N : ℕ) : Finset ℕ :=
  (BSet N ×ˢ DivQ N).image (fun p => p.1 * p.2)

/-- `Z = (B · Div(Q)) \ {1}`. -/
def ZSet (N : ℕ) : Finset ℕ :=
  (BDSet N).erase 1

/-- Small smooth squares `E \ {1} = {k^2 : 1 < k < N^2, k is N-smooth}`. -/
def ESmall (N : ℕ) : Finset ℕ :=
  ((Ioo 1 (N ^ 2)).filter (isSmooth N)).image (fun x : ℕ => x ^ 2)

/-- `D = Z \ ESmall`. -/
def DSet (N : ℕ) : Finset ℕ :=
  ZSet N \ ESmall N

/-- Least common multiple of `B`. -/
def mB (N : ℕ) : ℕ :=
  (BSet N).lcm id

/-- Prefix product `R_i = ∏_{q ∈ Q_{≤ i}} q`. -/
def RPrefix (N i : ℕ) : ℕ :=
  ∏ q ∈ QPrefix N i, q

/-- Full product `R = ∏_{q ∈ Q} q`. -/
def RFull (N : ℕ) : ℕ :=
  ∏ q ∈ QSet N, q

/-- Common multiple `m = mB * R`. -/
def mVal (N : ℕ) : ℕ :=
  mB N * RFull N

lemma four_mul_blockScale_last {N : ℕ} (hN : 1 ≤ N) :
    4 * blockScale N (N - 1) = upperRoot N := by
  unfold blockScale upperRoot
  have h1 : 4 * (N * 4 ^ (N - 1)) = N * (4 ^ (N - 1) * 4) := by ring
  rw [h1, ← pow_succ, Nat.sub_add_cancel hN]

lemma QSet_eq_QPrefix_last {N : ℕ} (hN : 1 ≤ N) : QSet N = QPrefix N (N - 1) := by
  unfold QSet QPrefix
  rw [four_mul_blockScale_last hN]

lemma RFull_eq_RPrefix_last {N : ℕ} (hN : 1 ≤ N) : RFull N = RPrefix N (N - 1) := by
  unfold RFull RPrefix
  rw [QSet_eq_QPrefix_last hN]

lemma blockScale_ge (N i : ℕ) : N ≤ blockScale N i := by
  unfold blockScale
  exact Nat.le_mul_of_pos_right N (by positivity)

lemma QBlock_subset_QPrefix (N i : ℕ) : QBlock N i ⊆ QPrefix N i := by
  unfold QBlock QPrefix
  apply Finset.image_subset_image
  intro p hp
  simp only [primesIoc, mem_filter, mem_Ioc] at hp ⊢
  exact ⟨⟨(blockScale_ge N i).trans_lt hp.1.1, hp.1.2⟩, hp.2⟩

lemma QPrefix_subset_QSet {N i : ℕ} (hi : i < N) : QPrefix N i ⊆ QSet N := by
  unfold QPrefix QSet
  apply Finset.image_subset_image
  intro p hp
  simp only [primesIoc, mem_filter, mem_Ioc] at hp ⊢
  have hle : 4 * blockScale N i ≤ upperRoot N := by
    unfold blockScale upperRoot
    have hpow : 4 ^ (i + 1) ≤ 4 ^ N := Nat.pow_le_pow_right (by omega) hi
    calc
      4 * (N * 4 ^ i) = N * 4 ^ (i + 1) := by rw [pow_succ]; ring
      _ ≤ N * 4 ^ N := Nat.mul_le_mul_left N hpow
  exact ⟨⟨hp.1.1, hp.1.2.trans hle⟩, hp.2⟩

lemma mem_QSet_iff {N q : ℕ} :
    q ∈ QSet N ↔ ∃ p, p.Prime ∧ N < p ∧ p ≤ upperRoot N ∧ q = p ^ 2 := by
  unfold QSet primesIoc
  simp only [mem_image, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨p, ⟨⟨h1, h2⟩, hp⟩, rfl⟩
    exact ⟨p, hp, h1, h2, rfl⟩
  · rintro ⟨p, hp, h1, h2, rfl⟩
    exact ⟨p, ⟨⟨h1, h2⟩, hp⟩, rfl⟩

lemma mem_QBlock_iff {N i q : ℕ} :
    q ∈ QBlock N i ↔ ∃ p, p.Prime ∧ blockScale N i < p ∧ p ≤ 4 * blockScale N i ∧ q = p ^ 2 := by
  unfold QBlock primesIoc
  simp only [mem_image, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨p, ⟨⟨h1, h2⟩, hp⟩, rfl⟩
    exact ⟨p, hp, h1, h2, rfl⟩
  · rintro ⟨p, hp, h1, h2, rfl⟩
    exact ⟨p, ⟨⟨h1, h2⟩, hp⟩, rfl⟩

lemma mem_QPrefix_iff {N i q : ℕ} :
    q ∈ QPrefix N i ↔ ∃ p, p.Prime ∧ N < p ∧ p ≤ 4 * blockScale N i ∧ q = p ^ 2 := by
  unfold QPrefix primesIoc
  simp only [mem_image, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨p, ⟨⟨h1, h2⟩, hp⟩, rfl⟩
    exact ⟨p, hp, h1, h2, rfl⟩
  · rintro ⟨p, hp, h1, h2, rfl⟩
    exact ⟨p, ⟨⟨h1, h2⟩, hp⟩, rfl⟩

lemma card_QBlock (N i : ℕ) :
    (QBlock N i).card = (primesIoc (blockScale N i) (4 * blockScale N i)).card := by
  unfold QBlock
  rw [Finset.card_image_of_injective _ (Nat.pow_left_injective (by norm_num))]

lemma QSet_pairwise_coprime (N : ℕ) :
    ∀ q₁ ∈ QSet N, ∀ q₂ ∈ QSet N, q₁ ≠ q₂ → Nat.Coprime q₁ q₂ := by
  intro q₁ h1 q₂ h2 hne
  obtain ⟨p₁, hp₁, _, _, rfl⟩ := mem_QSet_iff.mp h1
  obtain ⟨p₂, hp₂, _, _, rfl⟩ := mem_QSet_iff.mp h2
  have hpne : p₁ ≠ p₂ := fun h => hne (by rw [h])
  exact ((Nat.coprime_primes hp₁ hp₂).mpr hpne).pow 2 2

lemma QSet_pos {N q : ℕ} (hq : q ∈ QSet N) : 0 < q := by
  obtain ⟨p, hp, _, _, rfl⟩ := mem_QSet_iff.mp hq
  exact pow_pos hp.pos 2

lemma prod_QSet_inj (N : ℕ) :
    Set.InjOn (fun A : Finset ℕ => ∏ q ∈ A, q) (QSet N).powerset := by
  intro A hA B hB heq
  dsimp only at heq
  have hAsub : A ⊆ QSet N := mem_powerset.mp hA
  have hBsub : B ⊆ QSet N := mem_powerset.mp hB
  ext q
  constructor
  · intro hq
    obtain ⟨p, hp, _, _, rfl⟩ := mem_QSet_iff.mp (hAsub hq)
    have hdvd1 : p ∣ ∏ x ∈ A, x := dvd_trans (dvd_pow_self p (by norm_num)) (Finset.dvd_prod_of_mem _ hq)
    rw [heq] at hdvd1
    obtain ⟨q', hq'B, hpq'⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hdvd1
    obtain ⟨p', hp', _, _, rfl⟩ := mem_QSet_iff.mp (hBsub hq'B)
    have hpp' : p ∣ p' := hp.dvd_of_dvd_pow hpq'
    have hpeq : p = p' := (Nat.prime_dvd_prime_iff_eq hp hp').mp hpp'
    simpa [hpeq] using hq'B
  · intro hq
    obtain ⟨p, hp, _, _, rfl⟩ := mem_QSet_iff.mp (hBsub hq)
    have hdvd1 : p ∣ ∏ x ∈ B, x := dvd_trans (dvd_pow_self p (by norm_num)) (Finset.dvd_prod_of_mem _ hq)
    rw [← heq] at hdvd1
    obtain ⟨q', hq'A, hpq'⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hdvd1
    obtain ⟨p', hp', _, _, rfl⟩ := mem_QSet_iff.mp (hAsub hq'A)
    have hpp' : p ∣ p' := hp.dvd_of_dvd_pow hpq'
    have hpeq : p = p' := (Nat.prime_dvd_prime_iff_eq hp hp').mp hpp'
    simpa [hpeq] using hq'A

lemma mem_BSet_smooth {N b : ℕ} (hb : b ∈ BSet N) : isSmooth N b := by
  unfold BSet at hb
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
  exact isSmooth_sq (mem_filter.mp hk).2

lemma mem_BSet_le {N b : ℕ} (hb : b ∈ BSet N) : b ≤ upperZ N := by
  unfold BSet at hb
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
  have hkle : k ≤ upperRoot N := (mem_Icc.mp (mem_filter.mp hk).1).2
  unfold upperZ
  exact Nat.pow_le_pow_left hkle 2

lemma mem_DivQ_rough {N r : ℕ} (hr : r ∈ DivQ N) :
    0 < r ∧ ∀ p, p.Prime → p ∣ r → N < p := by
  unfold DivQ at hr
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hr
  have hAsub : A ⊆ QSet N := mem_powerset.mp hA
  refine ⟨Finset.prod_pos (fun q hq => QSet_pos (hAsub hq)), fun p hp hd => ?_⟩
  obtain ⟨q, hqA, hpq⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hd
  obtain ⟨p', hp', hNp', _, rfl⟩ := mem_QSet_iff.mp (hAsub hqA)
  have hpeq : p = p' := (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hpq)
  omega

lemma coprime_of_smooth_rough {N b r : ℕ} (hb : isSmooth N b)
    (hr : ∀ p, p.Prime → p ∣ r → N < p) : Nat.Coprime b r := by
  rw [isSmooth_iff] at hb
  refine Nat.coprime_of_dvd fun p hp hpb hpr => ?_
  have h1 := hb.2 p hp hpb
  have h2 := hr p hp hpr
  omega

lemma BSet_DivQ_coprime {N b r : ℕ} (hb : b ∈ BSet N) (hr : r ∈ DivQ N) :
    Nat.Coprime b r :=
  coprime_of_smooth_rough (mem_BSet_smooth hb) (mem_DivQ_rough hr).2

lemma mul_BSet_DivQ_inj (N : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((BSet N ×ˢ DivQ N : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨b₁, r₁⟩ h1 ⟨b₂, r₂⟩ h2 heq
  rw [Finset.mem_coe, Finset.mem_product] at h1 h2
  dsimp at heq
  have hc12 : Nat.Coprime b₁ r₂ := BSet_DivQ_coprime h1.1 h2.2
  have hc21 : Nat.Coprime b₂ r₁ := BSet_DivQ_coprime h2.1 h1.2
  have hd1 : b₁ ∣ b₂ := hc12.dvd_of_dvd_mul_right ⟨r₁, by linarith⟩
  have hd2 : b₂ ∣ b₁ := hc21.dvd_of_dvd_mul_right ⟨r₂, by linarith⟩
  have hb : b₁ = b₂ := Nat.dvd_antisymm hd1 hd2
  have hbpos : 0 < b₁ := (mem_BSet_smooth h1.1).1
  have hr : r₁ = r₂ := Nat.eq_of_mul_eq_mul_left hbpos (by rwa [← hb] at heq)
  exact Prod.ext hb hr

lemma one_mem_BSet {N : ℕ} (hN : 1 ≤ N) : 1 ∈ BSet N := by
  unfold BSet
  refine mem_image.mpr ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, ?_⟩, isSmooth_one N⟩, by norm_num⟩
  unfold upperRoot
  have h1 : 1 ≤ 4 ^ N := Nat.one_le_pow N 4 (by omega)
  nlinarith

lemma one_mem_DivQ (N : ℕ) : 1 ∈ DivQ N := by
  unfold DivQ
  exact mem_image.mpr ⟨∅, mem_powerset.mpr (empty_subset _), by simp⟩

lemma four_mem_BSet {N : ℕ} (hN : 2 ≤ N) : 4 ∈ BSet N := by
  unfold BSet
  refine mem_image.mpr ⟨2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩,
    isSmooth_of_le (by omega) hN⟩, by norm_num⟩
  unfold upperRoot
  have h1 : 1 ≤ 4 ^ N := Nat.one_le_pow N 4 (by omega)
  nlinarith

lemma sq_mem_BSet_of_le {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) : r ^ 2 ∈ BSet N := by
  unfold BSet
  refine mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_Icc.mpr ⟨hr1, ?_⟩,
    isSmooth_of_le (by omega) hrN⟩, rfl⟩
  unfold upperRoot
  exact hrN.trans (Nat.le_mul_of_pos_right N (by positivity))

lemma sq_mem_ZSet_of_le {N r : ℕ} (hr2 : 2 ≤ r) (hrN : r ≤ N) : r ^ 2 ∈ ZSet N := by
  unfold ZSet BDSet
  refine mem_erase.mpr ⟨by nlinarith, mem_image.mpr ⟨(r ^ 2, 1),
    mem_product.mpr ⟨sq_mem_BSet_of_le (by omega) hrN, one_mem_DivQ N⟩, by ring⟩⟩

lemma isSquare_prod_QSet {N : ℕ} {A : Finset ℕ} (hA : A ⊆ QSet N) : IsSquare (∏ q ∈ A, q) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, by norm_num⟩
  | insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    obtain ⟨p, _, _, _, hqeq⟩ := mem_QSet_iff.mp (hA (mem_insert_self q s))
    obtain ⟨m, hm⟩ := ih ((subset_insert q s).trans hA)
    exact ⟨p * m, by rw [hqeq, hm]; ring⟩

lemma mem_ZSet_isSquare_ge_four {N d : ℕ} (hd : d ∈ ZSet N) : IsSquare d ∧ 4 ≤ d := by
  unfold ZSet BDSet at hd
  obtain ⟨hne1, hmem⟩ := mem_erase.mp hd
  obtain ⟨⟨b, r⟩, hbr, rfl⟩ := mem_image.mp hmem
  obtain ⟨hb, hr⟩ := mem_product.mp hbr
  have hsqb : IsSquare b := by
    unfold BSet at hb
    obtain ⟨k, _, rfl⟩ := mem_image.mp hb
    exact ⟨k, by ring⟩
  have hsqr : IsSquare r := by
    unfold DivQ at hr
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hr
    exact isSquare_prod_QSet (mem_powerset.mp hA)
  obtain ⟨kb, hkb⟩ := hsqb
  obtain ⟨kr, hkr⟩ := hsqr
  have hsq : IsSquare (b * r) := ⟨kb * kr, by rw [hkb, hkr]; ring⟩
  have hpos : 0 < b * r := Nat.mul_pos (mem_BSet_smooth hb).1 (mem_DivQ_rough hr).1
  have hge4 : 4 ≤ b * r := by
    have hne0 : kb * kr ≠ 0 := by
      intro h0
      rw [hkb, hkr] at hpos
      have : kb * kb * (kr * kr) = (kb * kr) * (kb * kr) := by ring
      rw [this, h0] at hpos
      omega
    have hne1' : kb * kr ≠ 1 := by
      intro h1
      apply hne1
      rw [hkb, hkr]
      have : kb * kb * (kr * kr) = (kb * kr) * (kb * kr) := by ring
      rw [this, h1]
    have hge2 : 2 ≤ kb * kr := by omega
    rw [hkb, hkr]
    have : kb * kb * (kr * kr) = (kb * kr) * (kb * kr) := by ring
    rw [this]
    nlinarith
  exact ⟨hsq, hge4⟩

lemma mem_ESmall_smooth {N d : ℕ} (hd : d ∈ ESmall N) : isSmooth N d := by
  unfold ESmall at hd
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
  exact isSmooth_sq (mem_filter.mp hk).2

lemma mem_DSet_of_mem_BSet_nonempty {N b : ℕ} (hb : b ∈ BSet N)
    {A : Finset ℕ} (hA : A ⊆ QSet N) (hne : A.Nonempty) :
    b * (∏ q ∈ A, q) ∈ DSet N := by
  have hr : ∏ q ∈ A, q ∈ DivQ N := mem_image.mpr ⟨A, mem_powerset.mpr hA, rfl⟩
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨p₀, hp₀, hNp₀, _, hq₀eq⟩ := mem_QSet_iff.mp (hA hq₀)
  have hp₀_dvd : p₀ ∣ b * ∏ q ∈ A, q := by
    have h1 : p₀ ∣ q₀ := by rw [hq₀eq]; exact dvd_pow_self p₀ (by norm_num)
    exact dvd_mul_of_dvd_right (dvd_trans h1 (Finset.dvd_prod_of_mem _ hq₀)) b
  have hnot_smooth : ¬ isSmooth N (b * ∏ q ∈ A, q) := by
    intro hs
    have := (isSmooth_iff.mp hs).2 p₀ hp₀ hp₀_dvd
    omega
  have hne1 : b * ∏ q ∈ A, q ≠ 1 := fun h1 => hnot_smooth (h1 ▸ isSmooth_one N)
  have hnotE : b * ∏ q ∈ A, q ∉ ESmall N := fun hE => hnot_smooth (mem_ESmall_smooth hE)
  unfold DSet ZSet BDSet
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne1, mem_image.mpr ⟨(b, ∏ q ∈ A, q),
    mem_product.mpr ⟨hb, hr⟩, rfl⟩⟩, hnotE⟩

lemma mem_DSet_of_nonempty {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ} (hA : A ⊆ QSet N)
    (hne : A.Nonempty) : ∏ q ∈ A, q ∈ DSet N := by
  simpa using mem_DSet_of_mem_BSet_nonempty (one_mem_BSet hN) hA hne

lemma ESmall_subset_ZSet {N : ℕ} (_hN : 4 ≤ N) : ESmall N ⊆ ZSet N := by
  intro d hd
  unfold ESmall at hd
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
  obtain ⟨hkIoo, hks⟩ := mem_filter.mp hk
  obtain ⟨hk1, hkN2⟩ := mem_Ioo.mp hkIoo
  have hN2_le_U : N ^ 2 ≤ upperRoot N := by
    unfold upperRoot
    have hpow : N ≤ 4 ^ N := nat_le_four_pow N
    nlinarith
  have hkB : k ^ 2 ∈ BSet N := by
    unfold BSet
    exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hkN2.le.trans hN2_le_U⟩, hks⟩, rfl⟩
  unfold ZSet BDSet
  exact mem_erase.mpr ⟨by nlinarith, mem_image.mpr ⟨(k ^ 2, 1),
    mem_product.mpr ⟨hkB, one_mem_DivQ N⟩, by ring⟩⟩

lemma sq_le_of_mem_DSet {N d : ℕ} (hd : d ∈ DSet N) : N ^ 2 ≤ d := by
  unfold DSet ZSet BDSet at hd
  obtain ⟨hZ, hnotE⟩ := mem_sdiff.mp hd
  obtain ⟨hne1, hBD⟩ := mem_erase.mp hZ
  obtain ⟨⟨b, r⟩, hbr, rfl⟩ := mem_image.mp hBD
  obtain ⟨hb, hr⟩ := mem_product.mp hbr
  by_cases hr1 : r = 1
  · subst hr1
    rw [mul_one] at hne1 hnotE ⊢
    unfold BSet at hb
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
    obtain ⟨hkIcc, hks⟩ := mem_filter.mp hk
    have hk1 : 1 < k := by
      have hkge : 1 ≤ k := (mem_Icc.mp hkIcc).1
      by_contra hle
      have hk1' : k = 1 := by omega
      subst hk1'
      exact hne1 (by norm_num)
    by_contra hlt
    push Not at hlt
    have hklt : k < N ^ 2 := by
      by_contra hge
      push Not at hge
      have h1 : N ^ 2 ≤ k := by omega
      have h2 : N ^ 2 ≤ k ^ 2 := by nlinarith
      omega
    apply hnotE
    unfold ESmall
    exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Ioo.mpr ⟨hk1, hklt⟩, hks⟩, rfl⟩
  · unfold DivQ at hr
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hr
    have hAne : A.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      exact hr1 (by simp)
    obtain ⟨q, hqA⟩ := hAne
    obtain ⟨p, _, hNp, _, rfl⟩ := mem_QSet_iff.mp (mem_powerset.mp hA hqA)
    have hq_dvd : p ^ 2 ∣ ∏ x ∈ A, x := Finset.dvd_prod_of_mem _ hqA
    have hprod_pos : 0 < ∏ x ∈ A, x :=
      Finset.prod_pos (fun x hx => QSet_pos (mem_powerset.mp hA hx))
    have hple : p ^ 2 ≤ ∏ x ∈ A, x := Nat.le_of_dvd hprod_pos hq_dvd
    have hbpos : 1 ≤ b := (mem_BSet_smooth hb).1
    have hNsq : N ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hNp.le 2
    nlinarith

lemma dvd_mVal_of_mem_ZSet {N d : ℕ} (hd : d ∈ ZSet N) : d ∣ mVal N := by
  unfold ZSet BDSet at hd
  obtain ⟨_, hBD⟩ := mem_erase.mp hd
  obtain ⟨⟨b, r⟩, hbr, rfl⟩ := mem_image.mp hBD
  obtain ⟨hb, hr⟩ := mem_product.mp hbr
  have hb_dvd : b ∣ mB N := Finset.dvd_lcm hb
  unfold DivQ at hr
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hr
  have hr_dvd : ∏ q ∈ A, q ∣ RFull N :=
    Finset.prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hA)
  exact mul_dvd_mul hb_dvd hr_dvd

lemma mB_ne_zero (N : ℕ) : mB N ≠ 0 := by
  unfold mB
  apply Finset.lcm_ne_zero_iff.mpr
  intro b hb
  exact (mem_BSet_smooth hb).1.ne'

lemma RFull_pos (N : ℕ) : 0 < RFull N :=
  Finset.prod_pos (fun _ hq => QSet_pos hq)

lemma mVal_even_pos {N : ℕ} (hN : 2 ≤ N) : ∃ k, 0 < k ∧ mVal N = 2 * k := by
  have h4 : 4 ∣ mB N := Finset.dvd_lcm (four_mem_BSet hN)
  have h2 : 2 ∣ mVal N := dvd_trans (by decide : 2 ∣ 4) (dvd_mul_of_dvd_left h4 _)
  obtain ⟨k, hk⟩ := h2
  have hmpos : 0 < mVal N := Nat.mul_pos (Nat.pos_of_ne_zero (mB_ne_zero N)) (RFull_pos N)
  refine ⟨k, by omega, hk⟩

/-- Key factorization property of `Finset.lcm`: `v_p(lcm s) ≤ e` if `∀ x ∈ s, v_p(x) ≤ e`. -/
lemma factorization_finset_lcm_le {s : Finset ℕ} (hs : ∀ x ∈ s, x ≠ 0) (p e : ℕ)
    (hbound : ∀ x ∈ s, x.factorization p ≤ e) :
    (s.lcm id).factorization p ≤ e := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.lcm_insert]
    have ha0 : a ≠ 0 := hs a (mem_insert_self a t)
    have ht0 : t.lcm id ≠ 0 :=
      Finset.lcm_ne_zero_iff.mpr (fun x hx => hs x (mem_insert_of_mem hx))
    have hfac := Nat.factorization_lcm ha0 ht0
    change (Nat.lcm a (t.lcm id)).factorization p ≤ e
    rw [hfac, Finsupp.sup_apply]
    exact max_le (hbound a (mem_insert_self a t))
      (ih (fun x hx => hs x (mem_insert_of_mem hx)) (fun x hx => hbound x (mem_insert_of_mem hx)))

lemma mB_le_pow {N : ℕ} (hN : 1 ≤ N) : mB N ≤ (upperZ N) ^ N := by
  have hm0 : mB N ≠ 0 := mB_ne_zero N
  have hprimes_sub : (mB N).primeFactors ⊆ Icc 1 N := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hp_prime, hpdvd, _⟩ := hp
    have hfac_ge1 : 1 ≤ (mB N).factorization p :=
      (hp_prime.dvd_iff_one_le_factorization hm0).mp hpdvd
    by_contra hnot
    have hgt : N < p := by
      simp only [mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · exact False.elim (by have := hp_prime.one_lt; omega)
      · exact h2
    have hzero : (mB N).factorization p ≤ 0 := by
      apply factorization_finset_lcm_le (fun b hb => (mem_BSet_smooth hb).1.ne')
      intro b hb
      by_contra hpos
      have h1 : 1 ≤ b.factorization p := by omega
      have hpd : p ∣ b := (hp_prime.dvd_iff_one_le_factorization (mem_BSet_smooth hb).1.ne').mpr h1
      have hle := (isSmooth_iff.mp (mem_BSet_smooth hb)).2 p hp_prime hpd
      omega
    omega
  have hpow_le : ∀ p ∈ (mB N).primeFactors, p ^ (mB N).factorization p ≤ upperZ N := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hfac_le : (mB N).factorization p ≤ Nat.log p (upperZ N) := by
      apply factorization_finset_lcm_le (fun b hb => (mem_BSet_smooth hb).1.ne')
      intro b hb
      have hbpos : 0 < b := (mem_BSet_smooth hb).1
      have hble : b ≤ upperZ N := mem_BSet_le hb
      have hpd : p ^ b.factorization p ≤ b :=
        Nat.le_of_dvd hbpos (Nat.ordProj_dvd b p)
      exact Nat.le_log_of_pow_le hp_prime.one_lt (hpd.trans hble)
    have hUpos : upperZ N ≠ 0 := by
      unfold upperZ upperRoot
      positivity
    exact (Nat.pow_le_pow_right hp_prime.pos hfac_le).trans (Nat.pow_log_le_self p hUpos)
  calc
    mB N = ∏ p ∈ (mB N).primeFactors, p ^ (mB N).factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    _ ≤ ∏ _p ∈ (mB N).primeFactors, upperZ N := Finset.prod_le_prod' hpow_le
    _ = (upperZ N) ^ (mB N).primeFactors.card := by simp
    _ ≤ (upperZ N) ^ N := by
      have hcard : (mB N).primeFactors.card ≤ N := by
        have := Finset.card_le_card hprimes_sub
        simpa using this
      have hZpos : 0 < upperZ N := by
        unfold upperZ upperRoot
        positivity
      exact Nat.pow_le_pow_right hZpos hcard

lemma mB_le_exp {N : ℕ} (hN : 4 ≤ N) : (mB N : ℝ) ≤ Real.exp (4 * (N : ℝ) ^ 2) := by
  have h1 : (mB N : ℝ) ≤ ((upperZ N : ℝ)) ^ N := by exact_mod_cast mB_le_pow (by omega)
  have hZpos : (0 : ℝ) < upperZ N := by
    unfold upperZ upperRoot
    positivity
  have hlogZ : Real.log (upperZ N : ℝ) ≤ 4 * (N : ℝ) := by
    unfold upperZ upperRoot
    have hcast : ((N * 4 ^ N) ^ 2 : ℕ) = N ^ 2 * 4 ^ (2 * N) := by ring
    rw [hcast]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) / 2 := by
      have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
      have hstep := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N : ℝ) / 4 by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at hstep
      have h4 := log_four_le_three_halves
      linarith
    have hlog4 := log_four_le_three_halves
    have hNnn : (0 : ℝ) ≤ N := by positivity
    push_cast
    nlinarith
  have hpow_le : (upperZ N : ℝ) ^ N ≤ Real.exp (4 * (N : ℝ) ^ 2) := by
    rw [← Real.exp_log hZpos, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hNnn : (0 : ℝ) ≤ N := by positivity
    nlinarith
  exact h1.trans hpow_le

lemma RPrefix_eq_prod_primesIoc (N i : ℕ) :
    RPrefix N i = ∏ p ∈ primesIoc N (4 * blockScale N i), p ^ 2 := by
  unfold RPrefix QPrefix
  rw [Finset.prod_image]
  intro a _ b _ h
  exact Nat.pow_left_injective (by norm_num) h

lemma RPrefix_le_exp (N i : ℕ) :
    (RPrefix N i : ℝ) ≤ Real.exp (12 * (blockScale N i : ℝ)) := by
  rw [RPrefix_eq_prod_primesIoc]
  exact prod_sq_primesIoc_le_exp N (blockScale N i)

lemma exp_le_RPrefix {N i : ℕ} (hM : chebThreshold ≤ blockScale N i) :
    Real.exp (2 * (blockScale N i : ℝ)) ≤ (RPrefix N i : ℝ) := by
  rw [RPrefix_eq_prod_primesIoc]
  exact exp_le_prod_sq_primesIoc (blockScale_ge N i) hM

lemma nat_le_four_pow_pred {N : ℕ} (hN : 1 ≤ N) : N ≤ 4 ^ (N - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    omega

lemma mVal_le_exp {N : ℕ} (hN : 4 ≤ N) :
    (mVal N : ℝ) ≤ Real.exp (16 * (blockScale N (N - 1) : ℝ)) := by
  unfold mVal
  rw [RFull_eq_RPrefix_last (by omega)]
  push_cast
  have h1 := mB_le_exp hN
  have h2 := RPrefix_le_exp N (N - 1)
  have hmul : (mB N : ℝ) * (RPrefix N (N - 1) : ℝ) ≤
      Real.exp (4 * (N : ℝ) ^ 2) * Real.exp (12 * (blockScale N (N - 1) : ℝ)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [← Real.exp_add] at hmul
  refine hmul.trans (Real.exp_le_exp.mpr ?_)
  have hNle : N ^ 2 ≤ blockScale N (N - 1) := by
    unfold blockScale
    have := nat_le_four_pow_pred (by omega : 1 ≤ N)
    nlinarith
  have hNleR : (N : ℝ) ^ 2 ≤ (blockScale N (N - 1) : ℝ) := by exact_mod_cast hNle
  linarith

lemma card_DSet_ge {N : ℕ} (hN : 1 ≤ N) :
    2 ^ (QBlock N (N - 1)).card - 1 ≤ (DSet N).card := by
  let S := (QBlock N (N - 1)).powerset.erase ∅
  have hSsub : S.image (fun A => ∏ q ∈ A, q) ⊆ DSet N := by
    intro d hd
    obtain ⟨A, hAS, rfl⟩ := mem_image.mp hd
    obtain ⟨hne, hApow⟩ := mem_erase.mp hAS
    have hAsub : A ⊆ QSet N :=
      (mem_powerset.mp hApow).trans
        ((QBlock_subset_QPrefix N (N - 1)).trans (QPrefix_subset_QSet (by omega)))
    exact mem_DSet_of_nonempty hN hAsub (Finset.nonempty_iff_ne_empty.mpr hne)
  have hinj : Set.InjOn (fun A : Finset ℕ => ∏ q ∈ A, q) S := by
    apply (prod_QSet_inj N).mono
    intro A hAS
    rw [mem_coe] at hAS ⊢
    exact mem_powerset.mpr ((mem_powerset.mp (mem_erase.mp hAS).2).trans
      ((QBlock_subset_QPrefix N (N - 1)).trans (QPrefix_subset_QSet (by omega))))
  have hcard1 : S.card = 2 ^ (QBlock N (N - 1)).card - 1 := by
    rw [Finset.card_erase_of_mem (mem_powerset.mpr (empty_subset _)), Finset.card_powerset]
  rw [← hcard1, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hSsub

/-- Helper: `∑_{b ∈ BSet N} 1/b^3 ≤ 2`. -/
lemma sum_inv_cube_BSet_le (N : ℕ) :
    ∑ b ∈ BSet N, (1 : ℝ) / (b : ℝ) ^ 3 ≤ 2 := by
  unfold BSet
  rw [Finset.sum_image (fun a _ b _ h => Nat.pow_left_injective (by norm_num) h)]
  calc
    ∑ k ∈ (Icc 1 (upperRoot N)).filter (isSmooth N), (1 : ℝ) / ((k ^ 2 : ℕ) : ℝ) ^ 3
      ≤ ∑ k ∈ (Icc 1 (upperRoot N)).filter (isSmooth N), (1 : ℝ) / (k : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hk).1).1
        push_cast
        have hle : (k : ℝ) ^ 2 ≤ ((k : ℝ) ^ 2) ^ 3 := by nlinarith [sq_nonneg ((k : ℝ) ^ 2 - 1)]
        exact one_div_le_one_div_of_le (by positivity) hle
    _ ≤ ∑ k ∈ Icc 1 (upperRoot N), (1 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 2 := sum_inv_sq_Icc_one_le (upperRoot N)

lemma sum_inv_cube_DivQ_eq (N : ℕ) :
    ∑ r ∈ DivQ N, (1 : ℝ) / (r : ℝ) ^ 3 = ∏ q ∈ QSet N, (1 + (1 : ℝ) / (q : ℝ) ^ 3) := by
  unfold DivQ
  rw [Finset.sum_image (prod_QSet_inj N), Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro A _
  simp only [one_div]
  rw [Nat.cast_prod, ← Finset.prod_pow, Finset.prod_inv_distrib]

lemma sum_inv_cube_QSet_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ q ∈ QSet N, (1 : ℝ) / (q : ℝ) ^ 3 ≤ 1 / (N : ℝ) ^ 5 := by
  unfold QSet
  rw [Finset.sum_image (fun a _ b _ h => Nat.pow_left_injective (by norm_num) h)]
  have hpow6 : ∀ p : ℕ, (1 : ℝ) / ((p ^ 2 : ℕ) : ℝ) ^ 3 = (1 : ℝ) / (p : ℝ) ^ 6 := by
    intro p; push_cast; ring
  simp_rw [hpow6]
  calc
    ∑ p ∈ primesIoc N (upperRoot N), (1 : ℝ) / (p : ℝ) ^ 6
      ≤ ∑ p ∈ Ioc N (upperRoot N), (1 : ℝ) / (p : ℝ) ^ 6 :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 1 / (N : ℝ) ^ 5 := sum_inv_pow_six_Ioc_le N (upperRoot N) hN

/-- Helper: `∑_{r ∈ (DivQ N).erase 1} 1/r^3 ≤ 2 / N^5`. -/
lemma sum_inv_cube_DivQ_erase_le {N : ℕ} (hN : 4 ≤ N) :
    ∑ r ∈ (DivQ N).erase 1, (1 : ℝ) / (r : ℝ) ^ 3 ≤ 2 / (N : ℝ) ^ 5 := by
  have hsub1 : ∑ r ∈ (DivQ N).erase 1, (1 : ℝ) / (r : ℝ) ^ 3 =
      (∏ q ∈ QSet N, (1 + (1 : ℝ) / (q : ℝ) ^ 3)) - 1 := by
    have h := Finset.add_sum_erase (DivQ N) (fun r : ℕ => (1 : ℝ) / (r : ℝ) ^ 3) (one_mem_DivQ N)
    rw [sum_inv_cube_DivQ_eq N, Nat.cast_one, one_pow, div_one] at h
    linarith
  rw [hsub1]
  let S_Q : ℝ := ∑ q ∈ QSet N, (1 : ℝ) / (q : ℝ) ^ 3
  have hQsum : S_Q ≤ 1 / (N : ℝ) ^ 5 := sum_inv_cube_QSet_le (by omega)
  have hprod_le : ∏ q ∈ QSet N, (1 + (1 : ℝ) / (q : ℝ) ^ 3) ≤ Real.exp S_Q := by
    dsimp [S_Q]
    rw [Real.exp_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro q _
    linarith [Real.add_one_le_exp ((1 : ℝ) / (q : ℝ) ^ 3)]
  have hx0 : 0 ≤ S_Q := Finset.sum_nonneg (fun _ _ => by positivity)
  have hx1 : S_Q ≤ 1 := by
    refine hQsum.trans ?_
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 5 := by
      have : 1 ≤ N ^ 5 := Nat.one_le_pow 5 N (by omega)
      exact_mod_cast this
    exact div_le_one_of_le₀ hN1 (by positivity)
  have hexp_le : Real.exp S_Q - 1 ≤ 2 * S_Q := by
    have h := Real.abs_exp_sub_one_le (x := S_Q) (by rw [abs_of_nonneg hx0]; exact hx1)
    rw [abs_of_nonneg hx0] at h
    exact (le_abs_self _).trans h
  linarith [show 2 * ((1 : ℝ) / (N : ℝ) ^ 5) = 2 / (N : ℝ) ^ 5 by ring]

/-- Cube-reciprocal sum bound: `∑_{d ∈ D} 1 / d^3 ≤ 5 / N^5`. -/
lemma sum_inv_cube_DSet_le {N : ℕ} (hN : 4 ≤ N) :
    ∑ d ∈ DSet N, (1 : ℝ) / (d : ℝ) ^ 3 ≤ 5 / (N : ℝ) ^ 5 := by
  let B_big : Finset ℕ := ((Icc (N ^ 2) (upperRoot N)).filter (isSmooth N)).image (fun x : ℕ => x ^ 2)
  let D_part1 : Finset ℕ := B_big
  let D_part2 : Finset ℕ := (BSet N ×ˢ ((DivQ N).erase 1)).image (fun p => p.1 * p.2)
  have hDsub : DSet N ⊆ D_part1 ∪ D_part2 := by
    intro d hd
    unfold DSet ZSet BDSet at hd
    obtain ⟨hZ, hnotE⟩ := mem_sdiff.mp hd
    obtain ⟨hne1, hBD⟩ := mem_erase.mp hZ
    obtain ⟨⟨b, r⟩, hbr, rfl⟩ := mem_image.mp hBD
    obtain ⟨hb, hr⟩ := mem_product.mp hbr
    by_cases hr1 : r = 1
    · subst hr1
      rw [mul_one] at hne1 hnotE ⊢
      apply mem_union_left
      unfold BSet at hb
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
      obtain ⟨hkIcc, hks⟩ := mem_filter.mp hk
      obtain ⟨hk1, hkU⟩ := mem_Icc.mp hkIcc
      have hk_ge : N ^ 2 ≤ k := by
        by_contra hlt
        push Not at hlt
        have hkgt1 : 1 < k := by
          by_contra hle
          have : k = 1 := by omega
          subst this
          exact hne1 (by norm_num)
        exact hnotE (mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Ioo.mpr ⟨hkgt1, hlt⟩, hks⟩, rfl⟩)
      exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk_ge, hkU⟩, hks⟩, rfl⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨(b, r), mem_product.mpr ⟨hb, mem_erase.mpr ⟨hr1, hr⟩⟩, rfl⟩
  have hsum_le : ∑ d ∈ DSet N, (1 : ℝ) / (d : ℝ) ^ 3 ≤
      ∑ d ∈ D_part1, (1 : ℝ) / (d : ℝ) ^ 3 + ∑ d ∈ D_part2, (1 : ℝ) / (d : ℝ) ^ 3 := by
    calc
      ∑ d ∈ DSet N, (1 : ℝ) / (d : ℝ) ^ 3
        ≤ ∑ d ∈ D_part1 ∪ D_part2, (1 : ℝ) / (d : ℝ) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg hDsub (fun _ _ _ => by positivity)
      _ ≤ ∑ d ∈ D_part1, (1 : ℝ) / (d : ℝ) ^ 3 + ∑ d ∈ D_part2, (1 : ℝ) / (d : ℝ) ^ 3 := by
          have h1 := Finset.sum_union_inter (s₁ := D_part1) (s₂ := D_part2)
            (f := fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ 3)
          have h2 : 0 ≤ ∑ d ∈ D_part1 ∩ D_part2, (1 : ℝ) / (d : ℝ) ^ 3 :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          linarith
  have hN2ge16 : 16 ≤ N ^ 2 := by nlinarith
  have hN4le : 4 * N ≤ N ^ 2 := by nlinarith
  have hpart1 : ∑ d ∈ D_part1, (1 : ℝ) / (d : ℝ) ^ 3 ≤ 1 / (N : ℝ) ^ 5 := by
    dsimp [D_part1, B_big]
    rw [Finset.sum_image (fun a _ b _ h => Nat.pow_left_injective (by norm_num) h)]
    have hsub1 : (Icc (N ^ 2) (upperRoot N)).filter (isSmooth N) ⊆ Ioc (N ^ 2 - 1) (upperRoot N) := by
      intro k hk
      have hk' := mem_Icc.mp (mem_filter.mp hk).1
      exact mem_Ioc.mpr ⟨by omega, hk'.2⟩
    have hpow6 : ∀ k : ℕ, (1 : ℝ) / ((k ^ 2 : ℕ) : ℝ) ^ 3 = (1 : ℝ) / (k : ℝ) ^ 6 := by
      intro k; push_cast; ring
    simp_rw [hpow6]
    calc
      ∑ k ∈ (Icc (N ^ 2) (upperRoot N)).filter (isSmooth N), (1 : ℝ) / (k : ℝ) ^ 6
        ≤ ∑ k ∈ Ioc (N ^ 2 - 1) (upperRoot N), (1 : ℝ) / (k : ℝ) ^ 6 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)
      _ ≤ 1 / ((N ^ 2 - 1 : ℕ) : ℝ) ^ 5 :=
          sum_inv_pow_six_Ioc_le (N ^ 2 - 1) (upperRoot N) (by omega)
      _ ≤ 1 / (N : ℝ) ^ 5 := by
          have hle : N ≤ N ^ 2 - 1 := by omega
          have hleR : (N : ℝ) ≤ ((N ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hle
          have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hNpos.le hleR 5)
  have hpart2 : ∑ d ∈ D_part2, (1 : ℝ) / (d : ℝ) ^ 3 ≤ 4 / (N : ℝ) ^ 5 := by
    dsimp [D_part2]
    have hinj2 : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
        ((BSet N ×ˢ (DivQ N).erase 1 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
      (mul_BSet_DivQ_inj N).mono (by
        intro p hp
        rw [Finset.mem_coe, Finset.mem_product] at hp ⊢
        exact ⟨hp.1, (mem_erase.mp hp.2).2⟩)
    rw [Finset.sum_image hinj2, Finset.sum_product]
    have hfact : ∑ b ∈ BSet N, ∑ r ∈ (DivQ N).erase 1, (1 : ℝ) / ((b * r : ℕ) : ℝ) ^ 3 =
        (∑ b ∈ BSet N, (1 : ℝ) / (b : ℝ) ^ 3) *
          (∑ r ∈ (DivQ N).erase 1, (1 : ℝ) / (r : ℝ) ^ 3) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      push_cast
      ring
    rw [hfact]
    have hBbound := sum_inv_cube_BSet_le N
    have hRbound := sum_inv_cube_DivQ_erase_le hN
    have hRnn : 0 ≤ ∑ r ∈ (DivQ N).erase 1, (1 : ℝ) / (r : ℝ) ^ 3 :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    exact (mul_le_mul hBbound hRbound hRnn (by norm_num)).trans_eq (by ring)
  linarith [show (1 : ℝ) / (N : ℝ) ^ 5 + 4 / (N : ℝ) ^ 5 = 5 / (N : ℝ) ^ 5 by ring]

/-- Total reciprocal sum of `Z` is strictly less than `3 / 4`. -/
lemma recipSum_ZSet_lt (N : ℕ) : recipSum (ZSet N) < 3 / 4 := by
  unfold recipSum
  let M : ℕ := (ZSet N).sup Nat.sqrt
  have hsub : ZSet N ⊆ (Icc 2 M).image (fun x : ℕ => x ^ 2) := by
    intro d hd
    obtain ⟨⟨r, hr⟩, hge4⟩ := mem_ZSet_isSquare_ge_four hd
    have hsq : d = r ^ 2 := by rw [hr]; ring
    have hsqrt : Nat.sqrt d = r := by rw [hr]; exact Nat.sqrt_eq r
    have hr2 : 2 ≤ r := by nlinarith
    have hrM : r ≤ M := by
      rw [← hsqrt]
      exact Finset.le_sup (f := Nat.sqrt) hd
    exact mem_image.mpr ⟨r, mem_Icc.mpr ⟨hr2, hrM⟩, hsq.symm⟩
  calc
    ∑ d ∈ ZSet N, (1 : ℝ) / (d : ℝ)
      ≤ ∑ d ∈ (Icc 2 M).image (fun x : ℕ => x ^ 2), (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ r ∈ Icc 2 M, (1 : ℝ) / (r : ℝ) ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.pow_left_injective (by norm_num) h)]
        apply Finset.sum_congr rfl
        intro r _
        push_cast; rfl
    _ < 3 / 4 := sum_inv_sq_Icc_two_lt M

/-- Every positive integer splits as `smooth * rough`. -/
lemma exists_smooth_rough_split (N : ℕ) : ∀ j : ℕ, 0 < j →
    ∃ a b : ℕ, j = a * b ∧ isSmooth N a ∧ 0 < b ∧ ∀ p, p.Prime → p ∣ b → N < p := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hsm : isSmooth N j
    · exact ⟨j, 1, by ring, hsm, by omega, fun p hp hd => False.elim (hp.ne_one (Nat.dvd_one.mp hd))⟩
    · have hex : ∃ p, p.Prime ∧ p ∣ j ∧ N < p := by
        rw [isSmooth_iff] at hsm
        push Not at hsm
        obtain ⟨p, hp, hpd, hgt⟩ := hsm hj
        exact ⟨p, hp, hpd, hgt⟩
      obtain ⟨p, hp, hpd, hNp⟩ := hex
      obtain ⟨k, hk⟩ := hpd
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        omega
      have hklt : k < j := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨a, b, hab, hsa, hbpos, hbr⟩ := ih k hklt hkpos
      refine ⟨a, p * b, by rw [hk, hab]; ring, hsa, Nat.mul_pos hp.pos hbpos, fun q hq hqd => ?_⟩
      rcases hq.dvd_mul.mp hqd with hqp | hqb
      · have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        omega
      · exact hbr q hq hqb

/-- If `2 ≤ j ≤ upperRoot N` and no prime `p > N` has `p^2 ∣ j`, then `j^2 ∈ ZSet N`. -/
lemma sq_mem_ZSet_of_no_large_prime_sq {N j : ℕ} (hj2 : 2 ≤ j) (hjU : j ≤ upperRoot N)
    (hno : ∀ p, p.Prime → N < p → ¬ p ^ 2 ∣ j) : j ^ 2 ∈ ZSet N := by
  obtain ⟨a, b, hab, hsa, hbpos, hbr⟩ := exists_smooth_rough_split N j (by omega)
  have haU : a ≤ upperRoot N := (Nat.le_mul_of_pos_right a hbpos).trans (hab ▸ hjU)
  have haB : a ^ 2 ∈ BSet N := by
    unfold BSet
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨hsa.1, haU⟩, hsa⟩, rfl⟩
  have hb_sf : b = ∏ p ∈ b.primeFactors, p := by
    have hfac := (Nat.prod_factorization_pow_eq_self hbpos.ne').symm
    conv_lhs => rw [hfac]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpd : p ∣ b := (Nat.mem_primeFactors.mp hp).2.1
    have hNp : N < p := hbr p hp_prime hpd
    have h1 : 1 ≤ b.factorization p :=
      (hp_prime.dvd_iff_one_le_factorization hbpos.ne').mp hpd
    have hle1 : b.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ b.factorization p := by omega
      have hp2b : p ^ 2 ∣ b := (hp_prime.pow_dvd_iff_le_factorization hbpos.ne').mpr h2
      have hp2j : p ^ 2 ∣ j := hab ▸ dvd_mul_of_dvd_right hp2b a
      exact hno p hp_prime hNp hp2j
    have heq1 : b.factorization p = 1 := by omega
    dsimp only
    rw [heq1, pow_one]
  have hb2_divQ : b ^ 2 ∈ DivQ N := by
    unfold DivQ
    refine mem_image.mpr ⟨b.primeFactors.image (fun x : ℕ => x ^ 2), mem_powerset.mpr ?_, ?_⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hpd : p ∣ b := (Nat.mem_primeFactors.mp hp).2.1
      have hpj : p ∣ j := hab ▸ dvd_mul_of_dvd_right hpd a
      exact mem_QSet_iff.mpr ⟨p, hp_prime, hbr p hp_prime hpd,
        (Nat.le_of_dvd (by omega) hpj).trans hjU, rfl⟩
    · rw [Finset.prod_image (fun x _ y _ h => Nat.pow_left_injective (by norm_num) h),
        Finset.prod_pow, ← hb_sf]
  unfold ZSet BDSet
  refine mem_erase.mpr ⟨by nlinarith, mem_image.mpr ⟨(a ^ 2, b ^ 2),
    mem_product.mpr ⟨haB, hb2_divQ⟩, ?_⟩⟩
  rw [hab]
  ring

/-- Helper: sum over an image is bounded above by the sum over the domain for nonnegative terms. -/
lemma sum_image_le_sum_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ y ∈ s.image g, f y ≤ ∑ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.image_insert, Finset.sum_insert hat]
    by_cases hmem : g a ∈ t.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

/-- Lower bound on the remaining weight of `Z` after removing smooth squares `≤ d^2` (for `2 ≤ d < N^2`). -/
lemma recipSum_ZSet_sdiff_small_ge {N d : ℕ} (hN : 300 ≤ N) (hd2 : 2 ≤ d) (hdN2 : d < N ^ 2) :
    (132 / 100 : ℝ) / (d : ℝ) ^ 2 ≤
      recipSum (ZSet N \ ((Ioc 1 d).filter (isSmooth N)).image (fun x : ℕ => x ^ 2)) := by
  let U : ℕ := upperRoot N
  let hasBadPrime : ℕ → Prop := fun j => ∃ p ∈ j.primeFactors, N < p ∧ p ^ 2 ∣ j
  let Bad : Finset ℕ := (Ioc 1 U).filter hasBadPrime
  let Good : Finset ℕ := (Ioc d U).filter (fun j => j ∉ Bad)
  have hdU : d ≤ U := by
    have hN2U : N ^ 2 ≤ U := by
      unfold U upperRoot
      have h4 : N ≤ 4 ^ N := nat_le_four_pow N
      nlinarith
    omega
  have hGood_sub : Good.image (fun x : ℕ => x ^ 2) ⊆
      ZSet N \ ((Ioc 1 d).filter (isSmooth N)).image (fun x : ℕ => x ^ 2) := by
    intro x hx
    obtain ⟨j, hjG, rfl⟩ := mem_image.mp hx
    obtain ⟨hjIoc, hjnotBad⟩ := mem_filter.mp hjG
    obtain ⟨hdj, hjU⟩ := mem_Ioc.mp hjIoc
    have hno : ∀ p, p.Prime → N < p → ¬ p ^ 2 ∣ j := by
      intro p hp hNp hp2
      apply hjnotBad
      have hpd : p ∣ j := dvd_trans (dvd_pow_self p (by norm_num)) hp2
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hjU⟩,
        ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩, hNp, hp2⟩⟩
    refine mem_sdiff.mpr ⟨sq_mem_ZSet_of_no_large_prime_sq (by omega) hjU hno, ?_⟩
    intro hmem
    obtain ⟨k, hk, hkj⟩ := mem_image.mp hmem
    have hkeq : k = j := Nat.pow_left_injective (by norm_num) hkj
    have hkd : k ≤ d := (mem_Ioc.mp (mem_filter.mp hk).1).2
    omega
  have hBad_sum : ∑ j ∈ Bad, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 / (N : ℝ) ^ 3 := by
    let P_pairs : Finset (ℕ × ℕ) := Ioc N U ×ˢ Icc 1 U
    let gpair : ℕ × ℕ → ℕ := fun pm => pm.2 * pm.1 ^ 2
    have hBad_sub : Bad ⊆ P_pairs.image gpair := by
      intro j hj
      obtain ⟨hjIoc, ⟨p, hpF, hNp, hp2⟩⟩ := mem_filter.mp hj
      have hp : p.Prime := (Nat.mem_primeFactors.mp hpF).1
      obtain ⟨hj1, hjU⟩ := mem_Ioc.mp hjIoc
      obtain ⟨m, hm⟩ := hp2
      have hpU : p ≤ U := (Nat.le_of_dvd (by omega) (dvd_trans (dvd_pow_self p (by norm_num)) ⟨m, hm⟩)).trans hjU
      have hmpos : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this
        omega
      have hmU : m ≤ U := by
        have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
        have : m ≤ p ^ 2 * m := Nat.le_mul_of_pos_left m hp2_pos
        omega
      exact mem_image.mpr ⟨(p, m), mem_product.mpr ⟨mem_Ioc.mpr ⟨hNp, hpU⟩, mem_Icc.mpr ⟨hmpos, hmU⟩⟩,
        by dsimp [gpair]; rw [hm]; ring⟩
    calc
      ∑ j ∈ Bad, (1 : ℝ) / (j : ℝ) ^ 2
        ≤ ∑ j ∈ P_pairs.image gpair, (1 : ℝ) / (j : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hBad_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ pm ∈ P_pairs, (1 : ℝ) / (gpair pm : ℝ) ^ 2 :=
          sum_image_le_sum_of_nonneg P_pairs gpair (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) (fun _ => by positivity)
      _ = (∑ p ∈ Ioc N U, (1 : ℝ) / (p : ℝ) ^ 4) * (∑ m ∈ Icc 1 U, (1 : ℝ) / (m : ℝ) ^ 2) := by
          dsimp [P_pairs, gpair]
          rw [Finset.sum_product, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          push_cast
          ring
      _ ≤ (1 / (N : ℝ) ^ 3) * 2 := by
          apply mul_le_mul (sum_inv_pow_four_Ioc_le N U (by omega)) (sum_inv_sq_Icc_one_le U)
            (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = 2 / (N : ℝ) ^ 3 := by ring
  have hGood_sum : (1 : ℝ) / ((d : ℝ) + 1) - 1 / ((U : ℝ) + 1) - 2 / (N : ℝ) ^ 3 ≤
      ∑ j ∈ Good, (1 : ℝ) / (j : ℝ) ^ 2 := by
    have hsplit : ∑ j ∈ Ioc d U, (1 : ℝ) / (j : ℝ) ^ 2 =
        ∑ j ∈ Good, (1 : ℝ) / (j : ℝ) ^ 2 +
          ∑ j ∈ (Ioc d U).filter (fun j => ¬ j ∉ Bad), (1 : ℝ) / (j : ℝ) ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not (Ioc d U) (fun j => j ∉ Bad)
        (fun j => (1 : ℝ) / (j : ℝ) ^ 2)).symm
    have hBad_part : ∑ j ∈ (Ioc d U).filter (fun j => ¬ j ∉ Bad), (1 : ℝ) / (j : ℝ) ^ 2 ≤
        ∑ j ∈ Bad, (1 : ℝ) / (j : ℝ) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        have := (mem_filter.mp hj).2
        tauto
      · intro _ _ _; positivity
    have hIoc := sum_inv_sq_Ioc_ge d U hdU
    linarith
  have hsum_Z : ∑ j ∈ Good, (1 : ℝ) / (j : ℝ) ^ 2 ≤
      recipSum (ZSet N \ ((Ioc 1 d).filter (isSmooth N)).image (fun x : ℕ => x ^ 2)) := by
    unfold recipSum
    calc
      ∑ j ∈ Good, (1 : ℝ) / (j : ℝ) ^ 2
        = ∑ x ∈ Good.image (fun x : ℕ => x ^ 2), (1 : ℝ) / (x : ℝ) := by
          rw [Finset.sum_image (fun a _ b _ h => Nat.pow_left_injective (by norm_num) h)]
          apply Finset.sum_congr rfl
          intro j _; push_cast; rfl
      _ ≤ ∑ x ∈ ZSet N \ ((Ioc 1 d).filter (isSmooth N)).image (fun x : ℕ => x ^ 2), (1 : ℝ) / (x : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hGood_sub (fun _ _ _ => by positivity)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hU_ge : N ^ 3 ≤ U := by
    unfold U upperRoot
    have hpow : N ^ 2 ≤ 4 ^ N := by
      have h1 : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
      have h2 : (2 ^ N) ^ 2 = 4 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    nlinarith
  have hUinv : (1 : ℝ) / ((U : ℝ) + 1) ≤ 1 / (N : ℝ) ^ 3 := by
    have : (N : ℝ) ^ 3 ≤ (U : ℝ) + 1 := by
      have : (N : ℝ) ^ 3 ≤ U := by exact_mod_cast hU_ge
      linarith
    exact one_div_le_one_div_of_le (by positivity) this
  have h3N3 : 3 / (N : ℝ) ^ 3 ≤ (1 / 100 : ℝ) * (1 / ((d : ℝ) + 1)) := by
    have hd1 : ((d : ℝ) + 1) ≤ (N : ℝ) ^ 2 := by exact_mod_cast (by omega : d + 1 ≤ N ^ 2)
    have hN300 : (300 : ℝ) ≤ N := by exact_mod_cast hN
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h43 : (4 / 3 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d : ℝ) + 1) := by
    have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hcomb : 1 / ((U : ℝ) + 1) + 2 / (N : ℝ) ^ 3 ≤ 3 / (N : ℝ) ^ 3 := by
    linarith [show (1 : ℝ) / (N : ℝ) ^ 3 + 2 / (N : ℝ) ^ 3 = 3 / (N : ℝ) ^ 3 by ring]
  have h132 : (99 / 100 : ℝ) * ((4 / 3 : ℝ) / (d : ℝ) ^ 2) = (132 / 100 : ℝ) / (d : ℝ) ^ 2 := by
    ring
  linarith

/-- Prefix of smooth squares up to `k^2`. -/
def EUp (N k : ℕ) : Finset ℕ :=
  ((Ioc 1 k).filter (isSmooth N)).image (fun x : ℕ => x ^ 2)

lemma EUp_subset_ZSet {N k : ℕ} (hN : 4 ≤ N) (hk : k < N ^ 2) : EUp N k ⊆ ZSet N := by
  have hsub : EUp N k ⊆ ESmall N := by
    unfold EUp ESmall
    apply Finset.image_subset_image
    intro j hj
    obtain ⟨hjIoc, hjs⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨(mem_Ioc.mp hjIoc).1, (mem_Ioc.mp hjIoc).2.trans_lt hk⟩, hjs⟩
  exact hsub.trans (ESmall_subset_ZSet hN)

lemma EUp_full {N : ℕ} : EUp N (N ^ 2 - 1) = ESmall N := by
  unfold EUp ESmall
  congr 1

lemma EUp_succ_of_smooth {N d : ℕ} (hd1 : 1 ≤ d) (hsm : isSmooth N (d + 1)) :
    EUp N (d + 1) = insert ((d + 1) ^ 2) (EUp N d) := by
  unfold EUp
  have hI : (Ioc 1 (d + 1)).filter (isSmooth N) =
      insert (d + 1) ((Ioc 1 d).filter (isSmooth N)) := by
    ext j
    simp only [mem_filter, mem_Ioc, mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hjs⟩
      by_cases hj : j = d + 1
      · exact Or.inl hj
      · exact Or.inr ⟨⟨h1, by omega⟩, hjs⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hjs⟩)
      · exact ⟨⟨by omega, le_rfl⟩, hsm⟩
      · exact ⟨⟨h1, by omega⟩, hjs⟩
  rw [hI, Finset.image_insert]

lemma EUp_succ_of_not_smooth {N d : ℕ} (hsm : ¬ isSmooth N (d + 1)) :
    EUp N (d + 1) = EUp N d := by
  unfold EUp
  congr 1
  ext j
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hjs⟩
    have hne : j ≠ d + 1 := fun he => hsm (he ▸ hjs)
    exact ⟨⟨h1, by omega⟩, hjs⟩
  · rintro ⟨⟨h1, h2⟩, hjs⟩
    exact ⟨⟨h1, by omega⟩, hjs⟩

lemma sq_succ_notMem_EUp (N d : ℕ) : (d + 1) ^ 2 ∉ EUp N d := by
  intro hmem
  unfold EUp at hmem
  obtain ⟨j, hj, hjeq⟩ := mem_image.mp hmem
  have hEq : j = d + 1 := Nat.pow_left_injective (by norm_num) hjeq
  have hle : j ≤ d := (mem_Ioc.mp (mem_filter.mp hj).1).2
  omega

/-- Single induction step of the greedy pullback. -/
lemma greedy_step {N d : ℕ} {Y_fin S : Finset ℕ} {ε Mmax : ℝ}
    (hN : 300 ≤ N) (hd1 : 1 ≤ d) (hdlt : d + 1 < N ^ 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hM10 : 10 ≤ Mmax)
    (hSsub : S ⊆ EUp N d)
    (hb_pos : 0 < recipSum Y_fin - recipSum S)
    (hlow : (1 + ε / 8) * (recipSum Y_fin - recipSum S) < recipSum (ZSet N \ EUp N d))
    (hupp : recipSum (ZSet N \ EUp N d) ≤ Mmax * (recipSum Y_fin - recipSum S)) :
    ∃ S' : Finset ℕ, S' ⊆ EUp N (d + 1) ∧
      0 < recipSum Y_fin - recipSum S' ∧
      (1 + ε / 8) * (recipSum Y_fin - recipSum S') < recipSum (ZSet N \ EUp N (d + 1)) ∧
      recipSum (ZSet N \ EUp N (d + 1)) ≤ Mmax * (recipSum Y_fin - recipSum S') := by
  by_cases hsm : isSmooth N (d + 1)
  · have hE_succ : EUp N (d + 1) = insert ((d + 1) ^ 2) (EUp N d) :=
      EUp_succ_of_smooth hd1 hsm
    have hnotmem : (d + 1) ^ 2 ∉ EUp N d := sq_succ_notMem_EUp N d
    have hmemZ : (d + 1) ^ 2 ∈ ZSet N :=
      EUp_subset_ZSet (by omega) hdlt (by rw [hE_succ]; exact mem_insert_self _ _)
    have hmem_sdiff : (d + 1) ^ 2 ∈ ZSet N \ EUp N d := mem_sdiff.mpr ⟨hmemZ, hnotmem⟩
    have ha_step : recipSum (ZSet N \ EUp N (d + 1)) =
        recipSum (ZSet N \ EUp N d) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 := by
      have hsdiff : ZSet N \ EUp N (d + 1) = (ZSet N \ EUp N d).erase ((d + 1) ^ 2) := by
        rw [hE_succ]
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase, not_or]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [hsdiff]
      unfold recipSum
      have h := Finset.add_sum_erase (ZSet N \ EUp N d) (fun x : ℕ => (1 : ℝ) / (x : ℝ)) hmem_sdiff
      push_cast at h ⊢
      linarith
    have ha_ge : (132 / 100 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 ≤
        recipSum (ZSet N \ EUp N (d + 1)) :=
      recipSum_ZSet_sdiff_small_ge hN (by omega) hdlt
    let a_new := recipSum (ZSet N \ EUp N (d + 1))
    let b_old := recipSum Y_fin - recipSum S
    let step : ℝ := (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2
    have hstep_pos : 0 < step := by dsimp [step]; positivity
    by_cases hbranch : a_new ≤ (1 + ε / 8) * b_old
    · have hnotS : (d + 1) ^ 2 ∉ S := fun h => hnotmem (hSsub h)
      refine ⟨insert ((d + 1) ^ 2) S, ?_, ?_⟩
      · rw [hE_succ]
        exact Finset.insert_subset_insert _ hSsub
      · have hb_step : recipSum Y_fin - recipSum (insert ((d + 1) ^ 2) S) = b_old - step := by
          dsimp [b_old, step, recipSum]
          rw [Finset.sum_insert hnotS]
          push_cast
          ring
        rw [hb_step]
        change 0 < b_old - step ∧ (1 + ε / 8) * (b_old - step) < a_new ∧
          a_new ≤ Mmax * (b_old - step)
        have h132 : (132 / 100 : ℝ) * step ≤ a_new := by
          dsimp [a_new, step]
          linarith [show (132 / 100 : ℝ) * ((1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) =
            (132 / 100 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 by ring]
        have hb_big : (132 / 100 : ℝ) * step ≤ (101 / 100 : ℝ) * b_old := by
          have : (1 + ε / 8) * b_old ≤ (101 / 100 : ℝ) * b_old := by nlinarith
          linarith
        have hstep_lt : step ≤ (4 / 5 : ℝ) * b_old := by linarith
        have hb_new_ge : (1 / 5 : ℝ) * b_old ≤ b_old - step := by linarith
        refine ⟨by linarith, ?_, ?_⟩
        · have ha_eq : a_new = recipSum (ZSet N \ EUp N d) - step := ha_step
          nlinarith
        · have ha_le2 : a_new ≤ 2 * b_old := by nlinarith
          nlinarith
    · push Not at hbranch
      refine ⟨S, hSsub.trans (by rw [hE_succ]; exact subset_insert _ _), hb_pos, hbranch, ?_⟩
      have ha_le : recipSum (ZSet N \ EUp N (d + 1)) ≤ recipSum (ZSet N \ EUp N d) := by
        linarith [ha_step, hstep_pos]
      linarith
  · rw [EUp_succ_of_not_smooth hsm]
    exact ⟨S, hSsub, hb_pos, hlow, hupp⟩

/-- Greedy choice of `S ⊆ ESmall N` keeping `1 + ε/8 < a / b ≤ max y₀ 10`. -/
lemma greedy_pullback {N x₀ y₀ : ℕ} {Y_fin : Finset ℕ}
    (hN : 300 ≤ N) (hYsub : Y_fin ⊆ ZSet N)
    (hx₀ : x₀ ∈ ZSet N \ Y_fin) (hy₀ : y₀ ∈ Y_fin) :
    ∃ S : Finset ℕ, S ⊆ ESmall N ∧
      let ε : ℝ := min (1 / 100) (1 / (10 * (x₀ : ℝ)))
      let a : ℝ := recipSum (DSet N)
      let b : ℝ := recipSum Y_fin - recipSum S
      0 < b ∧ (1 + ε / 8) < a / b ∧ a / b ≤ max (y₀ : ℝ) 10 ∧
        ∃ q : ℤ, (mVal N : ℝ) * b = (q : ℝ) := by
  let ε : ℝ := min (1 / 100) (1 / (10 * (x₀ : ℝ)))
  have hx₀Z : x₀ ∈ ZSet N := (mem_sdiff.mp hx₀).1
  have hy₀Z : y₀ ∈ ZSet N := hYsub hy₀
  have hx₀_ge4 : 4 ≤ x₀ := (mem_ZSet_isSquare_ge_four hx₀Z).2
  have hy₀_ge4 : 4 ≤ y₀ := (mem_ZSet_isSquare_ge_four hy₀Z).2
  have hx₀pos : (0 : ℝ) < x₀ := by exact_mod_cast (by omega : 0 < x₀)
  have hy₀pos : (0 : ℝ) < y₀ := by exact_mod_cast (by omega : 0 < y₀)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le1 : ε ≤ 1 / 100 := min_le_left _ _
  have hε_lex : ε ≤ 1 / (10 * (x₀ : ℝ)) := min_le_right _ _
  have ha0_lt1 : recipSum (ZSet N) < 1 := (recipSum_ZSet_lt N).trans (by norm_num)
  have hb0_ge : 1 / (y₀ : ℝ) ≤ recipSum Y_fin := by
    unfold recipSum
    exact Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) (fun _ _ => by positivity) hy₀
  have hb0_pos : 0 < recipSum Y_fin := lt_of_lt_of_le (by positivity) hb0_ge
  have ha0_sub_b0 : 1 / (x₀ : ℝ) ≤ recipSum (ZSet N) - recipSum Y_fin := by
    unfold recipSum
    rw [← Finset.sum_sdiff hYsub, add_sub_cancel_right]
    exact Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) (fun _ _ => by positivity) hx₀
  have hb0_lt1 : recipSum Y_fin < 1 := by
    have : recipSum Y_fin ≤ recipSum (ZSet N) :=
      Finset.sum_le_sum_of_subset_of_nonneg hYsub (fun _ _ _ => by positivity)
    linarith
  have hinit_lower : (1 + ε / 8) * recipSum Y_fin < recipSum (ZSet N) := by
    have h1 : ε / 8 * recipSum Y_fin < 1 / (x₀ : ℝ) := by
      have h3 : (1 / (10 * (x₀ : ℝ))) / 8 * 1 < 1 / (x₀ : ℝ) := by
        rw [div_div, mul_one]
        exact one_div_lt_one_div_of_lt hx₀pos (by linarith)
      nlinarith
    linarith
  have hinit_upper : recipSum (ZSet N) ≤ max (y₀ : ℝ) 10 * recipSum Y_fin := by
    have h1 : (1 : ℝ) ≤ (y₀ : ℝ) * recipSum Y_fin := by
      have := mul_le_mul_of_nonneg_left hb0_ge hy₀pos.le
      rw [mul_one_div_cancel hy₀pos.ne'] at this
      exact this
    have h2 : (y₀ : ℝ) * recipSum Y_fin ≤ max (y₀ : ℝ) 10 * recipSum Y_fin :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hb0_pos.le
    linarith
  have hind : ∀ k, 1 ≤ k → k < N ^ 2 →
      ∃ S : Finset ℕ, S ⊆ EUp N k ∧
        0 < recipSum Y_fin - recipSum S ∧
        (1 + ε / 8) * (recipSum Y_fin - recipSum S) < recipSum (ZSet N \ EUp N k) ∧
        recipSum (ZSet N \ EUp N k) ≤ max (y₀ : ℝ) 10 * (recipSum Y_fin - recipSum S) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro _
      have hE1 : EUp N 1 = ∅ := by simp [EUp]
      refine ⟨∅, by simp, ?_⟩
      have hsum0 : recipSum (∅ : Finset ℕ) = 0 := by simp [recipSum]
      rw [hE1, sdiff_empty, hsum0, sub_zero]
      exact ⟨hb0_pos, hinit_lower, hinit_upper⟩
    | succ d hd1 ih =>
      intro hdlt
      obtain ⟨S, hSsub, hb_pos, hlow, hupp⟩ := ih (by omega)
      exact greedy_step hN hd1 hdlt hε_pos hε_le1 (le_max_right _ _) hSsub hb_pos hlow hupp
  have hN2_ge2 : 2 ≤ N ^ 2 := by nlinarith
  obtain ⟨S, hSsub, hb_pos, hlow, hupp⟩ := hind (N ^ 2 - 1) (by omega) (by omega)
  rw [EUp_full] at hSsub hlow hupp
  refine ⟨S, hSsub, hb_pos, ?_, ?_, ?_⟩
  · change 1 + ε / 8 < recipSum (DSet N) / (recipSum Y_fin - recipSum S)
    rw [lt_div_iff₀ hb_pos]
    exact hlow
  · rw [div_le_iff₀ hb_pos]
    exact hupp
  · have hint_set : ∀ A : Finset ℕ, A ⊆ ZSet N →
        ∃ q : ℕ, (mVal N : ℝ) * recipSum A = (q : ℝ) := by
      intro A hA
      refine ⟨∑ d ∈ A, mVal N / d, ?_⟩
      unfold recipSum
      rw [Finset.mul_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdvd : d ∣ mVal N := dvd_mVal_of_mem_ZSet (hA hd)
      have hmpos : 0 < mVal N := Nat.mul_pos (Nat.pos_of_ne_zero (mB_ne_zero N)) (RFull_pos N)
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hmpos
      have hdR : (d : ℝ) ≠ 0 := by positivity
      have hmul : ((mVal N / d : ℕ) : ℝ) * (d : ℝ) = (mVal N : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [mul_one_div, div_eq_iff hdR, hmul]
    obtain ⟨q₁, hq₁⟩ := hint_set Y_fin hYsub
    obtain ⟨q₂, hq₂⟩ := hint_set S (hSsub.trans (ESmall_subset_ZSet (by omega)))
    refine ⟨(q₁ : ℤ) - (q₂ : ℤ), ?_⟩
    push_cast
    linarith

end OpenProofs.Lib.SquaresP1
