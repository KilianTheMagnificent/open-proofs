import FormalConjectures.GreensOpenProblems.«38»

/-!
# `Green38.green_38.variants.best_lower`

Upstream: `Green38.green_38.variants.best_lower` (category research solved), `FormalConjectures/GreensOpenProblems/38.lean` line 116.
Proof idea: Exhibit the 367-element Polak–Schrijver independent set in `C_7^⊠5` (encoded in base 7
in `𝔽₇ 5`, partitioned into 8 blocks of ≤ 46 words) and verify by kernel `decide` (via 8 intra-block
and 28 cross-block checks using non-recursive `List.all`/`List.tails` combinators) that no two
distinct codewords differ by an element of `{-1, 0, 1}^5`. Taking `q`-fold Cartesian products gives
`367^q ∈ ValidCardinalities (5 * q)` and padding with zeros gives
`367^(n / 5) ≤ LargestAdmissibleCardinality n`. Since `C₁ = 367^(1/5)` and `((C₁ - ε) / C₁)^n → 0`,
eventually `(C₁ - ε)^n ≤ 367^(n / 5)`.
-/

open Filter Set
open scoped Pointwise Topology
open Green38

namespace OpenProofs.Green38

private abbrev Word5 := ℕ × ℕ × ℕ × ℕ × ℕ

private def toWord5 (u : ℕ) : Word5 :=
  (u % 7, (u / 7) % 7, (u / 49) % 7, (u / 343) % 7, (u / 2401) % 7)

private def wordToVec (w : Word5) : 𝔽₇ 5 :=
  ![(w.1 : ZMod 7), (w.2.1 : ZMod 7), (w.2.2.1 : ZMod 7), (w.2.2.2.1 : ZMod 7), (w.2.2.2.2 : ZMod 7)]

private def near7 (a b : ℕ) : Bool :=
  let d := if a ≤ b then b - a else a - b
  d ≤ 1 || d == 6

private def wconf5 (u v : Word5) : Bool :=
  near7 u.1 v.1 && near7 u.2.1 v.2.1 && near7 u.2.2.1 v.2.2.1 &&
    near7 u.2.2.2.1 v.2.2.2.1 && near7 u.2.2.2.2 v.2.2.2.2

private def pairwiseOK5 (l : List Word5) : Bool :=
  l.tails.all fun tail =>
    match tail with
    | [] => true
    | u :: us => us.all (fun v => !(wconf5 u v))

private def crossOK5 (a b : List Word5) : Bool :=
  a.all fun u => b.all fun v => !(wconf5 u v)

private def blocksOK5 (bs : List (List Word5)) : Bool :=
  bs.tails.all fun tail =>
    match tail with
    | [] => true
    | b :: rest => pairwiseOK5 b && rest.all (crossOK5 b)

private lemma near7_refl (a : ℕ) : near7 a a = true := by
  simp [near7]

private lemma near7_symm (a b : ℕ) : near7 a b = near7 b a := by
  unfold near7
  split_ifs
  · have : a = b := by omega
    subst this; rfl
  · rfl
  · rfl
  · omega

private lemma near7_of_zmod_mem {a b : ℕ} (ha : a < 7) (hb : b < 7)
    (h : (a : ZMod 7) - (b : ZMod 7) ∈ ({-1, 0, 1} : Finset (ZMod 7))) :
    near7 a b = true := by
  interval_cases a <;> interval_cases b <;> revert h <;> decide

private lemma wconf5_symm (u v : Word5) : wconf5 u v = wconf5 v u := by
  simp [wconf5, near7_symm]

private lemma pairwiseOK5_cons {x : Word5} {xs : List Word5} :
    pairwiseOK5 (x :: xs) = (xs.all (fun v => !(wconf5 x v)) && pairwiseOK5 xs) := by
  simp [pairwiseOK5, List.tails_cons]

private lemma pairwiseOK5_append {a b : List Word5}
    (ha : pairwiseOK5 a = true) (hb : pairwiseOK5 b = true) (hab : crossOK5 a b = true) :
    pairwiseOK5 (a ++ b) = true := by
  induction a with
  | nil => simpa using hb
  | cons x xs ih =>
    rw [List.cons_append, pairwiseOK5_cons, Bool.and_eq_true]
    rw [pairwiseOK5_cons, Bool.and_eq_true] at ha
    simp only [crossOK5, List.all_cons, Bool.and_eq_true] at hab
    refine ⟨?_, ih ha.2 hab.2⟩
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨ha.1, hab.1⟩

private lemma crossOK5_flatten {b : List Word5} {rest : List (List Word5)}
    (h : rest.all (crossOK5 b) = true) :
    crossOK5 b rest.flatten = true := by
  rw [crossOK5, List.all_eq_true]
  intro u hu
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨c, hc, hvc⟩ := List.mem_flatten.mp hv
  have hbc : crossOK5 b c = true := List.all_eq_true.mp h c hc
  exact List.all_eq_true.mp (List.all_eq_true.mp hbc u hu) v hvc

private lemma pairwiseOK5_flatten {bs : List (List Word5)} (h : blocksOK5 bs = true) :
    pairwiseOK5 bs.flatten = true := by
  induction bs with
  | nil => simp [pairwiseOK5]
  | cons b rest ih =>
    simp only [blocksOK5, List.tails_cons, List.all_cons, Bool.and_eq_true] at h
    rw [List.flatten_cons]
    exact pairwiseOK5_append h.1.1 (ih h.2) (crossOK5_flatten h.1.2)

private lemma pairwiseOK5_eq_of_wconf {l : List Word5} (hl : pairwiseOK5 l = true)
    {u v : Word5} (hu : u ∈ l) (hv : v ∈ l) (hconf : wconf5 u v = true) : u = v := by
  induction l with
  | nil => simp at hu
  | cons x xs ih =>
    rw [pairwiseOK5_cons, Bool.and_eq_true, List.all_eq_true] at hl
    rcases List.mem_cons.mp hu with rfl | hu'
    · rcases List.mem_cons.mp hv with rfl | hv'
      · rfl
      · have hxv := hl.1 v hv'
        simp [hconf] at hxv
    · rcases List.mem_cons.mp hv with rfl | hv'
      · have hxu := hl.1 u hu'
        rw [wconf5_symm] at hconf
        simp [hconf] at hxu
      · exact ih hl.2 hu' hv'

private lemma pairwiseOK5_map_nodup {l : List Word5}
    (hlt : ∀ w ∈ l, w.1 < 7 ∧ w.2.1 < 7 ∧ w.2.2.1 < 7 ∧ w.2.2.2.1 < 7 ∧ w.2.2.2.2 < 7)
    (hl : pairwiseOK5 l = true) :
    (l.map wordToVec).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [pairwiseOK5_cons, Bool.and_eq_true, List.all_eq_true] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun w hw => hlt w (by simp [hw])) hl.2⟩
    intro hmem
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
    have hxlt := hlt x (by simp)
    have hylt := hlt y (by simp [hy])
    have h0 : near7 x.1 y.1 = true := near7_of_zmod_mem hxlt.1 hylt.1 (by
      have := congr_fun hyx 0; simp [wordToVec] at this; simp [this])
    have h1 : near7 x.2.1 y.2.1 = true := near7_of_zmod_mem hxlt.2.1 hylt.2.1 (by
      have := congr_fun hyx 1; simp [wordToVec] at this; simp [this])
    have h2 : near7 x.2.2.1 y.2.2.1 = true := near7_of_zmod_mem hxlt.2.2.1 hylt.2.2.1 (by
      have := congr_fun hyx 2; simp [wordToVec] at this; simp [this])
    have h3 : near7 x.2.2.2.1 y.2.2.2.1 = true := near7_of_zmod_mem hxlt.2.2.2.1 hylt.2.2.2.1 (by
      have := congr_fun hyx 3; simp [wordToVec] at this; simp [this])
    have h4 : near7 x.2.2.2.2 y.2.2.2.2 = true := near7_of_zmod_mem hxlt.2.2.2.2 hylt.2.2.2.2 (by
      have := congr_fun hyx 4; simp [wordToVec] at this; simp [this])
    have hconf : wconf5 x y = true := by simp [wconf5, h0, h1, h2, h3, h4]
    have hxy := hl.1 y hy
    simp [hconf] at hxy

private lemma validCard_of_pairwiseOK5 (l : List Word5)
    (hlt : ∀ w ∈ l, w.1 < 7 ∧ w.2.1 < 7 ∧ w.2.2.1 < 7 ∧ w.2.2.2.1 < 7 ∧ w.2.2.2.2 < 7)
    (hok : pairwiseOK5 l = true) :
    l.length ∈ ValidCardinalities 5 := by
  have hnd : (l.map wordToVec).Nodup := pairwiseOK5_map_nodup hlt hok
  refine ⟨(l.map wordToVec).toFinset, ?_, ?_⟩
  · intro d hd hsmall
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hd
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    have hult := hlt u hu
    have hvlt := hlt v hv
    have h0 : near7 u.1 v.1 = true := near7_of_zmod_mem hult.1 hvlt.1 (by
      simpa [wordToVec] using hsmall 0)
    have h1 : near7 u.2.1 v.2.1 = true := near7_of_zmod_mem hult.2.1 hvlt.2.1 (by
      simpa [wordToVec] using hsmall 1)
    have h2 : near7 u.2.2.1 v.2.2.1 = true := near7_of_zmod_mem hult.2.2.1 hvlt.2.2.1 (by
      simpa [wordToVec] using hsmall 2)
    have h3 : near7 u.2.2.2.1 v.2.2.2.1 = true := near7_of_zmod_mem hult.2.2.2.1 hvlt.2.2.2.1 (by
      simpa [wordToVec] using hsmall 3)
    have h4 : near7 u.2.2.2.2 v.2.2.2.2 = true := near7_of_zmod_mem hult.2.2.2.2 hvlt.2.2.2.2 (by
      simpa [wordToVec] using hsmall 4)
    have hconf : wconf5 u v = true := by simp [wconf5, h0, h1, h2, h3, h4]
    have huv : u = v := pairwiseOK5_eq_of_wconf hok hu hv hconf
    rw [huv, sub_self]
  · rw [List.toFinset_card_of_nodup hnd, List.length_map]

private lemma toWord5_lt (u : ℕ) :
    let w := toWord5 u
    w.1 < 7 ∧ w.2.1 < 7 ∧ w.2.2.1 < 7 ∧ w.2.2.2.1 < 7 ∧ w.2.2.2.2 < 7 :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
   Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private lemma map_toWord5_lt (bs : List (List ℕ)) :
    ∀ w ∈ (bs.map (List.map toWord5)).flatten,
      w.1 < 7 ∧ w.2.1 < 7 ∧ w.2.2.1 < 7 ∧ w.2.2.2.1 < 7 ∧ w.2.2.2.2 < 7 := by
  intro w hw
  obtain ⟨b, hb, hwb⟩ := List.mem_flatten.mp hw
  obtain ⟨cb, -, rfl⟩ := List.mem_map.mp hb
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hwb
  exact toWord5_lt u

private def polakC1 : List ℕ :=
  [700, 5208, 9716, 14567, 4669, 9177, 13692, 1393, 5852, 10360, 15211, 2912, 7420, 11054,
   3557, 8065, 12573, 617, 5132, 11698, 16549, 4250, 8758, 1261, 5769, 10284, 14792, 2493,
   9402, 13910, 1954, 6462, 15730, 3088, 7596, 12104, 148, 7057, 11565, 16423, 3781, 8240,
   12748, 792, 5300, 9808]

private def polakC2 : List ℕ :=
  [14659, 4768, 8933, 13441, 1485, 5944, 10452, 15303, 3004, 7519, 14085, 2129, 6637, 11145,
   15996, 3648, 373, 4881, 11790, 16641, 4342, 8850, 1360, 5525, 10033, 14884, 2585, 9494,
   14002, 2053, 6218, 10677, 15528, 3229, 7737, 12245, 289, 7156, 11321, 16172, 3873, 8332,
   12840, 884, 5392, 9907]

private def polakC3 : List ℕ :=
  [14415, 4517, 9025, 13533, 1577, 6036, 15402, 2760, 7268, 14177, 2221, 6729, 11237, 3747,
   7912, 12420, 464, 4972, 11881, 16732, 1109, 5617, 10125, 14976, 2677, 9593, 13758, 1802,
   6310, 10769, 15620, 3321, 7829, 12344, 45, 6954, 11462, 16313, 4014, 8473, 983, 5148,
   9656, 14507, 4609, 9117]

private def polakC4 : List ℕ :=
  [13625, 6135, 10300, 15151, 2852, 7360, 14269, 2313, 6828, 10993, 3496, 8004, 12512, 556,
   5064, 11980, 16488, 4189, 8697, 13156, 1200, 5708, 15075, 2433, 9342, 13850, 1894, 6402,
   10861, 15712, 3420, 7585, 12093, 137, 7046, 11554, 16405, 8572, 12737, 781, 5289, 9797,
   14648, 4750, 9216, 13381]

private def polakC5 : List ℕ :=
  [5884, 10392, 15243, 2944, 7452, 14368, 2069, 6577, 11085, 3588, 8096, 12604, 655, 4820,
   11729, 16580, 4281, 8789, 13248, 5807, 9972, 14823, 2524, 9433, 13941, 1985, 10960, 15468,
   3169, 7677, 12185, 229, 7138, 11653, 16161, 3862, 8321, 12829, 873, 5381, 9889, 14747,
   4506, 9014, 13522, 6025]

private def polakC6 : List ℕ :=
  [10533, 15384, 3043, 7208, 14117, 2161, 6669, 11177, 8195, 12360, 404, 4912, 11821, 4373,
   8888, 13347, 1048, 5556, 10064, 14040, 10708, 6012, 10520, 15371, 3079, 7244, 2197, 6705,
   11213, 16064, 8231, 440, 4948, 11857, 16708, 4409, 8875, 13677, 1035, 5543, 10051, 14902,
   2603, 9512, 1728, 6236]

private def polakC7 : List ℕ :=
  [10695, 15546, 3247, 7755, 314, 6880, 11388, 16239, 3940, 8399, 951, 5466, 9631, 14482,
   4584, 9092, 13600, 1644, 6110, 15120, 2821, 7329, 2282, 6790, 11305, 3465, 7973, 525,
   5033, 11942, 16800, 4158, 8666, 1169, 5677, 10185, 15036, 2695, 9261, 13769, 1813, 6321,
   10780, 15631, 7847, 56]

private def polakC8 : List ℕ :=
  [6965, 11473, 16324, 4025, 12999, 3332, 12012, 8491, 14329, 6545, 14238, 10612, 2380, 15813,
   12824, 10879, 15905, 13266, 10551, 12672, 4440, 15795, 13065, 8606, 12981, 1376, 15887, 1292,
   10217, 4106, 3680, 16329, 215, 9525, 1741, 6249, 859, 5367, 1566, 12263, 12907, 11402,
   1553, 12095, 12739]

private def polakW1 : List Word5 := polakC1.map toWord5
private def polakW2 : List Word5 := polakC2.map toWord5
private def polakW3 : List Word5 := polakC3.map toWord5
private def polakW4 : List Word5 := polakC4.map toWord5
private def polakW5 : List Word5 := polakC5.map toWord5
private def polakW6 : List Word5 := polakC6.map toWord5
private def polakW7 : List Word5 := polakC7.map toWord5
private def polakW8 : List Word5 := polakC8.map toWord5

private theorem polak_p1 : pairwiseOK5 polakW1 = true := by decide
private theorem polak_p2 : pairwiseOK5 polakW2 = true := by decide
private theorem polak_p3 : pairwiseOK5 polakW3 = true := by decide
private theorem polak_p4 : pairwiseOK5 polakW4 = true := by decide
private theorem polak_p5 : pairwiseOK5 polakW5 = true := by decide
private theorem polak_p6 : pairwiseOK5 polakW6 = true := by decide
private theorem polak_p7 : pairwiseOK5 polakW7 = true := by decide
private theorem polak_p8 : pairwiseOK5 polakW8 = true := by decide

private theorem polak_c12 : crossOK5 polakW1 polakW2 = true := by decide
private theorem polak_c13 : crossOK5 polakW1 polakW3 = true := by decide
private theorem polak_c14 : crossOK5 polakW1 polakW4 = true := by decide
private theorem polak_c15 : crossOK5 polakW1 polakW5 = true := by decide
private theorem polak_c16 : crossOK5 polakW1 polakW6 = true := by decide
private theorem polak_c17 : crossOK5 polakW1 polakW7 = true := by decide
private theorem polak_c18 : crossOK5 polakW1 polakW8 = true := by decide
private theorem polak_c23 : crossOK5 polakW2 polakW3 = true := by decide
private theorem polak_c24 : crossOK5 polakW2 polakW4 = true := by decide
private theorem polak_c25 : crossOK5 polakW2 polakW5 = true := by decide
private theorem polak_c26 : crossOK5 polakW2 polakW6 = true := by decide
private theorem polak_c27 : crossOK5 polakW2 polakW7 = true := by decide
private theorem polak_c28 : crossOK5 polakW2 polakW8 = true := by decide
private theorem polak_c34 : crossOK5 polakW3 polakW4 = true := by decide
private theorem polak_c35 : crossOK5 polakW3 polakW5 = true := by decide
private theorem polak_c36 : crossOK5 polakW3 polakW6 = true := by decide
private theorem polak_c37 : crossOK5 polakW3 polakW7 = true := by decide
private theorem polak_c38 : crossOK5 polakW3 polakW8 = true := by decide
private theorem polak_c45 : crossOK5 polakW4 polakW5 = true := by decide
private theorem polak_c46 : crossOK5 polakW4 polakW6 = true := by decide
private theorem polak_c47 : crossOK5 polakW4 polakW7 = true := by decide
private theorem polak_c48 : crossOK5 polakW4 polakW8 = true := by decide
private theorem polak_c56 : crossOK5 polakW5 polakW6 = true := by decide
private theorem polak_c57 : crossOK5 polakW5 polakW7 = true := by decide
private theorem polak_c58 : crossOK5 polakW5 polakW8 = true := by decide
private theorem polak_c67 : crossOK5 polakW6 polakW7 = true := by decide
private theorem polak_c68 : crossOK5 polakW6 polakW8 = true := by decide
private theorem polak_c78 : crossOK5 polakW7 polakW8 = true := by decide

private def polakCodeBlocks : List (List ℕ) :=
  [polakC1, polakC2, polakC3, polakC4, polakC5, polakC6, polakC7, polakC8]

private def polakWordBlocks : List (List Word5) :=
  polakCodeBlocks.map (List.map toWord5)

private lemma polak_blocks_ok : blocksOK5 polakWordBlocks = true := by
  have heq : polakWordBlocks =
      [polakW1, polakW2, polakW3, polakW4, polakW5, polakW6, polakW7, polakW8] := rfl
  rw [heq]
  simp only [blocksOK5, List.tails, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,
    polak_p1, polak_p2, polak_p3, polak_p4, polak_p5, polak_p6, polak_p7, polak_p8,
    polak_c12, polak_c13, polak_c14, polak_c15, polak_c16, polak_c17, polak_c18,
    polak_c23, polak_c24, polak_c25, polak_c26, polak_c27, polak_c28,
    polak_c34, polak_c35, polak_c36, polak_c37, polak_c38,
    polak_c45, polak_c46, polak_c47, polak_c48,
    polak_c56, polak_c57, polak_c58,
    polak_c67, polak_c68, polak_c78]

private theorem polak_blocks_len : (polakWordBlocks.map List.length).sum = 367 := by decide

private lemma polak_367_mem : 367 ∈ ValidCardinalities 5 := by
  have hlen : polakWordBlocks.flatten.length = 367 := by
    rw [List.length_flatten, polak_blocks_len]
  rw [← hlen]
  exact validCard_of_pairwiseOK5 polakWordBlocks.flatten
    (map_toWord5_lt polakCodeBlocks) (pairwiseOK5_flatten polak_blocks_ok)

private lemma one_mem_validCard (n : ℕ) : 1 ∈ ValidCardinalities n := by
  refine ⟨{0}, ?_, by simp⟩
  intro a ha _
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp ha
  simp only [Finset.mem_singleton] at hx hy
  rw [hx, hy, sub_self]

private lemma validCard_mul {m k a b : ℕ}
    (ha : a ∈ ValidCardinalities m) (hb : b ∈ ValidCardinalities k) :
    a * b ∈ ValidCardinalities (m + k) := by
  obtain ⟨A, hA, rfl⟩ := ha
  obtain ⟨B, hB, rfl⟩ := hb
  let cat : 𝔽₇ m × 𝔽₇ k → 𝔽₇ (m + k) := fun p => Fin.append p.1 p.2
  have hcat_inj : Function.Injective cat := by
    intro p q h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := congr_fun h (Fin.castAdd k i)
      simpa [cat, Fin.append_left] using this
    · have := congr_fun h (Fin.natAdd m i)
      simpa [cat, Fin.append_right] using this
  refine ⟨(A ×ˢ B).image cat, ?_, ?_⟩
  · intro d hd hsmall
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hd
    obtain ⟨⟨a₁, b₁⟩, hp1, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨a₂, b₂⟩, hp2, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp hp1
    obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp hp2
    have ha_eq : a₁ - a₂ = 0 := by
      apply hA (a₁ - a₂) (Finset.sub_mem_sub ha₁ ha₂)
      intro i
      simpa [cat, Fin.append_left] using hsmall (Fin.castAdd k i)
    have hb_eq : b₁ - b₂ = 0 := by
      apply hB (b₁ - b₂) (Finset.sub_mem_sub hb₁ hb₂)
      intro i
      simpa [cat, Fin.append_right] using hsmall (Fin.natAdd m i)
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have := congr_fun ha_eq j
      simpa [cat, Fin.append_left] using this
    · have := congr_fun hb_eq j
      simpa [cat, Fin.append_right] using this
  · rw [Finset.card_image_of_injective _ hcat_inj, Finset.card_product]

private lemma validCard_mono {m n a : ℕ} (hmn : m ≤ n) (ha : a ∈ ValidCardinalities m) :
    a ∈ ValidCardinalities n := by
  have h := validCard_mul ha (one_mem_validCard (n - m))
  rw [mul_one, Nat.add_sub_of_le hmn] at h
  exact h

private lemma polak_pow_mem (q : ℕ) : 367 ^ q ∈ ValidCardinalities (5 * q) := by
  induction q with
  | zero => simpa using one_mem_validCard 0
  | succ q ih =>
    have h := validCard_mul ih polak_367_mem
    rw [← pow_succ, ← Nat.mul_succ] at h
    exact h

private lemma polak_le_largest (n : ℕ) :
    (367 : ℝ) ^ (n / 5) ≤ LargestAdmissibleCardinality n := by
  have hmem : 367 ^ (n / 5) ∈ ValidCardinalities n :=
    validCard_mono (by omega : 5 * (n / 5) ≤ n) (polak_pow_mem (n / 5))
  have hle : 367 ^ (n / 5) ≤ sSup (ValidCardinalities n) :=
    le_csSup green_38.test_bound_above hmem
  unfold LargestAdmissibleCardinality
  exact_mod_cast hle

theorem green_38.variants.best_lower :
    ∀ ε ∈ Set.Ioo (0 : ℝ) C₁, ∀ᶠ n in atTop, (C₁ - ε) ^ n ≤ LargestAdmissibleCardinality n := by
  intro ε hε
  have hC1_pos : 0 < C₁ := by
    unfold C₁
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hC1_ge1 : 1 ≤ C₁ := by
    unfold C₁
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hC1_pow5 : C₁ ^ 5 = 367 := by
    unfold C₁
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 367)]
    norm_num
  have hr_nonneg : 0 ≤ (C₁ - ε) / C₁ := div_nonneg (by linarith [hε.2]) hC1_pos.le
  have hr_lt_one : (C₁ - ε) / C₁ < 1 := (div_lt_one hC1_pos).mpr (by linarith [hε.1])
  have htend : Tendsto (fun n : ℕ => ((C₁ - ε) / C₁) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
  have hev : ∀ᶠ n : ℕ in atTop, ((C₁ - ε) / C₁) ^ n < 1 / C₁ ^ 4 :=
    htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / C₁ ^ 4))
  filter_upwards [hev] with n hn
  have hC1_4pos : 0 < C₁ ^ 4 := pow_pos hC1_pos 4
  have hC1_npos : 0 < C₁ ^ n := pow_pos hC1_pos n
  have h1 : (C₁ - ε) ^ n * C₁ ^ 4 ≤ C₁ ^ n := by
    rw [div_pow] at hn
    have hmul := mul_lt_mul_of_pos_right hn (mul_pos hC1_npos hC1_4pos)
    have hlhs : (C₁ - ε) ^ n / C₁ ^ n * (C₁ ^ n * C₁ ^ 4) = (C₁ - ε) ^ n * C₁ ^ 4 := by
      field_simp [hC1_npos.ne']
    have hrhs : 1 / C₁ ^ 4 * (C₁ ^ n * C₁ ^ 4) = C₁ ^ n := by
      field_simp [hC1_4pos.ne']
    linarith
  have h2 : C₁ ^ n ≤ (367 : ℝ) ^ (n / 5) * C₁ ^ 4 := by
    calc
      C₁ ^ n ≤ C₁ ^ (5 * (n / 5) + 4) := pow_le_pow_right₀ hC1_ge1 (by omega)
      _ = C₁ ^ (5 * (n / 5)) * C₁ ^ 4 := pow_add C₁ (5 * (n / 5)) 4
      _ = (C₁ ^ 5) ^ (n / 5) * C₁ ^ 4 := by rw [pow_mul]
      _ = (367 : ℝ) ^ (n / 5) * C₁ ^ 4 := by rw [hC1_pow5]
  have h3 : (C₁ - ε) ^ n ≤ (367 : ℝ) ^ (n / 5) :=
    le_of_mul_le_mul_right (h1.trans h2) hC1_4pos
  exact h3.trans (polak_le_largest n)

end OpenProofs.Green38
