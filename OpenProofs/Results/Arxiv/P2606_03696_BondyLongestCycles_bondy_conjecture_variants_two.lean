import FormalConjectures.Arxiv.«2606.03696».BondyLongestCycles
import OpenProofs.Results.Arxiv.P2606_03696_BondyLongestCycles_bondy_conjecture_variants_one

/-!
# `Arxiv.«2606.03696».bondy_conjecture.variants.two`

Upstream: `Arxiv.«2606.03696».bondy_conjecture.variants.two` (category research solved), `FormalConjectures/Arxiv/2606.03696/BondyLongestCycles.lean` line 85.
Proof idea: Nash-Williams (1971) (`k = 2`). Suppose for contradiction that `G - V(C)` contains an
edge, and let `H` be its connected component (`|H| ≥ 2`). By 2-connectivity, `H` has at least two
attachments on `C` and at least two vertices adjacent to `C`, yielding two independent edges
`x 0 ~ y₁`, `x j ~ y₂` joined by a path `R` in `H` of `s ≥ 2` vertices. By cycle maximality,
`u₁ = x 1` and `u₂ = x (j + 1)` have no neighbors in `H`, no common neighbor outside `C ∪ H`, and
no crossing chord pairs along either arc between `x 0` and `x j`. Degree counting gives
`2 * δ ≤ d(u₁) + d(u₂) ≤ c + (n - c - |H|) = n - |H|`, hence `|H| ≤ n - 2 * δ ≤ δ - 2` (`δ ≥ 4`).
Taking a longest path `Q = (w₀, ..., w_{k-1})` in `H` (`2 ≤ k ≤ |H| ≤ δ - 2`), both endpoints have
at least `r = δ - k + 1 ≥ 3` neighbors on `C` (`A₁, A₂`). Around `C`, consecutive vertices of
`A₁ ∪ A₂` have gap `≥ 2`, and transitions from `A₁ ∩ A₂` or between `A₁ \ A₂` and `A₂ \ A₁` have
gap `≥ k + 1` (by splicing `Q`). Summing gaps gives `c + k > 3 * δ - 2 ≥ n`, contradiction.
-/

open SimpleGraph
open Arxiv.«2606.03696»

namespace OpenProofs.Arxiv.«2606.03696»

private def blc2_fwdDist (c : ℕ) (i j : Fin c) : ℕ :=
  if i.val < j.val then j.val - i.val else c + j.val - i.val

private lemma blc2_mod_step {α : Type*} {G : SimpleGraph α} {c : ℕ} (hc : 1 ≤ c)
    {x : Fin c → α}
    (hx : ∀ i : Fin c, G.Adj (x i) (x ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    (a b : ℕ) (h : (a + 1) % c = b % c) :
    G.Adj (x ⟨a % c, Nat.mod_lt _ (by omega)⟩) (x ⟨b % c, Nat.mod_lt _ (by omega)⟩) := by
  have h1 := hx ⟨a % c, Nat.mod_lt _ (by omega)⟩
  have hmod : (a % c + 1) % c = b % c := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h]
  exact (show (⟨(a % c + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
    ⟨b % c, Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod) ▸ h1

private lemma blc2_add_mod_inj {c j a b : ℕ} (ha : a < c) (hb : b < c)
    (h : (j + a) % c = (j + b) % c) : a = b := by
  set q := j % c
  have hq : q < c := Nat.mod_lt j (by omega)
  have h' : (q + a) % c = (q + b) % c := by
    calc (q + a) % c = (q % c + a % c) % c := Nat.add_mod q a c
      _ = (j % c + a % c) % c := by rw [Nat.mod_mod]
      _ = (j + a) % c := (Nat.add_mod j a c).symm
      _ = (j + b) % c := h
      _ = (j % c + b % c) % c := Nat.add_mod j b c
      _ = (q % c + b % c) % c := by rw [Nat.mod_mod]
      _ = (q + b) % c := (Nat.add_mod q b c).symm
  by_cases h1 : q + a < c <;> by_cases h2 : q + b < c
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'; omega
  · rw [Nat.mod_eq_of_lt h1, show q + b = (q + b - c) + c by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show q + b - c < c by omega)] at h'; omega
  · rw [Nat.mod_eq_of_lt h2, show q + a = (q + a - c) + c by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show q + a - c < c by omega)] at h'; omega
  · rw [show q + a = (q + a - c) + c by omega, show q + b = (q + b - c) + c by omega,
      Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show q + a - c < c by omega),
      Nat.mod_eq_of_lt (show q + b - c < c by omega)] at h'; omega

private lemma blc2_splice_bound {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {c s : ℕ} (hc : 3 ≤ c) (hs : 1 ≤ s)
    (hcirc : G.circumference = c)
    {x : Fin c → α} (hx_inj : Function.Injective x)
    (hx_adj : ∀ i : Fin c, G.Adj (x i) (x ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    {r : Fin s → α} (hr_inj : Function.Injective r)
    (hr_adj : ∀ (t : ℕ) (ht : t + 1 < s), G.Adj (r ⟨t, by omega⟩) (r ⟨t + 1, ht⟩))
    (hdisj : ∀ (a : Fin s) (b : Fin c), r a ≠ x b)
    {i j : Fin c} (hij : i ≠ j)
    (hi_adj : G.Adj (x i) (r ⟨0, hs⟩))
    (hj_adj : G.Adj (r ⟨s - 1, by omega⟩) (x j)) :
    s + 1 ≤ blc2_fwdDist c i j := by
  let d := blc2_fwdDist c i j
  have hd_pos : 1 ≤ d := by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    dsimp only [d, blc2_fwdDist]; split_ifs <;> omega
  have hd_lt : d < c := by dsimp only [d, blc2_fwdDist]; split_ifs <;> omega
  let m := c - d + s + 1
  let f : Fin m → α := fun t =>
    if ht : t.val < s then r ⟨t.val, ht⟩
    else x ⟨(j.val + (t.val - s)) % c, Nat.mod_lt _ (by omega)⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.val < s <;> by_cases hb : b.val < s
    · simp only [f, dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (Fin.mk.inj (hr_inj hab))
    · simp only [f, dif_pos ha, dif_neg hb] at hab; exact (hdisj _ _ hab).elim
    · simp only [f, dif_neg ha, dif_pos hb] at hab; exact (hdisj _ _ hab.symm).elim
    · simp only [f, dif_neg ha, dif_neg hb] at hab
      have heq := blc2_add_mod_inj (c := c) (j := j.val)
        (a := a.val - s) (b := b.val - s) (by omega) (by omega) (Fin.mk.inj (hx_inj hab))
      exact Fin.ext (by omega)
  have hf_adj : ∀ t : Fin m,
      G.Adj (f t) (f ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases ht1 : t.val + 1 < s
    · have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [f, dif_pos (show t.val < s by omega), hmod, dif_pos ht1]
      exact hr_adj t.val ht1
    · by_cases ht2 : t.val < s
      · have hmod : (t.val + 1) % m = s := by
          rw [show t.val + 1 = s by omega]; exact Nat.mod_eq_of_lt (by omega)
        simp only [f, dif_pos ht2, hmod, dif_neg (show ¬ s < s by omega)]
        have h1 : (⟨t.val, ht2⟩ : Fin s) = ⟨s - 1, by omega⟩ :=
          Fin.ext (show t.val = s - 1 by omega)
        have h2 : (⟨(j.val + (s - s)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = j :=
          Fin.ext (show (j.val + (s - s)) % c = j.val by simp [Nat.mod_eq_of_lt j.isLt])
        rw [h1, h2]; exact hj_adj
      · by_cases ht3 : t.val + 1 < m
        · have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt ht3
          simp only [f, dif_neg ht2, hmod, dif_neg (show ¬ t.val + 1 < s by omega)]
          exact blc2_mod_step (by omega) hx_adj _ _ (by congr 1; omega)
        · have hmod : (t.val + 1) % m = 0 := by
            rw [show t.val + 1 = m by omega]; exact Nat.mod_self m
          simp only [f, dif_neg ht2, hmod, dif_pos (show 0 < s by omega)]
          have hwrap : (j.val + (t.val - s)) % c = i.val := by
            rw [show t.val - s = c - d by omega]
            dsimp only [d, blc2_fwdDist]
            by_cases hlt : i.val < j.val
            · rw [if_pos hlt, show j.val + (c - (j.val - i.val)) = i.val + c by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            · rw [if_neg hlt, show j.val + (c - (c + j.val - i.val)) = i.val by omega,
                Nat.mod_eq_of_lt i.isLt]
          rw [show (⟨(j.val + (t.val - s)) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = i from
            Fin.ext hwrap]
          exact hi_adj
  obtain ⟨_, W, hW, hW_len⟩ := blc_cycle_of_fun (by omega) f hf_inj hf_adj
  have hle := blc_cycle_length_le_circumference hW
  omega

private lemma blc2_no_cross {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {c s j k : ℕ}
    (hs : 1 ≤ s) (hj : 2 ≤ j) (hjc : j + 2 ≤ c) (hk1 : 1 ≤ k) (hkj : k < j)
    (hcirc : G.circumference = c)
    {x : Fin c → α} (hx_inj : Function.Injective x)
    (hx_adj : ∀ i : Fin c, G.Adj (x i) (x ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    {r : Fin s → α} (hr_inj : Function.Injective r)
    (hr_adj : ∀ (t : ℕ) (ht : t + 1 < s), G.Adj (r ⟨t, by omega⟩) (r ⟨t + 1, ht⟩))
    (hdisj : ∀ (a : Fin s) (b : Fin c), r a ≠ x b)
    (h0r : G.Adj (x ⟨0, by omega⟩) (r ⟨0, hs⟩))
    (hrj : G.Adj (r ⟨s - 1, by omega⟩) (x ⟨j, by omega⟩))
    (hc1 : G.Adj (x ⟨1, by omega⟩) (x ⟨k + 1, by omega⟩))
    (hc2 : G.Adj (x ⟨j + 1, by omega⟩) (x ⟨k, by omega⟩)) :
    False := by
  let m := c + s
  let idx : ℕ → ℕ := fun t =>
    if t = 0 then 0 else if t ≤ s + j - k then s + j + 1 - t
    else if t ≤ s + j then t - (s + j - k) else t - s
  let f : Fin m → α := fun t =>
    if h : 1 ≤ t.val ∧ t.val ≤ s then r ⟨t.val - 1, by omega⟩
    else x ⟨idx t.val, by dsimp only [idx]; split_ifs <;> omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : 1 ≤ a.val ∧ a.val ≤ s <;> by_cases hb : 1 ≤ b.val ∧ b.val ≤ s
    · simp only [f, dif_pos ha, dif_pos hb] at hab
      have := Fin.mk.inj (hr_inj hab); exact Fin.ext (by omega)
    · simp only [f, dif_pos ha, dif_neg hb] at hab; exact (hdisj _ _ hab).elim
    · simp only [f, dif_neg ha, dif_pos hb] at hab; exact (hdisj _ _ hab.symm).elim
    · simp only [f, dif_neg ha, dif_neg hb] at hab
      have heq : idx a.val = idx b.val := Fin.mk.inj (hx_inj hab)
      dsimp only [idx] at heq; split_ifs at heq <;> exact Fin.ext (by omega)
  have hx_eq : ∀ (a b : ℕ) (ha : a < c) (hb : b < c), a = b → x ⟨a, ha⟩ = x ⟨b, hb⟩ :=
    fun _ _ _ _ h => congrArg x (Fin.ext h)
  have hx_con : ∀ (a : ℕ) (ha : a + 1 < c), G.Adj (x ⟨a, by omega⟩) (x ⟨a + 1, ha⟩) :=
    fun a ha => (show (⟨(a + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨a + 1, ha⟩
      from Fin.ext (Nat.mod_eq_of_lt ha)) ▸ hx_adj ⟨a, by omega⟩
  have hf_adj : ∀ t : Fin m,
      G.Adj (f t) (f ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases h0 : t.val = 0
    · have hm : (t.val + 1) % m = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega), hm,
        dif_pos (show 1 ≤ 1 ∧ 1 ≤ s by omega)]
      rw [hx_eq _ 0 _ (by omega) (by dsimp only [idx]; split_ifs <;> omega)]; exact h0r
    · by_cases hs1 : t.val < s
      · have hm : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [f, dif_pos (show 1 ≤ t.val ∧ t.val ≤ s by omega), hm,
          dif_pos (show 1 ≤ t.val + 1 ∧ t.val + 1 ≤ s by omega)]
        rw [show (⟨t.val + 1 - 1, by omega⟩ : Fin s) = ⟨(t.val - 1) + 1, by omega⟩ from
          Fin.ext (show t.val + 1 - 1 = t.val - 1 + 1 by omega)]
        exact hr_adj (t.val - 1) (by omega)
      · by_cases hs2 : t.val = s
        · have hm : (t.val + 1) % m = s + 1 := by rw [hs2]; exact Nat.mod_eq_of_lt (by omega)
          simp only [f, dif_pos (show 1 ≤ t.val ∧ t.val ≤ s by omega), hm,
            dif_neg (show ¬ (1 ≤ s + 1 ∧ s + 1 ≤ s) by omega)]
          rw [show (⟨t.val - 1, by omega⟩ : Fin s) = ⟨s - 1, by omega⟩ from
              Fin.ext (show t.val - 1 = s - 1 by omega),
            hx_eq (idx (s + 1)) j _ (by omega) (by
              dsimp only [idx]
              rw [if_neg (Nat.succ_ne_zero s),
                if_pos (Nat.le_sub_of_add_le (by
                  rw [Nat.add_right_comm, Nat.add_assoc]
                  exact add_le_add le_rfl (Nat.succ_le_of_lt hkj))),
                show s + j + 1 = j + (s + 1) by ring, Nat.add_sub_cancel])]
          exact hrj
        · by_cases h1 : t.val < s + j - k
          · have hm : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega), hm,
              dif_neg (show ¬ (1 ≤ t.val + 1 ∧ t.val + 1 ≤ s) by omega)]
            rw [hx_eq (idx t.val) ((s + j - t.val) + 1) _ (by omega)
                (by dsimp only [idx]; split_ifs <;> omega),
              hx_eq (idx (t.val + 1)) (s + j - t.val) _ (by omega) (by
                dsimp only [idx]
                rw [if_neg (Nat.succ_ne_zero t.val), if_pos (Nat.succ_le_of_lt h1),
                  Nat.add_comm t.val 1, ← Nat.sub_sub, Nat.add_sub_cancel])]
            exact (hx_con (s + j - t.val) (by omega)).symm
          · by_cases h1e : t.val = s + j - k
            · have hm : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega), hm,
                dif_neg (show ¬ (1 ≤ t.val + 1 ∧ t.val + 1 ≤ s) by omega)]
              rw [hx_eq (idx t.val) (k + 1) _ (by omega)
                  (by dsimp only [idx]; split_ifs <;> omega),
                hx_eq (idx (t.val + 1)) 1 _ (by omega)
                  (by dsimp only [idx]; split_ifs <;> omega)]
              exact hc1.symm
            · by_cases h2 : t.val < s + j
              · have hm : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
                simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega), hm,
                  dif_neg (show ¬ (1 ≤ t.val + 1 ∧ t.val + 1 ≤ s) by omega)]
                rw [hx_eq (idx t.val) (t.val - (s + j - k)) _ (by omega)
                    (by dsimp only [idx]; split_ifs <;> omega),
                  hx_eq (idx (t.val + 1)) (t.val - (s + j - k) + 1) _ (by omega)
                    (by dsimp only [idx]; split_ifs <;> omega)]
                exact hx_con _ (by omega)
              · by_cases h2e : t.val = s + j
                · have hm : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
                  simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega), hm,
                    dif_neg (show ¬ (1 ≤ t.val + 1 ∧ t.val + 1 ≤ s) by omega)]
                  rw [hx_eq (idx t.val) k _ (by omega) (by dsimp only [idx]; split_ifs <;> omega),
                    hx_eq (idx (t.val + 1)) (j + 1) _ (by omega)
                      (by dsimp only [idx]; split_ifs <;> omega)]
                  exact hc2.symm
                · by_cases h3 : t.val + 1 < m
                  · have hm : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt h3
                    simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega), hm,
                      dif_neg (show ¬ (1 ≤ t.val + 1 ∧ t.val + 1 ≤ s) by omega)]
                    rw [hx_eq (idx t.val) (t.val - s) _ (by omega)
                        (by dsimp only [idx]; split_ifs <;> omega),
                      hx_eq (idx (t.val + 1)) (t.val - s + 1) _ (by omega)
                        (by dsimp only [idx]; split_ifs <;> omega)]
                    exact hx_con _ (by omega)
                  · have hm : (t.val + 1) % m = 0 := by
                      rw [show t.val + 1 = m by omega]; exact Nat.mod_self m
                    simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega), hm,
                      dif_neg (show ¬ (1 ≤ 0 ∧ 0 ≤ s) by omega)]
                    rw [hx_eq (idx t.val) (c - 1) _ (by omega)
                        (by dsimp only [idx]; split_ifs <;> omega),
                      hx_eq (idx 0) 0 _ (by omega) rfl]
                    exact (show (⟨(c - 1 + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
                      ⟨0, by omega⟩ from Fin.ext (show (c - 1 + 1) % c = 0 by
                        rw [show c - 1 + 1 = c by omega]; exact Nat.mod_self c)) ▸
                      hx_adj ⟨c - 1, by omega⟩
  obtain ⟨_, W, hW, hW_len⟩ := blc_cycle_of_fun (by omega) f hf_inj hf_adj
  have hle := blc_cycle_length_le_circumference hW
  omega

private lemma blc2_no_common_off {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {c s j : ℕ}
    (hs : 1 ≤ s) (hj : 2 ≤ j) (hjc : j + 2 ≤ c) (hcirc : G.circumference = c)
    {x : Fin c → α} (hx_inj : Function.Injective x)
    (hx_adj : ∀ i : Fin c, G.Adj (x i) (x ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩))
    {r : Fin s → α} (hr_inj : Function.Injective r)
    (hr_adj : ∀ (t : ℕ) (ht : t + 1 < s), G.Adj (r ⟨t, by omega⟩) (r ⟨t + 1, ht⟩))
    (hdisj : ∀ (a : Fin s) (b : Fin c), r a ≠ x b)
    (h0r : G.Adj (x ⟨0, by omega⟩) (r ⟨0, hs⟩))
    (hrj : G.Adj (r ⟨s - 1, by omega⟩) (x ⟨j, by omega⟩))
    {z : α} (hzx : ∀ b : Fin c, z ≠ x b) (hzr : ∀ a : Fin s, z ≠ r a)
    (hz1 : G.Adj (x ⟨1, by omega⟩) z) (hz2 : G.Adj (x ⟨j + 1, by omega⟩) z) :
    False := by
  let m := c + s + 1
  let idx : ℕ → ℕ := fun t =>
    if t = 0 then 0 else if t ≤ s + j then s + j + 1 - t else t - s - 1
  let f : Fin m → α := fun t =>
    if h1 : 1 ≤ t.val ∧ t.val ≤ s then r ⟨t.val - 1, by omega⟩
    else if h2 : t.val = s + j + 1 then z
    else x ⟨idx t.val, by dsimp only [idx]; split_ifs <;> omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha1 : 1 ≤ a.val ∧ a.val ≤ s <;> by_cases hb1 : 1 ≤ b.val ∧ b.val ≤ s
    · simp only [f, dif_pos ha1, dif_pos hb1] at hab
      have := Fin.mk.inj (hr_inj hab); exact Fin.ext (by omega)
    · by_cases hb2 : b.val = s + j + 1
      · simp only [f, dif_pos ha1, dif_neg hb1, dif_pos hb2] at hab; exact (hzr _ hab.symm).elim
      · simp only [f, dif_pos ha1, dif_neg hb1, dif_neg hb2] at hab; exact (hdisj _ _ hab).elim
    · by_cases ha2 : a.val = s + j + 1
      · simp only [f, dif_neg ha1, dif_pos ha2, dif_pos hb1] at hab; exact (hzr _ hab).elim
      · simp only [f, dif_neg ha1, dif_neg ha2, dif_pos hb1] at hab; exact (hdisj _ _ hab.symm).elim
    · by_cases ha2 : a.val = s + j + 1 <;> by_cases hb2 : b.val = s + j + 1
      · exact Fin.ext (ha2.trans hb2.symm)
      · simp only [f, dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2] at hab
        exact (hzx _ hab).elim
      · simp only [f, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_pos hb2] at hab
        exact (hzx _ hab.symm).elim
      · simp only [f, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2] at hab
        have heq : idx a.val = idx b.val := Fin.mk.inj (hx_inj hab)
        dsimp only [idx] at heq; split_ifs at heq <;> exact Fin.ext (by omega)
  have hx_eq : ∀ (a b : ℕ) (ha : a < c) (hb : b < c), a = b → x ⟨a, ha⟩ = x ⟨b, hb⟩ :=
    fun _ _ _ _ h => congrArg x (Fin.ext h)
  have hx_con : ∀ (a : ℕ) (ha : a + 1 < c), G.Adj (x ⟨a, by omega⟩) (x ⟨a + 1, ha⟩) :=
    fun a ha => (show (⟨(a + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = ⟨a + 1, ha⟩
      from Fin.ext (Nat.mod_eq_of_lt ha)) ▸ hx_adj ⟨a, by omega⟩
  have hf_adj : ∀ t : Fin m,
      G.Adj (f t) (f ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases h0 : t.val = 0
    · have hm : (t.val + 1) % m = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega),
        dif_neg (show t.val ≠ s + j + 1 by omega), hm, dif_pos (show 1 ≤ 1 ∧ 1 ≤ s by omega)]
      rw [hx_eq _ 0 _ (by omega) (by dsimp only [idx]; split_ifs <;> omega)]; exact h0r
    · by_cases hs1 : t.val < s
      · have hm : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [f, dif_pos (show 1 ≤ t.val ∧ t.val ≤ s by omega), hm,
          dif_pos (show 1 ≤ t.val + 1 ∧ t.val + 1 ≤ s by omega)]
        rw [show (⟨t.val + 1 - 1, by omega⟩ : Fin s) = ⟨(t.val - 1) + 1, by omega⟩ from
          Fin.ext (show t.val + 1 - 1 = t.val - 1 + 1 by omega)]
        exact hr_adj (t.val - 1) (by omega)
      · by_cases hs2 : t.val = s
        · have hm : (t.val + 1) % m = s + 1 := by rw [hs2]; exact Nat.mod_eq_of_lt (by omega)
          simp only [f, dif_pos (show 1 ≤ t.val ∧ t.val ≤ s by omega), hm,
            dif_neg (show ¬ (1 ≤ s + 1 ∧ s + 1 ≤ s) by omega),
            dif_neg (show s + 1 ≠ s + j + 1 by omega)]
          rw [show (⟨t.val - 1, by omega⟩ : Fin s) = ⟨s - 1, by omega⟩ from
              Fin.ext (show t.val - 1 = s - 1 by omega),
            hx_eq (idx (s + 1)) j _ (by omega) (by
              dsimp only [idx]
              rw [if_neg (Nat.succ_ne_zero s),
                if_pos (add_le_add le_rfl (Nat.le_of_succ_le hj)),
                show s + j + 1 = j + (s + 1) by ring, Nat.add_sub_cancel])]
          exact hrj
        · by_cases h1 : t.val < s + j
          · have hm : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega),
              dif_neg (show t.val ≠ s + j + 1 by omega), hm,
              dif_neg (show ¬ (1 ≤ t.val + 1 ∧ t.val + 1 ≤ s) by omega),
              dif_neg (show t.val + 1 ≠ s + j + 1 by omega)]
            rw [hx_eq (idx t.val) ((s + j - t.val) + 1) _ (by omega)
                (by dsimp only [idx]; split_ifs <;> omega),
              hx_eq (idx (t.val + 1)) (s + j - t.val) _ (by omega) (by
                dsimp only [idx]
                rw [if_neg (Nat.succ_ne_zero t.val), if_pos (Nat.succ_le_of_lt h1),
                  Nat.add_comm t.val 1, ← Nat.sub_sub, Nat.add_sub_cancel])]
            exact (hx_con (s + j - t.val) (by omega)).symm
          · by_cases h1e : t.val = s + j
            · have hm : (t.val + 1) % m = s + j + 1 := by rw [h1e]; exact Nat.mod_eq_of_lt (by omega)
              simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega),
                dif_neg (show t.val ≠ s + j + 1 by omega), hm,
                dif_neg (show ¬ (1 ≤ s + j + 1 ∧ s + j + 1 ≤ s) by omega)]
              rw [hx_eq (idx t.val) 1 _ (by omega) (by dsimp only [idx]; split_ifs <;> omega)]
              exact hz1
            · by_cases hzt : t.val = s + j + 1
              · have hm : (t.val + 1) % m = s + j + 2 := by rw [hzt]; exact Nat.mod_eq_of_lt (by omega)
                simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega), dif_pos hzt, hm,
                  dif_neg (show ¬ (1 ≤ s + j + 2 ∧ s + j + 2 ≤ s) by omega),
                  dif_neg (show s + j + 2 ≠ s + j + 1 by omega)]
                rw [hx_eq (idx (s + j + 2)) (j + 1) _ (by omega)
                  (by dsimp only [idx]; split_ifs <;> omega)]
                exact hz2.symm
              · by_cases h2 : t.val + 1 < m
                · have hm : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt h2
                  simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega),
                    dif_neg hzt, hm, dif_neg (show ¬ (1 ≤ t.val + 1 ∧ t.val + 1 ≤ s) by omega),
                    dif_neg (show t.val + 1 ≠ s + j + 1 by omega)]
                  rw [hx_eq (idx t.val) (t.val - s - 1) _ (by omega)
                      (by dsimp only [idx]; split_ifs <;> omega),
                    hx_eq (idx (t.val + 1)) (t.val - s - 1 + 1) _ (by omega)
                      (by dsimp only [idx]; split_ifs <;> omega)]
                  exact hx_con _ (by omega)
                · have hm : (t.val + 1) % m = 0 := by
                    rw [show t.val + 1 = m by omega]; exact Nat.mod_self m
                  simp only [f, dif_neg (show ¬ (1 ≤ t.val ∧ t.val ≤ s) by omega),
                    dif_neg hzt, hm, dif_neg (show ¬ (1 ≤ 0 ∧ 0 ≤ s) by omega),
                    dif_neg (show 0 ≠ s + j + 1 by omega)]
                  rw [hx_eq (idx t.val) (c - 1) _ (by omega)
                      (by dsimp only [idx]; split_ifs <;> omega),
                    hx_eq (idx 0) 0 _ (by omega) rfl]
                  exact (show (⟨(c - 1 + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
                    ⟨0, by omega⟩ from Fin.ext (show (c - 1 + 1) % c = 0 by
                      rw [show c - 1 + 1 = c by omega]; exact Nat.mod_self c)) ▸
                    hx_adj ⟨c - 1, by omega⟩
  obtain ⟨_, W, hW, hW_len⟩ := blc_cycle_of_fun (by omega) f hf_inj hf_adj
  have hle := blc_cycle_length_le_circumference hW
  omega

private lemma blc2_two_matching {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {A B : Finset α} (hAc : 2 ≤ A.card) (hBc : 2 ≤ B.card)
    (hA : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b) (hB : ∀ b ∈ B, ∃ a ∈ A, G.Adj a b) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ := by
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b₁, hb₁, ha1b1⟩ := hA a₁ ha₁
  obtain ⟨b₂, hb₂m⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb₁]; omega :
    0 < (B.erase b₁).card)
  have hb2_ne : b₂ ≠ b₁ := Finset.ne_of_mem_erase hb₂m
  have hb₂ : b₂ ∈ B := Finset.mem_of_mem_erase hb₂m
  obtain ⟨a', ha', ha'b2⟩ := hB b₂ hb₂
  by_cases ha'1 : a' = a₁
  · rw [ha'1] at ha'b2
    obtain ⟨a₂, ha₂m⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha₁]; omega :
      0 < (A.erase a₁).card)
    have ha2_ne : a₂ ≠ a₁ := Finset.ne_of_mem_erase ha₂m
    have ha₂ : a₂ ∈ A := Finset.mem_of_mem_erase ha₂m
    obtain ⟨b', hb', ha2b'⟩ := hA a₂ ha₂
    by_cases hb'1 : b' = b₁
    · rw [hb'1] at ha2b'
      exact ⟨a₁, ha₁, a₂, ha₂, b₂, hb₂, b₁, hb₁, ha2_ne.symm, hb2_ne, ha'b2, ha2b'⟩
    · exact ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b', hb', ha2_ne.symm, Ne.symm hb'1, ha1b1, ha2b'⟩
  · exact ⟨a₁, ha₁, a', ha', b₁, hb₁, b₂, hb₂, Ne.symm ha'1, hb2_ne.symm, ha1b1, ha'b2⟩

private lemma blc2_path_of_reachable {α : Type*} {H : SimpleGraph α} {u v : α}
    (h : H.Reachable u v) :
    ∃ s : ℕ, ∃ hs : 1 ≤ s, ∃ f : Fin s → α, Function.Injective f ∧
      f ⟨0, hs⟩ = u ∧ f ⟨s - 1, by omega⟩ = v ∧
      ∀ (t : ℕ) (ht : t + 1 < s), H.Adj (f ⟨t, by omega⟩) (f ⟨t + 1, ht⟩) := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  refine ⟨p.length + 1, Nat.succ_pos _,
    fun i => p.support[i.val]'(by rw [SimpleGraph.Walk.length_support]; exact i.isLt),
    fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp hij),
    blc_walk_support_head p, blc_walk_support_last p,
    fun t ht => blc_walk_support_adj p t (by rw [SimpleGraph.Walk.length_support]; exact ht)⟩

private lemma blc2_telescope (f : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, f i ≤ f (i + 1)) →
      ∑ i ∈ Finset.range k, (f (i + 1) - f i) = f k - f 0 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hmono
    have h0k : f 0 ≤ f k := by
      clear ih
      induction k with
      | zero => exact le_rfl
      | succ m ihm => exact le_trans (ihm fun i hi => hmono i (by omega)) (hmono m (by omega))
    have hkk1 := hmono k (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ, ih fun i hi => hmono i (by omega)]
    omega

private lemma blc2_cyclic_transition {s : ℕ} (hs : 1 ≤ s) (P : Fin s → Prop)
    {m₀ m₁ : Fin s} (h0 : P m₀) (h1 : ¬ P m₁) :
    ∃ m : Fin s, P m ∧ ¬ P ⟨(m.val + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
  by_contra hall
  push Not at hall
  have hstep : ∀ d : ℕ, P ⟨(m₀.val + d) % s, Nat.mod_lt _ (by omega)⟩ := by
    intro d
    induction d with
    | zero =>
      have : (⟨(m₀.val + 0) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = m₀ :=
        Fin.ext (show (m₀.val + 0) % s = m₀.val by simp [Nat.mod_eq_of_lt m₀.isLt])
      rwa [this]
    | succ d ih =>
      have h := hall ⟨(m₀.val + d) % s, Nat.mod_lt _ (by omega)⟩ ih
      have hmod : ((m₀.val + d) % s + 1) % s = (m₀.val + (d + 1)) % s := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
      exact (show (⟨((m₀.val + d) % s + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
        ⟨(m₀.val + (d + 1)) % s, Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod) ▸ h
  have hfin : (⟨(m₀.val + (m₁.val + s - m₀.val)) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = m₁ :=
    Fin.ext (show (m₀.val + (m₁.val + s - m₀.val)) % s = m₁.val by
      rw [show m₀.val + (m₁.val + s - m₀.val) = m₁.val + s by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt m₁.isLt])
  exact h1 (hfin ▸ hstep (m₁.val + s - m₀.val))

private lemma blc2_gap_sum {c s : ℕ} (hs : 2 ≤ s) (p : Fin s → Fin c)
    (hmono : ∀ i j : Fin s, i.val < j.val → (p i).val < (p j).val) :
    ∑ m : Fin s, blc2_fwdDist c (p m) (p ⟨(m.val + 1) % s, Nat.mod_lt _ (by omega)⟩) = c := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have h0_lt : 0 < s' + 1 := by omega
  have hlast_ge : (p ⟨0, h0_lt⟩).val ≤ (p ⟨s', Nat.lt_succ_self s'⟩).val :=
    (hmono ⟨0, h0_lt⟩ ⟨s', Nat.lt_succ_self s'⟩ (show 0 < s' by omega)).le
  have hlast_lt : (p ⟨s', Nat.lt_succ_self s'⟩).val < c := (p _).isLt
  rw [Fin.sum_univ_castSucc]
  have htail : blc2_fwdDist c (p (Fin.last s'))
      (p ⟨((Fin.last s').val + 1) % (s' + 1), Nat.mod_lt _ (by omega)⟩) =
      c + (p ⟨0, h0_lt⟩).val - (p ⟨s', Nat.lt_succ_self s'⟩).val := by
    have hfin0 : (⟨((Fin.last s').val + 1) % (s' + 1), Nat.mod_lt _ (by omega)⟩ :
        Fin (s' + 1)) = ⟨0, h0_lt⟩ := Fin.ext (Nat.mod_self _)
    rw [hfin0]; dsimp only [blc2_fwdDist, Fin.last]; rw [if_neg (by omega)]
  let f : ℕ → ℕ := fun i => if hi : i < s' + 1 then (p ⟨i, hi⟩).val else 0
  have hinit : ∑ i : Fin s',
      blc2_fwdDist c (p i.castSucc)
        (p ⟨(i.castSucc.val + 1) % (s' + 1), Nat.mod_lt _ (by omega)⟩) =
      ∑ i ∈ Finset.range s', (f (i + 1) - f i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfin : (⟨(i.castSucc.val + 1) % (s' + 1), Nat.mod_lt _ (by omega)⟩ : Fin (s' + 1)) =
        ⟨i.val + 1, by omega⟩ :=
      Fin.ext (show (i.val + 1) % (s' + 1) = i.val + 1 from Nat.mod_eq_of_lt (by omega))
    rw [hfin]; dsimp only [blc2_fwdDist, f]
    rw [if_pos (hmono i.castSucc ⟨i.val + 1, by omega⟩ (by simp)),
      dif_pos (by omega), dif_pos (by omega)]
    rfl
  have htel := blc2_telescope f s' fun i hi => by
    dsimp only [f]; rw [dif_pos (by omega), dif_pos (by omega)]
    exact (hmono ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (show i < i + 1 by omega)).le
  rw [htail, hinit, htel]; dsimp only [f]
  rw [dif_pos (Nat.lt_succ_self s'), dif_pos h0_lt]; omega
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bondy_conjecture.variants.two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 2) (hd : ((Fintype.card V : ℝ) + 2) / 3 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length + 1 ≤ 2 := by
  have _ : Nonempty (DecidableEq V) := ⟨inferInstance⟩
  have _ := hP
  classical
  by_contra hgt
  set n := Fintype.card V
  set c := C.length
  set δ := G.minDegree
  have hc3 : 3 ≤ c := hC.three_le_length
  have hcirc : G.circumference = c := hlong.symm
  have hd_nat : n + 2 ≤ 3 * δ := by
    have hr : (n : ℝ) + 2 ≤ 3 * (δ : ℝ) := by linarith only [hd]
    exact_mod_cast hr
  have hedge : ∃ w₀ w₁ : offWalk C, w₀ ≠ w₁ ∧ G.Adj w₀.1 w₁.1 := by
    cases P with
    | nil => simp at hgt
    | @cons _ w₁ _ hw _ => exact ⟨u, w₁, fun h => G.loopless.irrefl u.1 (h ▸ hw), hw⟩
  obtain ⟨w₀, w₁, hw_ne, hw_adj⟩ := hedge
  obtain ⟨x, hx_inj, hx_adj, hx_mem⟩ := blc_fun_of_cycle hC
  have hC_card : C.support.toFinset.card = c := by
    have himg : Finset.univ.image x = C.support.toFinset := by ext z; simp [hx_mem]
    rw [← himg, Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  let H : Finset V := Finset.univ.filter (fun z =>
    ∃ hz : z ∈ offWalk C, (G.induce (offWalk C)).Reachable w₀ ⟨z, hz⟩)
  have hw0_H : w₀.1 ∈ H := by
    rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, w₀.2, SimpleGraph.Reachable.refl w₀⟩
  have hw1_H : w₁.1 ∈ H := by
    rw [@Finset.mem_filter]
    exact ⟨Finset.mem_univ _, w₁.2, (show (G.induce (offWalk C)).Adj w₀ w₁ from hw_adj).reachable⟩
  have hH_card2 : 2 ≤ H.card := by
    have hsub : ({w₀.1, w₁.1} : Finset V) ⊆ H := fun z hz => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hne1 : w₀.1 ≠ w₁.1 := fun h => hw_ne (Subtype.ext h)
    have := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem (by simp [hne1]), Finset.card_singleton] at this
  have hH_off : ∀ z ∈ H, z ∉ C.support := fun z hz => by
    rw [@Finset.mem_filter] at hz; exact hz.2.1
  have hH_closed : ∀ y ∈ H, ∀ z : V, z ∉ C.support → G.Adj y z → z ∈ H := by
    intro y hy z hz hyz
    rw [@Finset.mem_filter] at hy ⊢
    obtain ⟨hyo, hry⟩ := hy.2
    exact ⟨Finset.mem_univ _, hz,
      hry.trans (show (G.induce (offWalk C)).Adj ⟨y, hyo⟩ ⟨z, hz⟩ from hyz).reachable⟩
  have hH_reach : ∀ y₁ ∈ H, ∀ y₂ ∈ H,
      ∃ s : ℕ, ∃ hs : 1 ≤ s, ∃ r : Fin s → V, Function.Injective r ∧
        (∀ t : Fin s, r t ∈ H) ∧ r ⟨0, hs⟩ = y₁ ∧ r ⟨s - 1, by omega⟩ = y₂ ∧
        ∀ (t : ℕ) (ht : t + 1 < s), G.Adj (r ⟨t, by omega⟩) (r ⟨t + 1, ht⟩) := by
    intro y₁ hy₁ y₂ hy₂
    have hy1' := hy₁; have hy2' := hy₂
    rw [@Finset.mem_filter] at hy1' hy2'
    obtain ⟨_, hr1⟩ := hy1'.2; obtain ⟨_, hr2⟩ := hy2'.2
    obtain ⟨s, hs, r', hr'_inj, hr'0, hr'last, hr'_adj⟩ :=
      blc2_path_of_reachable (hr1.symm.trans hr2)
    have hr'_H : ∀ t : Fin s, (r' t).1 ∈ H := fun t => by
      have hind : ∀ (m : ℕ) (hm : m < s), (r' ⟨m, hm⟩).1 ∈ H := by
        intro m; induction m with
        | zero => intro _; simpa [hr'0] using hy₁
        | succ m ihm => intro hm; exact hH_closed _ (ihm (by omega)) _ (r' ⟨m + 1, hm⟩).2 (hr'_adj m hm)
      exact hind t.val t.isLt
    refine ⟨s, hs, fun t => (r' t).1, fun a b hab => hr'_inj (Subtype.ext hab),
      hr'_H, congrArg Subtype.val hr'0, congrArg Subtype.val hr'last, hr'_adj⟩
  let AttC : Finset V := C.support.toFinset.filter (fun z => ∃ y ∈ H, G.Adj z y)
  let AttH : Finset V := H.filter (fun y => ∃ z ∈ C.support, G.Adj z y)
  have hAttC_2 : 2 ≤ AttC.card := by
    by_contra hlt
    have hconnA := hG.2 AttC (by omega)
    have hdiff : 0 < (C.support.toFinset \ AttC).card := by
      have := Finset.card_sdiff_add_card_inter C.support.toFinset AttC
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := C.support.toFinset) (s₂ := AttC))
      omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hdiff
    rw [Finset.mem_sdiff, List.mem_toFinset] at hx₀
    have hw0_nA : w₀.1 ∉ (AttC : Set V) := fun h => by
      rw [Finset.mem_coe, @Finset.mem_filter, List.mem_toFinset] at h; exact w₀.2 h.1
    obtain ⟨q⟩ := hconnA ⟨w₀.1, hw0_nA⟩ ⟨x₀, hx₀.2⟩
    have hstay : ∀ {p₁ p₂ : ↑((AttC : Set V)ᶜ)}
        (w : (G.induce ((AttC : Set V)ᶜ)).Walk p₁ p₂), p₁.1 ∈ H → p₂.1 ∈ H := by
      intro p₁ p₂ w; induction w with
      | nil => exact id
      | @cons q₁ q₂ _ hq _ ih =>
        intro hq1; apply ih
        by_cases hq2C : q₂.1 ∈ C.support
        · exfalso; apply q₂.2; rw [Finset.mem_coe, @Finset.mem_filter, List.mem_toFinset]
          exact ⟨hq2C, q₁.1, hq1, (show G.Adj q₁.1 q₂.1 from hq).symm⟩
        · exact hH_closed q₁.1 hq1 q₂.1 hq2C hq
    exact hH_off x₀ (hstay q hw0_H) hx₀.1
  have hAttH_2 : 2 ≤ AttH.card := by
    by_contra hlt
    have hconnB := hG.2 AttH (by omega)
    have hdiff : 0 < (H \ AttH).card := by
      have := Finset.card_sdiff_add_card_inter H AttH
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := H) (s₂ := AttH))
      omega
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hdiff
    rw [Finset.mem_sdiff] at hy₀
    have ha_nB : a ∉ (AttH : Set V) := fun h => by
      rw [Finset.mem_coe, @Finset.mem_filter] at h; exact hH_off a h.1 C.start_mem_support
    obtain ⟨q⟩ := hconnB ⟨y₀, hy₀.2⟩ ⟨a, ha_nB⟩
    have hstay : ∀ {p₁ p₂ : ↑((AttH : Set V)ᶜ)}
        (w : (G.induce ((AttH : Set V)ᶜ)).Walk p₁ p₂), p₁.1 ∈ H → p₂.1 ∈ H := by
      intro p₁ p₂ w; induction w with
      | nil => exact id
      | @cons q₁ q₂ _ hq _ ih =>
        intro hq1; apply ih
        by_cases hq2C : q₂.1 ∈ C.support
        · exfalso; apply q₁.2; rw [Finset.mem_coe, @Finset.mem_filter]
          exact ⟨hq1, q₂.1, hq2C, (show G.Adj q₁.1 q₂.1 from hq).symm⟩
        · exact hH_closed q₁.1 hq1 q₂.1 hq2C hq
    exact hH_off a (hstay q hy₀.1) C.start_mem_support
  obtain ⟨a₁, ha₁, a₂, ha₂, y₁, hy₁, y₂, hy₂, ha_ne, hy_ne, ha1y1, ha2y2⟩ :=
    blc2_two_matching hAttC_2 hAttH_2
      (fun z hz => by
        rw [@Finset.mem_filter, List.mem_toFinset] at hz
        obtain ⟨y, hy, hzy⟩ := hz.2
        exact ⟨y, by rw [@Finset.mem_filter]; exact ⟨hy, z, hz.1, hzy⟩, hzy⟩)
      (fun y hy => by
        rw [@Finset.mem_filter] at hy
        obtain ⟨z, hz, hzy⟩ := hy.2
        exact ⟨z, by rw [@Finset.mem_filter, List.mem_toFinset]; exact ⟨hz, y, hy.1, hzy⟩, hzy⟩)
  have hy1H : y₁ ∈ H := by rw [@Finset.mem_filter] at hy₁; exact hy₁.1
  have hy2H : y₂ ∈ H := by rw [@Finset.mem_filter] at hy₂; exact hy₂.1
  obtain ⟨ia, rfl⟩ := (hx_mem a₁).mp (by rw [@Finset.mem_filter, List.mem_toFinset] at ha₁; exact ha₁.1)
  obtain ⟨ib, rfl⟩ := (hx_mem a₂).mp (by rw [@Finset.mem_filter, List.mem_toFinset] at ha₂; exact ha₂.1)
  let xr : Fin c → V := fun i => x ⟨(i.val + ia.val) % c, Nat.mod_lt _ (by omega)⟩
  have hxr_inj : Function.Injective xr := fun i₁ i₂ h => by
    have hmod : (i₁.val + ia.val) % c = (i₂.val + ia.val) % c := Fin.mk.inj (hx_inj h)
    exact Fin.ext (blc2_add_mod_inj i₁.isLt i₂.isLt (by simpa [add_comm] using hmod))
  have hxr_adj : ∀ i : Fin c,
      G.Adj (xr i) (xr ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩) := fun i =>
    blc2_mod_step (by omega) hx_adj _ _ (by
      rw [Nat.add_mod ((i.val + 1) % c), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega)
  have hxr_mem : ∀ z : V, z ∈ C.support ↔ ∃ i : Fin c, xr i = z := fun z => by
    rw [hx_mem]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨(k.val + c - ia.val) % c, Nat.mod_lt _ (by omega)⟩, congrArg x (Fin.ext ?_)⟩
      change ((k.val + c - ia.val) % c + ia.val) % c = k.val
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show k.val + c - ia.val + ia.val = k.val + c by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  let j := blc2_fwdDist c ia ib
  have hia_ne_ib : ia ≠ ib := fun h => ha_ne (congrArg x h)
  have hj_pos : 1 ≤ j := by
    have : ia.val ≠ ib.val := fun h => hia_ne_ib (Fin.ext h)
    dsimp only [j, blc2_fwdDist]; split_ifs <;> omega
  have hj_lt : j < c := by dsimp only [j, blc2_fwdDist]; split_ifs <;> omega
  have hxr0 : xr ⟨0, by omega⟩ = x ia :=
    congrArg x (Fin.ext (show (0 + ia.val) % c = ia.val by
      rw [zero_add]; exact Nat.mod_eq_of_lt ia.isLt))
  have hxrj : xr ⟨j, hj_lt⟩ = x ib := congrArg x (Fin.ext (show (j + ia.val) % c = ib.val by
    dsimp only [j, blc2_fwdDist]
    by_cases hlt : ia.val < ib.val
    · rw [if_pos hlt, show ib.val - ia.val + ia.val = ib.val by omega, Nat.mod_eq_of_lt ib.isLt]
    · rw [if_neg hlt, show c + ib.val - ia.val + ia.val = ib.val + c by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ib.isLt]))
  obtain ⟨s, hs, r, hr_inj, hr_H, hr0, hrlast, hr_adj⟩ := hH_reach y₁ hy1H y₂ hy2H
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have : r ⟨0, hs⟩ = r ⟨s - 1, by omega⟩ := congrArg r (Fin.ext (show 0 = s - 1 by omega))
    exact hy_ne (hr0.symm.trans (this.trans hrlast))
  have hr_disj : ∀ (t : Fin s) (b : Fin c), r t ≠ xr b := fun t b h =>
    hH_off (r t) (hr_H t) ((hxr_mem _).mpr ⟨b, h.symm⟩)
  have h0r : G.Adj (xr ⟨0, by omega⟩) (r ⟨0, hs⟩) := by rw [hxr0, hr0]; exact ha1y1
  have hrj : G.Adj (r ⟨s - 1, by omega⟩) (xr ⟨j, hj_lt⟩) := by
    rw [hrlast, hxrj]; exact ha2y2.symm
  have hj_ge2 : 2 ≤ j := by
    have hsp := blc2_splice_bound hc3 hs hcirc hxr_inj hxr_adj hr_inj hr_adj hr_disj
      (i := ⟨0, by omega⟩) (j := ⟨j, hj_lt⟩) (fun h => by have := Fin.mk.inj h; omega) h0r hrj
    dsimp only [blc2_fwdDist] at hsp; rw [if_pos (by omega)] at hsp; omega
  have hjc : j + 2 ≤ c := by
    let rrev : Fin s → V := fun t => r ⟨s - 1 - t.val, by omega⟩
    have hsp := blc2_splice_bound hc3 hs hcirc hxr_inj hxr_adj
      (r := rrev) (fun a b h => Fin.ext (by have := Fin.mk.inj (hr_inj h); omega))
      (fun t ht => by
        dsimp only [rrev]
        rw [show (⟨s - 1 - t, by omega⟩ : Fin s) = ⟨(s - 2 - t) + 1, by omega⟩ from
            Fin.ext (show s - 1 - t = s - 2 - t + 1 by omega),
          show (⟨s - 1 - (t + 1), by omega⟩ : Fin s) = ⟨s - 2 - t, by omega⟩ from
            Fin.ext (show s - 1 - (t + 1) = s - 2 - t by omega)]
        exact (hr_adj (s - 2 - t) (by omega)).symm)
      (fun t b => hr_disj _ b)
      (i := ⟨j, hj_lt⟩) (j := ⟨0, by omega⟩) (fun h => by have := Fin.mk.inj h; omega)
      (by dsimp only [rrev]; simpa using hrj.symm)
      (by dsimp only [rrev]
          rw [show (⟨s - 1 - (s - 1), by omega⟩ : Fin s) = ⟨0, hs⟩ from
            Fin.ext (show s - 1 - (s - 1) = 0 by omega)]
          exact h0r.symm)
    dsimp only [blc2_fwdDist] at hsp; rw [if_neg (by omega)] at hsp; omega
  let u₁ := xr ⟨1, by omega⟩
  let u₂ := xr ⟨j + 1, by omega⟩
  have hu1_noH : ∀ y ∈ H, ¬ G.Adj u₁ y := fun y hy hadj => by
    obtain ⟨t, ht, p, hp_inj, hp_H, hp0, hplast, hp_adj⟩ := hH_reach y₁ hy1H y hy
    have hsp := blc2_splice_bound hc3 ht hcirc hxr_inj hxr_adj hp_inj hp_adj
      (fun a b h => hH_off _ (hp_H a) ((hxr_mem _).mpr ⟨b, h.symm⟩))
      (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (fun h => by have := Fin.mk.inj h; omega)
      (by rw [hxr0, hp0]; exact ha1y1) (by rw [hplast]; exact hadj.symm)
    dsimp only [blc2_fwdDist] at hsp; rw [if_pos (by omega)] at hsp; omega
  have hu2_noH : ∀ y ∈ H, ¬ G.Adj u₂ y := fun y hy hadj => by
    obtain ⟨t, ht, p, hp_inj, hp_H, hp0, hplast, hp_adj⟩ := hH_reach y₂ hy2H y hy
    have hsp := blc2_splice_bound hc3 ht hcirc hxr_inj hxr_adj hp_inj hp_adj
      (fun a b h => hH_off _ (hp_H a) ((hxr_mem _).mpr ⟨b, h.symm⟩))
      (i := ⟨j, hj_lt⟩) (j := ⟨j + 1, by omega⟩) (fun h => by have := Fin.mk.inj h; omega)
      (by rw [hxrj, hp0]; exact ha2y2) (by rw [hplast]; exact hadj.symm)
    dsimp only [blc2_fwdDist] at hsp; rw [if_pos (by omega)] at hsp; omega
  have hH_le : H.card + 2 ≤ δ := by
    let N1C := Finset.univ.filter (fun i : Fin c => G.Adj u₁ (xr i))
    let N2C := Finset.univ.filter (fun i : Fin c => G.Adj u₂ (xr i))
    have hN1C_eq : N1C.card = (G.neighborFinset u₁ ∩ C.support.toFinset).card := by
      have himg : N1C.image xr = G.neighborFinset u₁ ∩ C.support.toFinset := by
        ext z; rw [Finset.mem_image, Finset.mem_inter, blc_mem_nbr, List.mem_toFinset, hxr_mem]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ ⟨(by rw [@Finset.mem_filter] at hi; exact hi.2), i, rfl⟩,
          fun ⟨hdj, i, heq⟩ => ⟨i, by rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, heq.symm ▸ hdj⟩, heq⟩⟩
      rw [← himg, Finset.card_image_of_injective _ hxr_inj]
    have hN2C_eq : N2C.card = (G.neighborFinset u₂ ∩ C.support.toFinset).card := by
      have himg : N2C.image xr = G.neighborFinset u₂ ∩ C.support.toFinset := by
        ext z; rw [Finset.mem_image, Finset.mem_inter, blc_mem_nbr, List.mem_toFinset, hxr_mem]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ ⟨(by rw [@Finset.mem_filter] at hi; exact hi.2), i, rfl⟩,
          fun ⟨hdj, i, heq⟩ => ⟨i, by rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, heq.symm ▸ hdj⟩, heq⟩⟩
      rw [← himg, Finset.card_image_of_injective _ hxr_inj]
    let I₁ := Finset.Ico 1 j
    let I₂ := Finset.Ico (j + 1) c
    let S₁ := I₁.filter (fun k => ∃ hk : k + 1 < c, G.Adj u₁ (xr ⟨k + 1, hk⟩))
    let T₁ := I₁.filter (fun k => ∃ hk : k < c, G.Adj u₂ (xr ⟨k, hk⟩))
    let S₂ := I₂.filter (fun k => G.Adj u₂ (xr ⟨(k + 1) % c, Nat.mod_lt _ (by omega)⟩))
    let T₂ := I₂.filter (fun k => ∃ hk : k < c, G.Adj u₁ (xr ⟨k, hk⟩))
    have hdisj1 : Disjoint S₁ T₁ := Finset.disjoint_left.mpr fun k hks hkt => by
      rw [@Finset.mem_filter] at hks hkt; rw [Finset.mem_Ico] at hks
      exact blc2_no_cross hs hj_ge2 hjc hks.1.1 hks.1.2 hcirc hxr_inj hxr_adj hr_inj hr_adj
        hr_disj h0r hrj hks.2.2 hkt.2.2
    have hdisj2 : Disjoint S₂ T₂ := Finset.disjoint_left.mpr fun k hks hkt => by
      rw [@Finset.mem_filter] at hks hkt; rw [Finset.mem_Ico] at hks
      let xr' : Fin c → V := fun i => xr ⟨(i.val + j) % c, Nat.mod_lt _ (by omega)⟩
      let rrev : Fin s → V := fun t => r ⟨s - 1 - t.val, by omega⟩
      have hxr'1 : xr' ⟨1, by omega⟩ = u₂ := congrArg xr (Fin.ext
        (show (1 + j) % c = j + 1 by rw [add_comm]; exact Nat.mod_eq_of_lt (by omega)))
      have hxr'j1 : xr' ⟨(c - j) + 1, by omega⟩ = u₁ := congrArg xr (Fin.ext
        (show (c - j + 1 + j) % c = 1 by
          rw [show c - j + 1 + j = 1 + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
      have hxr'k : xr' ⟨k - j, by omega⟩ = xr ⟨k, by omega⟩ := congrArg xr (Fin.ext
        (show (k - j + j) % c = k by rw [show k - j + j = k by omega]; exact Nat.mod_eq_of_lt (by omega)))
      have hxr'k1 : xr' ⟨k - j + 1, by omega⟩ = xr ⟨(k + 1) % c, Nat.mod_lt _ (by omega)⟩ :=
        congrArg xr (Fin.ext (show (k - j + 1 + j) % c = (k + 1) % c by congr 1; omega))
      exact blc2_no_cross (j := c - j) (k := k - j) hs (by omega) (by omega)
        (by omega) (by omega) hcirc (x := xr')
        (fun a b h => Fin.ext (blc2_add_mod_inj a.isLt b.isLt
          (by have := Fin.mk.inj (hxr_inj h); simpa [add_comm] using this)))
        (fun i => blc2_mod_step (by omega) hxr_adj _ _ (by
          rw [Nat.add_mod ((i.val + 1) % c), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega))
        (r := rrev)
        (fun a b h => Fin.ext (by have := Fin.mk.inj (hr_inj h); omega))
        (fun t ht => by
          dsimp only [rrev]
          rw [show (⟨s - 1 - t, by omega⟩ : Fin s) = ⟨(s - 2 - t) + 1, by omega⟩ from
              Fin.ext (show s - 1 - t = s - 2 - t + 1 by omega),
            show (⟨s - 1 - (t + 1), by omega⟩ : Fin s) = ⟨s - 2 - t, by omega⟩ from
              Fin.ext (show s - 1 - (t + 1) = s - 2 - t by omega)]
          exact (hr_adj (s - 2 - t) (by omega)).symm)
        (fun _ _ => hr_disj _ _)
        (by rw [show xr' ⟨0, by omega⟩ = xr ⟨j, hj_lt⟩ from congrArg xr (Fin.ext
              (show (0 + j) % c = j by simp [Nat.mod_eq_of_lt hj_lt]))]; exact hrj.symm)
        (by rw [show xr' ⟨c - j, by omega⟩ = xr ⟨0, by omega⟩ from congrArg xr (Fin.ext
              (show (c - j + j) % c = 0 by rw [show c - j + j = c by omega]; exact Nat.mod_self c)),
              show rrev ⟨s - 1, by omega⟩ = r ⟨0, hs⟩ from congrArg r (Fin.ext
                (show s - 1 - (s - 1) = 0 by omega))]; exact h0r.symm)
        (by rw [hxr'1, hxr'k1]; exact hks.2) (by rw [hxr'j1, hxr'k]; exact hkt.2.2)
    have hsum1 : S₁.card + T₁.card ≤ j - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj1]
      exact le_trans (Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))) (by simp [I₁])
    have hsum2 : S₂.card + T₂.card ≤ c - j - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj2]
      have hle : (S₂ ∪ T₂).card ≤ I₂.card := Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      simp only [I₂, Nat.card_Ico] at hle; omega
    have hN1_le : N1C.card ≤ 1 + S₁.card + T₂.card := by
      have hsub : N1C.image Fin.val ⊆ ({0} ∪ S₁.image (· + 1)) ∪ T₂ := by
        intro q hq; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        rw [@Finset.mem_filter] at hi
        by_cases hi0 : i.val = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hi0]))
        · by_cases hi1 : i.val = 1
          · exfalso
            have hxi : xr i = u₁ := congrArg xr (Fin.ext hi1)
            exact G.loopless.irrefl u₁ (hxi ▸ hi.2)
          · by_cases hij : i.val ≤ j
            · refine Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨i.val - 1, ?_, by omega⟩))
              rw [@Finset.mem_filter, Finset.mem_Ico]
              exact ⟨⟨by omega, by omega⟩, by omega,
                (show (⟨i.val - 1 + 1, by omega⟩ : Fin c) = i from
                  Fin.ext (show i.val - 1 + 1 = i.val by omega)).symm ▸ hi.2⟩
            · refine Finset.mem_union_right _ ?_
              rw [@Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, i.isLt⟩, i.isLt, hi.2⟩
      have hc1 : (N1C.image Fin.val).card = N1C.card :=
        Finset.card_image_of_injective _ Fin.val_injective
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le ({0} ∪ S₁.image (· + 1)) T₂
      have h3 := Finset.card_union_le ({0} : Finset ℕ) (S₁.image (· + 1))
      have h4 := Finset.card_image_le (s := S₁) (f := (· + 1))
      simp only [Finset.card_singleton] at h3; omega
    have hN2_le : N2C.card ≤ 1 + T₁.card + S₂.card := by
      have hsub : N2C.image Fin.val ⊆ ({j} ∪ T₁) ∪ S₂.image (fun k => (k + 1) % c) := by
        intro q hq; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        rw [@Finset.mem_filter] at hi
        by_cases hi0 : i.val = 0
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c - 1, ?_,
            by rw [show c - 1 + 1 = c by omega, Nat.mod_self, hi0]⟩)
          rw [@Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [show (⟨(c - 1 + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = i from
            Fin.ext (show (c - 1 + 1) % c = i.val by
              rw [show c - 1 + 1 = c by omega, Nat.mod_self, hi0])]; exact hi.2
        · by_cases hij : i.val < j
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            rw [@Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, hij⟩, i.isLt, hi.2⟩
          · by_cases hijeq : i.val = j
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hijeq]))
            · by_cases hij1 : i.val = j + 1
              · exfalso
                have hxi : xr i = u₂ := congrArg xr (Fin.ext hij1)
                exact G.loopless.irrefl u₂ (hxi ▸ hi.2)
              · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i.val - 1, ?_,
                  by rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]⟩)
                rw [@Finset.mem_filter, Finset.mem_Ico]
                refine ⟨⟨by omega, by omega⟩, ?_⟩
                rw [show (⟨(i.val - 1 + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = i from
                  Fin.ext (show (i.val - 1 + 1) % c = i.val by
                    rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt])]; exact hi.2
      have hc2 : (N2C.image Fin.val).card = N2C.card :=
        Finset.card_image_of_injective _ Fin.val_injective
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le ({j} ∪ T₁) (S₂.image (fun k => (k + 1) % c))
      have h3 := Finset.card_union_le ({j} : Finset ℕ) T₁
      have h4 := Finset.card_image_le (s := S₂) (f := fun k => (k + 1) % c)
      simp only [Finset.card_singleton] at h3; omega
    let O₁ := G.neighborFinset u₁ \ C.support.toFinset
    let O₂ := G.neighborFinset u₂ \ C.support.toFinset
    have hO_disj : Disjoint O₁ O₂ := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      rw [Finset.mem_sdiff, blc_mem_nbr, List.mem_toFinset] at hz1 hz2
      exact blc2_no_common_off hs hj_ge2 hjc hcirc hxr_inj hxr_adj hr_inj hr_adj hr_disj
        h0r hrj (fun b h => hz1.2 ((hxr_mem z).mpr ⟨b, h.symm⟩))
        (fun t h => hu1_noH (r t) (hr_H t) (h ▸ hz1.1)) hz1.1 hz2.1
    have hO_sub : O₁ ∪ O₂ ⊆ Finset.univ \ (C.support.toFinset ∪ H) := fun z hz => by
      rw [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
      refine ⟨Finset.mem_univ z, fun hmem => ?_⟩
      rw [Finset.mem_union] at hz
      rcases hz with hz1 | hz2
      · rw [Finset.mem_sdiff, blc_mem_nbr, List.mem_toFinset] at hz1
        rcases hmem with hC' | hH'
        · exact hz1.2 hC'
        · exact hu1_noH z hH' hz1.1
      · rw [Finset.mem_sdiff, blc_mem_nbr, List.mem_toFinset] at hz2
        rcases hmem with hC' | hH'
        · exact hz2.2 hC'
        · exact hu2_noH z hH' hz2.1
    have hCH_disj : Disjoint C.support.toFinset H := Finset.disjoint_left.mpr fun z hzC hzH =>
      hH_off z hzH (List.mem_toFinset.mp hzC)
    have hCH_card : (C.support.toFinset ∪ H).card = c + H.card := by
      rw [Finset.card_union_of_disjoint hCH_disj, hC_card]
    have hO_sum : O₁.card + O₂.card + (c + H.card) ≤ n := by
      rw [← Finset.card_union_of_disjoint hO_disj, ← hCH_card]
      have h1 := Finset.card_le_card hO_sub
      have h2 := Finset.card_sdiff_add_card_inter Finset.univ (C.support.toFinset ∪ H)
      rw [Finset.univ_inter, Finset.card_univ] at h2; omega
    have hd1 : δ ≤ N1C.card + O₁.card := by
      rw [hN1C_eq, Finset.card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
      exact G.minDegree_le_degree u₁
    have hd2 : δ ≤ N2C.card + O₂.card := by
      rw [hN2C_eq, Finset.card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
      exact G.minDegree_le_degree u₂
    omega
  let GH := G.induce (H : Set V)
  have hQ0 : BlcHasPath GH 2 := by
    let g : Fin 2 → ↑(H : Set V) := fun t => if t.val = 0 then ⟨w₀.1, hw0_H⟩ else ⟨w₁.1, hw1_H⟩
    refine ⟨g, fun a b hab => ?_, fun i hi => ?_⟩
    · fin_cases a <;> fin_cases b
      · rfl
      · have hv := congrArg Subtype.val hab
        dsimp only [g] at hv; rw [if_pos rfl, if_neg Nat.one_ne_zero] at hv
        exact (hw_ne (Subtype.ext hv)).elim
      · have hv := congrArg Subtype.val hab.symm
        dsimp only [g] at hv; rw [if_pos rfl, if_neg Nat.one_ne_zero] at hv
        exact (hw_ne (Subtype.ext hv)).elim
      · rfl
    · have hi0 : i = 0 := by omega
      subst hi0
      exact hw_adj
  obtain ⟨k, hk2, hkH', ⟨q, hq_inj, hq_adj⟩, hq_max⟩ := blc_exists_longest_path GH hQ0
  have hkH : k ≤ H.card := by simpa [Fintype.card_coe] using hkH'
  have hck_le_n : c + k ≤ n := by
    have hCH_disj : Disjoint C.support.toFinset H := Finset.disjoint_left.mpr fun z hzC hzH =>
      hH_off z hzH (List.mem_toFinset.mp hzC)
    have h := Finset.card_le_univ (C.support.toFinset ∪ H)
    rw [Finset.card_union_of_disjoint hCH_disj, hC_card] at h; omega
  let wL : V := (q ⟨0, by omega⟩).1
  let wR : V := (q ⟨k - 1, by omega⟩).1
  let A₁ : Finset (Fin c) := Finset.univ.filter (fun i => G.Adj wL (x i))
  let A₂ : Finset (Fin c) := Finset.univ.filter (fun i => G.Adj wR (x i))
  let r₀ := δ + 1 - k
  have hr₀_ge3 : 3 ≤ r₀ := by omega
  have hA1_card : r₀ ≤ A₁.card := by
    have hsub : G.neighborFinset wL ⊆
        A₁.image x ∪ (Finset.univ.erase (⟨0, by omega⟩ : Fin k)).image (fun t => (q t).1) := by
      intro z hz; have hadj := blc_mem_nbr.mp hz
      by_cases hzC : z ∈ C.support
      · obtain ⟨i, rfl⟩ := (hx_mem z).mp hzC
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i, by rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
      · have hzH : z ∈ H := hH_closed wL (q ⟨0, by omega⟩).2 z hzC hadj
        obtain ⟨t, ht⟩ := blc_longest_path_head_nbrs (by omega) hq_max hq_inj hq_adj
          (w := ⟨z, hzH⟩) hadj
        have ht0 : t ≠ (⟨0, by omega⟩ : Fin k) := fun h => by
          have hz : wL = z := congrArg Subtype.val (h ▸ ht)
          rw [← hz] at hadj
          exact G.loopless.irrefl wL hadj
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨t, Finset.mem_erase.mpr ⟨ht0, Finset.mem_univ _⟩, congrArg Subtype.val ht⟩)
    have h1 := Finset.card_le_card hsub; rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 := Finset.card_union_le (A₁.image x)
      ((Finset.univ.erase (⟨0, by omega⟩ : Fin k)).image (fun t => (q t).1))
    have h3 : (A₁.image x).card = A₁.card := Finset.card_image_of_injective _ hx_inj
    have h4 : ((Finset.univ.erase (⟨0, by omega⟩ : Fin k)).image (fun t => (q t).1)).card ≤
        k - 1 := le_trans Finset.card_image_le
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
    have := G.minDegree_le_degree wL; omega
  have hA2_card : r₀ ≤ A₂.card := by
    have hsub : G.neighborFinset wR ⊆
        A₂.image x ∪ (Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k)).image (fun t => (q t).1) := by
      intro z hz; have hadj := blc_mem_nbr.mp hz
      by_cases hzC : z ∈ C.support
      · obtain ⟨i, rfl⟩ := (hx_mem z).mp hzC
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i, by rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
      · have hzH : z ∈ H := hH_closed wR (q ⟨k - 1, by omega⟩).2 z hzC hadj
        obtain ⟨t, ht⟩ := blc_longest_path_last_nbrs (by omega) hq_max hq_inj hq_adj
          (w := ⟨z, hzH⟩) hadj
        have htk : t ≠ (⟨k - 1, by omega⟩ : Fin k) := fun h => by
          have hz : wR = z := congrArg Subtype.val (h ▸ ht)
          rw [← hz] at hadj
          exact G.loopless.irrefl wR hadj
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨t, Finset.mem_erase.mpr ⟨htk, Finset.mem_univ _⟩, congrArg Subtype.val ht⟩)
    have h1 := Finset.card_le_card hsub; rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 := Finset.card_union_le (A₂.image x)
      ((Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k)).image (fun t => (q t).1))
    have h3 : (A₂.image x).card = A₂.card := Finset.card_image_of_injective _ hx_inj
    have h4 : ((Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k)).image (fun t => (q t).1)).card ≤
        k - 1 := le_trans Finset.card_image_le
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
    have := G.minDegree_le_degree wR; omega
  have hgap2_1 : ∀ i ∈ A₁, ∀ j ∈ A₁, i ≠ j → 2 ≤ blc2_fwdDist c i j := fun i hi j hj hij => by
    rw [@Finset.mem_filter] at hi hj
    exact blc2_splice_bound hc3 (le_refl 1) hcirc hx_inj hx_adj
      (r := fun _ : Fin 1 => wL) (fun a b _ => Subsingleton.elim a b)
      (fun _ ht => by omega) (fun _ b h => hH_off wL (q _).2 ((hx_mem _).mpr ⟨b, h.symm⟩))
      hij hi.2.symm hj.2
  have hgap2_2 : ∀ i ∈ A₂, ∀ j ∈ A₂, i ≠ j → 2 ≤ blc2_fwdDist c i j := fun i hi j hj hij => by
    rw [@Finset.mem_filter] at hi hj
    exact blc2_splice_bound hc3 (le_refl 1) hcirc hx_inj hx_adj
      (r := fun _ : Fin 1 => wR) (fun a b _ => Subsingleton.elim a b)
      (fun _ ht => by omega) (fun _ b h => hH_off wR (q _).2 ((hx_mem _).mpr ⟨b, h.symm⟩))
      hij hi.2.symm hj.2
  have hgapk_12 : ∀ i ∈ A₁, ∀ j ∈ A₂, i ≠ j → k + 1 ≤ blc2_fwdDist c i j := fun i hi j hj hij => by
    rw [@Finset.mem_filter] at hi hj
    exact blc2_splice_bound hc3 (by omega) hcirc hx_inj hx_adj
      (r := fun t : Fin k => (q t).1) (fun a b h => hq_inj (Subtype.ext h))
      hq_adj (fun t b h => hH_off _ (q t).2 ((hx_mem _).mpr ⟨b, h.symm⟩))
      hij hi.2.symm hj.2
  have hgapk_21 : ∀ i ∈ A₂, ∀ j ∈ A₁, i ≠ j → k + 1 ≤ blc2_fwdDist c i j := fun i hi j hj hij => by
    rw [@Finset.mem_filter] at hi hj
    let qrev : Fin k → V := fun t => (q ⟨k - 1 - t.val, by omega⟩).1
    exact blc2_splice_bound hc3 (by omega) hcirc hx_inj hx_adj
      (r := qrev) (fun a b h => Fin.ext (by have := Fin.mk.inj (hq_inj (Subtype.ext h)); omega))
      (fun t ht => by
        dsimp only [qrev]
        rw [show (⟨k - 1 - t, by omega⟩ : Fin k) = ⟨(k - 2 - t) + 1, by omega⟩ from
            Fin.ext (show k - 1 - t = k - 2 - t + 1 by omega),
          show (⟨k - 1 - (t + 1), by omega⟩ : Fin k) = ⟨k - 2 - t, by omega⟩ from
            Fin.ext (show k - 1 - (t + 1) = k - 2 - t by omega)]
        exact (hq_adj (k - 2 - t) (by omega)).symm)
      (fun _ b h => hH_off _ (q _).2 ((hx_mem _).mpr ⟨b, h.symm⟩))
      hij (by dsimp only [qrev]; simpa [wR] using hi.2.symm)
      (by dsimp only [qrev]
          rw [show (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = ⟨0, by omega⟩ from
            Fin.ext (show k - 1 - (k - 1) = 0 by omega)]
          exact hj.2)
  let U : Finset (Fin c) := A₁ ∪ A₂
  let lU : List (Fin c) := U.val.sort (· ≤ ·)
  let su := U.card
  have hsu_ge3 : 3 ≤ su := le_trans hr₀_ge3 (le_trans hA1_card
    (Finset.card_le_card Finset.subset_union_left))
  have hlU_len : lU.length = su := by simp [lU, su]
  have hlU_nodup : lU.Nodup := by
    rw [← Multiset.coe_nodup]; dsimp only [lU]; rw [Multiset.sort_eq]; exact U.nodup
  have hlU_pw : lU.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  let p : Fin su → Fin c := fun m => lU[m.val]'(by omega)
  have hp_inj : Function.Injective p := fun i j h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hlU_nodup).mp h)
  have hp_mono : ∀ i j : Fin su, i.val < j.val → (p i).val < (p j).val := fun i j hij => by
    have hle : p i ≤ p j := (List.pairwise_iff_getElem.mp hlU_pw) _ _ (by omega) (by omega) hij
    have hne : p i ≠ p j := fun h => by have := congrArg Fin.val (hp_inj h); omega
    exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
  have hp_mem : ∀ z : Fin c, z ∈ U ↔ ∃ m : Fin su, p m = z := fun z => by
    have : z ∈ U ↔ z ∈ lU := by simp [lU]
    rw [this, List.mem_iff_getElem]
    exact ⟨fun ⟨m, hm, heq⟩ => ⟨⟨m, by omega⟩, heq⟩, fun ⟨m, heq⟩ => ⟨m.val, by omega, heq⟩⟩
  let nxt : Fin su → Fin su := fun m => ⟨(m.val + 1) % su, Nat.mod_lt _ (by omega)⟩
  have hnxt_ne : ∀ m : Fin su, p m ≠ p (nxt m) := fun m h => by
    have heq : m.val = (m.val + 1) % su := congrArg Fin.val (hp_inj h)
    by_cases hm : m.val + 1 < su
    · rw [Nat.mod_eq_of_lt hm] at heq; omega
    · rw [show m.val + 1 = su by omega, Nat.mod_self] at heq; omega
  let gap : Fin su → ℕ := fun m => blc2_fwdDist c (p m) (p (nxt m))
  have hgap_sum : ∑ m : Fin su, gap m = c := blc2_gap_sum (by omega) p hp_mono
  have hgap_ge2 : ∀ m : Fin su, 2 ≤ gap m := fun m => by
    have hm1 := (hp_mem (p m)).mpr ⟨m, rfl⟩
    have hm2 := (hp_mem (p (nxt m))).mpr ⟨nxt m, rfl⟩
    rw [Finset.mem_union] at hm1 hm2
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact hgap2_1 _ h1 _ h2 (hnxt_ne m)
    · exact le_trans (by omega) (hgapk_12 _ h1 _ h2 (hnxt_ne m))
    · exact le_trans (by omega) (hgapk_21 _ h1 _ h2 (hnxt_ne m))
    · exact hgap2_2 _ h1 _ h2 (hnxt_ne m)
  let Long : Finset (Fin su) := Finset.univ.filter (fun m => k + 1 ≤ gap m)
  have hc_ge : 2 * su + (k - 1) * Long.card ≤ c := by
    rw [← hgap_sum, ← Finset.sum_add_sum_compl Long gap]
    have hL : (k + 1) * Long.card ≤ ∑ m ∈ Long, gap m := by
      calc (k + 1) * Long.card = ∑ _m ∈ Long, (k + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ Long, gap m := Finset.sum_le_sum fun m hm => by
            rw [@Finset.mem_filter] at hm; exact hm.2
    have hR : 2 * Longᶜ.card ≤ ∑ m ∈ Longᶜ, gap m := by
      calc 2 * Longᶜ.card = ∑ _m ∈ Longᶜ, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ Longᶜ, gap m := Finset.sum_le_sum fun m _ => hgap_ge2 m
    have htot : Long.card + Longᶜ.card = su := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hid : 2 * (Long.card + Longᶜ.card) + (k - 1) * Long.card =
        (k + 1) * Long.card + 2 * Longᶜ.card := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1]
      ring
    omega
  let L0 : Finset (Fin su) := Finset.univ.filter (fun m => p m ∈ A₁ ∩ A₂)
  have hL0_card : L0.card = (A₁ ∩ A₂).card := by
    have himg : L0.image p = A₁ ∩ A₂ := by
      ext z; rw [Finset.mem_image]
      exact ⟨fun ⟨m, hm, heq⟩ => heq ▸ (by rw [@Finset.mem_filter] at hm; exact hm.2),
        fun hz => by
          obtain ⟨m, rfl⟩ := (hp_mem z).mp (Finset.mem_union_left _ (Finset.mem_of_mem_inter_left hz))
          exact ⟨m, by rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, hz⟩, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ hp_inj]
  have hL0_sub : L0 ⊆ Long := fun m hm => by
    rw [@Finset.mem_filter] at hm ⊢; rw [Finset.mem_inter] at hm
    refine ⟨Finset.mem_univ _, ?_⟩
    have h2 := (hp_mem (p (nxt m))).mpr ⟨nxt m, rfl⟩
    rw [Finset.mem_union] at h2
    rcases h2 with h2 | h2
    · exact hgapk_21 _ hm.2.2 _ h2 (hnxt_ne m)
    · exact hgapk_12 _ hm.2.1 _ h2 (hnxt_ne m)
  have htrans1 : (A₁ \ A₂).Nonempty → ∃ m ∈ Long, p m ∈ A₁ \ A₂ := fun ⟨z₁, hz₁⟩ => by
    obtain ⟨m₀, rfl⟩ := (hp_mem z₁).mp (Finset.mem_union_left _ (Finset.mem_sdiff.mp hz₁).1)
    obtain ⟨z₂, hz₂⟩ := Finset.card_pos.mp (by omega : 0 < A₂.card)
    obtain ⟨m₁, rfl⟩ := (hp_mem z₂).mp (Finset.mem_union_right _ hz₂)
    obtain ⟨m, hm, hmn⟩ := blc2_cyclic_transition (by omega)
      (fun m => p m ∈ A₁ \ A₂) hz₁ (fun h => (Finset.mem_sdiff.mp h).2 hz₂)
    have hnxt_A2 : p (nxt m) ∈ A₂ := by
      have hu := (hp_mem (p (nxt m))).mpr ⟨nxt m, rfl⟩; rw [Finset.mem_union] at hu
      rcases hu with h1 | h2
      · by_contra hn2; exact hmn (Finset.mem_sdiff.mpr ⟨h1, hn2⟩)
      · exact h2
    exact ⟨m, by rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _,
      hgapk_12 _ (Finset.mem_sdiff.mp hm).1 _ hnxt_A2 (hnxt_ne m)⟩, hm⟩
  have htrans2 : (A₂ \ A₁).Nonempty → ∃ m ∈ Long, p m ∈ A₂ \ A₁ := fun ⟨z₂, hz₂⟩ => by
    obtain ⟨m₀, rfl⟩ := (hp_mem z₂).mp (Finset.mem_union_right _ (Finset.mem_sdiff.mp hz₂).1)
    obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by omega : 0 < A₁.card)
    obtain ⟨m₁, rfl⟩ := (hp_mem z₁).mp (Finset.mem_union_left _ hz₁)
    obtain ⟨m, hm, hmn⟩ := blc2_cyclic_transition (by omega)
      (fun m => p m ∈ A₂ \ A₁) hz₂ (fun h => (Finset.mem_sdiff.mp h).2 hz₁)
    have hnxt_A1 : p (nxt m) ∈ A₁ := by
      have hu := (hp_mem (p (nxt m))).mpr ⟨nxt m, rfl⟩; rw [Finset.mem_union] at hu
      rcases hu with h1 | h2
      · exact h1
      · by_contra hn1; exact hmn (Finset.mem_sdiff.mpr ⟨h2, hn1⟩)
    exact ⟨m, by rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _,
      hgapk_21 _ (Finset.mem_sdiff.mp hm).1 _ hnxt_A1 (hnxt_ne m)⟩, hm⟩
  set t := (A₁ ∩ A₂).card
  have hsu_eq : su + t = A₁.card + A₂.card := Finset.card_union_add_card_inter A₁ A₂
  have hquad : 3 * δ ≤ (k + 1) * r₀ + k + 1 := by
    obtain ⟨ka, hka⟩ : ∃ ka, k = ka + 2 := ⟨k - 2, by omega⟩
    obtain ⟨rb, hrb⟩ : ∃ rb, r₀ = rb + 2 := ⟨r₀ - 2, by omega⟩
    have hδ : δ = ka + rb + 3 := by omega
    have hid : (k + 1) * r₀ + k + 1 = 3 * δ + ka * rb := by rw [hka, hrb, hδ]; ring
    omega
  have hcontra : ∀ m : ℕ, m ≤ su → m ≤ Long.card → r₀ ≤ m → False := fun m h1 h2 h3 => by
    have hm1 : (k + 1) * r₀ ≤ 2 * m + (k - 1) * m := by
      rw [← add_mul, show 2 + (k - 1) = k + 1 by omega]
      exact Nat.mul_le_mul_left _ h3
    have hm2 : 2 * m + (k - 1) * m ≤ c :=
      le_trans (add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)) hc_ge
    omega
  by_cases h1 : (A₁ \ A₂).Nonempty <;> by_cases h2 : (A₂ \ A₁).Nonempty
  · obtain ⟨m₁, hm1L, hm1⟩ := htrans1 h1
    obtain ⟨m₂, hm2L, hm2⟩ := htrans2 h2
    have hm1_n0 : m₁ ∉ L0 := fun h => by
      rw [@Finset.mem_filter, Finset.mem_inter] at h; exact (Finset.mem_sdiff.mp hm1).2 h.2.2
    have hm2_n0 : m₂ ∉ L0 := fun h => by
      rw [@Finset.mem_filter, Finset.mem_inter] at h; exact (Finset.mem_sdiff.mp hm2).2 h.2.1
    have hm12 : m₁ ≠ m₂ := fun h =>
      (Finset.mem_sdiff.mp hm1).2 (Finset.mem_sdiff.mp (h ▸ hm2)).1
    have hLong : t + 2 ≤ Long.card := by
      have hle := Finset.card_le_card (Finset.insert_subset hm1L (Finset.insert_subset hm2L hL0_sub))
      rwa [Finset.card_insert_of_notMem (by simp [hm12, hm1_n0]),
        Finset.card_insert_of_notMem hm2_n0, hL0_card] at hle
    have hA1_gt : t + 1 ≤ A₁.card := by
      have := Finset.card_sdiff_add_card_inter A₁ A₂; have := Finset.card_pos.mpr h1; omega
    have hA2_gt : t + 1 ≤ A₂.card := by
      have := Finset.card_sdiff_add_card_inter A₂ A₁; rw [Finset.inter_comm] at this
      have := Finset.card_pos.mpr h2; omega
    by_cases htr : r₀ ≤ t
    · exact hcontra (t + 2) (by omega) hLong (by omega)
    · by_cases hk3 : k = 2
      · have hr2 : r₀ = δ - 1 := by omega
        have hc2 : 2 * su + Long.card ≤ c := by
          rw [hk3] at hc_ge
          rwa [show (2 - 1) * Long.card = Long.card from one_mul _] at hc_ge
        omega
      · have hL1 : (k - 1) * (t + 2) ≤ (k - 1) * Long.card := Nat.mul_le_mul_left _ hLong
        have hL2 : 2 * t + 2 * (k - 1) ≤ (k - 1) * (t + 2) := by
          rw [mul_add, mul_comm (k - 1) 2]
          exact add_le_add (Nat.mul_le_mul_right t (show 2 ≤ k - 1 by omega)) le_rfl
        omega
  · obtain ⟨m₁, hm1L, hm1⟩ := htrans1 h1
    have hm1_n0 : m₁ ∉ L0 := fun h => by
      rw [@Finset.mem_filter, Finset.mem_inter] at h; exact (Finset.mem_sdiff.mp hm1).2 h.2.2
    have hLong : t + 1 ≤ Long.card := by
      have hle := Finset.card_le_card (Finset.insert_subset hm1L hL0_sub)
      rwa [Finset.card_insert_of_notMem hm1_n0, hL0_card] at hle
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h2
    have ht_eq : t = A₂.card := by dsimp only [t]; rw [Finset.inter_eq_right.mpr h2]
    have hA1_gt : t + 1 ≤ A₁.card := by
      have := Finset.card_sdiff_add_card_inter A₁ A₂; have := Finset.card_pos.mpr h1; omega
    exact hcontra (t + 1) (by omega) hLong (by omega)
  · obtain ⟨m₂, hm2L, hm2⟩ := htrans2 h2
    have hm2_n0 : m₂ ∉ L0 := fun h => by
      rw [@Finset.mem_filter, Finset.mem_inter] at h; exact (Finset.mem_sdiff.mp hm2).2 h.2.1
    have hLong : t + 1 ≤ Long.card := by
      have hle := Finset.card_le_card (Finset.insert_subset hm2L hL0_sub)
      rwa [Finset.card_insert_of_notMem hm2_n0, hL0_card] at hle
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h1
    have ht_eq : t = A₁.card := by dsimp only [t]; rw [Finset.inter_eq_left.mpr h1]
    have hA2_gt : t + 1 ≤ A₂.card := by
      have := Finset.card_sdiff_add_card_inter A₂ A₁; rw [Finset.inter_comm] at this
      have := Finset.card_pos.mpr h2; omega
    exact hcontra (t + 1) (by omega) hLong (by omega)
  · have hLong : t ≤ Long.card := hL0_card ▸ Finset.card_le_card hL0_sub
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h1 h2
    have ht_eq : t = A₁.card := by dsimp only [t]; rw [Finset.inter_eq_left.mpr h1]
    have hsu_t : su = t := by
      have : A₁ = A₂ := Finset.Subset.antisymm h1 h2
      dsimp only [su, U]; rw [← this, Finset.union_idempotent, ht_eq]
    exact hcontra t (by omega) hLong (by omega)

end OpenProofs.Arxiv.«2606.03696»
