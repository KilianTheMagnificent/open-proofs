import FormalConjectures.ErdosProblems.«78»
import OpenProofs.Results.Erdos.P627_erdos_627_variants_lower

/-!
# `Erdos78.erdos_78.variants.nonconstructive`

Upstream: `Erdos78.erdos_78.variants.nonconstructive` (category research solved), `FormalConjectures/ErdosProblems/78.lean` line 106.
Proof idea: Erdős's (1947) counting lower bound with `C = 5 / 4` for all `k ≥ 5`. First,
`Combinatorics.Diagonal.hasRamseyProperty_choose k k` shows the defining set of
`SimpleGraph.diagonalRamsey k` is nonempty (containing `C(2k, k)`). Next, for `k ≥ 5` and
`n = ⌊(5 / 4)^k⌋`, since `(32 / 25)^3 > 2` and `3 (k + 2) ≤ k^2`, we get
`2^{k+2} < (32 / 25)^{k^2}`, hence `4 (25 / 16)^{k^2} < 2^{k(k-1)} = 2^{2 C(k, 2)}`, so
`2 * C(n, k) ≤ 2 * n^k < 2 ^ C(k, 2)`. By monotonicity of `m ↦ C(m, k)` and the committed exact
counting theorem `OpenProofs.Erdos627.erdos627_exists_graph_no_clique_indep`, no `m ≤ n` lies in
the defining set of `diagonalRamsey k`. Hence `(5 / 4)^k < n + 1 ≤ diagonalRamsey k`.
-/

open Filter Real ComplexityTheory
open Erdos78

namespace OpenProofs.Erdos78

private lemma erdos78_two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.choose_succ_succ j 1, Nat.choose_one_right, Nat.mul_add, ih, Nat.add_sub_cancel]
    cases j with
    | zero => simp
    | succ r =>
      rw [Nat.add_sub_cancel]
      ring

private lemma erdos78_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Nat.choose_succ_right_eq n k
    have h2 : n.choose (k + 1) ≤ n.choose (k + 1) * (k + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    have h3 : n.choose k * (n - k) ≤ n ^ k * n :=
      Nat.mul_le_mul ih (Nat.sub_le n k)
    rw [pow_succ]
    omega

private lemma erdos78_choose_mono (k : ℕ) {m n : ℕ} (h : m ≤ n) : m.choose k ≤ n.choose k := by
  induction h with
  | refl => exact le_rfl
  | @step r _ ih =>
    cases k with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ r j]
      exact ih.trans (Nat.le_add_left _ _)

private lemma erdos78_ramsey_set_nonempty (k : ℕ) :
    { n : ℕ | ∀ C : SimpleGraph (Fin n),
        (SimpleGraph.completeGraph (Fin k)).IsContained C ∨
          (SimpleGraph.completeGraph (Fin k)).IsContained Cᶜ }.Nonempty := by
  classical
  refine ⟨(k + k).choose k, fun C => ?_⟩
  let col : Finset (Fin ((k + k).choose k)) → Bool :=
    fun e => decide (∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ C.Adj u v)
  have hV : (k + k).choose k ≤ (Finset.univ : Finset (Fin ((k + k).choose k))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose k k col Finset.univ hV with
    ⟨S, _, hScard, hSfalse⟩ | ⟨S, _, hScard, hStrue⟩
  · right
    have hnc : Cᶜ.IsNClique k S := by
      refine ⟨fun u hu v hv huv => ⟨huv, fun hadj => ?_⟩, hScard⟩
      have hesub : ({u, v} : Finset _) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_coe.mp hu
        · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_coe.mp hv
      have hecard : ({u, v} : Finset _).card = 2 := Finset.card_pair huv
      have hf := hSfalse {u, v} hesub hecard
      dsimp only [col] at hf
      have hex : ∃ a ∈ ({u, v} : Finset _), ∃ b ∈ ({u, v} : Finset _), a ≠ b ∧ C.Adj a b :=
        ⟨u, Finset.mem_insert_self _ _, v,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), huv, hadj⟩
      exact absurd hex (of_decide_eq_false hf)
    exact (Cᶜ.not_cliqueFree_iff_top_isContained k).mp hnc.not_cliqueFree
  · left
    have hnc : C.IsNClique k S := by
      refine ⟨fun u hu v hv huv => ?_, hScard⟩
      have hesub : ({u, v} : Finset _) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_coe.mp hu
        · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_coe.mp hv
      have hecard : ({u, v} : Finset _).card = 2 := Finset.card_pair huv
      have ht := hStrue {u, v} hesub hecard
      dsimp only [col] at ht
      obtain ⟨a, ha, b, hb, hab, hadj⟩ := of_decide_eq_true ht
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · rw [Finset.mem_singleton.mp hb'] at hadj; exact hadj
      · rw [Finset.mem_singleton.mp ha'] at hadj hab
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact C.adj_symm hadj
        · rw [Finset.mem_singleton.mp hb'] at hab; exact absurd rfl hab
    exact (C.not_cliqueFree_iff_top_isContained k).mp hnc.not_cliqueFree

theorem erdos_78.variants.nonconstructive :
    ∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ) := by
  refine ⟨5 / 4, by norm_num, Filter.eventually_atTop.mpr ⟨5, fun k hk => ?_⟩⟩
  set n : ℕ := ⌊(5 / 4 : ℝ) ^ k⌋₊
  have hn_le : (n : ℝ) ≤ (5 / 4 : ℝ) ^ k := Nat.floor_le (by positivity)
  have hn_gt : (5 / 4 : ℝ) ^ k < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2_lt : (2 : ℝ) ^ (k + 2) < (32 / 25 : ℝ) ^ (k * k) := by
    have hexp : 3 * (k + 2) ≤ k * k := by nlinarith
    calc (2 : ℝ) ^ (k + 2)
        < ((32 / 25 : ℝ) ^ 3) ^ (k + 2) :=
          pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)
      _ = (32 / 25 : ℝ) ^ (3 * (k + 2)) := by rw [← pow_mul]
      _ ≤ (32 / 25 : ℝ) ^ (k * k) := pow_le_pow_right₀ (by norm_num) hexp
  have hmul_lt : (2 : ℝ) ^ (k + 2) * (25 / 16 : ℝ) ^ (k * k) < (2 : ℝ) ^ (k * k) := by
    calc (2 : ℝ) ^ (k + 2) * (25 / 16 : ℝ) ^ (k * k)
        < (32 / 25 : ℝ) ^ (k * k) * (25 / 16 : ℝ) ^ (k * k) :=
          mul_lt_mul_of_pos_right h2_lt (by positivity)
      _ = ((32 / 25 : ℝ) * (25 / 16 : ℝ)) ^ (k * k) := by rw [← mul_pow]
      _ = (2 : ℝ) ^ (k * k) := by rw [show (32 / 25 : ℝ) * (25 / 16 : ℝ) = 2 by norm_num]
  have hcancel : (4 : ℝ) * (25 / 16 : ℝ) ^ (k * k) < (2 : ℝ) ^ (k * (k - 1)) := by
    have hk_eq : k * (k - 1) + k = k * k := by
      calc k * (k - 1) + k = k * ((k - 1) + 1) := by ring
        _ = k * k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h1 : (4 : ℝ) * (25 / 16 : ℝ) ^ (k * k) * (2 : ℝ) ^ k <
        (2 : ℝ) ^ (k * (k - 1)) * (2 : ℝ) ^ k := by
      have hL : (4 : ℝ) * (25 / 16 : ℝ) ^ (k * k) * (2 : ℝ) ^ k =
          (2 : ℝ) ^ (k + 2) * (25 / 16 : ℝ) ^ (k * k) := by
        rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
        ring
      rw [hL, ← pow_add, hk_eq]
      exact hmul_lt
    exact lt_of_mul_lt_mul_right h1 hpos.le
  have hsq_lt : (2 * (n : ℝ) ^ k) ^ 2 < ((2 : ℝ) ^ k.choose 2) ^ 2 := by
    have hpow_le : ((n : ℝ) ^ k) ^ 2 ≤ (25 / 16 : ℝ) ^ (k * k) := by
      calc ((n : ℝ) ^ k) ^ 2
          ≤ (((5 / 4 : ℝ) ^ k) ^ k) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le k) 2
        _ = ((5 / 4 : ℝ) ^ 2) ^ (k * k) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul]
            congr 1
            ring
        _ = (25 / 16 : ℝ) ^ (k * k) := by rw [show (5 / 4 : ℝ) ^ 2 = (25 / 16 : ℝ) by norm_num]
    calc (2 * (n : ℝ) ^ k) ^ 2
        = 4 * ((n : ℝ) ^ k) ^ 2 := by ring
      _ ≤ 4 * (25 / 16 : ℝ) ^ (k * k) := by linarith
      _ < (2 : ℝ) ^ (k * (k - 1)) := hcancel
      _ = (2 : ℝ) ^ (2 * k.choose 2) := by rw [erdos78_two_mul_choose_two]
      _ = ((2 : ℝ) ^ k.choose 2) ^ 2 := by rw [mul_comm 2, pow_mul]
  have hreal_lt : 2 * (n : ℝ) ^ k < (2 : ℝ) ^ k.choose 2 := by
    have hnn1 : (0 : ℝ) ≤ 2 * (n : ℝ) ^ k := by positivity
    have hnn2 : (0 : ℝ) ≤ (2 : ℝ) ^ k.choose 2 := by positivity
    nlinarith
  have hnat_lt : 2 * n ^ k < 2 ^ k.choose 2 := by
    rw [← @Nat.cast_lt ℝ]
    push_cast
    exact hreal_lt
  have hchoose_lt : 2 * n.choose k < 2 ^ k.choose 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (erdos78_choose_le_pow n k)) hnat_lt
  have hR_ge : n + 1 ≤ SimpleGraph.diagonalRamsey k := by
    unfold SimpleGraph.diagonalRamsey SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
    refine le_csInf (erdos78_ramsey_set_nonempty k) fun m hm => ?_
    by_contra hlt
    have hmn : m ≤ n := by omega
    have hm_lt : 2 * m.choose k < 2 ^ k.choose 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (erdos78_choose_mono k hmn)) hchoose_lt
    obtain ⟨G, hω, hα⟩ := OpenProofs.Erdos627.erdos627_exists_graph_no_clique_indep hm_lt
    rcases hm G with hG | hGc
    · exact hG.not_cliqueFree hω
    · exact hGc.not_cliqueFree hα
  have hR_real : (n : ℝ) + 1 ≤ (SimpleGraph.diagonalRamsey k : ℝ) := by
    have h : ((n + 1 : ℕ) : ℝ) ≤ (SimpleGraph.diagonalRamsey k : ℝ) := Nat.cast_le.mpr hR_ge
    push_cast at h
    exact h
  linarith

end OpenProofs.Erdos78
