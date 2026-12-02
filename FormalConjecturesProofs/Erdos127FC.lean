module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

@[expose] public section

open Filter Asymptotics SimpleGraph

namespace Erdos127

noncomputable def f (m : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.edgeSet.ncard = m →
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (m : ℝ) / 2 + (√(8 * m + 1) - 1) / 8 + k ≤ H.edgeSet.ncard}

private lemma edgeSet_ncard_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card' G.edgeSet]

private lemma edgeSet_ncard_sum {V W : Type*} [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    (G₁ ⊕g G₂).edgeSet.ncard = G₁.edgeSet.ncard + G₂.edgeSet.ncard := by
  classical
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [Fintype.card_congr (SimpleGraph.edgeSetSumEquiv (G := G₁) (H := G₂)), Fintype.card_sum]

private lemma eq_sum_comap_of_le_sum {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {H : SimpleGraph (V ⊕ W)} (hH : H ≤ G₁ ⊕g G₂) :
    H = (H.comap Sum.inl) ⊕g (H.comap Sum.inr) := by
  ext (u | u) (v | v)
  · simp
  · simp only [SimpleGraph.sum_adj, iff_false]
    exact fun h => SimpleGraph.not_adj_sum_inl_inr u v (hH h)
  · simp only [SimpleGraph.sum_adj, iff_false]
    exact fun h => SimpleGraph.not_adj_sum_inl_inr v u (hH h.symm)
  · simp

private lemma edgeSet_ncard_top (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  rw [edgeSet_ncard_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

private lemma edgeSet_ncard_starGraph (k : ℕ) :
    (starGraph (0 : Fin (k + 1))).edgeSet.ncard = k := by
  classical
  rw [edgeSet_ncard_eq_card_edgeFinset]
  let s : Finset (Fin (k + 1)) := {0}
  let t : Finset (Fin (k + 1)) := sᶜ
  have hbip : (starGraph (0 : Fin (k + 1))).IsBipartiteWith
      (s : Set (Fin (k + 1))) (t : Set (Fin (k + 1))) := by
    simpa [s, t] using SimpleGraph.IsBipartiteWith.starGraph (r := (0 : Fin (k + 1)))
  rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip]
  simp only [s, Finset.sum_singleton, SimpleGraph.degree_starGraph_center, Fintype.card_fin]
  omega

private lemma four_mul_edgeSet_ncard_le_sq_of_isBipartite (n : ℕ) (H : SimpleGraph (Fin n))
    (hH : H.IsBipartite) : 4 * H.edgeSet.ncard ≤ n ^ 2 := by
  classical
  rw [edgeSet_ncard_eq_card_edgeFinset]
  obtain ⟨s, t, hst⟩ := hH.exists_isBipartiteWith
  let sf : Finset (Fin n) := s.toFinset
  let tf : Finset (Fin n) := t.toFinset
  have hst' : H.IsBipartiteWith (sf : Set (Fin n)) (tf : Set (Fin n)) := by
    simpa [sf, tf] using hst
  have hcard : H.edgeFinset.card ≤ sf.card * tf.card := by
    rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hst']
    calc ∑ v ∈ sf, H.degree v
        ≤ ∑ _v ∈ sf, tf.card :=
          Finset.sum_le_sum fun v hv => SimpleGraph.isBipartiteWith_degree_le hst' hv
      _ = sf.card * tf.card := by simp
  have hdisj : Disjoint sf tf := Finset.disjoint_coe.mp hst'.disjoint
  have hsum : sf.card + tf.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (sf ∪ tf)
  have ham : 4 * (sf.card * tf.card) ≤ (sf.card + tf.card) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((sf.card : ℤ) - tf.card)]
  calc 4 * H.edgeFinset.card
      ≤ 4 * (sf.card * tf.card) := Nat.mul_le_mul_left 4 hcard
    _ ≤ (sf.card + tf.card) ^ 2 := ham
    _ ≤ n ^ 2 := Nat.pow_le_pow_left hsum 2

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  change (n + 1).choose (1 + 1) = n.choose (1 + 1) + n
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma two_mul_choose_two_add (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_two_succ]
    nlinarith

private lemma exists_max_choose_two (n : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ r.choose 2 ≤ n ∧ n < (r + 1).choose 2 := by
  induction n with
  | zero => exact ⟨1, by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨r, hr1, hle, hlt⟩ := ih
    rcases Nat.lt_or_eq_of_le (show n + 1 ≤ (r + 1).choose 2 by omega) with hlt' | heq
    · exact ⟨r, hr1, le_trans hle (Nat.le_succ n), hlt'⟩
    · refine ⟨r + 1, by omega, heq.ge, ?_⟩
      rw [choose_two_succ]
      omega

private lemma sq_le_four_mul_choose_two {n : ℕ} (hn : 2 ≤ n) : n ^ 2 ≤ 4 * n.choose 2 := by
  have h := two_mul_choose_two_add n
  nlinarith

private lemma pow_four_le_of_choose_chain {m r s : ℕ} (hm : 1 ≤ m)
    (hr1 : r.choose 2 ≤ m) (hr2 : m < (r + 1).choose 2) (hs1 : s.choose 2 ≤ m - r.choose 2) :
    s ^ 4 ≤ 64 * m := by
  have hr_ge : 2 ≤ r := by
    by_contra hlt
    have hr_le : r ≤ 1 := by omega
    interval_cases r
    · simp at hr2
    · simp at hr2; omega
  have hr_sq : r ^ 2 ≤ 4 * m :=
    calc r ^ 2 ≤ 4 * r.choose 2 := sq_le_four_mul_choose_two hr_ge
      _ ≤ 4 * m := Nat.mul_le_mul_left 4 hr1
  have hm1_lt : m - r.choose 2 < r := by
    rw [choose_two_succ] at hr2
    omega
  by_cases hs : 2 ≤ s
  · have hs_sq : s ^ 2 ≤ 4 * r :=
      calc s ^ 2 ≤ 4 * s.choose 2 := sq_le_four_mul_choose_two hs
        _ ≤ 4 * (m - r.choose 2) := Nat.mul_le_mul_left 4 hs1
        _ ≤ 4 * r := Nat.mul_le_mul_left 4 hm1_lt.le
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ (4 * r) ^ 2 := Nat.pow_le_pow_left hs_sq 2
      _ = 16 * r ^ 2 := by ring
      _ ≤ 16 * (4 * m) := Nat.mul_le_mul_left 16 hr_sq
      _ = 64 * m := by ring
  · have hs_le : s ≤ 1 := by omega
    interval_cases s <;> omega

private lemma cast_le_three_mul_rpow_quarter {m s : ℕ} (h : s ^ 4 ≤ 64 * m) :
    (s : ℝ) ≤ 3 * (m : ℝ) ^ (1 / 4 : ℝ) := by
  have hpow : (s : ℝ) ^ 4 ≤ (3 * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
    have h1 : (s : ℝ) ^ 4 ≤ 64 * (m : ℝ) := by exact_mod_cast h
    have h2 : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
      norm_num
    have h3 : (3 * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 81 * (m : ℝ) := by
      calc (3 * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 4
          = 81 * ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
        _ = 81 * (m : ℝ) := by rw [h2]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg s) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp
    hpow

private lemma f_zero_eq_zero : f 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  intro k hk
  obtain ⟨H, hHle, -, hHcard⟩ := hk (Fin 0) (⊥ : SimpleGraph (Fin 0)) (by simp)
  have hHbot : H = ⊥ := le_bot_iff.mp hHle
  subst hHbot
  have hcard : (⊥ : SimpleGraph (Fin 0)).edgeSet.ncard = 0 := by simp
  rw [hcard] at hHcard
  norm_num at hHcard
  exact hHcard.le

theorem erdos_127.variants.alon_upper : ∃ C : ℝ, ∀ m : ℕ, (f m : ℝ) ≤ C * (m : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨3, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [f_zero_eq_zero]
    simp
  have hm : 1 ≤ m := hm_pos
  obtain ⟨r, -, hr1, hr2⟩ := exists_max_choose_two m
  set m₁ : ℕ := m - r.choose 2
  obtain ⟨s, hs0, hs1, hs2⟩ := exists_max_choose_two m₁
  set m₂ : ℕ := m₁ - s.choose 2
  have hm_sum : r.choose 2 + s.choose 2 + m₂ = m := by omega
  have hm₂_lt : m₂ < s := by
    rw [choose_two_succ] at hs2
    omega
  let G : SimpleGraph ((Fin r ⊕ Fin s) ⊕ Fin (m₂ + 1)) :=
    ((⊤ : SimpleGraph (Fin r)) ⊕g (⊤ : SimpleGraph (Fin s))) ⊕g starGraph (0 : Fin (m₂ + 1))
  have hG_edges : G.edgeSet.ncard = m := by
    dsimp [G]
    rw [edgeSet_ncard_sum, edgeSet_ncard_sum, edgeSet_ncard_top, edgeSet_ncard_top,
      edgeSet_ncard_starGraph, hm_sum]
  have hr_sqrt : 2 * (r : ℝ) - 1 ≤ √(8 * (m : ℝ) + 1) := by
    apply Real.le_sqrt_of_sq_le
    have hch : (2 : ℝ) * (r.choose 2 : ℝ) + (r : ℝ) = (r : ℝ) ^ 2 := by
      exact_mod_cast two_mul_choose_two_add r
    have hle : (r.choose 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr1
    nlinarith
  have hs_bound : (s : ℝ) ≤ 3 * (m : ℝ) ^ (1 / 4 : ℝ) :=
    cast_le_three_mul_rpow_quarter (pow_four_le_of_choose_chain hm hr1 hr2 hs1)
  set B : ℝ := 3 * (m : ℝ) ^ (1 / 4 : ℝ)
  have hB : 0 ≤ B := by positivity
  have hle_floor : f m ≤ ⌊B⌋₊ := by
    apply csSup_le'
    intro k hk
    rw [Nat.le_floor_iff hB]
    obtain ⟨H, hHG, hHbip, hHcard⟩ := hk ((Fin r ⊕ Fin s) ⊕ Fin (m₂ + 1)) G hG_edges
    set H₁₂ : SimpleGraph (Fin r ⊕ Fin s) := H.comap Sum.inl
    set H₃ : SimpleGraph (Fin (m₂ + 1)) := H.comap Sum.inr
    have hH_eq : H = H₁₂ ⊕g H₃ := eq_sum_comap_of_le_sum hHG
    have hH₁₂_le : H₁₂ ≤ (⊤ : SimpleGraph (Fin r)) ⊕g (⊤ : SimpleGraph (Fin s)) :=
      fun u v huv => hHG huv
    have hH₃_le : H₃ ≤ starGraph (0 : Fin (m₂ + 1)) := fun u v huv => hHG huv
    have hH₁₂_bip : H₁₂.IsBipartite := by
      rw [hH_eq, SimpleGraph.IsBipartite, SimpleGraph.colorable_sum] at hHbip
      exact hHbip.1
    set H₁ : SimpleGraph (Fin r) := H₁₂.comap Sum.inl
    set H₂ : SimpleGraph (Fin s) := H₁₂.comap Sum.inr
    have hH₁₂_eq : H₁₂ = H₁ ⊕g H₂ := eq_sum_comap_of_le_sum hH₁₂_le
    have hH₁₂_bips : H₁.IsBipartite ∧ H₂.IsBipartite := by
      rw [hH₁₂_eq, SimpleGraph.IsBipartite, SimpleGraph.colorable_sum] at hH₁₂_bip
      exact hH₁₂_bip
    have hH_ncard : H.edgeSet.ncard = H₁.edgeSet.ncard + H₂.edgeSet.ncard + H₃.edgeSet.ncard := by
      rw [hH_eq, edgeSet_ncard_sum, hH₁₂_eq, edgeSet_ncard_sum]
    have h1 : 4 * H₁.edgeSet.ncard ≤ 2 * r.choose 2 + r := by
      rw [two_mul_choose_two_add]
      exact four_mul_edgeSet_ncard_le_sq_of_isBipartite r H₁ hH₁₂_bips.1
    have h2 : 4 * H₂.edgeSet.ncard ≤ 2 * s.choose 2 + s := by
      rw [two_mul_choose_two_add]
      exact four_mul_edgeSet_ncard_le_sq_of_isBipartite s H₂ hH₁₂_bips.2
    have h3 : H₃.edgeSet.ncard ≤ m₂ :=
      (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hH₃_le) (Set.toFinite _)).trans
        (edgeSet_ncard_starGraph m₂).le
    have hH_nat : 4 * H.edgeSet.ncard ≤ 2 * m + r + s + 2 * m₂ := by
      omega
    have hH_real : 4 * (H.edgeSet.ncard : ℝ) ≤ 2 * (m : ℝ) + (r : ℝ) + (s : ℝ) + 2 * (m₂ : ℝ) := by
      exact_mod_cast hH_nat
    have hs1_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
    have hm₂_real : (m₂ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hm₂_lt.le
    linarith
  exact le_trans (by exact_mod_cast hle_floor) (Nat.floor_le hB)

end Erdos127
