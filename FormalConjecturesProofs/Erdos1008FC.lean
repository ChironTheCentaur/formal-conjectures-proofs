module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open SimpleGraph

namespace Erdos1008

private lemma edgeSet_ncard_eq_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset G.edgeFinset, coe_edgeFinset]

private lemma isBipartiteWith_of_le {V : Type*} {H G : SimpleGraph V} {s t : Set V}
    (hHG : H ≤ G) (hG : G.IsBipartiteWith s t) : H.IsBipartiteWith s t where
  disjoint := hG.disjoint
  mem_of_adj _ _ hadj := hG.mem_of_adj (hHG hadj)

private lemma card_edgeFinset_le_completeBipartite (n : ℕ)
    (H : SimpleGraph (Fin n ⊕ Fin (n ^ 2))) [DecidableRel H.Adj]
    (hH : H ≤ completeBipartiteGraph (Fin n) (Fin (n ^ 2))) :
    H.edgeFinset.card =
      ∑ b : Fin (n ^ 2),
        (Finset.univ.filter fun a : Fin n => H.Adj (Sum.inl a) (Sum.inr b)).card := by
  let s : Finset (Fin n ⊕ Fin (n ^ 2)) := Finset.univ.map Function.Embedding.inl
  let t : Finset (Fin n ⊕ Fin (n ^ 2)) := Finset.univ.map Function.Embedding.inr
  have hbip : H.IsBipartiteWith (s : Set _) (t : Set _) := by
    have hK := IsBipartiteWith.completeBipartiteGraph (Fin n) (Fin (n ^ 2))
    convert isBipartiteWith_of_le hH hK using 1 <;> ext x <;> simp [s, t]
  rw [← isBipartiteWith_sum_degrees_eq_card_edges' hbip, Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← card_neighborFinset_eq_degree]
  change (H.neighborFinset (Sum.inr b)).card = _
  have hN : H.neighborFinset (Sum.inr b) =
      (Finset.univ.filter fun a : Fin n => H.Adj (Sum.inl a) (Sum.inr b)).map
        Function.Embedding.inl := by
    ext v
    cases v with
    | inl a => simp [mem_neighborFinset, adj_comm]
    | inr b' =>
      simp only [mem_neighborFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false, iff_false]
      intro hadj
      have := hH hadj
      simp at this
  rw [hN, Finset.card_map]

private lemma edgeSet_ncard_completeBipartite (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3 := by
  let : DecidableRel (completeBipartiteGraph (Fin n) (Fin (n ^ 2))).Adj := Classical.decRel _
  rw [edgeSet_ncard_eq_card_edgeFinset, card_edgeFinset_le_completeBipartite n _ le_rfl]
  simp
  ring

private lemma not_c4_free_of_common_two {n : ℕ}
    {H : SimpleGraph (Fin n ⊕ Fin (n ^ 2))}
    {a₁ a₂ : Fin n} {b₁ b₂ : Fin (n ^ 2)}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (h11 : H.Adj (Sum.inl a₁) (Sum.inr b₁))
    (h21 : H.Adj (Sum.inl a₂) (Sum.inr b₁))
    (h12 : H.Adj (Sum.inl a₁) (Sum.inr b₂))
    (h22 : H.Adj (Sum.inl a₂) (Sum.inr b₂)) :
    ¬ (cycleGraph 4).Free H := by
  intro hfree
  apply hfree
  let f : Fin 4 → Fin n ⊕ Fin (n ^ 2)
    | 0 => Sum.inl a₁
    | 1 => Sum.inr b₁
    | 2 => Sum.inl a₂
    | 3 => Sum.inr b₂
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f]
    all_goals first
      | exact absurd hij (by decide)
      | exact h11 | exact h11.symm | exact h21 | exact h21.symm
      | exact h12 | exact h12.symm | exact h22 | exact h22.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f, ha, ha.symm, hb, hb.symm] at hij ⊢

private lemma nat_le_one_add_choose_two (d : ℕ) : d ≤ 1 + d.choose 2 := by
  rcases d with _ | _ | d
  · simp
  · simp
  · rw [Nat.choose_two_right]
    have hsub : d + 1 + 1 - 1 = d + 1 := by omega
    rw [hsub]
    have h : 2 * (d + 1) ≤ (d + 1 + 1) * (d + 1) :=
      Nat.mul_le_mul_right (d + 1) (by omega)
    have hdiv : d + 1 ≤ (d + 1 + 1) * (d + 1) / 2 :=
      (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    omega

private lemma choose_two_le_sq (n : ℕ) : n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right]
  have h1 : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
  have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  linarith [sq n]

private lemma folkman_c4_free_bound (n : ℕ)
    (H : SimpleGraph (Fin n ⊕ Fin (n ^ 2))) [DecidableRel H.Adj]
    (hH : H ≤ completeBipartiteGraph (Fin n) (Fin (n ^ 2)))
    (hfree : (cycleGraph 4).Free H) :
    H.edgeFinset.card ≤ 2 * n ^ 2 := by
  let N : Fin (n ^ 2) → Finset (Fin n) :=
    fun b => Finset.univ.filter fun a : Fin n => H.Adj (Sum.inl a) (Sum.inr b)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (n ^ 2)))
      (fun b => (N b).powersetCard 2) := by
    intro b₁ _ b₂ _ hb
    change Disjoint ((N b₁).powersetCard 2) ((N b₂).powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_powersetCard] at hp₁ hp₂
    obtain ⟨a₁, a₂, ha, rfl⟩ := Finset.card_eq_two.mp hp₁.2
    have h11 : H.Adj (Sum.inl a₁) (Sum.inr b₁) := by
      simpa [N] using hp₁.1 (by simp : a₁ ∈ ({a₁, a₂} : Finset (Fin n)))
    have h21 : H.Adj (Sum.inl a₂) (Sum.inr b₁) := by
      simpa [N] using hp₁.1 (by simp : a₂ ∈ ({a₁, a₂} : Finset (Fin n)))
    have h12 : H.Adj (Sum.inl a₁) (Sum.inr b₂) := by
      simpa [N] using hp₂.1 (by simp : a₁ ∈ ({a₁, a₂} : Finset (Fin n)))
    have h22 : H.Adj (Sum.inl a₂) (Sum.inr b₂) := by
      simpa [N] using hp₂.1 (by simp : a₂ ∈ ({a₁, a₂} : Finset (Fin n)))
    exact not_c4_free_of_common_two ha hb h11 h21 h12 h22 hfree
  have hsum_choose : ∑ b : Fin (n ^ 2), (N b).card.choose 2 ≤ n.choose 2 := by
    calc ∑ b : Fin (n ^ 2), (N b).card.choose 2
        = ∑ b : Fin (n ^ 2), ((N b).powersetCard 2).card := by
          simp [Finset.card_powersetCard]
      _ = (Finset.univ.biUnion fun b => (N b).powersetCard 2).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_biUnion] at hp
          obtain ⟨b, _, hpb⟩ := hp
          rw [Finset.mem_powersetCard] at hpb ⊢
          exact ⟨Finset.subset_univ p, hpb.2⟩
      _ = n.choose 2 := by simp [Finset.card_powersetCard]
  calc H.edgeFinset.card
      = ∑ b : Fin (n ^ 2), (N b).card := card_edgeFinset_le_completeBipartite n H hH
    _ ≤ ∑ b : Fin (n ^ 2), (1 + (N b).card.choose 2) :=
        Finset.sum_le_sum fun b _ => nat_le_one_add_choose_two (N b).card
    _ = n ^ 2 + ∑ b : Fin (n ^ 2), (N b).card.choose 2 := by
        rw [Finset.sum_add_distrib]
        simp
    _ ≤ n ^ 2 + n.choose 2 := Nat.add_le_add_left hsum_choose _
    _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left (choose_two_le_sq n) _
    _ = 2 * n ^ 2 := by ring

theorem erdos_1008.variants.three_quarters :
    ¬ ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (3 / 4 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  rintro ⟨c, hc, hAll⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / c)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (div_pos (by norm_num) hc) hk
  let n : ℕ := k ^ 4
  let G : SimpleGraph (Fin n ⊕ Fin (n ^ 2)) := completeBipartiteGraph (Fin n) (Fin (n ^ 2))
  obtain ⟨H, hHG, hfree, hbound⟩ := hAll (Fin n ⊕ Fin (n ^ 2)) G
  let : DecidableRel H.Adj := Classical.decRel _
  have hG_edges : G.edgeSet.ncard = n ^ 3 := edgeSet_ncard_completeBipartite n
  have hH_edges : H.edgeSet.ncard ≤ 2 * n ^ 2 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    exact folkman_c4_free_bound n H hHG hfree
  have hpow : ((G.edgeSet.ncard : ℝ) ^ (3 / 4 : ℝ)) = (k : ℝ) ^ 9 := by
    rw [hG_edges]
    have hnat : ((n ^ 3 : ℕ) : ℝ) = (k : ℝ) ^ (12 : ℕ) := by
      simp only [n]
      push_cast
      ring
    rw [hnat, ← Real.rpow_natCast (k : ℝ) 12, ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  have hH_real : (H.edgeSet.ncard : ℝ) ≤ 2 * (k : ℝ) ^ 8 := by
    have hle : (H.edgeSet.ncard : ℝ) ≤ ((2 * n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hH_edges
    simpa only [n, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, ← pow_mul] using hle
  rw [hpow] at hbound
  have hck : 2 < c * (k : ℝ) := (div_lt_iff₀' hc).mp hk
  have hk8 : (0 : ℝ) < (k : ℝ) ^ 8 := pow_pos hk_pos 8
  have hcontra : 2 * (k : ℝ) ^ 8 < c * (k : ℝ) ^ 9 := by
    have : c * (k : ℝ) ^ 9 = (c * (k : ℝ)) * (k : ℝ) ^ 8 := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right hck hk8
  linarith

private lemma edgeSet_ncard_inf_starGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    (G ⊓ starGraph v₀).edgeSet.ncard = G.degree v₀ := by
  let S : SimpleGraph V := G ⊓ starGraph v₀
  have hbip : S.IsBipartiteWith (({v₀} : Finset V) : Set V) (({v₀}ᶜ : Finset V) : Set V) := by
    have hstar := IsBipartiteWith.starGraph (V := V) (r := v₀)
    convert isBipartiteWith_of_le (inf_le_right : S ≤ starGraph v₀) hstar using 1
    · simp
    · simp
  have hsum := isBipartiteWith_sum_degrees_eq_card_edges hbip
  rw [Finset.sum_singleton] at hsum
  rw [edgeSet_ncard_eq_card_edgeFinset S, ← hsum, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [S, mem_neighborFinset, inf_adj, starGraph_adj]
  constructor
  · exact fun h => h.1
  · intro hadj
    exact ⟨hadj, hadj.ne, Or.inl trivial⟩

private lemma degree_pos_of_reachable_eq {V : Type*} [Fintype V]
    {F G : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj]
    (hreach : F.Reachable = G.Reachable) {v : V} (hv : 0 < G.degree v) :
    1 ≤ F.degree v := by
  rw [← card_neighborFinset_eq_degree, Finset.card_pos] at hv
  obtain ⟨w, hw⟩ := hv
  rw [mem_neighborFinset] at hw
  have hFr : F.Reachable v w := by
    rw [hreach]
    exact hw.reachable
  obtain ⟨p⟩ := hFr
  cases p with
  | nil => exact absurd rfl hw.ne
  | @cons _ u _ hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset F v u).mpr hadj⟩

private lemma exists_c4_free_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧
      1 * (G.edgeSet.ncard : ℝ) ^ (1 / 2 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  by_cases hm : G.edgeFinset.card = 0
  · refine ⟨⊥, bot_le, isAcyclic_iff_free_cycleGraph.mp isAcyclic_bot 4 (by norm_num), ?_⟩
    rw [edgeSet_ncard_eq_card_edgeFinset G, hm]
    simp [Real.zero_rpow]
  · obtain ⟨F, hFG, hF_acyc, hF_reach⟩ := G.exists_isAcyclic_reachable_eq_le
    let : DecidableRel F.Adj := Classical.decRel _
    let U : Finset V := Finset.univ.filter fun v => 0 < G.degree v
    have hU_nonempty : U.Nonempty := by
      by_contra hU
      rw [Finset.not_nonempty_iff_eq_empty] at hU
      have hsum0 : ∑ v : V, G.degree v = 0 :=
        Finset.sum_eq_zero fun v _ => by
          have hv : v ∉ U := by simp [hU]
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            Nat.le_zero] at hv
          exact hv
      have hsum := G.sum_degrees_eq_twice_card_edges
      rw [hsum0] at hsum
      omega
    obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image U (fun v => G.degree v) hU_nonempty
    have hdeg_le : ∀ v : V, G.degree v ≤ G.degree v₀ := by
      intro v
      by_cases hv : 0 < G.degree v
      · exact hv₀_max v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
      · omega
    have hU_card : U.card ≤ 2 * F.edgeFinset.card := by
      calc U.card
          = ∑ _v ∈ U, 1 := by simp
        _ ≤ ∑ v ∈ U, F.degree v :=
            Finset.sum_le_sum fun v hv =>
              degree_pos_of_reachable_eq hF_reach (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v ∈ Finset.univ, F.degree v :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = 2 * F.edgeFinset.card := F.sum_degrees_eq_twice_card_edges
    have hmul : G.edgeFinset.card ≤ F.edgeFinset.card * G.degree v₀ := by
      have htwice : 2 * G.edgeFinset.card ≤ 2 * (F.edgeFinset.card * G.degree v₀) := by
        calc 2 * G.edgeFinset.card
            = ∑ v : V, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
          _ = ∑ v ∈ U, G.degree v := by
              symm
              apply Finset.sum_subset (Finset.subset_univ U)
              intro v _ hv
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                Nat.le_zero] at hv
              exact hv
          _ ≤ ∑ _v ∈ U, G.degree v₀ := Finset.sum_le_sum fun v _ => hdeg_le v
          _ = U.card * G.degree v₀ := by simp
          _ ≤ (2 * F.edgeFinset.card) * G.degree v₀ := Nat.mul_le_mul_right _ hU_card
          _ = 2 * (F.edgeFinset.card * G.degree v₀) := by ring
      omega
    let S : SimpleGraph V := G ⊓ starGraph v₀
    have hS_edges : S.edgeSet.ncard = G.degree v₀ := edgeSet_ncard_inf_starGraph G v₀
    have hS_free : (cycleGraph 4).Free S :=
      isAcyclic_iff_free_cycleGraph.mp ((isAcyclic_starGraph v₀).anti inf_le_right) 4 (by norm_num)
    have hF_free : (cycleGraph 4).Free F :=
      isAcyclic_iff_free_cycleGraph.mp hF_acyc 4 (by norm_num)
    have finish : ∀ H : SimpleGraph V, H ≤ G → (cycleGraph 4).Free H →
        G.edgeFinset.card ≤ H.edgeSet.ncard ^ 2 →
        ∃ H' ≤ G, (cycleGraph 4).Free H' ∧
          1 * (G.edgeSet.ncard : ℝ) ^ (1 / 2 : ℝ) ≤ (H'.edgeSet.ncard : ℝ) := by
      intro H hHG hHfree hsq
      refine ⟨H, hHG, hHfree, ?_⟩
      rw [one_mul, edgeSet_ncard_eq_card_edgeFinset G, ← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast hsq
    by_cases hcmp : G.degree v₀ ≤ F.edgeFinset.card
    · exact finish F hFG hF_free (by rw [edgeSet_ncard_eq_card_edgeFinset F]; nlinarith)
    · exact finish S inf_le_left hS_free (by rw [hS_edges]; nlinarith)

theorem erdos_1008.variants.lower_bound :
    ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (1 / 2 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  refine ⟨1, zero_lt_one, fun V _ G => ?_⟩
  let : DecidableEq V := Classical.decEq V
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  exact exists_c4_free_sqrt G

end Erdos1008
