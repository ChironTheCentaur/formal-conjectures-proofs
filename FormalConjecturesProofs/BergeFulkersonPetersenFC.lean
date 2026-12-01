module

public import Mathlib

@[expose] public section

namespace SimpleGraph

def IsBridgeless {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ e ∈ G.edgeSet, ¬ G.IsBridge e

end SimpleGraph

open SimpleGraph Finset

namespace BergeFulkersonConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsCubic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v = 3

private lemma card_prod_filter_adj
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    ((S ×ˢ T).filter fun p => G.Adj p.1 p.2).card =
      ∑ v ∈ S, (G.neighborFinset v ∩ T).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset, and_comm]

private lemma even_card_prod_filter_adj_self
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    Even ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card := by
  classical
  let GS : SimpleGraph S := G.induce (S : Set V)
  refine ⟨GS.edgeFinset.card, ?_⟩
  rw [← two_mul, GS.two_mul_card_edgeFinset]
  symm
  refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨x.2, y.2⟩, hp⟩
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(⟨x, hp.1.1⟩, ⟨y, hp.1.2⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp.2

theorem berge_fulkerson_conjecture.variants.petersen
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : IsCubic G) (hbridgeless : G.IsBridgeless) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro u
  simp only [SimpleGraph.IsTutteViolator, not_lt]
  let D : G.Subgraph := (⊤ : G.Subgraph).deleteVerts u
  let H : SimpleGraph D.verts := D.coe
  let U : Finset V := u.toFinset
  let C (K : H.ConnectedComponent) : Finset V :=
    K.supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
  let cut (K : H.ConnectedComponent) : Finset (V × V) :=
    (C K ×ˢ U).filter fun p => G.Adj p.1 p.2
  have hmem_D : ∀ v : V, v ∈ D.verts ↔ v ∉ u := by
    intro v
    simp [D]
  have hmem_C : ∀ (K : H.ConnectedComponent) (v : V),
      v ∈ C K ↔ ∃ hv : v ∈ D.verts, H.connectedComponentMk ⟨v, hv⟩ = K := by
    intro K v
    simp only [C, Finset.mem_map, Set.mem_toFinset, ConnectedComponent.mem_supp_iff,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨x, hx⟩, hK, rfl⟩
      exact ⟨hx, hK⟩
    · rintro ⟨hv, hK⟩
      exact ⟨⟨v, hv⟩, hK, rfl⟩
  have hdisj_CU : ∀ K : H.ConnectedComponent, Disjoint (C K) U := by
    intro K
    rw [Finset.disjoint_left]
    intro v hvC hvU
    obtain ⟨hvD, _⟩ := (hmem_C K v).mp hvC
    exact ((hmem_D v).mp hvD) (Set.mem_toFinset.mp hvU)
  have hdisj_CC : ∀ {K₁ K₂ : H.ConnectedComponent}, K₁ ≠ K₂ → Disjoint (C K₁) (C K₂) := by
    intro K₁ K₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨hvD₁, h₁⟩ := (hmem_C K₁ v).mp hv₁
    obtain ⟨hvD₂, h₂⟩ := (hmem_C K₂ v).mp hv₂
    exact hne (h₁.symm.trans h₂)
  have hboundary : ∀ (K : H.ConnectedComponent) {v w : V},
      v ∈ C K → G.Adj v w → w ∉ C K → w ∈ U := by
    intro K v w hv hadj hnw
    rw [Set.mem_toFinset]
    by_contra hwu
    have hwD : w ∈ D.verts := (hmem_D w).mpr hwu
    obtain ⟨hvD, hvK⟩ := (hmem_C K v).mp hv
    have hadjH : H.Adj ⟨v, hvD⟩ ⟨w, hwD⟩ := by
      simp [H, D, hadj, (hmem_D v).mp hvD, hwu]
    have hwK : H.connectedComponentMk ⟨w, hwD⟩ = K := by
      rw [← hvK]
      exact (ConnectedComponent.sound hadjH.reachable).symm
    exact hnw ((hmem_C K w).mpr ⟨hwD, hwK⟩)
  have hcut_odd : ∀ K ∈ H.oddComponents, Odd (cut K).card := by
    intro K hK
    have hcard_C : (C K).card = K.supp.ncard := by
      rw [Finset.card_map, ← Set.ncard_eq_toFinset_card' K.supp]
    have hC_odd : Odd (C K).card := by
      rw [hcard_C]
      exact hK
    have hdeg_split : ∀ v ∈ C K,
        G.degree v = (G.neighborFinset v ∩ C K).card + (G.neighborFinset v ∩ U).card := by
      intro v hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
      · congr 1
        ext w
        simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · intro hadj
          by_cases hw : w ∈ C K
          · exact Or.inl ⟨hadj, hw⟩
          · exact Or.inr ⟨hadj, hboundary K hv hadj hw⟩
        · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
      · exact (hdisj_CU K).mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : 3 * (C K).card =
        ((C K ×ˢ C K).filter fun p => G.Adj p.1 p.2).card + (cut K).card := by
      calc
        3 * (C K).card = ∑ _v ∈ C K, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ v ∈ C K, G.degree v := Finset.sum_congr rfl fun v _ => (hcubic v).symm
        _ = ∑ v ∈ C K, ((G.neighborFinset v ∩ C K).card + (G.neighborFinset v ∩ U).card) :=
          Finset.sum_congr rfl hdeg_split
        _ = (∑ v ∈ C K, (G.neighborFinset v ∩ C K).card) +
            (∑ v ∈ C K, (G.neighborFinset v ∩ U).card) := Finset.sum_add_distrib
        _ = ((C K ×ˢ C K).filter fun p => G.Adj p.1 p.2).card + (cut K).card := by
          rw [card_prod_filter_adj G (C K) (C K), card_prod_filter_adj G (C K) U]
    obtain ⟨m, hm⟩ := hC_odd
    obtain ⟨k, hk⟩ := even_card_prod_filter_adj_self G (C K)
    rw [Nat.odd_iff]
    omega
  have hcut_ne_one : ∀ K : H.ConnectedComponent, (cut K).card ≠ 1 := by
    intro K h1
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_eq_one.mp h1
    have hab_mem : (a, b) ∈ cut K := by rw [hab]; exact Finset.mem_singleton_self _
    simp only [cut, Finset.mem_filter, Finset.mem_product] at hab_mem
    obtain ⟨⟨ha, hbU⟩, hadj⟩ := hab_mem
    have hb_not_C : b ∉ C K := Finset.disjoint_right.mp (hdisj_CU K) hbU
    have he : s(a, b) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
    have hnot_bridge : ¬ G.IsBridge s(a, b) := hbridgeless s(a, b) he
    rw [SimpleGraph.isBridge_iff, not_not] at hnot_bridge
    obtain ⟨p⟩ := hnot_bridge
    have hno_escape : ∀ {x y : V},
        (G.deleteEdges {s(a, b)}).Walk x y → x ∈ C K → y ∉ C K → False := by
      intro x y w
      induction w with
      | nil => intro hx hnx; exact hnx hx
      | @cons x z y hxz q ih =>
        intro hx hny
        by_cases hz : z ∈ C K
        · exact ih hz hny
        · rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxz
          have hzu : z ∈ U := hboundary K hx hxz.1 hz
          have hmem : (x, z) ∈ cut K :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hzu⟩, hxz.1⟩
          rw [hab, Finset.mem_singleton, Prod.mk.injEq] at hmem
          exact hxz.2 (by rw [hmem.1, hmem.2])
    exact hno_escape p ha hb_not_C
  have hcut_ge_three : ∀ K ∈ H.oddComponents, 3 ≤ (cut K).card := by
    intro K hK
    have hodd := Nat.odd_iff.mp (hcut_odd K hK)
    have hne1 := hcut_ne_one K
    omega
  let O : Finset H.ConnectedComponent := H.oddComponents.toFinset
  have hdisj_cut : Set.PairwiseDisjoint (O : Set H.ConnectedComponent) cut := by
    intro K₁ _ K₂ _ hne
    change Disjoint (cut K₁) (cut K₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [cut, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    exact Finset.disjoint_left.mp (hdisj_CC hne) hp₁.1.1 hp₂.1.1
  have hsub : O.biUnion cut ⊆ (Finset.univ ×ˢ U).filter fun p => G.Adj p.1 p.2 := by
    intro p hp
    simp only [Finset.mem_biUnion, cut, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨_, _, ⟨_, hpU⟩, hadj⟩ := hp
    exact ⟨hpU, hadj⟩
  have htotal : ((Finset.univ ×ˢ U).filter fun p => G.Adj p.1 p.2).card = 3 * U.card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    calc
      ∑ w ∈ U, ∑ v ∈ Finset.univ, (if G.Adj v w then 1 else 0)
        = ∑ w ∈ U, (G.neighborFinset w).card := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext v
          simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      _ = ∑ w ∈ U, G.degree w :=
        Finset.sum_congr rfl fun w _ => SimpleGraph.card_neighborFinset_eq_degree G w
      _ = ∑ _w ∈ U, 3 := Finset.sum_congr rfl fun w _ => hcubic w
      _ = 3 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h3O : 3 * O.card ≤ 3 * U.card := by
    calc
      3 * O.card = ∑ _K ∈ O, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ O, (cut K).card :=
        Finset.sum_le_sum fun K hK => hcut_ge_three K (Set.mem_toFinset.mp hK)
      _ = (O.biUnion cut).card := (Finset.card_biUnion hdisj_cut).symm
      _ ≤ ((Finset.univ ×ˢ U).filter fun p => G.Adj p.1 p.2).card := Finset.card_le_card hsub
      _ = 3 * U.card := htotal
  rw [Set.ncard_eq_toFinset_card' H.oddComponents, Set.ncard_eq_toFinset_card' u]
  change O.card ≤ U.card
  omega

end BergeFulkersonConjecture
