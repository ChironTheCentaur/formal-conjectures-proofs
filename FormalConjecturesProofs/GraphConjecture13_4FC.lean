module

public import FormalConjecturesProofs.SimpleGraphDefs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.Linarith


@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture13

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma dist_getVert_le {G : SimpleGraph α} {u v : α} (p : G.Walk u v) :
    ∀ j : ℕ, G.dist u (p.getVert j) ≤ j := by
  induction p with
  | nil =>
    intro j
    simp
  | @cons u w v hadj q ih =>
    intro j
    cases j with
    | zero => simp
    | succ k =>
      simp only [Walk.getVert_cons_succ]
      have htri : G.dist u (q.getVert k) ≤ G.dist u w + G.dist w (q.getVert k) :=
        hadj.reachable.dist_triangle_left (q.getVert k)
      have h1 : G.dist u w = 1 := dist_eq_one_iff_adj.mpr hadj
      have h2 := ih k
      omega

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma dist_getVert_end_le {G : SimpleGraph α} {u v : α} (p : G.Walk u v) :
    ∀ j : ℕ, j ≤ p.length → G.dist (p.getVert j) v ≤ p.length - j := by
  induction p with
  | nil =>
    intro j hj
    simp
  | @cons u w v hadj q ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [Walk.getVert_zero, Nat.sub_zero]
      exact dist_le (Walk.cons hadj q)
    | succ k =>
      simp only [Walk.getVert_cons_succ, Walk.length_cons, Nat.add_sub_add_right]
      exact ih k (Nat.le_of_succ_le_succ hj)

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma dist_getVert_eq {G : SimpleGraph α} (h : G.Connected) {u v : α}
    {p : G.Walk u v} (hp : p.length = G.dist u v) {j : ℕ} (hj : j ≤ p.length) :
    G.dist u (p.getVert j) = j := by
  have h1 : G.dist u (p.getVert j) ≤ j := dist_getVert_le p j
  have h2 : G.dist (p.getVert j) v ≤ p.length - j := dist_getVert_end_le p j hj
  have h3 : G.dist u v ≤ G.dist u (p.getVert j) + G.dist (p.getVert j) v :=
    h.dist_triangle
  omega

theorem conjecture13 (G : SimpleGraph α) (h : G.Connected) :
    letI maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (Finset.univ_nonempty.image _)
    (G.diam : ℝ) + (maxL : ℝ) - 1 ≤ b G := by
  let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (Finset.univ_nonempty.image _)
  change (G.diam : ℝ) + (maxL : ℝ) - 1 ≤ b G
  have hmaxL_mem : maxL ∈ Finset.univ.image (fun v => indepNeighborsCard G v) :=
    Finset.max'_mem _ _
  obtain ⟨v, -, hv_eq⟩ := Finset.mem_image.mp hmaxL_mem
  obtain ⟨I₀, hI₀⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  let I : Finset α := I₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI_card : I.card = maxL := by
    rw [Finset.card_map, hI₀.card_eq]
    exact hv_eq
  have hI_adj : ∀ w ∈ I, G.Adj v w := by
    intro w hw
    obtain ⟨⟨w', hw'⟩, -, rfl⟩ := Finset.mem_map.mp hw
    exact hw'
  have hI_indep : ∀ w₁ ∈ I, ∀ w₂ ∈ I, ¬ G.Adj w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hadj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw₂
    have hne : a ≠ b := by
      intro heq
      subst heq
      exact hadj.ne rfl
    exact hI₀.isIndepSet (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hne hadj
  obtain ⟨x, y, hxy_dist⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp_len⟩ := h.exists_walk_length_eq_dist x y
  have hp_diam : p.length = G.diam := hp_len.trans hxy_dist
  have hdist_get : ∀ j ≤ G.diam, G.dist x (p.getVert j) = j := by
    intro j hj
    exact dist_getVert_eq h hp_len (hp_diam ▸ hj)
  let k := G.dist x v
  let P_far : Finset ℕ := (Finset.range (G.diam + 1)).filter (fun j => j + 2 ≤ k ∨ k + 2 ≤ j)
  let P_verts : Finset α := P_far.image (fun j => p.getVert j)
  let S : Finset α := P_verts ∪ insert v I
  have hP_dist : ∀ u ∈ P_verts, G.dist x u + 2 ≤ k ∨ k + 2 ≤ G.dist x u := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hj_mem := Finset.mem_filter.mp hj
    have hj_le : j ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem.1)
    rw [hdist_get j hj_le]
    exact hj_mem.2
  have hv_not_I : v ∉ I := fun hvI => (hI_adj v hvI).ne rfl
  have hv_not_P : v ∉ P_verts := by
    intro hvP
    have := hP_dist v hvP
    change k + 2 ≤ k ∨ k + 2 ≤ k at this
    omega
  have hI_not_P : ∀ w ∈ I, w ∉ P_verts := by
    intro w hwI hwP
    have hdiff := (hI_adj w hwI).diff_dist_adj (u := x)
    have hfar := hP_dist w hwP
    change G.dist x w = k ∨ G.dist x w = k + 1 ∨ G.dist x w = k - 1 at hdiff
    omega
  have hP_disj : Disjoint P_verts (insert v I) := by
    rw [Finset.disjoint_left]
    intro u huP huV
    rcases Finset.mem_insert.mp huV with rfl | huI
    · exact hv_not_P huP
    · exact hI_not_P u huI huP
  have hP_inj : Set.InjOn (fun j => p.getVert j) (P_far : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁ ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1)
    have h2 : j₂ ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1)
    have hd := congrArg (G.dist x) heq
    rw [hdist_get j₁ h1, hdist_get j₂ h2] at hd
    exact hd
  have hP_verts_card : P_verts.card = P_far.card :=
    Finset.card_image_of_injOn hP_inj
  have hS_card : S.card = P_far.card + maxL + 1 := by
    rw [Finset.card_union_of_disjoint hP_disj, Finset.card_insert_of_notMem hv_not_I,
      hP_verts_card, hI_card]
    omega
  have hP_far_bound : G.diam + 1 ≤ P_far.card + 3 := by
    let P_near : Finset ℕ :=
      (Finset.range (G.diam + 1)).filter (fun j => ¬ (j + 2 ≤ k ∨ k + 2 ≤ j))
    have hdisj : Disjoint P_far P_near := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
    have hunion : P_far ∪ P_near = Finset.range (G.diam + 1) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, P_far, P_near]
      tauto
    have hsum : P_far.card + P_near.card = G.diam + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    have hsub : P_near ⊆ ({k - 1, k, k + 1} : Finset ℕ) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcard_near : P_near.card ≤ 3 := by
      calc P_near.card
        _ ≤ ({k - 1, k, k + 1} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ ({k, k + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({k + 1} : Finset ℕ).card + 1 + 1 := by
            have := Finset.card_insert_le k ({k + 1} : Finset ℕ)
            omega
        _ = 3 := by simp
    omega
  have hS_bip : (G.induce (S : Set α)).IsBipartite := by
    let c : α → Fin 2 := fun u =>
      if u ∈ I then ⟨(k + 1) % 2, Nat.mod_lt _ (by decide)⟩
      else ⟨(G.dist x u) % 2, Nat.mod_lt _ (by decide)⟩
    refine ⟨Coloring.mk (fun u => c u.1) ?_⟩
    intro ⟨a, ha⟩ ⟨b, hb⟩ hadj hceq
    change G.Adj a b at hadj
    change c a = c b at hceq
    have haS : a ∈ S := Finset.mem_coe.mp ha
    have hbS : b ∈ S := Finset.mem_coe.mp hb
    have hdiff_ab := hadj.diff_dist_adj (u := x)
    have hne_ab : a ≠ b := G.ne_of_adj hadj
    have hmem_cases : ∀ u ∈ S, u ∈ P_verts ∨ u = v ∨ u ∈ I := by
      intro u hu
      rcases Finset.mem_union.mp hu with huP | huVI
      · exact Or.inl huP
      · rcases Finset.mem_insert.mp huVI with rfl | huI
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr huI)
    rcases hmem_cases a haS with haP | rfl | haI <;>
    rcases hmem_cases b hbS with hbP | rfl | hbI
    · have ha_not_I : a ∉ I := fun hI => hI_not_P a hI haP
      have hb_not_I : b ∉ I := fun hI => hI_not_P b hI hbP
      have hcval : G.dist x a % 2 = G.dist x b % 2 := by
        have := congrArg Fin.val hceq
        simpa [c, ha_not_I, hb_not_I] using this
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp haP
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hbP
      have hj₁_le : j₁ ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1)
      have hj₂_le : j₂ ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1)
      have hne_j : j₁ ≠ j₂ := fun hjj => hne_ab (congrArg p.getVert hjj)
      rw [hdist_get j₁ hj₁_le, hdist_get j₂ hj₂_le] at hdiff_ab hcval
      omega
    · have ha_far := hP_dist a haP
      change k = G.dist x a ∨ k = G.dist x a + 1 ∨ k = G.dist x a - 1 at hdiff_ab
      omega
    · have ha_not_I : a ∉ I := fun hI => hI_not_P a hI haP
      have hcval : G.dist x a % 2 = (k + 1) % 2 := by
        have := congrArg Fin.val hceq
        simpa [c, ha_not_I, hbI] using this
      have ha_far := hP_dist a haP
      have hb_diff := (hI_adj b hbI).diff_dist_adj (u := x)
      change G.dist x b = k ∨ G.dist x b = k + 1 ∨ G.dist x b = k - 1 at hb_diff
      omega
    · have hb_far := hP_dist b hbP
      change G.dist x b = k ∨ G.dist x b = k + 1 ∨ G.dist x b = k - 1 at hdiff_ab
      omega
    · exact hne_ab rfl
    · have hcval : k % 2 = (k + 1) % 2 := by
        have := congrArg Fin.val hceq
        simpa [c, hv_not_I, hbI, k] using this
      omega
    · have hb_not_I : b ∉ I := fun hI => hI_not_P b hI hbP
      have hcval : (k + 1) % 2 = G.dist x b % 2 := by
        have := congrArg Fin.val hceq
        simpa [c, haI, hb_not_I] using this
      have hb_far := hP_dist b hbP
      have ha_diff := (hI_adj a haI).diff_dist_adj (u := x)
      change G.dist x a = k ∨ G.dist x a = k + 1 ∨ G.dist x a = k - 1 at ha_diff
      omega
    · have hcval : (k + 1) % 2 = k % 2 := by
        have := congrArg Fin.val hceq
        simpa [c, haI, hv_not_I, k] using this
      omega
    · exact hI_indep a haI b hbI hadj
  have hS_le_b : S.card ≤ largestInducedBipartiteSubgraphSize G := by
    apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
    · exact ⟨S, hS_bip, rfl⟩
  have hS_le_b_real : (S.card : ℝ) ≤ b G := by
    simpa [b] using (Nat.cast_le (α := ℝ)).mpr hS_le_b
  have hcard_real : (G.diam : ℝ) + (maxL : ℝ) - 1 ≤ (S.card : ℝ) := by
    have hnat : G.diam + maxL ≤ S.card + 1 := by omega
    have hreal : (G.diam : ℝ) + (maxL : ℝ) ≤ (S.card : ℝ) + 1 := by
      exact_mod_cast hnat
    linarith
  linarith

end WrittenOnTheWallII.GraphConjecture13

namespace WrittenOnTheWallII.GraphConjecture4

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

private noncomputable def subgraphLeaves {G : SimpleGraph α} (T : Subgraph G) : Finset α :=
  open scoped Classical in
  T.verts.toFinset.filter (fun v => T.degree v = 1)

omit [DecidableEq α] in
private lemma mem_subgraphLeaves_iff {G : SimpleGraph α} (T : Subgraph G) (v : α) :
    v ∈ subgraphLeaves T ↔ v ∈ T.verts ∧ ∃! w, T.Adj v w := by
  classical
  simp [subgraphLeaves, Subgraph.degree_eq_one_iff_existsUnique_adj]

omit [DecidableEq α] in
private lemma natCard_verts_eq_card {G : SimpleGraph α} (T : Subgraph G) (s : Finset α)
    (hs : ∀ v, v ∈ s ↔ v ∈ T.verts) :
    Nat.card T.verts = s.card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  congr 1
  ext v
  simp [hs]

private lemma natCard_coe_edgeSet_eq_card {G : SimpleGraph α} (T : Subgraph G)
    (E : Finset (Sym2 α)) (hE : ∀ e, e ∈ E ↔ e ∈ T.edgeSet) :
    Nat.card T.coe.edgeSet = E.card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have hinj : Function.Injective (Sym2.map (Subtype.val : T.verts → α)) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext e
  simp only [Finset.mem_image, Set.mem_toFinset, ← Subgraph.image_coe_edgeSet_coe,
    Set.mem_image, hE]

omit [Fintype α] [DecidableEq α] in
private lemma exists_adj_mem_not_mem {G : SimpleGraph α} {s : Set α} {x y : α}
    (p : G.Walk x y) (hx : x ∈ s) (hy : y ∉ s) :
    ∃ a b : α, a ∈ s ∧ b ∉ s ∧ G.Adj a b := by
  induction p with
  | nil => exact absurd hx hy
  | @cons u w v hadj q ih =>
    by_cases hw : w ∈ s
    · exact ih hw hy
    · exact ⟨u, w, hx, hw, hadj⟩

private lemma exists_spanning_tree_le_leaves (G : SimpleGraph α) (h_conn : G.Connected) :
    ∀ n : ℕ, ∀ T₀ : Subgraph G, IsTree T₀.coe →
      Fintype.card α - Nat.card T₀.verts = n →
      ∃ T : Subgraph G, T.IsSpanning ∧ IsTree T.coe ∧
        (subgraphLeaves T₀).card ≤ (subgraphLeaves T).card := by
  classical
  intro n
  induction n with
  | zero =>
    intro T₀ hT₀ hcard
    let V₀ : Finset α := Finset.univ.filter (fun v : α => v ∈ T₀.verts)
    have hV₀_card : Nat.card T₀.verts = V₀.card :=
      natCard_verts_eq_card T₀ V₀ (fun v => by simp [V₀])
    have hcard_le : V₀.card ≤ Fintype.card α := V₀.card_le_univ
    have hcard_eq : V₀.card = (Finset.univ : Finset α).card := by
      rw [Finset.card_univ]; omega
    have hV₀_eq : V₀ = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_eq.ge
    have hspan : T₀.IsSpanning := by
      rw [Subgraph.isSpanning_iff, Set.eq_univ_iff_forall]
      intro v
      have hv : v ∈ V₀ := hV₀_eq ▸ Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    exact ⟨T₀, hspan, hT₀, le_rfl⟩
  | succ m ih =>
    intro T₀ hT₀ hcard
    let V₀ : Finset α := Finset.univ.filter (fun v : α => v ∈ T₀.verts)
    have hV₀_card : Nat.card T₀.verts = V₀.card :=
      natCard_verts_eq_card T₀ V₀ (fun v => by simp [V₀])
    have hnot_all : ∃ y : α, y ∉ T₀.verts := by
      by_contra hall
      push Not at hall
      have hV₀_eq : V₀ = Finset.univ := by ext v; simp [V₀, hall v]
      have hEq : Nat.card T₀.verts = Fintype.card α := by
        rw [hV₀_card, hV₀_eq, Finset.card_univ]
      omega
    obtain ⟨y, hy⟩ := hnot_all
    obtain ⟨⟨x, hx⟩⟩ := hT₀.connected.nonempty
    obtain ⟨p⟩ := h_conn x y
    obtain ⟨a, b, ha, hb, hab⟩ := exists_adj_mem_not_mem p hx hy
    have hba_ne : b ≠ a := fun h => hb (h ▸ ha)
    let T₁ : Subgraph G := {
      verts := insert b T₀.verts
      Adj := fun u v => T₀.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      adj_sub := by
        intro u v huv
        rcases huv with h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact T₀.adj_sub h0
        · exact hab
        · exact hab.symm
      edge_vert := by
        intro u v huv
        rcases huv with h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (T₀.edge_vert h0)
        · exact Or.inr ha
        · exact Or.inl rfl
      symm := ⟨fun u v huv => by
        rcases huv with h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (T₀.symm.symm _ _ h0)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    }
    have hle : T₀ ≤ T₁ := ⟨fun v hv => Or.inr hv, fun u v huv => Or.inl huv⟩
    have hT₁_conn : T₁.coe.Connected := by
      have : Nonempty T₁.verts := ⟨⟨b, Or.inl rfl⟩⟩
      have hreach_a : ∀ u : T₁.verts, T₁.coe.Reachable ⟨a, Or.inr ha⟩ u := by
        intro ⟨u, hu⟩
        rcases hu with rfl | hu0
        · exact Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · obtain ⟨q⟩ := hT₀.connected ⟨a, ha⟩ ⟨u, hu0⟩
          exact ⟨q.map (Subgraph.inclusion hle)⟩
      exact ⟨fun u v => (hreach_a u).symm.trans (hreach_a v)⟩
    have hT₁_verts_card : Nat.card T₁.verts = Nat.card T₀.verts + 1 := by
      have h1 : Nat.card T₁.verts = (insert b V₀).card :=
        natCard_verts_eq_card T₁ (insert b V₀) (fun z => by simp [V₀, T₁])
      rw [h1, Finset.card_insert_of_notMem (by simp [V₀, hb]), hV₀_card]
    let E₀ : Finset (Sym2 α) := Finset.univ.filter (fun e : Sym2 α => e ∈ T₀.edgeSet)
    have hE₀_card : Nat.card T₀.coe.edgeSet = E₀.card :=
      natCard_coe_edgeSet_eq_card T₀ E₀ (fun e => by simp [E₀])
    have hab_not_E₀ : s(a, b) ∉ E₀ := by
      simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and, Subgraph.mem_edgeSet]
      intro h0
      exact hb (T₀.edge_vert (T₀.symm.symm _ _ h0))
    have hT₁_edges_card : Nat.card T₁.coe.edgeSet = Nat.card T₀.coe.edgeSet + 1 := by
      have h1 : Nat.card T₁.coe.edgeSet = (insert s(a, b) E₀).card := by
        apply natCard_coe_edgeSet_eq_card
        intro e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [E₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Subgraph.mem_edgeSet, Sym2.eq_iff]
          change (((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∨ T₀.Adj u v) ↔
            (T₀.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a))
          tauto
      rw [h1, Finset.card_insert_of_notMem hab_not_E₀, hE₀_card]
    have hT₀_card_eq : Nat.card T₀.coe.edgeSet + 1 = Nat.card T₀.verts :=
      (isTree_iff_connected_and_card.mp hT₀).2
    have hT₁_tree : IsTree T₁.coe := by
      rw [isTree_iff_connected_and_card]
      exact ⟨hT₁_conn, by omega⟩
    have hT₁_diff_card : Fintype.card α - Nat.card T₁.verts = m := by
      omega
    have hleaves_le : (subgraphLeaves T₀).card ≤ (subgraphLeaves T₁).card := by
      have hb_mem_L₁ : b ∈ subgraphLeaves T₁ := by
        rw [mem_subgraphLeaves_iff]
        refine ⟨Or.inl rfl, ⟨a, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩⟩
        intro w hw
        rcases hw with h0 | ⟨hba, -⟩ | ⟨-, rfl⟩
        · exact absurd (T₀.edge_vert h0) hb
        · exact absurd hba hba_ne
        · rfl
      have hsub : (subgraphLeaves T₀).erase a ⊆ (subgraphLeaves T₁).erase b := by
        intro z hz
        obtain ⟨hza, hzL₀⟩ := Finset.mem_erase.mp hz
        obtain ⟨hzV₀, hzuniq⟩ := (mem_subgraphLeaves_iff T₀ z).mp hzL₀
        have hzb : z ≠ b := fun h => hb (h ▸ hzV₀)
        have hadj_iff : ∀ w, T₁.Adj z w ↔ T₀.Adj z w := by
          intro w
          change (T₀.Adj z w ∨ (z = a ∧ w = b) ∨ (z = b ∧ w = a)) ↔ T₀.Adj z w
          simp [hza, hzb]
        refine Finset.mem_erase.mpr ⟨hzb, (mem_subgraphLeaves_iff T₁ z).mpr ⟨Or.inr hzV₀, ?_⟩⟩
        simpa only [hadj_iff] using hzuniq
      calc (subgraphLeaves T₀).card
        _ ≤ ((subgraphLeaves T₀).erase a).card + 1 := by
            by_cases haL : a ∈ subgraphLeaves T₀
            · rw [Finset.card_erase_add_one haL]
            · rw [Finset.erase_eq_of_notMem haL]; omega
        _ ≤ ((subgraphLeaves T₁).erase b).card + 1 :=
            Nat.add_le_add_right (Finset.card_le_card hsub) 1
        _ = (subgraphLeaves T₁).card := Finset.card_erase_add_one hb_mem_L₁
    obtain ⟨T, hT_span, hT_tree, hT_leaves⟩ := ih T₁ hT₁_tree hT₁_diff_card
    exact ⟨T, hT_span, hT_tree, le_trans hleaves_le hT_leaves⟩

omit [DecidableEq α] in
private lemma le_Ls_of_spanning_tree (G : SimpleGraph α) [DecidableRel G.Adj]
    (T : Subgraph G) (hspan : T.IsSpanning) (htree : IsTree T.coe) :
    ((subgraphLeaves T).card : ℝ) ≤ Ls G := by
  classical
  unfold Ls
  apply le_csSup
  · refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro r ⟨T', -, rfl⟩
    dsimp only
    exact_mod_cast (T'.verts.toFinset.filter (fun v => T'.degree v = 1)).card_le_univ
  · exact ⟨T, ⟨hspan, htree⟩, rfl⟩

theorem conjecture4 (G : SimpleGraph α) [DecidableRel G.Adj] [Nontrivial α] (h_conn : G.Connected) :
    NG G - 1 ≤ Ls G := by
  classical
  by_cases hne : (compl G).edgeFinset.Nonempty
  · have ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ x y =>
      have hxy_compl : (compl G).Adj x y := mem_edgeFinset.mp he
      have hxy_ne : x ≠ y := hxy_compl.1
      have hxy_not_adj : ¬ G.Adj x y := hxy_compl.2
      obtain ⟨p, hp⟩ := h_conn.exists_walk_length_eq_dist x y
      have hdist_ne_zero : G.dist x y ≠ 0 :=
        dist_ne_zero_iff_ne_and_reachable.mpr ⟨hxy_ne, h_conn x y⟩
      have hdist_ne_one : G.dist x y ≠ 1 := by
        rw [ne_eq, dist_eq_one_iff_adj]
        exact hxy_not_adj
      have hdist_gt_one : 1 < G.dist x y := by omega
      obtain ⟨u, w, v, huw, hwv, huv_not_adj, huv_ne⟩ :=
        Walk.exists_adj_adj_not_adj_ne hp hdist_gt_one
      have hvw : G.Adj v w := hwv.symm
      have hvw_ne : v ≠ w := G.ne_of_adj hvw
      let Nu : Finset α := G.neighborFinset u
      let Nv : Finset α := G.neighborFinset v
      have hu_not_Nu : u ∉ Nu := by simp [Nu]
      have hv_not_Nv : v ∉ Nv := by simp [Nv]
      have hu_not_Nv : u ∉ Nv := by simp [Nv, adj_comm, huv_not_adj]
      have hv_not_Nu : v ∉ Nu := by simp [Nu, huv_not_adj]
      have hw_Nu : w ∈ Nu := by simp [Nu, huw]
      let T₀ : Subgraph G := {
        verts := {u, v} ∪ G.neighborSet u ∪ G.neighborSet v
        Adj := fun a b =>
          (a = u ∧ G.Adj u b) ∨ (b = u ∧ G.Adj u a) ∨
          (a = v ∧ G.Adj v b ∧ (b = w ∨ ¬ G.Adj u b)) ∨
          (b = v ∧ G.Adj v a ∧ (a = w ∨ ¬ G.Adj u a))
        adj_sub := by
          intro a b hab
          rcases hab with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩
          · exact h
          · exact h.symm
          · exact h
          · exact h.symm
        edge_vert := by
          intro a b hab
          rcases hab with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inr h
        symm := ⟨fun a b hab => by
          rcases hab with h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))⟩
      }
      have hw_T₀ : w ∈ T₀.verts := Or.inl (Or.inr huw)
      have hu_T₀ : u ∈ T₀.verts := Or.inl (Or.inl (Or.inl rfl))
      have hv_T₀ : v ∈ T₀.verts := Or.inl (Or.inl (Or.inr rfl))
      have hT₀_conn : T₀.coe.Connected := by
        have : Nonempty T₀.verts := ⟨⟨w, hw_T₀⟩⟩
        have hreach_w : ∀ z : T₀.verts, T₀.coe.Reachable ⟨w, hw_T₀⟩ z := by
          intro ⟨z, hz⟩
          have hwu_T₀ : T₀.coe.Adj ⟨w, hw_T₀⟩ ⟨u, hu_T₀⟩ := Or.inr (Or.inl ⟨rfl, huw⟩)
          have hwv_T₀ : T₀.coe.Adj ⟨w, hw_T₀⟩ ⟨v, hv_T₀⟩ :=
            Or.inr (Or.inr (Or.inr ⟨rfl, hvw, Or.inl rfl⟩))
          rcases hz with (hzuv | hzu) | hzv
          · rcases hzuv with rfl | rfl
            · exact hwu_T₀.reachable
            · exact hwv_T₀.reachable
          · have huz_T₀ : T₀.coe.Adj ⟨u, hu_T₀⟩ ⟨z, Or.inl (Or.inr hzu)⟩ :=
              Or.inl ⟨rfl, hzu⟩
            exact hwu_T₀.reachable.trans huz_T₀.reachable
          · by_cases hzu : G.Adj u z
            · have huz_T₀ : T₀.coe.Adj ⟨u, hu_T₀⟩ ⟨z, Or.inr hzv⟩ :=
                Or.inl ⟨rfl, hzu⟩
              exact hwu_T₀.reachable.trans huz_T₀.reachable
            · have hvz_T₀ : T₀.coe.Adj ⟨v, hv_T₀⟩ ⟨z, Or.inr hzv⟩ :=
                Or.inr (Or.inr (Or.inl ⟨rfl, hzv, Or.inr hzu⟩))
              exact hwv_T₀.reachable.trans hvz_T₀.reachable
        exact ⟨fun a b => (hreach_w a).symm.trans (hreach_w b)⟩
      have hT₀_verts_card : Nat.card T₀.verts = (Nu ∪ Nv).card + 2 := by
        have h1 : Nat.card T₀.verts = (insert u (insert v (Nu ∪ Nv))).card := by
          apply natCard_verts_eq_card
          intro z
          simp only [Finset.mem_insert, Finset.mem_union, mem_neighborFinset, Nu, Nv, T₀,
            Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, mem_neighborSet]
          tauto
        rw [h1,
          Finset.card_insert_of_notMem (by simp [huv_ne, hu_not_Nu, hu_not_Nv]),
          Finset.card_insert_of_notMem (by simp [hv_not_Nu, hv_not_Nv])]
      let Eu : Finset (Sym2 α) := Nu.image (fun a => s(u, a))
      let Ev : Finset (Sym2 α) := (insert w (Nv \ Nu)).image (fun b => s(v, b))
      have hEu_card : Eu.card = Nu.card := by
        apply Finset.card_image_of_injOn
        intro a ha b hb heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨-, rfl⟩ | ⟨hbu, -⟩
        · rfl
        · exact absurd (hbu ▸ hb) hu_not_Nu
      have hEv_card : Ev.card = (Nv \ Nu).card + 1 := by
        have hw_not_sdiff : w ∉ Nv \ Nu := by simp [hw_Nu]
        rw [Finset.card_image_of_injOn, Finset.card_insert_of_notMem hw_not_sdiff]
        intro a ha b hb heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨-, rfl⟩ | ⟨hbv, -⟩
        · rfl
        · rcases Finset.mem_insert.mp hb with hbw | hb'
          · exact absurd (hbv.trans hbw) hvw_ne
          · exact absurd (hbv ▸ (Finset.mem_sdiff.mp hb').1) hv_not_Nv
      have hEu_Ev_disj : Disjoint Eu Ev := by
        rw [Finset.disjoint_left]
        intro e' heu hev
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp heu
        obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hev
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hvu, -⟩ | ⟨hva, -⟩
        · exact huv_ne hvu.symm
        · exact hv_not_Nu (hva ▸ ha)
      have hT₀_edges_card : Nat.card T₀.coe.edgeSet = (Nu ∪ Nv).card + 1 := by
        have h1 : Nat.card T₀.coe.edgeSet = (Eu ∪ Ev).card := by
          apply natCard_coe_edgeSet_eq_card
          intro e'
          induction e' using Sym2.ind with
          | _ a b =>
            simp only [Subgraph.mem_edgeSet, Finset.mem_union, Finset.mem_image,
              Finset.mem_insert, Finset.mem_sdiff, mem_neighborFinset, Sym2.eq_iff,
              Eu, Ev, Nu, Nv]
            change ((∃ x, G.Adj u x ∧ (u = a ∧ x = b ∨ u = b ∧ x = a)) ∨
              (∃ y, (y = w ∨ G.Adj v y ∧ ¬ G.Adj u y) ∧ (v = a ∧ y = b ∨ v = b ∧ y = a))) ↔
              ((a = u ∧ G.Adj u b) ∨ (b = u ∧ G.Adj u a) ∨
                (a = v ∧ G.Adj v b ∧ (b = w ∨ ¬ G.Adj u b)) ∨
                (b = v ∧ G.Adj v a ∧ (a = w ∨ ¬ G.Adj u a)))
            constructor
            · rintro (⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨y, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
              · exact Or.inl ⟨rfl, hx⟩
              · exact Or.inr (Or.inl ⟨rfl, hx⟩)
              · rcases hy with rfl | ⟨hyv, hyn⟩
                · exact Or.inr (Or.inr (Or.inl ⟨rfl, hvw, Or.inl rfl⟩))
                · exact Or.inr (Or.inr (Or.inl ⟨rfl, hyv, Or.inr hyn⟩))
              · rcases hy with rfl | ⟨hyv, hyn⟩
                · exact Or.inr (Or.inr (Or.inr ⟨rfl, hvw, Or.inl rfl⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨rfl, hyv, Or.inr hyn⟩))
            · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h, hw'⟩ | ⟨rfl, h, hw'⟩)
              · exact Or.inl ⟨b, h, Or.inl ⟨rfl, rfl⟩⟩
              · exact Or.inl ⟨a, h, Or.inr ⟨rfl, rfl⟩⟩
              · refine Or.inr ⟨b, ?_, Or.inl ⟨rfl, rfl⟩⟩
                rcases hw' with rfl | hn
                · exact Or.inl rfl
                · exact Or.inr ⟨h, hn⟩
              · refine Or.inr ⟨a, ?_, Or.inr ⟨rfl, rfl⟩⟩
                rcases hw' with rfl | hn
                · exact Or.inl rfl
                · exact Or.inr ⟨h, hn⟩
        rw [h1, Finset.card_union_of_disjoint hEu_Ev_disj, hEu_card, hEv_card]
        have hunion : Nu ∪ (Nv \ Nu) = Nu ∪ Nv := Finset.union_sdiff_self_eq_union
        have hdisj : Disjoint Nu (Nv \ Nu) := disjoint_sdiff_self_right
        have hcard_u : (Nu ∪ Nv).card = Nu.card + (Nv \ Nu).card := by
          rw [← hunion, Finset.card_union_of_disjoint hdisj]
        omega
      have hT₀_tree : IsTree T₀.coe := by
        rw [isTree_iff_connected_and_card]
        exact ⟨hT₀_conn, by rw [hT₀_edges_card, hT₀_verts_card]⟩
      have hleaves_T₀ : ((Nu ∪ Nv).erase w).card ≤ (subgraphLeaves T₀).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨hzw, hzU⟩ := Finset.mem_erase.mp hz
        have hzu : z ≠ u := fun h => by
          subst h; exact (Finset.mem_union.mp hzU).elim hu_not_Nu hu_not_Nv
        have hzv : z ≠ v := fun h => by
          subst h; exact (Finset.mem_union.mp hzU).elim hv_not_Nu hv_not_Nv
        have hzV : z ∈ T₀.verts := by
          rcases Finset.mem_union.mp hzU with hzNu | hzNv
          · exact Or.inl (Or.inr ((mem_neighborFinset _ _ _).mp hzNu))
          · exact Or.inr ((mem_neighborFinset _ _ _).mp hzNv)
        rw [mem_subgraphLeaves_iff]
        refine ⟨hzV, ?_⟩
        by_cases hzu_adj : G.Adj u z
        · refine ⟨u, Or.inr (Or.inl ⟨rfl, hzu_adj⟩), ?_⟩
          intro b hb
          rcases hb with ⟨hzu', -⟩ | ⟨rfl, -⟩ | ⟨hzv', -⟩ | ⟨rfl, -, hzw' | hnot⟩
          · exact absurd hzu' hzu
          · rfl
          · exact absurd hzv' hzv
          · exact absurd hzw' hzw
          · exact absurd hzu_adj hnot
        · have hzv_adj : G.Adj v z := by
            rcases Finset.mem_union.mp hzU with hzNu | hzNv
            · exact absurd ((mem_neighborFinset _ _ _).mp hzNu) hzu_adj
            · exact (mem_neighborFinset _ _ _).mp hzNv
          refine ⟨v, Or.inr (Or.inr (Or.inr ⟨rfl, hzv_adj, Or.inr hzu_adj⟩)), ?_⟩
          intro b hb
          rcases hb with ⟨hzu', -⟩ | ⟨rfl, hzu'⟩ | ⟨hzv', -⟩ | ⟨rfl, -, -⟩
          · exact absurd hzu' hzu
          · exact absurd hzu' hzu_adj
          · exact absurd hzv' hzv
          · rfl
      obtain ⟨T, hT_span, hT_tree, hT_leaves⟩ :=
        exists_spanning_tree_le_leaves G h_conn
          (Fintype.card α - Nat.card T₀.verts) T₀ hT₀_tree rfl
      have hNG_le : NG G ≤ ((Nu ∪ Nv).card : ℝ) := by
        unfold NG
        rw [dite_eq_left hne]
        have huv_mem : s(u, v) ∈ (compl G).edgeFinset := by
          rw [mem_edgeFinset]
          exact ⟨huv_ne, huv_not_adj⟩
        have hmin := Finset.min'_le
          ((compl G).edgeFinset.image (non_edge_neighborhood_card G))
          (non_edge_neighborhood_card G s(u, v))
          (Finset.mem_image_of_mem _ huv_mem)
        simpa [non_edge_neighborhood_card, Nu, Nv] using (Nat.cast_le (α := ℝ)).mpr hmin
      have hw_mem_U : w ∈ Nu ∪ Nv := Finset.mem_union_left _ hw_Nu
      have hcard_erase : ((Nu ∪ Nv).erase w).card + 1 = (Nu ∪ Nv).card :=
        Finset.card_erase_add_one hw_mem_U
      have hcard_erase_real : ((Nu ∪ Nv).card : ℝ) - 1 = (((Nu ∪ Nv).erase w).card : ℝ) := by
        have : (((Nu ∪ Nv).erase w).card : ℝ) + 1 = ((Nu ∪ Nv).card : ℝ) := by
          exact_mod_cast hcard_erase
        linarith
      have hle_T : (((Nu ∪ Nv).erase w).card : ℝ) ≤ ((subgraphLeaves T).card : ℝ) := by
        exact_mod_cast le_trans hleaves_T₀ hT_leaves
      have hT_le_Ls := le_Ls_of_spanning_tree G T hT_span hT_tree
      linarith
  · have hNG_eq : NG G = (Fintype.card α : ℝ) := by
      unfold NG
      rw [dite_eq_right hne]
    have hcomplete : ∀ x y : α, x ≠ y → G.Adj x y := by
      intro x y hxy
      by_contra hnot
      have hmem : s(x, y) ∈ (compl G).edgeFinset := by
        rw [mem_edgeFinset]
        exact ⟨hxy, hnot⟩
      exact hne ⟨s(x, y), hmem⟩
    obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
    let T_star : Subgraph G := {
      verts := Set.univ
      Adj := fun x y => (x = v₀ ∧ y ≠ v₀) ∨ (y = v₀ ∧ x ≠ v₀)
      adj_sub := by
        intro x y hxy
        rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
        · exact hcomplete x y hy.symm
        · exact hcomplete x y hx
      edge_vert := fun _ => trivial
      symm := ⟨fun x y hxy => by
        rcases hxy with h | h
        · exact Or.inr h
        · exact Or.inl h⟩
    }
    have hstar_span : T_star.IsSpanning := by
      rw [Subgraph.isSpanning_iff]
    have hstar_conn : T_star.coe.Connected := by
      have : Nonempty T_star.verts := ⟨⟨v₀, trivial⟩⟩
      have hreach : ∀ x : T_star.verts, T_star.coe.Reachable ⟨v₀, trivial⟩ x := by
        intro ⟨x, _⟩
        by_cases hx : x = v₀
        · subst hx; exact Reachable.refl _
        · exact Adj.reachable (Or.inl ⟨rfl, hx⟩)
      exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
    have hstar_edges_card : Nat.card T_star.coe.edgeSet + 1 = Nat.card T_star.verts := by
      have h1 : Nat.card T_star.coe.edgeSet =
          ((Finset.univ.erase v₀).image (fun x => s(v₀, x))).card := by
        apply natCard_coe_edgeSet_eq_card
        intro e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Subgraph.mem_edgeSet, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true, Sym2.eq_iff]
          change (∃ a, a ≠ v₀ ∧ (v₀ = x ∧ a = y ∨ v₀ = y ∧ a = x)) ↔
            ((x = v₀ ∧ y ≠ v₀) ∨ (y = v₀ ∧ x ≠ v₀))
          constructor
          · rintro ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact Or.inl ⟨rfl, ha⟩
            · exact Or.inr ⟨rfl, ha⟩
          · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
            · exact ⟨y, hy, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨x, hx, Or.inr ⟨rfl, rfl⟩⟩
      have h2 : Nat.card T_star.verts = (Finset.univ : Finset α).card :=
        natCard_verts_eq_card T_star Finset.univ (fun x => by simp [T_star])
      rw [h1, h2, Finset.card_image_of_injOn]
      · exact Finset.card_erase_add_one (Finset.mem_univ v₀)
      · intro a ha b hb heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨-, rfl⟩ | ⟨hbv, -⟩
        · rfl
        · exact absurd hbv.symm (Finset.mem_erase.mp hb).1
    have hstar_tree : IsTree T_star.coe := by
      rw [isTree_iff_connected_and_card]
      exact ⟨hstar_conn, hstar_edges_card⟩
    have hstar_leaves : (Finset.univ.erase v₀).card ≤ (subgraphLeaves T_star).card := by
      apply Finset.card_le_card
      intro z hz
      have hzv : z ≠ v₀ := (Finset.mem_erase.mp hz).1
      rw [mem_subgraphLeaves_iff]
      refine ⟨trivial, ⟨v₀, Or.inr ⟨rfl, hzv⟩, ?_⟩⟩
      intro w hw
      rcases hw with ⟨hz', -⟩ | ⟨rfl, -⟩
      · exact absurd hz' hzv
      · rfl
    have hcard_univ : (Finset.univ.erase v₀).card + 1 = Fintype.card α := by
      rw [Finset.card_erase_add_one (Finset.mem_univ v₀), Finset.card_univ]
    have hcard_real : (Fintype.card α : ℝ) - 1 ≤ ((subgraphLeaves T_star).card : ℝ) := by
      have h1 : (((Finset.univ.erase v₀).card : ℝ) + 1) = (Fintype.card α : ℝ) := by
        exact_mod_cast hcard_univ
      have h2 : ((Finset.univ.erase v₀).card : ℝ) ≤ ((subgraphLeaves T_star).card : ℝ) := by
        exact_mod_cast hstar_leaves
      linarith
    have hstar_le_Ls := le_Ls_of_spanning_tree G T_star hstar_span hstar_tree
    linarith

end WrittenOnTheWallII.GraphConjecture4
