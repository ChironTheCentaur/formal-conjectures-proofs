module

public import FormalConjecturesProofs.SimpleGraphDefs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

@[expose] public section

set_option autoImplicit false

namespace WrittenOnTheWallII.GraphConjecture5

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

open scoped Classical in
theorem conjecture5 (G : SimpleGraph V) (h_conn : G.Connected) :
    letI centers := { v : V | G.eccent v = G.radius }
    letI r_nat := G.radius.toNat
    letI sphere_verts (v : V) : Set V := { w | G.dist v w = r_nat }
    letI sphere_size (v : V) : ℝ := ↑(Finset.univ.filter (fun w => w ∈ sphere_verts v)).card
    letI max_sphere_size := sSup (sphere_size '' centers)
    max_sphere_size ≤ Ls G := by
  let centers := { v : V | G.eccent v = G.radius }
  let r_nat := G.radius.toNat
  let sphere_verts (v : V) : Set V := { w | G.dist v w = r_nat }
  let sphere_size (v : V) : ℝ := ↑(Finset.univ.filter (fun w => w ∈ sphere_verts v)).card
  change sSup (sphere_size '' centers) ≤ Ls G
  have hcenters_ne : (sphere_size '' centers).Nonempty := by
    obtain ⟨v₀, hv₀⟩ := G.exists_eccent_eq_radius
    exact ⟨sphere_size v₀, v₀, hv₀, rfl⟩
  apply csSup_le hcenters_ne
  rintro _ ⟨v, hv, rfl⟩
  have hr_ne_top : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr h_conn
  have hr_ne_zero : G.radius ≠ 0 := G.radius_ne_zero_of_nontrivial
  have hr_pos : 1 ≤ r_nat := by
    have h0 : r_nat ≠ 0 := by
      intro h0
      have h' := ENat.toNat_eq_zero.mp h0
      rcases h' with h' | h'
      · exact hr_ne_zero h'
      · exact hr_ne_top h'
    omega
  have hdist_le_r : ∀ u : V, G.dist v u ≤ r_nat := fun u =>
    ENat.toNat_le_toNat (hv ▸ G.edist_le_eccent) hr_ne_top
  -- Build a BFS parent map rooted at v using shortest walks from v
  let shortest (w : V) : G.Walk v w :=
    Classical.choose (h_conn.exists_walk_length_eq_dist v w)
  have hshortest_len : ∀ w : V, (shortest w).length = G.dist v w := fun w =>
    Classical.choose_spec (h_conn.exists_walk_length_eq_dist v w)
  let parent (w : V) : V := (shortest w).penultimate
  have hparent_not_nil : ∀ {w : V}, w ≠ v → ¬ (shortest w).Nil := by
    intro w hw
    rw [Walk.not_nil_iff_lt_length, hshortest_len w]
    exact h_conn.pos_dist_of_ne hw.symm
  have hparent_adj : ∀ {w : V}, w ≠ v → G.Adj (parent w) w := fun {w} hw =>
    (shortest w).adj_penultimate (hparent_not_nil hw)
  have hparent_dist : ∀ {w : V}, w ≠ v → G.dist v (parent w) + 1 = G.dist v w := by
    intro w hw
    have hsub : (shortest w).dropLast.IsSubwalk (shortest w) :=
      (Walk.isSubwalk_rfl (shortest w)).dropLast
    have hdl_dist : (shortest w).dropLast.length = G.dist v (parent w) :=
      SimpleGraph.length_eq_dist_of_subwalk (hshortest_len w) hsub
    have hdl_add : (shortest w).dropLast.length + 1 = (shortest w).length :=
      Walk.length_dropLast_add_one (hparent_not_nil hw)
    rw [← hdl_dist, hdl_add, hshortest_len w]
  -- Define the BFS spanning tree T rooted at v
  let T : G.Subgraph := {
    verts := Set.univ
    Adj := fun x y => (x ≠ v ∧ parent x = y) ∨ (y ≠ v ∧ parent y = x)
    adj_sub := by
      rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
      · exact (hparent_adj hx).symm
      · exact hparent_adj hy
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun _ _ h => h.symm⟩
  }
  have hT_span : T.IsSpanning := fun _ => Set.mem_univ _
  have hT_reach_root : ∀ u : V, T.coe.Reachable ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩ := by
    intro u
    induction hd : G.dist v u using Nat.strong_induction_on generalizing u with
    | h n ih =>
      by_cases huv : u = v
      · subst huv
        exact Reachable.refl _
      · have hadj : T.coe.Adj ⟨u, Set.mem_univ u⟩ ⟨parent u, Set.mem_univ (parent u)⟩ :=
          Or.inl ⟨huv, rfl⟩
        have hlt : G.dist v (parent u) < n := by
          have := hparent_dist huv
          omega
        exact hadj.reachable.trans (ih (G.dist v (parent u)) hlt (parent u) rfl)
  have hT_conn : T.coe.Connected :=
    { preconnected := fun x y => (hT_reach_root x.1).trans (hT_reach_root y.1).symm
      nonempty := ⟨⟨v, Set.mem_univ v⟩⟩ }
  have hT_acyc : T.coe.IsAcyclic := by
    intro x c hc
    have hS_ne : c.support.toFinset.Nonempty :=
      ⟨x, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨u, huS, hu_max⟩ :=
      Finset.exists_max_image c.support.toFinset (fun z : T.verts => G.dist v z.1) hS_ne
    have hu_mem : u ∈ c.support := List.mem_toFinset.mp huS
    let c' := c.rotate u hu_mem
    have hc' : c'.IsCycle := hc.rotate hu_mem
    let a := c'.snd
    let b := c'.penultimate
    have hab : a ≠ b := hc'.snd_ne_penultimate
    have hua : T.coe.Adj u a := c'.adj_snd hc'.not_nil
    have hub : T.coe.Adj u b := (c'.adj_penultimate hc'.not_nil).symm
    have ha_mem : a ∈ c.support :=
      (Walk.mem_support_rotate_iff c u hu_mem).mp (c'.getVert_mem_support 1)
    have hb_mem : b ∈ c.support :=
      (Walk.mem_support_rotate_iff c u hu_mem).mp (c'.getVert_mem_support (c'.length - 1))
    have ha_le : G.dist v a.1 ≤ G.dist v u.1 := hu_max a (List.mem_toFinset.mpr ha_mem)
    have hb_le : G.dist v b.1 ≤ G.dist v u.1 := hu_max b (List.mem_toFinset.mpr hb_mem)
    have hpa : parent u.1 = a.1 := by
      rcases hua with ⟨_, hEq⟩ | ⟨ha_ne, hEq⟩
      · exact hEq
      · have hdist := hparent_dist ha_ne
        rw [hEq] at hdist
        omega
    have hpb : parent u.1 = b.1 := by
      rcases hub with ⟨_, hEq⟩ | ⟨hb_ne, hEq⟩
      · exact hEq
      · have hdist := hparent_dist hb_ne
        rw [hEq] at hdist
        omega
    exact hab (Subtype.ext (hpa.symm.trans hpb))
  have hT_tree : IsTree T.coe := ⟨hT_conn, hT_acyc⟩
  -- Every vertex on the sphere at distance r_nat is a leaf of T
  have h_sphere_leaf : ∀ w : V, w ∈ sphere_verts v → T.degree w = 1 := by
    intro w hw
    have hw_dist : G.dist v w = r_nat := hw
    have hw_ne : w ≠ v := by
      intro hEq
      subst hEq
      simp only [dist_self] at hw_dist
      omega
    rw [Subgraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨parent w, Or.inl ⟨hw_ne, rfl⟩, ?_⟩
    rintro y (⟨_, hEq⟩ | ⟨hy_ne, hEq⟩)
    · exact hEq.symm
    · have hdist := hparent_dist hy_ne
      rw [hEq, hw_dist] at hdist
      have hle := hdist_le_r y
      omega
  -- Compare cardinalities and apply le_csSup on Ls G
  have h_le_Ls : ∀ (T' : Subgraph G), T'.IsSpanning → IsTree T'.coe →
      ((T'.verts.toFinset.filter (fun w => T'.degree w = 1)).card : ℝ) ≤ Ls G := by
    intro T' hspan htree
    unfold Ls
    apply le_csSup
    · refine ⟨(Fintype.card V : ℝ), ?_⟩
      rintro _ ⟨S, _, rfl⟩
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
    · exact ⟨T', ⟨hspan, htree⟩, rfl⟩
  refine le_trans (Nat.cast_le.mpr ?_) (h_le_Ls T hT_span hT_tree)
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset] at hw ⊢
  refine ⟨Set.mem_univ w, ?_⟩
  convert h_sphere_leaf w hw

end WrittenOnTheWallII.GraphConjecture5

namespace WrittenOnTheWallII.GraphConjecture17

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem conjecture17 (G : SimpleGraph α) (h : G.Connected) :
    (G.indepNum : ℝ) + ⌈(G.diam : ℝ) / 3⌉ ≤ b G := by
  classical
  -- Step 1: Take a maximum independent set I
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI_indep : G.IsIndepSet (I : Set α) := hI.isIndepSet
  have hI_card : I.card = G.indepNum := hI.card_eq
  -- Step 2: Take a shortest diametral walk p of length G.diam
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  have hp_diam : p.length = G.diam := hp.trans huv
  -- Step 3: Distances along the shortest walk p equal index differences
  have hdist_walk : ∀ {i j : ℕ}, i ≤ j → j ≤ p.length →
      G.dist (p.getVert i) (p.getVert j) = j - i := by
    intro i j hij hj
    let q := (p.take j).drop i
    have hq_sub : q.IsSubwalk p :=
      (Walk.isSubwalk_drop (p.take j) i).trans (Walk.isSubwalk_take p j)
    have hq_dist : q.length = G.dist ((p.take j).getVert i) (p.getVert j) :=
      SimpleGraph.length_eq_dist_of_subwalk hp hq_sub
    have hstart : (p.take j).getVert i = p.getVert i := by
      rw [Walk.take_getVert, min_eq_right hij]
    rw [← hstart, ← hq_dist, Walk.drop_length, Walk.take_length, min_eq_left hj]
  have hsep_ne_not_adj : ∀ {i j : ℕ}, i ≤ p.length → j ≤ p.length →
      (i + 2 ≤ j ∨ j + 2 ≤ i) →
      p.getVert i ≠ p.getVert j ∧ ¬ G.Adj (p.getVert i) (p.getVert j) := by
    intro i j hi hj hsep
    have hge2 : 2 ≤ G.dist (p.getVert i) (p.getVert j) := by
      rcases hsep with hle | hle
      · rw [hdist_walk (by omega) hj]
        omega
      · rw [dist_comm, hdist_walk (by omega) hi]
        omega
    refine ⟨fun hEq => ?_, fun hadj => ?_⟩
    · rw [hEq, dist_self] at hge2
      omega
    · have h1 : G.dist (p.getVert i) (p.getVert j) = 1 := dist_eq_one_iff_adj.mpr hadj
      omega
  -- Step 4: Pick one vertex outside I from each block {3t, 3t + 1} for t < k
  let k : ℕ := (G.diam + 2) / 3
  let idx (t : Fin k) : ℕ :=
    if p.getVert (3 * t.val) ∉ I then 3 * t.val else 3 * t.val + 1
  let y (t : Fin k) : α := p.getVert (idx t)
  have hidx_bounds : ∀ t : Fin k, 3 * t.val ≤ idx t ∧ idx t ≤ 3 * t.val + 1 := by
    intro t
    dsimp only [idx]
    split_ifs <;> omega
  have hidx_le : ∀ t : Fin k, idx t ≤ p.length := by
    intro t
    have ht : t.val < (G.diam + 2) / 3 := t.isLt
    have hb := (hidx_bounds t).2
    omega
  have hy_notMem : ∀ t : Fin k, y t ∉ I := by
    intro t
    by_cases hnot : p.getVert (3 * t.val) ∉ I
    · simp only [y, idx, hnot]
      exact hnot
    · simp only [y, idx, hnot, ite_false]
      have hmem0 : p.getVert (3 * t.val) ∈ I := not_not.mp hnot
      intro hmem1
      have hlt : 3 * t.val < p.length := by
        have ht : t.val < (G.diam + 2) / 3 := t.isLt
        omega
      have hadj : G.Adj (p.getVert (3 * t.val)) (p.getVert (3 * t.val + 1)) :=
        p.adj_getVert_succ hlt
      exact hI_indep hmem0 hmem1 hadj.ne hadj
  have hidx_sep : ∀ {t₁ t₂ : Fin k}, t₁ ≠ t₂ → idx t₁ + 2 ≤ idx t₂ ∨ idx t₂ + 2 ≤ idx t₁ := by
    intro t₁ t₂ hne
    have hval : t₁.val ≠ t₂.val := fun hEq => hne (Fin.ext hEq)
    have hb₁ := hidx_bounds t₁
    have hb₂ := hidx_bounds t₂
    omega
  have hy_inj : Function.Injective y := by
    intro t₁ t₂ hEq
    by_contra hne
    exact (hsep_ne_not_adj (hidx_le t₁) (hidx_le t₂) (hidx_sep hne)).1 hEq
  have hy_not_adj : ∀ t₁ t₂ : Fin k, ¬ G.Adj (y t₁) (y t₂) := by
    intro t₁ t₂
    by_cases hEq : t₁ = t₂
    · subst hEq
      exact G.loopless.irrefl _
    · exact (hsep_ne_not_adj (hidx_le t₁) (hidx_le t₂) (hidx_sep hEq)).2
  -- Step 5: Form J = image y and show I ∪ J induces a bipartite subgraph of size indepNum + k
  let J : Finset α := Finset.univ.image y
  have hJ_card : J.card = k := by
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
  have hJ_not_adj : ∀ {a c : α}, a ∈ J → c ∈ J → ¬ G.Adj a c := by
    intro a c ha hc
    rcases Finset.mem_image.mp ha with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨t₂, _, rfl⟩
    exact hy_not_adj t₁ t₂
  have hIJ_disj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro a haI haJ
    rcases Finset.mem_image.mp haJ with ⟨t, _, rfl⟩
    exact hy_notMem t haI
  let S : Finset α := I ∪ J
  have hS_card : S.card = G.indepNum + k := by
    rw [Finset.card_union_of_disjoint hIJ_disj, hI_card, hJ_card]
  have hS_bip : (G.induce (S : Set α)).IsBipartite := by
    have hbw : (G.induce (S : Set α)).IsBipartiteWith
        { x : (S : Set α) | x.1 ∈ I } { x : (S : Set α) | x.1 ∈ J } := by
      refine ⟨?_, ?_⟩
      · rw [Set.disjoint_left]
        intro x hxI hxJ
        exact Finset.disjoint_left.mp hIJ_disj hxI hxJ
      · intro x y hadj
        have hadjG : G.Adj x.1 y.1 := hadj
        have hxS : x.1 ∈ I ∨ x.1 ∈ J := Finset.mem_union.mp x.2
        have hyS : y.1 ∈ I ∨ y.1 ∈ J := Finset.mem_union.mp y.2
        rcases hxS with hxI | hxJ <;> rcases hyS with hyI | hyJ
        · exact False.elim (hI_indep hxI hyI hadjG.ne hadjG)
        · exact Or.inl ⟨hxI, hyJ⟩
        · exact Or.inr ⟨hxJ, hyI⟩
        · exact False.elim (hJ_not_adj hxJ hyJ hadjG)
    exact hbw.isBipartite
  -- Step 6: Bound largestInducedBipartiteSubgraphSize G from below and conclude
  have h_bdd : BddAbove { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n } := by
    refine ⟨Fintype.card α, ?_⟩
    rintro n ⟨s, _, rfl⟩
    exact Finset.card_le_univ s
  have h_nat_le : G.indepNum + k ≤ largestInducedBipartiteSubgraphSize G :=
    le_csSup h_bdd ⟨S, hS_bip, hS_card⟩
  have hceil : ⌈(G.diam : ℝ) / 3⌉ ≤ (k : ℤ) := by
    rw [Int.ceil_le]
    have h3pos : (0 : ℝ) < 3 := by exact_mod_cast (by decide : (0 : ℕ) < 3)
    rw [Int.cast_natCast, div_le_iff₀ h3pos]
    have hnat : G.diam ≤ k * 3 := by omega
    exact_mod_cast hnat
  calc
    (G.indepNum : ℝ) + (⌈(G.diam : ℝ) / 3⌉ : ℝ)
      ≤ (G.indepNum : ℝ) + (k : ℝ) :=
        add_le_add le_rfl (by exact_mod_cast hceil)
    _ = ((G.indepNum + k : ℕ) : ℝ) := by rw [Nat.cast_add]
    _ ≤ b G := Nat.cast_le.mpr h_nat_le

end WrittenOnTheWallII.GraphConjecture17

