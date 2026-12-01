module

public import FormalConjecturesProofs.SimpleGraphDefs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.NormNum


@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture33

open SimpleGraph

section Counterexample

/-- A 51-vertex tree counterexample to WOWII Conjecture 33:
`u` has degree 8 (unique maximum), connected to 7 leaves and a bridge vertex `bridge`;
`bridge` has degree 7, connected to `u` and 6 hubs `hub i`;
each `hub i` has degree 7, connected to `bridge` and 6 outer leaves `outer i j`. -/
private inductive V : Type
  | u : V
  | leaf : Fin 7 → V
  | bridge : V
  | hub : Fin 6 → V
  | outer : Fin 6 → Fin 6 → V
  deriving DecidableEq

private def vEquiv : V ≃ Unit ⊕ Fin 7 ⊕ Unit ⊕ Fin 6 ⊕ (Fin 6 × Fin 6) where
  toFun
    | .u => Sum.inl ()
    | .leaf j => Sum.inr (Sum.inl j)
    | .bridge => Sum.inr (Sum.inr (Sum.inl ()))
    | .hub i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .outer i j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))
  invFun
    | Sum.inl () => .u
    | Sum.inr (Sum.inl j) => .leaf j
    | Sum.inr (Sum.inr (Sum.inl ())) => .bridge
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .hub i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))) => .outer i j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | j | ⟨⟩ | i | ⟨i, j⟩ <;> rfl

private instance : Fintype V := Fintype.ofEquiv _ vEquiv.symm

private instance : Nontrivial V := ⟨⟨.u, .bridge, by intro h; cases h⟩⟩

private lemma card_V : Fintype.card V = 51 := by
  rw [Fintype.card_congr vEquiv]
  simp

private def adj : V → V → Prop
  | .u, .leaf _ => True
  | .leaf _, .u => True
  | .u, .bridge => True
  | .bridge, .u => True
  | .bridge, .hub _ => True
  | .hub _, .bridge => True
  | .hub i, .outer i' _ => i = i'
  | .outer i' _, .hub i => i = i'
  | _, _ => False

private instance : DecidableRel adj := fun a b => by
  cases a <;> cases b <;> dsimp [adj] <;> infer_instance

private def T : SimpleGraph V where
  Adj := adj
  symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h => by cases a <;> exact h⟩

private instance : DecidableRel T.Adj := inferInstanceAs (DecidableRel adj)

-- Explicit neighbor finsets and degrees

private lemma neighborFinset_u :
    T.neighborFinset .u = insert .bridge (Finset.univ.image V.leaf) := by
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  cases w <;> simp [T, adj]

private lemma degree_u : T.degree .u = 8 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_u]
  have hnot : (V.bridge : V) ∉ Finset.univ.image V.leaf := by simp
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (fun _ _ h => V.leaf.inj h)]
  simp

private lemma neighborFinset_leaf (j : Fin 7) :
    T.neighborFinset (.leaf j) = {.u} := by
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  cases w <;> simp [T, adj]

private lemma degree_leaf (j : Fin 7) : T.degree (.leaf j) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_leaf]
  simp

private lemma neighborFinset_bridge :
    T.neighborFinset .bridge = insert .u (Finset.univ.image V.hub) := by
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  cases w <;> simp [T, adj]

private lemma degree_bridge : T.degree .bridge = 7 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_bridge]
  have hnot : (V.u : V) ∉ Finset.univ.image V.hub := by simp
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (fun _ _ h => V.hub.inj h)]
  simp

private lemma neighborFinset_hub (i : Fin 6) :
    T.neighborFinset (.hub i) = insert .bridge (Finset.univ.image (V.outer i)) := by
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  cases w with
  | outer i' j =>
    simp only [T, adj, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and, reduceCtorEq, false_or]
    constructor
    · intro h
      subst h
      exact ⟨j, rfl⟩
    · rintro ⟨j', h⟩
      cases h
      rfl
  | _ => simp [T, adj]

private lemma degree_hub (i : Fin 6) : T.degree (.hub i) = 7 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_hub]
  have hnot : (V.bridge : V) ∉ Finset.univ.image (V.outer i) := by simp
  have hinj : Function.Injective (V.outer i) := fun _ _ h => (V.outer.inj h).2
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj]
  simp

private lemma neighborFinset_outer (i j : Fin 6) :
    T.neighborFinset (.outer i j) = {.hub i} := by
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  cases w with
  | hub i' =>
    simp [T, adj, eq_comm]
  | _ => simp [T, adj]

private lemma degree_outer (i j : Fin 6) : T.degree (.outer i j) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_outer]
  simp

private lemma maxDegree_T : T.maxDegree = 8 := by
  apply le_antisymm
  · refine T.maxDegree_le_of_forall_degree_le 8 (fun w => ?_)
    cases w with
    | u => rw [degree_u]
    | leaf j => rw [degree_leaf]; omega
    | bridge => rw [degree_bridge]; omega
    | hub i => rw [degree_hub]; omega
    | outer i j => rw [degree_outer]; omega
  · rw [← degree_u]
    exact T.degree_le_maxDegree .u

private lemma degree_eq_maxDegree_iff (w : V) : T.degree w = T.maxDegree ↔ w = .u := by
  rw [maxDegree_T]
  cases w with
  | u => simp [degree_u]
  | leaf j => simp [degree_leaf]
  | bridge => simp [degree_bridge]
  | hub i => simp [degree_hub]
  | outer i j => simp [degree_outer]

-- Connectivity and exact distances from `u`

private def d : V → ℕ
  | .u => 0
  | .leaf _ => 1
  | .bridge => 1
  | .hub _ => 2
  | .outer _ _ => 3

private lemma adj_u_leaf (j : Fin 7) : T.Adj .u (.leaf j) := trivial
private lemma adj_u_bridge : T.Adj .u .bridge := trivial
private lemma adj_bridge_hub (i : Fin 6) : T.Adj .bridge (.hub i) := trivial
private lemma adj_hub_outer (i j : Fin 6) : T.Adj (.hub i) (.outer i j) := rfl

private lemma reachable_u (w : V) : T.Reachable .u w := by
  cases w with
  | u => exact SimpleGraph.Reachable.refl _
  | leaf j => exact (adj_u_leaf j).reachable
  | bridge => exact adj_u_bridge.reachable
  | hub i => exact adj_u_bridge.reachable.trans (adj_bridge_hub i).reachable
  | outer i j =>
    exact (adj_u_bridge.reachable.trans (adj_bridge_hub i).reachable).trans
      (adj_hub_outer i j).reachable

private lemma T_connected : T.Connected := by
  refine ⟨fun a b => (reachable_u a).symm.trans (reachable_u b)⟩

private lemma edge_d_le {a b : V} (h : T.Adj a b) : d b ≤ d a + 1 := by
  cases a <;> cases b <;> simp [T, adj, d] at h ⊢

private lemma walk_d_le {a b : V} (p : T.Walk a b) : d b ≤ d a + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have h1 := edge_d_le h
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma dist_u_eq (w : V) : T.dist .u w = d w := by
  apply le_antisymm
  · cases w with
    | u => simp [d]
    | leaf j =>
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons (adj_u_leaf j) .nil)
    | bridge =>
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons adj_u_bridge .nil)
    | hub i =>
      exact SimpleGraph.dist_le
        (SimpleGraph.Walk.cons adj_u_bridge (SimpleGraph.Walk.cons (adj_bridge_hub i) .nil))
    | outer i j =>
      exact SimpleGraph.dist_le
        (SimpleGraph.Walk.cons adj_u_bridge
          (SimpleGraph.Walk.cons (adj_bridge_hub i)
            (SimpleGraph.Walk.cons (adj_hub_outer i j) .nil)))
  · obtain ⟨p, hp⟩ := (reachable_u w).exists_walk_length_eq_dist
    have hle := walk_d_le p
    simp [d, hp] at hle
    exact hle

-- Exact evaluation of the distance sum from `u`

private lemma sum_dist_u : (∑ w : V, (T.dist .u w : ℝ)) = 128 := by
  have h1 : (∑ w : V, (T.dist .u w : ℝ)) = ∑ w : V, (d w : ℝ) := by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [dist_u_eq]
  rw [h1]
  have h2 := Fintype.sum_equiv vEquiv (fun w : V => (d w : ℝ))
    (fun s => (d (vEquiv.symm s) : ℝ)) (fun w => by simp)
  rw [h2]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  simp [vEquiv, d]
  norm_num

-- Structural bound `path T ≤ 5`

private def isInner : V → Prop
  | .u => True
  | .bridge => True
  | .hub _ => True
  | .leaf _ => False
  | .outer _ _ => False

private lemma isInner_of_two_neighbors {x y z : V}
    (hxy : T.Adj x y) (hxz : T.Adj x z) (hyz : y ≠ z) : isInner x := by
  cases x with
  | u => trivial
  | bridge => trivial
  | hub _ => trivial
  | leaf j =>
    cases y <;> cases z <;> simp [T, adj] at hxy hxz
    exact hyz rfl
  | outer i j =>
    cases y <;> cases z <;> simp [T, adj] at hxy hxz
    subst hxy
    subst hxz
    exact hyz rfl

private lemma eq_bridge_of_inner_adj {x y : V}
    (hx : isInner x) (hy : isInner y) (hxy : T.Adj x y) : x = .bridge ∨ y = .bridge := by
  cases x <;> cases y <;> simp [T, adj, isInner] at hx hy hxy ⊢

private lemma length_le_five_of_isInducedPath (l : List V) (hl : T.isInducedPath l) :
    l.length ≤ 5 := by
  by_contra hlen
  have h6 : 6 ≤ l.length := by omega
  let i0 : Fin l.length := ⟨0, by omega⟩
  let i1 : Fin l.length := ⟨1, by omega⟩
  let i2 : Fin l.length := ⟨2, by omega⟩
  let i3 : Fin l.length := ⟨3, by omega⟩
  let i4 : Fin l.length := ⟨4, by omega⟩
  let i5 : Fin l.length := ⟨5, by omega⟩
  have hadj01 : T.Adj (l.get i0) (l.get i1) := (hl.2 i0 i1).mpr (Or.inl rfl)
  have hadj12 : T.Adj (l.get i1) (l.get i2) := (hl.2 i1 i2).mpr (Or.inl rfl)
  have hadj23 : T.Adj (l.get i2) (l.get i3) := (hl.2 i2 i3).mpr (Or.inl rfl)
  have hadj34 : T.Adj (l.get i3) (l.get i4) := (hl.2 i3 i4).mpr (Or.inl rfl)
  have hadj45 : T.Adj (l.get i4) (l.get i5) := (hl.2 i4 i5).mpr (Or.inl rfl)
  have hne : ∀ a b : Fin l.length, a.val ≠ b.val → l.get a ≠ l.get b := by
    intro a b hab heq
    exact hab (congrArg Fin.val (hl.1.get_inj_iff.mp heq))
  have hi1 : isInner (l.get i1) :=
    isInner_of_two_neighbors hadj01.symm hadj12 (hne i0 i2 (by simp [i0, i2]))
  have hi2 : isInner (l.get i2) :=
    isInner_of_two_neighbors hadj12.symm hadj23 (hne i1 i3 (by simp [i1, i3]))
  have hi3 : isInner (l.get i3) :=
    isInner_of_two_neighbors hadj23.symm hadj34 (hne i2 i4 (by simp [i2, i4]))
  have hi4 : isInner (l.get i4) :=
    isInner_of_two_neighbors hadj34.symm hadj45 (hne i3 i5 (by simp [i3, i5]))
  have hv12 : l.get i1 = .bridge ∨ l.get i2 = .bridge := eq_bridge_of_inner_adj hi1 hi2 hadj12
  have hv34 : l.get i3 = .bridge ∨ l.get i4 = .bridge := eq_bridge_of_inner_adj hi3 hi4 hadj34
  rcases hv12 with h1 | h2 <;> rcases hv34 with h3 | h4
  · exact hne i1 i3 (by simp [i1, i3]) (h1.trans h3.symm)
  · exact hne i1 i4 (by simp [i1, i4]) (h1.trans h4.symm)
  · exact hne i2 i3 (by simp [i2, i3]) (h2.trans h3.symm)
  · exact hne i2 i4 (by simp [i2, i4]) (h2.trans h4.symm)

private lemma path_T_le_five : path T ≤ 5 := by
  classical
  unfold path
  dsimp only
  set induced_paths := Finset.univ.filter (fun s : Finset V =>
    ∃ l : List V, l.toFinset = s ∧ T.isInducedPath l)
  cases hmax : (induced_paths.image Finset.card).max with
  | bot => exact Nat.zero_le 5
  | coe m =>
    have hm : m ∈ induced_paths.image Finset.card := Finset.mem_of_max hmax
    rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
    rcases (Finset.mem_filter.mp hs).2 with ⟨l, rfl, hl⟩
    exact (List.toFinset_card_le l).trans (length_le_five_of_isInducedPath l hl)

end Counterexample

set_option linter.unusedVariables false in
theorem conjecture33 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected),
      let M : Set α := {v | G.degree v = G.maxDegree}
      let distAvg : ℝ :=
        open scoped Classical in
        let pairs := (M.toFinset ×ˢ Finset.univ).filter (fun p => G.dist p.1 p.2 ≠ 0)
        (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / pairs.card
      Int.ceil (2 * distAvg) ≤ (path G : ℤ) := by
  classical
  intro hconj
  have hT := hconj V T T_connected
  dsimp only at hT
  set M : Set V := {v | T.degree v = T.maxDegree}
  set pairs := (M.toFinset ×ˢ (Finset.univ : Finset V)).filter (fun p => T.dist p.1 p.2 ≠ 0)
  have hM : M.toFinset = {.u} := by
    ext w
    simp [M, degree_eq_maxDegree_iff]
  have hpairs : pairs = (Finset.univ.erase V.u).image (Prod.mk V.u) := by
    ext ⟨a, b⟩
    simp only [pairs, hM, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hne⟩
      refine ⟨b, ?_, rfl, rfl⟩
      intro hb
      subst hb
      exact hne (by simp)
    · rintro ⟨b', hb', rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      rw [dist_u_eq]
      cases b' with
      | u => exact (hb' rfl).elim
      | leaf _ => simp [d]
      | bridge => simp [d]
      | hub _ => simp [d]
      | outer _ _ => simp [d]
  have hcard : pairs.card = 50 := by
    rw [hpairs, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    rw [Finset.card_erase_of_mem (Finset.mem_univ V.u), Finset.card_univ, card_V]
  have hsum : (∑ p ∈ pairs, (T.dist p.1 p.2 : ℝ)) = 128 := by
    rw [hpairs, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    have herase :
        (∑ b ∈ Finset.univ.erase V.u, (T.dist V.u b : ℝ)) + (T.dist V.u V.u : ℝ) =
          ∑ b : V, (T.dist V.u b : ℝ) :=
      Finset.sum_erase_add Finset.univ (fun b => (T.dist V.u b : ℝ)) (Finset.mem_univ V.u)
    have hself : (T.dist V.u V.u : ℝ) = 0 := by simp
    rw [hself, add_zero] at herase
    rw [herase, sum_dist_u]
  have hpath : (path T : ℤ) ≤ 5 := by exact_mod_cast path_T_le_five
  have hceil : Int.ceil (2 * ((∑ p ∈ pairs, (T.dist p.1 p.2 : ℝ)) / pairs.card)) ≤ 5 :=
    hT.trans hpath
  have hle : 2 * ((∑ p ∈ pairs, (T.dist p.1 p.2 : ℝ)) / pairs.card) ≤ (5 : ℤ) :=
    Int.ceil_le.mp hceil
  rw [hsum, hcard] at hle
  norm_num at hle

end WrittenOnTheWallII.GraphConjecture33
