/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Tournament Anti-Sidorenko Property for Single-Even-Degree Trees

Proves `SidorenkoConjecture.tournament_anti_sidorenko_single_even_degree_tree`:
every finite tree $T$ with exactly one vertex of even degree admits an orientation $\vec{T}$
such that for every finite nonempty tournament $G$,
$$t(\vec{T}, G) \le 2^{-|E(T)|}.$$

## Proof outline

Root $T$ at its unique even-degree vertex $r$. Then every vertex $v \in V(T)$ has an even
number of children ($2 k_v$): the root $r$ has $\deg_T(r)$ children (even), while every
non-root vertex $v \ne r$ has $\deg_T(v) - 1$ children (even since $\deg_T(v)$ is odd).
At each vertex $v$, partition its children into $k_v$ out-children and $k_v$ in-children,
orienting parent-to-child on the former and child-to-parent on the latter.

By bottom-up induction on subtree size, the number $F(v, u)$ of homomorphisms from the
oriented subtree $\vec{T}_v$ to a tournament $G$ on $N = |W|$ vertices sending $v \mapsto u$
satisfies $F(v, u) \le (N / 2)^{|T_v| - 1}$, using the AM-GM inequality
$d^+(u) d^-(u) \le ((d^+(u) + d^-(u)) / 2)^2 \le (N / 2)^2$.
Summing over $u \in W$ at $v = r$ and using $|E(T)| = |V(T)| - 1$ yields
$t(\vec{T}, G) \le 2^{-|E(T)|}$.
-/

@[expose] public section

namespace Digraph

variable {V W : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

/--
An **orientation** of an undirected simple graph `H` is a digraph `D` whose edges
are obtained by directing each edge of `H` in exactly one direction.
-/
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The type of digraph homomorphisms `D →g D'`. -/
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

noncomputable instance (D : Digraph V) (D' : Digraph W) [DecidableRel D.Adj] [DecidableRel D'.Adj] :
    Fintype (D →g D') :=
  Fintype.ofInjective (fun f => f.toFun) (fun f g h => by cases f; cases g; congr)

/-- The number of homomorphisms from a digraph `D` to a digraph `D'`. -/
noncomputable def homCount (D : Digraph V) (D' : Digraph W)
    [DecidableRel D.Adj] [DecidableRel D'.Adj] : ℕ :=
  Fintype.card (D →g D')

/-- The homomorphism density $t_D(D') = \#\mathrm{Hom}(D, D') / |W|^{|V|}$. -/
noncomputable def homDensity (D : Digraph V) (D' : Digraph W)
    [DecidableRel D.Adj] [DecidableRel D'.Adj] : ℝ :=
  (homCount D D' : ℝ) / (Fintype.card W : ℝ) ^ (Fintype.card V)

end Digraph

namespace SidorenkoConjecture

open Finset SimpleGraph

section SingleEvenTreeProof

open scoped Classical

/-- The unique path from `u` to `v` in a tree `T`. -/
private noncomputable def treePath {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (u v : V) : T.Path u v :=
  ⟨(hTree.existsUnique_path u v).choose, (hTree.existsUnique_path u v).choose_spec.1⟩

private lemma treePath_unique {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {u v : V} (p : T.Path u v) : p = treePath hTree u v :=
  Subtype.ext ((hTree.existsUnique_path u v).choose_spec.2 p.1 p.2)

private lemma treePath_length_eq_dist {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (u v : V) : (treePath hTree u v).1.length = T.dist u v := by
  obtain ⟨w, hw⟩ := hTree.1.exists_walk_length_eq_dist u v
  have hpath : w.IsPath := w.isPath_of_length_eq_dist hw
  have heq : (⟨w, hpath⟩ : T.Path u v) = treePath hTree u v := treePath_unique hTree ⟨w, hpath⟩
  rw [← heq]
  exact hw

private lemma treePath_takeUntil_eq {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hTree : T.IsTree) {r x y : V} (hy : y ∈ (treePath hTree r x).1.support) :
    (treePath hTree r x).1.takeUntil y hy = (treePath hTree r y).1 := by
  have h1 : ((treePath hTree r x).1.takeUntil y hy).IsPath := (treePath hTree r x).2.takeUntil hy
  exact congrArg Subtype.val (treePath_unique hTree ⟨_, h1⟩)

private lemma treePath_dropUntil_eq {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hTree : T.IsTree) {r x y : V} (hy : y ∈ (treePath hTree r x).1.support) :
    (treePath hTree r x).1.dropUntil y hy = (treePath hTree y x).1 := by
  have h1 : ((treePath hTree r x).1.dropUntil y hy).IsPath := (treePath hTree r x).2.dropUntil hy
  exact congrArg Subtype.val (treePath_unique hTree ⟨_, h1⟩)

private lemma treePath_dist_le_of_mem {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hTree : T.IsTree) {r x y : V} (hy : y ∈ (treePath hTree r x).1.support) :
    T.dist r y ≤ T.dist r x := by
  have hspec := SimpleGraph.Walk.take_spec (treePath hTree r x).1 hy
  have hlen := congrArg SimpleGraph.Walk.length hspec
  rw [SimpleGraph.Walk.length_append, treePath_takeUntil_eq hTree hy,
    treePath_length_eq_dist hTree r y, treePath_length_eq_dist hTree r x] at hlen
  omega

private lemma treePath_adj {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {u v : V} (hadj : T.Adj u v) :
    (treePath hTree u v).1 = SimpleGraph.Walk.cons hadj .nil := by
  have hp : (SimpleGraph.Walk.cons hadj .nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
  exact (congrArg Subtype.val (treePath_unique hTree ⟨_, hp⟩)).symm

private lemma tree_dist_adj_cases {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hTree : T.IsTree) (r u v : V) (hadj : T.Adj u v) :
    T.dist r v = T.dist r u + 1 ∨ T.dist r u = T.dist r v + 1 := by
  by_cases hv : v ∈ (treePath hTree r u).1.support
  · right
    have hspec := SimpleGraph.Walk.take_spec (treePath hTree r u).1 hv
    rw [treePath_takeUntil_eq hTree hv, treePath_dropUntil_eq hTree hv, treePath_adj hTree hadj.symm]
      at hspec
    have hlen := congrArg SimpleGraph.Walk.length hspec
    rw [SimpleGraph.Walk.length_append, treePath_length_eq_dist, treePath_length_eq_dist] at hlen
    simpa using hlen.symm
  · left
    have hp : ((treePath hTree r u).1.concat hadj).IsPath :=
      (treePath hTree r u).2.concat hv hadj
    have heq : (treePath hTree r u).1.concat hadj = (treePath hTree r v).1 :=
      congrArg Subtype.val (treePath_unique hTree ⟨_, hp⟩)
    rw [← treePath_length_eq_dist hTree r v, ← heq, SimpleGraph.Walk.length_concat,
      treePath_length_eq_dist]

private lemma treePath_concat_of_child {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hTree : T.IsTree) {r u v : V} (hadj : T.Adj u v) (hdist : T.dist r v = T.dist r u + 1) :
    (treePath hTree r v).1 = (treePath hTree r u).1.concat hadj := by
  have hv_not : v ∉ (treePath hTree r u).1.support := by
    intro hmem
    have hle := treePath_dist_le_of_mem hTree hmem
    omega
  have hp : ((treePath hTree r u).1.concat hadj).IsPath :=
    (treePath hTree r u).2.concat hv_not hadj
  exact (congrArg Subtype.val (treePath_unique hTree ⟨_, hp⟩)).symm

/-- For every non-root vertex `v ≠ r`, there is a unique neighbor `p` of `v` with
`T.dist r v = T.dist r p + 1`. -/
private lemma tree_existsUnique_parent {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hTree : T.IsTree) (r v : V) (hv : v ≠ r) :
    ∃! p : V, T.Adj p v ∧ T.dist r v = T.dist r p + 1 := by
  cases hrev : (treePath hTree r v).1.reverse with
  | nil => exact absurd rfl hv
  | @cons _ p _ hvp w' =>
    have hrev_eq : (treePath hTree r v).1 = w'.reverse.concat hvp.symm := by
      have h1 := congrArg SimpleGraph.Walk.reverse hrev
      rw [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons] at h1
      exact h1
    have hp_mem : p ∈ (treePath hTree r v).1.support := by
      rw [hrev_eq, SimpleGraph.Walk.support_concat]
      simp
    have hp_ne_v : p ≠ v := hvp.ne.symm
    have hp_dist : T.dist r v = T.dist r p + 1 := by
      have hle := treePath_dist_le_of_mem hTree hp_mem
      rcases tree_dist_adj_cases hTree r p v hvp.symm with h1 | h2
      · exact h1
      · omega
    refine ⟨p, ⟨hvp.symm, hp_dist⟩, ?_⟩
    intro q ⟨hqadj, hqdist⟩
    have h1 := treePath_concat_of_child hTree hqadj hqdist
    have h2 := treePath_concat_of_child hTree hvp.symm hp_dist
    have hr1 : (treePath hTree r v).1.reverse =
        SimpleGraph.Walk.cons hqadj.symm (treePath hTree r q).1.reverse := by
      rw [h1, SimpleGraph.Walk.reverse_concat]
    have hr2 : (treePath hTree r v).1.reverse =
        SimpleGraph.Walk.cons hvp (treePath hTree r p).1.reverse := by
      rw [h2, SimpleGraph.Walk.reverse_concat]
    have hcons := hr1.symm.trans hr2
    have hget := congrArg (fun w => w.getVert 1) hcons
    simpa using hget

/-- Children of `v` in tree `T` rooted at `r`. -/
private noncomputable def children {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (r v : V) : Finset V :=
  Finset.univ.filter fun u => T.Adj v u ∧ T.dist r u = T.dist r v + 1

/-- Subtree rooted at `v`: all vertices whose unique path from `r` passes through `v`. -/
private noncomputable def subtree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hTree : T.IsTree) (r v : V) : Finset V :=
  Finset.univ.filter fun x => v ∈ (treePath hTree r x).1.support

private lemma mem_subtree_self {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hTree : T.IsTree) (r v : V) :
    v ∈ subtree hTree r v := by
  simp [subtree, SimpleGraph.Walk.end_mem_support]

private lemma subtree_root_eq_univ {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hTree : T.IsTree) (r : V) :
    subtree hTree r r = Finset.univ := by
  ext x
  simp [subtree, SimpleGraph.Walk.start_mem_support]

private lemma card_children_even {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hTree : T.IsTree)
    (r : V) (hr : Even (T.degree r))
    (hodd : ∀ v : V, v ≠ r → ¬ Even (T.degree v)) (v : V) :
    Even (children T r v).card := by
  by_cases hvr : v = r
  · subst hvr
    have hch : children T v v = T.neighborFinset v := by
      ext u
      simp only [children, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · exact fun h => h.1
      · intro hadj
        refine ⟨hadj, ?_⟩
        have hadj' : T.Adj v u := hadj
        rw [SimpleGraph.dist_self, zero_add, SimpleGraph.dist_eq_one_iff_adj.mpr hadj']
    rw [hch, SimpleGraph.card_neighborFinset_eq_degree]
    exact hr
  · obtain ⟨p, ⟨hpadj, hpdist⟩, hpuniq⟩ := tree_existsUnique_parent hTree r v hvr
    have hpar_mem : p ∈ T.neighborFinset v :=
      (SimpleGraph.mem_neighborFinset T v p).mpr hpadj.symm
    have hch : children T r v = (T.neighborFinset v).erase p := by
      ext u
      simp only [children, Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, hdist⟩
        refine ⟨fun h => ?_, hadj⟩
        subst h; omega
      · rintro ⟨hup, hadj⟩
        refine ⟨hadj, ?_⟩
        rcases tree_dist_adj_cases hTree r v u hadj with h1 | h2
        · exact h1
        · exact absurd (hpuniq u ⟨hadj.symm, h2⟩) hup
    rw [hch, Finset.card_erase_of_mem hpar_mem, SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg_odd := hodd v hvr
    have hdeg_pos : 1 ≤ T.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨p, hpar_mem⟩
    rw [Nat.not_even_iff_odd] at hdeg_odd
    rcases hdeg_odd with ⟨k, hk⟩
    exact ⟨k, by omega⟩

/-- Any finite set of even cardinality splits into two disjoint halves of equal cardinality. -/
private lemma exists_half_subset {α : Type*} [DecidableEq α] (s : Finset α) (heven : Even s.card) :
    ∃ t : Finset α, t ⊆ s ∧ t.card = (s \ t).card := by
  rcases heven with ⟨k, hk⟩
  have hle : k ≤ s.card := by omega
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨t, hts, ?_⟩
  have hdiff := Finset.card_sdiff_add_card_eq_card hts
  omega

/-- Subtree partition: `subtree r v = insert v ((children T r v).biUnion (subtree r))`,
with `v` disjoint from each child subtree and distinct child subtrees pairwise disjoint. -/
private lemma subtree_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hTree : T.IsTree) (r v : V) :
    subtree hTree r v = insert v ((children T r v).biUnion (subtree hTree r)) ∧
    v ∉ (children T r v).biUnion (subtree hTree r) ∧
    Set.PairwiseDisjoint (children T r v : Set V) (subtree hTree r) := by
  have hchild_mem : ∀ c ∈ children T r v, ∀ x ∈ subtree hTree r c,
      x ∈ subtree hTree r v ∧ x ≠ v := by
    intro c hc x hx
    simp only [children, subtree, Finset.mem_filter, Finset.mem_univ, true_and] at hc hx ⊢
    have hcv : v ∈ (treePath hTree r c).1.support := by
      rw [treePath_concat_of_child hTree hc.1 hc.2]
      simp [SimpleGraph.Walk.support_concat]
    have hspec := SimpleGraph.Walk.take_spec (treePath hTree r x).1 hx
    have htake := treePath_takeUntil_eq hTree hx
    rw [htake] at hspec
    have hv_in : v ∈ (treePath hTree r x).1.support := by
      rw [← hspec, SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ hcv
    have hne : x ≠ v := by
      intro hxv; subst hxv
      have hle := treePath_dist_le_of_mem hTree hx
      omega
    exact ⟨hv_in, hne⟩
  have hnot_v : v ∉ (children T r v).biUnion (subtree hTree r) := by
    intro h
    rcases Finset.mem_biUnion.mp h with ⟨c, hc, hv_in⟩
    exact (hchild_mem c hc v hv_in).2 rfl
  have hpw : Set.PairwiseDisjoint (children T r v : Set V) (subtree hTree r) := by
    intro c₁ hc₁ c₂ hc₂ hne
    show Disjoint (subtree hTree r c₁) (subtree hTree r c₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [children, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have hlen1 : ((treePath hTree r x).1.takeUntil c₁ hx₁).length = T.dist r v + 1 := by
      rw [treePath_takeUntil_eq hTree hx₁, treePath_length_eq_dist, hc₁.2]
    have hlen2 : ((treePath hTree r x).1.takeUntil c₂ hx₂).length = T.dist r v + 1 := by
      rw [treePath_takeUntil_eq hTree hx₂, treePath_length_eq_dist, hc₂.2]
    have hidx1 : (treePath hTree r x).1.getVert (T.dist r v + 1) = c₁ := by
      have hspec := SimpleGraph.Walk.take_spec (treePath hTree r x).1 hx₁
      have hg := congrArg (fun p => p.getVert ((treePath hTree r x).1.takeUntil c₁ hx₁).length) hspec
      rw [SimpleGraph.Walk.getVert_append] at hg
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero] at hg
      rw [hlen1] at hg
      exact hg.symm
    have hidx2 : (treePath hTree r x).1.getVert (T.dist r v + 1) = c₂ := by
      have hspec := SimpleGraph.Walk.take_spec (treePath hTree r x).1 hx₂
      have hg := congrArg (fun p => p.getVert ((treePath hTree r x).1.takeUntil c₂ hx₂).length) hspec
      rw [SimpleGraph.Walk.getVert_append] at hg
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero] at hg
      rw [hlen2] at hg
      exact hg.symm
    exact hne (hidx1.symm.trans hidx2)
  refine ⟨?_, hnot_v, hpw⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · right
      simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      cases hq : (treePath hTree r x).1.dropUntil v hx with
      | nil => exact absurd rfl hxv
      | @cons _ c _ hvc q' =>
        have hspec := SimpleGraph.Walk.take_spec (treePath hTree r x).1 hx
        have h_append : (treePath hTree r x).1 =
            ((treePath hTree r x).1.takeUntil v hx).append (SimpleGraph.Walk.cons hvc q') := by
          rw [← hq]; exact hspec.symm
        have hc_mem : c ∈ (treePath hTree r x).1.support := by
          rw [h_append, SimpleGraph.Walk.support_append]
          exact List.mem_append_right _ (by simp)
        have hvc_child : c ∈ children T r v := by
          simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hvc, ?_⟩
          rcases tree_dist_adj_cases hTree r v c hvc with h1 | h2
          · exact h1
          · exfalso
            have hnodup : (treePath hTree r x).1.support.Nodup := (treePath hTree r x).2.support_nodup
            have hc_in_take : c ∈ ((treePath hTree r x).1.takeUntil v hx).support := by
              rw [treePath_takeUntil_eq hTree hx, treePath_concat_of_child hTree hvc.symm h2]
              simp [SimpleGraph.Walk.support_concat]
            rw [h_append, SimpleGraph.Walk.support_append] at hnodup
            have htail_mem : c ∈ (SimpleGraph.Walk.cons hvc q').support.tail := by simp
            have hdisj_list := List.nodup_append.mp hnodup
            exact hdisj_list.2.2 c hc_in_take c htail_mem rfl
        exact ⟨c, hvc_child, by simp [subtree, hc_mem]⟩
  · rintro (rfl | ⟨c, hc, hx⟩)
    · exact mem_subtree_self hTree r x
    · exact (hchild_mem c hc x hx).1

/-- Every edge inside `subtree r v` is either `{v, c}` for a child `c` of `v`
or lies inside some `subtree r c`. -/
private lemma subtree_adj_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hTree : T.IsTree) (r v x y : V)
    (hx : x ∈ subtree hTree r v) (hy : y ∈ subtree hTree r v) (hadj : T.Adj x y) :
    (x = v ∧ y ∈ children T r v) ∨ (y = v ∧ x ∈ children T r v) ∨
      ∃ c ∈ children T r v, x ∈ subtree hTree r c ∧ y ∈ subtree hTree r c := by
  have hdec := subtree_decomp hTree r v
  have hx' := hx
  have hy' := hy
  rw [hdec.1] at hx' hy'
  rcases Finset.mem_insert.mp hx' with rfl | hx_bi
  · rcases Finset.mem_insert.mp hy' with rfl | _hy_bi
    · exact absurd rfl hadj.ne
    · left
      refine ⟨rfl, ?_⟩
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hadj, ?_⟩
      rcases tree_dist_adj_cases hTree r x y hadj with h1 | h2
      · exact h1
      · exfalso
        have hy_supp : x ∈ (treePath hTree r y).1.support :=
          (Finset.mem_filter.mp hy).2
        have hy_le : T.dist r x ≤ T.dist r y := treePath_dist_le_of_mem hTree hy_supp
        omega
  · rcases Finset.mem_insert.mp hy' with rfl | hy_bi
    · right; left
      refine ⟨rfl, ?_⟩
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hadj.symm, ?_⟩
      rcases tree_dist_adj_cases hTree r y x hadj.symm with h1 | h2
      · exact h1
      · exfalso
        have hx_supp : y ∈ (treePath hTree r x).1.support :=
          (Finset.mem_filter.mp hx).2
        have hx_le : T.dist r y ≤ T.dist r x := treePath_dist_le_of_mem hTree hx_supp
        omega
    · right; right
      rcases Finset.mem_biUnion.mp hx_bi with ⟨c₁, hc₁, hxc₁⟩
      rcases Finset.mem_biUnion.mp hy_bi with ⟨c₂, hc₂, hyc₂⟩
      suffices c₁ = c₂ by
        subst this; exact ⟨c₁, hc₁, hxc₁, hyc₂⟩
      by_contra hne
      rcases tree_dist_adj_cases hTree r x y hadj with h1 | h2
      · have hy_c₁ : y ∈ subtree hTree r c₁ := by
          simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and] at hxc₁ ⊢
          rw [treePath_concat_of_child hTree hadj h1]
          simp [SimpleGraph.Walk.support_concat, hxc₁]
        exact Finset.disjoint_left.mp (hdec.2.2 hc₁ hc₂ hne) hy_c₁ hyc₂
      · have hx_c₂ : x ∈ subtree hTree r c₂ := by
          simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and] at hyc₂ ⊢
          rw [treePath_concat_of_child hTree hadj.symm h2]
          simp [SimpleGraph.Walk.support_concat, hyc₂]
        exact Finset.disjoint_left.mp (hdec.2.2 hc₁ hc₂ hne) hxc₁ hx_c₂

/-- Partial homomorphisms from the induced subdigraph of `D` on `S` into `G` fixing `v ↦ u`. -/
private abbrev RootedHom {V W : Type*} (D : Digraph V) (G : Digraph W)
    (S : Finset V) (v : V) (u : W) :=
  { f : S → W // (∀ hv : v ∈ S, f ⟨v, hv⟩ = u) ∧
    ∀ (x y : S), D.Adj x.1 y.1 → G.Adj (f x) (f y) }

/-- AM-GM bound for tournament degrees: `d^+(u) * d^-(u) ≤ (|W| / 2)^2`. -/
private lemma tournament_deg_prod_le {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) (u : W) :
    ((Finset.univ.filter fun w => G.Adj u w).card : ℝ) *
      ((Finset.univ.filter fun w => G.Adj w u).card : ℝ) ≤
      ((Fintype.card W : ℝ) / 2) ^ 2 := by
  have hdisj : Disjoint (Finset.univ.filter fun w => G.Adj u w)
      (Finset.univ.filter fun w => G.Adj w u) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hne : u ≠ w := fun h => hG.1 u (h ▸ h1)
    exact ((hG.2 u w hne).mp h1) h2
  have hsum_le : (Finset.univ.filter fun w => G.Adj u w).card +
      (Finset.univ.filter fun w => G.Adj w u).card ≤ Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hsum_real : ((Finset.univ.filter fun w => G.Adj u w).card : ℝ) +
      ((Finset.univ.filter fun w => G.Adj w u).card : ℝ) ≤ (Fintype.card W : ℝ) := by
    exact_mod_cast hsum_le
  nlinarith [sq_nonneg (((Finset.univ.filter fun w => G.Adj u w).card : ℝ) -
    ((Finset.univ.filter fun w => G.Adj w u).card : ℝ)),
    Nat.cast_nonneg (α := ℝ) (Finset.univ.filter fun w => G.Adj u w).card,
    Nat.cast_nonneg (α := ℝ) (Finset.univ.filter fun w => G.Adj w u).card]

end SingleEvenTreeProof

open scoped Classical in
/--
**TAS Trees Conjecture: Trees with a single even-degree vertex.**

Proven case of TAS Trees Conjecture: any tree containing exactly one vertex of even degree
possesses an orientation satisfying the Tournament Anti-Sidorenko inequality $t_{\vec{T}}(G) \le 2^{-e(T)}$.
-/
theorem tournament_anti_sidorenko_single_even_degree_tree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree)
    (hEven : (Finset.univ.filter (fun v => Even (T.degree v))).card = 1) :
    ∃ (D : Digraph V),
      D.IsOrientation T ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
        (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament →
        Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hEven
  have hr_even : Even (T.degree r) := by
    have : r ∈ Finset.univ.filter (fun v => Even (T.degree v)) := by rw [hr_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hodd : ∀ v : V, v ≠ r → ¬ Even (T.degree v) := by
    intro v hv hev
    have hmem : v ∈ Finset.univ.filter (fun v => Even (T.degree v)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩
    rw [hr_eq, Finset.mem_singleton] at hmem
    exact hv hmem
  -- For each vertex `v`, split its children into equal-sized `outCh v` and `inCh v`.
  have hsplit : ∀ v : V, ∃ t : Finset V, t ⊆ children T r v ∧ t.card = (children T r v \ t).card :=
    fun v => exists_half_subset (children T r v) (card_children_even hTree r hr_even hodd v)
  let outCh : V → Finset V := fun v => (hsplit v).choose
  have hout_sub : ∀ v, outCh v ⊆ children T r v := fun v => (hsplit v).choose_spec.1
  have hout_card : ∀ v, (outCh v).card = (children T r v \ outCh v).card :=
    fun v => (hsplit v).choose_spec.2
  -- Orient `v → c` for `c ∈ outCh v`, and `c → v` for `c ∈ children T r v \ outCh v`.
  let D : Digraph V :=
    { Adj := fun x y => (y ∈ outCh x) ∨ (x ∈ children T r y \ outCh y) }
  have hD_orient : D.IsOrientation T := by
    constructor
    · intro x y hxy
      rcases hxy with h1 | h2
      · have hc := hout_sub x h1
        exact (Finset.mem_filter.mp hc).2.1
      · have hc := (Finset.mem_sdiff.mp h2).1
        exact (Finset.mem_filter.mp hc).2.1.symm
    · intro x y hxy
      rcases tree_dist_adj_cases hTree r x y hxy with h1 | h2
      · have hy_ch : y ∈ children T r x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, h1⟩
        have hx_not_ch : x ∉ children T r y := by
          intro h; have := (Finset.mem_filter.mp h).2.2; omega
        have hx_not_out : x ∉ outCh y := fun h => hx_not_ch (hout_sub y h)
        have h_dir1 : D.Adj x y ↔ y ∈ outCh x := by
          simp [D, hx_not_ch]
        have h_dir2 : D.Adj y x ↔ y ∉ outCh x := by
          simp [D, hx_not_out, hy_ch]
        rw [h_dir1, h_dir2, not_not]
      · have hx_ch : x ∈ children T r y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm, h2⟩
        have hy_not_ch : y ∉ children T r x := by
          intro h; have := (Finset.mem_filter.mp h).2.2; omega
        have hy_not_out : y ∉ outCh x := fun h => hy_not_ch (hout_sub x h)
        have h_dir1 : D.Adj x y ↔ x ∉ outCh y := by
          simp [D, hy_not_out, hx_ch]
        have h_dir2 : D.Adj y x ↔ x ∈ outCh y := by
          simp [D, hy_not_ch]
        rw [h_dir1, h_dir2]
  refine ⟨D, hD_orient, ?_⟩
  intro W _ _ _ G _ hG
  -- Prove the subtree homomorphism bound by strong induction on `(subtree hTree r v).card`.
  have hbound : ∀ m : ℕ, ∀ v : V, (subtree hTree r v).card = m → ∀ u : W,
      (Fintype.card (RootedHom D G (subtree hTree r v) v u) : ℝ) ≤
        ((Fintype.card W : ℝ) / 2) ^ ((subtree hTree r v).card - 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro v hcard_v u
      have hdec := subtree_decomp hTree r v
      let ch := children T r v
      let childValid (c : V) (w : W) : Prop :=
        if c ∈ outCh v then G.Adj u w else G.Adj w u
      let ChildData (c : V) := Σ w : { w : W // childValid c w },
        RootedHom D G (subtree hTree r c) c w.1
      have hsub_le_v : ∀ c ∈ ch, subtree hTree r c ⊆ subtree hTree r v := by
        intro c hc x hx
        rw [hdec.1]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩)
      have hsub_lt : ∀ c ∈ ch, (subtree hTree r c).card < (subtree hTree r v).card := by
        intro c hc
        have hss : subtree hTree r c ⊂ subtree hTree r v := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub_le_v c hc, fun heq => ?_⟩
          have hv_in : v ∈ subtree hTree r c := heq ▸ mem_subtree_self hTree r v
          exact hdec.2.1 (Finset.mem_biUnion.mpr ⟨c, hc, hv_in⟩)
        exact Finset.card_lt_card hss
      have hex_c : ∀ x : subtree hTree r v, x.1 ≠ v →
          ∃ c : ch, x.1 ∈ subtree hTree r c.1 := by
        intro x hxne
        have hx_ins : x.1 ∈ insert v (ch.biUnion (subtree hTree r)) := hdec.1 ▸ x.2
        have hx_bi : x.1 ∈ ch.biUnion (subtree hTree r) :=
          (Finset.mem_insert.mp hx_ins).resolve_left hxne
        rcases Finset.mem_biUnion.mp hx_bi with ⟨c, hc, hxc⟩
        exact ⟨⟨c, hc⟩, hxc⟩
      -- Exact bijection between `RootedHom` on `subtree r v` and product over `c : ch` of `ChildData c`.
      let toF : RootedHom D G (subtree hTree r v) v u → ∀ c : ch, ChildData c.1 := fun f c =>
        let hc_in_v : c.1 ∈ subtree hTree r v := hsub_le_v c.1 c.2 (mem_subtree_self hTree r c.1)
        let hvc_valid : childValid c.1 (f.1 ⟨c.1, hc_in_v⟩) := by
          have hv_in : v ∈ subtree hTree r v := mem_subtree_self hTree r v
          have hfv : f.1 ⟨v, hv_in⟩ = u := f.2.1 hv_in
          unfold childValid
          by_cases hout : c.1 ∈ outCh v
          · simp only [hout, ↓reduceIte]
            have hadjG := f.2.2 ⟨v, hv_in⟩ ⟨c.1, hc_in_v⟩ (Or.inl hout)
            rwa [hfv] at hadjG
          · simp only [hout, ↓reduceIte]
            have hadjG := f.2.2 ⟨c.1, hc_in_v⟩ ⟨v, hv_in⟩ (Or.inr (Finset.mem_sdiff.mpr ⟨c.2, hout⟩))
            rwa [hfv] at hadjG
        ⟨⟨f.1 ⟨c.1, hc_in_v⟩, hvc_valid⟩,
          ⟨fun x => f.1 ⟨x.1, hsub_le_v c.1 c.2 x.2⟩,
            fun _ => rfl,
            fun x y hxy => f.2.2 ⟨x.1, hsub_le_v c.1 c.2 x.2⟩ ⟨y.1, hsub_le_v c.1 c.2 y.2⟩ hxy⟩⟩
      let invF : (∀ c : ch, ChildData c.1) → RootedHom D G (subtree hTree r v) v u := fun g =>
        let ffun : subtree hTree r v → W := fun x =>
          if hx : x.1 = v then u
          else (g (hex_c x hx).choose).2.1 ⟨x.1, (hex_c x hx).choose_spec⟩
        have hffun_child : ∀ (c : ch) (x : subtree hTree r c.1),
            ffun ⟨x.1, hsub_le_v c.1 c.2 x.2⟩ = (g c).2.1 x := by
          intro c x
          have hxne : x.1 ≠ v := fun h =>
            hdec.2.1 (Finset.mem_biUnion.mpr ⟨c.1, c.2, h ▸ x.2⟩)
          simp only [ffun, hxne, ↓reduceDIte]
          have hceq : (hex_c ⟨x.1, hsub_le_v c.1 c.2 x.2⟩ hxne).choose = c := by
            apply Subtype.ext
            by_contra hne
            exact Finset.disjoint_left.mp
              (hdec.2.2 (hex_c ⟨x.1, hsub_le_v c.1 c.2 x.2⟩ hxne).choose.2 c.2 hne)
              (hex_c ⟨x.1, hsub_le_v c.1 c.2 x.2⟩ hxne).choose_spec x.2
          have hdep : ∀ (c' : ch) (hx' : x.1 ∈ subtree hTree r c'.1), c' = c →
              (g c').2.1 ⟨x.1, hx'⟩ = (g c).2.1 x := by
            rintro c' hx' rfl; rfl
          exact hdep _ _ hceq
        ⟨ffun,
          fun _ => by simp [ffun],
          fun x y hxy => by
            have hadjT : T.Adj x.1 y.1 := hD_orient.1 x.1 y.1 hxy
            rcases subtree_adj_decomp hTree r v x.1 y.1 x.2 y.2 hadjT with
              ⟨hxv, hyc⟩ | ⟨hyv, hxc⟩ | ⟨c, hc, hxc, hyc⟩
            · have hx_val : ffun x = u := by simp [ffun, hxv]
              have hy_val : ffun y = (g ⟨y.1, hyc⟩).1.1 := by
                have h1 := hffun_child ⟨y.1, hyc⟩ ⟨y.1, mem_subtree_self hTree r y.1⟩
                have h2 := (g ⟨y.1, hyc⟩).2.2.1 (mem_subtree_self hTree r y.1)
                exact h1.trans h2
              have hval := (g ⟨y.1, hyc⟩).1.2
              have hyout : y.1 ∈ outCh v := by
                rw [hxv] at hxy
                rcases hxy with h1 | h2
                · exact h1
                · exfalso
                  have h1 : v ∈ children T r y.1 := (Finset.mem_sdiff.mp h2).1
                  have d1 := (Finset.mem_filter.mp hyc).2.2
                  have d2 := (Finset.mem_filter.mp h1).2.2
                  omega
              rw [hx_val, hy_val]
              simpa [childValid, hyout] using hval
            · have hy_val : ffun y = u := by simp [ffun, hyv]
              have hx_val : ffun x = (g ⟨x.1, hxc⟩).1.1 := by
                have h1 := hffun_child ⟨x.1, hxc⟩ ⟨x.1, mem_subtree_self hTree r x.1⟩
                have h2 := (g ⟨x.1, hxc⟩).2.2.1 (mem_subtree_self hTree r x.1)
                exact h1.trans h2
              have hval := (g ⟨x.1, hxc⟩).1.2
              have hxnotout : x.1 ∉ outCh v := by
                rw [hyv] at hxy
                rcases hxy with h1 | h2
                · exfalso
                  have h1' := hout_sub x.1 h1
                  have d1 := (Finset.mem_filter.mp hxc).2.2
                  have d2 := (Finset.mem_filter.mp h1').2.2
                  omega
                · exact (Finset.mem_sdiff.mp h2).2
              rw [hx_val, hy_val]
              simpa [childValid, hxnotout] using hval
            · rw [hffun_child ⟨c, hc⟩ ⟨x.1, hxc⟩, hffun_child ⟨c, hc⟩ ⟨y.1, hyc⟩]
              exact (g ⟨c, hc⟩).2.2.2 ⟨x.1, hxc⟩ ⟨y.1, hyc⟩ hxy⟩
      let e : RootedHom D G (subtree hTree r v) v u ≃ ∀ c : ch, ChildData c.1 :=
        { toFun := toF
          invFun := invF
          left_inv := fun f => by
            apply Subtype.ext
            funext x
            show (if hx : x.1 = v then u else _) = f.1 x
            by_cases hxv : x.1 = v
            · simp only [hxv, ↓reduceDIte]
              have hxe : x = ⟨v, mem_subtree_self hTree r v⟩ := Subtype.ext hxv
              rw [hxe]
              exact (f.2.1 (mem_subtree_self hTree r v)).symm
            · simp only [hxv, ↓reduceDIte]
              rfl
          right_inv := fun g => by
            funext c
            have hcne : c.1 ≠ v := fun h =>
              hdec.2.1 (Finset.mem_biUnion.mpr ⟨c.1, c.2, h ▸ mem_subtree_self hTree r c.1⟩)
            have hffun_c : ∀ (x : subtree hTree r c.1),
                (invF g).1 ⟨x.1, hsub_le_v c.1 c.2 x.2⟩ = (g c).2.1 x := by
              intro x
              have hxne : x.1 ≠ v := fun h =>
                hdec.2.1 (Finset.mem_biUnion.mpr ⟨c.1, c.2, h ▸ x.2⟩)
              show (if hx : x.1 = v then u else _) = (g c).2.1 x
              simp only [hxne, ↓reduceDIte]
              have hceq : (hex_c ⟨x.1, hsub_le_v c.1 c.2 x.2⟩ hxne).choose = c := by
                apply Subtype.ext
                by_contra hne
                exact Finset.disjoint_left.mp
                  (hdec.2.2 (hex_c ⟨x.1, hsub_le_v c.1 c.2 x.2⟩ hxne).choose.2 c.2 hne)
                  (hex_c ⟨x.1, hsub_le_v c.1 c.2 x.2⟩ hxne).choose_spec x.2
              have hdep : ∀ (c' : ch) (hx' : x.1 ∈ subtree hTree r c'.1), c' = c →
                  (g c').2.1 ⟨x.1, hx'⟩ = (g c).2.1 x := by
                rintro c' hx' rfl; rfl
              exact hdep _ _ hceq
            have hfst : (toF (invF g) c).1 = (g c).1 := by
              apply Subtype.ext
              exact (hffun_c ⟨c.1, mem_subtree_self hTree r c.1⟩).trans
                ((g c).2.2.1 (mem_subtree_self hTree r c.1))
            have hsigma_eq : ∀ {w₁ w₂ : { w : W // childValid c.1 w }}
                (a : RootedHom D G (subtree hTree r c.1) c.1 w₁.1)
                (b : RootedHom D G (subtree hTree r c.1) c.1 w₂.1),
                w₁ = w₂ → a.1 = b.1 → (⟨w₁, a⟩ : ChildData c.1) = ⟨w₂, b⟩ := by
              rintro w₁ _ a b rfl h; exact congrArg (Sigma.mk w₁) (Subtype.ext h)
            exact hsigma_eq _ _ hfst (funext hffun_c) }
      have hcard_prod : (Fintype.card (RootedHom D G (subtree hTree r v) v u) : ℝ) =
          ∏ c ∈ ch, (Fintype.card (ChildData c) : ℝ) := by
        rw [Fintype.card_congr e, Fintype.card_pi, Nat.cast_prod, ← Finset.prod_coe_sort ch]
      have hchild_bd : ∀ c ∈ ch, (Fintype.card (ChildData c) : ℝ) ≤
          ((if c ∈ outCh v then (Finset.univ.filter fun w => G.Adj u w).card
            else (Finset.univ.filter fun w => G.Adj w u).card) : ℝ) *
          ((Fintype.card W : ℝ) / 2) ^ ((subtree hTree r c).card - 1) := by
        intro c hc
        have hlt : (subtree hTree r c).card < m := hcard_v ▸ hsub_lt c hc
        have hsigma : (Fintype.card (ChildData c) : ℝ) =
            ∑ w : { w : W // childValid c w },
              (Fintype.card (RootedHom D G (subtree hTree r c) c w.1) : ℝ) := by
          rw [Fintype.card_sigma, Nat.cast_sum]
        rw [hsigma]
        have hle_sum : ∑ w : { w : W // childValid c w },
              (Fintype.card (RootedHom D G (subtree hTree r c) c w.1) : ℝ) ≤
            ∑ _w : { w : W // childValid c w },
              ((Fintype.card W : ℝ) / 2) ^ ((subtree hTree r c).card - 1) :=
          Finset.sum_le_sum fun w _ => ih (subtree hTree r c).card hlt c rfl w.1
        calc (∑ w : { w : W // childValid c w },
                (Fintype.card (RootedHom D G (subtree hTree r c) c w.1) : ℝ))
            ≤ ∑ _w : { w : W // childValid c w },
                ((Fintype.card W : ℝ) / 2) ^ ((subtree hTree r c).card - 1) := hle_sum
          _ = (Fintype.card { w : W // childValid c w } : ℝ) *
                ((Fintype.card W : ℝ) / 2) ^ ((subtree hTree r c).card - 1) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ((if c ∈ outCh v then (Finset.univ.filter fun w => G.Adj u w).card
                else (Finset.univ.filter fun w => G.Adj w u).card) : ℝ) *
                ((Fintype.card W : ℝ) / 2) ^ ((subtree hTree r c).card - 1) := by
                congr 1
                norm_cast
                rw [Fintype.card_subtype]
                by_cases hout : c ∈ outCh v <;> simp [childValid, hout]
      rw [hcard_prod]
      have hprod_le : ∏ c ∈ ch, (Fintype.card (ChildData c) : ℝ) ≤
          ∏ c ∈ ch,
            (((if c ∈ outCh v then (Finset.univ.filter fun w => G.Adj u w).card
               else (Finset.univ.filter fun w => G.Adj w u).card) : ℝ) *
             ((Fintype.card W : ℝ) / 2) ^ ((subtree hTree r c).card - 1)) := by
        have hgen : ∀ (s : Finset V), (∀ c ∈ s, (Fintype.card (ChildData c) : ℝ) ≤
            (((if c ∈ outCh v then (Finset.univ.filter fun w => G.Adj u w).card
               else (Finset.univ.filter fun w => G.Adj w u).card) : ℝ) *
             ((Fintype.card W : ℝ) / 2) ^ ((subtree hTree r c).card - 1))) →
            ∏ c ∈ s, (Fintype.card (ChildData c) : ℝ) ≤
            ∏ c ∈ s, (((if c ∈ outCh v then (Finset.univ.filter fun w => G.Adj u w).card
               else (Finset.univ.filter fun w => G.Adj w u).card) : ℝ) *
             ((Fintype.card W : ℝ) / 2) ^ ((subtree hTree r c).card - 1)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert c s hcs ihs =>
            intro hbd
            rw [Finset.prod_insert hcs, Finset.prod_insert hcs]
            have h1 := hbd c (Finset.mem_insert_self c s)
            have h2 := ihs fun x hx => hbd x (Finset.mem_insert_of_mem hx)
            have h0a : 0 ≤ (Fintype.card (ChildData c) : ℝ) := Nat.cast_nonneg _
            have h0b : 0 ≤ ∏ x ∈ s, (Fintype.card (ChildData x) : ℝ) := by
              rw [← Nat.cast_prod]
              exact Nat.cast_nonneg _
            exact mul_le_mul h1 h2 h0b (le_trans h0a h1)
        exact hgen ch hchild_bd
      rw [Finset.prod_mul_distrib] at hprod_le
      have hsplit_ch : ch = outCh v ∪ (ch \ outCh v) :=
        (Finset.union_sdiff_of_subset (hout_sub v)).symm
      have hdisj_ch : Disjoint (outCh v) (ch \ outCh v) := disjoint_sdiff_self_right
      have hdeg_prod : (∏ c ∈ ch,
          ((if c ∈ outCh v then (Finset.univ.filter fun w => G.Adj u w).card
            else (Finset.univ.filter fun w => G.Adj w u).card) : ℝ)) ≤
          ((Fintype.card W : ℝ) / 2) ^ ch.card := by
        rw [hsplit_ch, Finset.prod_union hdisj_ch]
        have h1 : ∏ c ∈ outCh v,
            ((if c ∈ outCh v then (Finset.univ.filter fun w => G.Adj u w).card
              else (Finset.univ.filter fun w => G.Adj w u).card) : ℝ) =
            ((Finset.univ.filter fun w => G.Adj u w).card : ℝ) ^ (outCh v).card := by
          rw [Finset.prod_congr rfl (g := fun _ => ((Finset.univ.filter fun w => G.Adj u w).card : ℝ))
            (fun c hc => by simp [hc]), Finset.prod_const]
        have h2 : ∏ c ∈ ch \ outCh v,
            ((if c ∈ outCh v then (Finset.univ.filter fun w => G.Adj u w).card
              else (Finset.univ.filter fun w => G.Adj w u).card) : ℝ) =
            ((Finset.univ.filter fun w => G.Adj w u).card : ℝ) ^ (ch \ outCh v).card := by
          rw [Finset.prod_congr rfl (g := fun _ => ((Finset.univ.filter fun w => G.Adj w u).card : ℝ))
            (fun c hc => by
              have hnot : c ∉ outCh v := (Finset.mem_sdiff.mp hc).2
              simp only [hnot, ↓reduceIte]), Finset.prod_const]
        rw [h1, h2, ← hout_card v, ← mul_pow]
        have hcard_ch : (outCh v ∪ (ch \ outCh v)).card = 2 * (outCh v).card := by
          rw [Finset.card_union_of_disjoint hdisj_ch, ← hout_card v, two_mul]
        rw [hcard_ch, pow_mul]
        exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (tournament_deg_prod_le G hG u) _
      have hexp_sum : ch.card + ∑ c ∈ ch, ((subtree hTree r c).card - 1) =
          (subtree hTree r v).card - 1 := by
        have hcard_decomp : (subtree hTree r v).card = 1 + ∑ c ∈ ch, (subtree hTree r c).card := by
          have hd : (subtree hTree r v).card =
              1 + ∑ c ∈ children T r v, (subtree hTree r c).card := by
            rw [hdec.1, Finset.card_insert_of_notMem hdec.2.1, Finset.card_biUnion hdec.2.2]
            omega
          exact hd
        have hsum_pos : ∑ c ∈ ch, ((subtree hTree r c).card - 1) + ch.card =
            ∑ c ∈ ch, (subtree hTree r c).card := by
          have hones : ch.card = ∑ _c ∈ ch, (1 : ℕ) := by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
          rw [hones, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hpos : 1 ≤ (subtree hTree r c).card :=
            Finset.card_pos.mpr ⟨c, mem_subtree_self hTree r c⟩
          omega
        omega
      calc (∏ c ∈ ch, (Fintype.card (ChildData c) : ℝ))
          ≤ (∏ c ∈ ch, ((if c ∈ outCh v then (Finset.univ.filter fun w => G.Adj u w).card
              else (Finset.univ.filter fun w => G.Adj w u).card) : ℝ)) *
            (∏ c ∈ ch, ((Fintype.card W : ℝ) / 2) ^ ((subtree hTree r c).card - 1)) := hprod_le
        _ ≤ ((Fintype.card W : ℝ) / 2) ^ ch.card *
            ((Fintype.card W : ℝ) / 2) ^ (∑ c ∈ ch, ((subtree hTree r c).card - 1)) := by
              rw [Finset.prod_pow_eq_pow_sum]
              exact mul_le_mul_of_nonneg_right hdeg_prod (by positivity)
        _ = ((Fintype.card W : ℝ) / 2) ^ ((subtree hTree r v).card - 1) := by
              rw [← pow_add, hexp_sum]
  -- Sum over `u : W` at `v = r`.
  let eAll : (D →g G) ≃ Σ u : W, RootedHom D G (subtree hTree r r) r u :=
    { toFun := fun f => ⟨f r, ⟨fun x => f x.1, fun _ => rfl, fun x y hxy => f.map_adj' hxy⟩⟩
      invFun := fun ⟨_, g⟩ =>
        ⟨fun x => g.1 ⟨x, by rw [subtree_root_eq_univ]; exact Finset.mem_univ _⟩,
          fun hxy => g.2.2 ⟨_, _⟩ ⟨_, _⟩ hxy⟩
      left_inv := fun f => by cases f; rfl
      right_inv := fun ⟨u, ⟨g, hg⟩⟩ => by
        have hu : g ⟨r, mem_subtree_self hTree r r⟩ = u := hg.1 (mem_subtree_self hTree r r)
        dsimp only
        cases hu
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext rfl)) }
  have hcount_eq : (Digraph.homCount D G : ℝ) =
      ∑ u : W, (Fintype.card (RootedHom D G (subtree hTree r r) r u) : ℝ) := by
    unfold Digraph.homCount
    rw [Fintype.card_congr eAll, Fintype.card_sigma, Nat.cast_sum]
  have hroot_card : (subtree hTree r r).card = Fintype.card V := by
    rw [subtree_root_eq_univ, Finset.card_univ]
  have hcount_le : (Digraph.homCount D G : ℝ) ≤
      (Fintype.card W : ℝ) * ((Fintype.card W : ℝ) / 2) ^ (Fintype.card V - 1) := by
    rw [hcount_eq]
    calc (∑ u : W, (Fintype.card (RootedHom D G (subtree hTree r r) r u) : ℝ))
        ≤ ∑ _u : W, ((Fintype.card W : ℝ) / 2) ^ ((subtree hTree r r).card - 1) :=
            Finset.sum_le_sum fun u _ => hbound _ r rfl u
      _ = (Fintype.card W : ℝ) * ((Fintype.card W : ℝ) / 2) ^ (Fintype.card V - 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hroot_card]
  have hedge_card : T.edgeFinset.card = Fintype.card V - 1 := by
    have h := hTree.card_edgeFinset
    omega
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
  unfold Digraph.homDensity
  rw [hedge_card, div_le_iff₀ (pow_pos hW_pos _)]
  calc (Digraph.homCount D G : ℝ)
      ≤ (Fintype.card W : ℝ) * ((Fintype.card W : ℝ) / 2) ^ (Fintype.card V - 1) := hcount_le
    _ = (1 / 2 : ℝ) ^ (Fintype.card V - 1) * (Fintype.card W : ℝ) ^ (Fintype.card V) := by
          rw [div_pow, show (1 / 2 : ℝ) ^ (Fintype.card V - 1) = 1 / 2 ^ (Fintype.card V - 1) by
            rw [one_div, inv_pow, one_div]]
          have hpow : (Fintype.card W : ℝ) ^ Fintype.card V =
              (Fintype.card W : ℝ) * (Fintype.card W : ℝ) ^ (Fintype.card V - 1) := by
            conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega, pow_succ,
              mul_comm]
          rw [hpow]
          ring

end SidorenkoConjecture
