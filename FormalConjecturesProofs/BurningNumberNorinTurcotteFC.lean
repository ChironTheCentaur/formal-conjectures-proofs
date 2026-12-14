/-
Copyright 2025-2026 The Formal Conjectures Authors.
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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BurningNumberConjecture

variable {V : Type*}

/-- The ball-cover condition for burning a graph: every vertex is reachable from some
centre `x i` at distance at most `k - 1 - i`. The centres may repeat or already be burning
when their round starts. For finite graphs, the least such `k` is the usual burning number
[BJR16, Corollary 3]. -/
def IsBurningSequence (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) : Prop :=
  ∀ v, ∃ i, G.Reachable (x i) v ∧ G.dist (x i) v + (i : ℕ) < k

/-- The **burning number** `b(G)`: the least number of rounds needed to burn every vertex
of `G`. -/
noncomputable def burningNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ x : Fin k → V, IsBurningSequence G x}

section TreeGeometry

private def treeSize (V : Type*) [Fintype V] : ℕ := Fintype.card V - 1

private noncomputable def uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

private lemma uniquePath_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (uniquePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

private lemma uniquePath_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) : p = uniquePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

private lemma tree_dist_eq_length {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    T.dist u v = (uniquePath hT u v).length := by
  have hr : T.Reachable u v := hT.1 u v
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  have hle1 : T.dist u v ≤ (uniquePath hT u v).length :=
    SimpleGraph.dist_le (uniquePath hT u v)
  have hle2 : (uniquePath hT u v).length ≤ T.dist u v := by
    classical
    have heq := uniquePath_eq hT q.bypass q.bypass_isPath
    rw [← heq, ← hq]
    exact q.length_bypass_le_length
  exact le_antisymm hle1 hle2

private lemma tree_dist_triangle {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v w : V) : T.dist u w ≤ T.dist u v + T.dist v w := by
  rw [tree_dist_eq_length hT u v, tree_dist_eq_length hT v w]
  calc T.dist u w ≤ ((uniquePath hT u v).append (uniquePath hT v w)).length :=
        SimpleGraph.dist_le _
    _ = (uniquePath hT u v).length + (uniquePath hT v w).length := by simp

private lemma tree_dist_eq_zero_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    T.dist u v = 0 ↔ u = v := by
  rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  exact ⟨fun h => h.resolve_right (not_not.mpr (hT.1 u v)), Or.inl⟩

private lemma tree_path_append_isPath {V : Type*} {T : SimpleGraph V} {u v w : V}
    (p : T.Walk u v) (q : T.Walk v w) (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ x, x ∈ p.support → x ∈ q.support → x = v) : (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def] at hp hq ⊢
  rw [SimpleGraph.Walk.support_append]
  have htail : q.support.tail.Nodup := hq.tail
  refine List.nodup_append.mpr ⟨hp, htail, ?_⟩
  intro x hx1 y hy2 hxy
  subst hxy
  have hx2 : x ∈ q.support := List.mem_of_mem_tail hy2
  have hxv : x = v := hdisj x hx1 hx2
  subst hxv
  have hcons : q.support = x :: q.support.tail := by
    cases hq_sup : q.support with
    | nil => exact False.elim (SimpleGraph.Walk.support_ne_nil q hq_sup)
    | cons a t =>
      have ha : a = x := by
        have hhd := SimpleGraph.Walk.head_support q
        simp [hq_sup] at hhd
        exact hhd
      subst ha
      rfl
  rw [hcons] at hq
  exact (List.nodup_cons.mp hq).1 hy2

private lemma walk_first_hit {V : Type*} [DecidableEq V] {T : SimpleGraph V} {w v₀ : V}
    (S : Finset V) (q : T.Walk w v₀) (hv₀ : v₀ ∈ S) :
    ∃ u ∈ S, ∃ hu : u ∈ q.support, ∀ x ∈ (q.takeUntil u hu).support, x ∈ S → x = u := by
  induction q with
  | @nil a =>
    refine ⟨a, hv₀, by simp, ?_⟩
    intro x hx _
    simp [SimpleGraph.Walk.takeUntil] at hx
    exact hx
  | @cons a b c hab q ih =>
    by_cases ha : a ∈ S
    · refine ⟨a, ha, by simp, ?_⟩
      intro x hx _
      simp [SimpleGraph.Walk.takeUntil] at hx
      exact hx
    · obtain ⟨u, huS, huq, hmin⟩ := ih hv₀
      have hau : a ≠ u := fun h => ha (h ▸ huS)
      have hu_mem : u ∈ (SimpleGraph.Walk.cons hab q).support := List.mem_cons_of_mem a huq
      refine ⟨u, huS, hu_mem, ?_⟩
      intro x hx hxS
      have htake : (SimpleGraph.Walk.cons hab q).takeUntil u hu_mem =
          SimpleGraph.Walk.cons hab (q.takeUntil u huq) := by
        simp [SimpleGraph.Walk.takeUntil, hau]
      rw [htake, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact False.elim (ha hxS)
      · exact hmin x hx' hxS

private lemma path_dist_on_support {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (p : T.Walk a b) (hp : p.IsPath) {x : V} (hx : x ∈ p.support) :
    T.dist a x + T.dist x b = p.length := by
  have h1 : p.takeUntil x hx = uniquePath hT a x := uniquePath_eq hT _ (hp.takeUntil hx)
  have h2 : p.dropUntil x hx = uniquePath hT x b := uniquePath_eq hT _ (hp.dropUntil hx)
  rw [tree_dist_eq_length hT a x, tree_dist_eq_length hT x b, ← h1, ← h2]
  have hlen := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p hx)
  simpa only [SimpleGraph.Walk.length_append] using hlen

private lemma mem_support_of_dist_add {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a x b : V} (h : T.dist a x + T.dist x b = T.dist a b) :
    x ∈ (uniquePath hT a b).support := by
  classical
  let q := (uniquePath hT a x).append (uniquePath hT x b)
  have hlen : q.length = T.dist a b := by
    simp [q, ← tree_dist_eq_length hT, h]
  have hbp_len : q.bypass.length = q.length := by
    have hle : q.bypass.length ≤ q.length := q.length_bypass_le_length
    have hge : T.dist a b ≤ q.bypass.length := SimpleGraph.dist_le _
    omega
  have hfin_eq : q.bypass.support.toFinset = q.support.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      exact List.mem_toFinset.mpr (q.support_bypass_subset_support (List.mem_toFinset.mp hz))
    · rw [List.toFinset_card_of_nodup q.bypass_isPath.support_nodup,
          SimpleGraph.Walk.length_support, hbp_len, ← SimpleGraph.Walk.length_support]
      exact List.toFinset_card_le q.support
  have hx_q : x ∈ q.support := by
    simp [q, SimpleGraph.Walk.support_append]
  have hx_bp : x ∈ q.bypass.support := by
    rw [← List.mem_toFinset, hfin_eq, List.mem_toFinset]
    exact hx_q
  have heq := uniquePath_eq hT q.bypass q.bypass_isPath
  rwa [← heq]

private lemma dist_add_iff_mem_support {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (a x b : V) :
    T.dist a x + T.dist x b = T.dist a b ↔ x ∈ (uniquePath hT a b).support := by
  constructor
  · exact mem_support_of_dist_add hT
  · intro hx
    have := path_dist_on_support hT (uniquePath hT a b) (uniquePath_isPath hT a b) hx
    rwa [← tree_dist_eq_length hT a b] at this

private lemma path_subpath_dist {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (p : T.Walk a b) (hp : p.IsPath)
    {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support) :
    (T.dist a x ≤ T.dist a y → T.dist a x + T.dist x y = T.dist a y) ∧
    (T.dist a y ≤ T.dist a x → T.dist a y + T.dist y x = T.dist a x) := by
  have haux : ∀ {u v : V} (hu : u ∈ p.support) (hv : v ∈ p.support),
      T.dist a u ≤ T.dist a v → T.dist a u + T.dist u v = T.dist a v := by
    intro u v hu hv hle
    have hsplit := SimpleGraph.Walk.take_spec p hv
    have hv_len : (p.takeUntil v hv).length = T.dist a v := by
      rw [tree_dist_eq_length hT a v, uniquePath_eq hT _ (hp.takeUntil hv)]
    have hu_in_take : u ∈ (p.takeUntil v hv).support := by
      by_contra hnot
      have hmem : u ∈ ((p.takeUntil v hv).append (p.dropUntil v hv)).support := by
        rw [hsplit]; exact hu
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · exact hnot h1
      · have h2' : u ∈ (p.dropUntil v hv).support := List.mem_of_mem_tail h2
        have hdp := hp.dropUntil hv
        have hdu := path_dist_on_support hT (p.dropUntil v hv) hdp h2'
        have hdu_full := path_dist_on_support hT p hp hu
        have hdv_full := path_dist_on_support hT p hp hv
        have hdrop_len : (p.dropUntil v hv).length = T.dist v b := by
          rw [tree_dist_eq_length hT v b, uniquePath_eq hT _ hdp]
        have hvu0 : T.dist v u = 0 := by omega
        have hvu : v = u := (tree_dist_eq_zero_iff hT v u).mp hvu0
        subst hvu
        exact hnot (SimpleGraph.Walk.end_mem_support _)
    have hres := path_dist_on_support hT (p.takeUntil v hv) (hp.takeUntil hv) hu_in_take
    rwa [hv_len] at hres
  exact ⟨haux hx hy, haux hy hx⟩

private lemma path_subpath_support_subset {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (p : T.Walk a b) (hp : p.IsPath)
    {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support) :
    (uniquePath hT x y).support ⊆ p.support := by
  have haux : ∀ {r s : V} (hr : r ∈ p.support) (hs : s ∈ p.support),
      T.dist a r ≤ T.dist a s → (uniquePath hT r s).support ⊆ p.support := by
    intro r s hr hs hle
    have hr_in : r ∈ (p.takeUntil s hs).support := by
      have h1 := (path_subpath_dist hT p hp hr hs).1 hle
      have h2 := (dist_add_iff_mem_support hT a r s).mp h1
      rwa [← uniquePath_eq hT _ (hp.takeUntil hs)] at h2
    have hpath : ((p.takeUntil s hs).dropUntil r hr_in).IsPath :=
      (hp.takeUntil hs).dropUntil hr_in
    have heq := uniquePath_eq hT _ hpath
    rw [← heq]
    intro z hz
    exact SimpleGraph.Walk.support_takeUntil_subset_support p hs
      (SimpleGraph.Walk.support_dropUntil_subset_support (p.takeUntil s hs) hr_in hz)
  rcases le_total (T.dist a x) (T.dist a y) with hle | hle
  · exact haux hx hy hle
  · have hsub := haux hy hx hle
    have hrev : (uniquePath hT y x).reverse = uniquePath hT x y :=
      uniquePath_eq hT _ (uniquePath_isPath hT y x).reverse
    rw [← hrev, SimpleGraph.Walk.support_reverse]
    intro z hz
    exact hsub (List.mem_reverse.mp hz)

private lemma tree_path_projection {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (p : T.Walk a b) (hp : p.IsPath) (w : V) :
    ∃ u ∈ p.support,
      (∀ x ∈ p.support, T.dist x w = T.dist x u + T.dist u w) ∧
      (∀ z ∈ (uniquePath hT w u).support, z ∈ p.support → z = u) := by
  let q := uniquePath hT w a
  have hq : q.IsPath := uniquePath_isPath hT w a
  have ha_mem : a ∈ p.support.toFinset := by simp
  obtain ⟨u, hu_fin, hu_q, hmin⟩ := walk_first_hit p.support.toFinset q ha_mem
  have hu_p : u ∈ p.support := List.mem_toFinset.mp hu_fin
  have hqu : q.takeUntil u hu_q = uniquePath hT w u := uniquePath_eq hT _ (hq.takeUntil hu_q)
  have hdisj : ∀ z ∈ (uniquePath hT w u).support, z ∈ p.support → z = u := by
    intro z hz hzp
    rw [← hqu] at hz
    exact hmin z hz (List.mem_toFinset.mpr hzp)
  refine ⟨u, hu_p, ?_, hdisj⟩
  intro x hx
  have hux_sub := path_subpath_support_subset hT p hp hx hu_p
  have hrev_wu : (uniquePath hT w u).reverse = uniquePath hT u w :=
    uniquePath_eq hT _ (uniquePath_isPath hT w u).reverse
  have hcat_path : ((uniquePath hT x u).append (uniquePath hT u w)).IsPath := by
    apply tree_path_append_isPath _ _ (uniquePath_isPath hT x u) (uniquePath_isPath hT u w)
    intro z hz1 hz2
    rw [← hrev_wu, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz2
    exact hdisj z hz2 (hux_sub hz1)
  have heq := uniquePath_eq hT _ hcat_path
  rw [tree_dist_eq_length hT x w, ← heq, SimpleGraph.Walk.length_append,
      ← tree_dist_eq_length hT x u, ← tree_dist_eq_length hT u w]

private lemma path_getVert_dist {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (p : T.Walk a b) (hp : p.IsPath) {k : ℕ} (hk : k ≤ p.length) :
    p.getVert k ∈ p.support ∧ T.dist a (p.getVert k) = k := by
  have hmem : p.getVert k ∈ p.support := SimpleGraph.Walk.getVert_mem_support p k
  refine ⟨hmem, ?_⟩
  have htake_len : (p.takeUntil (p.getVert k) hmem).length = k := by
    induction p generalizing k with
    | nil =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      rfl
    | @cons x y z hxy q ih =>
      cases k with
      | zero =>
        simp [SimpleGraph.Walk.getVert, SimpleGraph.Walk.takeUntil]
      | succ k' =>
        simp only [SimpleGraph.Walk.length_cons, Nat.add_le_add_iff_right] at hk
        have hq : q.IsPath := hp.of_cons
        have hmem' : q.getVert k' ∈ q.support := SimpleGraph.Walk.getVert_mem_support q k'
        have hne : x ≠ q.getVert k' := by
          intro heq
          have hnodup : (x :: q.support).Nodup := by
            simpa [SimpleGraph.Walk.isPath_def] using hp
          exact (List.nodup_cons.mp hnodup).1 (heq ▸ hmem')
        have hgv : (SimpleGraph.Walk.cons hxy q).getVert (k' + 1) = q.getVert k' := rfl
        have htake : (SimpleGraph.Walk.cons hxy q).takeUntil (q.getVert k')
            (List.mem_cons_of_mem x hmem') =
            SimpleGraph.Walk.cons hxy (q.takeUntil (q.getVert k') hmem') := by
          simp [SimpleGraph.Walk.takeUntil, hne]
        simpa [hgv, htake] using ih hq hk hmem'
  rw [tree_dist_eq_length hT a (p.getVert k), ← uniquePath_eq hT _ (hp.takeUntil hmem)]
  exact htake_len

/-- A nonempty vertex subset `S` is a subtree of a tree `T` if it is path-convex. -/
private def IsSubtree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ (uniquePath hT u v).support, x ∈ S

private lemma walk_lift_induce {V : Type*} {T : SimpleGraph V} {S : Set V}
    {a b : V} (p : T.Walk a b) (ha : a ∈ S) (hb : b ∈ S)
    (hp : ∀ x ∈ p.support, x ∈ S) :
    ∃ q : (T.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩, q.length = p.length ∧
      q.support.map Subtype.val = p.support := by
  induction p with
  | nil =>
    exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
  | @cons x y z hxy p ih =>
    have hy : y ∈ S := hp y (by simp)
    have hp' : ∀ w ∈ p.support, w ∈ S := fun w hw => hp w (List.mem_cons_of_mem x hw)
    obtain ⟨q, hlen, hsup⟩ := ih hy hb hp'
    have hadj : (T.induce S).Adj ⟨x, ha⟩ ⟨y, hy⟩ := hxy
    refine ⟨SimpleGraph.Walk.cons hadj q, by simp [hlen], ?_⟩
    simp [hsup]

private lemma isSubtree_induce_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtree hT S) : (T.induce (S : Set V)).IsTree := by
  have : Nonempty (S : Set V) := hS.1.to_subtype
  refine ⟨SimpleGraph.Connected.mk ?_, ?_⟩
  · intro u v
    obtain ⟨q, -, -⟩ := walk_lift_induce (S := (S : Set V))
      (uniquePath hT u.1 v.1) u.2 v.2 (hS.2 u.1 u.2 v.1 v.2)
    exact ⟨q⟩
  · intro u c hc
    have hmap : (c.map (SimpleGraph.Embedding.induce (G := T) (S : Set V)).toHom).IsCycle :=
      hc.map (SimpleGraph.Embedding.induce (G := T) (S : Set V)).injective
    exact hT.isAcyclic _ hmap

private lemma dist_le_induce_dist {V : Type*} {T : SimpleGraph V} {S : Set V}
    (u v : S) (hr : (T.induce S).Reachable u v) :
    T.dist u.1 v.1 ≤ (T.induce S).dist u v := by
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  rw [← hq]
  have hlen : (q.map (SimpleGraph.Embedding.induce (G := T) S).toHom).length = q.length :=
    SimpleGraph.Walk.length_map _ _
  rw [← hlen]
  exact SimpleGraph.dist_le _

/-- Descendants of `v` in tree `T` rooted at `r`. -/
private noncomputable def desc {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : Finset V :=
  Finset.univ.filter fun w => v ∈ (uniquePath hT r w).support

private lemma mem_desc_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v w : V) :
    w ∈ desc hT r v ↔ v ∈ (uniquePath hT r w).support := by
  simp [desc]

private lemma mem_desc_iff_dist {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v w : V) :
    w ∈ desc hT r v ↔ T.dist r v + T.dist v w = T.dist r w := by
  rw [mem_desc_iff, dist_add_iff_mem_support]

private lemma self_mem_desc {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : v ∈ desc hT r v := by
  rw [mem_desc_iff]
  exact SimpleGraph.Walk.end_mem_support _

private lemma desc_root {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) : desc hT r r = Finset.univ := by
  ext w
  simp [mem_desc_iff]

/-- Children of `v` in tree `T` rooted at `r`. -/
private noncomputable def children {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (_hT : T.IsTree) (r v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun c => T.Adj v c ∧ T.dist r c = T.dist r v + 1

private lemma mem_children_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v c : V) :
    c ∈ children hT r v ↔ T.Adj v c ∧ T.dist r c = T.dist r v + 1 := by
  classical
  simp [children]

private lemma child_dist_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r v c : V} (hc : c ∈ children hT r v) :
    T.Adj v c ∧ T.dist r c = T.dist r v + 1 ∧ T.dist v c = 1 := by
  rw [mem_children_iff] at hc
  refine ⟨hc.1, hc.2, ?_⟩
  have h1 : T.dist v c ≤ 1 := by
    have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hc.1 (SimpleGraph.Walk.nil (G := T)))
    simpa using this
  have hne : v ≠ c := hc.1.ne
  have hpos : T.dist v c ≠ 0 := fun h0 => hne ((tree_dist_eq_zero_iff hT v c).mp h0)
  omega

private lemma mem_desc_child_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r v w : V} (hw : w ∈ desc hT r v) (hne : w ≠ v) :
    ∃ c ∈ children hT r v, w ∈ desc hT r c := by
  have hv_mem : v ∈ (uniquePath hT r w).support := (mem_desc_iff hT r v w).mp hw
  let q := (uniquePath hT r w).dropUntil v hv_mem
  have hq_path : q.IsPath := (uniquePath_isPath hT r w).dropUntil hv_mem
  cases hq_eq : q with
  | nil =>
    exact False.elim (hne rfl)
  | @cons _ c _ hvc q' =>
    have hq_eq' : SimpleGraph.Walk.cons hvc q' = uniquePath hT v w := by
      rw [← hq_eq]
      exact uniquePath_eq hT q hq_path
    have hdist_vw : T.dist v w = 1 + q'.length := by
      rw [tree_dist_eq_length hT v w, ← hq_eq']
      simp [Nat.add_comm]
    have hdist_cw : T.dist c w = q'.length := by
      have hq'p : q'.IsPath := (hq_eq ▸ hq_path).of_cons
      rw [tree_dist_eq_length hT c w, ← uniquePath_eq hT q' hq'p]
    have hdist_rv_vw : T.dist r v + T.dist v w = T.dist r w :=
      (mem_desc_iff_dist hT r v w).mp hw
    have htri_rc : T.dist r c ≤ T.dist r v + 1 := by
      have := tree_dist_triangle hT r v c
      have hvc1 : T.dist v c ≤ 1 := by
        simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hvc (SimpleGraph.Walk.nil (G := T)))
      omega
    have htri_rw : T.dist r w ≤ T.dist r c + T.dist c w := tree_dist_triangle hT r c w
    have hrc : T.dist r c = T.dist r v + 1 := by omega
    have hrc_cw : T.dist r c + T.dist c w = T.dist r w := by omega
    refine ⟨c, (mem_children_iff hT r v c).mpr ⟨hvc, hrc⟩, (mem_desc_iff_dist hT r c w).mpr hrc_cw⟩

private lemma desc_children_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r v c₁ c₂ : V}
    (hc₁ : c₁ ∈ children hT r v) (hc₂ : c₂ ∈ children hT r v) (hne : c₁ ≠ c₂) :
    Disjoint (desc hT r c₁) (desc hT r c₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  have h1 := (mem_desc_iff hT r c₁ w).mp hw₁
  have h2 := (mem_desc_iff hT r c₂ w).mp hw₂
  have hd₁ := (child_dist_eq hT hc₁).2.1
  have hd₂ := (child_dist_eq hT hc₂).2.1
  have hsub := (path_subpath_dist hT (uniquePath hT r w) (uniquePath_isPath hT r w) h1 h2).1
    (by omega)
  have hc0 : T.dist c₁ c₂ = 0 := by omega
  exact hne ((tree_dist_eq_zero_iff hT c₁ c₂).mp hc0)

private lemma desc_child_subset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r v c : V} (hc : c ∈ children hT r v) :
    desc hT r c ⊆ desc hT r v ∧ v ∉ desc hT r c := by
  have ⟨_, hrc, hvc⟩ := child_dist_eq hT hc
  constructor
  · intro w hw
    rw [mem_desc_iff_dist] at hw ⊢
    have htri : T.dist v w ≤ T.dist v c + T.dist c w := tree_dist_triangle hT v c w
    have htri2 : T.dist r w ≤ T.dist r v + T.dist v w := tree_dist_triangle hT r v w
    omega
  · intro hv
    rw [mem_desc_iff_dist] at hv
    omega

private lemma desc_eq_insert_biUnion_children {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    desc hT r v = insert v ((children hT r v).biUnion (desc hT r)) := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro hw
    by_cases hwv : w = v
    · exact Or.inl hwv
    · exact Or.inr (mem_desc_child_of_ne hT hw hwv)
  · rintro (rfl | ⟨c, hc, hwc⟩)
    · exact self_mem_desc hT r w
    · exact (desc_child_subset hT hc).1 hwc

private lemma isSubtree_of_children_subset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v : V)
    {F : Finset V} (hF : F ⊆ children hT r v) :
    let C := F.biUnion (desc hT r)
    IsSubtree hT (insert v C) ∧ IsSubtree hT (insert v (Finset.univ \ C)) := by
  intro C
  have hpath_in_child : ∀ c ∈ children hT r v, ∀ a ∈ desc hT r c,
      ∀ x ∈ (uniquePath hT v a).support, x = v ∨ x ∈ desc hT r c := by
    intro c hc a ha x hx
    have ⟨hadj, hrc, hvc⟩ := child_dist_eq hT hc
    have hac : T.dist r c + T.dist c a = T.dist r a := (mem_desc_iff_dist hT r c a).mp ha
    have hva : T.dist v a = 1 + T.dist c a := by
      have h1 : T.dist r v + T.dist v a = T.dist r a :=
        (mem_desc_iff_dist hT r v a).mp ((desc_child_subset hT hc).1 ha)
      omega
    by_cases hxv : x = v
    · exact Or.inl hxv
    · right
      have hcat_path : (SimpleGraph.Walk.cons hadj (uniquePath hT c a)).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
        refine ⟨?_, (uniquePath_isPath hT c a).support_nodup⟩
        intro hv_in
        have := (dist_add_iff_mem_support hT c v a).mpr hv_in
        rw [SimpleGraph.dist_comm (u := c) (v := v)] at this
        omega
      have heq := uniquePath_eq hT _ hcat_path
      rw [← heq, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact False.elim (hxv rfl)
      · have hcx : T.dist c x + T.dist x a = T.dist c a :=
          (dist_add_iff_mem_support hT c x a).mpr hx'
        have htri1 : T.dist r x ≤ T.dist r c + T.dist c x := tree_dist_triangle hT r c x
        have htri2 : T.dist r a ≤ T.dist r x + T.dist x a := tree_dist_triangle hT r x a
        exact (mem_desc_iff_dist hT r c x).mpr (by omega)
  have hpath_outside : ∀ c ∈ children hT r v, ∀ b, b ∉ desc hT r c →
      ∀ x ∈ (uniquePath hT v b).support, x ∉ desc hT r c := by
    intro c hc b hb x hx hxc
    have hxb : T.dist v x + T.dist x b = T.dist v b :=
      (dist_add_iff_mem_support hT v x b).mpr hx
    have ⟨_, hrc, hvc⟩ := child_dist_eq hT hc
    have hvcx : T.dist v c + T.dist c x = T.dist v x := by
      have h1 : T.dist r c + T.dist c x = T.dist r x := (mem_desc_iff_dist hT r c x).mp hxc
      have h2 : T.dist r v + T.dist v x = T.dist r x :=
        (mem_desc_iff_dist hT r v x).mp ((desc_child_subset hT hc).1 hxc)
      omega
    have htri_cb : T.dist c b ≤ T.dist c x + T.dist x b := tree_dist_triangle hT c x b
    have htri_vb : T.dist v b ≤ T.dist v c + T.dist c b := tree_dist_triangle hT v c b
    have hvcb : T.dist v c + T.dist c b = T.dist v b := by omega
    obtain ⟨u, hu_rv, hu_dist, _⟩ :=
      tree_path_projection hT (uniquePath hT r v) (uniquePath_isPath hT r v) b
    have hru_uv : T.dist r u + T.dist u v = T.dist r v :=
      (dist_add_iff_mem_support hT r u v).mpr hu_rv
    have hrb : T.dist r b = T.dist r u + T.dist u b := hu_dist r (by simp)
    have hvb : T.dist v b = T.dist v u + T.dist u b := hu_dist v (by simp)
    have hrv_sub : (uniquePath hT r v).support ⊆ (uniquePath hT r c).support := by
      have h1 := (dist_add_iff_mem_support hT r v c).mp (by omega)
      have h2 := uniquePath_eq hT _ ((uniquePath_isPath hT r c).takeUntil h1)
      rw [← h2]
      exact SimpleGraph.Walk.support_takeUntil_subset_support _ h1
    have hrc_u : T.dist r u + T.dist u c = T.dist r c :=
      (dist_add_iff_mem_support hT r u c).mpr (hrv_sub hu_rv)
    have huv_vc : T.dist u v + T.dist v c = T.dist u c := by omega
    rw [SimpleGraph.dist_comm (u := v) (v := u)] at hvb
    by_cases huv_eq : u = v
    · subst huv_eq
      exact hb ((mem_desc_iff_dist hT r c b).mpr (by omega))
    · have hc_vb : c ∈ (uniquePath hT v b).support :=
        (dist_add_iff_mem_support hT v c b).mp hvcb
      have hu_vb : u ∈ (uniquePath hT v b).support :=
        (dist_add_iff_mem_support hT v u b).mp (by
          rw [SimpleGraph.dist_comm (u := v) (v := u)]; exact hvb.symm)
      have hvu_pos : 1 ≤ T.dist v u := by
        have h0 : T.dist v u ≠ 0 := fun h => huv_eq ((tree_dist_eq_zero_iff hT v u).mp h).symm
        omega
      have hvc_cu : T.dist v c + T.dist c u = T.dist v u :=
        (path_subpath_dist hT (uniquePath hT v b) (uniquePath_isPath hT v b) hc_vb hu_vb).1
          (by omega)
      rw [SimpleGraph.dist_comm (u := v) (v := u)] at hvc_cu
      rw [SimpleGraph.dist_comm (u := c) (v := u)] at hvc_cu
      omega
  constructor
  · refine ⟨⟨v, Finset.mem_insert_self v C⟩, ?_⟩
    intro a ha b hb x hx
    have hwalk_sub : ∀ {y : V}, y ∈ insert v C →
        ∀ z ∈ (uniquePath hT v y).support, z ∈ insert v C := by
      intro y hy z hz
      rw [Finset.mem_insert] at hy ⊢
      rcases hy with rfl | hyC
      · have hnil : uniquePath hT y y = SimpleGraph.Walk.nil :=
          (uniquePath_eq hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
        rw [hnil] at hz
        simp at hz
        exact Or.inl hz
      · rw [Finset.mem_biUnion] at hyC
        rcases hyC with ⟨c, hcF, hyc⟩
        rcases hpath_in_child c (hF hcF) y hyc z hz with rfl | hzc
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_biUnion.mpr ⟨c, hcF, hzc⟩)
    let w := (uniquePath hT v a).reverse.append (uniquePath hT v b)
    have heq := uniquePath_eq hT w.bypass w.bypass_isPath
    rw [← heq] at hx
    have hx' := w.support_bypass_subset_support hx
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx'
    rcases hx' with h1 | h2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      exact hwalk_sub ha x h1
    · exact hwalk_sub hb x (List.mem_of_mem_tail h2)
  · refine ⟨⟨v, Finset.mem_insert_self v _⟩, ?_⟩
    intro a ha b hb x hx
    have hwalk_sub : ∀ {y : V}, y ∈ insert v (Finset.univ \ C) →
        ∀ z ∈ (uniquePath hT v y).support, z ∈ insert v (Finset.univ \ C) := by
      intro y hy z hz
      rw [Finset.mem_insert] at hy ⊢
      rcases hy with rfl | hyC
      · have hnil : uniquePath hT y y = SimpleGraph.Walk.nil :=
          (uniquePath_eq hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
        rw [hnil] at hz
        simp at hz
        exact Or.inl hz
      · right
        rw [Finset.mem_sdiff] at hyC ⊢
        refine ⟨Finset.mem_univ z, ?_⟩
        intro hzC
        rw [Finset.mem_biUnion] at hzC
        rcases hzC with ⟨c, hcF, hzc⟩
        have hy_not_c : y ∉ desc hT r c := fun h => hyC.2 (Finset.mem_biUnion.mpr ⟨c, hcF, h⟩)
        exact hpath_outside c (hF hcF) y hy_not_c z hz hzc
    let w := (uniquePath hT v a).reverse.append (uniquePath hT v b)
    have heq := uniquePath_eq hT w.bypass w.bypass_isPath
    rw [← heq] at hx
    have hx' := w.support_bypass_subset_support hx
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx'
    rcases hx' with h1 | h2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      exact hwalk_sub ha x h1
    · exact hwalk_sub hb x (List.mem_of_mem_tail h2)

/-- A tree `T` is `ℓ`-minimal if `|T| ≥ ℓ` and `T` splits into two subtrees of size `≤ ℓ`
meeting at a single vertex. -/
private def IsMinimalTree {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (ℓ : ℕ) : Prop :=
  ℓ ≤ treeSize V ∧
  ∃ A B : Finset V, IsSubtree hT A ∧ IsSubtree hT B ∧
    A ∪ B = Finset.univ ∧ (A ∩ B).card = 1 ∧ A.card - 1 ≤ ℓ ∧ B.card - 1 ≤ ℓ

private lemma isMinimalTree_le_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {ℓ : ℕ} (hm : IsMinimalTree hT ℓ) :
    treeSize V ≤ 2 * ℓ := by
  rcases hm with ⟨_, A, B, hA, hB, hAB, hinter, hAle, hBle⟩
  have h1 := Finset.card_union_add_card_inter A B
  rw [hAB, Finset.card_univ, hinter] at h1
  have hApos : 1 ≤ A.card := hA.1.card_pos
  have hBpos : 1 ≤ B.card := hB.1.card_pos
  unfold treeSize
  omega

private lemma card_subtype_of_subset {V : Type*} [DecidableEq V] {A S : Finset V} (h : A ⊆ S) :
    (A.subtype (· ∈ S)).card = A.card := by
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx; exact (Finset.mem_subtype.mp hx)
  · intro x _ y _ hxy; exact Subtype.ext hxy
  · intro a ha; exact ⟨⟨a, h ha⟩, Finset.mem_subtype.mpr ha, rfl⟩

private lemma isSubtree_induce_transfer {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {S A : Finset V} (hS : IsSubtree hT S)
    (hA : IsSubtree hT A) (hAS : A ⊆ S) :
    IsSubtree (isSubtree_induce_isTree hT hS) (A.subtype (· ∈ S)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := hA.1
    exact ⟨⟨a, hAS ha⟩, by simp [ha]⟩
  · intro u hu v hv x hx
    simp only [Finset.mem_subtype] at hu hv ⊢
    let f := (SimpleGraph.Embedding.induce (G := T) (S : Set V)).toHom
    have hmap : ((uniquePath (isSubtree_induce_isTree hT hS) u v).map f).IsPath :=
      (uniquePath_isPath _ u v).map (SimpleGraph.Embedding.induce (G := T) (S : Set V)).injective
    have heq := uniquePath_eq hT ((uniquePath (isSubtree_induce_isTree hT hS) u v).map f) hmap
    have hsup : (uniquePath hT u.1 v.1).support =
        (uniquePath (isSubtree_induce_isTree hT hS) u v).support.map Subtype.val := by
      have h1 : (uniquePath hT u.1 v.1).support =
          ((uniquePath (isSubtree_induce_isTree hT hS) u v).map f).support :=
        (congrArg SimpleGraph.Walk.support heq).symm
      rw [h1, SimpleGraph.Walk.support_map]
      rfl
    have hx_map : x.1 ∈ (uniquePath hT u.1 v.1).support := by
      rw [hsup]
      exact List.mem_map_of_mem hx
    exact hA.2 u.1 hu v.1 hv x.1 hx_map

private lemma exists_minimal_split {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) (hbig : ℓ ≤ treeSize V) :
    ∃ (S₀ S₁ : Finset V) (_hS₀ : IsSubtree hT S₀) (hS₁ : IsSubtree hT S₁),
      S₀ ∪ S₁ = Finset.univ ∧ (S₀ ∩ S₁).card = 1 ∧
      (S₀.card - 1) + (S₁.card - 1) = treeSize V ∧
      IsMinimalTree (isSubtree_induce_isTree hT hS₁) ℓ := by
  have : Nonempty V := hT.1.nonempty
  let r : V := Classical.arbitrary V
  let cand : Finset V := Finset.univ.filter fun v => ℓ ≤ (desc hT r v).card - 1
  have hr_cand : r ∈ cand := by
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, desc_root, Finset.card_univ]
    exact hbig
  obtain ⟨v, hv_cand, hv_max⟩ := cand.exists_max_image (fun v => T.dist r v) ⟨r, hr_cand⟩
  have hv_big : ℓ ≤ (desc hT r v).card - 1 := (Finset.mem_filter.mp hv_cand).2
  have hchild_small : ∀ c ∈ children hT r v, (desc hT r c).card ≤ ℓ := by
    intro c hc
    by_contra hgt
    push Not at hgt
    have hc_cand : c ∈ cand := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hle := hv_max c hc_cand
    have hrc := (child_dist_eq hT hc).2.1
    omega
  have hall_ge : ℓ ≤ ((children hT r v).biUnion (desc hT r)).card := by
    have hdeq := desc_eq_insert_biUnion_children hT r v
    have hv_not : v ∉ (children hT r v).biUnion (desc hT r) := by
      simp only [Finset.mem_biUnion, not_exists, not_and]
      intro c hc
      exact (desc_child_subset hT hc).2
    have hcard : (desc hT r v).card = ((children hT r v).biUnion (desc hT r)).card + 1 := by
      rw [hdeq, Finset.card_insert_of_notMem hv_not]
    omega
  let goodF := (children hT r v).powerset.filter fun F => ℓ ≤ (F.biUnion (desc hT r)).card
  have hgoodF_ne : goodF.Nonempty := by
    refine ⟨children hT r v, ?_⟩
    simp [goodF, hall_ge]
  obtain ⟨F, hF_mem, hF_min⟩ := goodF.exists_min_image Finset.card hgoodF_ne
  have hF_sub : F ⊆ children hT r v := Finset.mem_powerset.mp (Finset.mem_filter.mp hF_mem).1
  have hF_ge : ℓ ≤ (F.biUnion (desc hT r)).card := (Finset.mem_filter.mp hF_mem).2
  have hF_ne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hF_ge
    omega
  obtain ⟨c₀, hc₀F⟩ := hF_ne
  let F' := F.erase c₀
  have hF'_lt : (F'.biUnion (desc hT r)).card < ℓ := by
    by_contra hge
    push Not at hge
    have hF'_good : F' ∈ goodF := by
      simp only [goodF, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(Finset.erase_subset c₀ F).trans hF_sub, hge⟩
    have := hF_min F' hF'_good
    have hcard : F'.card < F.card := Finset.card_erase_lt_of_mem hc₀F
    omega
  let C := F.biUnion (desc hT r)
  let S₁ := insert v C
  let S₀ := insert v (Finset.univ \ C)
  have ⟨hS₁, hS₀⟩ := isSubtree_of_children_subset hT r v hF_sub
  have hvC : v ∉ C := by
    simp only [C, Finset.mem_biUnion, not_exists, not_and]
    intro c hc
    exact (desc_child_subset hT (hF_sub hc)).2
  have hU : S₀ ∪ S₁ = Finset.univ := by
    ext x
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    tauto
  have hI : S₀ ∩ S₁ = {v} := by
    ext x
    simp only [S₀, S₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    tauto
  have hIcard : (S₀ ∩ S₁).card = 1 := by rw [hI, Finset.card_singleton]
  have hsum : (S₀.card - 1) + (S₁.card - 1) = treeSize V := by
    have h1 := Finset.card_union_add_card_inter S₀ S₁
    rw [hU, Finset.card_univ, hIcard] at h1
    have h0pos : 1 ≤ S₀.card := hS₀.1.card_pos
    have h1pos : 1 ≤ S₁.card := hS₁.1.card_pos
    unfold treeSize
    omega
  let A₀ := insert v (F'.biUnion (desc hT r))
  let B₀ := insert v (({c₀} : Finset V).biUnion (desc hT r))
  have hA₀_sub : A₀ ⊆ S₁ := by
    intro x hx
    simp only [A₀, S₁, C, Finset.mem_insert, Finset.mem_biUnion] at hx ⊢
    rcases hx with rfl | ⟨c, hc, hxc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c, Finset.mem_of_mem_erase hc, hxc⟩
  have hB₀_sub : B₀ ⊆ S₁ := by
    intro x hx
    simp only [B₀, S₁, C, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | ⟨c, rfl, hxc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c, hc₀F, hxc⟩
  have hA₀_tree : IsSubtree hT A₀ :=
    (isSubtree_of_children_subset hT r v ((Finset.erase_subset c₀ F).trans hF_sub)).1
  have hB₀_tree : IsSubtree hT B₀ :=
    (isSubtree_of_children_subset hT r v (Finset.singleton_subset_iff.mpr (hF_sub hc₀F))).1
  refine ⟨S₀, S₁, hS₀, hS₁, hU, hIcard, hsum, ?_⟩
  refine ⟨?_, A₀.subtype (· ∈ S₁), B₀.subtype (· ∈ S₁),
    isSubtree_induce_transfer hT hS₁ hA₀_tree hA₀_sub,
    isSubtree_induce_transfer hT hS₁ hB₀_tree hB₀_sub, ?_, ?_, ?_, ?_⟩
  · unfold treeSize
    have hcard : Fintype.card (S₁ : Set V) = S₁.card := Fintype.card_coe S₁
    rw [hcard]
    have hS1c : S₁.card = C.card + 1 := Finset.card_insert_of_notMem hvC
    dsimp only [C] at hS1c
    omega
  · ext ⟨x, hx⟩
    simp only [Finset.mem_union, Finset.mem_subtype, Finset.mem_univ, iff_true]
    have hx' : x = v ∨ ∃ c ∈ F, x ∈ desc hT r c := by
      have : x ∈ insert v (F.biUnion (desc hT r)) := hx
      simpa only [Finset.mem_insert, Finset.mem_biUnion] using this
    rcases hx' with rfl | ⟨c, hcF, hxc⟩
    · exact Or.inl (Finset.mem_insert_self _ _)
    · by_cases hcc : c = c₀
      · subst hcc
        exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, by simp, hxc⟩))
      · exact Or.inl (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨c, Finset.mem_erase.mpr ⟨hcc, hcF⟩, hxc⟩))
  · have hAB_eq : (A₀.subtype (· ∈ S₁)) ∩ (B₀.subtype (· ∈ S₁)) =
        {⟨v, Finset.mem_insert_self v C⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_inter, Finset.mem_subtype, Finset.mem_singleton, Subtype.mk.injEq]
      constructor
      · rintro ⟨hxA, hxB⟩
        simp only [A₀, B₀, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton] at hxA hxB
        rcases hxA with rfl | ⟨c₁, hc₁, hxc₁⟩
        · rfl
        · rcases hxB with rfl | ⟨c₂, rfl, hxc₂⟩
          · rfl
          · exfalso
            have hne : c₁ ≠ c₂ := (Finset.mem_erase.mp hc₁).1
            have hdisj := desc_children_disjoint hT
              (hF_sub (Finset.mem_of_mem_erase hc₁)) (hF_sub hc₀F) hne
            exact Finset.disjoint_left.mp hdisj hxc₁ hxc₂
      · rintro rfl
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    rw [hAB_eq, Finset.card_singleton]
  · rw [card_subtype_of_subset hA₀_sub]
    have hv_not : v ∉ F'.biUnion (desc hT r) := by
      intro hv'
      exact hvC (by
        simp only [C, Finset.mem_biUnion] at hv' ⊢
        rcases hv' with ⟨c, hc, hvc⟩
        exact ⟨c, Finset.mem_of_mem_erase hc, hvc⟩)
    rw [Finset.card_insert_of_notMem hv_not]
    omega
  · rw [card_subtype_of_subset hB₀_sub]
    have hBeq : B₀ = insert v (desc hT r c₀) := by simp [B₀]
    rw [hBeq, Finset.card_insert_of_notMem (desc_child_subset hT (hF_sub hc₀F)).2]
    have := hchild_small c₀ (hF_sub hc₀F)
    omega

/-- Full `ℓ`-minimal decomposition of a tree: a remainder `S₀` with `|S₀| < ℓ` plus a list `L`
of `ℓ`-minimal subtrees whose edge counts sum to `|T|`. -/
private lemma exists_minimal_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (S₀ : Finset V) (L : List (Finset V)),
      IsSubtree hT S₀ ∧ S₀.card - 1 < ℓ ∧
      (∀ S ∈ L, ∃ hS : IsSubtree hT S, IsMinimalTree (isSubtree_induce_isTree hT hS) ℓ) ∧
      (∀ v : V, v ∈ S₀ ∨ ∃ S ∈ L, v ∈ S) ∧
      (S₀.card - 1) + (L.map fun S => S.card - 1).sum = treeSize V := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type _) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (hG : G.IsTree), Fintype.card W ≤ n →
      ∃ (S₀ : Finset W) (L : List (Finset W)),
        IsSubtree hG S₀ ∧ S₀.card - 1 < ℓ ∧
        (∀ S ∈ L, ∃ hS : IsSubtree hG S, IsMinimalTree (isSubtree_induce_isTree hG hS) ℓ) ∧
        (∀ v : W, v ∈ S₀ ∨ ∃ S ∈ L, v ∈ S) ∧
        (S₀.card - 1) + (L.map fun S => S.card - 1).sum = treeSize W from
    h (Fintype.card V) V T hT le_rfl
  intro n
  induction n with
  | zero =>
    intro W _ _ G hG hle
    exfalso
    have := Fintype.card_pos_iff.mpr hG.1.nonempty
    omega
  | succ m ih =>
    intro W _ _ G hG hle
    by_cases hsmall : treeSize W < ℓ
    · refine ⟨Finset.univ, [], ⟨Finset.univ_nonempty_iff.mpr hG.1.nonempty,
        fun _ _ _ _ _ _ => Finset.mem_univ _⟩, by simpa [treeSize] using hsmall,
        by simp, fun v => Or.inl (Finset.mem_univ v), by simp [treeSize]⟩
    · push Not at hsmall
      obtain ⟨S₀, S₁, hS₀, hS₁, hU, _, hsum, hmin₁⟩ := exists_minimal_split hG hℓ hsmall
      have hS₁_ge : ℓ ≤ S₁.card - 1 := by
        have h1 := hmin₁.1
        unfold treeSize at h1
        have hcard : Fintype.card (S₁ : Set W) = S₁.card := Fintype.card_coe S₁
        rw [hcard] at h1
        exact h1
      have hS₀_lt : Fintype.card S₀ ≤ m := by
        rw [Fintype.card_coe]
        have hpos : 1 ≤ S₀.card := hS₀.1.card_pos
        unfold treeSize at hsum
        omega
      let G₀ := G.induce (S₀ : Set W)
      have hG₀ : G₀.IsTree := isSubtree_induce_isTree hG hS₀
      obtain ⟨R₀, L₀, hR₀, hR₀_lt, hL₀_min, hcov₀, hsum₀⟩ := ih S₀ G₀ hG₀ hS₀_lt
      let lift : Finset S₀ → Finset W := fun A => A.map ⟨Subtype.val, Subtype.val_injective⟩
      have hlift_sub : ∀ A : Finset S₀, IsSubtree hG₀ A → IsSubtree hG (lift A) := by
        intro A hA
        refine ⟨?_, ?_⟩
        · obtain ⟨a, ha⟩ := hA.1
          exact ⟨a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
        · intro u hu v hv x hx
          rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
          rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
          let f := (SimpleGraph.Embedding.induce (G := G) (S₀ : Set W)).toHom
          have hmap : ((uniquePath hG₀ u' v').map f).IsPath :=
            (uniquePath_isPath hG₀ u' v').map
              (SimpleGraph.Embedding.induce (G := G) (S₀ : Set W)).injective
          have heq := uniquePath_eq hG ((uniquePath hG₀ u' v').map f) hmap
          have hsup : (uniquePath hG u'.1 v'.1).support =
              (uniquePath hG₀ u' v').support.map Subtype.val := by
            have h1 : (uniquePath hG u'.1 v'.1).support =
                ((uniquePath hG₀ u' v').map f).support :=
              (congrArg SimpleGraph.Walk.support heq).symm
            rw [h1, SimpleGraph.Walk.support_map]
            rfl
          change x ∈ (uniquePath hG u'.1 v'.1).support at hx
          rw [hsup, List.mem_map] at hx
          rcases hx with ⟨z, hz, rfl⟩
          exact Finset.mem_map.mpr ⟨z, hA.2 u' hu' v' hv' z hz, rfl⟩
      have hlift_min : ∀ (A : Finset S₀) (hA : IsSubtree hG₀ A),
          IsMinimalTree (isSubtree_induce_isTree hG₀ hA) ℓ →
          IsMinimalTree (isSubtree_induce_isTree hG (hlift_sub A hA)) ℓ := by
        intro A hA ⟨hsize, X, Y, hX, hY, hXY, hinter, hXle, hYle⟩
        let e : A ≃ lift A :=
          { toFun := fun a => ⟨a.1.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
            invFun := fun b =>
              let h := Finset.mem_map.mp b.2
              ⟨h.choose, h.choose_spec.1⟩
            left_inv := by
              intro ⟨⟨a, haS⟩, haA⟩
              ext
              dsimp only
              exact (Finset.mem_map.mp (Finset.mem_map.mpr ⟨⟨a, haS⟩, haA, rfl⟩ :
                a ∈ lift A)).choose_spec.2
            right_inv := by
              intro ⟨b, hb⟩
              ext
              exact (Finset.mem_map.mp hb).choose_spec.2 }
        let hlift_iso : (G₀.induce (A : Set S₀)) ≃g (G.induce (lift A : Set W)) :=
          { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
        have htr : ∀ Z : Finset A, IsSubtree (isSubtree_induce_isTree hG₀ hA) Z →
            IsSubtree (isSubtree_induce_isTree hG (hlift_sub A hA))
              (Z.map ⟨e, e.injective⟩) := by
          intro Z hZ
          refine ⟨?_, ?_⟩
          · obtain ⟨z, hz⟩ := hZ.1
            exact ⟨e z, Finset.mem_map.mpr ⟨z, hz, rfl⟩⟩
          · intro u hu v hv x hx
            rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
            rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
            have hmp : ((uniquePath (isSubtree_induce_isTree hG₀ hA) u' v').map
                hlift_iso.toHom).IsPath :=
              (uniquePath_isPath _ u' v').map hlift_iso.injective
            have heq := uniquePath_eq (isSubtree_induce_isTree hG (hlift_sub A hA))
              ((uniquePath (isSubtree_induce_isTree hG₀ hA) u' v').map hlift_iso.toHom) hmp
            have hsup : (uniquePath (isSubtree_induce_isTree hG (hlift_sub A hA))
                (e u') (e v')).support =
                (uniquePath (isSubtree_induce_isTree hG₀ hA) u' v').support.map e := by
              have h1 : (uniquePath (isSubtree_induce_isTree hG (hlift_sub A hA))
                  (hlift_iso.toHom u') (hlift_iso.toHom v')).support =
                  ((uniquePath (isSubtree_induce_isTree hG₀ hA) u' v').map hlift_iso.toHom).support :=
                (congrArg SimpleGraph.Walk.support heq).symm
              rw [SimpleGraph.Walk.support_map] at h1
              exact h1
            change x ∈ (uniquePath (isSubtree_induce_isTree hG (hlift_sub A hA))
              (e u') (e v')).support at hx
            rw [hsup, List.mem_map] at hx
            rcases hx with ⟨z, hz, rfl⟩
            exact Finset.mem_map.mpr ⟨z, hZ.2 u' hu' v' hv' z hz, rfl⟩
        refine ⟨?_, X.map ⟨e, e.injective⟩, Y.map ⟨e, e.injective⟩, htr X hX, htr Y hY,
          ?_, ?_, ?_, ?_⟩
        · unfold treeSize at hsize ⊢
          have hc1 : Fintype.card (A : Set S₀) = A.card := Fintype.card_coe A
          have hc2 : Fintype.card (lift A : Set W) = (lift A).card := Fintype.card_coe (lift A)
          rw [hc1] at hsize
          rw [hc2, Finset.card_map]
          exact hsize
        · ext z
          simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
            Finset.mem_univ, iff_true]
          have hmem : e.symm z ∈ X ∪ Y := by rw [hXY]; exact Finset.mem_univ _
          rw [Finset.mem_union] at hmem
          rcases hmem with h | h
          · exact Or.inl ⟨e.symm z, h, e.apply_symm_apply z⟩
          · exact Or.inr ⟨e.symm z, h, e.apply_symm_apply z⟩
        · rw [← Finset.map_inter, Finset.card_map, hinter]
        · simpa [Finset.card_map] using hXle
        · simpa [Finset.card_map] using hYle
      refine ⟨lift R₀, S₁ :: L₀.map lift, hlift_sub R₀ hR₀, ?_, ?_, ?_, ?_⟩
      · simpa [lift, Finset.card_map] using hR₀_lt
      · intro S hS
        rw [List.mem_cons] at hS
        rcases hS with rfl | hS'
        · exact ⟨hS₁, hmin₁⟩
        · rw [List.mem_map] at hS'
          rcases hS' with ⟨A, hA, rfl⟩
          obtain ⟨hA_tree, hA_min⟩ := hL₀_min A hA
          exact ⟨hlift_sub A hA_tree, hlift_min A hA_tree hA_min⟩
      · intro v
        have hvU : v ∈ S₀ ∪ S₁ := by rw [hU]; exact Finset.mem_univ v
        rw [Finset.mem_union] at hvU
        rcases hvU with hv₀ | hv₁
        · rcases hcov₀ ⟨v, hv₀⟩ with hR | ⟨A, hA, hvA⟩
          · exact Or.inl (Finset.mem_map.mpr ⟨⟨v, hv₀⟩, hR, rfl⟩)
          · exact Or.inr ⟨lift A, List.mem_cons_of_mem _ (List.mem_map_of_mem hA),
              Finset.mem_map.mpr ⟨⟨v, hv₀⟩, hvA, rfl⟩⟩
        · exact Or.inr ⟨S₁, List.mem_cons_self .., hv₁⟩
      · have hmap_eq : ((L₀.map lift).map fun S => S.card - 1) =
            (L₀.map fun A => A.card - 1) := by
          rw [List.map_map]
          congr 1
          funext A
          simp [lift, Finset.card_map]
        rw [List.map_cons, List.sum_cons, hmap_eq]
        have hR₀_card : (lift R₀).card = R₀.card := Finset.card_map _
        have hS₀_sz : treeSize S₀ = S₀.card - 1 := by unfold treeSize; rw [Fintype.card_coe]
        rw [hR₀_card]
        omega

end TreeGeometry

section CoverLemmas

/-- A list of real radii `rs` covers a graph `T` with `+1` discrete rounding slack. -/
private def RealCovers {V : Type*} (T : SimpleGraph V) (rs : List ℝ) : Prop :=
  ∃ cs : Fin rs.length → V, ∀ v : V, ∃ i, (T.dist (cs i) v : ℝ) ≤ rs[i] + 1

private lemma RealCovers.mono {V : Type*} {T : SimpleGraph V} {rs rs' : List ℝ}
    (hlen : rs.length = rs'.length) (hle : ∀ i : Fin rs.length, rs[i] ≤ rs'[i.cast hlen])
    (hc : RealCovers T rs) : RealCovers T rs' := by
  rcases hc with ⟨cs, hcs⟩
  refine ⟨fun i => cs (i.cast hlen.symm), fun v => ?_⟩
  obtain ⟨i, hi⟩ := hcs v
  refine ⟨i.cast hlen, ?_⟩
  have h1 := hle i
  dsimp only
  have hcast : (i.cast hlen).cast hlen.symm = i := by ext; rfl
  rw [hcast]
  linarith

/-- Lemma 3.1 (diameter 1-ball cover): any tree `T` is covered by one ball of radius `|T|/2`
(with `+1` rounding slack). -/
private lemma lemma_3_1 {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    RealCovers T [(treeSize V : ℝ) / 2] := by
  have : Nonempty V := hT.1.nonempty
  obtain ⟨⟨v₀, vD⟩, -, hmax⟩ :=
    (Finset.univ : Finset (V × V)).exists_max_image (fun p => T.dist p.1 p.2)
      ⟨(Classical.arbitrary V, Classical.arbitrary V), Finset.mem_univ _⟩
  let P := uniquePath hT v₀ vD
  have hP : P.IsPath := uniquePath_isPath hT v₀ vD
  have hD : P.length = T.dist v₀ vD := (tree_dist_eq_length hT v₀ vD).symm
  have hD_le : P.length ≤ treeSize V := by
    have := hP.length_lt
    unfold treeSize
    omega
  let k := P.length / 2
  have hk_le : k ≤ P.length := Nat.div_le_self _ _
  let c := P.getVert k
  have ⟨hc_mem, hc_dist⟩ := path_getVert_dist hT P hP hk_le
  refine ⟨fun _ => c, fun w => ⟨⟨0, by simp⟩, ?_⟩⟩
  obtain ⟨u, hu_P, hu_dist, -⟩ := tree_path_projection hT P hP w
  have hu_sum := path_dist_on_support hT P hP hu_P
  have hc_sum := path_dist_on_support hT P hP hc_mem
  have h_w_v0 : T.dist v₀ w ≤ P.length := by
    rw [hD]; exact hmax (v₀, w) (Finset.mem_univ _)
  have h_w_vD : T.dist vD w ≤ P.length := by
    rw [hD]; exact hmax (vD, w) (Finset.mem_univ _)
  have hd_v0 : T.dist v₀ w = T.dist v₀ u + T.dist u w := hu_dist v₀ (by simp)
  have hd_vD : T.dist vD w = T.dist vD u + T.dist u w := hu_dist vD (by simp)
  rw [SimpleGraph.dist_comm (u := vD) (v := u)] at hd_vD
  have hd_cw : T.dist c w = T.dist c u + T.dist u w := hu_dist c hc_mem
  have hcu := path_subpath_dist hT P hP hc_mem hu_P
  have hbound : T.dist c w ≤ P.length - k := by
    rcases le_total (T.dist v₀ u) (T.dist v₀ c) with hle | hle
    · have h1 := hcu.2 hle
      rw [SimpleGraph.dist_comm (u := u) (v := P.getVert k)] at h1
      dsimp only [c] at hd_cw hle ⊢
      omega
    · have h1 := hcu.1 hle
      dsimp only [c] at hd_cw hle ⊢
      omega
  have hreal : (T.dist c w : ℝ) ≤ (treeSize V : ℝ) / 2 + 1 := by
    have hnat : 2 * T.dist c w ≤ treeSize V + 1 := by omega
    have hnatR : (2 * T.dist c w : ℝ) ≤ (treeSize V + 1 : ℝ) := by exact_mod_cast hnat
    linarith
  simpa using hreal

/-- Lemma 3.2 (discrete greedy cover): if `|T| ≤ rs.sum` and `rs ≠ []`, then `T` can be covered
by exact discrete balls of radii `rs`. -/
private lemma lemma_3_2_nat {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (rs : List ℕ) (hne : rs ≠ [])
    (hsum : treeSize V ≤ rs.sum) :
    ∃ cs : Fin rs.length → V, ∀ v : V, ∃ i, T.dist (cs i) v ≤ rs[i] := by
  classical
  suffices h : ∀ (l : List ℕ), l ≠ [] → ∀ (W : Type _) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) (hG : G.IsTree), treeSize W ≤ l.sum →
      ∃ cs : Fin l.length → W, ∀ v : W, ∃ i, G.dist (cs i) v ≤ l[i] from
    h rs hne V T hT hsum
  intro l
  induction l with
  | nil =>
    intro hne'; exact False.elim (hne' rfl)
  | cons r₁ rs' ih =>
    intro _ W _ _ G hG hsz
    have : Nonempty W := hG.1.nonempty
    cases rs' with
    | nil =>
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsz
      refine ⟨fun _ => Classical.arbitrary W, fun v => ⟨⟨0, by simp⟩, ?_⟩⟩
      change G.dist (Classical.arbitrary W) v ≤ r₁
      rw [tree_dist_eq_length hG]
      have := (uniquePath_isPath hG (Classical.arbitrary W) v).length_lt
      unfold treeSize at hsz
      omega
    | cons r₂ rs'' =>
      by_cases hle1 : treeSize W ≤ r₁
      · refine ⟨fun _ => Classical.arbitrary W, fun v => ⟨⟨0, by simp⟩, ?_⟩⟩
        change G.dist (Classical.arbitrary W) v ≤ r₁
        rw [tree_dist_eq_length hG]
        have := (uniquePath_isPath hG (Classical.arbitrary W) v).length_lt
        unfold treeSize at hle1
        omega
      · push Not at hle1
        by_cases hr1 : r₁ = 0
        · subst hr1
          simp only [List.sum_cons, zero_add] at hsz
          obtain ⟨cs', hcs'⟩ := ih (List.cons_ne_nil r₂ rs'') W G hG hsz
          refine ⟨fun i => if h0 : i.1 = 0 then Classical.arbitrary W
            else cs' ⟨i.1 - 1, by have := i.2; simp at this ⊢; omega⟩, fun v => ?_⟩
          obtain ⟨j, hj⟩ := hcs' v
          refine ⟨⟨j.1 + 1, by have := j.2; simp at this ⊢; omega⟩, ?_⟩
          simpa using hj
        · let r : W := Classical.arbitrary W
          let cand : Finset W := Finset.univ.filter fun v => r₁ ≤ (desc hG r v).card - 1
          have hr_cand : r ∈ cand := by
            simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, desc_root,
              Finset.card_univ]
            unfold treeSize at hle1
            omega
          obtain ⟨v, hv_cand, hv_max⟩ :=
            cand.exists_max_image (fun v => G.dist r v) ⟨r, hr_cand⟩
          have hv_big : r₁ ≤ (desc hG r v).card - 1 := (Finset.mem_filter.mp hv_cand).2
          have hchild_small : ∀ c ∈ children hG r v, (desc hG r c).card ≤ r₁ := by
            intro c hc
            by_contra hgt
            push Not at hgt
            have hc_cand : c ∈ cand := by
              simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            have hle := hv_max c hc_cand
            have hrc := (child_dist_eq hG hc).2.1
            omega
          have hball_v : ∀ w ∈ desc hG r v, G.dist v w ≤ r₁ := by
            intro w hw
            by_cases hwv : w = v
            · subst hwv; simp
            · obtain ⟨c, hc, hwc⟩ := mem_desc_child_of_ne hG hw hwv
              have hsub_cw : (uniquePath hG c w).support.toFinset ⊆ desc hG r c := by
                intro x hx
                have hx' := List.mem_toFinset.mp hx
                have hcx := (dist_add_iff_mem_support hG c x w).mpr hx'
                have hrcw := (mem_desc_iff_dist hG r c w).mp hwc
                have htri1 := tree_dist_triangle hG r c x
                have htri2 := tree_dist_triangle hG r x w
                exact (mem_desc_iff_dist hG r c x).mpr (by omega)
              have hcw_le : G.dist c w + 1 ≤ (desc hG r c).card := by
                have hcard := Finset.card_le_card hsub_cw
                have hnodup := (uniquePath_isPath hG c w).support_nodup
                rw [List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_support,
                    ← tree_dist_eq_length hG c w] at hcard
                exact hcard
              have htri := tree_dist_triangle hG v c w
              have hvc1 := (child_dist_eq hG hc).2.2
              have hcsz := hchild_small c hc
              omega
          let C := (children hG r v).biUnion (desc hG r)
          let S₀ := insert v (Finset.univ \ C)
          have hS₀ : IsSubtree hG S₀ :=
            (isSubtree_of_children_subset hG r v (Finset.Subset.refl _)).2
          have hvC : v ∉ C := by
            simp only [C, Finset.mem_biUnion, not_exists, not_and]
            intro c hc
            exact (desc_child_subset hG hc).2
          have hdesc_eq : desc hG r v = insert v C := desc_eq_insert_biUnion_children hG r v
          have hS₀_sz : treeSize S₀ ≤ (r₂ :: rs'').sum := by
            have hC_card : C.card = (desc hG r v).card - 1 := by
              rw [hdesc_eq, Finset.card_insert_of_notMem hvC]
              omega
            have hS₀_card : S₀.card = Fintype.card W - C.card := by
              dsimp only [S₀]
              have hv_in : v ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩
              rw [Finset.insert_eq_of_mem hv_in, Finset.card_sdiff, Finset.inter_univ,
                  Finset.card_univ]
            have hC_lt : C.card < Fintype.card W := by
              have : (insert v C).card ≤ Fintype.card W := Finset.card_le_univ _
              rw [Finset.card_insert_of_notMem hvC] at this
              omega
            unfold treeSize at hsz ⊢
            rw [Fintype.card_coe, hS₀_card]
            have hsz' : Fintype.card W - 1 ≤ r₁ + (r₂ :: rs'').sum := by
              simpa [List.sum_cons] using hsz
            omega
          let G₀ := G.induce (S₀ : Set W)
          have hG₀ : G₀.IsTree := isSubtree_induce_isTree hG hS₀
          obtain ⟨cs', hcs'⟩ := ih (List.cons_ne_nil r₂ rs'') S₀ G₀ hG₀ hS₀_sz
          refine ⟨fun i => if h0 : i.1 = 0 then v
            else (cs' ⟨i.1 - 1, by have := i.2; simp at this ⊢; omega⟩).1, fun w => ?_⟩
          by_cases hw : w ∈ desc hG r v
          · refine ⟨⟨0, by simp⟩, ?_⟩
            simpa using hball_v w hw
          · have hwS₀ : w ∈ S₀ := by
              have hwC : w ∉ C := fun h => hw (by rw [hdesc_eq]; exact Finset.mem_insert_of_mem h)
              exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwC⟩)
            obtain ⟨j, hj⟩ := hcs' ⟨w, hwS₀⟩
            refine ⟨⟨j.1 + 1, by have := j.2; simp at this ⊢; omega⟩, ?_⟩
            have hle := dist_le_induce_dist (T := G) (S := (S₀ : Set W))
              (cs' j) ⟨w, hwS₀⟩ (hG₀.1 _ _)
            simpa using le_trans hle hj

private lemma proj_unique {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} (p : T.Walk a b) {z u₁ u₂ : V}
    (hu₁ : u₁ ∈ p.support) (hu₂ : u₂ ∈ p.support)
    (h1 : ∀ x ∈ p.support, T.dist x z = T.dist x u₁ + T.dist u₁ z)
    (h2 : ∀ x ∈ p.support, T.dist x z = T.dist x u₂ + T.dist u₂ z) : u₁ = u₂ := by
  have e1 := h1 u₂ hu₂
  have e2 := h2 u₁ hu₁
  rw [SimpleGraph.dist_comm (u := u₂) (v := u₁)] at e1
  have h0 : T.dist u₁ u₂ = 0 := by omega
  exact (tree_dist_eq_zero_iff hT u₁ u₂).mp h0

private lemma lemma_3_3_aux {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {ℓ : ℕ} (hmin : IsMinimalTree hT ℓ)
    {v₀ vD : V} (hdiam : ∀ p : V × V, T.dist p.1 p.2 ≤ T.dist v₀ vD)
    {uStar wStar : V} (huStar : uStar ∈ (uniquePath hT v₀ vD).support)
    (huStar_dist : ∀ x ∈ (uniquePath hT v₀ vD).support,
      T.dist x wStar = T.dist x uStar + T.dist uStar wStar)
    (huStar_disj : ∀ z ∈ (uniquePath hT wStar uStar).support,
      z ∈ (uniquePath hT v₀ vD).support → z = uStar)
    (hwStar_max : ∀ w u : V, u ∈ (uniquePath hT v₀ vD).support →
      (∀ x ∈ (uniquePath hT v₀ vD).support, T.dist x w = T.dist x u + T.dist u w) →
      T.dist u w ≤ T.dist uStar wStar)
    (hd12 : T.dist uStar vD ≤ T.dist v₀ uStar) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ (ℓ : ℝ) / 2 - (treeSize V : ℝ) / 4 ∧ a ≤ (treeSize V : ℝ) / 12 ∧
      RealCovers T [(treeSize V : ℝ) / 2 - 2 * a] ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ (treeSize V : ℝ) / 4 - 3 * a →
        RealCovers T [(treeSize V : ℝ) / 4 - 3 * a - x, (treeSize V : ℝ) / 4 + a + x] := by
  let P := uniquePath hT v₀ vD
  have hP : P.IsPath := uniquePath_isPath hT v₀ vD
  let D : ℕ := P.length
  have hD : D = T.dist v₀ vD := (tree_dist_eq_length hT v₀ vD).symm
  let d₁ : ℕ := T.dist v₀ uStar
  let d₂ : ℕ := T.dist uStar vD
  let d₃ : ℕ := T.dist uStar wStar
  have hd12_sum : d₁ + d₂ = D := path_dist_on_support hT P hP huStar
  have hd3_le_d1 : d₃ ≤ d₁ := by
    have h1 := huStar_dist vD (by simp)
    rw [SimpleGraph.dist_comm (u := vD) (v := uStar)] at h1
    have h2 : T.dist vD wStar ≤ D := by rw [hD]; exact hdiam (vD, wStar)
    omega
  have hd3_le_d2 : d₃ ≤ d₂ := by
    have h1 := huStar_dist v₀ (by simp)
    have h2 : T.dist v₀ wStar ≤ D := by rw [hD]; exact hdiam (v₀, wStar)
    omega
  let P₃ := uniquePath hT uStar wStar
  have hP₃ : P₃.IsPath := uniquePath_isPath hT uStar wStar
  have hP₃_len : P₃.length = d₃ := (tree_dist_eq_length hT uStar wStar).symm
  have hP₃_rev : (uniquePath hT wStar uStar).reverse = P₃ :=
    uniquePath_eq hT _ (uniquePath_isPath hT wStar uStar).reverse
  have hP₃_disj : ∀ z ∈ P₃.support, z ∈ P.support → z = uStar := by
    intro z hz hzp
    rw [← hP₃_rev, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact huStar_disj z hz hzp
  let P_set : Finset V := P.support.toFinset
  let V₃ : Finset V := P₃.support.toFinset.erase uStar
  have hP_card : P_set.card = D + 1 := by
    rw [List.toFinset_card_of_nodup hP.support_nodup, SimpleGraph.Walk.length_support]
  have hV₃_card : V₃.card = d₃ := by
    have hu_in : uStar ∈ P₃.support.toFinset := List.mem_toFinset.mpr (by simp [P₃])
    rw [Finset.card_erase_of_mem hu_in, List.toFinset_card_of_nodup hP₃.support_nodup,
        SimpleGraph.Walk.length_support, hP₃_len]
    omega
  have hdisj_PV₃ : Disjoint P_set V₃ := by
    rw [Finset.disjoint_left]
    intro z hzP hz3
    rw [Finset.mem_erase] at hz3
    exact hz3.1 (hP₃_disj z (List.mem_toFinset.mp hz3.2) (List.mem_toFinset.mp hzP))
  have hd123_le : d₁ + d₂ + d₃ ≤ treeSize V := by
    have hle : (P_set ∪ V₃).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj_PV₃, hP_card, hV₃_card] at hle
    unfold treeSize
    omega
  let s' : ℕ := treeSize V - (d₁ + d₂ + d₃)
  have hL_eq : treeSize V = d₁ + d₂ + d₃ + s' := by omega
  have hd23_le_ell : d₂ + d₃ ≤ ℓ := by
    rcases hmin with ⟨_, A, B, hA, hB, hAB, hinter, hAle, hBle⟩
    obtain ⟨cut, hcut_eq⟩ := Finset.card_eq_one.mp hinter
    have hcutA : cut ∈ A :=
      (Finset.mem_inter.mp (by rw [hcut_eq]; exact Finset.mem_singleton_self cut)).1
    have hcutB : cut ∈ B :=
      (Finset.mem_inter.mp (by rw [hcut_eq]; exact Finset.mem_singleton_self cut)).2
    have hcross : ∀ x ∈ A, ∀ y ∈ B, cut ∈ (uniquePath hT x y).support := by
      intro x hx y hy
      have hcat_path : ((uniquePath hT x cut).append (uniquePath hT cut y)).IsPath := by
        apply tree_path_append_isPath _ _ (uniquePath_isPath hT x cut) (uniquePath_isPath hT cut y)
        intro z hz1 hz2
        have hzA : z ∈ A := hA.2 x hx cut hcutA z hz1
        have hzB : z ∈ B := hB.2 cut hcutB y hy z hz2
        have hzI : z ∈ A ∩ B := Finset.mem_inter.mpr ⟨hzA, hzB⟩
        rw [hcut_eq, Finset.mem_singleton] at hzI
        exact hzI
      have heq := uniquePath_eq hT _ hcat_path
      rw [← heq, SimpleGraph.Walk.support_append]
      simp
    let P₁ := P.takeUntil uStar huStar
    let P₂ := P.dropUntil uStar huStar
    have hP₁ : P₁.IsPath := hP.takeUntil huStar
    have hP₂ : P₂.IsPath := hP.dropUntil huStar
    have hP₁_len : P₁.length = d₁ := by
      dsimp only [d₁]; rw [tree_dist_eq_length hT v₀ uStar, ← uniquePath_eq hT P₁ hP₁]
    have hP₂_len : P₂.length = d₂ := by
      dsimp only [d₂]; rw [tree_dist_eq_length hT uStar vD, ← uniquePath_eq hT P₂ hP₂]
    let V₁ : Finset V := P₁.support.toFinset.erase uStar
    let V₂ : Finset V := P₂.support.toFinset.erase uStar
    have hV₁_card : V₁.card = d₁ := by
      have hu1 : uStar ∈ P₁.support.toFinset := List.mem_toFinset.mpr (by simp [P₁])
      rw [Finset.card_erase_of_mem hu1, List.toFinset_card_of_nodup hP₁.support_nodup,
          SimpleGraph.Walk.length_support, hP₁_len]
      omega
    have hV₂_card : V₂.card = d₂ := by
      have hu2 : uStar ∈ P₂.support.toFinset := List.mem_toFinset.mpr (by simp [P₂])
      rw [Finset.card_erase_of_mem hu2, List.toFinset_card_of_nodup hP₂.support_nodup,
          SimpleGraph.Walk.length_support, hP₂_len]
      omega
    have hdisj12 : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_erase] at hz1 hz2
      have h1 : z ∈ P₁.support := List.mem_toFinset.mp hz1.2
      have h2 : z ∈ P₂.support := List.mem_toFinset.mp hz2.2
      have hspec := SimpleGraph.Walk.take_spec P huStar
      have hnodup : P.support.Nodup := hP.support_nodup
      rw [← hspec, SimpleGraph.Walk.support_append] at hnodup
      have h2_tail : z ∈ P₂.support.tail := by
        cases hsup : P₂.support with
        | nil => exact False.elim (SimpleGraph.Walk.support_ne_nil P₂ hsup)
        | cons a t =>
          have ha : a = uStar := by
            have := SimpleGraph.Walk.head_support P₂
            simp [hsup] at this
            exact this
          rw [hsup, List.mem_cons] at h2
          rcases h2 with rfl | ht
          · exact False.elim (hz2.1 ha)
          · exact ht
      exact (List.nodup_append.mp hnodup).2.2 z h1 z h2_tail rfl
    have hdisj13 : Disjoint V₁ V₃ := by
      refine Disjoint.mono_left (fun z hz => ?_) hdisj_PV₃
      exact List.mem_toFinset.mpr
        (SimpleGraph.Walk.support_takeUntil_subset_support P huStar
          (List.mem_toFinset.mp (Finset.mem_of_mem_erase hz)))
    have hdisj23 : Disjoint V₂ V₃ := by
      refine Disjoint.mono_left (fun z hz => ?_) hdisj_PV₃
      exact List.mem_toFinset.mpr
        (SimpleGraph.Walk.support_dropUntil_subset_support P huStar
          (List.mem_toFinset.mp (Finset.mem_of_mem_erase hz)))
    have hbranch_no_cut :
        ∀ {e : V} (q : T.Walk uStar e) (hq : q.IsPath)
          (X Y : Finset V) (hXY : X ∪ Y = Finset.univ)
          (hcr : ∀ x ∈ X, ∀ y ∈ Y, cut ∈ (uniquePath hT x y).support)
          (huX : uStar ∈ X) (hcut_ne : cut ≠ uStar),
          cut ∉ q.support.toFinset.erase uStar →
          q.support.toFinset.erase uStar ⊆ X.erase uStar := by
      intro e q hq X Y hXY hcr huX hcut_ne hnot z hz
      rw [Finset.mem_erase] at hz ⊢
      refine ⟨hz.1, ?_⟩
      by_contra hzX
      have hzY : z ∈ Y := by
        have : z ∈ X ∪ Y := by rw [hXY]; exact Finset.mem_univ z
        exact (Finset.mem_union.mp this).resolve_left hzX
      have hcut_in := hcr uStar huX z hzY
      have hz_q : z ∈ q.support := List.mem_toFinset.mp hz.2
      have heq := uniquePath_eq hT (q.takeUntil z hz_q) (hq.takeUntil hz_q)
      rw [← heq] at hcut_in
      have hcut_q : cut ∈ q.support :=
        SimpleGraph.Walk.support_takeUntil_subset_support q hz_q hcut_in
      exact hnot (Finset.mem_erase.mpr ⟨hcut_ne, List.mem_toFinset.mpr hcut_q⟩)
    have hbranch_at_cut :
        ∀ {e : V} (q : T.Walk uStar e) (hq : q.IsPath), cut = uStar →
          q.support.toFinset.erase uStar ⊆ A.erase uStar ∨
          q.support.toFinset.erase uStar ⊆ B.erase uStar := by
      intro e q hq hcut_eq_u
      by_cases hemp : (q.support.toFinset.erase uStar).Nonempty
      · obtain ⟨z₀, hz₀⟩ := hemp
        have havoid : ∀ z₁ ∈ q.support.toFinset.erase uStar,
            ∀ z₂ ∈ q.support.toFinset.erase uStar,
            uStar ∉ (uniquePath hT z₁ z₂).support := by
          intro z₁ hz₁ z₂ hz₂ hu_in
          have h1 : z₁ ∈ q.support := List.mem_toFinset.mp (Finset.mem_erase.mp hz₁).2
          have h2 : z₂ ∈ q.support := List.mem_toFinset.mp (Finset.mem_erase.mp hz₂).2
          have hne1 : z₁ ≠ uStar := (Finset.mem_erase.mp hz₁).1
          have hne2 : z₂ ≠ uStar := (Finset.mem_erase.mp hz₂).1
          have hsub := path_subpath_dist hT q hq h1 h2
          have hu_dist := (dist_add_iff_mem_support hT z₁ uStar z₂).mpr hu_in
          have hp1 : 1 ≤ T.dist uStar z₁ := by
            have h0 : T.dist uStar z₁ ≠ 0 :=
              fun h => hne1 ((tree_dist_eq_zero_iff hT uStar z₁).mp h).symm
            omega
          have hp2 : 1 ≤ T.dist uStar z₂ := by
            have h0 : T.dist uStar z₂ ≠ 0 :=
              fun h => hne2 ((tree_dist_eq_zero_iff hT uStar z₂).mp h).symm
            omega
          rw [SimpleGraph.dist_comm (u := z₁) (v := uStar)] at hu_dist
          rcases le_total (T.dist uStar z₁) (T.dist uStar z₂) with hle | hle
          · have := hsub.1 hle; omega
          · have := hsub.2 hle; rw [SimpleGraph.dist_comm (u := z₂) (v := z₁)] at this; omega
        have hz₀U : z₀ ∈ A ∪ B := by rw [hAB]; exact Finset.mem_univ z₀
        rcases Finset.mem_union.mp hz₀U with hz₀A | hz₀B
        · left
          intro z hz
          rw [Finset.mem_erase]
          refine ⟨(Finset.mem_erase.mp hz).1, ?_⟩
          by_contra hzA
          have hzB : z ∈ B :=
            (Finset.mem_union.mp (by rw [hAB]; exact Finset.mem_univ z)).resolve_left hzA
          have hcut_in := hcross z₀ hz₀A z hzB
          rw [hcut_eq_u] at hcut_in
          exact havoid z₀ hz₀ z hz hcut_in
        · right
          intro z hz
          rw [Finset.mem_erase]
          refine ⟨(Finset.mem_erase.mp hz).1, ?_⟩
          by_contra hzB
          have hzA : z ∈ A :=
            (Finset.mem_union.mp (by rw [hAB]; exact Finset.mem_univ z)).resolve_right hzB
          have hcut_in := hcross z hzA z₀ hz₀B
          rw [hcut_eq_u] at hcut_in
          exact havoid z hz z₀ hz₀ hcut_in
      · left
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp]
        exact Finset.empty_subset _
    have hV₁_eq : V₁ = P₁.reverse.support.toFinset.erase uStar := by
      simp [V₁, SimpleGraph.Walk.support_reverse]
    have htwo_le : ∀ {X : Finset V}, uStar ∈ X → X.card - 1 ≤ ℓ →
        ((V₁ ⊆ X.erase uStar ∧ V₂ ⊆ X.erase uStar) ∨
         (V₁ ⊆ X.erase uStar ∧ V₃ ⊆ X.erase uStar) ∨
         (V₂ ⊆ X.erase uStar ∧ V₃ ⊆ X.erase uStar)) → d₂ + d₃ ≤ ℓ := by
      intro X huX hXle hcases
      have hXcard : (X.erase uStar).card = X.card - 1 := Finset.card_erase_of_mem huX
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
      · have := Finset.card_le_card (Finset.union_subset h1 h2)
        rw [Finset.card_union_of_disjoint hdisj12, hV₁_card, hV₂_card, hXcard] at this
        omega
      · have := Finset.card_le_card (Finset.union_subset h1 h3)
        rw [Finset.card_union_of_disjoint hdisj13, hV₁_card, hV₃_card, hXcard] at this
        omega
      · have := Finset.card_le_card (Finset.union_subset h2 h3)
        rw [Finset.card_union_of_disjoint hdisj23, hV₂_card, hV₃_card, hXcard] at this
        omega
    by_cases hcut_eq_u : cut = uStar
    · have huA : uStar ∈ A := hcut_eq_u ▸ hcutA
      have huB : uStar ∈ B := hcut_eq_u ▸ hcutB
      have c1 := hbranch_at_cut P₁.reverse hP₁.reverse hcut_eq_u
      rw [← hV₁_eq] at c1
      have c2 := hbranch_at_cut P₂ hP₂ hcut_eq_u
      have c3 := hbranch_at_cut P₃ hP₃ hcut_eq_u
      rcases c1 with c1A | c1B <;> rcases c2 with c2A | c2B <;> rcases c3 with c3A | c3B
      · exact htwo_le huA hAle (Or.inl ⟨c1A, c2A⟩)
      · exact htwo_le huA hAle (Or.inl ⟨c1A, c2A⟩)
      · exact htwo_le huA hAle (Or.inr (Or.inl ⟨c1A, c3A⟩))
      · exact htwo_le huB hBle (Or.inr (Or.inr ⟨c2B, c3B⟩))
      · exact htwo_le huA hAle (Or.inr (Or.inr ⟨c2A, c3A⟩))
      · exact htwo_le huB hBle (Or.inr (Or.inl ⟨c1B, c3B⟩))
      · exact htwo_le huB hBle (Or.inl ⟨c1B, c2B⟩)
      · exact htwo_le huB hBle (Or.inl ⟨c1B, c2B⟩)
    · have hcross_symm : ∀ x ∈ B, ∀ y ∈ A, cut ∈ (uniquePath hT x y).support := by
        intro x hx y hy
        have h1 := hcross y hy x hx
        have hrev : (uniquePath hT y x).reverse = uniquePath hT x y :=
          uniquePath_eq hT _ (uniquePath_isPath hT y x).reverse
        rw [← hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact h1
      have hstep : ∀ (X Y : Finset V), X ∪ Y = Finset.univ →
          (∀ x ∈ X, ∀ y ∈ Y, cut ∈ (uniquePath hT x y).support) →
          uStar ∈ X → X.card - 1 ≤ ℓ → d₂ + d₃ ≤ ℓ := by
        intro X Y hXY hcr huX hXle
        by_cases hc1 : cut ∈ V₁
        · have hc2 : cut ∉ V₂ := fun h => Finset.disjoint_left.mp hdisj12 hc1 h
          have hc3 : cut ∉ V₃ := fun h => Finset.disjoint_left.mp hdisj13 hc1 h
          exact htwo_le huX hXle (Or.inr (Or.inr
            ⟨hbranch_no_cut P₂ hP₂ X Y hXY hcr huX hcut_eq_u hc2,
             hbranch_no_cut P₃ hP₃ X Y hXY hcr huX hcut_eq_u hc3⟩))
        · by_cases hc2 : cut ∈ V₂
          · have hc3 : cut ∉ V₃ := fun h => Finset.disjoint_left.mp hdisj23 hc2 h
            have hsub1 := hbranch_no_cut P₁.reverse hP₁.reverse X Y hXY hcr huX hcut_eq_u
              (by rwa [← hV₁_eq])
            rw [← hV₁_eq] at hsub1
            exact htwo_le huX hXle (Or.inr (Or.inl
              ⟨hsub1, hbranch_no_cut P₃ hP₃ X Y hXY hcr huX hcut_eq_u hc3⟩))
          · have hsub1 := hbranch_no_cut P₁.reverse hP₁.reverse X Y hXY hcr huX hcut_eq_u
              (by rwa [← hV₁_eq])
            rw [← hV₁_eq] at hsub1
            exact htwo_le huX hXle (Or.inl
              ⟨hsub1, hbranch_no_cut P₂ hP₂ X Y hXY hcr huX hcut_eq_u hc2⟩)
      rcases Finset.mem_union.mp (by rw [hAB]; exact Finset.mem_univ uStar) with huA | huB
      · exact hstep A B hAB hcross huA hAle
      · exact hstep B A (by rw [Finset.union_comm, hAB]) hcross_symm huB hBle
  let L : ℝ := (treeSize V : ℝ)
  let a : ℝ := max 0 (((d₂ : ℝ) + (d₃ : ℝ) - (d₁ : ℝ) - (s' : ℝ)) / 4)
  have hL_real : L = (d₁ : ℝ) + (d₂ : ℝ) + (d₃ : ℝ) + (s' : ℝ) := by
    dsimp only [L]; exact_mod_cast hL_eq
  have hL_le_2ell : L ≤ 2 * (ℓ : ℝ) := by
    have := isMinimalTree_le_two_mul hT hmin
    dsimp only [L]; exact_mod_cast this
  have hd12R : (d₂ : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd12
  have hd32R : (d₃ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd3_le_d2
  have hd23_ellR : (d₂ : ℝ) + (d₃ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hd23_le_ell
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha_ell : a ≤ (ℓ : ℝ) / 2 - L / 4 := by
    apply max_le
    · linarith
    · linarith
  have ha_12 : a ≤ L / 12 := by
    apply max_le
    · positivity
    · have hs0 : (0 : ℝ) ≤ (s' : ℝ) := Nat.cast_nonneg _
      linarith
  have h1ball : RealCovers T [L / 2 - 2 * a] := by
    let km := D / 2
    have hkm : km ≤ D := Nat.div_le_self _ _
    let cm := P.getVert km
    have ⟨hcm_mem, hcm_dist⟩ := path_getVert_dist hT P hP hkm
    refine ⟨fun _ => cm, fun w => ⟨⟨0, by simp⟩, ?_⟩⟩
    obtain ⟨u, hu_P, hu_dist, -⟩ := tree_path_projection hT P hP w
    have hu_sum := path_dist_on_support hT P hP hu_P
    have h_w_v0 : T.dist v₀ w ≤ D := by rw [hD]; exact hdiam (v₀, w)
    have h_w_vD : T.dist vD w ≤ D := by rw [hD]; exact hdiam (vD, w)
    have hd_v0 : T.dist v₀ w = T.dist v₀ u + T.dist u w := hu_dist v₀ (by simp)
    have hd_vD : T.dist vD w = T.dist vD u + T.dist u w := hu_dist vD (by simp)
    rw [SimpleGraph.dist_comm (u := vD) (v := u)] at hd_vD
    have hd_cmw : T.dist cm w = T.dist cm u + T.dist u w := hu_dist cm hcm_mem
    have hcmu := path_subpath_dist hT P hP hcm_mem hu_P
    have hbound : T.dist cm w ≤ D - km := by
      rcases le_total (T.dist v₀ u) (T.dist v₀ cm) with hle | hle
      · have h1 := hcmu.2 hle
        rw [SimpleGraph.dist_comm (u := u) (v := P.getVert km)] at h1
        dsimp only [cm] at hd_cmw hle ⊢
        omega
      · have h1 := hcmu.1 hle
        dsimp only [cm] at hd_cmw hle ⊢
        omega
    have hD_le : (D : ℝ) ≤ L - 4 * a := by
      have hDR : (D : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hd12_sum.symm
      have hs0 : (0 : ℝ) ≤ (s' : ℝ) := Nat.cast_nonneg _
      have hd30 : (0 : ℝ) ≤ (d₃ : ℝ) := Nat.cast_nonneg _
      rcases max_choice (0 : ℝ) (((d₂ : ℝ) + (d₃ : ℝ) - (d₁ : ℝ) - (s' : ℝ)) / 4) with
        ha_eq | ha_eq
      · dsimp only [a]; rw [ha_eq]; linarith
      · dsimp only [a]; rw [ha_eq]; linarith
    have hnat : 2 * T.dist cm w ≤ D + 1 := by omega
    have hnatR : (2 * T.dist cm w : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hnat
    change (T.dist cm w : ℝ) ≤ L / 2 - 2 * a + 1
    linarith
  refine ⟨a, ha0, ha_ell, ha_12, h1ball, ?_⟩
  intro x hx0 hxle
  let r₁ : ℝ := L / 4 - 3 * a - x
  let r₂ : ℝ := L / 4 + a + x
  have hr₁0 : 0 ≤ r₁ := by dsimp only [r₁, L]; linarith
  have hr₂0 : 0 ≤ r₂ := by dsimp only [r₂, L]; linarith
  by_cases hDr1 : (D : ℝ) ≤ r₁
  · refine ⟨fun _ => v₀, fun w => ⟨⟨0, by simp⟩, ?_⟩⟩
    have hdw : T.dist v₀ w ≤ D := by rw [hD]; exact hdiam (v₀, w)
    have hdwR : (T.dist v₀ w : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdw
    change (T.dist v₀ w : ℝ) ≤ r₁ + 1
    linarith
  · by_cases hDr2 : (D : ℝ) ≤ r₂
    · refine ⟨fun _ => v₀, fun w => ⟨⟨1, by simp⟩, ?_⟩⟩
      have hdw : T.dist v₀ w ≤ D := by rw [hD]; exact hdiam (v₀, w)
      have hdwR : (T.dist v₀ w : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdw
      change (T.dist v₀ w : ℝ) ≤ r₂ + 1
      linarith
    · push Not at hDr1 hDr2
      let k₁ : ℕ := ⌊r₁⌋₊
      let k₂ : ℕ := ⌊r₂⌋₊
      have hk₁_le_r₁ : (k₁ : ℝ) ≤ r₁ := Nat.floor_le hr₁0
      have hr₁_lt_k₁ : r₁ < (k₁ : ℝ) + 1 := Nat.lt_floor_add_one r₁
      have hk₂_le_r₂ : (k₂ : ℝ) ≤ r₂ := Nat.floor_le hr₂0
      have hr₂_lt_k₂ : r₂ < (k₂ : ℝ) + 1 := Nat.lt_floor_add_one r₂
      have hk₁_le_D : k₁ ≤ D := by
        have : (k₁ : ℝ) < (D : ℝ) := lt_of_le_of_lt hk₁_le_r₁ hDr1
        exact le_of_lt (Nat.cast_lt.mp this)
      have hk₂_le_D : k₂ ≤ D := by
        have : (k₂ : ℝ) < (D : ℝ) := lt_of_le_of_lt hk₂_le_r₂ hDr2
        exact le_of_lt (Nat.cast_lt.mp this)
      let c₁ : V := P.getVert k₁
      let c₂ : V := P.getVert (D - k₂)
      have ⟨hc₁_mem, hc₁_dist⟩ := path_getVert_dist hT P hP hk₁_le_D
      have ⟨hc₂_mem, hc₂_dist⟩ := path_getVert_dist hT P hP (Nat.sub_le D k₂)
      refine ⟨fun i => if i.1 = 0 then c₁ else c₂, fun w => ?_⟩
      obtain ⟨u, hu_P, hu_dist, hu_disj⟩ := tree_path_projection hT P hP w
      let j : ℕ := T.dist v₀ u
      let h : ℕ := T.dist u w
      have hj_sum : j + T.dist u vD = D := path_dist_on_support hT P hP hu_P
      have hh_le_j : h ≤ j := by
        have h1 := hu_dist vD (by simp)
        rw [SimpleGraph.dist_comm (u := vD) (v := u)] at h1
        have h2 : T.dist vD w ≤ D := by rw [hD]; exact hdiam (vD, w)
        omega
      have hh_le_Dj : h ≤ D - j := by
        have h1 := hu_dist v₀ (by simp)
        have h2 : T.dist v₀ w ≤ D := by rw [hD]; exact hdiam (v₀, w)
        omega
      have hh_le_d3 : h ≤ d₃ := hwStar_max w u hu_P hu_dist
      have hd_c1 : T.dist c₁ w = T.dist c₁ u + h := hu_dist c₁ hc₁_mem
      have hd_c2 : T.dist c₂ w = T.dist c₂ u + h := hu_dist c₂ hc₂_mem
      have hc1u := path_subpath_dist hT P hP hc₁_mem hu_P
      have hc2u := path_subpath_dist hT P hP hc₂_mem hu_P
      by_cases hj1 : j ≤ k₁
      · refine ⟨⟨0, by simp⟩, ?_⟩
        have h1 := hc1u.2 (by omega)
        rw [SimpleGraph.dist_comm (u := u) (v := P.getVert k₁)] at h1
        have hle : T.dist c₁ w ≤ k₁ := by dsimp only [c₁, j, h] at *; omega
        have hleR : (T.dist c₁ w : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hle
        change (T.dist c₁ w : ℝ) ≤ r₁ + 1
        linarith
      · by_cases hj2 : D - k₂ ≤ j
        · refine ⟨⟨1, by simp⟩, ?_⟩
          have h1 := hc2u.1 (by omega)
          have hle : T.dist c₂ w ≤ k₂ := by dsimp only [c₂, j, h] at *; omega
          have hleR : (T.dist c₂ w : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hle
          change (T.dist c₂ w : ℝ) ≤ r₂ + 1
          linarith
        · push Not at hj1 hj2
          let Qw := uniquePath hT w u
          have hQw : Qw.IsPath := uniquePath_isPath hT w u
          let Vw : Finset V := Qw.support.toFinset.erase u
          by_cases hmeet : ¬ Disjoint Vw V₃
          · rw [Finset.not_disjoint_iff] at hmeet
            rcases hmeet with ⟨z, hzVw, hzV3⟩
            have hzu : z ∈ Qw.support := List.mem_toFinset.mp (Finset.mem_erase.mp hzVw).2
            have hz3 : z ∈ P₃.support := List.mem_toFinset.mp (Finset.mem_erase.mp hzV3).2
            have hproj_z1 : ∀ y ∈ P.support, T.dist y z = T.dist y u + T.dist u z := by
              intro y hy
              have h1 := hu_dist y hy
              have h2 := (dist_add_iff_mem_support hT w z u).mpr hzu
              have htri1 := tree_dist_triangle hT y u z
              have htri2 := tree_dist_triangle hT y z w
              rw [SimpleGraph.dist_comm (u := z) (v := w)] at htri2
              rw [SimpleGraph.dist_comm (u := u) (v := w)] at h1
              rw [SimpleGraph.dist_comm (u := z) (v := u)] at h2
              omega
            have hproj_z2 : ∀ y ∈ P.support, T.dist y z = T.dist y uStar + T.dist uStar z := by
              intro y hy
              have h1 := huStar_dist y hy
              have h2 := (dist_add_iff_mem_support hT uStar z wStar).mpr hz3
              have htri1 := tree_dist_triangle hT y uStar z
              have htri2 := tree_dist_triangle hT y z wStar
              omega
            have hu_eq : u = uStar := proj_unique hT P hu_P huStar hproj_z1 hproj_z2
            have hj_eq : j = d₁ := by dsimp only [j, d₁]; rw [hu_eq]
            refine ⟨⟨1, by simp⟩, ?_⟩
            have h1 := hc2u.2 (by omega)
            rw [SimpleGraph.dist_comm (u := u) (v := P.getVert (D - k₂))] at h1
            have hc2w : T.dist c₂ w = (D - k₂ - d₁) + h := by dsimp only [c₂, j, h] at *; omega
            have hc2wR : (T.dist c₂ w : ℝ) ≤ (d₂ : ℝ) - (k₂ : ℝ) + (d₃ : ℝ) := by
              have hnat : T.dist c₂ w + k₂ ≤ d₂ + d₃ := by omega
              have hnatR : (T.dist c₂ w : ℝ) + (k₂ : ℝ) ≤ (d₂ : ℝ) + (d₃ : ℝ) := by
                exact_mod_cast hnat
              linarith
            have h2r2 : (d₂ : ℝ) + (d₃ : ℝ) ≤ 2 * r₂ := by
              have ha_ge : ((d₂ : ℝ) + (d₃ : ℝ) - (d₁ : ℝ) - (s' : ℝ)) / 4 ≤ a := le_max_right _ _
              dsimp only [r₂]
              linarith
            change (T.dist c₂ w : ℝ) ≤ r₂ + 1
            linarith
          · push Not at hmeet
            have hdisj_PVw : Disjoint P_set Vw := by
              rw [Finset.disjoint_left]
              intro z hzP hzw
              rw [Finset.mem_erase] at hzw
              exact hzw.1 (hu_disj z (List.mem_toFinset.mp hzw.2) (List.mem_toFinset.mp hzP))
            have hVw_card : Vw.card = h := by
              have hu_in : u ∈ Qw.support.toFinset := List.mem_toFinset.mpr (by simp [Qw])
              rw [Finset.card_erase_of_mem hu_in, List.toFinset_card_of_nodup hQw.support_nodup,
                  SimpleGraph.Walk.length_support, ← tree_dist_eq_length hT w u,
                  SimpleGraph.dist_comm (u := w) (v := u)]
              omega
            have hh_le_s' : h ≤ s' := by
              have hdisj_all : Disjoint (P_set ∪ V₃) Vw :=
                Finset.disjoint_union_left.mpr ⟨hdisj_PVw, hmeet.symm⟩
              have hle : ((P_set ∪ V₃) ∪ Vw).card ≤ Fintype.card V := Finset.card_le_univ _
              rw [Finset.card_union_of_disjoint hdisj_all,
                  Finset.card_union_of_disjoint hdisj_PV₃, hP_card, hV₃_card, hVw_card] at hle
              unfold treeSize at hL_eq
              omega
            have h2h : 2 * (h : ℝ) ≤ (d₃ : ℝ) + (s' : ℝ) - 4 * a := by
              have hh1 : (h : ℝ) ≤ (d₃ : ℝ) := by exact_mod_cast hh_le_d3
              have hh2 : (h : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hh_le_s'
              rcases max_choice (0 : ℝ) (((d₂ : ℝ) + (d₃ : ℝ) - (d₁ : ℝ) - (s' : ℝ)) / 4) with
                ha_eq | ha_eq
              · dsimp only [a]; rw [ha_eq]; linarith
              · dsimp only [a]; rw [ha_eq]; linarith
            have hc1_eq : T.dist c₁ w = (j - k₁) + h := by
              have h1 := hc1u.1 (by omega)
              dsimp only [c₁, j, h] at *; omega
            have hc2_eq : T.dist c₂ w = (D - k₂ - j) + h := by
              have h1 := hc2u.2 (by omega)
              rw [SimpleGraph.dist_comm (u := u) (v := P.getVert (D - k₂))] at h1
              dsimp only [c₂, j, h] at *; omega
            have hsum_dist : (T.dist c₁ w : ℝ) + (T.dist c₂ w : ℝ) =
                (D : ℝ) - (k₁ : ℝ) - (k₂ : ℝ) + 2 * (h : ℝ) := by
              have hnat : T.dist c₁ w + T.dist c₂ w + k₁ + k₂ = D + 2 * h := by omega
              have hnatR : (T.dist c₁ w : ℝ) + (T.dist c₂ w : ℝ) + (k₁ : ℝ) + (k₂ : ℝ) =
                  (D : ℝ) + 2 * (h : ℝ) := by exact_mod_cast hnat
              linarith
            have hD_real : (D : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hd12_sum.symm
            have hsum_lt : (T.dist c₁ w : ℝ) + (T.dist c₂ w : ℝ) < (r₁ + 1) + (r₂ + 1) := by
              dsimp only [r₁, r₂] at hr₁_lt_k₁ hr₂_lt_k₂ ⊢
              linarith
            by_cases hcov1 : (T.dist c₁ w : ℝ) ≤ r₁ + 1
            · exact ⟨⟨0, by simp⟩, hcov1⟩
            · exact ⟨⟨1, by simp⟩, by change (T.dist c₂ w : ℝ) ≤ r₂ + 1; linarith⟩

/-- Lemma 3.3 (Norin–Turcotte): for every `ℓ`-minimal tree `T`, there exists
`0 ≤ a ≤ min(ℓ/2 - |T|/4, |T|/12)` such that `(|T|/4 - 3a - x, |T|/4 + a + x)` covers `T`
for every `0 ≤ x ≤ |T|/4 - 3a`. -/
private lemma lemma_3_3 {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {ℓ : ℕ} (hmin : IsMinimalTree hT ℓ) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ (ℓ : ℝ) / 2 - (treeSize V : ℝ) / 4 ∧ a ≤ (treeSize V : ℝ) / 12 ∧
      RealCovers T [(treeSize V : ℝ) / 2 - 2 * a] ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ (treeSize V : ℝ) / 4 - 3 * a →
        RealCovers T [(treeSize V : ℝ) / 4 - 3 * a - x, (treeSize V : ℝ) / 4 + a + x] := by
  have : Nonempty V := hT.1.nonempty
  obtain ⟨⟨v₀, vD⟩, -, hdiam_mem⟩ :=
    (Finset.univ : Finset (V × V)).exists_max_image (fun p => T.dist p.1 p.2)
      ⟨(Classical.arbitrary V, Classical.arbitrary V), Finset.mem_univ _⟩
  have hdiam : ∀ p : V × V, T.dist p.1 p.2 ≤ T.dist v₀ vD :=
    fun p => hdiam_mem p (Finset.mem_univ p)
  let P := uniquePath hT v₀ vD
  have hP : P.IsPath := uniquePath_isPath hT v₀ vD
  let projOf : V → V := fun w => (tree_path_projection hT P hP w).choose
  have hproj_mem : ∀ w, projOf w ∈ P.support :=
    fun w => (tree_path_projection hT P hP w).choose_spec.1
  have hproj_dist : ∀ w, ∀ x ∈ P.support, T.dist x w = T.dist x (projOf w) + T.dist (projOf w) w :=
    fun w => (tree_path_projection hT P hP w).choose_spec.2.1
  have hproj_disj : ∀ w, ∀ z ∈ (uniquePath hT w (projOf w)).support, z ∈ P.support → z = projOf w :=
    fun w => (tree_path_projection hT P hP w).choose_spec.2.2
  obtain ⟨wStar, -, hwStar_mem⟩ :=
    (Finset.univ : Finset V).exists_max_image (fun w => T.dist (projOf w) w)
      ⟨Classical.arbitrary V, Finset.mem_univ _⟩
  let uStar := projOf wStar
  have hwStar_max : ∀ w u : V, u ∈ P.support →
      (∀ x ∈ P.support, T.dist x w = T.dist x u + T.dist u w) →
      T.dist u w ≤ T.dist uStar wStar := by
    intro w u hu hdu
    have hueq : u = projOf w := proj_unique hT P hu (hproj_mem w) hdu (hproj_dist w)
    rw [hueq]
    exact hwStar_mem w (Finset.mem_univ w)
  rcases le_total (T.dist uStar vD) (T.dist v₀ uStar) with hle | hle
  · exact lemma_3_3_aux hT hmin hdiam (hproj_mem wStar) (hproj_dist wStar)
      (hproj_disj wStar) hwStar_max hle
  · have hrev : P.reverse = uniquePath hT vD v₀ := uniquePath_eq hT P.reverse hP.reverse
    have hsup_iff : ∀ x, x ∈ (uniquePath hT vD v₀).support ↔ x ∈ P.support := by
      intro x; rw [← hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    have hdiam' : ∀ p : V × V, T.dist p.1 p.2 ≤ T.dist vD v₀ := by
      intro p; rw [SimpleGraph.dist_comm (u := vD) (v := v₀)]; exact hdiam p
    refine lemma_3_3_aux hT hmin hdiam'
      ((hsup_iff uStar).mpr (hproj_mem wStar))
      (fun x hx => hproj_dist wStar x ((hsup_iff x).mp hx))
      (fun z hz hzp => hproj_disj wStar z hz ((hsup_iff z).mp hzp))
      (fun w u hu hdu => hwStar_max w u ((hsup_iff u).mp hu)
        (fun x hx => hdu x ((hsup_iff x).mpr hx)))
      (by
        rw [SimpleGraph.dist_comm (u := uStar) (v := v₀),
            SimpleGraph.dist_comm (u := vD) (v := uStar)]
        exact hle)

end CoverLemmas


section FractionalCovers

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_add]

private lemma list_sum_map_mul_right {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, add_mul]

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; ring

/-- Whether real radius `x` falls in bucket `j` of the `K`-bucket partition of `[0, r)`. -/
private def inBucket (K : ℕ) (r : ℝ) (j : Fin K) (x : ℝ) : Prop :=
  (j : ℝ) * (r / K) ≤ x ∧ x < ((j : ℝ) + 1) * (r / K)

/-- Number of radii in `rs` landing in bucket `j`. -/
private noncomputable def bucketCount (K : ℕ) (r : ℝ) (j : Fin K) (rs : List ℝ) : ℕ := by
  classical
  exact rs.countP fun x => decide (inBucket K r j x)

private lemma bucketCount_append (K : ℕ) (r : ℝ) (j : Fin K) (rs₁ rs₂ : List ℝ) :
    bucketCount K r j (rs₁ ++ rs₂) = bucketCount K r j rs₁ + bucketCount K r j rs₂ := by
  classical
  simp [bucketCount, List.countP_append]

open Classical in
private lemma bucketCount_singleton (K : ℕ) (r : ℝ) (j : Fin K) (x : ℝ) :
    (bucketCount K r j [x] : ℝ) = if inBucket K r j x then 1 else 0 := by
  simp only [bucketCount, List.countP_cons, List.countP_nil, zero_add]
  by_cases h : inBucket K r j x <;> simp [h]

open Classical in
private lemma bucketCount_pair (K : ℕ) (r : ℝ) (j : Fin K) (x y : ℝ) :
    (bucketCount K r j [x, y] : ℝ) =
      (if inBucket K r j x then 1 else 0) + (if inBucket K r j y then 1 else 0) := by
  have h1 : [x, y] = [x] ++ [y] := rfl
  rw [h1, bucketCount_append, Nat.cast_add, bucketCount_singleton, bucketCount_singleton]

private lemma bucketCount_le_length (K : ℕ) (r : ℝ) (j : Fin K) (rs : List ℝ) :
    bucketCount K r j rs ≤ rs.length := by
  classical
  exact List.countP_le_length

/-- Uniform measure `U[a, b]` evaluated on bucket `j` (`0 ≤ a < b ≤ r`). -/
private noncomputable def unifBucket (K : ℕ) (r a b : ℝ) (j : Fin K) : ℝ :=
  max 0 (min (((j : ℝ) + 1) * (r / K)) b - max ((j : ℝ) * (r / K)) a) / (b - a)

private lemma unifBucket_nonneg {K : ℕ} {r a b : ℝ} (hab : a < b) (j : Fin K) :
    0 ≤ unifBucket K r a b j := by
  unfold unifBucket
  exact div_nonneg (le_max_left _ _) (by linarith)

private lemma unifBucket_split {K : ℕ} {r a m b : ℝ} (ham : a < m) (hmb : m < b) (j : Fin K) :
    (m - a) * unifBucket K r a m j + (b - m) * unifBucket K r m b j =
      (b - a) * unifBucket K r a b j := by
  unfold unifBucket
  have h1 : m - a ≠ 0 := by linarith
  have h2 : b - m ≠ 0 := by linarith
  have h3 : b - a ≠ 0 := by linarith
  rw [mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h3]
  set u := (j : ℝ) * (r / K)
  set v := ((j : ℝ) + 1) * (r / K)
  by_cases huv : u ≤ v
  · by_cases hmu : m ≤ u
    · have hm1 : min v m - max u a ≤ 0 := by
        have := min_le_right v m; have := le_max_left u a; linarith
      rw [max_eq_left hm1, zero_add, max_eq_left hmu, max_eq_left (le_trans (le_of_lt ham) hmu)]
    · push Not at hmu
      by_cases hvm : v ≤ m
      · have hm2 : min v b - max u m ≤ 0 := by
          have := min_le_left v b; have := le_max_right u m; linarith
        rw [max_eq_left hm2, add_zero, min_eq_left hvm, min_eq_left (le_trans hvm (le_of_lt hmb))]
      · push Not at hvm
        rw [min_eq_right (le_of_lt hvm), max_eq_right (le_of_lt hmu)]
        have hge1 : 0 ≤ m - max u a := by
          have : max u a ≤ m := max_le (le_of_lt hmu) (le_of_lt ham); linarith
        have hge2 : 0 ≤ min v b - m := by
          have : m ≤ min v b := le_min (le_of_lt hvm) (le_of_lt hmb); linarith
        have hge3 : 0 ≤ min v b - max u a := by linarith
        rw [max_eq_right hge1, max_eq_right hge2, max_eq_right hge3]
        ring
  · push Not at huv
    have hm1 : min v m - max u a ≤ 0 := by
      have := min_le_left v m; have := le_max_left u a; linarith
    have hm2 : min v b - max u m ≤ 0 := by
      have := min_le_left v b; have := le_max_left u m; linarith
    have hm3 : min v b - max u a ≤ 0 := by
      have := min_le_left v b; have := le_max_left u a; linarith
    rw [max_eq_left hm1, max_eq_left hm2, max_eq_left hm3, add_zero]

/-- Finite probability distribution on `RealCovers T` with radii in `[0, r)` and at most `B` balls. -/
private structure CoverDist {V : Type*} (T : SimpleGraph V) (K : ℕ) (r : ℝ) (B : ℕ) where
  entries : List (ℝ × List ℝ)
  nonneg : ∀ e ∈ entries, 0 ≤ e.1
  sum_one : (entries.map Prod.fst).sum = 1
  valid : ∀ e ∈ entries, RealCovers T e.2 ∧ e.2.length ≤ B ∧ ∀ x ∈ e.2, 0 ≤ x ∧ x < r

private noncomputable def bucketExp {V : Type*} {T : SimpleGraph V} {K : ℕ} {r : ℝ} {B : ℕ}
    (d : CoverDist T K r B) (j : Fin K) : ℝ :=
  (d.entries.map fun e => e.1 * (bucketCount K r j e.2 : ℝ)).sum

private lemma bucketExp_nonneg {V : Type*} {T : SimpleGraph V} {K : ℕ} {r : ℝ} {B : ℕ}
    (d : CoverDist T K r B) (j : Fin K) : 0 ≤ bucketExp d j := by
  unfold bucketExp
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨e, he, rfl⟩
  exact mul_nonneg (d.nonneg e he) (Nat.cast_nonneg _)

/-- Widen the ball count upper bound `B ≤ B'`. -/
private def CoverDist.weaken {V : Type*} {T : SimpleGraph V} {K : ℕ} {r : ℝ} {B B' : ℕ}
    (d : CoverDist T K r B) (hB : B ≤ B') : CoverDist T K r B' where
  entries := d.entries
  nonneg := d.nonneg
  sum_one := d.sum_one
  valid := fun e he =>
    let ⟨hc, hl, hr⟩ := d.valid e he
    ⟨hc, le_trans hl hB, hr⟩

/-- Convex combination of two cover distributions. -/
private def CoverDist.mix {V : Type*} {T : SimpleGraph V} {K : ℕ} {r : ℝ} {B : ℕ}
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d₁ d₂ : CoverDist T K r B) : CoverDist T K r B where
  entries := d₁.entries.map (fun e => (p * e.1, e.2)) ++
             d₂.entries.map (fun e => ((1 - p) * e.1, e.2))
  nonneg := by
    intro e he
    rw [List.mem_append, List.mem_map, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact mul_nonneg hp0 (d₁.nonneg e' he')
    · exact mul_nonneg (by linarith) (d₂.nonneg e' he')
  sum_one := by
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    have h1 : (d₁.entries.map (Prod.fst ∘ fun e : ℝ × List ℝ => (p * e.1, e.2))).sum =
        p * (d₁.entries.map Prod.fst).sum :=
      list_sum_map_mul_left d₁.entries p Prod.fst
    have h2 : (d₂.entries.map (Prod.fst ∘ fun e : ℝ × List ℝ => ((1 - p) * e.1, e.2))).sum =
        (1 - p) * (d₂.entries.map Prod.fst).sum :=
      list_sum_map_mul_left d₂.entries (1 - p) Prod.fst
    rw [h1, h2, d₁.sum_one, d₂.sum_one]
    ring
  valid := by
    intro e he
    rw [List.mem_append, List.mem_map, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact d₁.valid e' he'
    · exact d₂.valid e' he'

private lemma bucketExp_mix {V : Type*} {T : SimpleGraph V} {K : ℕ} {r : ℝ} {B : ℕ}
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d₁ d₂ : CoverDist T K r B) (j : Fin K) :
    bucketExp (CoverDist.mix p hp0 hp1 d₁ d₂) j =
      p * bucketExp d₁ j + (1 - p) * bucketExp d₂ j := by
  unfold bucketExp CoverDist.mix
  dsimp only
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  have h1 : (d₁.entries.map ((fun e : ℝ × List ℝ => e.1 * (bucketCount K r j e.2 : ℝ)) ∘
      fun e => (p * e.1, e.2))).sum =
      p * (d₁.entries.map fun e => e.1 * (bucketCount K r j e.2 : ℝ)).sum := by
    rw [← list_sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro e _; simp [mul_assoc]
  have h2 : (d₂.entries.map ((fun e : ℝ × List ℝ => e.1 * (bucketCount K r j e.2 : ℝ)) ∘
      fun e => ((1 - p) * e.1, e.2))).sum =
      (1 - p) * (d₂.entries.map fun e => e.1 * (bucketCount K r j e.2 : ℝ)).sum := by
    rw [← list_sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro e _; simp [mul_assoc]
  rw [h1, h2]

/-- Weighted finite mixture of a list of cover distributions with nonnegative weights summing to 1. -/
private def CoverDist.mixList {V : Type*} {T : SimpleGraph V} {K : ℕ} {r : ℝ} {B : ℕ}
    (ds : List (ℝ × CoverDist T K r B))
    (hnn : ∀ x ∈ ds, 0 ≤ x.1) (hsum : (ds.map Prod.fst).sum = 1) :
    CoverDist T K r B where
  entries := ds.flatMap fun x => x.2.entries.map fun e => (x.1 * e.1, e.2)
  nonneg := by
    intro e he
    rw [List.mem_flatMap] at he
    rcases he with ⟨x, hx, he'⟩
    rw [List.mem_map] at he'
    rcases he' with ⟨e', he', rfl⟩
    exact mul_nonneg (hnn x hx) (x.2.nonneg e' he')
  sum_one := by
    rw [List.map_flatMap, list_sum_flatMap]
    have hinner : ∀ x ∈ ds,
        ((x.2.entries.map fun e => (x.1 * e.1, e.2)).map Prod.fst).sum = x.1 := by
      intro x _
      rw [List.map_map]
      have h1 : (x.2.entries.map (Prod.fst ∘ fun e : ℝ × List ℝ => (x.1 * e.1, e.2))).sum =
          x.1 * (x.2.entries.map Prod.fst).sum :=
        list_sum_map_mul_left x.2.entries x.1 Prod.fst
      rw [h1, x.2.sum_one, mul_one]
    rw [List.map_congr_left hinner, hsum]
  valid := by
    intro e he
    rw [List.mem_flatMap] at he
    rcases he with ⟨x, _, he'⟩
    rw [List.mem_map] at he'
    rcases he' with ⟨e', he', rfl⟩
    exact x.2.valid e' he'

private lemma bucketExp_mixList {V : Type*} {T : SimpleGraph V} {K : ℕ} {r : ℝ} {B : ℕ}
    (ds : List (ℝ × CoverDist T K r B))
    (hnn : ∀ x ∈ ds, 0 ≤ x.1) (hsum : (ds.map Prod.fst).sum = 1) (j : Fin K) :
    bucketExp (CoverDist.mixList ds hnn hsum) j =
      (ds.map fun x => x.1 * bucketExp x.2 j).sum := by
  unfold bucketExp CoverDist.mixList
  dsimp only
  rw [List.map_flatMap, list_sum_flatMap]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [List.map_map, ← list_sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro e _; simp [mul_assoc]

/-- A subtree piece equipped with a cover distribution on its induced tree. -/
private structure SubtreePiece {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (K : ℕ) (r : ℝ) where
  verts : Finset V
  isSub : IsSubtree hT verts
  bound : ℕ
  dist : CoverDist (T.induce (verts : Set V)) K r bound

/-- Independent product of cover distributions over a family of subtrees covering `V`. -/
private lemma exists_prodSubtrees {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {K : ℕ} {r : ℝ}
    (pieces : List (SubtreePiece hT K r))
    (hcov : ∀ v : V, ∃ p ∈ pieces, v ∈ p.verts) :
    ∃ d : CoverDist T K r (pieces.map SubtreePiece.bound).sum,
      ∀ j : Fin K, bucketExp d j = (pieces.map fun p => bucketExp p.dist j).sum := by
  have hfold : ∀ (ps : List (SubtreePiece hT K r)),
      ∃ entries : List (ℝ × List ℝ),
        (∀ e ∈ entries, 0 ≤ e.1) ∧
        (entries.map Prod.fst).sum = 1 ∧
        (∀ e ∈ entries,
          (∃ cs : Fin e.2.length → V, ∀ p ∈ ps, ∀ v ∈ p.verts,
            ∃ i, (T.dist (cs i) v : ℝ) ≤ e.2[i] + 1) ∧
          e.2.length ≤ (ps.map SubtreePiece.bound).sum ∧
          ∀ x ∈ e.2, 0 ≤ x ∧ x < r) ∧
        (∀ j : Fin K, (entries.map fun e => e.1 * (bucketCount K r j e.2 : ℝ)).sum =
          (ps.map fun p => bucketExp p.dist j).sum) := by
    intro ps
    induction ps with
    | nil =>
      refine ⟨[(1, [])], by simp, by simp, ?_, ?_⟩
      · intro e he
        simp at he; subst he
        refine ⟨⟨fun i => Fin.elim0 i, fun p hp => by simp at hp⟩, by simp, by simp⟩
      · intro j
        simp [bucketCount]
    | cons p rest ih =>
      obtain ⟨es, hes_nn, hes_sum, hes_val, hes_exp⟩ := ih
      rcases p with ⟨S, hS, B, d⟩
      let entries := d.entries.flatMap fun e₁ =>
        es.map fun e₂ => (e₁.1 * e₂.1, e₁.2 ++ e₂.2)
      refine ⟨entries, ?_, ?_, ?_, ?_⟩
      · intro e he
        rw [List.mem_flatMap] at he
        rcases he with ⟨e₁, he₁, he'⟩
        rw [List.mem_map] at he'
        rcases he' with ⟨e₂, he₂, rfl⟩
        exact mul_nonneg (d.nonneg e₁ he₁) (hes_nn e₂ he₂)
      · dsimp only [entries]
        rw [List.map_flatMap, list_sum_flatMap]
        have h1 : ∀ e₁ ∈ d.entries,
            ((es.map fun e₂ => (e₁.1 * e₂.1, e₁.2 ++ e₂.2)).map Prod.fst).sum = e₁.1 := by
          intro e₁ _
          rw [List.map_map]
          change (es.map fun e₂ => e₁.1 * e₂.1).sum = e₁.1
          rw [list_sum_map_mul_left, hes_sum, mul_one]
        rw [List.map_congr_left h1, d.sum_one]
      · intro e he
        rw [List.mem_flatMap] at he
        rcases he with ⟨e₁, he₁, he'⟩
        rw [List.mem_map] at he'
        rcases he' with ⟨e₂, he₂, rfl⟩
        obtain ⟨⟨cs₁, hcs₁⟩, hl₁, hr₁⟩ := d.valid e₁ he₁
        obtain ⟨⟨cs₂, hcs₂⟩, hl₂, hr₂⟩ := hes_val e₂ he₂
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨fun i =>
            if hlt : i.1 < e₁.2.length then (cs₁ ⟨i.1, hlt⟩).1
            else cs₂ ⟨i.1 - e₁.2.length, by have := i.2; simp at this; omega⟩, ?_⟩
          intro q hq v hv
          rw [List.mem_cons] at hq
          rcases hq with rfl | hq'
          · obtain ⟨i, hi⟩ := hcs₁ ⟨v, hv⟩
            refine ⟨⟨i.1, by simp; omega⟩, ?_⟩
            have hle_dist : T.dist (cs₁ i).1 v ≤ (T.induce (S : Set V)).dist (cs₁ i) ⟨v, hv⟩ :=
              dist_le_induce_dist (cs₁ i) ⟨v, hv⟩ ((isSubtree_induce_isTree hT hS).1 _ _)
            have hleR : (T.dist (cs₁ i).1 v : ℝ) ≤
                ((T.induce (S : Set V)).dist (cs₁ i) ⟨v, hv⟩ : ℝ) := by exact_mod_cast hle_dist
            have hidx : (e₁.2 ++ e₂.2)[i.1]'(by simp; omega) = e₁.2[i.1]'i.2 :=
              List.getElem_append_left i.2
            simp only [i.2, ↓reduceDIte]
            change (T.dist (cs₁ i).1 v : ℝ) ≤ (e₁.2 ++ e₂.2)[i.1]'(by simp; omega) + 1
            rw [hidx]
            exact le_trans hleR hi
          · obtain ⟨i, hi⟩ := hcs₂ q hq' v hv
            refine ⟨⟨e₁.2.length + i.1, by simp⟩, ?_⟩
            have hnot : ¬ e₁.2.length + i.1 < e₁.2.length := by omega
            have hidx : (e₁.2 ++ e₂.2)[e₁.2.length + i.1]'(by simp) = e₂.2[i.1]'i.2 := by
              rw [List.getElem_append_right (by omega)]
              simp
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
            change (T.dist (cs₂ i) v : ℝ) ≤ (e₁.2 ++ e₂.2)[e₁.2.length + i.1]'(by simp) + 1
            rw [hidx]
            exact hi
        · simp only [List.length_append, List.map_cons, List.sum_cons]
          omega
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx1 | hx2
          · exact hr₁ x hx1
          · exact hr₂ x hx2
      · intro j
        dsimp only [entries]
        rw [List.map_flatMap, list_sum_flatMap, List.map_cons, List.sum_cons]
        have h1 : ∀ e₁ ∈ d.entries,
            ((es.map fun e₂ => (e₁.1 * e₂.1, e₁.2 ++ e₂.2)).map
              fun e => e.1 * (bucketCount K r j e.2 : ℝ)).sum =
            e₁.1 * (bucketCount K r j e₁.2 : ℝ) +
              e₁.1 * (es.map fun e₂ => e₂.1 * (bucketCount K r j e₂.2 : ℝ)).sum := by
          intro e₁ _
          have hsplit : ((es.map fun e₂ => (e₁.1 * e₂.1, e₁.2 ++ e₂.2)).map
              fun e => e.1 * (bucketCount K r j e.2 : ℝ)) =
              es.map fun e₂ =>
                (e₁.1 * (bucketCount K r j e₁.2 : ℝ)) * e₂.1 +
                e₁.1 * (e₂.1 * (bucketCount K r j e₂.2 : ℝ)) := by
            rw [List.map_map]
            congr 1; funext e₂
            simp only [Function.comp_apply, bucketCount_append, Nat.cast_add]
            ring
          rw [hsplit, list_sum_map_add, list_sum_map_mul_left, list_sum_map_mul_left,
              hes_sum, mul_one]
        rw [List.map_congr_left h1, list_sum_map_add, list_sum_map_mul_right,
            d.sum_one, one_mul, hes_exp j]
        rfl
  obtain ⟨es, hes_nn, hes_sum, hes_val, hes_exp⟩ := hfold pieces
  refine ⟨⟨es, hes_nn, hes_sum, fun e he => ?_⟩, hes_exp⟩
  obtain ⟨⟨cs, hcs⟩, hl, hr⟩ := hes_val e he
  exact ⟨⟨cs, fun v => let ⟨p, hp, hv⟩ := hcov v; hcs p hp v hv⟩, hl, hr⟩

/-! ### Exact Breakpoint Discretization for Affine Cover Families -/

/-- Subinterval sum on a sorted list of breakpoints `z`, skipping zero-length steps. -/
private noncomputable def subintervalSum (z : List ℝ) (P : ℝ → Prop) : ℝ := by
  classical
  exact match z with
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
    (if x < y ∧ P ((x + y) / 2) then y - x else 0) + subintervalSum (y :: rest) P

/-- Predicate that no consecutive pair `(x, y)` in `z` straddles `c` strictly (`x < c < y`). -/
private def AvoidsStrict (c : ℝ) : List ℝ → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => ¬ (x < c ∧ c < y) ∧ AvoidsStrict c (y :: rest)

private lemma avoidsStrict_of_mem {c : ℝ} :
    ∀ (z : List ℝ), z.Pairwise (· ≤ ·) →
      (∀ hne : z ≠ [], z.head hne < c → c < z.getLast hne → c ∈ z) →
      AvoidsStrict c z := by
  intro z
  induction z with
  | nil => intro _ _; trivial
  | cons x rest ih =>
    cases rest with
    | nil => intro _ _; trivial
    | cons y t =>
      intro hpw hmem
      have hxy : x ≤ y := (List.pairwise_cons.mp hpw).1 y (by simp)
      have hpw' : (y :: t).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
      have hlast_eq : (x :: y :: t).getLast (List.cons_ne_nil x (y :: t)) =
          (y :: t).getLast (List.cons_ne_nil y t) := List.getLast_cons (List.cons_ne_nil y t)
      constructor
      · rintro ⟨hxc, hcy⟩
        have hlast_ge : y ≤ (x :: y :: t).getLast (List.cons_ne_nil x (y :: t)) := by
          rw [hlast_eq]
          have hlast_mem := List.getLast_mem (List.cons_ne_nil y t)
          rcases List.mem_cons.mp hlast_mem with h | h
          · exact le_of_eq h.symm
          · exact (List.pairwise_cons.mp hpw').1 _ h
        have hc_in : c ∈ x :: y :: t :=
          hmem (List.cons_ne_nil x (y :: t)) hxc (lt_of_lt_of_le hcy hlast_ge)
        rcases List.mem_cons.mp hc_in with rfl | hc'
        · linarith
        · rcases List.mem_cons.mp hc' with rfl | hc''
          · linarith
          · have hyc : y ≤ c := (List.pairwise_cons.mp hpw').1 c hc''
            linarith
      · apply ih hpw'
        intro _ hyc hclast
        have hxc : x < c := lt_of_le_of_lt hxy hyc
        have hc_in : c ∈ x :: y :: t :=
          hmem (List.cons_ne_nil x (y :: t)) hxc (by rw [hlast_eq]; exact hclast)
        rcases List.mem_cons.mp hc_in with rfl | hc'
        · linarith
        · exact hc'

private lemma subintervalSum_open_interval (s t : ℝ) :
    ∀ (z : List ℝ) (hne : z ≠ []),
      z.Pairwise (· ≤ ·) → AvoidsStrict s z → AvoidsStrict t z →
      subintervalSum z (fun m => s < m ∧ m < t) =
        max 0 (min (z.getLast hne) t - max (z.head hne) s) := by
  classical
  intro z
  induction z with
  | nil => intro hne; exact False.elim (hne rfl)
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro _ _ _ _
      simp only [subintervalSum, List.getLast_singleton, List.head_cons]
      have : min x t - max x s ≤ 0 := by
        have := min_le_left x t; have := le_max_left x s; linarith
      rw [max_eq_left this]
    | cons y rest' =>
      intro _ hpw hs ht
      have hxy : x ≤ y := (List.pairwise_cons.mp hpw).1 y (by simp)
      have hpw' : (y :: rest').Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
      have hih := ih (List.cons_ne_nil y rest') hpw' hs.2 ht.2
      simp only [subintervalSum, List.getLast_cons (List.cons_ne_nil y rest'), List.head_cons] at hih ⊢
      rw [hih]
      set L := (y :: rest').getLast (List.cons_ne_nil y rest')
      have hyL : y ≤ L := by
        have hmem : L ∈ y :: rest' := List.getLast_mem (List.cons_ne_nil y rest')
        rcases List.mem_cons.mp hmem with h | h
        · exact le_of_eq h.symm
        · exact (List.pairwise_cons.mp hpw').1 L h
      by_cases hlt : x < y
      · have hs_cases : s ≤ x ∨ y ≤ s := by
          by_contra h; push Not at h; exact hs.1 h
        have ht_cases : t ≤ x ∨ y ≤ t := by
          by_contra h; push Not at h; exact ht.1 h
        rcases hs_cases with hsx | hys
        · rcases ht_cases with htx | hyt
          · have hnot : ¬ (x < y ∧ s < (x + y) / 2 ∧ (x + y) / 2 < t) := by
              rintro ⟨_, _, h2⟩; linarith
            simp only [hnot, ite_false, zero_add]
            have h1 : min L t - max y s ≤ 0 := by
              have := min_le_right L t; have := le_max_left y s; linarith
            have h2 : min L t - max x s ≤ 0 := by
              have := min_le_right L t; have := le_max_left x s; linarith
            rw [max_eq_left h1, max_eq_left h2]
          · have hyes : x < y ∧ s < (x + y) / 2 ∧ (x + y) / 2 < t := ⟨hlt, by linarith, by linarith⟩
            simp only [hyes.1, hyes.2.1, hyes.2.2, and_self, ↓reduceIte]
            rw [max_eq_left hsx, max_eq_left (le_trans hsx hxy)]
            have hge1 : 0 ≤ min L t - y := by
              have : y ≤ min L t := le_min hyL hyt; linarith
            have hge2 : 0 ≤ min L t - x := by linarith
            rw [max_eq_right hge1, max_eq_right hge2]
            ring
        · have hnot : ¬ (x < y ∧ s < (x + y) / 2 ∧ (x + y) / 2 < t) := by
            rintro ⟨_, h1, _⟩; linarith
          simp only [hnot, ite_false, zero_add]
          rw [max_eq_right hys, max_eq_right (le_trans hxy hys)]
      · have hxy_eq : x = y := le_antisymm hxy (le_of_not_gt hlt)
        subst hxy_eq
        simp

/-- Convert a sorted list of breakpoints `z` and a cover builder into a finite list of entries. -/
private noncomputable def entriesOfBreakpoints (z : List ℝ) (mkCover : ℝ → List ℝ) :
    List (ℝ × List ℝ) := by
  classical
  exact match z with
  | [] => []
  | [_] => []
  | x :: y :: rest =>
    (if x < y then [(y - x, mkCover ((x + y) / 2))] else []) ++
      entriesOfBreakpoints (y :: rest) mkCover

private lemma entriesOfBreakpoints_nonneg (z : List ℝ) (mkCover : ℝ → List ℝ) :
    ∀ e ∈ entriesOfBreakpoints z mkCover, 0 ≤ e.1 := by
  classical
  induction z with
  | nil => simp [entriesOfBreakpoints]
  | cons x rest ih =>
    cases rest with
    | nil => simp [entriesOfBreakpoints]
    | cons y rest' =>
      intro e he
      unfold entriesOfBreakpoints at he
      rw [List.mem_append] at he
      rcases he with h1 | h2
      · by_cases hlt : x < y
        · simp [hlt] at h1; rw [h1]; linarith
        · simp [hlt] at h1
      · exact ih e h2

private lemma entriesOfBreakpoints_sum (mkCover : ℝ → List ℝ) :
    ∀ (z : List ℝ) (hne : z ≠ []), z.Pairwise (· ≤ ·) →
      ((entriesOfBreakpoints z mkCover).map Prod.fst).sum = z.getLast hne - z.head hne := by
  classical
  intro z
  induction z with
  | nil => intro hne; exact False.elim (hne rfl)
  | cons x rest ih =>
    cases rest with
    | nil => intro _ _; simp [entriesOfBreakpoints]
    | cons y rest' =>
      intro _ hpw
      have hxy : x ≤ y := (List.pairwise_cons.mp hpw).1 y (by simp)
      have hpw' : (y :: rest').Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
      have hih := ih (List.cons_ne_nil y rest') hpw'
      unfold entriesOfBreakpoints
      rw [List.map_append, List.sum_append, hih]
      simp only [List.getLast_cons (List.cons_ne_nil y rest'), List.head_cons] at hih ⊢
      by_cases hlt : x < y
      · simp [hlt]
      · have hxy_eq : x = y := le_antisymm hxy (le_of_not_gt hlt)
        simp [hxy_eq]

private lemma entriesOfBreakpoints_mem (mkCover : ℝ → List ℝ) :
    ∀ (z : List ℝ) (hne : z ≠ []), z.Pairwise (· ≤ ·) →
      ∀ e ∈ entriesOfBreakpoints z mkCover,
        ∃ m : ℝ, z.head hne < m ∧ m < z.getLast hne ∧ e.2 = mkCover m := by
  classical
  intro z
  induction z with
  | nil => intro hne; exact False.elim (hne rfl)
  | cons x rest ih =>
    cases rest with
    | nil => intro _ _; simp [entriesOfBreakpoints]
    | cons y rest' =>
      intro _ hpw e he
      have hxy : x ≤ y := (List.pairwise_cons.mp hpw).1 y (by simp)
      have hpw' : (y :: rest').Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
      have hyL : y ≤ (y :: rest').getLast (List.cons_ne_nil y rest') := by
        have hmem := List.getLast_mem (List.cons_ne_nil y rest')
        rcases List.mem_cons.mp hmem with h | h
        · exact le_of_eq h.symm
        · exact (List.pairwise_cons.mp hpw').1 _ h
      unfold entriesOfBreakpoints at he
      rw [List.mem_append] at he
      rcases he with h1 | h2
      · by_cases hlt : x < y
        · simp only [hlt, ite_true, List.mem_singleton] at h1
          refine ⟨(x + y) / 2, ?_, ?_, by rw [h1]⟩
          · simp only [List.head_cons]; linarith
          · simp only [List.getLast_cons (List.cons_ne_nil y rest')]; linarith
        · simp [hlt] at h1
      · obtain ⟨m, hm1, hm2, hmeq⟩ := ih (List.cons_ne_nil y rest') hpw' e h2
        refine ⟨m, ?_, ?_, hmeq⟩
        · simp only [List.head_cons] at hm1 ⊢; linarith
        · simpa only [List.getLast_cons (List.cons_ne_nil y rest')] using hm2

open Classical in
private lemma entriesOfBreakpoints_exp_indicator {K : ℕ} {r : ℝ} {j : Fin K}
    (z : List ℝ) (mkCover : ℝ → List ℝ) (P : ℝ → Prop)
    (hcount : ∀ m, (bucketCount K r j (mkCover m) : ℝ) = if P m then 1 else 0) :
    ((entriesOfBreakpoints z mkCover).map fun e => e.1 * (bucketCount K r j e.2 : ℝ)).sum =
      subintervalSum z P := by
  induction z with
  | nil => simp [entriesOfBreakpoints, subintervalSum]
  | cons x rest ih =>
    cases rest with
    | nil => simp [entriesOfBreakpoints, subintervalSum]
    | cons y rest' =>
      unfold entriesOfBreakpoints subintervalSum
      rw [List.map_append, List.sum_append, ih]
      congr 1
      by_cases hlt : x < y
      · by_cases hP : P ((x + y) / 2) <;> simp [hlt, hcount, hP]
      · simp [hlt]

private lemma entriesOfBreakpoints_exp_pair (z : List ℝ) (f₁ f₂ : ℝ → ℝ) (K : ℕ) (r : ℝ)
    (j : Fin K) :
    ((entriesOfBreakpoints z (fun m => [f₁ m, f₂ m])).map
      fun e => e.1 * (bucketCount K r j e.2 : ℝ)).sum =
      subintervalSum z (fun m => inBucket K r j (f₁ m)) +
      subintervalSum z (fun m => inBucket K r j (f₂ m)) := by
  classical
  induction z with
  | nil => simp [entriesOfBreakpoints, subintervalSum]
  | cons x rest ih =>
    cases rest with
    | nil => simp [entriesOfBreakpoints, subintervalSum]
    | cons y rest' =>
      unfold entriesOfBreakpoints subintervalSum
      rw [List.map_append, List.sum_append, ih]
      by_cases hlt : x < y
      · by_cases h1 : inBucket K r j (f₁ ((x + y) / 2)) <;>
        by_cases h2 : inBucket K r j (f₂ ((x + y) / 2)) <;>
        simp [hlt, bucketCount_pair, h1, h2] <;> ring
      · simp [hlt]

/-- Helper: build sorted list of reals containing `u`, `v`, and every `t ∈ pts` with `u < t < v`. -/
private noncomputable def makeSortedGrid (u v : ℝ) (pts : List ℝ) : List ℝ := by
  classical
  exact (u :: v :: pts.filter (fun t => decide (u < t ∧ t < v))).mergeSort
    (fun a b => decide (a ≤ b))

private lemma makeSortedGrid_spec {u v : ℝ} (huv : u ≤ v) (pts : List ℝ) :
    let z := makeSortedGrid u v pts
    ∃ hne : z ≠ [],
      z.Pairwise (· ≤ ·) ∧
      z.head hne = u ∧
      z.getLast hne = v ∧
      ∀ t ∈ pts, u < t → t < v → t ∈ z := by
  classical
  intro z
  let raw := u :: v :: pts.filter (fun t => decide (u < t ∧ t < v))
  have hperm : z.Perm raw := List.mergeSort_perm raw _
  have hne : z ≠ [] := by
    intro h0; have := hperm.length_eq; simp [h0, raw] at this
  have hpw_bool : z.Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        rw [Bool.or_eq_true]
        rcases le_total a b with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h)) raw
  have hpw : z.Pairwise (· ≤ ·) :=
    hpw_bool.imp fun h => of_decide_eq_true h
  have hmem_iff : ∀ x, x ∈ z ↔ x ∈ raw := fun x => hperm.mem_iff
  have hall_bounds : ∀ x ∈ z, u ≤ x ∧ x ≤ v := by
    intro x hx
    rw [hmem_iff] at hx
    simp only [raw, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hx
    rcases hx with rfl | rfl | ⟨_, h1, h2⟩ <;> constructor <;> linarith
  have hu_mem : u ∈ z := (hmem_iff u).mpr (by simp [raw])
  have hv_mem : v ∈ z := (hmem_iff v).mpr (by simp [raw])
  have hhead : z.head hne = u := by
    have hle1 : u ≤ z.head hne := (hall_bounds _ (List.head_mem hne)).1
    have hle2 : z.head hne ≤ u := by
      have hhead_le : ∀ (l : List ℝ) (hl : l ≠ []), l.Pairwise (· ≤ ·) → u ∈ l → l.head hl ≤ u := by
        intro l
        cases l with
        | nil => intro hl; exact False.elim (hl rfl)
        | cons a t =>
          intro _ hpwl hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact le_rfl
          · exact (List.pairwise_cons.mp hpwl).1 u hu'
      exact hhead_le z hne hpw hu_mem
    linarith
  have hlast : z.getLast hne = v := by
    have hle1 : z.getLast hne ≤ v := (hall_bounds _ (List.getLast_mem hne)).2
    have hle2 : v ≤ z.getLast hne := by
      have hge_all : ∀ (l : List ℝ) (hl : l ≠ []), l.Pairwise (· ≤ ·) →
          ∀ x ∈ l, x ≤ l.getLast hl := by
        intro l
        induction l with
        | nil => intro hl; exact False.elim (hl rfl)
        | cons a t iht =>
          cases t with
          | nil => intro _ _ x hx; simp at hx; subst hx; simp
          | cons b t' =>
            intro _ hpwl x hx
            simp only [List.getLast_cons (List.cons_ne_nil b t')]
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact (List.pairwise_cons.mp hpwl).1 _ (List.getLast_mem (List.cons_ne_nil b t'))
            · exact iht (List.cons_ne_nil b t') (List.pairwise_cons.mp hpwl).2 x hx'
      exact hge_all z hne hpw v hv_mem
    linarith
  refine ⟨hne, hpw, hhead, hlast, ?_⟩
  intro t ht h0 h1
  rw [hmem_iff]
  simp [raw, ht, h0, h1]

/-- Exact affine discretization for a single uniform ball on `[a, b]` (`0 ≤ a < b ≤ r`). -/
private lemma dist_of_affine_single {V : Type*} {T : SimpleGraph V} {K : ℕ} (hK : 1 ≤ K)
    {r a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbr : b ≤ r)
    (hcov : ∀ x : ℝ, a < x → x < b → RealCovers T [x]) :
    ∃ d : CoverDist T K r 1, ∀ j : Fin K, bucketExp d j = unifBucket K r a b j := by
  have hr_pos : 0 < r := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let pts : List ℝ := (List.range (K + 1)).map fun (k : ℕ) => ((k : ℝ) * (r / K) - a) / (b - a)
  let z := makeSortedGrid 0 1 pts
  obtain ⟨hne, hpw, hhead, hlast, hpts_mem⟩ := makeSortedGrid_spec (by norm_num : (0 : ℝ) ≤ 1) pts
  let f : ℝ → ℝ := fun t => a + (b - a) * t
  let es := entriesOfBreakpoints z (fun t => [f t])
  have hsum : (es.map Prod.fst).sum = 1 := by
    rw [entriesOfBreakpoints_sum _ z hne hpw, hhead, hlast, sub_zero]
  refine ⟨⟨es, entriesOfBreakpoints_nonneg z _, hsum, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨m, hm0, hm1, hmeq⟩ := entriesOfBreakpoints_mem _ z hne hpw e he
    rw [hhead] at hm0; rw [hlast] at hm1
    rw [hmeq]
    have hfa : a < f m := by dsimp only [f]; nlinarith
    have hfb : f m < b := by dsimp only [f]; nlinarith
    refine ⟨hcov (f m) hfa hfb, by simp, ?_⟩
    intro x hx; simp at hx; subst hx
    exact ⟨by linarith, by linarith⟩
  · intro j
    unfold bucketExp
    dsimp only
    rw [entriesOfBreakpoints_exp_indicator z (fun t => [f t]) (fun t => inBucket K r j (f t))
      (fun m => bucketCount_singleton K r j (f m))]
    set u := (j : ℝ) * (r / K)
    set v := ((j : ℝ) + 1) * (r / K)
    set s := (u - a) / (b - a)
    set t := (v - a) / (b - a)
    have hjlt : j.1 < K := j.2
    have hs_av : AvoidsStrict s z := by
      apply avoidsStrict_of_mem z hpw
      intro _ h0 h1
      rw [hhead] at h0; rw [hlast] at h1
      apply hpts_mem s _ h0 h1
      rw [List.mem_map]
      exact ⟨j.1, List.mem_range.mpr (show j.1 < K + 1 by omega), rfl⟩
    have ht_av : AvoidsStrict t z := by
      apply avoidsStrict_of_mem z hpw
      intro _ h0 h1
      rw [hhead] at h0; rw [hlast] at h1
      apply hpts_mem t _ h0 h1
      rw [List.mem_map]
      refine ⟨j.1 + 1, List.mem_range.mpr (show j.1 + 1 < K + 1 by omega), ?_⟩
      simp [t, v]
    have hcongr : subintervalSum z (fun m => inBucket K r j (f m)) =
        subintervalSum z (fun m => s < m ∧ m < t) := by
      have haux : ∀ (l : List ℝ), AvoidsStrict s l → AvoidsStrict t l →
          subintervalSum l (fun m => inBucket K r j (f m)) =
            subintervalSum l (fun m => s < m ∧ m < t) := by
        intro l
        induction l with
        | nil => intro _ _; simp [subintervalSum]
        | cons x rest ih =>
          cases rest with
          | nil => intro _ _; simp [subintervalSum]
          | cons y rest' =>
            intro hsl htl
            unfold subintervalSum
            rw [ih hsl.2 htl.2]
            congr 1
            by_cases hlt : x < y
            · have hs_cases : s ≤ x ∨ y ≤ s := by
                by_contra h; push Not at h; exact hsl.1 h
              have hne_s : (x + y) / 2 ≠ s := by rcases hs_cases with h | h <;> linarith
              have hiff : inBucket K r j (f ((x + y) / 2)) ↔ s < (x + y) / 2 ∧ (x + y) / 2 < t := by
                unfold inBucket
                dsimp only [f, s, t, u, v]
                have hba : 0 < b - a := by linarith
                constructor
                · rintro ⟨h1, h2⟩
                  have h1' : s ≤ (x + y) / 2 := (div_le_iff₀ hba).mpr (by linarith)
                  have h2' : (x + y) / 2 < t := (lt_div_iff₀ hba).mpr (by linarith)
                  exact ⟨lt_of_le_of_ne h1' hne_s.symm, h2'⟩
                · rintro ⟨h1, h2⟩
                  have h1' : u < a + (b - a) * ((x + y) / 2) := by
                    have := (div_lt_iff₀ hba).mp h1; linarith
                  have h2' : a + (b - a) * ((x + y) / 2) < v := by
                    have := (lt_div_iff₀ hba).mp h2; linarith
                  exact ⟨le_of_lt h1', h2'⟩
              simp [hlt, hiff]
            · simp [hlt]
      exact haux z hs_av ht_av
    rw [hcongr, subintervalSum_open_interval s t z hne hpw hs_av ht_av, hhead, hlast]
    unfold unifBucket
    have hba : 0 < b - a := by linarith
    have hmin_eq : min (1 : ℝ) t = (min v b - a) / (b - a) := by
      have h1 : (1 : ℝ) = (b - a) / (b - a) := (div_self (ne_of_gt hba)).symm
      rw [h1]; dsimp only [t]
      rw [min_div_div_right (le_of_lt hba), min_comm, min_sub_sub_right]
    have hmax_eq : max (0 : ℝ) s = (max u a - a) / (b - a) := by
      have h0 : (0 : ℝ) = (a - a) / (b - a) := by simp
      rw [h0]; dsimp only [s]
      rw [max_div_div_right (le_of_lt hba), max_comm, max_sub_sub_right]
    rw [hmin_eq, hmax_eq, ← sub_div, sub_sub_sub_cancel_right]
    have h0 : (0 : ℝ) = 0 / (b - a) := by simp
    conv_lhs => rw [h0]
    rw [← max_div_div_right (le_of_lt hba)]

/-- Exact affine discretization for a pair of affine maps `f₁, f₂ : [0, 1] → [0, r]`. -/
private lemma dist_of_affine_pair {V : Type*} {T : SimpleGraph V} {K : ℕ} (hK : 1 ≤ K)
    {r a₁ b₁ a₂ b₂ : ℝ} (ha₁0 : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁r : b₁ ≤ r)
    (ha₂0 : 0 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂r : b₂ ≤ r)
    (dec₁ : Bool)
    (hcov : ∀ t : ℝ, 0 < t → t < 1 →
      RealCovers T [if dec₁ then b₁ - (b₁ - a₁) * t else a₁ + (b₁ - a₁) * t,
                    a₂ + (b₂ - a₂) * t]) :
    ∃ d : CoverDist T K r 2,
      ∀ j : Fin K, bucketExp d j = unifBucket K r a₁ b₁ j + unifBucket K r a₂ b₂ j := by
  have hr_pos : 0 < r := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let f₁ : ℝ → ℝ := fun t => if dec₁ then b₁ - (b₁ - a₁) * t else a₁ + (b₁ - a₁) * t
  let f₂ : ℝ → ℝ := fun t => a₂ + (b₂ - a₂) * t
  let pts₁ : List ℝ := (List.range (K + 1)).map fun (k : ℕ) =>
    if dec₁ then (b₁ - (k : ℝ) * (r / K)) / (b₁ - a₁) else ((k : ℝ) * (r / K) - a₁) / (b₁ - a₁)
  let pts₂ : List ℝ := (List.range (K + 1)).map fun (k : ℕ) => ((k : ℝ) * (r / K) - a₂) / (b₂ - a₂)
  let z := makeSortedGrid 0 1 (pts₁ ++ pts₂)
  obtain ⟨hne, hpw, hhead, hlast, hpts_mem⟩ :=
    makeSortedGrid_spec (by norm_num : (0 : ℝ) ≤ 1) (pts₁ ++ pts₂)
  let es := entriesOfBreakpoints z (fun t => [f₁ t, f₂ t])
  have hsum : (es.map Prod.fst).sum = 1 := by
    rw [entriesOfBreakpoints_sum _ z hne hpw, hhead, hlast, sub_zero]
  refine ⟨⟨es, entriesOfBreakpoints_nonneg z _, hsum, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨m, hm0, hm1, hmeq⟩ := entriesOfBreakpoints_mem _ z hne hpw e he
    rw [hhead] at hm0; rw [hlast] at hm1
    rw [hmeq]
    refine ⟨hcov m hm0 hm1, by simp, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · dsimp only [f₁]
      cases dec₁ <;> simp <;> constructor <;> nlinarith
    · dsimp only [f₂]; constructor <;> nlinarith
  · intro j
    have hjlt : j.1 < K := j.2
    unfold bucketExp
    dsimp only
    rw [entriesOfBreakpoints_exp_pair z f₁ f₂ K r j]
    set u := (j : ℝ) * (r / K)
    set v := ((j : ℝ) + 1) * (r / K)
    have heval_inc : ∀ (a b : ℝ) (hab : a < b)
        (hmem_u : 0 < (u - a) / (b - a) → (u - a) / (b - a) < 1 → (u - a) / (b - a) ∈ z)
        (hmem_v : 0 < (v - a) / (b - a) → (v - a) / (b - a) < 1 → (v - a) / (b - a) ∈ z),
        subintervalSum z (fun m => inBucket K r j (a + (b - a) * m)) = unifBucket K r a b j := by
      intro a b hab hmem_u hmem_v
      set s := (u - a) / (b - a)
      set t := (v - a) / (b - a)
      have hba : 0 < b - a := by linarith
      have hs_av : AvoidsStrict s z :=
        avoidsStrict_of_mem z hpw (fun _ h0 h1 => by rw [hhead] at h0; rw [hlast] at h1; exact hmem_u h0 h1)
      have ht_av : AvoidsStrict t z :=
        avoidsStrict_of_mem z hpw (fun _ h0 h1 => by rw [hhead] at h0; rw [hlast] at h1; exact hmem_v h0 h1)
      have hcongr : ∀ (l : List ℝ), AvoidsStrict s l → AvoidsStrict t l →
          subintervalSum l (fun m => inBucket K r j (a + (b - a) * m)) =
            subintervalSum l (fun m => s < m ∧ m < t) := by
        intro l
        induction l with
        | nil => intro _ _; simp [subintervalSum]
        | cons x rest ih =>
          cases rest with
          | nil => intro _ _; simp [subintervalSum]
          | cons y rest' =>
            intro hsl htl
            unfold subintervalSum
            rw [ih hsl.2 htl.2]
            congr 1
            by_cases hlt : x < y
            · have hs_cases : s ≤ x ∨ y ≤ s := by by_contra h; push Not at h; exact hsl.1 h
              have hne_s : (x + y) / 2 ≠ s := by rcases hs_cases with h | h <;> linarith
              have hiff : inBucket K r j (a + (b - a) * ((x + y) / 2)) ↔
                  s < (x + y) / 2 ∧ (x + y) / 2 < t := by
                unfold inBucket
                constructor
                · rintro ⟨h1, h2⟩
                  have h1' : s ≤ (x + y) / 2 := (div_le_iff₀ hba).mpr (by linarith)
                  have h2' : (x + y) / 2 < t := (lt_div_iff₀ hba).mpr (by linarith)
                  exact ⟨lt_of_le_of_ne h1' hne_s.symm, h2'⟩
                · rintro ⟨h1, h2⟩
                  have h1' : u < a + (b - a) * ((x + y) / 2) := by
                    have := (div_lt_iff₀ hba).mp h1; linarith
                  have h2' : a + (b - a) * ((x + y) / 2) < v := by
                    have := (lt_div_iff₀ hba).mp h2; linarith
                  exact ⟨le_of_lt h1', h2'⟩
              simp [hlt, hiff]
            · simp [hlt]
      rw [hcongr z hs_av ht_av, subintervalSum_open_interval s t z hne hpw hs_av ht_av,
          hhead, hlast]
      unfold unifBucket
      have hmin_eq : min (1 : ℝ) t = (min v b - a) / (b - a) := by
        have h1 : (1 : ℝ) = (b - a) / (b - a) := (div_self (ne_of_gt hba)).symm
        rw [h1]; dsimp only [t]
        rw [min_div_div_right (le_of_lt hba), min_comm, min_sub_sub_right]
      have hmax_eq : max (0 : ℝ) s = (max u a - a) / (b - a) := by
        have h0 : (0 : ℝ) = (a - a) / (b - a) := by simp
        rw [h0]; dsimp only [s]
        rw [max_div_div_right (le_of_lt hba), max_comm, max_sub_sub_right]
      rw [hmin_eq, hmax_eq, ← sub_div, sub_sub_sub_cancel_right]
      have h0 : (0 : ℝ) = 0 / (b - a) := by simp
      conv_lhs => rw [h0]
      rw [← max_div_div_right (le_of_lt hba)]
    have heval_dec : ∀ (a b : ℝ) (hab : a < b)
        (hmem_u : 0 < (b - u) / (b - a) → (b - u) / (b - a) < 1 → (b - u) / (b - a) ∈ z)
        (hmem_v : 0 < (b - v) / (b - a) → (b - v) / (b - a) < 1 → (b - v) / (b - a) ∈ z),
        subintervalSum z (fun m => inBucket K r j (b - (b - a) * m)) = unifBucket K r a b j := by
      intro a b hab hmem_u hmem_v
      set s := (b - v) / (b - a)
      set t := (b - u) / (b - a)
      have hba : 0 < b - a := by linarith
      have hs_av : AvoidsStrict s z :=
        avoidsStrict_of_mem z hpw (fun _ h0 h1 => by rw [hhead] at h0; rw [hlast] at h1; exact hmem_v h0 h1)
      have ht_av : AvoidsStrict t z :=
        avoidsStrict_of_mem z hpw (fun _ h0 h1 => by rw [hhead] at h0; rw [hlast] at h1; exact hmem_u h0 h1)
      have hcongr : ∀ (l : List ℝ), AvoidsStrict s l → AvoidsStrict t l →
          subintervalSum l (fun m => inBucket K r j (b - (b - a) * m)) =
            subintervalSum l (fun m => s < m ∧ m < t) := by
        intro l
        induction l with
        | nil => intro _ _; simp [subintervalSum]
        | cons x rest ih =>
          cases rest with
          | nil => intro _ _; simp [subintervalSum]
          | cons y rest' =>
            intro hsl htl
            unfold subintervalSum
            rw [ih hsl.2 htl.2]
            congr 1
            by_cases hlt : x < y
            · have ht_cases : t ≤ x ∨ y ≤ t := by by_contra h; push Not at h; exact htl.1 h
              have hne_t : (x + y) / 2 ≠ t := by rcases ht_cases with h | h <;> linarith
              have hiff : inBucket K r j (b - (b - a) * ((x + y) / 2)) ↔
                  s < (x + y) / 2 ∧ (x + y) / 2 < t := by
                unfold inBucket
                constructor
                · rintro ⟨h1, h2⟩
                  have h1' : (x + y) / 2 ≤ t := (le_div_iff₀ hba).mpr (by linarith)
                  have h2' : s < (x + y) / 2 := (div_lt_iff₀ hba).mpr (by linarith)
                  exact ⟨h2', lt_of_le_of_ne h1' hne_t⟩
                · rintro ⟨h1, h2⟩
                  have h1' : b - (b - a) * ((x + y) / 2) < v := by
                    have := (div_lt_iff₀ hba).mp h1; linarith
                  have h2' : u < b - (b - a) * ((x + y) / 2) := by
                    have := (lt_div_iff₀ hba).mp h2; linarith
                  exact ⟨le_of_lt h2', h1'⟩
              simp [hlt, hiff]
            · simp [hlt]
      rw [hcongr z hs_av ht_av, subintervalSum_open_interval s t z hne hpw hs_av ht_av,
          hhead, hlast]
      unfold unifBucket
      have hmin_eq : min (1 : ℝ) t = (b - max u a) / (b - a) := by
        have h1 : (1 : ℝ) = (b - a) / (b - a) := (div_self (ne_of_gt hba)).symm
        rw [h1]; dsimp only [t]
        rw [min_div_div_right (le_of_lt hba)]
        congr 1
        rcases le_total u a with h | h
        · rw [max_eq_right h, min_eq_left (by linarith)]
        · rw [max_eq_left h, min_eq_right (by linarith)]
      have hmax_eq : max (0 : ℝ) s = (b - min v b) / (b - a) := by
        have h0 : (0 : ℝ) = (b - b) / (b - a) := by simp
        rw [h0]; dsimp only [s]
        rw [max_div_div_right (le_of_lt hba)]
        congr 1
        rcases le_total v b with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]
        · rw [min_eq_right h, max_eq_left (by linarith)]
      rw [hmin_eq, hmax_eq, ← sub_div]
      have hsub : (b - max u a) - (b - min v b) = min v b - max u a := by ring
      rw [hsub]
      have h0 : (0 : ℝ) = 0 / (b - a) := by simp
      conv_lhs => rw [h0]
      rw [← max_div_div_right (le_of_lt hba)]
    have hf2_eq : subintervalSum z (fun m => inBucket K r j (f₂ m)) = unifBucket K r a₂ b₂ j := by
      apply heval_inc a₂ b₂ hab₂
      · intro h0 h1
        apply hpts_mem _ (List.mem_append_right _ _) h0 h1
        rw [List.mem_map]; exact ⟨j.1, List.mem_range.mpr (show j.1 < K + 1 by omega), rfl⟩
      · intro h0 h1
        apply hpts_mem _ (List.mem_append_right _ _) h0 h1
        rw [List.mem_map]; refine ⟨j.1 + 1, List.mem_range.mpr (show j.1 + 1 < K + 1 by omega), ?_⟩; simp [v]
    have hf1_eq : subintervalSum z (fun m => inBucket K r j (f₁ m)) = unifBucket K r a₁ b₁ j := by
      cases dec₁ with
      | true =>
        dsimp only [f₁]; simp only [ite_true]
        apply heval_dec a₁ b₁ hab₁
        · intro h0 h1
          apply hpts_mem _ (List.mem_append_left _ _) h0 h1
          rw [List.mem_map]; exact ⟨j.1, List.mem_range.mpr (show j.1 < K + 1 by omega), by simp [u]⟩
        · intro h0 h1
          apply hpts_mem _ (List.mem_append_left _ _) h0 h1
          rw [List.mem_map]; exact ⟨j.1 + 1, List.mem_range.mpr (show j.1 + 1 < K + 1 by omega), by simp [v]⟩
      | false =>
        dsimp only [f₁]; simp only [Bool.false_eq_true, ite_false]
        apply heval_inc a₁ b₁ hab₁
        · intro h0 h1
          apply hpts_mem _ (List.mem_append_left _ _) h0 h1
          rw [List.mem_map]; exact ⟨j.1, List.mem_range.mpr (show j.1 < K + 1 by omega), by simp [u]⟩
        · intro h0 h1
          apply hpts_mem _ (List.mem_append_left _ _) h0 h1
          rw [List.mem_map]; exact ⟨j.1 + 1, List.mem_range.mpr (show j.1 + 1 < K + 1 by omega), by simp [v]⟩
    rw [hf1_eq, hf2_eq]

private lemma RealCovers.mono_pair {V : Type*} {T : SimpleGraph V} {x₁ x₂ y₁ y₂ : ℝ}
    (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) (hc : RealCovers T [x₁, x₂]) : RealCovers T [y₁, y₂] := by
  refine RealCovers.mono (rs := [x₁, x₂]) (rs' := [y₁, y₂]) rfl (fun i => ?_) hc
  rcases i with ⟨_ | _ | k, hk⟩
  · exact h1
  · exact h2
  · simp at hk

private lemma RealCovers.mono_single {V : Type*} {T : SimpleGraph V} {x y : ℝ}
    (h : x ≤ y) (hc : RealCovers T [x]) : RealCovers T [y] := by
  refine RealCovers.mono (rs := [x]) (rs' := [y]) rfl (fun i => ?_) hc
  rcases i with ⟨_ | k, hk⟩
  · exact h
  · simp at hk

/-! ### Controlled Distributions: Lemma 4.3, Lemma 4.4, Theorem 4.1 -/

/-- A bucket expectation vector `E` is `(r', δ)`-controlled with moment bound `M`. -/
private def Controlled (K : ℕ) (r r' δ : ℝ) (E : Fin K → ℝ) (M : ℝ) : Prop :=
  ∃ terms : List (ℝ × ℝ),
    (∀ t ∈ terms, 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ t.2 ≤ (1 - δ) * r') ∧
    (∀ j : Fin K, E j ≤ (terms.map fun t => t.1 * unifBucket K r t.2 r' j).sum) ∧
    (terms.map fun t => t.1 * (t.2 + r')).sum ≤ M

/-- Helper for Lemma 4.3, Case 2a (`r' ≤ R₀`). -/
private lemma lemma_4_3_case2a {V : Type*} {T : SimpleGraph V} {K : ℕ} (hK : 1 ≤ K)
    {r r' δ L a : ℝ} (hδ0 : 0 < δ) (hr'0 : 0 < r') (hr'r : r' ≤ r) (ha0 : 0 ≤ a)
    (hL0 : 0 ≤ L) (hL_le : L ≤ 4 * (1 - δ) * r')
    (hm₁_pos : 0 < L / 4 - 3 * a) (hm₂_le : L / 4 + a ≤ (1 - δ) * r')
    (hC2a : r' ≤ L / 2 - 2 * a)
    (h2ball : ∀ x : ℝ, 0 ≤ x → x ≤ L / 4 - 3 * a → RealCovers T [L / 4 - 3 * a - x, L / 4 + a + x]) :
    ∃ d : CoverDist T K r 2, Controlled K r r' δ (bucketExp d) ((1 + 4 * δ) * L) := by
  set m₁ := L / 4 - 3 * a
  set m₂ := L / 4 + a
  set R₀ := L / 2 - 2 * a
  have hm₁_def : m₁ = L / 4 - 3 * a := rfl
  have hm₂_def : m₂ = L / 4 + a := rfl
  have hR₀_def : R₀ = L / 2 - 2 * a := rfl
  have hm₂_lt_r' : m₂ < r' := by nlinarith
  have hR₀_r'_0 : 0 ≤ R₀ - r' := by linarith
  have hR₀_r'_le : R₀ - r' ≤ (1 - δ) * r' := by nlinarith
  have hR₀_r'_lt_m₁ : R₀ - r' < m₁ := by linarith
  obtain ⟨dA, hdA⟩ := dist_of_affine_pair (T := T) hK hR₀_r'_0 hR₀_r'_lt_m₁ (by linarith)
    (by linarith) hm₂_lt_r' hr'r true (fun t ht0 ht1 => by
      simp only [ite_true]
      have h1 : m₁ - (m₁ - (R₀ - r')) * t = L / 4 - 3 * a - (r' - m₂) * t := by ring
      have h2 : m₂ + (r' - m₂) * t = L / 4 + a + (r' - m₂) * t := by ring
      rw [h1, h2]
      exact h2ball ((r' - m₂) * t) (by nlinarith) (by nlinarith))
  by_cases ha_eq0 : a = 0
  · have hm12 : m₁ = m₂ := by linarith
    refine ⟨dA, [((2 * r' - R₀) / (r' - m₁), R₀ - r')], ?_, ?_, ?_⟩
    · intro t ht; simp at ht; subst ht
      exact ⟨div_nonneg (by linarith) (by linarith), hR₀_r'_0, hR₀_r'_le⟩
    · intro j
      simp only [hdA j, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hsp := unifBucket_split (K := K) (r := r) hR₀_r'_lt_m₁ (by linarith : m₁ < r') j
      have hm1_r' : r' - m₁ ≠ 0 := by linarith
      have hmul : (r' - m₁) * (unifBucket K r (R₀ - r') m₁ j + unifBucket K r m₂ r' j) =
          (2 * r' - R₀) * unifBucket K r (R₀ - r') r' j := by
        rw [← hm12]
        have hcoeff : m₁ - (R₀ - r') = r' - m₁ := by linarith
        have hcoeff2 : r' - (R₀ - r') = 2 * r' - R₀ := by ring
        rw [hcoeff, hcoeff2] at hsp
        linarith
      have hdiv := congrArg (· / (r' - m₁)) hmul
      rw [mul_div_cancel_left₀ _ hm1_r', mul_div_right_comm] at hdiv
      exact le_of_eq hdiv
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hm1_r' : r' - m₁ ≠ 0 := by linarith
      have hEq : (2 * r' - R₀) / (r' - m₁) * (R₀ - r' + r') = L := by
        field_simp [hm1_r']; nlinarith
      rw [hEq]; nlinarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq0)
    have hm1_lt_m2 : m₁ < m₂ := by linarith
    obtain ⟨dB, hdB⟩ := dist_of_affine_pair (T := T) hK (le_of_lt hm₁_pos) hm1_lt_m2 (by linarith)
      (by linarith) hm₂_lt_r' hr'r false (fun t ht0 ht1 => by
        simp only [Bool.false_eq_true, ite_false]
        exact (h2ball 0 le_rfl (by linarith)).mono_pair (by nlinarith) (by nlinarith))
    let p : ℝ := 4 * a / (r' - m₁)
    have hrm1_pos : 0 < r' - m₁ := by linarith
    have hp0 : 0 ≤ p := div_nonneg (by linarith) (le_of_lt hrm1_pos)
    have hp1 : p ≤ 1 := (div_le_one hrm1_pos).mpr (by linarith)
    have h1mp : 1 - p = (r' - m₂) / (r' - m₁) := by
      dsimp only [p]; field_simp [ne_of_gt hrm1_pos]; linarith
    refine ⟨CoverDist.mix p hp0 hp1 dB dA,
      [((2 * r' - R₀) / (r' - m₁), R₀ - r'), (4 * a / (r' - m₁), m₂)], ?_, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨div_nonneg (by linarith) (le_of_lt hrm1_pos), hR₀_r'_0, hR₀_r'_le⟩
      · exact ⟨div_nonneg (by linarith) (le_of_lt hrm1_pos), by linarith, hm₂_le⟩
    · intro j
      rw [bucketExp_mix, hdB j, hdA j, h1mp]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hsp1 := unifBucket_split (K := K) (r := r) hR₀_r'_lt_m₁ hm1_lt_m2 j
      have hsp2 := unifBucket_split (K := K) (r := r)
        (lt_trans hR₀_r'_lt_m₁ hm1_lt_m2) hm₂_lt_r' j
      have hm1_r' : r' - m₁ ≠ 0 := ne_of_gt hrm1_pos
      have hsub1 : m₁ - (R₀ - r') = r' - m₂ := by ring
      have hsub2 : m₂ - (R₀ - r') = r' - m₁ := by ring
      have hsub3 : r' - (R₀ - r') = 2 * r' - R₀ := by ring
      have hsub4 : m₂ - m₁ = 4 * a := by ring
      rw [hsub1, hsub2, hsub4] at hsp1
      rw [hsub2, hsub3] at hsp2
      apply le_of_eq
      dsimp only [p]
      apply mul_left_cancel₀ hm1_r'
      have hA : (r' - m₁) * (4 * a / (r' - m₁)) = 4 * a := mul_div_cancel₀ _ hm1_r'
      have hB : (r' - m₁) * ((r' - m₂) / (r' - m₁)) = r' - m₂ := mul_div_cancel₀ _ hm1_r'
      have hC : (r' - m₁) * ((2 * r' - R₀) / (r' - m₁)) = 2 * r' - R₀ := mul_div_cancel₀ _ hm1_r'
      linear_combination hA * (unifBucket K r m₁ m₂ j + unifBucket K r m₂ r' j) +
        hB * (unifBucket K r (R₀ - r') m₁ j + unifBucket K r m₂ r' j) -
        hC * unifBucket K r (R₀ - r') r' j - hA * unifBucket K r m₂ r' j + hsp1 + hsp2
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hm1_r' : r' - m₁ ≠ 0 := ne_of_gt hrm1_pos
      have hEq : (2 * r' - R₀) / (r' - m₁) * (R₀ - r' + r') +
          4 * a / (r' - m₁) * (m₂ + r') = L := by
        field_simp [hm1_r']; ring
      rw [hEq]; nlinarith

/-- Helper for Lemma 4.3, Case 2b-i (`(1-δ)r' < R₀ < r'` and `r'/2 ≤ m₂`). -/
private lemma lemma_4_3_case2bi {V : Type*} {T : SimpleGraph V} {K : ℕ} (hK : 1 ≤ K)
    {r r' δ L a : ℝ} (hδ0 : 0 < δ) (hr'0 : 0 < r') (hr'r : r' ≤ r) (ha0 : 0 ≤ a)
    (hr'_le_L : r' ≤ L) (hm₁_pos : 0 < L / 4 - 3 * a) (hm₂_le : L / 4 + a ≤ (1 - δ) * r')
    (hR₀_gt : (1 - δ) * r' < L / 2 - 2 * a) (hR₀_lt : L / 2 - 2 * a < r')
    (hm2_half : r' / 2 ≤ L / 4 + a)
    (h2ball : ∀ x : ℝ, 0 ≤ x → x ≤ L / 4 - 3 * a → RealCovers T [L / 4 - 3 * a - x, L / 4 + a + x]) :
    ∃ d : CoverDist T K r 2, Controlled K r r' δ (bucketExp d) ((1 + 4 * δ) * L) := by
  set m₁ := L / 4 - 3 * a
  set m₂ := L / 4 + a
  set R₀ := L / 2 - 2 * a
  have hm₁_def : m₁ = L / 4 - 3 * a := rfl
  have hm₂_def : m₂ = L / 4 + a := rfl
  have hR₀_def : R₀ = L / 2 - 2 * a := rfl
  have hm₂_lt_r' : m₂ < r' := by nlinarith
  have hm₂_pos : 0 < m₂ := by linarith
  obtain ⟨dA, hdA⟩ := dist_of_affine_pair (T := T) hK le_rfl hm₁_pos (by linarith)
    (by linarith) hm₂_lt_r' hr'r true (fun t ht0 ht1 => by
      simp only [ite_true]
      exact (h2ball (m₁ * t) (by nlinarith) (by nlinarith)).mono_pair (by nlinarith) (by nlinarith))
  by_cases ha_eq0 : a = 0
  · have hm12 : m₁ = m₂ := by linarith
    refine ⟨dA, [(r' / m₂, 0), ((2 * m₂ - r') / m₂, m₂)], ?_, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨div_nonneg (le_of_lt hr'0) (le_of_lt hm₂_pos), le_rfl, by nlinarith⟩
      · exact ⟨div_nonneg (by linarith) (le_of_lt hm₂_pos), by linarith, hm₂_le⟩
    · intro j
      simp only [hdA j, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hsp := unifBucket_split (K := K) (r := r) hm₂_pos hm₂_lt_r' j
      rw [sub_zero, sub_zero] at hsp
      rw [hm12]
      apply le_of_eq
      apply mul_left_cancel₀ (ne_of_gt hm₂_pos)
      have hA : m₂ * (r' / m₂) = r' := mul_div_cancel₀ _ (ne_of_gt hm₂_pos)
      have hB : m₂ * ((2 * m₂ - r') / m₂) = 2 * m₂ - r' := mul_div_cancel₀ _ (ne_of_gt hm₂_pos)
      linear_combination -hA * unifBucket K r 0 r' j - hB * unifBucket K r m₂ r' j + hsp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hEq : r' / m₂ * (0 + r') + (2 * m₂ - r') / m₂ * (m₂ + r') = 2 * m₂ + r' := by
        field_simp [ne_of_gt hm₂_pos]; ring
      rw [hEq]; nlinarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq0)
    have hm1_lt_m2 : m₁ < m₂ := by linarith
    obtain ⟨dB, hdB⟩ := dist_of_affine_pair (T := T) hK (le_of_lt hm₁_pos) hm1_lt_m2 (by linarith)
      (by linarith) hm₂_lt_r' hr'r false (fun t ht0 ht1 => by
        simp only [Bool.false_eq_true, ite_false]
        exact (h2ball 0 le_rfl (by linarith)).mono_pair (by nlinarith) (by nlinarith))
    let p : ℝ := 4 * a / m₂
    have hp0 : 0 ≤ p := div_nonneg (by linarith) (le_of_lt hm₂_pos)
    have hp1 : p ≤ 1 := (div_le_one hm₂_pos).mpr (by linarith)
    have h1mp : 1 - p = m₁ / m₂ := by
      dsimp only [p]; field_simp [ne_of_gt hm₂_pos]; ring
    refine ⟨CoverDist.mix p hp0 hp1 dB dA,
      [(r' / m₂, 0), ((2 * m₂ - r') / m₂, m₂)], ?_, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨div_nonneg (le_of_lt hr'0) (le_of_lt hm₂_pos), le_rfl, by nlinarith⟩
      · exact ⟨div_nonneg (by linarith) (le_of_lt hm₂_pos), by linarith, hm₂_le⟩
    · intro j
      rw [bucketExp_mix, hdB j, hdA j, h1mp]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hsp1 := unifBucket_split (K := K) (r := r) hm₁_pos hm1_lt_m2 j
      have hsp2 := unifBucket_split (K := K) (r := r) hm₂_pos hm₂_lt_r' j
      have hm21 : m₂ - m₁ = 4 * a := by ring
      rw [sub_zero, sub_zero, hm21] at hsp1
      rw [sub_zero, sub_zero] at hsp2
      apply le_of_eq
      dsimp only [p]
      apply mul_left_cancel₀ (ne_of_gt hm₂_pos)
      have hA : m₂ * (4 * a / m₂) = 4 * a := mul_div_cancel₀ _ (ne_of_gt hm₂_pos)
      have hB : m₂ * (m₁ / m₂) = m₁ := mul_div_cancel₀ _ (ne_of_gt hm₂_pos)
      have hC : m₂ * (r' / m₂) = r' := mul_div_cancel₀ _ (ne_of_gt hm₂_pos)
      have hD : m₂ * ((2 * m₂ - r') / m₂) = 2 * m₂ - r' := mul_div_cancel₀ _ (ne_of_gt hm₂_pos)
      linear_combination hA * (unifBucket K r m₁ m₂ j + unifBucket K r m₂ r' j) +
        hB * (unifBucket K r 0 m₁ j + unifBucket K r m₂ r' j) -
        hC * unifBucket K r 0 r' j - hD * unifBucket K r m₂ r' j + hsp1 + hsp2
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hEq : r' / m₂ * (0 + r') + (2 * m₂ - r') / m₂ * (m₂ + r') = 2 * m₂ + r' := by
        field_simp [ne_of_gt hm₂_pos]; ring
      rw [hEq]; nlinarith

/-- Helper for Lemma 4.3, Case 2b-ii (`(1-δ)r' < R₀ < r'` and `m₂ < r'/2`). -/
private lemma lemma_4_3_case2bii {V : Type*} {T : SimpleGraph V} {K : ℕ} (hK : 1 ≤ K)
    {r r' δ L a : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hr'0 : 0 < r') (hr'r : r' ≤ r)
    (ha0 : 0 ≤ a) (hL0 : 0 ≤ L) (hm₁_pos : 0 < L / 4 - 3 * a)
    (hR₀_gt : (1 - δ) * r' < L / 2 - 2 * a) (hR₀_lt : L / 2 - 2 * a < r')
    (hm2_half : L / 4 + a < r' / 2)
    (h2ball : ∀ x : ℝ, 0 ≤ x → x ≤ L / 4 - 3 * a → RealCovers T [L / 4 - 3 * a - x, L / 4 + a + x]) :
    ∃ d : CoverDist T K r 2, Controlled K r r' δ (bucketExp d) ((1 + 4 * δ) * L) := by
  set m₁ := L / 4 - 3 * a
  set m₂ := L / 4 + a
  set R₀ := L / 2 - 2 * a
  have hm₁_def : m₁ = L / 4 - 3 * a := rfl
  have hm₂_def : m₂ = L / 4 + a := rfl
  have hR₀_def : R₀ = L / 2 - 2 * a := rfl
  have hR₀_sum : m₁ + m₂ = R₀ := by rw [hm₁_def, hm₂_def, hR₀_def]; ring
  have hR₀_pos : 0 < R₀ := by nlinarith
  have hm₂_pos : 0 < m₂ := by linarith
  let lam : ℝ := r' / R₀
  have hlam_gt1 : 1 < lam := (one_lt_div hR₀_pos).mpr hR₀_lt
  have hlam_le : lam ≤ 1 + 2 * δ := by
    dsimp only [lam]; rw [div_le_iff₀ hR₀_pos]; nlinarith
  have hlam_m2_le : lam * m₂ ≤ (1 - δ) * r' := by
    dsimp only [lam]; rw [div_mul_eq_mul_div, div_le_iff₀ hR₀_pos]
    have hsq : (1 / 2 : ℝ) ≤ (1 - δ) ^ 2 := by nlinarith
    have h1 : m₂ < r' / 2 := by rw [hm₂_def]; exact hm2_half
    have h2 : (1 - δ) * r' < R₀ := by rw [hR₀_def]; exact hR₀_gt
    have hA : r' * m₂ ≤ (1 / 2) * r' ^ 2 := by nlinarith
    have hB : (1 - δ) ^ 2 * r' ^ 2 ≤ (1 - δ) * r' * R₀ := by
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt h2) (show 0 ≤ (1 - δ) * r' by nlinarith)
      linarith
    have hC : (1 / 2) * r' ^ 2 ≤ (1 - δ) ^ 2 * r' ^ 2 := by nlinarith
    linarith
  have hlam_m2_lt : lam * m₂ < r' := by nlinarith
  have hlam_R0 : lam * R₀ = r' := div_mul_cancel₀ r' (ne_of_gt hR₀_pos)
  have hlam_sum : lam * m₁ + lam * m₂ = r' := by
    have : lam * (m₁ + m₂) = r' := by rw [hR₀_sum, hlam_R0]
    linarith
  have hlam_m1_pos : 0 < lam * m₁ := mul_pos (by linarith) hm₁_pos
  obtain ⟨dA, hdA⟩ := dist_of_affine_pair (T := T) hK le_rfl hlam_m1_pos (by nlinarith)
    (by positivity) hlam_m2_lt hr'r true (fun t ht0 ht1 => by
      simp only [ite_true]
      have hr'm2 : r' - lam * m₂ = lam * m₁ := by linarith
      refine (h2ball (m₁ * t) (by nlinarith) (by nlinarith)).mono_pair ?_ ?_
      · have hprod : 0 ≤ (lam - 1) * (m₁ * (1 - t)) :=
          mul_nonneg (by linarith) (mul_nonneg (le_of_lt hm₁_pos) (by linarith))
        linarith [hm₁_def]
      · have h1 : m₂ ≤ lam * m₂ := by nlinarith
        have h2 : m₁ * t ≤ (lam * m₁) * t :=
          mul_le_mul_of_nonneg_right (by nlinarith : m₁ ≤ lam * m₁) (le_of_lt ht0)
        rw [hr'm2]
        linarith [hm₂_def])
  by_cases ha_eq0 : a = 0
  · have hm12 : m₁ = m₂ := by linarith
    refine ⟨dA, [(2, 0)], ?_, ?_, ?_⟩
    · intro t ht; simp at ht; subst ht; exact ⟨by positivity, le_rfl, by nlinarith⟩
    · intro j
      simp only [hdA j, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hsp := unifBucket_split (K := K) (r := r) hlam_m1_pos
        (by rw [hm12]; exact hlam_m2_lt) j
      rw [sub_zero, sub_zero] at hsp
      rw [hm12] at hsp ⊢
      have hmid : r' - lam * m₂ = lam * m₂ := by rw [hm12] at hlam_sum; linarith
      have hr'_eq : r' = 2 * (lam * m₂) := by linarith
      have hsp_rw : lam * m₂ * unifBucket K r 0 (lam * m₂) j +
          lam * m₂ * unifBucket K r (lam * m₂) r' j =
          2 * (lam * m₂) * unifBucket K r 0 r' j := by
        linear_combination hsp - hmid * unifBucket K r (lam * m₂) r' j +
          hr'_eq * unifBucket K r 0 r' j
      have hlm_ne : lam * m₂ ≠ 0 := ne_of_gt (mul_pos (by linarith) hm₂_pos)
      apply le_of_eq
      exact mul_left_cancel₀ hlm_ne (by linear_combination hsp_rw)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
      have h2r' : 2 * r' = lam * L := by
        have : 2 * R₀ = L := by rw [hR₀_def, ha_eq0]; ring
        nlinarith
      nlinarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq0)
    have hm1_lt_m2 : m₁ < m₂ := by linarith
    have hlam_m12 : lam * m₁ < lam * m₂ := mul_lt_mul_of_pos_left hm1_lt_m2 (by linarith)
    obtain ⟨dB, hdB⟩ := dist_of_affine_pair (T := T) hK (le_of_lt hlam_m1_pos)
      hlam_m12 (by linarith) (by positivity) hlam_m2_lt hr'r false (fun t ht0 ht1 => by
        simp only [Bool.false_eq_true, ite_false]
        refine (h2ball 0 le_rfl (by linarith)).mono_pair ?_ ?_
        · have h1 : m₁ ≤ lam * m₁ := by nlinarith only [hlam_gt1, hm₁_pos]
          have h2 : 0 ≤ (lam * m₂ - lam * m₁) * t := by nlinarith only [hlam_m12, ht0]
          linarith [hm₁_def]
        · have h1 : m₂ ≤ lam * m₂ := by nlinarith only [hlam_gt1, hm₂_pos]
          have h2 : 0 ≤ (r' - lam * m₂) * t := by nlinarith only [hlam_m2_lt, ht0]
          linarith [hm₂_def])
    let p : ℝ := 4 * a / m₂
    have hp0 : 0 ≤ p := div_nonneg (by linarith) (le_of_lt hm₂_pos)
    have hp1 : p ≤ 1 := (div_le_one hm₂_pos).mpr (by linarith)
    have h1mp : 1 - p = m₁ / m₂ := by
      dsimp only [p]; field_simp [ne_of_gt hm₂_pos]; ring
    refine ⟨CoverDist.mix p hp0 hp1 dB dA,
      [(R₀ / m₂, 0), (4 * a / m₂, lam * m₂)], ?_, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨div_nonneg (le_of_lt hR₀_pos) (le_of_lt hm₂_pos), le_rfl,
          by nlinarith only [hδ1, hr'0]⟩
      · exact ⟨div_nonneg (by linarith) (le_of_lt hm₂_pos), by positivity, hlam_m2_le⟩
    · intro j
      rw [bucketExp_mix, hdB j, hdA j, h1mp]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hsp1 := unifBucket_split (K := K) (r := r) hlam_m1_pos hlam_m12 j
      have hsp2 := unifBucket_split (K := K) (r := r)
        (lt_trans hlam_m1_pos hlam_m12) hlam_m2_lt j
      rw [sub_zero, sub_zero] at hsp1
      rw [sub_zero, sub_zero] at hsp2
      have hdiff1 : lam * m₂ - lam * m₁ = lam * (4 * a) := by
        have : m₂ - m₁ = 4 * a := by rw [hm₁_def, hm₂_def]; ring
        linear_combination lam * this
      have hdiff2 : r' - lam * m₂ = lam * m₁ := by linarith
      rw [hdiff1] at hsp1
      rw [hdiff2] at hsp2
      have hlm2_ne : lam * m₂ ≠ 0 := ne_of_gt (mul_pos (by linarith) hm₂_pos)
      apply le_of_eq
      dsimp only [p]
      apply mul_left_cancel₀ hlm2_ne
      have hA : (lam * m₂) * (4 * a / m₂) = lam * (4 * a) := by field_simp [ne_of_gt hm₂_pos]
      have hB : (lam * m₂) * (m₁ / m₂) = lam * m₁ := by field_simp [ne_of_gt hm₂_pos]
      have hC : (lam * m₂) * (R₀ / m₂) = r' := by field_simp [ne_of_gt hm₂_pos]; exact hlam_R0
      linear_combination hA * (unifBucket K r (lam * m₁) (lam * m₂) j +
          unifBucket K r (lam * m₂) r' j) +
        hB * (unifBucket K r 0 (lam * m₁) j + unifBucket K r (lam * m₂) r' j) -
        hC * unifBucket K r 0 r' j - hA * unifBucket K r (lam * m₂) r' j + hsp1 + hsp2
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
      have hEq : R₀ / m₂ * r' + 4 * a / m₂ * (lam * m₂ + r') = lam * L := by
        field_simp [ne_of_gt hm₂_pos]
        have : r' = lam * R₀ := hlam_R0.symm
        rw [this]; ring
      rw [hEq]; nlinarith only [hlam_le, hδ0, hL0]

/-- Lemma 4.3 (Norin–Turcotte): an `ℓ`-minimal tree with `2(1-2δ)r' ≤ ℓ ≤ 2(1-δ)r'`
admits an `(r', δ)`-controlled cover distribution with at most 2 balls and moment `≤ (1+4δ)|T|`. -/
private lemma lemma_4_3 {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {K : ℕ} (hK : 1 ≤ K)
    {r r' δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hr'0 : 0 < r') (hr'r : r' ≤ r)
    {ℓ : ℕ} (hℓ_lo : 2 * (1 - 2 * δ) * r' ≤ (ℓ : ℝ))
    (hℓ_hi : (ℓ : ℝ) ≤ 2 * (1 - δ) * r')
    (hmin : IsMinimalTree hT ℓ) :
    ∃ d : CoverDist T K r 2, Controlled K r r' δ (bucketExp d) ((1 + 4 * δ) * (treeSize V : ℝ)) := by
  obtain ⟨a, ha0, ha_ell, ha_12, h1ball, h2ball⟩ := lemma_3_3 hT hmin
  set L : ℝ := (treeSize V : ℝ)
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hL_ge_ell : (ℓ : ℝ) ≤ L := by dsimp only [L]; exact_mod_cast hmin.1
  have hL_le_2ell : L ≤ 2 * (ℓ : ℝ) := by dsimp only [L]; exact_mod_cast isMinimalTree_le_two_mul hT hmin
  have hr'_le_L : r' ≤ L := by nlinarith
  have hm₂_le : L / 4 + a ≤ (1 - δ) * r' := by linarith
  by_cases hC1 : L / 2 - 2 * a ≤ (1 - δ) * r'
  · have hR₀0 : 0 ≤ L / 2 - 2 * a := by linarith
    have hR₀_lt : L / 2 - 2 * a < r' := by nlinarith
    obtain ⟨d1, hd1⟩ := dist_of_affine_single (T := T) hK hR₀0 hR₀_lt hr'r (fun x hx _ =>
      h1ball.mono_single (le_of_lt hx))
    refine ⟨d1.weaken (by omega), [(1, L / 2 - 2 * a)], ?_, ?_, ?_⟩
    · intro t ht; simp at ht; subst ht; exact ⟨by positivity, hR₀0, hC1⟩
    · intro j
      change bucketExp d1 j ≤ _
      simp [hd1 j]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
      nlinarith
  · push Not at hC1
    have hm₁_pos : 0 < L / 4 - 3 * a := by linarith
    by_cases hC2a : r' ≤ L / 2 - 2 * a
    · exact lemma_4_3_case2a hK hδ0 hr'0 hr'r ha0 hL0 (by linarith) hm₁_pos hm₂_le hC2a h2ball
    · push Not at hC2a
      by_cases hm2_half : r' / 2 ≤ L / 4 + a
      · exact lemma_4_3_case2bi hK hδ0 hr'0 hr'r ha0 hr'_le_L hm₁_pos hm₂_le hC1 hC2a hm2_half h2ball
      · push Not at hm2_half
        exact lemma_4_3_case2bii hK hδ0 hδ1 hr'0 hr'r ha0 hL0 hm₁_pos hC1 hC2a hm2_half h2ball

/-- Lemma 4.4 (Norin–Turcotte): for any tree `T`, `0 < δ ≤ 1/4`, and `2 / δ ≤ r' ≤ r`, there exists
an `(r', δ)`-controlled distribution with ball count `≤ 2 * |T| / r' + 1` and moment
`≤ (1 + 4δ)|T| + 2r'`. -/
private lemma lemma_4_4 {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {K : ℕ} (hK : 1 ≤ K)
    {r r' δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hr'_ge : 2 / δ ≤ r') (hr'r : r' ≤ r) :
    ∃ (B : ℕ) (d : CoverDist T K r B),
      (B : ℝ) ≤ 2 * (treeSize V : ℝ) / r' + 1 ∧
      Controlled K r r' δ (bucketExp d) ((1 + 4 * δ) * (treeSize V : ℝ) + 2 * r') := by
  have hr'0 : 0 < r' := lt_of_lt_of_le (div_pos (by norm_num) hδ0) hr'_ge
  let ℓ : ℕ := ⌈2 * (1 - 2 * δ) * r'⌉₊
  have hℓ_lo : 2 * (1 - 2 * δ) * r' ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hℓ_hi : (ℓ : ℝ) ≤ 2 * (1 - δ) * r' := by
    have hlt : (ℓ : ℝ) < 2 * (1 - 2 * δ) * r' + 1 := Nat.ceil_lt_add_one (by nlinarith)
    have h2 : 2 ≤ r' * δ := (div_le_iff₀ hδ0).mp hr'_ge
    linarith
  have hℓ_pos : 1 ≤ ℓ := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by
      have h2 : 2 ≤ r' * δ := (div_le_iff₀ hδ0).mp hr'_ge
      nlinarith
    exact_mod_cast h1
  obtain ⟨S₀, L, hS₀, hS₀_lt, hL_min, hcov, hsum_sz⟩ := exists_minimal_decomp hT hℓ_pos
  have hS₀_cover : ∀ x : ℝ, (1 - δ) * r' < x → x < r' →
      RealCovers (T.induce (S₀ : Set V)) [x] := by
    intro x hx _
    refine (lemma_3_1 (isSubtree_induce_isTree hT hS₀)).mono_single ?_
    have hsz : treeSize (S₀ : Set V) = S₀.card - 1 := by
      unfold treeSize; exact congrArg (· - 1) (Fintype.card_coe S₀)
    rw [hsz]
    have hltR : ((S₀.card - 1 : ℕ) : ℝ) < (ℓ : ℝ) := by exact_mod_cast hS₀_lt
    linarith
  obtain ⟨d₀, hd₀⟩ := dist_of_affine_single (T := T.induce (S₀ : Set V)) hK
    (by nlinarith) (by nlinarith) hr'r hS₀_cover
  have hL_dists : ∀ S ∈ L, ∃ (hS : IsSubtree hT S) (d : CoverDist (T.induce (S : Set V)) K r 2),
      Controlled K r r' δ (bucketExp d) ((1 + 4 * δ) * ((S.card - 1 : ℕ) : ℝ)) := by
    intro S hSmem
    obtain ⟨hS, hmin⟩ := hL_min S hSmem
    obtain ⟨d, hctrl⟩ := lemma_4_3 (isSubtree_induce_isTree hT hS) hK hδ0 hδ1 hr'0 hr'r
      hℓ_lo hℓ_hi hmin
    have hsz : treeSize (S : Set V) = S.card - 1 := by
      unfold treeSize; exact congrArg (· - 1) (Fintype.card_coe S)
    rw [hsz] at hctrl
    exact ⟨hS, d, hctrl⟩
  have hbuild : ∀ (Ms : List (Finset V)),
      (∀ S ∈ Ms, ∃ (hS : IsSubtree hT S) (d : CoverDist (T.induce (S : Set V)) K r 2),
        Controlled K r r' δ (bucketExp d) ((1 + 4 * δ) * ((S.card - 1 : ℕ) : ℝ))) →
      ∃ (ps : List (SubtreePiece hT K r)) (terms : List (ℝ × ℝ)),
        (ps.map SubtreePiece.verts) = Ms ∧
        (ps.map SubtreePiece.bound).sum = 2 * Ms.length ∧
        (∀ t ∈ terms, 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ t.2 ≤ (1 - δ) * r') ∧
        (∀ j : Fin K, (ps.map fun p => bucketExp p.dist j).sum ≤
          (terms.map fun t => t.1 * unifBucket K r t.2 r' j).sum) ∧
        (terms.map fun t => t.1 * (t.2 + r')).sum ≤
          (1 + 4 * δ) * (((Ms.map fun S => (S.card - 1 : ℕ)).sum : ℕ) : ℝ) := by
    intro Ms
    induction Ms with
    | nil =>
      intro _
      exact ⟨[], [], rfl, by simp, by simp, by simp, by simp⟩
    | cons S rest ih =>
      intro hMs
      obtain ⟨hS, d, terms₁, ht1_nn, ht1_exp, ht1_mom⟩ := hMs S (List.mem_cons_self ..)
      obtain ⟨ps', terms₂, hps_eq, hps_B, ht2_nn, ht2_exp, ht2_mom⟩ :=
        ih (fun S' hS' => hMs S' (List.mem_cons_of_mem S hS'))
      refine ⟨⟨S, hS, 2, d⟩ :: ps', terms₁ ++ terms₂, by simp [hps_eq], ?_, ?_, ?_, ?_⟩
      · simp [hps_B]; omega
      · intro t ht
        rw [List.mem_append] at ht
        rcases ht with h | h
        · exact ht1_nn t h
        · exact ht2_nn t h
      · intro j
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        linarith [ht1_exp j, ht2_exp j]
      · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, Nat.cast_add]
        linarith
  obtain ⟨ps, terms, hps_eq, hps_B, ht_nn, ht_exp, ht_mom⟩ := hbuild L hL_dists
  let allPieces : List (SubtreePiece hT K r) := ⟨S₀, hS₀, 1, d₀⟩ :: ps
  have hall_cov : ∀ v : V, ∃ p ∈ allPieces, v ∈ p.verts := by
    intro v
    rcases hcov v with hv0 | ⟨S, hSL, hvS⟩
    · exact ⟨⟨S₀, hS₀, 1, d₀⟩, List.mem_cons_self .., hv0⟩
    · rw [← hps_eq, List.mem_map] at hSL
      rcases hSL with ⟨p, hp, rfl⟩
      exact ⟨p, List.mem_cons_of_mem _ hp, hvS⟩
  obtain ⟨d, hd_exp⟩ := exists_prodSubtrees hT allPieces hall_cov
  refine ⟨(allPieces.map SubtreePiece.bound).sum, d, ?_, (1, (1 - δ) * r') :: terms, ?_, ?_, ?_⟩
  · have hL_len : L.length * ℓ ≤ treeSize V := by
      have hge : ∀ S ∈ L, ℓ ≤ S.card - 1 := by
        intro S hSmem
        obtain ⟨hS, hmin⟩ := hL_min S hSmem
        have hsz := hmin.1
        unfold treeSize at hsz
        have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
        rw [hcard] at hsz; exact hsz
      have h1_aux : ∀ Ms : List (Finset V), (∀ S ∈ Ms, ℓ ≤ S.card - 1) →
          Ms.length * ℓ ≤ (Ms.map fun S => S.card - 1).sum := by
        intro Ms
        induction Ms with
        | nil => intro _; simp
        | cons S rest ih =>
          intro hMs
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have ha := hMs S (List.mem_cons_self ..)
          have hb := ih (fun S' h' => hMs S' (List.mem_cons_of_mem _ h'))
          nlinarith
      have h1 := h1_aux L hge
      omega
    have hB_eq : (allPieces.map SubtreePiece.bound).sum = 1 + 2 * L.length := by
      simp [allPieces, hps_B]
    rw [hB_eq, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    have hlenR : (L.length : ℝ) * (ℓ : ℝ) ≤ (treeSize V : ℝ) := by exact_mod_cast hL_len
    have hℓ_ge_r' : r' ≤ (ℓ : ℝ) := by nlinarith
    have hlen_r' : (L.length : ℝ) * r' ≤ (treeSize V : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hℓ_ge_r' (Nat.cast_nonneg _)) hlenR
    have hdiv : (L.length : ℝ) ≤ (treeSize V : ℝ) / r' := (le_div_iff₀ hr'0).mpr hlen_r'
    have h2div : 2 * ((treeSize V : ℝ) / r') = 2 * (treeSize V : ℝ) / r' := by ring
    linarith
  · intro t ht
    rw [List.mem_cons] at ht
    rcases ht with rfl | ht'
    · exact ⟨by positivity, by nlinarith, le_rfl⟩
    · exact ht_nn t ht'
  · intro j
    rw [hd_exp j]
    simp only [allPieces, List.map_cons, List.sum_cons, hd₀ j, one_mul]
    linarith [ht_exp j]
  · simp only [List.map_cons, List.sum_cons, one_mul]
    have hsumR : ((S₀.card - 1 : ℕ) : ℝ) + (((L.map fun S => (S.card - 1 : ℕ)).sum : ℕ) : ℝ) =
        (treeSize V : ℝ) := by exact_mod_cast hsum_sz
    have hS₀_nn : (0 : ℝ) ≤ ((S₀.card - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

/-! ### Step-function density helpers and Theorem 4.1 (Water-Filling) -/

private noncomputable def evalBoxes (boxes : List (ℝ × ℝ × ℝ)) (x : ℝ) : ℝ := by
  classical
  exact (boxes.map fun b => if b.2.1 ≤ x ∧ x ≤ b.2.2 then b.1 else 0).sum

private lemma step_integral_le_of_eval_le (boxes : List (ℝ × ℝ × ℝ))
    (_hboxes : ∀ b ∈ boxes, 0 ≤ b.1 ∧ b.2.1 ≤ b.2.2)
    {u v C : ℝ} (huv : u < v)
    (heval : ∀ x : ℝ, u < x → x < v → evalBoxes boxes x ≤ C) :
    (boxes.map fun b => b.1 * max 0 (min v b.2.2 - max u b.2.1)).sum ≤ C * (v - u) := by
  classical
  let pts : List ℝ := boxes.flatMap fun b => [b.2.1, b.2.2]
  let z := makeSortedGrid u v pts
  obtain ⟨hne, hpw, hhead, hlast, hpts_mem⟩ := makeSortedGrid_spec (le_of_lt huv) pts
  have hall : ∀ x ∈ z, u ≤ x ∧ x ≤ v := by
    intro x hx
    have hge_all : ∀ (l : List ℝ) (hl : l ≠ []), l.Pairwise (· ≤ ·) →
        ∀ w ∈ l, l.head hl ≤ w ∧ w ≤ l.getLast hl := by
      intro l; induction l with
      | nil => intro hl; exact False.elim (hl rfl)
      | cons a t iht =>
        cases t with
        | nil => intro _ _ w hw; simp at hw; subst hw; simp
        | cons b t' =>
          intro _ hpwl w hw
          have hab : a ≤ b := (List.pairwise_cons.mp hpwl).1 b (by simp)
          simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b t')]
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨le_rfl, (List.pairwise_cons.mp hpwl).1 _ (List.getLast_mem (List.cons_ne_nil b t'))⟩
          · obtain ⟨h1, h2⟩ := iht (List.cons_ne_nil b t') (List.pairwise_cons.mp hpwl).2 w hw'
            exact ⟨le_trans hab (by simpa using h1), h2⟩
    have := hge_all z hne hpw x hx
    rwa [hhead, hlast] at this
  have hav_box : ∀ b ∈ boxes, AvoidsStrict b.2.1 z ∧ AvoidsStrict b.2.2 z := by
    intro b hb
    constructor
    · apply avoidsStrict_of_mem z hpw
      intro _ h0 h1; rw [hhead] at h0; rw [hlast] at h1
      exact hpts_mem b.2.1 (List.mem_flatMap.mpr ⟨b, hb, by simp⟩) h0 h1
    · apply avoidsStrict_of_mem z hpw
      intro _ h0 h1; rw [hhead] at h0; rw [hlast] at h1
      exact hpts_mem b.2.2 (List.mem_flatMap.mpr ⟨b, hb, by simp⟩) h0 h1
  have hbox_eq : ∀ b ∈ boxes,
      max 0 (min v b.2.2 - max u b.2.1) = subintervalSum z (fun m => b.2.1 ≤ m ∧ m ≤ b.2.2) := by
    intro b hb
    obtain ⟨hav1, hav2⟩ := hav_box b hb
    have h1 := subintervalSum_open_interval b.2.1 b.2.2 z hne hpw hav1 hav2
    rw [hhead, hlast] at h1
    rw [← h1]
    have haux : ∀ (l : List ℝ), AvoidsStrict b.2.1 l → AvoidsStrict b.2.2 l →
        subintervalSum l (fun m => b.2.1 < m ∧ m < b.2.2) =
          subintervalSum l (fun m => b.2.1 ≤ m ∧ m ≤ b.2.2) := by
      intro l; induction l with
      | nil => intro _ _; simp [subintervalSum]
      | cons x rest ih =>
        cases rest with
        | nil => intro _ _; simp [subintervalSum]
        | cons y rest' =>
          intro h1l h2l
          unfold subintervalSum
          rw [ih h1l.2 h2l.2]
          congr 1
          by_cases hlt : x < y
          · have h1c : b.2.1 ≤ x ∨ y ≤ b.2.1 := by by_contra h; push Not at h; exact h1l.1 h
            have h2c : b.2.2 ≤ x ∨ y ≤ b.2.2 := by by_contra h; push Not at h; exact h2l.1 h
            have hiff : (b.2.1 < (x + y) / 2 ∧ (x + y) / 2 < b.2.2) ↔
                (b.2.1 ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ b.2.2) := by
              constructor
              · rintro ⟨a, b⟩; exact ⟨le_of_lt a, le_of_lt b⟩
              · rintro ⟨a, b⟩; rcases h1c with h1' | h1' <;> rcases h2c with h2' | h2' <;>
                  exact ⟨by linarith, by linarith⟩
            simp [hlt, hiff]
          · simp [hlt]
    exact haux z hav1 hav2
  have hsum_eq : (boxes.map fun b => b.1 * max 0 (min v b.2.2 - max u b.2.1)).sum =
      (boxes.map fun b => b.1 * subintervalSum z (fun m => b.2.1 ≤ m ∧ m ≤ b.2.2)).sum := by
    congr 1; exact List.map_congr_left (fun b hb => by rw [hbox_eq b hb])
  rw [hsum_eq]
  have hswap : ∀ (l : List ℝ) (hl : l ≠ []), l.Pairwise (· ≤ ·) →
      (∀ x ∈ l, u ≤ x ∧ x ≤ v) →
      (boxes.map fun b => b.1 * subintervalSum l (fun m => b.2.1 ≤ m ∧ m ≤ b.2.2)).sum ≤
        C * (l.getLast hl - l.head hl) := by
    intro l
    induction l with
    | nil => intro hl; exact False.elim (hl rfl)
    | cons x rest ih =>
      cases rest with
      | nil => intro _ _ _; simp [subintervalSum]
      | cons y rest' =>
        intro _ hpwl hall_l
        have hxy : x ≤ y := (List.pairwise_cons.mp hpwl).1 y (by simp)
        have hpwl' : (y :: rest').Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpwl).2
        have hih := ih (List.cons_ne_nil y rest') hpwl'
          (fun w hw => hall_l w (List.mem_cons_of_mem x hw))
        have hsplit : (boxes.map fun b => b.1 * subintervalSum (x :: y :: rest')
            (fun m => b.2.1 ≤ m ∧ m ≤ b.2.2)).sum =
            (boxes.map fun b => b.1 *
              (if x < y ∧ b.2.1 ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ b.2.2 then y - x else 0)).sum +
            (boxes.map fun b => b.1 * subintervalSum (y :: rest')
              (fun m => b.2.1 ≤ m ∧ m ≤ b.2.2)).sum := by
          rw [← list_sum_map_add]
          congr 1; apply List.map_congr_left; intro b _
          simp only [subintervalSum]
          by_cases h : x < y ∧ b.2.1 ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ b.2.2 <;> simp [h, mul_add]
        rw [hsplit]
        simp only [List.getLast_cons (List.cons_ne_nil y rest'), List.head_cons] at hih ⊢
        have hhead_le : (boxes.map fun b => b.1 *
            (if x < y ∧ b.2.1 ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ b.2.2 then y - x else 0)).sum ≤
            C * (y - x) := by
          by_cases hlt : x < y
          · have hmid_gt : u < (x + y) / 2 := by
              have := (hall_l x (by simp)).1; linarith
            have hmid_lt : (x + y) / 2 < v := by
              have := (hall_l y (by simp)).2; linarith
            have hev := heval ((x + y) / 2) hmid_gt hmid_lt
            have hfac : (boxes.map fun b => b.1 *
                (if x < y ∧ b.2.1 ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ b.2.2 then y - x else 0)).sum =
                evalBoxes boxes ((x + y) / 2) * (y - x) := by
              unfold evalBoxes
              rw [← list_sum_map_mul_right]
              congr 1; apply List.map_congr_left; intro b _
              simp only [hlt, true_and]
              split_ifs <;> ring
            rw [hfac]
            exact mul_le_mul_of_nonneg_right hev (by linarith)
          · have hxy_eq : x = y := le_antisymm hxy (le_of_not_gt hlt)
            simp [hxy_eq]
        linarith
  have hfinal := hswap z hne hpw hall
  rwa [hhead, hlast] at hfinal

/-- Geometric grid telescoping bound for a single controlled term `(α, a)` at level `t`. -/
private lemma geom_grid_term_bound {r δ η a : ℝ} {N t : ℕ}
    (hr : 0 < r) (hδ0 : 0 < δ) (hη0 : 0 < η) (hηδ : η < δ) (hδ1 : δ ≤ 1 / 4)
    (ht : t < N) (ha0 : 0 ≤ a) (ha_le : a ≤ (1 - δ) * ((1 - η) ^ t * r)) :
    let rt : ℕ → ℝ := fun k => (1 - η) ^ k * r
    (∑ k ∈ Finset.range N,
      (if a ≤ rt k ∧ rt k ≤ rt t then rt k ^ 2 - rt (k + 1) ^ 2 else 0)) ≤
      (1 + 2 * η / δ) * (rt t ^ 2 - a ^ 2) := by
  intro rt
  have h1mη_pos : 0 < 1 - η := by linarith
  have h1mη_le1 : 1 - η ≤ 1 := by linarith
  have hrt_anti : ∀ {i j : ℕ}, i ≤ j → rt j ≤ rt i := by
    intro i j hij
    dsimp only [rt]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (le_of_lt h1mη_pos) h1mη_le1 hij)
      (le_of_lt hr)
  have hrt_strict : ∀ {i j : ℕ}, i < j → rt j < rt i := by
    intro i j hij
    dsimp only [rt]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ h1mη_pos (by linarith) hij) hr
  have hrt_pos : ∀ k, 0 < rt k := fun k => mul_pos (pow_pos h1mη_pos k) hr
  have ha_lt_rt : a < rt t := by
    have : 0 < δ * rt t := mul_pos hδ0 (hrt_pos t)
    dsimp only [rt] at *
    linarith
  let S : Finset ℕ := (Finset.range N).filter fun k => a ≤ rt k ∧ rt k ≤ rt t
  have htS : t ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨ht, le_of_lt ha_lt_rt, le_rfl⟩
  let kMax : ℕ := S.max' ⟨t, htS⟩
  have hkMax_mem : kMax ∈ S := Finset.max'_mem S ⟨t, htS⟩
  have hkMax_ltN : kMax < N := (Finset.mem_range.mp (Finset.mem_filter.mp hkMax_mem).1)
  have hkMax_a : a ≤ rt kMax := (Finset.mem_filter.mp hkMax_mem).2.1
  have ht_le_kMax : t ≤ kMax := Finset.le_max' S t htS
  have hS_eq : S = Finset.Icc t kMax := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hkN, hka, hkt⟩
      refine ⟨?_, Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hka, hkt⟩)⟩
      by_contra hlt
      push Not at hlt
      linarith [hrt_strict hlt]
    · rintro ⟨htk, hkk⟩
      exact ⟨by omega, le_trans hkMax_a (hrt_anti hkk), hrt_anti htk⟩
  have hsum_eq : (∑ k ∈ Finset.range N,
      (if a ≤ rt k ∧ rt k ≤ rt t then rt k ^ 2 - rt (k + 1) ^ 2 else 0)) =
      ∑ k ∈ Finset.Icc t kMax, (rt k ^ 2 - rt (k + 1) ^ 2) := by
    rw [← Finset.sum_filter, ← hS_eq]
  have hteles : ∀ m : ℕ, t ≤ m →
      ∑ k ∈ Finset.Icc t m, (rt k ^ 2 - rt (k + 1) ^ 2) = rt t ^ 2 - rt (m + 1) ^ 2 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Finset.Icc t (m + 1) = insert (m + 1) (Finset.Icc t m) by
        ext x; simp [Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp), ih]
      ring
  rw [hsum_eq, hteles kMax ht_le_kMax]
  have hbase : δ * rt t ^ 2 ≤ rt t ^ 2 - a ^ 2 := by
    have hsq : a ^ 2 ≤ ((1 - δ) * rt t) ^ 2 := by
      have hpos : 0 ≤ (1 - δ) * rt t := mul_nonneg (by linarith) (le_of_lt (hrt_pos t))
      nlinarith
    have h1 : (1 - (1 - δ) ^ 2) * rt t ^ 2 ≤ rt t ^ 2 - a ^ 2 := by nlinarith
    have h2 : δ * rt t ^ 2 ≤ (1 - (1 - δ) ^ 2) * rt t ^ 2 := by
      have : 0 ≤ rt t ^ 2 := sq_nonneg _
      nlinarith
    linarith
  by_cases hlast_k : a ≤ rt (kMax + 1)
  · have hsq : a ^ 2 ≤ rt (kMax + 1) ^ 2 := by nlinarith [hrt_pos (kMax + 1)]
    have hnn : 0 ≤ (2 * η / δ) * (rt t ^ 2 - a ^ 2) :=
      mul_nonneg (div_nonneg (by linarith) (le_of_lt hδ0)) (by nlinarith [hrt_pos t])
    linarith
  · push Not at hlast_k
    have hdiff_le : a ^ 2 - rt (kMax + 1) ^ 2 ≤ rt kMax ^ 2 - rt (kMax + 1) ^ 2 := by
      nlinarith [hrt_pos kMax]
    have hstep : rt kMax ^ 2 - rt (kMax + 1) ^ 2 ≤ 2 * η * rt t ^ 2 := by
      have hnext : rt (kMax + 1) = (1 - η) * rt kMax := by dsimp only [rt]; ring
      rw [hnext]
      have hsq_le : rt kMax ^ 2 ≤ rt t ^ 2 := by
        have := hrt_anti ht_le_kMax
        nlinarith [hrt_pos kMax, hrt_pos t]
      nlinarith [sq_nonneg (rt kMax)]
    have hratio : 2 * η * rt t ^ 2 ≤ (2 * η / δ) * (rt t ^ 2 - a ^ 2) := by
      have h1 : (2 * η / δ) * (δ * rt t ^ 2) = 2 * η * rt t ^ 2 := by
        field_simp [ne_of_gt hδ0]
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hbase (div_nonneg (by linarith) (le_of_lt hδ0))
    linarith

/-- Theorem 4.1 (Norin–Turcotte, discrete bucketed version):
For `0 < δ ≤ 1/10`, `η = δ² / 10`, `N` with `(1-η)^(2N) ≤ δ`, `r_N = (1-η)^N * r ≥ 2/δ`, and
`treeSize V ≥ (2/δ) * r`, there exists a cover distribution `d` with bounded ball count `B`
such that `bucketExp d j ≤ (1 + 10δ) * |T| / r² * (r / K)` for every bucket `j : Fin K`. -/
private lemma theorem_4_1 {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {K : ℕ} (hK : 1 ≤ K)
    {r δ η : ℝ} {N : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hη_eq : η = δ ^ 2 / 10)
    (hN_pos : 1 ≤ N) (hN_tail : (1 - η) ^ (2 * N) ≤ δ)
    (hrN : 2 / δ ≤ (1 - η) ^ N * r)
    (hT_big : 2 / δ * r ≤ (treeSize V : ℝ)) :
    ∃ (B : ℕ) (d : CoverDist T K r B),
      (B : ℝ) ≤ 2 * (treeSize V : ℝ) / ((1 - η) ^ N * r) + 1 ∧
      ∀ j : Fin K, bucketExp d j ≤ (1 + 10 * δ) * (treeSize V : ℝ) / r ^ 2 * (r / K) := by
  classical
  have hη0 : 0 < η := by rw [hη_eq]; positivity
  have hηδ : η < δ := by rw [hη_eq]; nlinarith
  have h1mη_pos : 0 < 1 - η := by linarith
  have h1mη_le1 : 1 - η ≤ 1 := by linarith
  have hrN_pos : 0 < (1 - η) ^ N * r := lt_of_lt_of_le (div_pos (by norm_num) hδ0) hrN
  have hr_pos : 0 < r := by
    by_contra h; push Not at h
    have : (1 - η) ^ N * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (le_of_lt h1mη_pos) _) h
    linarith
  let rt : ℕ → ℝ := fun t => (1 - η) ^ t * r
  have hrt_le_r : ∀ t, rt t ≤ r := fun t => by
    dsimp only [rt]
    have := pow_le_one₀ (le_of_lt h1mη_pos) h1mη_le1 (n := t)
    nlinarith
  have hrt_ge_rN : ∀ t ≤ N, rt N ≤ rt t := fun t ht => by
    dsimp only [rt]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (le_of_lt h1mη_pos) h1mη_le1 ht)
      (le_of_lt hr_pos)
  let Bmax : ℕ := ⌊2 * (treeSize V : ℝ) / rt N + 1⌋₊
  have hBmax_le : (Bmax : ℝ) ≤ 2 * (treeSize V : ℝ) / rt N + 1 :=
    Nat.floor_le (by positivity)
  have hlevels : ∀ t : Fin N, ∃ (d : CoverDist T K r Bmax) (terms : List (ℝ × ℝ)),
      (∀ c ∈ terms, 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ (1 - δ) * rt t.1) ∧
      (∀ j : Fin K, bucketExp d j ≤
        (terms.map fun c => c.1 * unifBucket K r c.2 (rt t.1) j).sum) ∧
      (terms.map fun c => c.1 * (c.2 + rt t.1)).sum ≤ (1 + 4 * δ) * (treeSize V : ℝ) + 2 * r := by
    intro t
    have hge : 2 / δ ≤ rt t.1 := le_trans hrN (hrt_ge_rN t.1 (le_of_lt t.2))
    obtain ⟨B, d, hB_le, terms, ht_nn, ht_exp, ht_mom⟩ :=
      lemma_4_4 hT hK hδ0 (by linarith) hge (hrt_le_r t.1)
    have hB_le_max : B ≤ Bmax := by
      have h1 : (B : ℝ) ≤ 2 * (treeSize V : ℝ) / rt N + 1 := by
        have hdiv : 2 * (treeSize V : ℝ) / rt t.1 ≤ 2 * (treeSize V : ℝ) / rt N :=
          div_le_div_of_nonneg_left (by positivity) hrN_pos (hrt_ge_rN t.1 (le_of_lt t.2))
        linarith
      exact Nat.le_floor h1
    refine ⟨d.weaken hB_le_max, terms, ht_nn, ht_exp, ?_⟩
    have := hrt_le_r t.1
    linarith
  let dOf : Fin N → CoverDist T K r Bmax := fun t => (hlevels t).choose
  let termsOf : Fin N → List (ℝ × ℝ) := fun t => (hlevels t).choose_spec.choose
  have hterms_nn : ∀ t : Fin N, ∀ c ∈ termsOf t, 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ (1 - δ) * rt t.1 :=
    fun t => (hlevels t).choose_spec.choose_spec.1
  have hterms_exp : ∀ t : Fin N, ∀ j : Fin K, bucketExp (dOf t) j ≤
      ((termsOf t).map fun c => c.1 * unifBucket K r c.2 (rt t.1) j).sum :=
    fun t => (hlevels t).choose_spec.choose_spec.2.1
  have hterms_mom : ∀ t : Fin N,
      ((termsOf t).map fun c => c.1 * (c.2 + rt t.1)).sum ≤
        (1 + 4 * δ) * (treeSize V : ℝ) + 2 * r :=
    fun t => (hlevels t).choose_spec.choose_spec.2.2
  let boxesOf : Fin N → List (ℝ × ℝ × ℝ) := fun t =>
    (termsOf t).map fun c => (c.1 / (rt t.1 - c.2), c.2, rt t.1)
  let g : Fin N → ℝ → ℝ := fun t x => evalBoxes (boxesOf t) x
  let hVal : Fin N → ℝ := fun t => g t (rt t.1)
  have hg_zero_above : ∀ (t : Fin N) (x : ℝ), rt t.1 < x → g t x = 0 := by
    intro t x hx
    dsimp only [g, boxesOf, evalBoxes]
    apply List.sum_eq_zero
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨b, hb, rfl⟩
    rw [List.mem_map] at hb
    rcases hb with ⟨c, _, rfl⟩
    have : ¬ (c.2 ≤ x ∧ x ≤ rt t.1) := fun h => by linarith
    simp [this]
  have hg_mono_le : ∀ (t : Fin N) {x y : ℝ}, x ≤ y → y ≤ rt t.1 → g t x ≤ g t y := by
    intro t x y hxy hyr
    dsimp only [g, boxesOf, evalBoxes]
    have hrt_pos : 0 < rt t.1 := lt_of_lt_of_le (div_pos (by norm_num) hδ0)
      (le_trans hrN (hrt_ge_rN t.1 (le_of_lt t.2)))
    have hle : ∀ l : List (ℝ × ℝ), (∀ c ∈ l, 0 ≤ c.1 ∧ c.2 ≤ (1 - δ) * rt t.1) →
        (l.map fun c => if c.2 ≤ x ∧ x ≤ rt t.1 then c.1 / (rt t.1 - c.2) else 0).sum ≤
        (l.map fun c => if c.2 ≤ y ∧ y ≤ rt t.1 then c.1 / (rt t.1 - c.2) else 0).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons c rest ih =>
        intro hl
        obtain ⟨hc1, hc2⟩ := hl c (List.mem_cons_self ..)
        have hdiv_nn : 0 ≤ c.1 / (rt t.1 - c.2) := div_nonneg hc1 (by nlinarith)
        simp only [List.map_cons, List.sum_cons]
        have h1 : (if c.2 ≤ x ∧ x ≤ rt t.1 then c.1 / (rt t.1 - c.2) else 0) ≤
            (if c.2 ≤ y ∧ y ≤ rt t.1 then c.1 / (rt t.1 - c.2) else 0) := by
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ⟨le_trans h1.1 hxy, hyr⟩
          · exact hdiv_nn
          · exact le_rfl
        linarith [ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))]
    have hmap_eq : ∀ z : ℝ, ((boxesOf t).map fun b => if b.2.1 ≤ z ∧ z ≤ b.2.2 then b.1 else 0) =
        (termsOf t).map fun c => if c.2 ≤ z ∧ z ≤ rt t.1 then c.1 / (rt t.1 - c.2) else 0 := by
      intro z; dsimp only [boxesOf]; rw [List.map_map]; rfl
    rw [hmap_eq x, hmap_eq y]
    exact hle (termsOf t) (fun c hc => ⟨(hterms_nn t c hc).1, (hterms_nn t c hc).2.2⟩)
  by_cases hzero : ∃ t : Fin N, hVal t ≤ 0
  · obtain ⟨t, ht0⟩ := hzero
    refine ⟨Bmax, dOf t, hBmax_le, fun j => ?_⟩
    have hle0 : bucketExp (dOf t) j ≤ 0 := by
      have hexp := hterms_exp t j
      have hterms0 : ∀ c ∈ termsOf t, c.1 = 0 := by
        intro c hc
        have hrt_pos : 0 < rt t.1 := lt_of_lt_of_le (div_pos (by norm_num) hδ0)
          (le_trans hrN (hrt_ge_rN t.1 (le_of_lt t.2)))
        have hsub : c.1 / (rt t.1 - c.2) ≤ hVal t := by
          dsimp only [hVal, g, boxesOf, evalBoxes]
          have hmem : c.1 / (rt t.1 - c.2) ∈
              ((termsOf t).map fun c' => (c'.1 / (rt t.1 - c'.2), c'.2, rt t.1)).map
                fun b => if b.2.1 ≤ rt t.1 ∧ rt t.1 ≤ b.2.2 then b.1 else 0 := by
            rw [List.mem_map]
            refine ⟨(c.1 / (rt t.1 - c.2), c.2, rt t.1), List.mem_map_of_mem hc, ?_⟩
            have hc2 := (hterms_nn t c hc).2.2
            have : c.2 ≤ rt t.1 := by nlinarith
            simp [this]
          exact List.single_le_sum (fun y hy => by
            rw [List.mem_map] at hy
            rcases hy with ⟨b, hb, rfl⟩
            rw [List.mem_map] at hb
            rcases hb with ⟨c', hc', rfl⟩
            split_ifs
            · exact div_nonneg (hterms_nn t c' hc').1 (by nlinarith [(hterms_nn t c' hc').2.2])
            · exact le_rfl) _ hmem
        have hc1 := (hterms_nn t c hc).1
        have hden : 0 < rt t.1 - c.2 := by nlinarith [(hterms_nn t c hc).2.2]
        have hdiv0 : c.1 / (rt t.1 - c.2) ≤ 0 := le_trans hsub ht0
        have hc1_le : c.1 ≤ 0 := by
          have := (div_le_iff₀ hden).mp hdiv0
          linarith
        linarith
      have hsum0 : ((termsOf t).map fun c => c.1 * unifBucket K r c.2 (rt t.1) j).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨c, hc, rfl⟩
        rw [hterms0 c hc, zero_mul]
      linarith
    have hrhs : 0 ≤ (1 + 10 * δ) * (treeSize V : ℝ) / r ^ 2 * (r / K) := by positivity
    linarith
  · push Not at hzero
    have hwf : ∀ m : ℕ, (hmN : m ≤ N) →
        ∃ ws : Fin m → ℝ,
          (∀ i : Fin m, 0 ≤ ws i) ∧
          (∀ x : ℝ, (∑ i : Fin m, ws i * g ⟨i.1, lt_of_lt_of_le i.2 hmN⟩ x) ≤ 1) ∧
          (∀ k : Fin m, (∑ i : Fin m, ws i * g ⟨i.1, lt_of_lt_of_le i.2 hmN⟩ (rt k.1)) = 1) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ => by simp, fun i => Fin.elim0 i⟩
      | succ m ih =>
        intro hm
        have hm' : m ≤ N := Nat.le_of_succ_le hm
        obtain ⟨ws, hws_nn, hws_le1, hws_eq1⟩ := ih hm'
        let t : Fin N := ⟨m, hm⟩
        let Hcur : ℝ := ∑ i : Fin m, ws i * g ⟨i.1, lt_of_lt_of_le i.2 hm'⟩ (rt m)
        have hHcur_le1 : Hcur ≤ 1 := hws_le1 (rt m)
        let wNew : ℝ := (1 - Hcur) / hVal t
        have hwNew_nn : 0 ≤ wNew := div_nonneg (by linarith) (le_of_lt (hzero t))
        let ws' : Fin (m + 1) → ℝ := fun i =>
          if hi : i.1 < m then ws ⟨i.1, hi⟩ else wNew
        have hsum_split : ∀ x : ℝ,
            (∑ i : Fin (m + 1), ws' i * g ⟨i.1, lt_of_lt_of_le i.2 hm⟩ x) =
              (∑ i : Fin m, ws i * g ⟨i.1, lt_of_lt_of_le i.2 hm'⟩ x) + wNew * g t x := by
          intro x
          rw [Fin.sum_univ_castSucc]
          congr 1
          · apply Finset.sum_congr rfl
            intro i _
            simp [ws', i.2]
          · simp [ws', t]
        refine ⟨ws', ?_, ?_, ?_⟩
        · intro i; dsimp only [ws']; split_ifs with hi
          · exact hws_nn ⟨i.1, hi⟩
          · exact hwNew_nn
        · intro x
          rw [hsum_split x]
          by_cases hgt : rt m < x
          · rw [hg_zero_above t x hgt, mul_zero, add_zero]
            exact hws_le1 x
          · push Not at hgt
            have h1 : (∑ i : Fin m, ws i * g ⟨i.1, lt_of_lt_of_le i.2 hm'⟩ x) ≤ Hcur := by
              apply Finset.sum_le_sum
              intro i _
              apply mul_le_mul_of_nonneg_left _ (hws_nn i)
              have hrt_le : rt m ≤ rt i.1 := by
                dsimp only [rt]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_of_le_one (le_of_lt h1mη_pos) h1mη_le1 (le_of_lt i.2)) (le_of_lt hr_pos)
              exact hg_mono_le ⟨i.1, lt_of_lt_of_le i.2 hm'⟩ hgt hrt_le
            have h2 : g t x ≤ hVal t := hg_mono_le t hgt le_rfl
            have h3 : wNew * g t x ≤ 1 - Hcur := by
              calc wNew * g t x ≤ wNew * hVal t := mul_le_mul_of_nonneg_left h2 hwNew_nn
                _ = 1 - Hcur := div_mul_cancel₀ _ (ne_of_gt (hzero t))
            linarith
        · intro k
          rw [hsum_split (rt k.1)]
          by_cases hk : k.1 < m
          · have hgt : rt m < rt k.1 := by
              dsimp only [rt]
              exact mul_lt_mul_of_pos_right
                (pow_lt_pow_right_of_lt_one₀ h1mη_pos (by linarith) hk) hr_pos
            rw [hg_zero_above t (rt k.1) hgt, mul_zero, add_zero]
            exact hws_eq1 ⟨k.1, hk⟩
          · have hk_lt : k.1 < m + 1 := k.2
            have hkm : k.1 = m := by omega
            rw [hkm]
            change Hcur + wNew * hVal t = 1
            rw [div_mul_cancel₀ _ (ne_of_gt (hzero t))]
            ring
    obtain ⟨ws, hws_nn, hws_le1, hws_eq1⟩ := hwf N le_rfl
    let W : ℝ := ∑ t : Fin N, ws t
    have hW_pos : 0 < W := by
      have h0 := hws_eq1 ⟨0, hN_pos⟩
      by_contra hW0
      push Not at hW0
      have hall0 : ∀ t : Fin N, ws t = 0 := fun t =>
        le_antisymm (by
          have h1 : ws t ≤ W := Finset.single_le_sum (fun i _ => hws_nn i) (Finset.mem_univ t)
          linarith) (hws_nn t)
      have : (∑ i : Fin N, ws i * g i (rt 0)) = 0 := by
        apply Finset.sum_eq_zero; intro i _; rw [hall0 i, zero_mul]
      linarith
    let M : ℝ := (1 + 4 * δ) * (treeSize V : ℝ) + 2 * r
    have hW_lower : r ^ 2 * (1 - (1 - η) ^ (2 * N)) ≤ (1 + 2 * η / δ) * W * M := by
      have hteles : r ^ 2 * (1 - (1 - η) ^ (2 * N)) =
          ∑ k ∈ Finset.range N, (rt k ^ 2 - rt (k + 1) ^ 2) := by
        have hrec : ∀ m : ℕ, ∑ k ∈ Finset.range m, (rt k ^ 2 - rt (k + 1) ^ 2) =
            rt 0 ^ 2 - rt m ^ 2 := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        rw [hrec N]
        dsimp only [rt]
        rw [pow_zero, one_mul, mul_pow, ← pow_mul, mul_comm N 2]
        ring
      rw [hteles]
      have hlhs : (∑ k ∈ Finset.range N, (rt k ^ 2 - rt (k + 1) ^ 2)) =
          ∑ t : Fin N, ws t * (∑ k ∈ Finset.range N, g t (rt k) * (rt k ^ 2 - rt (k + 1) ^ 2)) := by
        calc (∑ k ∈ Finset.range N, (rt k ^ 2 - rt (k + 1) ^ 2))
            = ∑ k : Fin N, (rt k.1 ^ 2 - rt (k.1 + 1) ^ 2) := (Fin.sum_univ_eq_sum_range _ N).symm
          _ = ∑ k : Fin N, (∑ t : Fin N, ws t * g t (rt k.1)) *
                (rt k.1 ^ 2 - rt (k.1 + 1) ^ 2) := by
              apply Finset.sum_congr rfl; intro k _; rw [hws_eq1 k, one_mul]
          _ = ∑ k : Fin N, ∑ t : Fin N, ws t * (g t (rt k.1) * (rt k.1 ^ 2 - rt (k.1 + 1) ^ 2)) := by
              apply Finset.sum_congr rfl; intro k _
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
          _ = ∑ t : Fin N, ∑ k : Fin N, ws t * (g t (rt k.1) * (rt k.1 ^ 2 - rt (k.1 + 1) ^ 2)) :=
              Finset.sum_comm
          _ = ∑ t : Fin N, ws t * (∑ k ∈ Finset.range N,
                g t (rt k) * (rt k ^ 2 - rt (k + 1) ^ 2)) := by
              apply Finset.sum_congr rfl; intro t _
              rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => g t (rt k) * (rt k ^ 2 - rt (k + 1) ^ 2)) N]
      rw [hlhs]
      have hper_t : ∀ t : Fin N,
          (∑ k ∈ Finset.range N, g t (rt k) * (rt k ^ 2 - rt (k + 1) ^ 2)) ≤
            (1 + 2 * η / δ) * M := by
        intro t
        have hswap_t : (∑ k ∈ Finset.range N, g t (rt k) * (rt k ^ 2 - rt (k + 1) ^ 2)) =
            ((termsOf t).map fun c =>
              (c.1 / (rt t.1 - c.2)) * ∑ k ∈ Finset.range N,
                (if c.2 ≤ rt k ∧ rt k ≤ rt t.1 then rt k ^ 2 - rt (k + 1) ^ 2 else 0)).sum := by
          have hterm : ∀ k, g t (rt k) * (rt k ^ 2 - rt (k + 1) ^ 2) =
              ((termsOf t).map fun c =>
                (c.1 / (rt t.1 - c.2)) *
                  (if c.2 ≤ rt k ∧ rt k ≤ rt t.1 then rt k ^ 2 - rt (k + 1) ^ 2 else 0)).sum := by
            intro k
            dsimp only [g, boxesOf, evalBoxes]
            rw [List.map_map, ← list_sum_map_mul_right]
            congr 1; apply List.map_congr_left; intro c _
            simp only [Function.comp_apply]
            split_ifs <;> ring
          simp_rw [hterm]
          have hfin_list : ∀ (l : List (ℝ × ℝ)) (f : ℝ × ℝ → ℕ → ℝ),
              (∑ k ∈ Finset.range N, (l.map fun c => f c k).sum) =
              (l.map fun c => ∑ k ∈ Finset.range N, f c k).sum := by
            intro l f
            induction l with
            | nil => simp
            | cons c rest ih => simp [Finset.sum_add_distrib, ih]
          rw [hfin_list]
          congr 1; apply List.map_congr_left; intro c _
          rw [Finset.mul_sum]
        rw [hswap_t]
        have hle_sum : ((termsOf t).map fun c =>
            (c.1 / (rt t.1 - c.2)) * ∑ k ∈ Finset.range N,
              (if c.2 ≤ rt k ∧ rt k ≤ rt t.1 then rt k ^ 2 - rt (k + 1) ^ 2 else 0)).sum ≤
            ((termsOf t).map fun c => (1 + 2 * η / δ) * (c.1 * (c.2 + rt t.1))).sum := by
          have hlist_le : ∀ (l : List (ℝ × ℝ)) (f₁ f₂ : ℝ × ℝ → ℝ),
              (∀ c ∈ l, f₁ c ≤ f₂ c) → (l.map f₁).sum ≤ (l.map f₂).sum := by
            intro l f₁ f₂ h; induction l with
            | nil => simp
            | cons c rest ih =>
              simp only [List.map_cons, List.sum_cons]
              linarith [h c (List.mem_cons_self ..), ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
          apply hlist_le
          intro c hc
          obtain ⟨hc1, hc20, hc2le⟩ := hterms_nn t c hc
          have hrt_pos : 0 < rt t.1 := lt_of_lt_of_le (div_pos (by norm_num) hδ0)
            (le_trans hrN (hrt_ge_rN t.1 (le_of_lt t.2)))
          have hden : 0 < rt t.1 - c.2 := by nlinarith
          have hbnd := geom_grid_term_bound hr_pos hδ0 hη0 hηδ (by linarith) t.2 hc20 hc2le
          have hmul := mul_le_mul_of_nonneg_left hbnd (div_nonneg hc1 (le_of_lt hden))
          have hsimp : c.1 / (rt t.1 - c.2) * ((1 + 2 * η / δ) * (rt t.1 ^ 2 - c.2 ^ 2)) =
              (1 + 2 * η / δ) * (c.1 * (c.2 + rt t.1)) := by
            field_simp [ne_of_gt hden]; ring
          linarith
        have hfac : ((termsOf t).map fun c => (1 + 2 * η / δ) * (c.1 * (c.2 + rt t.1))).sum =
            (1 + 2 * η / δ) * ((termsOf t).map fun c => c.1 * (c.2 + rt t.1)).sum :=
          list_sum_map_mul_left (termsOf t) (1 + 2 * η / δ) (fun c => c.1 * (c.2 + rt t.1))
        have hpos_fac : 0 ≤ 1 + 2 * η / δ := by positivity
        calc _ ≤ (1 + 2 * η / δ) * ((termsOf t).map fun c => c.1 * (c.2 + rt t.1)).sum := by linarith
          _ ≤ (1 + 2 * η / δ) * M := mul_le_mul_of_nonneg_left (hterms_mom t) hpos_fac
      calc (∑ t : Fin N, ws t * (∑ k ∈ Finset.range N, g t (rt k) * (rt k ^ 2 - rt (k + 1) ^ 2)))
          ≤ ∑ t : Fin N, ws t * ((1 + 2 * η / δ) * M) :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hper_t t) (hws_nn t)
        _ = (1 + 2 * η / δ) * W * M := by rw [← Finset.sum_mul]; ring
    let ds : List (ℝ × CoverDist T K r Bmax) :=
      (List.finRange N).map fun t => (ws t / W, dOf t)
    have hds_nn : ∀ x ∈ ds, 0 ≤ x.1 := by
      intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨t, _, rfl⟩
      exact div_nonneg (hws_nn t) (le_of_lt hW_pos)
    have hds_sum : (ds.map Prod.fst).sum = 1 := by
      dsimp only [ds]
      rw [List.map_map]
      have h1 : (List.map (Prod.fst ∘ fun t : Fin N => (ws t / W, dOf t)) (List.finRange N)).sum =
          ∑ t : Fin N, ws t / W := by
        rw [Fin.sum_univ_def]; rfl
      rw [h1, ← Finset.sum_div, div_self (ne_of_gt hW_pos)]
    let d := CoverDist.mixList ds hds_nn hds_sum
    refine ⟨Bmax, d, hBmax_le, ?_⟩
    intro j
    rw [bucketExp_mixList ds hds_nn hds_sum j]
    let allBoxes : List (ℝ × ℝ × ℝ) :=
      (List.finRange N).flatMap fun t =>
        (termsOf t).map fun c => ((ws t / W) * (c.1 / (rt t.1 - c.2)), c.2, rt t.1)
    have hallBoxes_valid : ∀ b ∈ allBoxes, 0 ≤ b.1 ∧ b.2.1 ≤ b.2.2 := by
      intro b hb
      rw [List.mem_flatMap] at hb; rcases hb with ⟨t, _, hb'⟩
      rw [List.mem_map] at hb'; rcases hb' with ⟨c, hc, rfl⟩
      obtain ⟨hc1, _, hc2le⟩ := hterms_nn t c hc
      have hrt_pos : 0 < rt t.1 := lt_of_lt_of_le (div_pos (by norm_num) hδ0)
        (le_trans hrN (hrt_ge_rN t.1 (le_of_lt t.2)))
      exact ⟨mul_nonneg (div_nonneg (hws_nn t) (le_of_lt hW_pos)) (div_nonneg hc1 (by nlinarith)),
             by nlinarith⟩
    have hallBoxes_eval : ∀ x : ℝ, evalBoxes allBoxes x ≤ 1 / W := by
      intro x
      have heq : evalBoxes allBoxes x = (∑ t : Fin N, ws t * g t x) / W := by
        dsimp only [allBoxes, evalBoxes]
        rw [List.map_flatMap, list_sum_flatMap, Finset.sum_div, Fin.sum_univ_def]
        congr 1; apply List.map_congr_left; intro t _
        dsimp only [g, boxesOf, evalBoxes]
        rw [List.map_map, List.map_map]
        have hmul : ws t * (List.map ((fun b : ℝ × ℝ × ℝ => if b.2.1 ≤ x ∧ x ≤ b.2.2 then b.1 else 0) ∘
            fun c : ℝ × ℝ => (c.1 / (rt t.1 - c.2), c.2, rt t.1)) (termsOf t)).sum / W =
            (ws t / W) * (List.map ((fun b : ℝ × ℝ × ℝ => if b.2.1 ≤ x ∧ x ≤ b.2.2 then b.1 else 0) ∘
            fun c : ℝ × ℝ => (c.1 / (rt t.1 - c.2), c.2, rt t.1)) (termsOf t)).sum := by ring
        rw [hmul, ← list_sum_map_mul_left]
        congr 1; apply List.map_congr_left; intro c _
        simp only [Function.comp_apply]
        split_ifs <;> ring
      rw [heq]
      exact div_le_div_of_nonneg_right (hws_le1 x) (le_of_lt hW_pos)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hu_lt_v : (j : ℝ) * (r / K) < ((j : ℝ) + 1) * (r / K) := by
      have : 0 < r / K := div_pos hr_pos hK_pos; linarith
    have hint := step_integral_le_of_eval_le allBoxes hallBoxes_valid hu_lt_v
      (fun x _ _ => hallBoxes_eval x)
    have hdiff_uv : ((j : ℝ) + 1) * (r / K) - (j : ℝ) * (r / K) = r / K := by ring
    rw [hdiff_uv] at hint
    have hexp_le_int : (ds.map fun x => x.1 * bucketExp x.2 j).sum ≤
        (allBoxes.map fun b => b.1 * max 0 (min (((j : ℝ) + 1) * (r / K)) b.2.2 -
          max ((j : ℝ) * (r / K)) b.2.1)).sum := by
      dsimp only [ds, allBoxes]
      rw [List.map_map, List.map_flatMap, list_sum_flatMap]
      have hlist_le : ∀ (l : List (Fin N)) (f₁ f₂ : Fin N → ℝ),
          (∀ t ∈ l, f₁ t ≤ f₂ t) → (l.map f₁).sum ≤ (l.map f₂).sum := by
        intro l f₁ f₂ h; induction l with
        | nil => simp
        | cons t rest ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [h t (List.mem_cons_self ..), ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
      apply hlist_le
      intro t _
      simp only [Function.comp_apply]
      have hmul := mul_le_mul_of_nonneg_left (hterms_exp t j)
        (div_nonneg (hws_nn t) (le_of_lt hW_pos))
      have heq : (ws t / W) * ((termsOf t).map fun c => c.1 * unifBucket K r c.2 (rt t.1) j).sum =
          (((termsOf t).map fun c => ((ws t / W) * (c.1 / (rt t.1 - c.2)), c.2, rt t.1)).map
            fun b => b.1 * max 0 (min (((j : ℝ) + 1) * (r / K)) b.2.2 -
              max ((j : ℝ) * (r / K)) b.2.1)).sum := by
        rw [List.map_map, ← list_sum_map_mul_left]
        congr 1; apply List.map_congr_left; intro c _
        simp only [Function.comp_apply, unifBucket]
        ring
      linarith
    have h1W_le : 1 / W ≤ (1 + 10 * δ) * (treeSize V : ℝ) / r ^ 2 := by
      have hM_le : M ≤ (1 + 5 * δ) * (treeSize V : ℝ) := by
        dsimp only [M]
        have h2r : 2 * r ≤ δ * (treeSize V : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hT_big (le_of_lt hδ0)
          have hsimp : δ * (2 / δ * r) = 2 * r := by field_simp [ne_of_gt hδ0]
          linarith
        linarith
      have h2ηδ : 2 * η / δ = δ / 5 := by rw [hη_eq]; field_simp [ne_of_gt hδ0]; ring
      have h1m : 1 - δ ≤ 1 - (1 - η) ^ (2 * N) := by linarith
      have hstep1 : r ^ 2 * (1 - δ) ≤ (1 + δ / 5) * W * ((1 + 5 * δ) * (treeSize V : ℝ)) := by
        have hpos1 : 0 ≤ (1 + 2 * η / δ) * W := mul_nonneg (by positivity) (le_of_lt hW_pos)
        calc r ^ 2 * (1 - δ) ≤ r ^ 2 * (1 - (1 - η) ^ (2 * N)) :=
              mul_le_mul_of_nonneg_left h1m (sq_nonneg r)
          _ ≤ (1 + 2 * η / δ) * W * M := hW_lower
          _ ≤ (1 + 2 * η / δ) * W * ((1 + 5 * δ) * (treeSize V : ℝ)) :=
              mul_le_mul_of_nonneg_left hM_le hpos1
          _ = (1 + δ / 5) * W * ((1 + 5 * δ) * (treeSize V : ℝ)) := by rw [h2ηδ]
      have hconst : (1 + δ / 5) * (1 + 5 * δ) ≤ (1 + 10 * δ) * (1 - δ) := by nlinarith
      have hstep2 : r ^ 2 * (1 - δ) ≤ W * ((1 + 10 * δ) * (1 - δ) * (treeSize V : ℝ)) := by
        calc r ^ 2 * (1 - δ) ≤ (1 + δ / 5) * W * ((1 + 5 * δ) * (treeSize V : ℝ)) := hstep1
          _ = W * ((1 + δ / 5) * (1 + 5 * δ) * (treeSize V : ℝ)) := by ring
          _ ≤ W * ((1 + 10 * δ) * (1 - δ) * (treeSize V : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hW_pos)
              exact mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg _)
      have h1mδ_pos : 0 < 1 - δ := by linarith
      have hstep3 : r ^ 2 ≤ W * ((1 + 10 * δ) * (treeSize V : ℝ)) := by
        have h4 : r ^ 2 * (1 - δ) ≤ (W * ((1 + 10 * δ) * (treeSize V : ℝ))) * (1 - δ) := by
          linarith
        exact le_of_mul_le_mul_right h4 h1mδ_pos
      rw [div_le_div_iff₀ hW_pos (sq_pos_of_pos hr_pos)]
      linarith
    have hmul_rk : (1 / W) * (r / K) ≤ (1 + 10 * δ) * (treeSize V : ℝ) / r ^ 2 * (r / K) :=
      mul_le_mul_of_nonneg_right h1W_le (div_nonneg (le_of_lt hr_pos) (le_of_lt hK_pos))
    linarith

end FractionalCovers

section ProbabilisticRounding

/-- If a finite convex combination of values `g e.2` is `≤ C`, some entry achieves `≤ C`. -/
private lemma weighted_min_exists {α : Type*} (es : List (ℝ × α)) (g : α → ℝ) (C : ℝ)
    (hnn : ∀ e ∈ es, 0 ≤ e.1) (hsum : (es.map Prod.fst).sum = 1)
    (havg : (es.map fun e => e.1 * g e.2).sum ≤ C) :
    ∃ e ∈ es, g e.2 ≤ C := by
  by_contra hall
  push Not at hall
  have haux : ∀ (l : List (ℝ × α)), (∀ e ∈ l, 0 ≤ e.1) → (∀ e ∈ l, C < g e.2) →
      (l.map Prod.fst).sum = 0 ∨ (l.map Prod.fst).sum * C < (l.map fun e => e.1 * g e.2).sum := by
    intro l
    induction l with
    | nil => intro _ _; exact Or.inl rfl
    | cons e rest ih =>
      intro h1 h2
      have he0 : 0 ≤ e.1 := h1 e (List.mem_cons_self ..)
      have hCg : C < g e.2 := h2 e (List.mem_cons_self ..)
      have hrest := ih (fun e' h' => h1 e' (List.mem_cons_of_mem _ h'))
                       (fun e' h' => h2 e' (List.mem_cons_of_mem _ h'))
      simp only [List.map_cons, List.sum_cons]
      rcases lt_or_eq_of_le he0 with hpos | hzero
      · refine Or.inr ?_
        have hlt1 : e.1 * C < e.1 * g e.2 := mul_lt_mul_of_pos_left hCg hpos
        rcases hrest with h0 | hlt2
        · have hle2 : (rest.map Prod.fst).sum * C ≤ (rest.map fun e' => e'.1 * g e'.2).sum := by
            have hrest_nn : ∀ e' ∈ rest, e'.1 = 0 := by
              intro e' he'
              have hs0 : (rest.map Prod.fst).sum = 0 := h0
              have hle := List.single_le_sum (fun x hx => by
                rw [List.mem_map] at hx; rcases hx with ⟨e'', he'', rfl⟩
                exact h1 e'' (List.mem_cons_of_mem _ he'')) e'.1 (List.mem_map_of_mem he')
              linarith [h1 e' (List.mem_cons_of_mem _ he')]
            have hsum_g0 : (rest.map fun e' => e'.1 * g e'.2).sum = 0 := by
              apply List.sum_eq_zero; intro y hy; rw [List.mem_map] at hy
              rcases hy with ⟨e', he', rfl⟩; rw [hrest_nn e' he', zero_mul]
            rw [h0, zero_mul, hsum_g0]
          linarith
        · linarith
      · rw [← hzero, zero_add, zero_mul, zero_add]
        exact hrest
  rcases haux es hnn hall with h0 | hlt
  · linarith
  · rw [hsum, one_mul] at hlt; linarith

/-- Discrete Chebyshev potential-function selection over independent finite distributions.
Avoids any measure-theoretic probability library by inductively minimizing the weighted
sum of squared deviations. -/
private lemma exists_chebyshev_selection {K : ℕ} {B : ℝ} (_hB : 0 ≤ B)
    {α : Type*} (f : α → Fin K → ℝ)
    (ds : List (List (ℝ × α)))
    (hnn : ∀ es ∈ ds, ∀ e ∈ es, 0 ≤ e.1)
    (hsum : ∀ es ∈ ds, (es.map Prod.fst).sum = 1)
    (hbnd : ∀ es ∈ ds, ∀ e ∈ es, ∀ j : Fin K, 0 ≤ f e.2 j ∧ f e.2 j ≤ B)
    (w : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ sel : List α,
      List.Forall₂ (fun a es => ∃ p : ℝ, (p, a) ∈ es) sel ds ∧
      ∑ j : Fin K, w j *
        ((sel.map fun a => f a j).sum -
          (ds.map fun es => (es.map fun e => e.1 * f e.2 j).sum).sum) ^ 2 ≤
        (ds.length : ℝ) * B ^ 2 * ∑ j : Fin K, w j := by
  induction ds with
  | nil =>
    refine ⟨[], List.Forall₂.nil, ?_⟩
    simp
  | cons es rest ih =>
    have hes_nn : ∀ e ∈ es, 0 ≤ e.1 := hnn es (List.mem_cons_self ..)
    have hes_sum : (es.map Prod.fst).sum = 1 := hsum es (List.mem_cons_self ..)
    have hes_bnd : ∀ e ∈ es, ∀ j : Fin K, 0 ≤ f e.2 j ∧ f e.2 j ≤ B :=
      hbnd es (List.mem_cons_self ..)
    obtain ⟨sel', hfor', hpot'⟩ := ih
      (fun es' h' => hnn es' (List.mem_cons_of_mem _ h'))
      (fun es' h' => hsum es' (List.mem_cons_of_mem _ h'))
      (fun es' h' => hbnd es' (List.mem_cons_of_mem _ h'))
    let S' : Fin K → ℝ := fun j => (sel'.map fun a => f a j).sum
    let μ₀ : Fin K → ℝ := fun j => (es.map fun e => e.1 * f e.2 j).sum
    let μ' : Fin K → ℝ := fun j => (rest.map fun es' => (es'.map fun e => e.1 * f e.2 j).sum).sum
    let Δ : Fin K → ℝ := fun j => S' j - μ' j
    have hμ₀_bnd : ∀ j : Fin K, 0 ≤ μ₀ j ∧ μ₀ j ≤ B := by
      intro j
      constructor
      · apply List.sum_nonneg
        intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨e, he, rfl⟩
        exact mul_nonneg (hes_nn e he) (hes_bnd e he j).1
      · have hle : (es.map fun e => e.1 * f e.2 j).sum ≤ (es.map fun e => e.1 * B).sum := by
          have haux : ∀ (l : List (ℝ × α)), (∀ e ∈ l, 0 ≤ e.1) → (∀ e ∈ l, f e.2 j ≤ B) →
              (l.map fun e => e.1 * f e.2 j).sum ≤ (l.map fun e => e.1 * B).sum := by
            intro l; induction l with
            | nil => intro _ _; simp
            | cons e t iht =>
              intro h1 h2; simp only [List.map_cons, List.sum_cons]
              have hle1 := mul_le_mul_of_nonneg_left (h2 e (List.mem_cons_self ..))
                (h1 e (List.mem_cons_self ..))
              linarith [iht (fun e' h' => h1 e' (List.mem_cons_of_mem _ h'))
                            (fun e' h' => h2 e' (List.mem_cons_of_mem _ h'))]
          exact haux es hes_nn (fun e he => (hes_bnd e he j).2)
        have hfac : (es.map fun e => e.1 * B).sum = (es.map Prod.fst).sum * B :=
          list_sum_map_mul_right es B Prod.fst
        rw [hfac, hes_sum, one_mul] at hle
        exact hle
    let Φ : α → ℝ := fun a => ∑ j : Fin K, w j * (f a j + S' j - (μ₀ j + μ' j)) ^ 2
    have hswap : ∀ (l : List (ℝ × α)) (g : ℝ × α → Fin K → ℝ),
        (l.map fun e => ∑ j : Fin K, g e j).sum = ∑ j : Fin K, (l.map fun e => g e j).sum := by
      intro l g
      induction l with
      | nil => simp
      | cons e t iht =>
        simp only [List.map_cons, List.sum_cons, iht, Finset.sum_add_distrib]
    have havg_eq : (es.map fun e => e.1 * Φ e.2).sum =
        ∑ j : Fin K, (es.map fun e => e.1 * (w j * (Δ j + (f e.2 j - μ₀ j)) ^ 2)).sum := by
      have h1 : (es.map fun e => e.1 * Φ e.2) =
          (es.map fun e => ∑ j : Fin K, e.1 * (w j * (Δ j + (f e.2 j - μ₀ j)) ^ 2)) := by
        apply List.map_congr_left; intro e _
        dsimp only [Φ, Δ]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [h1, hswap]
    have hper_j : ∀ j : Fin K,
        (es.map fun e => e.1 * (w j * (Δ j + (f e.2 j - μ₀ j)) ^ 2)).sum ≤
          w j * Δ j ^ 2 + w j * B ^ 2 := by
      intro j
      have hexp : (es.map fun e => e.1 * (w j * (Δ j + (f e.2 j - μ₀ j)) ^ 2)).sum =
          (es.map fun e => e.1 * (w j * Δ j ^ 2)).sum +
          ((es.map fun e => (2 * w j * Δ j) * (e.1 * f e.2 j)).sum +
           (es.map fun e => (-(2 * w j * Δ j * μ₀ j)) * e.1).sum) +
          (es.map fun e => w j * (e.1 * (f e.2 j - μ₀ j) ^ 2)).sum := by
        rw [← list_sum_map_add, ← list_sum_map_add, ← list_sum_map_add]
        congr 1; apply List.map_congr_left; intro e _; ring
      rw [hexp]
      have hT1 : (es.map fun e => e.1 * (w j * Δ j ^ 2)).sum = w j * Δ j ^ 2 := by
        rw [list_sum_map_mul_right es (w j * Δ j ^ 2) Prod.fst, hes_sum, one_mul]
      have hT2a : (es.map fun e => (2 * w j * Δ j) * (e.1 * f e.2 j)).sum =
          (2 * w j * Δ j) * μ₀ j := by
        exact list_sum_map_mul_left es (2 * w j * Δ j) (fun e => e.1 * f e.2 j)
      have hT2b : (es.map fun e => (-(2 * w j * Δ j * μ₀ j)) * e.1).sum =
          -(2 * w j * Δ j * μ₀ j) := by
        rw [list_sum_map_mul_left es (-(2 * w j * Δ j * μ₀ j)) Prod.fst, hes_sum, mul_one]
      have hT3 : (es.map fun e => w j * (e.1 * (f e.2 j - μ₀ j) ^ 2)).sum ≤ w j * B ^ 2 := by
        rw [list_sum_map_mul_left es (w j) (fun e => e.1 * (f e.2 j - μ₀ j) ^ 2)]
        apply mul_le_mul_of_nonneg_left _ (hw j)
        have hvar : (es.map fun e => e.1 * (f e.2 j - μ₀ j) ^ 2).sum ≤
            (es.map fun e => e.1 * B ^ 2).sum := by
          have haux : ∀ (l : List (ℝ × α)), (∀ e ∈ l, 0 ≤ e.1) →
              (∀ e ∈ l, (f e.2 j - μ₀ j) ^ 2 ≤ B ^ 2) →
              (l.map fun e => e.1 * (f e.2 j - μ₀ j) ^ 2).sum ≤
                (l.map fun e => e.1 * B ^ 2).sum := by
            intro l; induction l with
            | nil => intro _ _; simp
            | cons e t iht =>
              intro h1 h2; simp only [List.map_cons, List.sum_cons]
              have hle1 := mul_le_mul_of_nonneg_left (h2 e (List.mem_cons_self ..))
                (h1 e (List.mem_cons_self ..))
              linarith [iht (fun e' h' => h1 e' (List.mem_cons_of_mem _ h'))
                            (fun e' h' => h2 e' (List.mem_cons_of_mem _ h'))]
          apply haux es hes_nn
          intro e he
          obtain ⟨h1, h2⟩ := hes_bnd e he j
          obtain ⟨h3, h4⟩ := hμ₀_bnd j
          nlinarith
        rw [list_sum_map_mul_right es (B ^ 2) Prod.fst, hes_sum, one_mul] at hvar
        exact hvar
      linarith
    have havg_le : (es.map fun e => e.1 * Φ e.2).sum ≤
        ((es :: rest).length : ℝ) * B ^ 2 * ∑ j : Fin K, w j := by
      have hsum_le : (es.map fun e => e.1 * Φ e.2).sum ≤
          (∑ j : Fin K, w j * Δ j ^ 2) + B ^ 2 * ∑ j : Fin K, w j := by
        rw [havg_eq]
        calc ∑ j : Fin K, (es.map fun e => e.1 * (w j * (Δ j + (f e.2 j - μ₀ j)) ^ 2)).sum
            ≤ ∑ j : Fin K, (w j * Δ j ^ 2 + w j * B ^ 2) :=
              Finset.sum_le_sum fun j _ => hper_j j
          _ = (∑ j : Fin K, w j * Δ j ^ 2) + B ^ 2 * ∑ j : Fin K, w j := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; apply Finset.sum_congr rfl; intro j _; ring
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      have hpot_d : ∑ j : Fin K, w j * Δ j ^ 2 ≤ (rest.length : ℝ) * B ^ 2 * ∑ j : Fin K, w j :=
        hpot'
      linarith
    obtain ⟨e, he_mem, hΦ_le⟩ := weighted_min_exists es Φ
      (((es :: rest).length : ℝ) * B ^ 2 * ∑ j : Fin K, w j) hes_nn hes_sum havg_le
    refine ⟨e.2 :: sel', List.Forall₂.cons ⟨e.1, he_mem⟩ hfor', ?_⟩
    simpa [Φ, S', μ₀, μ', List.map_cons, List.sum_cons] using hΦ_le

/-- Elementary Bernoulli geometric tail: for `0 < η < 1` and `δ > 0`, there is `N ≥ 1` with
`(1 - η) ^ (2 * N) ≤ δ`. -/
private lemma exists_geom_tail {η δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ (1 - η) ^ (2 * N) ≤ δ := by
  have h1m_pos : 0 < 1 - η := by linarith
  let t : ℝ := η / (1 - η)
  have ht_pos : 0 < t := div_pos hη0 h1m_pos
  have h1pt : 1 + t = (1 - η)⁻¹ := by
    dsimp only [t]; field_simp [ne_of_gt h1m_pos]; ring
  have hbern : ∀ m : ℕ, 1 + (m : ℝ) * t ≤ (1 + t) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have : 0 ≤ (m : ℝ) * t ^ 2 := by positivity
      nlinarith
  let N : ℕ := max 1 ⌈1 / (δ * t)⌉₊
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_ge : 1 / (δ * t) ≤ (N : ℝ) := by
    have h1 : (⌈1 / (δ * t)⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 ⌈1 / (δ * t)⌉₊
    exact le_trans (Nat.le_ceil _) h1
  refine ⟨N, hN1, ?_⟩
  have hinv_le : 1 / δ ≤ (1 + t) ^ (2 * N) := by
    have h1 : 1 / δ ≤ (N : ℝ) * t := by
      have hmul := mul_le_mul_of_nonneg_right hN_ge (le_of_lt ht_pos)
      have hsimp : 1 / (δ * t) * t = 1 / δ := by field_simp [ne_of_gt hδ0, ne_of_gt ht_pos]
      linarith
    have h2 := hbern (2 * N)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2
    nlinarith
  have hpow_pos : 0 < (1 - η) ^ (2 * N) := pow_pos h1m_pos (2 * N)
  have hpow_inv : (1 + t) ^ (2 * N) = ((1 - η) ^ (2 * N))⁻¹ := by
    rw [h1pt, inv_pow]
  rw [hpow_inv] at hinv_le
  have hmul := mul_le_mul_of_nonneg_left hinv_le (le_of_lt hpow_pos)
  rw [mul_inv_cancel₀ (ne_of_gt hpow_pos)] at hmul
  have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hδ0)
  have hsimp : (1 - η) ^ (2 * N) * (1 / δ) * δ = (1 - η) ^ (2 * N) := by
    field_simp [ne_of_gt hδ0]
  linarith

/-- Any burning sequence for a spanning subgraph `T ≤ G` gives an upper bound on `burningNumber G`. -/
private lemma burningNumber_le_of_le {V : Type*} {T G : SimpleGraph V}
    (hle : T ≤ G) {k : ℕ} (x : Fin k → V) (hx : IsBurningSequence T x) :
    burningNumber G ≤ k := by
  refine Nat.sInf_le ⟨x, fun v => ?_⟩
  obtain ⟨i, hreach, hlt⟩ := hx v
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  let q : G.Walk (x i) v := p.map (SimpleGraph.Hom.ofLE hle)
  refine ⟨i, ⟨q⟩, ?_⟩
  have hd : G.dist (x i) v ≤ q.length := SimpleGraph.dist_le q
  have hq : q.length = T.dist (x i) v := by
    dsimp only [q]; rw [SimpleGraph.Walk.length_map, hp]
  omega

/-- Lifting a `CoverDist` on an induced subtree `S` to a list of weighted `(center, radius)` cover
lists in the ambient tree `T`, preserving weights, bucket expectations, and covering. -/
private lemma lift_subtree_dist {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {S : Finset V} (hS : IsSubtree hT S)
    {K : ℕ} {r : ℝ} {B : ℕ} (d : CoverDist (T.induce (S : Set V)) K r B) :
    ∃ es : List (ℝ × List (V × ℝ)),
      (∀ e ∈ es, 0 ≤ e.1) ∧
      (es.map Prod.fst).sum = 1 ∧
      (∀ e ∈ es,
        (∀ v ∈ S, ∃ b ∈ e.2, (T.dist b.1 v : ℝ) ≤ b.2 + 1) ∧
        e.2.length ≤ B ∧
        ∀ b ∈ e.2, 0 ≤ b.2 ∧ b.2 < r) ∧
      ∀ j : Fin K,
        (es.map fun e => e.1 * (bucketCount K r j (e.2.map Prod.snd) : ℝ)).sum = bucketExp d j := by
  classical
  have hlift_aux : ∀ (l : List (ℝ × List ℝ)),
      (∀ e ∈ l, 0 ≤ e.1) →
      (∀ e ∈ l, RealCovers (T.induce (S : Set V)) e.2 ∧ e.2.length ≤ B ∧
        ∀ x ∈ e.2, 0 ≤ x ∧ x < r) →
      ∃ es : List (ℝ × List (V × ℝ)),
        (∀ e ∈ es, 0 ≤ e.1) ∧
        (es.map Prod.fst).sum = (l.map Prod.fst).sum ∧
        (∀ e ∈ es,
          (∀ v ∈ S, ∃ b ∈ e.2, (T.dist b.1 v : ℝ) ≤ b.2 + 1) ∧
          e.2.length ≤ B ∧
          ∀ b ∈ e.2, 0 ≤ b.2 ∧ b.2 < r) ∧
        ∀ j : Fin K,
          (es.map fun e => e.1 * (bucketCount K r j (e.2.map Prod.snd) : ℝ)).sum =
            (l.map fun e => e.1 * (bucketCount K r j e.2 : ℝ)).sum := by
    intro l
    induction l with
    | nil =>
      intro _ _
      exact ⟨[], by simp, by simp, by simp, fun _ => by simp⟩
    | cons e rest ih =>
      intro hnn hval
      obtain ⟨es', hes'_nn, hes'_sum, hes'_val, hes'_exp⟩ := ih
        (fun e' h' => hnn e' (List.mem_cons_of_mem _ h'))
        (fun e' h' => hval e' (List.mem_cons_of_mem _ h'))
      obtain ⟨⟨cs, hcs⟩, hlen, hrads⟩ := hval e (List.mem_cons_self ..)
      let balls : List (V × ℝ) := (List.finRange e.2.length).map fun i => ((cs i).1, e.2[i])
      have hmap_snd : balls.map Prod.snd = e.2 := by
        dsimp only [balls]
        rw [List.map_map]
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp
      refine ⟨(e.1, balls) :: es', ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hnn e (List.mem_cons_self ..)
        · exact hes'_nn x hx'
      · simp [hes'_sum]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · refine ⟨?_, by simp [balls, hlen], ?_⟩
          · intro v hv
            obtain ⟨i, hi⟩ := hcs ⟨v, hv⟩
            refine ⟨((cs i).1, e.2[i]), ?_, ?_⟩
            · dsimp only [balls]
              exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
            · have hdist : T.dist (cs i).1 v ≤ (T.induce (S : Set V)).dist (cs i) ⟨v, hv⟩ :=
                dist_le_induce_dist (cs i) ⟨v, hv⟩ ((isSubtree_induce_isTree hT hS).1 _ _)
              have hdistR : (T.dist (cs i).1 v : ℝ) ≤
                  ((T.induce (S : Set V)).dist (cs i) ⟨v, hv⟩ : ℝ) := by exact_mod_cast hdist
              exact le_trans hdistR hi
          · intro b hb
            dsimp only [balls] at hb
            rw [List.mem_map] at hb
            rcases hb with ⟨i, _, rfl⟩
            exact hrads e.2[i] (List.getElem_mem i.2)
        · exact hes'_val x hx'
      · intro j
        simp only [List.map_cons, List.sum_cons, hmap_snd, hes'_exp j]
  obtain ⟨es, h1, h2, h3, h4⟩ := hlift_aux d.entries d.nonneg d.valid
  exact ⟨es, h1, by rw [h2, d.sum_one], h3, h4⟩

/-- `bucketCount` distributes additively over `List.flatten`. -/
private lemma bucketCount_flatten {V : Type*} (K : ℕ) (r : ℝ) (j : Fin K)
    (sel : List (List (V × ℝ))) :
    bucketCount K r j (sel.flatten.map Prod.snd) =
      (sel.map fun bs => bucketCount K r j (bs.map Prod.snd)).sum := by
  induction sel with
  | nil => simp [bucketCount]
  | cons bs rest ih =>
    simp only [List.flatten_cons, List.map_append, bucketCount_append, List.map_cons,
      List.sum_cons, ih]

/-- Every radius in `[0, r)` belongs to some bucket `j : Fin K` (`1 ≤ K`). -/
private lemma exists_inBucket {K : ℕ} (hK : 1 ≤ K) {r x : ℝ} (hx0 : 0 ≤ x) (hxr : x < r) :
    ∃ j : Fin K, inBucket K r j x := by
  have hr_pos : 0 < r := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hw_pos : 0 < r / K := div_pos hr_pos hK_pos
  let t : ℝ := x / (r / K)
  have ht0 : 0 ≤ t := div_nonneg hx0 (le_of_lt hw_pos)
  have htK : t < (K : ℝ) := by
    dsimp only [t]
    rw [div_lt_iff₀ hw_pos]
    have hsimp : (K : ℝ) * (r / K) = r := mul_div_cancel₀ r (ne_of_gt hK_pos)
    linarith
  let jNat : ℕ := ⌊t⌋₊
  have hj_lt : jNat < K := (Nat.floor_lt ht0).mpr htK
  refine ⟨⟨jNat, hj_lt⟩, ?_, ?_⟩
  · have hfl : (jNat : ℝ) ≤ t := Nat.floor_le ht0
    have hmul := mul_le_mul_of_nonneg_right hfl (le_of_lt hw_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hw_pos)] at hmul
  · have hlt : t < (jNat : ℝ) + 1 := Nat.lt_floor_add_one t
    have hmul := mul_lt_mul_of_pos_right hlt hw_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hw_pos)] at hmul

/-- Build the list of lifted cover distributions on a list of `L_piece`-minimal subtrees. -/
private lemma build_lifted_piece_dists {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {K N L_piece B₀ : ℕ}
    (hK : 1 ≤ K) (hN_pos : 1 ≤ N)
    {r δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hη_eq : η = δ ^ 2 / 10)
    (hN_tail : (1 - η) ^ (2 * N) ≤ δ) (hrN : 2 / δ ≤ (1 - η) ^ N * r) (hr_pos : 0 < r)
    (hL_ge : 2 / δ * r ≤ (L_piece : ℝ)) (hL_le : (L_piece : ℝ) ≤ 3 / δ * r)
    (hB₀_ge : 12 / (δ * (1 - η) ^ N) + 1 ≤ (B₀ : ℝ))
    (Ms : List (Finset V))
    (hMs : ∀ S ∈ Ms, ∃ (hS : IsSubtree hT S), IsMinimalTree (isSubtree_induce_isTree hT hS) L_piece) :
    ∃ ds : List (List (ℝ × List (V × ℝ))),
      ds.length = Ms.length ∧
      (∀ es ∈ ds, ∀ e ∈ es, 0 ≤ e.1) ∧
      (∀ es ∈ ds, (es.map Prod.fst).sum = 1) ∧
      (∀ es ∈ ds, ∀ e ∈ es, e.2.length ≤ B₀ ∧ ∀ b ∈ e.2, 0 ≤ b.2 ∧ b.2 < r) ∧
      List.Forall₂ (fun S es => ∀ e ∈ es, ∀ v ∈ S, ∃ b ∈ e.2, (T.dist b.1 v : ℝ) ≤ b.2 + 1)
        Ms ds ∧
      ∀ j : Fin K,
        (ds.map fun es => (es.map fun e => e.1 * (bucketCount K r j (e.2.map Prod.snd) : ℝ)).sum).sum ≤
          (1 + 10 * δ) * (((Ms.map fun S => (S.card - 1 : ℕ)).sum : ℕ) : ℝ) / r ^ 2 * (r / K) := by
  have h1mη_pos : 0 < 1 - η := by rw [hη_eq]; nlinarith
  have h1mηN_pos : 0 < (1 - η) ^ N := pow_pos h1mη_pos N
  induction Ms with
  | nil =>
    exact ⟨[], rfl, by simp, by simp, by simp, List.Forall₂.nil, fun _ => by simp⟩
  | cons S rest ih =>
    obtain ⟨hS, hmin⟩ := hMs S (List.mem_cons_self ..)
    obtain ⟨ds', hlen', hnn', hsum', hval', hfor', hexp'⟩ :=
      ih (fun S' h' => hMs S' (List.mem_cons_of_mem _ h'))
    have hsz_eq : treeSize (S : Set V) = S.card - 1 := by
      unfold treeSize; exact congrArg (· - 1) (Fintype.card_coe S)
    have hT_big : 2 / δ * r ≤ (treeSize (S : Set V) : ℝ) := by
      have : (L_piece : ℝ) ≤ (treeSize (S : Set V) : ℝ) := by exact_mod_cast hmin.1
      linarith
    obtain ⟨B, d, hB_le, hexp⟩ :=
      theorem_4_1 (isSubtree_induce_isTree hT hS) hK hδ0 hδ1 hη_eq hN_pos hN_tail hrN hT_big
    have hB_le_B0 : B ≤ B₀ := by
      have hsz_le : (treeSize (S : Set V) : ℝ) ≤ 2 * (L_piece : ℝ) := by
        exact_mod_cast isMinimalTree_le_two_mul (isSubtree_induce_isTree hT hS) hmin
      have h23 : 2 * (3 / δ * r) = 6 / δ * r := by ring
      have hsz_le6 : (treeSize (S : Set V) : ℝ) ≤ 6 / δ * r := by linarith
      have hdiv_le : 2 * (treeSize (S : Set V) : ℝ) / ((1 - η) ^ N * r) ≤
          12 / (δ * (1 - η) ^ N) := by
        have hden : 0 < (1 - η) ^ N * r := mul_pos h1mηN_pos hr_pos
        rw [div_le_div_iff₀ hden (mul_pos hδ0 h1mηN_pos)]
        have hmul := mul_le_mul_of_nonneg_right hsz_le6
          (mul_nonneg (le_of_lt hδ0) (le_of_lt h1mηN_pos))
        have hsimp1 : 6 / δ * r * (δ * (1 - η) ^ N) = 6 * ((1 - η) ^ N * r) := by
          field_simp [ne_of_gt hδ0]
        linarith
      have hBR : (B : ℝ) ≤ (B₀ : ℝ) := by linarith
      exact_mod_cast hBR
    obtain ⟨es, h1, h2, h3, h4⟩ := lift_subtree_dist hT hS (d.weaken hB_le_B0)
    refine ⟨es :: ds', by simp [hlen'], ?_, ?_, ?_, ?_, ?_⟩
    · intro es' hes'
      rcases List.mem_cons.mp hes' with rfl | h'
      · exact h1
      · exact hnn' es' h'
    · intro es' hes'
      rcases List.mem_cons.mp hes' with rfl | h'
      · exact h2
      · exact hsum' es' h'
    · intro es' hes' e he
      rcases List.mem_cons.mp hes' with rfl | h'
      · exact ⟨(h3 e he).2.1, (h3 e he).2.2⟩
      · exact hval' es' h' e he
    · exact List.Forall₂.cons (fun e he => (h3 e he).1) hfor'
    · intro j
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hj : (es.map fun e => e.1 * (bucketCount K r j (e.2.map Prod.snd) : ℝ)).sum ≤
          (1 + 10 * δ) * ((S.card - 1 : ℕ) : ℝ) / r ^ 2 * (r / K) := by
        rw [h4 j]
        change bucketExp d j ≤ _
        rw [← hsz_eq]
        exact hexp j
      have hsum_eq : (1 + 10 * δ) * ((S.card - 1 : ℕ) : ℝ) / r ^ 2 * (r / K) +
          (1 + 10 * δ) * (((rest.map fun S' => (S'.card - 1 : ℕ)).sum : ℕ) : ℝ) / r ^ 2 * (r / K) =
          (1 + 10 * δ) * (((S.card - 1 : ℕ) : ℝ) +
            (((rest.map fun S' => (S'.card - 1 : ℕ)).sum : ℕ) : ℝ)) / r ^ 2 * (r / K) := by ring
      linarith [hexp' j]

/-- Assemble a valid burning sequence of length `(K + 1) * (W_int + 1) + Q` from a bucketed ball
cover `balls` (with at most `W_int` balls per bucket) and a remainder subtree `S₀`. -/
private lemma burning_of_bucketed_balls {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : SimpleGraph V} (hT : T.IsTree)
    {S₀ : Finset V} (hS₀ : IsSubtree hT S₀) {L : List (Finset V)}
    (hcov : ∀ v : V, v ∈ S₀ ∨ ∃ S ∈ L, v ∈ S)
    {K W_int Q : ℕ} (hK : 1 ≤ K) (hQ : 1 ≤ Q) {r : ℝ}
    (hw_lt_W1 : r / (K : ℝ) < (W_int : ℝ) + 1)
    (balls : List (V × ℝ))
    (hballs_rads : ∀ b ∈ balls, 0 ≤ b.2 ∧ b.2 < r)
    (hballs_cov : ∀ S ∈ L, ∀ v ∈ S, ∃ b ∈ balls, (T.dist b.1 v : ℝ) ≤ b.2 + 1)
    (hbj_le : ∀ j : Fin K, bucketCount K r j (balls.map Prod.snd) ≤ W_int)
    (hS₀_sum : treeSize (S₀ : Set V) ≤ ((List.range Q).map fun q => (K + 1) * (W_int + 1) + q).sum) :
    ∃ x : Fin ((K + 1) * (W_int + 1) + Q) → V, IsBurningSequence T x := by
  classical
  let Rmax : ℕ := (K + 1) * (W_int + 1)
  let rs₀ : List ℕ := (List.range Q).map fun q => Rmax + q
  have hrs₀_ne : rs₀ ≠ [] := by
    dsimp only [rs₀]
    intro h0
    have := congrArg List.length h0
    simp at this
    omega
  obtain ⟨cs₀, hcs₀⟩ := lemma_3_2_nat (isSubtree_induce_isTree hT hS₀) rs₀ hrs₀_ne hS₀_sum
  have hrs₀_len : rs₀.length = Q := by simp [rs₀]
  let bj : Fin K → List (V × ℝ) := fun j => balls.filter fun b => decide (inBucket K r j b.2)
  have hbj_len : ∀ j : Fin K, (bj j).length ≤ W_int := by
    intro j
    have hlen_eq : (bj j).length = bucketCount K r j (balls.map Prod.snd) := by
      dsimp only [bj, bucketCount]
      rw [← List.countP_eq_length_filter, List.countP_map]
      rfl
    rw [hlen_eq]
    exact hbj_le j
  let k : ℕ := Rmax + Q
  let x : Fin k → V := fun i =>
    let rad := k - 1 - i.1
    if hR : Rmax ≤ rad then
      (cs₀ ⟨rad - Rmax, by rw [hrs₀_len]; omega⟩).1
    else if W_int + 1 ≤ rad then
      let jNat := rad / (W_int + 1) - 1
      let rem := rad % (W_int + 1)
      if hj : jNat < K then
        if hidx : 1 ≤ rem ∧ rem - 1 < (bj ⟨jNat, hj⟩).length then
          ((bj ⟨jNat, hj⟩)[rem - 1]'hidx.2).1
        else Classical.arbitrary V
      else Classical.arbitrary V
    else Classical.arbitrary V
  refine ⟨x, fun v => ?_⟩
  rcases hcov v with hv0 | ⟨S, hSL, hvS⟩
  · obtain ⟨q, hq⟩ := hcs₀ ⟨v, hv0⟩
    have hq_lt : q.1 < Q := by rw [← hrs₀_len]; exact q.2
    have hrad_val : rs₀[q] = Rmax + q.1 := by simp [rs₀]
    rw [hrad_val] at hq
    have hdist : T.dist (cs₀ q).1 v ≤ Rmax + q.1 :=
      le_trans (dist_le_induce_dist (cs₀ q) ⟨v, hv0⟩ ((isSubtree_induce_isTree hT hS₀).1 _ _)) hq
    let rad : ℕ := Rmax + q.1
    have hrad_lt : rad < k := by dsimp only [rad, k]; omega
    let idx : Fin k := ⟨k - 1 - rad, by omega⟩
    have hx_eq : x idx = (cs₀ q).1 := by
      dsimp only [x, idx]
      have hR : Rmax ≤ k - 1 - (k - 1 - rad) := by omega
      simp only [hR, ↓reduceDIte]
      congr 1; congr 1; apply Fin.ext; dsimp only; omega
    refine ⟨idx, hT.1 _ _, ?_⟩
    rw [hx_eq]
    dsimp only [idx]
    omega
  · obtain ⟨b, hb_balls, hdist_b⟩ := hballs_cov S hSL v hvS
    obtain ⟨hb0, hbr⟩ := hballs_rads b hb_balls
    obtain ⟨j, hj_in⟩ := exists_inBucket hK hb0 hbr
    have hb_bj : b ∈ bj j := by
      dsimp only [bj]
      rw [List.mem_filter]
      exact ⟨hb_balls, decide_eq_true hj_in⟩
    obtain ⟨idx_b, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hb_bj
    have hidx_le_W : idx_b < W_int := lt_of_lt_of_le hidx_lt (hbj_len j)
    let rad : ℕ := (j.1 + 1) * (W_int + 1) + (idx_b + 1)
    have hrad_lt_Rmax : rad < Rmax := by
      dsimp only [rad, Rmax]
      have hj1 : j.1 + 1 ≤ K := j.2
      nlinarith
    have hrad_lt_k : rad < k := by dsimp only [k]; omega
    let idx : Fin k := ⟨k - 1 - rad, by omega⟩
    have hx_eq : x idx = b.1 := by
      dsimp only [x, idx]
      have hrad_eq : k - 1 - (k - 1 - rad) = rad := by omega
      have hnotR : ¬ Rmax ≤ k - 1 - (k - 1 - rad) := by omega
      have hgeW : W_int + 1 ≤ k - 1 - (k - 1 - rad) := by
        rw [hrad_eq]; dsimp only [rad]; nlinarith
      simp only [hnotR, ↓reduceDIte, hgeW, ↓reduceIte]
      have hdiv : (k - 1 - (k - 1 - rad)) / (W_int + 1) = j.1 + 1 := by
        rw [hrad_eq]; dsimp only [rad]
        rw [mul_comm, Nat.mul_add_div (Nat.succ_pos W_int),
            Nat.div_eq_of_lt (by omega : idx_b + 1 < W_int + 1), add_zero]
      have hmod : (k - 1 - (k - 1 - rad)) % (W_int + 1) = idx_b + 1 := by
        rw [hrad_eq]; dsimp only [rad]
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : idx_b + 1 < W_int + 1)]
      have hj_lt : (k - 1 - (k - 1 - rad)) / (W_int + 1) - 1 < K := by
        rw [hdiv]; simp [j.2]
      have hfin_eq : (⟨(k - 1 - (k - 1 - rad)) / (W_int + 1) - 1, hj_lt⟩ : Fin K) = j := by
        apply Fin.ext; dsimp only; rw [hdiv]; omega
      have hrem_cond : 1 ≤ (k - 1 - (k - 1 - rad)) % (W_int + 1) ∧
          (k - 1 - (k - 1 - rad)) % (W_int + 1) - 1 <
            (bj ⟨(k - 1 - (k - 1 - rad)) / (W_int + 1) - 1, hj_lt⟩).length := by
        rw [hmod, hfin_eq]
        exact ⟨by omega, by simpa using hidx_lt⟩
      simp only [hj_lt, ↓reduceDIte]
      split_ifs with h1
      · have hget : (bj ⟨(k - 1 - (k - 1 - rad)) / (W_int + 1) - 1, hj_lt⟩)[
            (k - 1 - (k - 1 - rad)) % (W_int + 1) - 1]'h1.2 = (bj j)[idx_b]'hidx_lt := by
          congr 1
          · rw [hfin_eq]
          · rw [hmod]; omega
        rw [hget, hidx_eq]
      · exact False.elim (h1 hrem_cond)
    have hdist_le_rad : T.dist b.1 v ≤ rad := by
      have hrad_gt : b.2 + 1 < (rad : ℝ) := by
        have hb_lt : b.2 < ((j.1 : ℝ) + 1) * (r / (K : ℝ)) := hj_in.2
        have h1 : ((j.1 : ℝ) + 1) * (r / (K : ℝ)) < ((j.1 : ℝ) + 1) * ((W_int : ℝ) + 1) :=
          mul_lt_mul_of_pos_left hw_lt_W1 (by positivity)
        have hradR : (rad : ℝ) = ((j.1 : ℝ) + 1) * ((W_int : ℝ) + 1) + ((idx_b : ℝ) + 1) := by
          dsimp only [rad]; push_cast; ring
        have hidx_nn : (0 : ℝ) ≤ (idx_b : ℝ) := Nat.cast_nonneg _
        linarith
      have hdistR : (T.dist b.1 v : ℝ) < (rad : ℝ) := lt_of_le_of_lt hdist_b hrad_gt
      have hdistN : T.dist b.1 v < rad := by exact_mod_cast hdistR
      exact le_of_lt hdistN
    refine ⟨idx, hT.1 _ _, ?_⟩
    rw [hx_eq]
    dsimp only [idx]
    omega

end ProbabilisticRounding

/--
**Norin–Turcotte (2024): the burning number conjecture holds asymptotically.**

For every `ε > 0`, every sufficiently large connected graph on `n` vertices can be burned in
at most `(1 + ε) √n` rounds.

*Reference:* [NT24].
-/
theorem burning_number_conjecture.variants.norin_turcotte (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      n₀ ≤ Fintype.card V →
        (burningNumber G : ℝ) ≤ (1 + ε) * Real.sqrt (Fintype.card V) := by
  classical
  let δ : ℝ := min ε 1 / 40
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 / 40 := by dsimp only [δ]; have := min_le_right ε 1; linarith
  have h40δ_le : 40 * δ ≤ ε := by dsimp only [δ]; have := min_le_left ε 1; linarith
  let η : ℝ := δ ^ 2 / 10
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η < 1 := by dsimp only [η]; nlinarith only [hδ0, hδ1]
  obtain ⟨N, hN_pos, hN_tail⟩ := exists_geom_tail hη0 hη1 hδ0
  have h1mη_pos : 0 < 1 - η := by linarith
  have h1mηN_pos : 0 < (1 - η) ^ N := pow_pos h1mη_pos N
  let K : ℕ := ⌈1 / δ⌉₊
  have hK_ge : 1 / δ ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos_nat : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := by
      have : 1 ≤ 1 / δ := (one_le_div hδ0).mpr (by linarith)
      linarith
    exact_mod_cast this
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos_nat
  have h1K_le : 1 / (K : ℝ) ≤ δ := by
    rw [div_le_iff₀ hK_pos]
    have hmul := mul_le_mul_of_nonneg_left hK_ge (le_of_lt hδ0)
    have hsimp : δ * (1 / δ) = 1 := mul_one_div_cancel (ne_of_gt hδ0)
    linarith
  let Q : ℕ := ⌈2 / δ⌉₊ + 2
  have hQ_pos : 1 ≤ Q := by dsimp only [Q]; omega
  have hQ_ge : 2 / δ + 2 ≤ (Q : ℝ) := by
    dsimp only [Q]; rw [Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.le_ceil (2 / δ)]
  let B₀ : ℕ := ⌈12 / (δ * (1 - η) ^ N) + 1⌉₊
  have hB₀_ge : 12 / (δ * (1 - η) ^ N) + 1 ≤ (B₀ : ℝ) := Nat.le_ceil _
  have hB₀_pos : (0 : ℝ) ≤ (B₀ : ℝ) := Nat.cast_nonneg _
  let Rthr : ℝ := max 1
    (max (2 / (δ * (1 - η) ^ N))
      (max ((K : ℝ) / δ)
        (max ((B₀ : ℝ) ^ 2 * (K : ℝ) ^ 3 / (25 * δ ^ 2) + 1)
             (((K : ℝ) + 1 + (Q : ℝ)) / δ))))
  have hRthr_pos : 1 ≤ Rthr := le_max_left _ _
  let n₀ : ℕ := ⌈Rthr ^ 2⌉₊ + 1
  refine ⟨n₀, ?_⟩
  intro V _ G hGconn hn
  obtain ⟨T, hTG, hT⟩ := hGconn.exists_isTree_le
  let n : ℕ := Fintype.card V
  have hn_gt : Rthr ^ 2 < (n : ℝ) := by
    have h1 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : Rthr ^ 2 ≤ (⌈Rthr ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (n₀ : ℝ) = (⌈Rthr ^ 2⌉₊ : ℝ) + 1 := by dsimp only [n₀]; push_cast; ring
    linarith
  have hsqn_gt : Rthr < Real.sqrt (n : ℝ) := by
    have hsq : Real.sqrt (Rthr ^ 2) = Rthr := Real.sqrt_sq (by linarith)
    rw [← hsq]
    exact Real.sqrt_lt_sqrt (sq_nonneg Rthr) hn_gt
  have hsqn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := le_trans hRthr_pos (le_of_lt hsqn_gt)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hsqn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsqn_rN : 2 / (δ * (1 - η) ^ N) ≤ Real.sqrt (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hsqn_gt)
  have hsqn_Kd : (K : ℝ) / δ ≤ Real.sqrt (n : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_of_lt hsqn_gt)
  have hsqn_cheb : (B₀ : ℝ) ^ 2 * (K : ℝ) ^ 3 / (25 * δ ^ 2) + 1 ≤ Real.sqrt (n : ℝ) :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) (le_of_lt hsqn_gt)
  have hsqn_tail : ((K : ℝ) + 1 + (Q : ℝ)) / δ ≤ Real.sqrt (n : ℝ) :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) (le_of_lt hsqn_gt)
  let r : ℝ := (1 + 10 * δ) * Real.sqrt (n : ℝ)
  have hr_ge_sqn : Real.sqrt (n : ℝ) ≤ r := by
    dsimp only [r]; nlinarith only [hδ0, hsqn_pos]
  have hr_ge1 : 1 ≤ r := le_trans hsqn_ge1 hr_ge_sqn
  have hr_pos : 0 < r := by linarith
  let w : ℝ := r / (K : ℝ)
  have hw_pos : 0 < w := div_pos hr_pos hK_pos
  let W_int : ℕ := ⌊w⌋₊
  have hW_le : (W_int : ℝ) ≤ w := Nat.floor_le (le_of_lt hw_pos)
  have hw_lt_W1 : w < (W_int : ℝ) + 1 := Nat.lt_floor_add_one w
  have hrN_ge : 2 / δ ≤ (1 - η) ^ N * r := by
    have hmul := mul_le_mul_of_nonneg_left hsqn_rN (le_of_lt h1mηN_pos)
    have hsimp : (1 - η) ^ N * (2 / (δ * (1 - η) ^ N)) = 2 / δ := by
      field_simp [ne_of_gt hδ0, ne_of_gt h1mηN_pos]
    have hmul2 := mul_le_mul_of_nonneg_left hr_ge_sqn (le_of_lt h1mηN_pos)
    linarith
  let L_piece : ℕ := ⌈2 / δ * r⌉₊
  have hL_ge : 2 / δ * r ≤ (L_piece : ℝ) := Nat.le_ceil _
  have hL_pos : 1 ≤ L_piece := by
    have h1 : (1 : ℝ) ≤ (L_piece : ℝ) := by
      have h2 : 1 ≤ 2 / δ := (one_le_div hδ0).mpr (by linarith)
      have h3 : 1 ≤ 2 / δ * r := by nlinarith only [h2, hr_ge1]
      linarith
    exact_mod_cast h1
  obtain ⟨S₀, L, hS₀, hS₀_lt, hL_min, hcov, hsum_sz⟩ := exists_minimal_decomp hT hL_pos
  have hL_piece_lt : (L_piece : ℝ) ≤ 3 / δ * r := by
    have h1 : (L_piece : ℝ) < 2 / δ * r + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / δ := (one_le_div hδ0).mpr (by linarith)
    have h3 : 1 ≤ 1 / δ * r := by nlinarith only [h2, hr_ge1]
    have h4 : 2 / δ * r + 1 / δ * r = 3 / δ * r := by ring
    linarith
  obtain ⟨ds, hds_len, hds_nn, hds_sum, hds_val, hds_for, hds_exp⟩ :=
    build_lifted_piece_dists hT hK_pos_nat hN_pos hδ0 (by linarith) rfl hN_tail hrN_ge hr_pos
      hL_ge hL_piece_lt hB₀_ge L hL_min
  let totMean : Fin K → ℝ := fun j =>
    (ds.map fun es => (es.map fun e => e.1 * (bucketCount K r j (e.2.map Prod.snd) : ℝ)).sum).sum
  have htotMean_le : ∀ j : Fin K, totMean j ≤ (1 - 6 * δ) * w := by
    intro j
    have hsum_le_n : (((L.map fun S => (S.card - 1 : ℕ)).sum : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : (L.map fun S => S.card - 1).sum ≤ treeSize V := by omega
      have h2 : treeSize V ≤ n := Nat.sub_le _ _
      exact_mod_cast le_trans h1 h2
    have hr2 : r ^ 2 = (1 + 10 * δ) ^ 2 * (n : ℝ) := by
      dsimp only [r]; rw [mul_pow, hsqn_sq]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [← hsqn_sq]; positivity
    have h1_10δ : (1 + 10 * δ) * (n : ℝ) / r ^ 2 ≤ 1 - 6 * δ := by
      rw [hr2, div_le_iff₀ (mul_pos (by positivity) hn_pos)]
      have h1 : 1 ≤ (1 - 6 * δ) * (1 + 10 * δ) := by nlinarith only [hδ0, hδ1]
      have hconst : 1 + 10 * δ ≤ (1 - 6 * δ) * (1 + 10 * δ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + 10 * δ by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hconst (le_of_lt hn_pos)
      linarith
    have hstep1 : (1 + 10 * δ) * (((L.map fun S => (S.card - 1 : ℕ)).sum : ℕ) : ℝ) / r ^ 2 * w ≤
        (1 + 10 * δ) * (n : ℝ) / r ^ 2 * w := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hw_pos)
      apply div_le_div_of_nonneg_right _ (sq_nonneg r)
      exact mul_le_mul_of_nonneg_left hsum_le_n (by positivity)
    have hstep2 : (1 + 10 * δ) * (n : ℝ) / r ^ 2 * w ≤ (1 - 6 * δ) * w :=
      mul_le_mul_of_nonneg_right h1_10δ (le_of_lt hw_pos)
    exact le_trans (hds_exp j) (le_trans hstep1 hstep2)
  have hgap : ∀ j : Fin K, 5 * δ * w < (W_int : ℝ) - totMean j := by
    intro j
    have h1_le_δw : 1 ≤ δ * w := by
      dsimp only [w]
      have h1 : (K : ℝ) ≤ δ * r := by
        have hmul := mul_le_mul_of_nonneg_left hsqn_Kd (le_of_lt hδ0)
        have hsimp : δ * ((K : ℝ) / δ) = (K : ℝ) := mul_div_cancel₀ _ (ne_of_gt hδ0)
        have hmul2 := mul_le_mul_of_nonneg_left hr_ge_sqn (le_of_lt hδ0)
        linarith
      rw [mul_div_assoc', one_le_div hK_pos]
      exact h1
    linarith [htotMean_le j, hw_lt_W1]
  have hM_le : (ds.length : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hL_ge_all : ∀ S ∈ L, L_piece ≤ S.card - 1 := by
      intro S hSmem
      obtain ⟨_, hmin⟩ := hL_min S hSmem
      have hsz := hmin.1
      unfold treeSize at hsz
      have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
      rw [hcard] at hsz
      exact hsz
    have hmul_le : ∀ Ms : List (Finset V), (∀ S ∈ Ms, L_piece ≤ S.card - 1) →
        Ms.length * L_piece ≤ (Ms.map fun S => S.card - 1).sum := by
      intro Ms
      induction Ms with
      | nil => intro _; simp
      | cons S rest ih =>
        intro hMs
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have ha := hMs S (List.mem_cons_self ..)
        have hb := ih (fun S' h' => hMs S' (List.mem_cons_of_mem _ h'))
        nlinarith only [ha, hb]
    have hM_nat : L.length * L_piece ≤ n := by
      have h1 := hmul_le L hL_ge_all
      have h2 : treeSize V ≤ n := Nat.sub_le _ _
      omega
    have hMR : (L.length : ℝ) * (L_piece : ℝ) ≤ (n : ℝ) := by exact_mod_cast hM_nat
    have hL_ge_sqn : Real.sqrt (n : ℝ) ≤ (L_piece : ℝ) := by
      have h1 : 1 ≤ 2 / δ := (one_le_div hδ0).mpr (by linarith)
      have h2 : Real.sqrt (n : ℝ) ≤ 2 / δ * r := by nlinarith only [h1, hr_ge_sqn, hsqn_pos]
      linarith
    have hprod : (L.length : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
      calc (L.length : ℝ) * Real.sqrt (n : ℝ)
          ≤ (L.length : ℝ) * (L_piece : ℝ) :=
            mul_le_mul_of_nonneg_left hL_ge_sqn (Nat.cast_nonneg _)
        _ ≤ (n : ℝ) := hMR
        _ = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by rw [← sq, hsqn_sq]
    rw [hds_len]
    exact le_of_mul_le_mul_right hprod hsqn_pos
  let weights : Fin K → ℝ := fun j => 1 / ((W_int : ℝ) - totMean j) ^ 2
  have hweights_nn : ∀ j : Fin K, 0 ≤ weights j := fun j => by dsimp only [weights]; positivity
  obtain ⟨sel, hsel_for, hsel_pot⟩ := exists_chebyshev_selection (B := (B₀ : ℝ)) hB₀_pos
    (fun (bs : List (V × ℝ)) (j : Fin K) => (bucketCount K r j (bs.map Prod.snd) : ℝ))
    ds hds_nn hds_sum
    (fun es hes e he j => ⟨Nat.cast_nonneg _, by
      have h1 : bucketCount K r j (e.2.map Prod.snd) ≤ (e.2.map Prod.snd).length :=
        bucketCount_le_length K r j _
      rw [List.length_map] at h1
      exact_mod_cast le_trans h1 (hds_val es hes e he).1⟩)
    weights hweights_nn
  have hpot_lt1 : (ds.length : ℝ) * (B₀ : ℝ) ^ 2 * ∑ j : Fin K, weights j < 1 := by
    have hsum_w : ∑ j : Fin K, weights j ≤ (K : ℝ) / (25 * δ ^ 2 * w ^ 2) := by
      have hterm : ∀ j : Fin K, weights j ≤ 1 / (25 * δ ^ 2 * w ^ 2) := by
        intro j
        dsimp only [weights]
        have hpos1 : 0 < 5 * δ * w := by positivity
        have hgap_j := hgap j
        have hsq : 25 * δ ^ 2 * w ^ 2 ≤ ((W_int : ℝ) - totMean j) ^ 2 := by
          nlinarith only [hpos1, hgap_j]
        exact one_div_le_one_div_of_le (by positivity) hsq
      calc ∑ j : Fin K, weights j
          ≤ ∑ _j : Fin K, (1 / (25 * δ ^ 2 * w ^ 2)) := Finset.sum_le_sum fun j _ => hterm j
        _ = (K : ℝ) / (25 * δ ^ 2 * w ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hrhs_le : (ds.length : ℝ) * (B₀ : ℝ) ^ 2 * ∑ j : Fin K, weights j ≤
        (B₀ : ℝ) ^ 2 * (K : ℝ) ^ 3 / (25 * δ ^ 2) / Real.sqrt (n : ℝ) := by
      have h1 : (ds.length : ℝ) * (B₀ : ℝ) ^ 2 * ∑ j : Fin K, weights j ≤
          Real.sqrt (n : ℝ) * (B₀ : ℝ) ^ 2 * ((K : ℝ) / (25 * δ ^ 2 * w ^ 2)) := by
        have hA : (ds.length : ℝ) * (B₀ : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) * (B₀ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hM_le (sq_nonneg _)
        have hB : 0 ≤ ∑ j : Fin K, weights j := Finset.sum_nonneg fun j _ => hweights_nn j
        have hC : 0 ≤ Real.sqrt (n : ℝ) * (B₀ : ℝ) ^ 2 := by positivity
        calc (ds.length : ℝ) * (B₀ : ℝ) ^ 2 * ∑ j : Fin K, weights j
            ≤ Real.sqrt (n : ℝ) * (B₀ : ℝ) ^ 2 * ∑ j : Fin K, weights j :=
              mul_le_mul_of_nonneg_right hA hB
          _ ≤ Real.sqrt (n : ℝ) * (B₀ : ℝ) ^ 2 * ((K : ℝ) / (25 * δ ^ 2 * w ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum_w hC
      have h2 : Real.sqrt (n : ℝ) * (B₀ : ℝ) ^ 2 * ((K : ℝ) / (25 * δ ^ 2 * w ^ 2)) ≤
          (B₀ : ℝ) ^ 2 * (K : ℝ) ^ 3 / (25 * δ ^ 2) / Real.sqrt (n : ℝ) := by
        have hw_sq : w ^ 2 = r ^ 2 / (K : ℝ) ^ 2 := by dsimp only [w]; rw [div_pow]
        have hr2_ge : (n : ℝ) ≤ r ^ 2 := by
          rw [← hsqn_sq]; nlinarith only [hr_ge_sqn, hsqn_pos]
        have hrew : Real.sqrt (n : ℝ) * (B₀ : ℝ) ^ 2 * ((K : ℝ) / (25 * δ ^ 2 * w ^ 2)) =
            Real.sqrt (n : ℝ) * (B₀ : ℝ) ^ 2 * (K : ℝ) ^ 3 / (25 * δ ^ 2 * r ^ 2) := by
          rw [hw_sq]; field_simp [ne_of_gt hK_pos, ne_of_gt hδ0, ne_of_gt hr_pos]
        rw [hrew]
        have hrew2 : (B₀ : ℝ) ^ 2 * (K : ℝ) ^ 3 / (25 * δ ^ 2) / Real.sqrt (n : ℝ) =
            Real.sqrt (n : ℝ) * (B₀ : ℝ) ^ 2 * (K : ℝ) ^ 3 / (25 * δ ^ 2 * (n : ℝ)) := by
          rw [div_div, ← mul_div_mul_left _ _ (ne_of_gt hsqn_pos)]
          congr 1
          · ring
          · calc Real.sqrt (n : ℝ) * (25 * δ ^ 2 * Real.sqrt (n : ℝ))
                = 25 * δ ^ 2 * Real.sqrt (n : ℝ) ^ 2 := by ring
              _ = 25 * δ ^ 2 * (n : ℝ) := by rw [hsqn_sq]
        rw [hrew2]
        apply div_le_div_of_nonneg_left (by positivity)
          (mul_pos (by positivity) (by rw [← hsqn_sq]; positivity))
        exact mul_le_mul_of_nonneg_left hr2_ge (by positivity)
      exact le_trans h1 h2
    have hlt1 : (B₀ : ℝ) ^ 2 * (K : ℝ) ^ 3 / (25 * δ ^ 2) / Real.sqrt (n : ℝ) < 1 := by
      rw [div_lt_one hsqn_pos]
      linarith
    exact lt_of_le_of_lt hrhs_le hlt1
  let balls : List (V × ℝ) := sel.flatten
  have hballs_rads : ∀ b ∈ balls, 0 ≤ b.2 ∧ b.2 < r := by
    intro b hb
    dsimp only [balls] at hb
    rw [List.mem_flatten] at hb
    rcases hb with ⟨bs, hbs_sel, hb_bs⟩
    have haux : ∀ {l₁ : List (List (V × ℝ))} {l₂ : List (List (ℝ × List (V × ℝ)))},
        List.Forall₂ (fun a es => ∃ p : ℝ, (p, a) ∈ es) l₁ l₂ →
        (∀ es ∈ l₂, ∀ e ∈ es, ∀ b ∈ e.2, 0 ≤ b.2 ∧ b.2 < r) →
        ∀ bs ∈ l₁, ∀ b ∈ bs, 0 ≤ b.2 ∧ b.2 < r := by
      intro l₁ l₂ hfor
      induction hfor with
      | nil => intro _ _ h; simp at h
      | cons hhead _ ih =>
        intro hall bs' hbs' b' hb'
        rcases List.mem_cons.mp hbs' with rfl | h'
        · rcases hhead with ⟨p, hp⟩
          exact hall _ (List.mem_cons_self ..) (p, bs') hp b' hb'
        · exact ih (fun es' hes' => hall es' (List.mem_cons_of_mem _ hes')) bs' h' b' hb'
    exact haux hsel_for (fun es hes e he => (hds_val es hes e he).2) bs hbs_sel b hb_bs
  have hballs_cov : ∀ S ∈ L, ∀ v ∈ S, ∃ b ∈ balls, (T.dist b.1 v : ℝ) ≤ b.2 + 1 := by
    have haux : ∀ {Ms : List (Finset V)} {l₂ : List (List (ℝ × List (V × ℝ)))}
        {l₁ : List (List (V × ℝ))},
        List.Forall₂ (fun S es => ∀ e ∈ es, ∀ v ∈ S, ∃ b ∈ e.2, (T.dist b.1 v : ℝ) ≤ b.2 + 1) Ms l₂ →
        List.Forall₂ (fun a es => ∃ p : ℝ, (p, a) ∈ es) l₁ l₂ →
        ∀ S ∈ Ms, ∀ v ∈ S, ∃ b ∈ l₁.flatten, (T.dist b.1 v : ℝ) ≤ b.2 + 1 := by
      intro Ms l₂ l₁ h1 h2
      induction h1 generalizing l₁ with
      | nil => intro S hS; exact False.elim (List.not_mem_nil hS)
      | cons hhead _ ih =>
        cases h2 with
        | cons hsel_h hsel_t =>
          intro S hS v hv
          rcases List.mem_cons.mp hS with rfl | hS'
          · rcases hsel_h with ⟨p, hp⟩
            obtain ⟨b, hb, hdb⟩ := hhead (p, _) hp v hv
            exact ⟨b, List.mem_flatten.mpr ⟨_, List.mem_cons_self .., hb⟩, hdb⟩
          · obtain ⟨b, hb, hdb⟩ := ih hsel_t S hS' v hv
            rw [List.mem_flatten] at hb
            rcases hb with ⟨bs, hbs, hbbs⟩
            exact ⟨b, List.mem_flatten.mpr ⟨bs, List.mem_cons_of_mem _ hbs, hbbs⟩, hdb⟩
    exact haux hds_for hsel_for
  have hbj_le : ∀ j : Fin K, bucketCount K r j (balls.map Prod.snd) ≤ W_int := by
    intro j
    rw [bucketCount_flatten]
    have hcast_sum : (((sel.map fun bs => bucketCount K r j (bs.map Prod.snd)).sum : ℕ) : ℝ) =
        (sel.map fun bs => (bucketCount K r j (bs.map Prod.snd) : ℝ)).sum := by
      have haux : ∀ (l : List (List (V × ℝ))),
          (((l.map fun bs => bucketCount K r j (bs.map Prod.snd)).sum : ℕ) : ℝ) =
          (l.map fun bs => (bucketCount K r j (bs.map Prod.snd) : ℝ)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons bs rest ih => simp [ih]
      exact haux sel
    have hsingle : weights j *
        ((sel.map fun bs => (bucketCount K r j (bs.map Prod.snd) : ℝ)).sum - totMean j) ^ 2 < 1 := by
      have hterm_le : weights j *
          ((sel.map fun bs => (bucketCount K r j (bs.map Prod.snd) : ℝ)).sum - totMean j) ^ 2 ≤
          ∑ j' : Fin K, weights j' *
            ((sel.map fun bs => (bucketCount K r j' (bs.map Prod.snd) : ℝ)).sum - totMean j') ^ 2 :=
        Finset.single_le_sum
          (f := fun j' : Fin K => weights j' *
            ((sel.map fun bs => (bucketCount K r j' (bs.map Prod.snd) : ℝ)).sum - totMean j') ^ 2)
          (fun j' _ => mul_nonneg (hweights_nn j') (sq_nonneg _))
          (Finset.mem_univ j)
      exact lt_of_le_of_lt (le_trans hterm_le hsel_pot) hpot_lt1
    have hgap_pos : 0 < (W_int : ℝ) - totMean j := lt_trans (by positivity) (hgap j)
    have hlt_sq : ((sel.map fun bs => (bucketCount K r j (bs.map Prod.snd) : ℝ)).sum - totMean j) ^ 2 <
        ((W_int : ℝ) - totMean j) ^ 2 := by
      dsimp only [weights] at hsingle
      rwa [one_div, inv_mul_lt_iff₀ (sq_pos_of_pos hgap_pos), mul_one] at hsingle
    have hlt_R : (sel.map fun bs => (bucketCount K r j (bs.map Prod.snd) : ℝ)).sum < (W_int : ℝ) := by
      nlinarith only [hgap_pos, hlt_sq]
    rw [← hcast_sum] at hlt_R
    have hlt_N : (sel.map fun bs => bucketCount K r j (bs.map Prod.snd)).sum < W_int := by
      exact_mod_cast hlt_R
    exact le_of_lt hlt_N
  have hS₀_sum : treeSize (S₀ : Set V) ≤
      ((List.range Q).map fun q => (K + 1) * (W_int + 1) + q).sum := by
    have hsz : treeSize (S₀ : Set V) = S₀.card - 1 := by
      unfold treeSize; exact congrArg (· - 1) (Fintype.card_coe S₀)
    rw [hsz]
    have hS₀_le_R : ((S₀.card - 1 : ℕ) : ℝ) ≤ 2 / δ * r := by
      have h2 : S₀.card - 1 + 1 ≤ L_piece := hS₀_lt
      have h3 : ((S₀.card - 1 : ℕ) : ℝ) + 1 ≤ (L_piece : ℝ) := by exact_mod_cast h2
      have h4 : (L_piece : ℝ) < 2 / δ * r + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hr_le_Rmax : r ≤ (((K + 1) * (W_int + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have hKw : (K : ℝ) * w = r := mul_div_cancel₀ r (ne_of_gt hK_pos)
      have h1 : (K : ℝ) * w ≤ (K : ℝ) * ((W_int : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (le_of_lt hw_lt_W1) (le_of_lt hK_pos)
      have h2 : (0 : ℝ) ≤ (W_int : ℝ) + 1 := by positivity
      linarith
    have hrs₀_ge : Q * ((K + 1) * (W_int + 1)) ≤
        ((List.range Q).map fun q => (K + 1) * (W_int + 1) + q).sum := by
      have haux : ∀ m : ℕ, m * ((K + 1) * (W_int + 1)) ≤
          ((List.range m).map fun q => (K + 1) * (W_int + 1) + q).sum := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          nlinarith only [ih]
      exact haux Q
    have hQR : (Q : ℝ) * (((K + 1) * (W_int + 1) : ℕ) : ℝ) ≤
        (((List.range Q).map fun q => (K + 1) * (W_int + 1) + q).sum : ℝ) := by exact_mod_cast hrs₀_ge
    have h2Qr : 2 / δ * r ≤ (Q : ℝ) * r :=
      mul_le_mul_of_nonneg_right (by linarith [hQ_ge]) (le_of_lt hr_pos)
    have hQrR : (Q : ℝ) * r ≤ (Q : ℝ) * (((K + 1) * (W_int + 1) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hr_le_Rmax (Nat.cast_nonneg Q)
    have hleR : ((S₀.card - 1 : ℕ) : ℝ) ≤
        (((List.range Q).map fun q => (K + 1) * (W_int + 1) + q).sum : ℝ) := by linarith
    exact_mod_cast hleR
  have : Nonempty V := hGconn.nonempty
  obtain ⟨x, hburn⟩ := burning_of_bucketed_balls hT hS₀ hcov hK_pos_nat hQ_pos hw_lt_W1
    balls hballs_rads hballs_cov hbj_le hS₀_sum
  have hbn_le_k : burningNumber G ≤ (K + 1) * (W_int + 1) + Q := burningNumber_le_of_le hTG x hburn
  have hbnR : (burningNumber G : ℝ) ≤ (((K + 1) * (W_int + 1) + Q : ℕ) : ℝ) := by
    exact_mod_cast hbn_le_k
  have hk_le : (((K + 1) * (W_int + 1) + Q : ℕ) : ℝ) ≤ (1 + ε) * Real.sqrt (n : ℝ) := by
    have hk_eq : (((K + 1) * (W_int + 1) + Q : ℕ) : ℝ) =
        ((K : ℝ) + 1) * ((W_int : ℝ) + 1) + (Q : ℝ) := by push_cast; ring
    rw [hk_eq]
    have hstep1 : ((K : ℝ) + 1) * ((W_int : ℝ) + 1) + (Q : ℝ) ≤
        (1 + 1 / (K : ℝ)) * r + ((K : ℝ) + 1 + (Q : ℝ)) := by
      have hKw : ((K : ℝ) + 1) * w = (1 + 1 / (K : ℝ)) * r := by
        dsimp only [w]; field_simp [ne_of_gt hK_pos]
      have hmul : ((K : ℝ) + 1) * (W_int : ℝ) ≤ ((K : ℝ) + 1) * w :=
        mul_le_mul_of_nonneg_left hW_le (by positivity)
      linarith
    have hstep2 : (1 + 1 / (K : ℝ)) * r ≤ (1 + 12 * δ) * Real.sqrt (n : ℝ) := by
      have h1 : (1 + 1 / (K : ℝ)) * r ≤ (1 + δ) * r :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hr_pos)
      have h2 : (1 + δ) * (1 + 10 * δ) ≤ 1 + 12 * δ := by nlinarith only [hδ0, hδ1]
      have h3 : (1 + δ) * ((1 + 10 * δ) * Real.sqrt (n : ℝ)) ≤ (1 + 12 * δ) * Real.sqrt (n : ℝ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (le_of_lt hsqn_pos)
      exact le_trans h1 h3
    have hstep3 : ((K : ℝ) + 1 + (Q : ℝ)) ≤ δ * Real.sqrt (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsqn_tail (le_of_lt hδ0)
      have hsimp : δ * (((K : ℝ) + 1 + (Q : ℝ)) / δ) = (K : ℝ) + 1 + (Q : ℝ) :=
        mul_div_cancel₀ _ (ne_of_gt hδ0)
      linarith
    have hstep4 : (1 + 13 * δ) * Real.sqrt (n : ℝ) ≤ (1 + ε) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [h40δ_le, hδ0]) (le_of_lt hsqn_pos)
    linarith
  exact le_trans hbnR hk_le

end BurningNumberConjecture
