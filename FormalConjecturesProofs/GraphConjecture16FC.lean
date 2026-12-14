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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Written on the Wall II - Conjecture 16

Proof that for every finite connected simple graph `G` on at least two vertices,
$$2(\operatorname{rad}(G) - 1) + \max_{v \in V(G)} \alpha(N_G(v)) \le b(G),$$
where `b(G)` is the maximum order of an induced bipartite subgraph of `G`.

## Proof summary

For any vertex `v₀` in a connected graph `G` with `rad(G) ≥ r ≥ 2`, contracting the closed
neighborhood `N_G[v₀]` into a single vertex `none` yields a connected graph `G*` on
`Option {u // 2 ≤ G.dist v₀ u}` satisfying `rad(G*) ≥ r - 1`: for any `u` at distance `k + 1 ≥ 2`
from `v₀`, stepping one edge closer to `v₀` reaches `u₁` with `dist_G(v₀, u₁) = k`, and every
walk in `G*` from `some u` to `some z` (whether avoiding `none` or passing through `none`) bounds
`dist_G(u₁, z) ≤ dist_{G*}(some u, some z) + 1`.

Moreover, any disjoint independent sets `(X*, Y*)` in `G*` with `none ∈ X*` lift together with
any independent set `I ⊆ N_G(v₀)` to disjoint independent sets `X := {v₀} ∪ Y*` and
`Y := I ∪ (X* \ {none})` in `G` of total size `|X*| + |Y*| + |I|`. By induction on `r`, every
connected graph of radius at least `r` and every base vertex `v₀` admits disjoint independent sets
`(X, Y)` with `v₀ ∈ X` and `|X| + |Y| ≥ 2r` (using the contraction lift when `N_G(v₀)` is not a
clique, and swapping `v₀` into a solution from a non-clique neighborhood vertex otherwise).
Applying this to `G*` at a vertex `v₀` maximizing `α(N_G(v₀))` yields
`|X| + |Y| ≥ 2(r - 1) + max_{v} α(N_G(v))`.

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture16

open SimpleGraph

section Helpers

/-- Triangle inequality for graph distance in a connected graph. -/
private lemma dist_triangle_of_connected {α : Type*} {G : SimpleGraph α} (hconn : G.Connected)
    (u v w : α) : G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hconn v w).exists_walk_length_eq_dist
  have h := G.dist_le (p.append q)
  rw [Walk.length_append, hp, hq] at h
  exact h

/-- Step one edge closer to `v₀` along a shortest path from `v₀` to `w` when `1 ≤ G.dist v₀ w`. -/
private lemma exists_adj_dist_pred {α : Type*} {G : SimpleGraph α} (hconn : G.Connected)
    {v₀ w : α} (hpos : 1 ≤ G.dist v₀ w) :
    ∃ u₁ : α, G.Adj w u₁ ∧ G.dist v₀ u₁ = G.dist v₀ w - 1 := by
  obtain ⟨q₀, hq₀⟩ := (hconn v₀ w).exists_walk_length_eq_dist
  have haux : ∀ {a b : α} (p : G.Walk a b), w = a → v₀ = b → p.length = G.dist v₀ w →
      ∃ u₁ : α, G.Adj w u₁ ∧ G.dist v₀ u₁ = G.dist v₀ w - 1 := by
    intro a b p
    cases p with
    | nil => intro ha hb hlen; rw [Walk.length_nil] at hlen; omega
    | @cons _ y _ hay p' =>
      intro ha hb hlen
      subst ha; subst hb
      rw [Walk.length_cons] at hlen
      have hle : G.dist v₀ y ≤ G.dist v₀ w - 1 := by
        have := G.dist_le p'.reverse
        rw [Walk.length_reverse] at this
        omega
      have hge : G.dist v₀ w - 1 ≤ G.dist v₀ y := by
        have htri := dist_triangle_of_connected hconn v₀ y w
        have h1 : G.dist y w = 1 := G.dist_eq_one_iff_adj.mpr ((G.adj_comm w y).mp hay)
        omega
      exact ⟨y, hay, le_antisymm hle hge⟩
  exact haux q₀.reverse rfl rfl (by rw [Walk.length_reverse, hq₀])

/-- Vertex type for the contraction `G / N[v₀]`: `none` is the contracted closed neighborhood,
and `some u` represents vertices at distance at least `2` from `v₀`. -/
private abbrev ContractVert {α : Type*} (G : SimpleGraph α) (v₀ : α) : Type _ :=
  Option { u : α // 2 ≤ G.dist v₀ u }

/-- The graph `G* = G / N[v₀]` obtained by contracting the closed neighborhood `N[v₀]` into a
single vertex `none`. -/
private def contractBall {α : Type*} (G : SimpleGraph α) (v₀ : α) :
    SimpleGraph (ContractVert G v₀) where
  Adj x y := match x, y with
    | none, none => False
    | none, some u => G.dist v₀ u.1 = 2
    | some u, none => G.dist v₀ u.1 = 2
    | some u, some w => G.Adj u.1 w.1
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all [G.adj_comm]⟩
  loopless := ⟨fun x => by cases x <;> simp⟩

/-- From a walk in `G` of length `d` starting at `v₀` to `u`, if `2 ≤ d` and `G.dist v₀ u = d`,
there is a walk in `contractBall G v₀` from `none` to `some ⟨u, _⟩` of length `d - 1`. -/
private lemma contractBall_exists_walk_from_none {α : Type*} {G : SimpleGraph α} {v₀ : α}
    {u : α} (hu : 2 ≤ G.dist v₀ u) (hconn : G.Connected) :
    ∃ p : (contractBall G v₀).Walk none (some ⟨u, hu⟩), p.length = G.dist v₀ u - 1 := by
  have hrec : ∀ n : ℕ, ∀ (w : α) (hw : 2 ≤ G.dist v₀ w), G.dist v₀ w = n →
      ∃ p : (contractBall G v₀).Walk none (some ⟨w, hw⟩), p.length = n - 1 := by
    intro n
    induction n with
    | zero => intro w hw h0; omega
    | succ m ih =>
      intro w hw hdw
      by_cases hm1 : m = 1
      · have h2 : (contractBall G v₀).Adj none (some ⟨w, hw⟩) := by
          change G.dist v₀ w = 2; omega
        exact ⟨Walk.cons h2 Walk.nil, by simp [hm1]⟩
      · have hm2 : 2 ≤ m := by omega
        rcases exists_adj_dist_pred hconn (by omega : 1 ≤ G.dist v₀ w) with ⟨y, hwy, hdy⟩
        have hdy_eq : G.dist v₀ y = m := by omega
        have hy2 : 2 ≤ G.dist v₀ y := by omega
        rcases ih y hy2 hdy_eq with ⟨p, hplen⟩
        have hadj : (contractBall G v₀).Adj (some ⟨y, hy2⟩) (some ⟨w, hw⟩) :=
          (G.adj_comm w y).mp hwy
        refine ⟨p.append (Walk.cons hadj Walk.nil), ?_⟩
        rw [Walk.length_append, hplen, Walk.length_cons, Walk.length_nil]
        omega
  exact hrec (G.dist v₀ u) u hu rfl

/-- Any walk in `contractBall G v₀` from `none` to `some u` has length at least `G.dist v₀ u.1 - 1`. -/
private lemma dist_le_length_add_one_of_contractWalk {α : Type*} {G : SimpleGraph α} {v₀ : α}
    (hconn : G.Connected) {u : { u : α // 2 ≤ G.dist v₀ u }}
    (p : (contractBall G v₀).Walk none (some u)) :
    G.dist v₀ u.1 ≤ p.length + 1 := by
  have hrev : ∀ {y z : ContractVert G v₀} (q : (contractBall G v₀).Walk y z), z = none →
      ∀ (a : { u : α // 2 ≤ G.dist v₀ u }), y = some a → G.dist v₀ a.1 ≤ q.length + 1 := by
    intro y z q
    induction q with
    | nil =>
      intro hz a hy
      exact absurd (hy.symm.trans hz) (Option.some_ne_none a)
    | @cons x b c hxb q' ih =>
      intro hc a hx
      subst hx; subst hc
      cases b with
      | none =>
        have h2 : G.dist v₀ a.1 = 2 := hxb
        simp only [Walk.length_cons]
        omega
      | some w =>
        have ihw := ih rfl w rfl
        have h1 : G.dist w.1 a.1 = 1 := G.dist_eq_one_iff_adj.mpr ((G.adj_comm a.1 w.1).mp hxb)
        have htri := dist_triangle_of_connected hconn v₀ w.1 a.1
        simp only [Walk.length_cons]
        omega
  have h := hrev p.reverse rfl u rfl
  rwa [Walk.length_reverse] at h

/-- Exact distance from `none` in `contractBall G v₀`: `dist_{G*}(none, some u) = dist_G(v₀, u) - 1`. -/
private lemma contractBall_dist_none {α : Type*} {G : SimpleGraph α} {v₀ : α}
    (hconn : G.Connected) (u : { u : α // 2 ≤ G.dist v₀ u }) :
    (contractBall G v₀).dist none (some u) = G.dist v₀ u.1 - 1 := by
  rcases contractBall_exists_walk_from_none u.2 hconn with ⟨p₀, hp₀⟩
  have hle : (contractBall G v₀).dist none (some u) ≤ G.dist v₀ u.1 - 1 :=
    hp₀ ▸ (contractBall G v₀).dist_le p₀
  have hreach : (contractBall G v₀).Reachable none (some u) := ⟨p₀⟩
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  have hge := dist_le_length_add_one_of_contractWalk hconn q
  omega

/-- `contractBall G v₀` is connected whenever `G` is connected. -/
private lemma contractBall_connected {α : Type*} {G : SimpleGraph α} {v₀ : α}
    (hconn : G.Connected) : (contractBall G v₀).Connected := by
  have hfrom : ∀ x : ContractVert G v₀, (contractBall G v₀).Reachable none x := by
    intro x
    cases x with
    | none => exact Reachable.refl none
    | some u =>
      rcases contractBall_exists_walk_from_none u.2 hconn with ⟨p, _⟩
      exact ⟨p⟩
  exact ⟨fun x y => (hfrom x).symm.trans (hfrom y)⟩

/-- A walk in `contractBall G v₀` between `some u` and `some w` that avoids `none` lifts to a walk
in `G` of the exact same length. -/
private lemma walk_lift_avoiding_none {α : Type*} {G : SimpleGraph α} {v₀ : α} :
    ∀ {x y : ContractVert G v₀} (p : (contractBall G v₀).Walk x y),
      none ∉ p.support →
      ∀ (u : { u : α // 2 ≤ G.dist v₀ u }) (w : { w : α // 2 ≤ G.dist v₀ w }),
        x = some u → y = some w →
        ∃ q : G.Walk u.1 w.1, q.length = p.length := by
  intro x y p
  induction p with
  | nil =>
    intro _ u w hx hy
    have huw : u = w := Option.some.inj (hx.symm.trans hy)
    subst huw
    exact ⟨Walk.nil, rfl⟩
  | @cons a b c hab p' ih =>
    intro hne u w ha hc
    subst ha
    cases b with
    | none =>
      exfalso
      apply hne
      simp [Walk.support_cons]
    | some m =>
      have hne' : none ∉ p'.support := fun h => hne (by simp [Walk.support_cons, h])
      rcases ih hne' m w rfl hc with ⟨q, hqlen⟩
      have hab' : G.Adj u.1 m.1 := hab
      exact ⟨Walk.cons hab' q, by rw [Walk.length_cons, Walk.length_cons, hqlen]⟩

/-- Contraction of `N_G[v₀]` drops the lower bound on eccentricities by at most `1`:
if every vertex of `G` has a vertex at distance at least `r` (`r ≥ 2`), then every vertex of
`contractBall G v₀` has a vertex at distance at least `r - 1`. -/
private lemma contractBall_eccent_ge {α : Type*} {G : SimpleGraph α} {v₀ : α}
    (hconn : G.Connected) {r : ℕ} (hr : 2 ≤ r)
    (hrad : ∀ u : α, ∃ z : α, r ≤ G.dist u z) :
    ∀ x : ContractVert G v₀, ∃ y : ContractVert G v₀, r - 1 ≤ (contractBall G v₀).dist x y := by
  classical
  have hcStar := contractBall_connected hconn (v₀ := v₀)
  intro x
  cases x with
  | none =>
    rcases hrad v₀ with ⟨z, hz⟩
    have hz2 : 2 ≤ G.dist v₀ z := le_trans hr hz
    refine ⟨some ⟨z, hz2⟩, ?_⟩
    rw [contractBall_dist_none hconn]
    dsimp only
    omega
  | some u =>
    -- Step one edge closer from `u.1` to `v₀` along a shortest path!
    rcases exists_adj_dist_pred hconn (by have := u.2; omega : 1 ≤ G.dist v₀ u.1) with
      ⟨u₁, huu₁, hu₁_dist⟩
    -- Pick a vertex `z` in `G` at distance `≥ r` from `u₁`!
    rcases hrad u₁ with ⟨z, hz⟩
    by_cases hz2 : 2 ≤ G.dist v₀ z
    · refine ⟨some ⟨z, hz2⟩, ?_⟩
      obtain ⟨p, hplen⟩ := (hcStar (some u) (some ⟨z, hz2⟩)).exists_walk_length_eq_dist
      by_cases hnone : none ∈ p.support
      · -- `p` visits `none`: split `p` at `none`!
        let p₁ := p.takeUntil none hnone
        let p₂ := p.dropUntil none hnone
        have hspec : p₁.append p₂ = p := Walk.take_spec p hnone
        have hlen_split : p₁.length + p₂.length = p.length := by
          rw [← Walk.length_append, hspec]
        have h1 : G.dist v₀ u.1 - 1 ≤ p₁.length := by
          have := (contractBall G v₀).dist_le p₁.reverse
          rw [Walk.length_reverse, contractBall_dist_none hconn] at this
          exact this
        have h2 : G.dist v₀ z - 1 ≤ p₂.length := by
          have := (contractBall G v₀).dist_le p₂
          rw [contractBall_dist_none hconn] at this
          exact this
        have htri := dist_triangle_of_connected hconn u₁ v₀ z
        rw [G.dist_comm (u := u₁) (v := v₀)] at htri
        omega
      · -- `p` avoids `none`: lift `p` to a walk in `G`!
        rcases walk_lift_avoiding_none p hnone u ⟨z, hz2⟩ rfl rfl with ⟨qG, hqGlen⟩
        have hduz : G.dist u.1 z ≤ p.length := hqGlen ▸ G.dist_le qG
        have htri := dist_triangle_of_connected hconn u₁ u.1 z
        have hdu1u : G.dist u₁ u.1 = 1 := G.dist_eq_one_iff_adj.mpr ((G.adj_comm u.1 u₁).mp huu₁)
        omega
    · -- `z ∈ N_G[v₀]`: witness `y = none`!
      refine ⟨none, ?_⟩
      rw [(contractBall G v₀).dist_comm, contractBall_dist_none hconn]
      have htri := dist_triangle_of_connected hconn u₁ v₀ z
      rw [G.dist_comm (u := u₁) (v := v₀)] at htri
      omega

/-- Lifting disjoint independent sets `(X*, Y*)` with `none ∈ X*` from `contractBall G v₀` to `G`
together with an independent set `I ⊆ N_G(v₀)` yields disjoint independent sets `(X, Y)` in `G`
with `v₀ ∈ X` and `|X| + |Y| = |X*| + |Y*| + |I|`. -/
private lemma lift_bipartite_from_contractBall {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {v₀ : α}
    {Xstar Ystar : Finset (ContractVert G v₀)}
    (hdisj : Disjoint Xstar Ystar)
    (hXstar : (contractBall G v₀).IsIndepSet (Xstar : Set (ContractVert G v₀)))
    (hYstar : (contractBall G v₀).IsIndepSet (Ystar : Set (ContractVert G v₀)))
    (hnoneX : none ∈ Xstar)
    {I : Finset α} (hI_nb : ∀ a ∈ I, G.Adj v₀ a) (hI_indep : G.IsIndepSet (I : Set α)) :
    ∃ X Y : Finset α, Disjoint X Y ∧ G.IsIndepSet (X : Set α) ∧ G.IsIndepSet (Y : Set α) ∧
      v₀ ∈ X ∧ X.card + Y.card = Xstar.card + Ystar.card + I.card := by
  classical
  let Xsub : Finset { u : α // 2 ≤ G.dist v₀ u } :=
    Finset.univ.filter (fun u => some u ∈ Xstar)
  let Ysub : Finset { u : α // 2 ≤ G.dist v₀ u } :=
    Finset.univ.filter (fun u => some u ∈ Ystar)
  let X' : Finset α := Ysub.image Subtype.val
  let Y' : Finset α := Xsub.image Subtype.val
  let X : Finset α := insert v₀ X'
  let Y : Finset α := I ∪ Y'
  have hYstar_none : none ∉ Ystar := Finset.disjoint_left.mp hdisj hnoneX
  have hcard_X' : X'.card = Ystar.card := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_bij (fun u _ => some u) ?_ ?_ ?_
    · intro u hu; exact (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ h; exact Option.some.inj h
    · intro x hx
      cases x with
      | none => exact absurd hx hYstar_none
      | some u => exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hcard_Y' : Y'.card = Xstar.card - 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    have hbij : Xsub.card = (Xstar.erase none).card := by
      refine Finset.card_bij (fun u _ => some u) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_erase.mpr ⟨Option.some_ne_none u, (Finset.mem_filter.mp hu).2⟩
      · intro u₁ _ u₂ _ h; exact Option.some.inj h
      · intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxne, hxX⟩
        cases x with
        | none => exact absurd rfl hxne
        | some u => exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxX⟩, rfl⟩
    rw [hbij, Finset.card_erase_of_mem hnoneX]
  have hv₀_nX' : v₀ ∉ X' := by
    intro h
    rcases Finset.mem_image.mp h with ⟨u, _, hu⟩
    have := u.2; rw [hu, G.dist_self] at this; omega
  have hdisj_IY' : Disjoint I Y' := by
    rw [Finset.disjoint_left]
    intro a haI haY'
    rcases Finset.mem_image.mp haY' with ⟨u, _, rfl⟩
    have h1 : G.dist v₀ u.1 = 1 := G.dist_eq_one_iff_adj.mpr (hI_nb u.1 haI)
    have := u.2; omega
  have hdisj_XY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro a haX haY
    rcases Finset.mem_insert.mp haX with rfl | haX'
    · rcases Finset.mem_union.mp haY with haI | haY'
      · exact G.loopless.irrefl a (hI_nb a haI)
      · rcases Finset.mem_image.mp haY' with ⟨u, _, hu⟩
        have := u.2; rw [hu, G.dist_self] at this; omega
    · rcases Finset.mem_image.mp haX' with ⟨u, huYsub, rfl⟩
      rcases Finset.mem_union.mp haY with haI | haY'
      · have h1 : G.dist v₀ u.1 = 1 := G.dist_eq_one_iff_adj.mpr (hI_nb u.1 haI)
        have := u.2; omega
      · rcases Finset.mem_image.mp haY' with ⟨w, hwXsub, hw⟩
        have huw : w = u := Subtype.ext hw
        subst huw
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_filter.mp hwXsub).2 (Finset.mem_filter.mp huYsub).2
  have hX_indep : G.IsIndepSet (X : Set α) := by
    intro a ha b hb hab hadj
    rcases Finset.mem_insert.mp ha with rfl | haX' <;>
    rcases Finset.mem_insert.mp hb with rfl | hbX'
    · exact hab rfl
    · rcases Finset.mem_image.mp hbX' with ⟨u, _, rfl⟩
      have h1 : G.dist a u.1 = 1 := G.dist_eq_one_iff_adj.mpr hadj
      have := u.2; omega
    · rcases Finset.mem_image.mp haX' with ⟨u, _, rfl⟩
      have h1 : G.dist b u.1 = 1 := G.dist_eq_one_iff_adj.mpr ((G.adj_comm u.1 b).mp hadj)
      have := u.2; omega
    · rcases Finset.mem_image.mp haX' with ⟨u, huY, rfl⟩
      rcases Finset.mem_image.mp hbX' with ⟨w, hwY, rfl⟩
      have hne : (some u : ContractVert G v₀) ≠ some w := fun h =>
        hab (congrArg Subtype.val (Option.some.inj h))
      exact hYstar (Finset.mem_filter.mp huY).2 (Finset.mem_filter.mp hwY).2 hne hadj
  have hY_indep : G.IsIndepSet (Y : Set α) := by
    intro a ha b hb hab hadj
    rcases Finset.mem_union.mp ha with haI | haY' <;>
    rcases Finset.mem_union.mp hb with hbI | hbY'
    · exact hI_indep haI hbI hab hadj
    · rcases Finset.mem_image.mp hbY' with ⟨u, huX, rfl⟩
      have hne2 : G.dist v₀ u.1 ≠ 2 := fun h2 =>
        hXstar hnoneX (Finset.mem_filter.mp huX).2 (Option.some_ne_none u).symm h2
      have hle2 : G.dist v₀ u.1 ≤ 2 :=
        G.dist_le (Walk.cons (hI_nb a haI) (Walk.cons hadj Walk.nil))
      have := u.2; omega
    · rcases Finset.mem_image.mp haY' with ⟨u, huX, rfl⟩
      have hne2 : G.dist v₀ u.1 ≠ 2 := fun h2 =>
        hXstar hnoneX (Finset.mem_filter.mp huX).2 (Option.some_ne_none u).symm h2
      have hle2 : G.dist v₀ u.1 ≤ 2 :=
        G.dist_le (Walk.cons (hI_nb b hbI) (Walk.cons ((G.adj_comm u.1 b).mp hadj) Walk.nil))
      have := u.2; omega
    · rcases Finset.mem_image.mp haY' with ⟨u, huX, rfl⟩
      rcases Finset.mem_image.mp hbY' with ⟨w, hwX, rfl⟩
      have hne : (some u : ContractVert G v₀) ≠ some w := fun h =>
        hab (congrArg Subtype.val (Option.some.inj h))
      exact hXstar (Finset.mem_filter.mp huX).2 (Finset.mem_filter.mp hwX).2 hne hadj
  have hXstar_pos : 1 ≤ Xstar.card := Finset.card_pos.mpr ⟨none, hnoneX⟩
  refine ⟨X, Y, hdisj_XY, hX_indep, hY_indep, Finset.mem_insert_self v₀ X', ?_⟩
  rw [Finset.card_insert_of_notMem hv₀_nX', Finset.card_union_of_disjoint hdisj_IY',
    hcard_X', hcard_Y']
  omega

/-- If `N_G(v₀)` is a clique, any pair of disjoint independent sets `(X', Y')` can be adjusted
without losing vertices so that `v₀ ∈ X`. -/
private lemma clique_nbhd_swap {α : Type*} [DecidableEq α] {G : SimpleGraph α} {v₀ : α}
    (hclique : ∀ a b : α, G.Adj v₀ a → G.Adj v₀ b → a ≠ b → G.Adj a b)
    {X' Y' : Finset α} (hdisj : Disjoint X' Y')
    (hX' : G.IsIndepSet (X' : Set α)) (hY' : G.IsIndepSet (Y' : Set α)) :
    ∃ X Y : Finset α, Disjoint X Y ∧ G.IsIndepSet (X : Set α) ∧ G.IsIndepSet (Y : Set α) ∧
      v₀ ∈ X ∧ X'.card + Y'.card ≤ X.card + Y.card := by
  by_cases hvX : v₀ ∈ X'
  · exact ⟨X', Y', hdisj, hX', hY', hvX, le_rfl⟩
  · by_cases hvY : v₀ ∈ Y'
    · exact ⟨Y', X', hdisj.symm, hY', hX', hvY, by omega⟩
    · by_cases hex : ∃ u ∈ X', G.Adj v₀ u
      · rcases hex with ⟨u, huX', hv₀u⟩
        let X := insert v₀ (X'.erase u)
        have hdisj' : Disjoint X Y' := by
          rw [Finset.disjoint_left]
          intro a haX haY
          rcases Finset.mem_insert.mp haX with rfl | ha'
          · exact hvY haY
          · exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase ha') haY
        have hX_indep : G.IsIndepSet (X : Set α) := by
          intro a ha b hb hab hadj
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact hab rfl
          · rcases Finset.mem_erase.mp hb' with ⟨hbu, hbX'⟩
            exact hX' huX' hbX' hbu.symm (hclique u b hv₀u hadj hbu.symm)
          · rcases Finset.mem_erase.mp ha' with ⟨hau, haX'⟩
            exact hX' huX' haX' hau.symm (hclique u a hv₀u ((G.adj_comm a b).mp hadj) hau.symm)
          · exact hX' (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb') hab hadj
        have hv₀_n : v₀ ∉ X'.erase u := fun h => hvX (Finset.mem_of_mem_erase h)
        have hcard : X.card = X'.card := by
          rw [Finset.card_insert_of_notMem hv₀_n, Finset.card_erase_of_mem huX']
          have := Finset.card_pos.mpr ⟨u, huX'⟩; omega
        exact ⟨X, Y', hdisj', hX_indep, hY', Finset.mem_insert_self v₀ _, by omega⟩
      · push Not at hex
        let X := insert v₀ X'
        have hdisj' : Disjoint X Y' := by
          rw [Finset.disjoint_left]
          intro a haX haY
          rcases Finset.mem_insert.mp haX with rfl | ha'
          · exact hvY haY
          · exact Finset.disjoint_left.mp hdisj ha' haY
        have hX_indep : G.IsIndepSet (X : Set α) := by
          intro a ha b hb hab hadj
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact hab rfl
          · exact hex b hb' hadj
          · exact hex a ha' ((G.adj_comm a b).mp hadj)
          · exact hX' ha' hb' hab hadj
        refine ⟨X, Y', hdisj', hX_indep, hY', Finset.mem_insert_self v₀ _, ?_⟩
        rw [Finset.card_insert_of_notMem hvX]; omega

/-- A connected graph where every vertex's neighborhood is a clique is complete (every pair of
distinct vertices is adjacent). -/
private lemma adj_of_forall_nbhd_clique {α : Type*} {G : SimpleGraph α} (hconn : G.Connected)
    (hclique : ∀ v a b : α, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b)
    {x y : α} (hxy : x ≠ y) : G.Adj x y := by
  obtain ⟨p⟩ := hconn x y
  induction p with
  | nil => exact absurd rfl hxy
  | @cons a b c hab p' ih =>
    by_cases hbc : b = c
    · subst hbc; exact hab
    · have hadj_bc : G.Adj b c := ih hbc
      exact hclique b a c ((G.adj_comm a b).mp hab) hadj_bc hxy

/-- Key inductive theorem: in any finite connected graph `G` on at least two vertices with all
eccentricities at least `r` (`r ≥ 1`), for every base vertex `v₀` there exist disjoint independent
sets `X, Y` with `v₀ ∈ X` and `2 * r ≤ |X| + |Y|`. -/
private lemma exists_bipartite_containing_ge_two_mul {r : ℕ} (hr : 1 ≤ r) :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α), G.Connected →
      (∀ u : α, ∃ z : α, r ≤ G.dist u z) →
      ∀ v₀ : α, ∃ X Y : Finset α, Disjoint X Y ∧
        G.IsIndepSet (X : Set α) ∧ G.IsIndepSet (Y : Set α) ∧
        v₀ ∈ X ∧ 2 * r ≤ X.card + Y.card := by
  induction r with
  | zero => omega
  | succ m ih =>
    intro α _ _ _ G hconn hrad v₀
    by_cases hm : m = 0
    · -- Base case `r = 1`: take `X = {v₀}` and `Y = {u}` for any `u ≠ v₀`.
      subst hm
      rcases exists_ne v₀ with ⟨u, huv⟩
      refine ⟨{v₀}, {u}, Finset.disjoint_singleton.mpr huv.symm, ?_, ?_,
        Finset.mem_singleton_self v₀, by simp⟩
      · intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
      · intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
    · -- Inductive step `r = m + 1 ≥ 2`.
      have hm1 : 1 ≤ m := by omega
      have hr2 : 2 ≤ m + 1 := by omega
      -- Helper handling any vertex `w` whose neighborhood is NOT a clique.
      have hnonclique : ∀ w : α,
          (∃ a b : α, G.Adj w a ∧ G.Adj w b ∧ a ≠ b ∧ ¬ G.Adj a b) →
          ∃ X Y : Finset α, Disjoint X Y ∧ G.IsIndepSet (X : Set α) ∧ G.IsIndepSet (Y : Set α) ∧
            w ∈ X ∧ 2 * (m + 1) ≤ X.card + Y.card := by
        intro w ⟨a, b, hwa, hwb, hab, hnab⟩
        have hconnStar := contractBall_connected hconn (v₀ := w)
        have hradStar := contractBall_eccent_ge hconn hr2 hrad (v₀ := w)
        have hntStar : Nontrivial (ContractVert G w) := by
          rcases hrad w with ⟨z, hz⟩
          exact ⟨none, some ⟨z, le_trans hr2 hz⟩, (Option.some_ne_none _).symm⟩
        rcases ih hm1 (contractBall G w) hconnStar hradStar none with
          ⟨Xstar, Ystar, hdisj, hXs, hYs, hnoneX, hsz⟩
        let I : Finset α := {a, b}
        have hI_nb : ∀ u ∈ I, G.Adj w u := by
          intro u hu; simp only [I, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        have hI_indep : G.IsIndepSet (I : Set α) := by
          intro x hx y hy hxy hadj
          simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with hxa | hxb <;> rcases hy with hya | hyb
          · exact hxy (hxa.trans hya.symm)
          · rw [hxa, hyb] at hadj; exact hnab hadj
          · rw [hxb, hya] at hadj; exact hnab ((G.adj_comm b a).mp hadj)
          · exact hxy (hxb.trans hyb.symm)
        rcases lift_bipartite_from_contractBall hdisj hXs hYs hnoneX hI_nb hI_indep with
          ⟨X, Y, hXY, hXi, hYi, hwX, hcard⟩
        have hIcard : I.card = 2 := Finset.card_pair hab
        exact ⟨X, Y, hXY, hXi, hYi, hwX, by omega⟩
      by_cases hv₀_nc : ∃ a b : α, G.Adj v₀ a ∧ G.Adj v₀ b ∧ a ≠ b ∧ ¬ G.Adj a b
      · exact hnonclique v₀ hv₀_nc
      · -- `N_G(v₀)` is a clique; since `r ≥ 2`, `G` is not complete, so some vertex `v₁` has
        -- non-clique neighborhood!
        have hv₀_cl : ∀ a b : α, G.Adj v₀ a → G.Adj v₀ b → a ≠ b → G.Adj a b := by
          intro a b ha hb hab
          by_contra hnab
          exact hv₀_nc ⟨a, b, ha, hb, hab, hnab⟩
        have hex_nc : ∃ v₁ : α, ∃ a b : α, G.Adj v₁ a ∧ G.Adj v₁ b ∧ a ≠ b ∧ ¬ G.Adj a b := by
          by_contra hall
          push Not at hall
          rcases hrad v₀ with ⟨z, hz⟩
          have hv₀z : v₀ ≠ z := by
            intro h; subst h; rw [G.dist_self] at hz; omega
          have hadj := adj_of_forall_nbhd_clique hconn hall hv₀z
          rw [G.dist_eq_one_iff_adj.mpr hadj] at hz; omega
        rcases hex_nc with ⟨v₁, hv₁_nc⟩
        rcases hnonclique v₁ hv₁_nc with ⟨X', Y', hdisj', hX', hY', _, hcard'⟩
        rcases clique_nbhd_swap hv₀_cl hdisj' hX' hY' with ⟨X, Y, hdisj, hX, hY, hv₀X, hle⟩
        exact ⟨X, Y, hdisj, hX, hY, hv₀X, le_trans hcard' hle⟩

/-- Disjoint independent sets `(X, Y)` certify `(X.card + Y.card : ℝ) ≤ b G`. -/
private lemma card_add_le_b_of_disjoint_indep {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {X Y : Finset α} (hdisj : Disjoint X Y)
    (hX : G.IsIndepSet (X : Set α)) (hY : G.IsIndepSet (Y : Set α)) :
    (X.card + Y.card : ℕ) ≤ G.largestInducedBipartiteSubgraphSize := by
  classical
  have hbip : (G.induce ((X ∪ Y : Finset α) : Set α)).IsBipartite := by
    refine ⟨Coloring.mk (fun v => if v.1 ∈ X then (0 : Fin 2) else 1) ?_⟩
    intro u w hadj
    change G.Adj u.1 w.1 at hadj
    have hne : u.1 ≠ w.1 := G.ne_of_adj hadj
    by_cases hu : u.1 ∈ X <;> by_cases hw : w.1 ∈ X
    · exact absurd hadj (hX hu hw hne)
    · simp [hu, hw]
    · simp [hu, hw]
    · have huY : u.1 ∈ Y := (Finset.mem_union.mp u.2).resolve_left hu
      have hwY : w.1 ∈ Y := (Finset.mem_union.mp w.2).resolve_left hw
      exact absurd hadj (hY huY hwY hne)
  have hbdd : BddAbove { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n } :=
    ⟨Fintype.card α, by rintro n ⟨s, _, rfl⟩; exact s.card_le_univ⟩
  exact le_csSup hbdd ⟨X ∪ Y, hbip, Finset.card_union_of_disjoint hdisj⟩

end Helpers

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 16](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph `G`, the size `b(G)` of a largest induced bipartite subgraph
satisfies `b(G) ≥ 2 * (rad(G) - 1) + max_{v ∈ V} l(v)`, where `rad(G)` is the radius
of `G` (the minimum eccentricity) and `l(v) = indepNeighborsCard G v` is the independence
number of the neighbourhood of `v`.
-/
theorem conjecture16 (G : SimpleGraph α) (h : G.Connected) :
    let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
    let r := G.radius.toNat
    2 * ((r : ℝ) - 1) + (maxL : ℝ) ≤ b G := by
  classical
  intro maxL r
  -- Verify `1 ≤ r` and `∀ u, ∃ z, r ≤ G.dist u z`.
  have hrad_ne_top : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr h
  have hrad_ne_zero : G.radius ≠ 0 := G.radius_ne_zero_of_nontrivial
  have hr_coe : (r : ℕ∞) = G.radius := ENat.natCast_toNat hrad_ne_top
  have hr_ge1 : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    rw [hr0, Nat.cast_zero] at hr_coe
    exact hrad_ne_zero hr_coe.symm
  have hrad_dist : ∀ u : α, ∃ z : α, r ≤ G.dist u z := by
    intro u
    obtain ⟨z, hz⟩ := G.exists_edist_eq_eccent_of_finite u
    refine ⟨z, ?_⟩
    have hle : G.radius ≤ G.edist u z := hz.symm ▸ G.radius_le_eccent
    have hed : (G.dist u z : ℕ∞) = G.edist u z :=
      ENat.natCast_toNat (G.edist_ne_top_iff_reachable.mpr (h u z))
    rw [← hr_coe, ← hed, Nat.cast_le] at hle
    exact hle
  -- Pick a vertex `v₀` achieving `maxL = indepNeighborsCard G v₀`, and an independent set `I ⊆ N(v₀)`.
  have hmax_mem : maxL ∈ Finset.univ.image (fun v => indepNeighborsCard G v) :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmax_mem with ⟨v₀, _, hv₀_eq⟩
  obtain ⟨S, hS_indep, hS_card⟩ := (G.induce (G.neighborSet v₀)).exists_isNIndepSet_indepNum
  let I : Finset α := S.image Subtype.val
  have hI_card : I.card = maxL := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hS_card]
    exact hv₀_eq
  have hI_nb : ∀ a ∈ I, G.Adj v₀ a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact x.2
  have hI_indep : G.IsIndepSet (I : Set α) := by
    intro a ha b hb hab hadj
    rcases Finset.mem_image.mp ha with ⟨x, hxS, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hyS, rfl⟩
    exact hS_indep hxS hyS (fun hxy => hab (congrArg Subtype.val hxy)) hadj
  -- Obtain the natural-number bound `2 * (r - 1) + maxL ≤ largestInducedBipartiteSubgraphSize G`.
  suffices hnat : 2 * (r - 1) + maxL ≤ G.largestInducedBipartiteSubgraphSize by
    have hR : ((2 * (r - 1) + maxL : ℕ) : ℝ) ≤ (G.largestInducedBipartiteSubgraphSize : ℝ) := by
      exact_mod_cast hnat
    unfold SimpleGraph.b
    push_cast [Nat.cast_sub hr_ge1] at hR
    linarith
  by_cases hr1 : r = 1
  · -- `r = 1`: `{v₀}` and `I` give an induced bipartite subgraph of size `1 + maxL ≥ maxL`.
    have hdisj : Disjoint ({v₀} : Finset α) I := by
      rw [Finset.disjoint_singleton_left]
      intro hv₀I
      exact G.loopless.irrefl v₀ (hI_nb v₀ hv₀I)
    have hv₀_indep : G.IsIndepSet (({v₀} : Finset α) : Set α) := by
      intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
    have hle := card_add_le_b_of_disjoint_indep hdisj hv₀_indep hI_indep
    rw [Finset.card_singleton, hI_card] at hle
    omega
  · -- `r ≥ 2`: contract `N_G[v₀]` to `G*`, apply `exists_bipartite_containing_ge_two_mul` at `r - 1`,
    -- and lift back together with `I`!
    have hr2 : 2 ≤ r := by omega
    have hconnStar := contractBall_connected h (v₀ := v₀)
    have hradStar := contractBall_eccent_ge h hr2 hrad_dist (v₀ := v₀)
    have hntStar : Nontrivial (ContractVert G v₀) := by
      rcases hrad_dist v₀ with ⟨z, hz⟩
      exact ⟨none, some ⟨z, le_trans hr2 hz⟩, (Option.some_ne_none _).symm⟩
    rcases exists_bipartite_containing_ge_two_mul (by omega : 1 ≤ r - 1)
        (contractBall G v₀) hconnStar hradStar none with
      ⟨Xstar, Ystar, hdisjStar, hXs, hYs, hnoneX, hszStar⟩
    rcases lift_bipartite_from_contractBall hdisjStar hXs hYs hnoneX hI_nb hI_indep with
      ⟨X, Y, hdisj, hXi, hYi, _, hcard⟩
    have hle := card_add_le_b_of_disjoint_indep hdisj hXi hYi
    omega

end WrittenOnTheWallII.GraphConjecture16
