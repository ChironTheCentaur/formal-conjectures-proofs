/-
Copyright 2025 The Formal Conjectures Authors.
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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.NormNum

/-!
# Written on the Wall II - Conjecture 23

Disproof of `WrittenOnTheWallII.GraphConjecture23.conjecture23` using a 19-vertex
connected graph with:
- backbone path `0 - 1 - 2 - 3 - 4 - 5 - 6 - 7 - 8 - 9 - 10`,
- four pairwise disjoint triangles `{0, 1, 11}`, `{3, 4, 12}`, `{6, 7, 13}`, `{9, 10, 14}`,
- two pendant leaves `{15, 16}` at `0` and two pendant leaves `{17, 18}` at `10`.

For this graph:
- `M = {0, 10}` (the unique vertices of maximum degree `4`),
- `dist 0 10 = 10`, so `distAvgSet G M = 10`,
- `indepNum ≥ 11` (witnessed by `{2, 5, 8, 11, 12, 13, 14, 15, 16, 17, 18}`),
- `b G ≤ 15` (any induced bipartite subgraph omits at least one vertex from each of
  the four pairwise disjoint triangles),
so `⌊(G.indepNum : ℝ) + distAvgSet G M / 2⌋ ≥ 16 > 15 ≥ b G`.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- The average distance between distinct vertices of a set `S`:
$\operatorname{dist}_{\operatorname{avg}}(S)$ is the mean of $\operatorname{dist}_G(u, v)$ over
all ordered pairs $(u, v)$ of distinct vertices of $S$. Returns `0` when $S$ contains fewer than
two vertices. -/
noncomputable def distAvgSet (G : SimpleGraph α) (S : Set α) : ℝ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ S.toFinset).filter (fun p => p.1 ≠ p.2)
  if pairs.Nonempty then
    (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / (pairs.card : ℝ)
  else 0

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture23

open SimpleGraph

private def adjBool (u v : Fin 19) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (b ≤ 10 && a + 1 == b) ||
  (a == 0 && (b == 11 || b == 15 || b == 16)) ||
  (a == 1 && b == 11) ||
  (a == 3 && b == 12) ||
  (a == 4 && b == 12) ||
  (a == 6 && b == 13) ||
  (a == 7 && b == 13) ||
  (a == 9 && b == 14) ||
  (a == 10 && (b == 14 || b == 17 || b == 18))

private lemma adjBool_symm (u v : Fin 19) : adjBool u v = adjBool v u := by
  simp only [adjBool, min_comm, max_comm]

private lemma adjBool_irrefl (u : Fin 19) : adjBool u u = false := by
  decide +revert

private def counterexampleGraph : SimpleGraph (Fin 19) where
  Adj u v := adjBool u v = true
  symm := ⟨fun _ _ h => by rwa [adjBool_symm]⟩
  loopless := ⟨fun u h => by rw [adjBool_irrefl] at h; exact Bool.false_ne_true h⟩

private instance : DecidableRel counterexampleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (adjBool u v = true))

/-- Every vertex on the backbone `0..10` is reachable from `0`. -/
private lemma reachable_zero_of_le_ten :
    ∀ k : ℕ, (hk : k ≤ 10) → counterexampleGraph.Reachable 0 ⟨k, by omega⟩
  | 0, _ => Reachable.refl _
  | k + 1, hk =>
    have hprev := reachable_zero_of_le_ten k (by omega)
    have hadj : counterexampleGraph.Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
      change adjBool ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = true
      simp only [adjBool, min_eq_left (Nat.le_succ k), max_eq_right (Nat.le_succ k)]
      have h1 : k + 1 ≤ 10 := hk
      simp [h1]
    hprev.trans hadj.reachable

private lemma counterexampleGraph_connected : counterexampleGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  suffices h0 : ∀ w : Fin 19, counterexampleGraph.Reachable 0 w from
    (h0 u).symm.trans (h0 v)
  intro w
  by_cases hw : w.val ≤ 10
  · exact reachable_zero_of_le_ten w.val hw
  · have hcases :
        w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 ∨ w = 15 ∨ w = 16 ∨ w = 17 ∨ w = 18 := by
      fin_cases w <;> simp_all
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Reachable.trans (reachable_zero_of_le_ten 0 (by omega))
        (Adj.reachable (by decide : counterexampleGraph.Adj 0 11))
    · exact Reachable.trans (reachable_zero_of_le_ten 3 (by omega))
        (Adj.reachable (by decide : counterexampleGraph.Adj 3 12))
    · exact Reachable.trans (reachable_zero_of_le_ten 6 (by omega))
        (Adj.reachable (by decide : counterexampleGraph.Adj 6 13))
    · exact Reachable.trans (reachable_zero_of_le_ten 9 (by omega))
        (Adj.reachable (by decide : counterexampleGraph.Adj 9 14))
    · exact Reachable.trans (reachable_zero_of_le_ten 0 (by omega))
        (Adj.reachable (by decide : counterexampleGraph.Adj 0 15))
    · exact Reachable.trans (reachable_zero_of_le_ten 0 (by omega))
        (Adj.reachable (by decide : counterexampleGraph.Adj 0 16))
    · exact Reachable.trans (reachable_zero_of_le_ten 10 (by omega))
        (Adj.reachable (by decide : counterexampleGraph.Adj 10 17))
    · exact Reachable.trans (reachable_zero_of_le_ten 10 (by omega))
        (Adj.reachable (by decide : counterexampleGraph.Adj 10 18))

/-- A 1-Lipschitz coordinate map `Fin 19 → ℕ` used to lower-bound `dist 0 10`. -/
private def coord (v : Fin 19) : ℕ :=
  if v.val ≤ 10 then v.val
  else if v.val = 11 then 1
  else if v.val = 12 then 4
  else if v.val = 13 then 7
  else if v.val = 14 then 10
  else if v.val = 15 ∨ v.val = 16 then 0
  else 10

private lemma coord_lipschitz (u v : Fin 19) (h : counterexampleGraph.Adj u v) :
    coord v ≤ coord u + 1 := by
  revert u v h
  decide

private lemma walk_coord_le {u v : Fin 19} (p : counterexampleGraph.Walk u v) :
    coord v ≤ coord u + p.length := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have hstep := coord_lipschitz _ _ hadj
    simp only [Walk.length_cons]
    omega

/-- Explicit walk of length 10 from `0` to `10`. -/
private def walkZeroToTen : counterexampleGraph.Walk 0 10 :=
  .cons (v := 1) (by decide) <| .cons (v := 2) (by decide) <| .cons (v := 3) (by decide) <|
  .cons (v := 4) (by decide) <| .cons (v := 5) (by decide) <| .cons (v := 6) (by decide) <|
  .cons (v := 7) (by decide) <| .cons (v := 8) (by decide) <| .cons (v := 9) (by decide) <|
  .cons (v := 10) (by decide) .nil

private lemma dist_zero_ten : counterexampleGraph.dist 0 10 = 10 := by
  have hle : counterexampleGraph.dist 0 10 ≤ 10 := by
    have h := counterexampleGraph.dist_le walkZeroToTen
    simpa [walkZeroToTen] using h
  have hge : 10 ≤ counterexampleGraph.dist 0 10 := by
    obtain ⟨p, hp⟩ := (counterexampleGraph_connected 0 10).exists_walk_length_eq_dist
    have hc := walk_coord_le p
    rw [hp] at hc
    simpa [coord] using hc
  omega

private lemma maxDegree_eq : counterexampleGraph.maxDegree = 4 := by
  decide

private lemma maxDegree_set_eq :
    ({v : Fin 19 | counterexampleGraph.degree v = counterexampleGraph.maxDegree} : Set (Fin 19)) =
      ({0, 10} : Set (Fin 19)) := by
  rw [maxDegree_eq]
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert v
  decide

private lemma distAvgSet_eq :
    distAvgSet counterexampleGraph
      {v | counterexampleGraph.degree v = counterexampleGraph.maxDegree} = 10 := by
  rw [maxDegree_set_eq]
  unfold distAvgSet
  dsimp only
  have hpairs : ∀ (h1 : Fintype ({0, 10} : Set (Fin 19)))
      (h2 : DecidablePred (fun p : Fin 19 × Fin 19 => p.1 ≠ p.2)),
      (@Finset.filter _ (fun p => p.1 ≠ p.2) h2
        (@Set.toFinset _ ({0, 10} : Set (Fin 19)) h1 ×ˢ
         @Set.toFinset _ ({0, 10} : Set (Fin 19)) h1)) = {(0, 10), (10, 0)} := by
    intro h1 h2
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha | ha, hb | hb⟩, hne⟩
      · exact absurd (ha.trans hb.symm) hne
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact absurd (ha.trans hb.symm) hne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [hpairs]
  have hne : ({((0 : Fin 19), (10 : Fin 19)), (10, 0)} : Finset (Fin 19 × Fin 19)).Nonempty :=
    by decide
  simp only [hne, ↓reduceIte]
  have hdist10_0 : counterexampleGraph.dist 10 0 = 10 := by
    rw [dist_comm, dist_zero_ten]
  have hnePair : ((0 : Fin 19), (10 : Fin 19)) ≠ (10, 0) := by decide
  rw [Finset.sum_pair hnePair, Finset.card_pair hnePair, dist_zero_ten, hdist10_0]
  norm_num

private def indepWitness : Finset (Fin 19) :=
  {2, 5, 8, 11, 12, 13, 14, 15, 16, 17, 18}

private lemma indepNum_ge : 11 ≤ counterexampleGraph.indepNum := by
  have hind : counterexampleGraph.IsNIndepSet 11 indepWitness := by
    refine ⟨?_, by decide⟩
    intro u hu v hv hne
    rw [Finset.mem_coe] at hu hv
    revert u v hu hv hne
    decide
  apply le_csSup
  · exact ⟨19, fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
  · exact ⟨indepWitness, hind⟩

/-- Any induced bipartite subgraph omits at least one vertex from every triangle. -/
private lemma exists_not_mem_of_triangle {s : Finset (Fin 19)}
    (hbip : (counterexampleGraph.induce s).IsBipartite)
    {a b c : Fin 19} (hab : counterexampleGraph.Adj a b)
    (hbc : counterexampleGraph.Adj b c) (hac : counterexampleGraph.Adj a c) :
    ∃ x ∈ ({a, b, c} : Finset (Fin 19)), x ∉ s := by
  by_contra hall
  push Not at hall
  have ha : a ∈ s := hall a (by simp)
  have hb : b ∈ s := hall b (by simp)
  have hc : c ∈ s := hall c (by simp)
  obtain ⟨col⟩ := hbip
  have h1 : col ⟨a, ha⟩ ≠ col ⟨b, hb⟩ := col.valid hab
  have h2 : col ⟨b, hb⟩ ≠ col ⟨c, hc⟩ := col.valid hbc
  have h3 : col ⟨a, ha⟩ ≠ col ⟨c, hc⟩ := col.valid hac
  have := col ⟨a, ha⟩
  have := col ⟨b, hb⟩
  have := col ⟨c, hc⟩
  omega

private lemma largestInducedBipartiteSubgraphSize_le :
    counterexampleGraph.largestInducedBipartiteSubgraphSize ≤ 15 := by
  unfold largestInducedBipartiteSubgraphSize
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    exact ⟨Coloring.mk (fun v => (0 : Fin 2)) fun {u _} _ => nomatch u.prop⟩
  · rintro n ⟨s, hbip, rfl⟩
    obtain ⟨x0, hx0T, hx0s⟩ := exists_not_mem_of_triangle hbip
      (a := 0) (b := 1) (c := 11) (by decide) (by decide) (by decide)
    obtain ⟨x1, hx1T, hx1s⟩ := exists_not_mem_of_triangle hbip
      (a := 3) (b := 4) (c := 12) (by decide) (by decide) (by decide)
    obtain ⟨x2, hx2T, hx2s⟩ := exists_not_mem_of_triangle hbip
      (a := 6) (b := 7) (c := 13) (by decide) (by decide) (by decide)
    obtain ⟨x3, hx3T, hx3s⟩ := exists_not_mem_of_triangle hbip
      (a := 9) (b := 10) (c := 14) (by decide) (by decide) (by decide)
    have h01 : x0 ≠ x1 := fun h =>
      Finset.disjoint_left.mp (by decide : Disjoint ({0, 1, 11} : Finset (Fin 19)) {3, 4, 12})
        hx0T (h ▸ hx1T)
    have h02 : x0 ≠ x2 := fun h =>
      Finset.disjoint_left.mp (by decide : Disjoint ({0, 1, 11} : Finset (Fin 19)) {6, 7, 13})
        hx0T (h ▸ hx2T)
    have h03 : x0 ≠ x3 := fun h =>
      Finset.disjoint_left.mp (by decide : Disjoint ({0, 1, 11} : Finset (Fin 19)) {9, 10, 14})
        hx0T (h ▸ hx3T)
    have h12 : x1 ≠ x2 := fun h =>
      Finset.disjoint_left.mp (by decide : Disjoint ({3, 4, 12} : Finset (Fin 19)) {6, 7, 13})
        hx1T (h ▸ hx2T)
    have h13 : x1 ≠ x3 := fun h =>
      Finset.disjoint_left.mp (by decide : Disjoint ({3, 4, 12} : Finset (Fin 19)) {9, 10, 14})
        hx1T (h ▸ hx3T)
    have h23 : x2 ≠ x3 := fun h =>
      Finset.disjoint_left.mp (by decide : Disjoint ({6, 7, 13} : Finset (Fin 19)) {9, 10, 14})
        hx2T (h ▸ hx3T)
    let omitted : Finset (Fin 19) := {x0, x1, x2, x3}
    have hom_card : omitted.card = 4 := by
      simp [omitted, h01, h02, h03, h12, h13, h23]
    have hdisj : Disjoint s omitted := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [omitted, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hle : s.card + omitted.card ≤ (Finset.univ : Finset (Fin 19)).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    simp only [Finset.card_univ, Fintype.card_fin, hom_card] at hle
    omega

/--
For a simple connected graph `G`, `b(G) ≥ ⌊α(G) + dist_avg(M) / 2⌋`, where `b(G)` is
the size of a largest induced bipartite subgraph, `α(G)` is the independence number,
`M` is the set of maximum-degree vertices, and `dist_avg(M)` is the average distance
between distinct vertices of `M`.

Disproved by `counterexampleGraph` on 19 vertices, where `α(G) ≥ 11`,
`dist_avg(M) = 10`, and `b(G) ≤ 15`.
-/
theorem conjecture23 :
  ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (_ : G.Connected),
    let M : Set α := {v | G.degree v = G.maxDegree}
    ⌊(G.indepNum : ℝ) + distAvgSet G M / 2⌋ ≤ (b G : ℝ) := by
  intro hAll
  have h := hAll (Fin 19) counterexampleGraph counterexampleGraph_connected
  dsimp only at h
  rw [distAvgSet_eq] at h
  have hind : (11 : ℝ) ≤ (counterexampleGraph.indepNum : ℝ) := by
    exact_mod_cast indepNum_ge
  have hb : b counterexampleGraph ≤ 15 := by
    unfold b
    exact_mod_cast largestInducedBipartiteSubgraphSize_le
  have h16 : (16 : ℤ) ≤ ⌊(counterexampleGraph.indepNum : ℝ) + 10 / 2⌋ := by
    rw [Int.le_floor]
    norm_num
    linarith
  have h16r : (16 : ℝ) ≤ (⌊(counterexampleGraph.indepNum : ℝ) + 10 / 2⌋ : ℝ) := by
    exact_mod_cast h16
  linarith

end WrittenOnTheWallII.GraphConjecture23
