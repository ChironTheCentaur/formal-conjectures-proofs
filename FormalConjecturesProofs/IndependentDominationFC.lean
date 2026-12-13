/-
Copyright 2025 The Formal Conjectures Authors.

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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Independent Domination of Regular Graphs, Conjecture 1.6

This file proves both `Arxiv.«2107.00295».independentDominationEven` and
`Arxiv.«2107.00295».independentDominationOdd` (Cho–Kim–Kim–Oum, JCTB 158 (2023), 341–352,
Corollary 1.3): every isolate-free finite graph `G` with maximum degree `D` satisfies
`i(G) ≤ (1 - D / ⌊(D + 2)² / 4⌋) |V(G)|`.

## Proof Outline

1. **Vertex-trimming lemma (Cho–Kim–Kim–Oum Lemma 2.1)**: Given a vertex `w` and a neighbor `u`,
   deleting all edges incident to `w` except `{w, u}` cannot decrease `indepDominationNumber`.
2. **Reduction to leaf-rich isolate-free subgraphs**: Repeatedly trimming vertices of degree `≥ 2`
   with at most one leaf neighbor yields an isolate-free subgraph `H ≤ G` with
   `G.indepDominationNumber ≤ H.indepDominationNumber` in which every vertex of degree `≥ 2`
   has at least two degree-1 neighbors.
3. **Weighted Caro–Wei inequality**: Every induced subgraph `H[S]` with nonnegative rational
   weights `w : V → ℚ` contains an independent set `A ⊆ S` with
   `∑ v ∈ S, w v / (deg_S(v) + 1) ≤ ∑ v ∈ A, w v`, proved deterministically by strong induction
   on `S.card` choosing a maximizer of `w v / (deg_S(v) + 1)`.
4. **Unified counting bound**: Partitioning `V` into high-degree vertices `S`, their leaves `L_S`,
   and `K₂`-components `L_L`, applying Weighted Caro–Wei with `w(v) = ℓ(v) - 1 ≥ 0`, extending to
   a maximal independent set `I_S ⊆ S`, and taking all undominated leaves produces an independent
   dominating set `I` achieving `M * |I| ≤ (M - D) * |V|` for `M = ⌊(D + 2)² / 4⌋`.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end SimpleGraph

namespace Arxiv.«2107.00295»

section Helpers

private lemma indepDominationNumber_le_card {V : Type*} (G : SimpleGraph V) (D : Finset V)
    (hIndep : G.IsIndepSet (D : Set V)) (hDom : G.IsDominating (D : Set V)) :
    G.indepDominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, hIndep, hDom, rfl⟩

/-- Any independent set `A ⊆ S` extends to a maximal independent set `I ⊆ S` dominating `S`. -/
private lemma exists_max_indep_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S A : Finset V) (hAS : A ⊆ S) (hA : G.IsIndepSet (A : Set V)) :
    ∃ I : Finset V, A ⊆ I ∧ I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧
      ∀ v ∈ S, v ∈ I ∨ ∃ w ∈ I, G.Adj v w := by
  generalize hm : (S \ A).card = m
  induction m using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    by_cases hdom : ∀ v ∈ S, v ∈ A ∨ ∃ w ∈ A, G.Adj v w
    · exact ⟨A, Finset.Subset.refl A, hAS, hA, hdom⟩
    · push Not at hdom
      obtain ⟨v, hvS, hvA, hvAdj⟩ := hdom
      let A' : Finset V := insert v A
      have hA'S : A' ⊆ S := Finset.insert_subset_iff.mpr ⟨hvS, hAS⟩
      have hA'ind : G.IsIndepSet (A' : Set V) := by
        intro x hx y hy hxy hadj
        simp only [A', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx
        · rcases hy with rfl | hy
          · exact hxy rfl
          · exact hvAdj y hy hadj
        · rcases hy with rfl | hy
          · exact hvAdj x hx hadj.symm
          · exact hA hx hy hxy hadj
      have hvSA : v ∈ S \ A := Finset.mem_sdiff.mpr ⟨hvS, hvA⟩
      have hlt : (S \ A').card < m := by
        rw [← hm]
        have heq : S \ A' = (S \ A).erase v := by
          ext x
          simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          tauto
        rw [heq]
        exact Finset.card_erase_lt_of_mem hvSA
      obtain ⟨I, hA'I, hIS, hIind, hIdom⟩ := ih (S \ A').card hlt A' hA'S hA'ind rfl
      exact ⟨I, Finset.Subset.trans (Finset.subset_insert v A) hA'I, hIS, hIind, hIdom⟩

private lemma exists_indepDomination_attained {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ I : Finset V, G.IsNIndepDominatingSet G.indepDominationNumber I := by
  obtain ⟨I₀, _, _, hInd, hDom⟩ := exists_max_indep_subset G Finset.univ ∅
    (Finset.empty_subset _) (by simp [SimpleGraph.IsIndepSet])
  have hne : {n | ∃ D : Finset V, G.IsNIndepDominatingSet n D}.Nonempty :=
    ⟨I₀.card, I₀, hInd, fun v => hDom v (Finset.mem_univ v), rfl⟩
  exact Nat.sInf_mem hne

/-- The graph obtained from `G` by deleting all edges incident to `w` except `{w, u}`. -/
private def trimVertex {V : Type*} (G : SimpleGraph V) (w u : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x = w → y = u) ∧ (y = w → x = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

private instance trimVertex_decidableRel {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w u : V) :
    DecidableRel (trimVertex G w u).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ (x = w → y = u) ∧ (y = w → x = u)))

private lemma trimVertex_le {V : Type*} (G : SimpleGraph V) (w u : V) :
    trimVertex G w u ≤ G :=
  fun _ _ h => h.1

private lemma trimVertex_neighborFinset_w {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w u : V} (hwu : G.Adj w u) :
    (trimVertex G w u).neighborFinset w = {u} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  dsimp only [trimVertex]
  constructor
  · intro h
    exact h.2.1 rfl
  · rintro rfl
    exact ⟨hwu, fun _ => rfl, fun h => (hwu.ne h.symm).elim⟩

private lemma trimVertex_neighborFinset_u {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w u : V} (hwu : G.Adj w u) :
    (trimVertex G w u).neighborFinset u = G.neighborFinset u := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  dsimp only [trimVertex]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, fun huw => (hwu.ne huw.symm).elim, fun _ => rfl⟩

private lemma trimVertex_neighborFinset_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w u x : V} (hxw : x ≠ w) (hxu : x ≠ u) :
    (trimVertex G w u).neighborFinset x = (G.neighborFinset x).erase w := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  dsimp only [trimVertex]
  constructor
  · rintro ⟨hadj, _, h2⟩
    exact ⟨fun hyw => hxu (h2 hyw), hadj⟩
  · rintro ⟨hyw, hadj⟩
    exact ⟨hadj, fun h => (hxw h).elim, fun h => (hyw h).elim⟩

private lemma trimVertex_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w u v : V) :
    (trimVertex G w u).degree v ≤ G.degree v := by
  simp only [SimpleGraph.degree]
  apply Finset.card_le_card
  intro y hy
  rw [SimpleGraph.mem_neighborFinset] at hy ⊢
  exact (trimVertex_le G w u) hy

/-- Lemma 2.1 of Cho–Kim–Kim–Oum (2023): deleting all edges incident to `w` except `{w, u}`
cannot decrease the independent domination number. -/
private lemma trimVertex_indepDominationNumber_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w u : V} (hwu : G.Adj w u) :
    G.indepDominationNumber ≤ (trimVertex G w u).indepDominationNumber := by
  let G' := trimVertex G w u
  obtain ⟨I', hI'ind, hI'dom, hI'card⟩ := exists_indepDomination_attained G'
  rw [← hI'card]
  have hG'_le : ∀ x y, G'.Adj x y → G.Adj x y := fun _ _ h => h.1
  have hG'_other : ∀ x y, x ≠ w → y ≠ w → G.Adj x y → G'.Adj x y :=
    fun x y hxw hyw hadj => ⟨hadj, fun h => (hxw h).elim, fun h => (hyw h).elim⟩
  have hG'wu : G'.Adj w u := ⟨hwu, fun _ => rfl, fun h => (hwu.ne h.symm).elim⟩
  by_cases hwI' : w ∈ I'
  · by_cases hNoAdj : ∀ x ∈ I', ¬G.Adj w x
    · refine indepDominationNumber_le_card G I' ?_ ?_
      · intro x hx y hy hxy hadj
        by_cases hxw : x = w
        · subst hxw; exact hNoAdj y hy hadj
        · by_cases hyw : y = w
          · subst hyw; exact hNoAdj x hx hadj.symm
          · exact hI'ind hx hy hxy (hG'_other x y hxw hyw hadj)
      · intro x
        rcases hI'dom x with hx | ⟨y, hy, hadj⟩
        · exact Or.inl hx
        · exact Or.inr ⟨y, hy, hG'_le x y hadj⟩
    · push Not at hNoAdj
      obtain ⟨v, hvI', hwv⟩ := hNoAdj
      let J : Finset V := I'.erase w
      have hvJ : v ∈ J := Finset.mem_erase.mpr ⟨hwv.ne.symm, hvI'⟩
      have hJind : G.IsIndepSet (J : Set V) := by
        intro x hx y hy hxy hadj
        rw [Finset.mem_coe, Finset.mem_erase] at hx hy
        exact hI'ind hx.2 hy.2 hxy (hG'_other x y hx.1 hy.1 hadj)
      have hJdom_ne_u : ∀ x, x ≠ u → x ∈ (J : Set V) ∨ ∃ y ∈ (J : Set V), G.Adj x y := by
        intro x hxu
        by_cases hxw : x = w
        · subst hxw
          exact Or.inr ⟨v, Finset.mem_coe.mpr hvJ, hwv⟩
        · rcases hI'dom x with hx | ⟨y, hy, hadj⟩
          · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxw, Finset.mem_coe.mp hx⟩))
          · have hyw : y ≠ w := by
              intro h
              subst h
              exact hxu (hadj.2.2 rfl)
            exact Or.inr ⟨y, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyw, Finset.mem_coe.mp hy⟩),
              hG'_le x y hadj⟩
      by_cases huDom : ∃ y ∈ J, G.Adj u y
      · obtain ⟨y, hyJ, huy⟩ := huDom
        have hJdom : G.IsDominating (J : Set V) := by
          intro x
          by_cases hxu : x = u
          · subst hxu; exact Or.inr ⟨y, Finset.mem_coe.mpr hyJ, huy⟩
          · exact hJdom_ne_u x hxu
        exact le_trans (indepDominationNumber_le_card G J hJind hJdom) (Finset.card_erase_le)
      · push Not at huDom
        let J' : Finset V := insert u J
        have huI' : u ∉ I' := by
          intro hu
          exact hI'ind (Finset.mem_coe.mpr hwI') (Finset.mem_coe.mpr hu) hwu.ne hG'wu
        have huJ : u ∉ J := fun h => huI' (Finset.mem_erase.mp h).2
        have hJ'card : J'.card = I'.card := by
          rw [Finset.card_insert_of_notMem huJ, Finset.card_erase_of_mem hwI']
          exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨w, hwI'⟩)
        have hJ'ind : G.IsIndepSet (J' : Set V) := by
          intro x hx y hy hxy hadj
          simp only [J', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hx
          · rcases hy with rfl | hy
            · exact hxy rfl
            · exact huDom y hy hadj
          · rcases hy with rfl | hy
            · exact huDom x hx hadj.symm
            · exact hJind (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy hadj
        have hJ'dom : G.IsDominating (J' : Set V) := by
          intro x
          by_cases hxu : x = u
          · rw [hxu]
            exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_self u J))
          · rcases hJdom_ne_u x hxu with hx | ⟨y, hy, hadj⟩
            · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
            · exact Or.inr ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy)),
                hadj⟩
        rw [← hJ'card]
        exact indepDominationNumber_le_card G J' hJ'ind hJ'dom
  · refine indepDominationNumber_le_card G I' ?_ ?_
    · intro x hx y hy hxy hadj
      have hxw : x ≠ w := fun h => hwI' (h ▸ Finset.mem_coe.mp hx)
      have hyw : y ≠ w := fun h => hwI' (h ▸ Finset.mem_coe.mp hy)
      exact hI'ind hx hy hxy (hG'_other x y hxw hyw hadj)
    · intro x
      rcases hI'dom x with hx | ⟨y, hy, hadj⟩
      · exact Or.inl hx
      · exact Or.inr ⟨y, hy, hG'_le x y hadj⟩

/-- Every isolate-free graph contains an isolate-free subgraph `H ≤ G` with at least as large
independent domination number in which every vertex of degree `≥ 2` has at least two degree-1
neighbors. -/
private lemma exists_leafRich_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hIso : ∀ v, 1 ≤ G.degree v) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧
      (∀ v, 1 ≤ H.degree v) ∧
      G.indepDominationNumber ≤ H.indepDominationNumber ∧
      (∀ w, 2 ≤ H.degree w →
        2 ≤ ((H.neighborFinset w).filter (fun u => H.degree u = 1)).card) := by
  generalize hm : ∑ v : V, G.degree v = m
  induction m using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    by_cases hrich : ∀ w, 2 ≤ G.degree w →
        2 ≤ ((G.neighborFinset w).filter (fun u => G.degree u = 1)).card
    · exact ⟨G, inferInstance, le_refl G, hIso, le_refl _, hrich⟩
    · push Not at hrich
      obtain ⟨w, hw2, hflt_lt⟩ := hrich
      let L := (G.neighborFinset w).filter (fun u => G.degree u = 1)
      have hLcard : L.card ≤ 1 := Nat.lt_succ_iff.mp hflt_lt
      have hchoose : ∃ u ∈ G.neighborFinset w, ∀ x ∈ G.neighborFinset w, x ≠ u → 2 ≤ G.degree x := by
        by_cases hLne : L.Nonempty
        · obtain ⟨u, huL⟩ := hLne
          refine ⟨u, (Finset.mem_filter.mp huL).1, ?_⟩
          intro x hx hxu
          have hx1 : G.degree x ≠ 1 := by
            intro h1
            have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hx, h1⟩
            have h2 : 2 ≤ L.card := by
              have hsub : ({x, u} : Finset V) ⊆ L := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              calc 2 = ({x, u} : Finset V).card := (Finset.card_pair hxu).symm
                _ ≤ L.card := Finset.card_le_card hsub
            omega
          have hge1 := hIso x
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hLne
          have hne : (G.neighborFinset w).Nonempty := Finset.card_pos.mp (by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
          obtain ⟨u, hu⟩ := hne
          refine ⟨u, hu, ?_⟩
          intro x hx _
          have hx1 : G.degree x ≠ 1 := by
            intro h1
            have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hx, h1⟩
            rw [hLne] at hxL
            exact Finset.notMem_empty x hxL
          have hge1 := hIso x
          omega
      obtain ⟨u, huN, hother⟩ := hchoose
      have hwu : G.Adj w u := (SimpleGraph.mem_neighborFinset G w u).mp huN
      let G' := trimVertex G w u
      have hIso' : ∀ v, 1 ≤ G'.degree v := by
        intro v
        by_cases hvw : v = w
        · rw [hvw]
          simp only [G', SimpleGraph.degree, trimVertex_neighborFinset_w G hwu, Finset.card_singleton]
          exact le_refl 1
        · by_cases hvu : v = u
          · rw [hvu]
            simp only [G', SimpleGraph.degree, trimVertex_neighborFinset_u G hwu]
            exact hIso u
          · simp only [G', SimpleGraph.degree, trimVertex_neighborFinset_other G hvw hvu]
            by_cases hvw_adj : w ∈ G.neighborFinset v
            · rw [Finset.card_erase_of_mem hvw_adj, SimpleGraph.card_neighborFinset_eq_degree]
              have hvN : v ∈ G.neighborFinset w :=
                (SimpleGraph.mem_neighborFinset G w v).mpr
                  ((SimpleGraph.mem_neighborFinset G v w).mp hvw_adj).symm
              have h2 := hother v hvN hvu
              omega
            · rw [Finset.erase_eq_of_notMem hvw_adj]
              exact hIso v
      have hlt : ∑ v : V, G'.degree v < m := by
        rw [← hm]
        apply Finset.sum_lt_sum (fun v _ => trimVertex_degree_le G w u v)
        refine ⟨w, Finset.mem_univ w, ?_⟩
        simp only [SimpleGraph.degree, trimVertex_neighborFinset_w G hwu, Finset.card_singleton]
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        omega
      obtain ⟨H, hDecH, hHle, hHis, hHind, hHrich⟩ :=
        ih (∑ v : V, G'.degree v) hlt G' hIso' rfl
      exact ⟨H, hDecH, le_trans hHle (trimVertex_le G w u), hHis,
        le_trans (trimVertex_indepDominationNumber_le G hwu) hHind, hHrich⟩

/-- Deterministic weighted Caro–Wei inequality: for any vertex subset `S` and nonnegative rational
weights `w`, there exists an independent set `A ⊆ S` with
`∑ v ∈ S, w v / (deg_S(v) + 1) ≤ ∑ v ∈ A, w v`. -/
private lemma weighted_caro_wei {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) (w : V → ℚ) (hw : ∀ v ∈ S, 0 ≤ w v) :
    ∃ A : Finset V, A ⊆ S ∧ H.IsIndepSet (A : Set V) ∧
      ∑ v ∈ S, w v / (((H.neighborFinset v ∩ S).card : ℚ) + 1) ≤ ∑ v ∈ A, w v := by
  generalize hm : S.card = m
  induction m using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    by_cases hS : S.Nonempty
    · let f : V → ℚ := fun v => w v / (((H.neighborFinset v ∩ S).card : ℚ) + 1)
      obtain ⟨v, hvS, hvMax⟩ := Finset.exists_max_image S f hS
      let N : Finset V := insert v (H.neighborFinset v ∩ S)
      have hNS : N ⊆ S := by
        intro x hx
        simp only [N, Finset.mem_insert, Finset.mem_inter] at hx
        rcases hx with rfl | ⟨_, hxS⟩
        · exact hvS
        · exact hxS
      have hv_notMem_N : v ∉ H.neighborFinset v ∩ S := by
        intro h
        exact H.loopless.irrefl v ((SimpleGraph.mem_neighborFinset H v v).mp (Finset.mem_inter.mp h).1)
      have hNcard : N.card = (H.neighborFinset v ∩ S).card + 1 :=
        Finset.card_insert_of_notMem hv_notMem_N
      let S' : Finset V := S \ N
      have hS'sub : S' ⊆ S := Finset.sdiff_subset
      have hvN : v ∈ N := Finset.mem_insert_self v _
      have hS'lt : S'.card < m := by
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hS'sub, fun heq => ?_⟩
        have : v ∈ S' := heq.symm ▸ hvS
        exact (Finset.mem_sdiff.mp this).2 hvN
      obtain ⟨A', hA'S', hA'ind, hA'sum⟩ :=
        ih S'.card hS'lt S' (fun u hu => hw u (hS'sub hu)) rfl
      let A : Finset V := insert v A'
      have hvA' : v ∉ A' := fun h => (Finset.mem_sdiff.mp (hA'S' h)).2 hvN
      have hAS : A ⊆ S := Finset.insert_subset_iff.mpr ⟨hvS, Finset.Subset.trans hA'S' hS'sub⟩
      have hAind : H.IsIndepSet (A : Set V) := by
        intro x hx y hy hxy hadj
        simp only [A, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx
        · rcases hy with rfl | hy
          · exact hxy rfl
          · have hyS' := hA'S' hy
            have hyN : y ∈ N := Finset.mem_insert_of_mem
              (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H x y).mpr hadj, hS'sub hyS'⟩)
            exact (Finset.mem_sdiff.mp hyS').2 hyN
        · rcases hy with rfl | hy
          · have hxS' := hA'S' hx
            have hxN : x ∈ N := Finset.mem_insert_of_mem
              (Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset H y x).mpr hadj.symm, hS'sub hxS'⟩)
            exact (Finset.mem_sdiff.mp hxS').2 hxN
          · exact hA'ind hx hy hxy hadj
      have hsumN : ∑ u ∈ N, f u ≤ w v := by
        have h1 : ∑ u ∈ N, f u ≤ ∑ _u ∈ N, f v :=
          Finset.sum_le_sum (fun u hu => hvMax u (hNS hu))
        have hpos : (0 : ℚ) < ((H.neighborFinset v ∩ S).card : ℚ) + 1 := by positivity
        calc ∑ u ∈ N, f u ≤ ∑ _u ∈ N, f v := h1
          _ = (N.card : ℚ) * f v := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (((H.neighborFinset v ∩ S).card : ℚ) + 1) *
                (w v / (((H.neighborFinset v ∩ S).card : ℚ) + 1)) := by
              rw [hNcard]; push_cast; rfl
          _ = w v := mul_div_cancel₀ _ (ne_of_gt hpos)
      have hsumS' : ∑ u ∈ S', f u ≤ ∑ u ∈ S',
          w u / (((H.neighborFinset u ∩ S').card : ℚ) + 1) := by
        apply Finset.sum_le_sum
        intro u hu
        have hdeg_le : (H.neighborFinset u ∩ S').card ≤ (H.neighborFinset u ∩ S).card :=
          Finset.card_le_card (Finset.inter_subset_inter_left hS'sub)
        have hpos1 : (0 : ℚ) < ((H.neighborFinset u ∩ S').card : ℚ) + 1 := by positivity
        have hle_den : ((H.neighborFinset u ∩ S').card : ℚ) + 1 ≤
            ((H.neighborFinset u ∩ S).card : ℚ) + 1 := by
          exact_mod_cast Nat.add_le_add_right hdeg_le 1
        exact div_le_div_of_nonneg_left (hw u (hS'sub hu)) hpos1 hle_den
      have hsplit : ∑ u ∈ S, f u = ∑ u ∈ N, f u + ∑ u ∈ S', f u := by
        have hunion : N ∪ S' = S := Finset.union_sdiff_of_subset hNS
        have hdisj : Disjoint N S' := Finset.disjoint_sdiff
        rw [← hunion, Finset.sum_union hdisj]
      refine ⟨A, hAS, hAind, ?_⟩
      change ∑ u ∈ S, f u ≤ ∑ u ∈ A, w u
      rw [hsplit, Finset.sum_insert hvA']
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨∅, Finset.Subset.refl ∅, by simp [SimpleGraph.IsIndepSet], by simp⟩

/-- Elementary arithmetic bound `2 * D ≤ (D + 2)² / 4` for all `D ≥ 1`. -/
private lemma two_mul_le_M {D : ℕ} (hD : 1 ≤ D) : 2 * D ≤ (D + 2) ^ 2 / 4 := by
  rcases Nat.even_or_odd D with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hM : (k + k + 2) ^ 2 / 4 = (k + 1) ^ 2 := by
      have : (k + k + 2) ^ 2 = 4 * (k + 1) ^ 2 := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hM]
    have hz : 2 * ((k : ℤ) + k) ≤ ((k : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg ((k : ℤ) - 1)]
    exact_mod_cast hz
  · have hM : (2 * k + 1 + 2) ^ 2 / 4 = (k + 1) * (k + 2) := by
      have : (2 * k + 1 + 2) ^ 2 = 4 * ((k + 1) * (k + 2)) + 1 := by ring
      rw [this]
      omega
    rw [hM]
    have hz : 2 * (2 * (k : ℤ) + 1) ≤ ((k : ℤ) + 1) * ((k : ℤ) + 2) := by
      nlinarith [sq_nonneg ((k : ℤ) - 1)]
    exact_mod_cast hz

/-- Key integer inequality: for `2 ≤ a + b ≤ D`,
`D * (a + 1) * (b + 1) ≤ (a + b) * ⌊(D + 2)² / 4⌋`. -/
private lemma key_nat_ineq {a b D : ℕ} (h2 : 2 ≤ a + b) (hD : a + b ≤ D) :
    D * (a + 1) * (b + 1) ≤ (a + b) * ((D + 2) ^ 2 / 4) := by
  set s := a + b
  have hab : (a + 1) * (b + 1) ≤ (s + 2) ^ 2 / 4 := by
    have h4 : 4 * ((a + 1) * (b + 1)) ≤ (s + 2) ^ 2 := by
      have h4z : (4 : ℤ) * ((a + 1 : ℤ) * (b + 1 : ℤ)) ≤ ((a + b : ℤ) + 2) ^ 2 := by
        nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
      exact_mod_cast h4z
    exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
  suffices hmono : D * ((s + 2) ^ 2 / 4) ≤ s * ((D + 2) ^ 2 / 4) by
    calc D * (a + 1) * (b + 1) = D * ((a + 1) * (b + 1)) := by ring
      _ ≤ D * ((s + 2) ^ 2 / 4) := Nat.mul_le_mul_left D hab
      _ ≤ s * ((D + 2) ^ 2 / 4) := hmono
  rcases Nat.even_or_odd s with ⟨j, hs⟩ | ⟨j, hs⟩ <;>
  rcases Nat.even_or_odd D with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hMs : (s + 2) ^ 2 / 4 = (j + 1) ^ 2 := by
      have : (s + 2) ^ 2 = 4 * (j + 1) ^ 2 := by rw [hs]; ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    have hMD : (D + 2) ^ 2 / 4 = (k + 1) ^ 2 := by
      have : (D + 2) ^ 2 = 4 * (k + 1) ^ 2 := by rw [hk]; ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hMs, hMD, hs, hk]
    have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hjk : (j : ℤ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
    have hz : ((k : ℤ) + k) * ((j : ℤ) + 1) ^ 2 ≤ ((j : ℤ) + j) * ((k : ℤ) + 1) ^ 2 := by
      have hdiff : ((j : ℤ) + j) * ((k : ℤ) + 1) ^ 2 - ((k : ℤ) + k) * ((j : ℤ) + 1) ^ 2 =
          2 * ((k : ℤ) - j) * ((j : ℤ) * k - 1) := by ring
      have hnonneg : (0 : ℤ) ≤ ((k : ℤ) - j) * ((j : ℤ) * k - 1) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    exact_mod_cast hz
  · have hMs : (s + 2) ^ 2 / 4 = (j + 1) ^ 2 := by
      have : (s + 2) ^ 2 = 4 * (j + 1) ^ 2 := by rw [hs]; ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    have hMD : (D + 2) ^ 2 / 4 = (k + 1) * (k + 2) := by
      have : (D + 2) ^ 2 = 4 * ((k + 1) * (k + 2)) + 1 := by rw [hk]; ring
      rw [this]; omega
    rw [hMs, hMD, hs, hk]
    have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hjk : (j : ℤ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
    have hz : (2 * (k : ℤ) + 1) * ((j : ℤ) + 1) ^ 2 ≤ ((j : ℤ) + j) * (((k : ℤ) + 1) * ((k : ℤ) + 2)) := by
      set t : ℤ := k - j
      have ht : 0 ≤ t := by linarith
      have hk_eq : (k : ℤ) = j + t := by linarith
      rw [hk_eq]
      have hdiff : ((j : ℤ) + j) * (((j : ℤ) + t + 1) * ((j : ℤ) + t + 2)) -
          (2 * ((j : ℤ) + t) + 1) * ((j : ℤ) + 1) ^ 2 =
          2 * (j : ℤ) * t ^ 2 + t * (2 * (j : ℤ) ^ 2 + 2 * (j : ℤ) - 2) + ((j : ℤ) + 1) * ((j : ℤ) - 1) := by ring
      nlinarith
    exact_mod_cast hz
  · have hMs : (s + 2) ^ 2 / 4 = (j + 1) * (j + 2) := by
      have : (s + 2) ^ 2 = 4 * ((j + 1) * (j + 2)) + 1 := by rw [hs]; ring
      rw [this]; omega
    have hMD : (D + 2) ^ 2 / 4 = (k + 1) ^ 2 := by
      have : (D + 2) ^ 2 = 4 * (k + 1) ^ 2 := by rw [hk]; ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hMs, hMD, hs, hk]
    have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hjk : (j : ℤ) + 1 ≤ k := by exact_mod_cast (by omega : j + 1 ≤ k)
    have hz : ((k : ℤ) + k) * (((j : ℤ) + 1) * ((j : ℤ) + 2)) ≤ (2 * (j : ℤ) + 1) * ((k : ℤ) + 1) ^ 2 := by
      set t : ℤ := k - j - 1
      have ht : 0 ≤ t := by linarith
      have hk_eq : (k : ℤ) = j + 1 + t := by linarith
      rw [hk_eq]
      have hdiff : (2 * (j : ℤ) + 1) * ((j : ℤ) + 1 + t + 1) ^ 2 -
          (((j : ℤ) + 1 + t) + ((j : ℤ) + 1 + t)) * (((j : ℤ) + 1) * ((j : ℤ) + 2)) =
          (2 * (j : ℤ) + 1) * t ^ 2 + t * (2 * (j : ℤ) ^ 2 + 4 * (j : ℤ)) + (j : ℤ) * ((j : ℤ) + 2) := by ring
      nlinarith
    exact_mod_cast hz
  · have hMs : (s + 2) ^ 2 / 4 = (j + 1) * (j + 2) := by
      have : (s + 2) ^ 2 = 4 * ((j + 1) * (j + 2)) + 1 := by rw [hs]; ring
      rw [this]; omega
    have hMD : (D + 2) ^ 2 / 4 = (k + 1) * (k + 2) := by
      have : (D + 2) ^ 2 = 4 * ((k + 1) * (k + 2)) + 1 := by rw [hk]; ring
      rw [this]; omega
    rw [hMs, hMD, hs, hk]
    have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hjk : (j : ℤ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
    have hz : (2 * (k : ℤ) + 1) * (((j : ℤ) + 1) * ((j : ℤ) + 2)) ≤
        (2 * (j : ℤ) + 1) * (((k : ℤ) + 1) * ((k : ℤ) + 2)) := by
      set t : ℤ := k - j
      have ht : 0 ≤ t := by linarith
      have hk_eq : (k : ℤ) = j + t := by linarith
      rw [hk_eq]
      have hdiff : (2 * (j : ℤ) + 1) * (((j : ℤ) + t + 1) * ((j : ℤ) + t + 2)) -
          (2 * ((j : ℤ) + t) + 1) * (((j : ℤ) + 1) * ((j : ℤ) + 2)) =
          (2 * (j : ℤ) + 1) * t ^ 2 + t * (2 * (j : ℤ) ^ 2 + 2 * (j : ℤ) - 1) := by ring
      nlinarith
    exact_mod_cast hz

/-- Unified independent domination bound for leaf-rich isolate-free graphs with max degree `≤ D`. -/
private lemma leafRich_bound {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) (hD1 : 1 ≤ D)
    (hDegLe : ∀ v, H.degree v ≤ D)
    (hDegGe : ∀ v, 1 ≤ H.degree v)
    (hRich : ∀ w, 2 ≤ H.degree w →
      2 ≤ ((H.neighborFinset w).filter (fun u => H.degree u = 1)).card) :
    let M := (D + 2) ^ 2 / 4
    M * H.indepDominationNumber ≤ (M - D) * Fintype.card V := by
  intro M
  have h2DM : 2 * D ≤ M := two_mul_le_M hD1
  have hMpos : 0 < M := by omega
  -- Partition V into high-degree vertices S, their leaf neighbors L_S, and K_2 leaves L_L
  let S : Finset V := Finset.univ.filter (fun v => 2 ≤ H.degree v)
  let L_S : Finset V := Finset.univ.filter (fun u => H.degree u = 1 ∧ ∃ v ∈ S, H.Adj u v)
  let L_L : Finset V := Finset.univ.filter (fun u => H.degree u = 1 ∧ ∀ v ∈ S, ¬H.Adj u v)
  have hDisj_S_LS : Disjoint S L_S := by
    rw [Finset.disjoint_left]
    intro x hxS hxLS
    have h1 := (Finset.mem_filter.mp hxS).2
    have h2 := (Finset.mem_filter.mp hxLS).2.1
    omega
  have hDisj_S_LL : Disjoint S L_L := by
    rw [Finset.disjoint_left]
    intro x hxS hxLL
    have h1 := (Finset.mem_filter.mp hxS).2
    have h2 := (Finset.mem_filter.mp hxLL).2.1
    omega
  have hDisj_LS_LL : Disjoint L_S L_L := by
    rw [Finset.disjoint_left]
    intro x hxLS hxLL
    obtain ⟨v, hvS, hadj⟩ := (Finset.mem_filter.mp hxLS).2.2
    exact (Finset.mem_filter.mp hxLL).2.2 v hvS hadj
  have hPart : S ∪ L_S ∪ L_L = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S, L_S, L_L, Finset.mem_filter,
      true_and]
    by_cases h2 : 2 ≤ H.degree x
    · exact Or.inl (Or.inl h2)
    · have h1 : H.degree x = 1 := by have := hDegGe x; omega
      by_cases hex : ∃ v, 2 ≤ H.degree v ∧ H.Adj x v
      · obtain ⟨v, hv2, hadj⟩ := hex
        exact Or.inl (Or.inr ⟨h1, v, hv2, hadj⟩)
      · push Not at hex
        exact Or.inr ⟨h1, fun v hv => hex v hv⟩
  -- Unique neighbor helper for degree-1 vertices
  have hdeg1_uniq : ∀ u, H.degree u = 1 → ∀ v₁ v₂, H.Adj u v₁ → H.Adj u v₂ → v₁ = v₂ := by
    intro u hu1 v₁ v₂ h1 h2
    have hm1 : v₁ ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u v₁).mpr h1
    have hm2 : v₂ ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u v₂).mpr h2
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hu1
    rw [hx, Finset.mem_singleton] at hm1 hm2
    exact hm1.trans hm2.symm
  -- No edges between L_L and S ∪ L_S
  have hNoEdge_LL : ∀ u ∈ L_L, ∀ x, H.Adj u x → x ∈ L_L := by
    intro u huLL x hux
    have hu1 : H.degree u = 1 := (Finset.mem_filter.mp huLL).2.1
    have huNoS : ∀ v ∈ S, ¬H.Adj u v := (Finset.mem_filter.mp huLL).2.2
    have hxNotS : x ∉ S := fun hxS => huNoS x hxS hux
    have hx1 : H.degree x = 1 := by
      have hge := hDegGe x
      have hnot2 : ¬ 2 ≤ H.degree x := fun h2 => hxNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2⟩)
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1, ?_⟩
    intro v hvS hxv
    have hvu : v = u := hdeg1_uniq x hx1 v u hxv hux.symm
    subst hvu
    exact Finset.disjoint_left.mp hDisj_S_LL hvS huLL
  -- Leaf neighborhood of each v ∈ S
  let leafSet : V → Finset V := fun v => H.neighborFinset v ∩ L_S
  have hleafSet_eq : ∀ v ∈ S, leafSet v = (H.neighborFinset v).filter (fun u => H.degree u = 1) := by
    intro v hvS
    ext u
    simp only [leafSet, Finset.mem_inter, Finset.mem_filter, L_S, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, h1, _⟩
      exact ⟨hadj, h1⟩
    · rintro ⟨hadj, h1⟩
      exact ⟨hadj, h1, v, hvS, ((SimpleGraph.mem_neighborFinset H v u).mp hadj).symm⟩
  have hleaf_ge2 : ∀ v ∈ S, 2 ≤ (leafSet v).card := by
    intro v hvS
    rw [hleafSet_eq v hvS]
    exact hRich v (Finset.mem_filter.mp hvS).2
  have hleaf_disj : Set.PairwiseDisjoint (S : Set V) leafSet := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (leafSet v₁) (leafSet v₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 : H.Adj u v₁ := ((SimpleGraph.mem_neighborFinset H v₁ u).mp (Finset.mem_inter.mp hu₁).1).symm
    have h2 : H.Adj u v₂ := ((SimpleGraph.mem_neighborFinset H v₂ u).mp (Finset.mem_inter.mp hu₂).1).symm
    have hu1 : H.degree u = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₁).2).2.1
    exact hne (hdeg1_uniq u hu1 v₁ v₂ h1 h2)
  have hLS_eq_biUnion : L_S = S.biUnion leafSet := by
    ext u
    simp only [Finset.mem_biUnion, leafSet, Finset.mem_inter]
    constructor
    · intro hu
      obtain ⟨v, hvS, hadj⟩ := (Finset.mem_filter.mp hu).2.2
      exact ⟨v, hvS, (SimpleGraph.mem_neighborFinset H v u).mpr hadj.symm, hu⟩
    · rintro ⟨_, _, _, hu⟩
      exact hu
  have hLS_card : L_S.card = ∑ v ∈ S, (leafSet v).card := by
    rw [hLS_eq_biUnion, Finset.card_biUnion hleaf_disj]
  have hDeg_split : ∀ v ∈ S, (H.neighborFinset v ∩ S).card + (leafSet v).card = H.degree v := by
    intro v hvS
    have hdisj : Disjoint (H.neighborFinset v ∩ S) (leafSet v) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisj_S_LS
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext u
    simp only [leafSet, Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hadj
      by_cases h2 : 2 ≤ H.degree u
      · exact Or.inl ⟨hadj, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h2⟩⟩
      · have hu1 : H.degree u = 1 := by have := hDegGe u; omega
        exact Or.inr ⟨hadj, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1, v, hvS, hadj.symm⟩⟩
  -- Step 1: Weighted Caro-Wei on S with weight w(v) = (leafSet v).card - 1 ≥ 1
  let w : V → ℚ := fun v => ((leafSet v).card : ℚ) - 1
  have hw_nonneg : ∀ v ∈ S, 0 ≤ w v := by
    intro v hvS
    have h2 := hleaf_ge2 v hvS
    have : (1 : ℚ) ≤ ((leafSet v).card : ℚ) := by exact_mod_cast (by omega : 1 ≤ (leafSet v).card)
    dsimp [w]
    linarith
  obtain ⟨A, hAS, hAind, hAsum⟩ := weighted_caro_wei H S w hw_nonneg
  -- Step 2: Extend A to a maximal independent set I_S ⊆ S of H[S]
  obtain ⟨I_S, hAI_S, hIS_S, hIS_ind, hIS_dom⟩ := exists_max_indep_subset H S A hAS hAind
  -- Step 3: Take a maximal independent set I_L ⊆ L_L of H[L_L]
  obtain ⟨I_L, _, hIL_LL, hIL_ind, hIL_dom⟩ :=
    exists_max_indep_subset H L_L ∅ (Finset.empty_subset _) (by simp [SimpleGraph.IsIndepSet])
  -- Prove 2 * I_L.card = L_L.card via the unique-neighbor bijection I_L ≃ L_L \ I_L
  have hIL_half : I_L.card = (L_L \ I_L).card := by
    have hex_nb : ∀ u ∈ L_L, ∃ x, H.Adj u x := by
      intro u hu
      have h1 : H.degree u = 1 := (Finset.mem_filter.mp hu).2.1
      have hpos : 0 < (H.neighborFinset u).card := by
        rw [H.card_neighborFinset_eq_degree, h1]
        exact Nat.zero_lt_one
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, (SimpleGraph.mem_neighborFinset H u x).mp hx⟩
    let nb : V → V := fun u =>
      if h : ∃ x, H.Adj u x then Classical.choose h else u
    have hnb_adj : ∀ u ∈ L_L, H.Adj u (nb u) := by
      intro u hu
      have h := hex_nb u hu
      dsimp [nb]
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact Classical.choose_spec h
    refine Finset.card_bij (fun u _ => nb u) ?_ ?_ ?_
    · intro u hu
      have huLL := hIL_LL hu
      have hadj := hnb_adj u huLL
      refine Finset.mem_sdiff.mpr ⟨hNoEdge_LL u huLL (nb u) hadj, ?_⟩
      intro hmem
      exact hIL_ind (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hmem) hadj.ne hadj
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := hnb_adj u₁ (hIL_LL hu₁)
      have h2 := hnb_adj u₂ (hIL_LL hu₂)
      rw [heq] at h1
      have hv1 : H.degree (nb u₂) = 1 :=
        (Finset.mem_filter.mp (hNoEdge_LL u₂ (hIL_LL hu₂) (nb u₂) h2)).2.1
      exact hdeg1_uniq (nb u₂) hv1 u₁ u₂ h1.symm h2.symm
    · intro v hv
      obtain ⟨hvLL, hvNotIL⟩ := Finset.mem_sdiff.mp hv
      rcases hIL_dom v hvLL with hvIL | ⟨u, huIL, hvu⟩
      · exact (hvNotIL hvIL).elim
      · refine ⟨u, huIL, ?_⟩
        have hu1 : H.degree u = 1 := (Finset.mem_filter.mp (hIL_LL huIL)).2.1
        exact hdeg1_uniq u hu1 (nb u) v (hnb_adj u (hIL_LL huIL)) hvu.symm
  have hLL_card_eq : (L_L.card : ℚ) = 2 * ((L_L \ I_L).card : ℚ) := by
    have h1 : (L_L \ I_L).card + I_L.card = L_L.card := Finset.card_sdiff_add_card_eq_card hIL_LL
    rw [hIL_half] at h1
    have h2 : L_L.card = 2 * (L_L \ I_L).card := by omega
    exact_mod_cast h2
  -- Step 4: Define the independent dominating set I = I_S ∪ I_L ∪ U
  let U : Finset V := L_S.filter (fun u => ∀ v ∈ I_S, ¬H.Adj u v)
  let I : Finset V := I_S ∪ I_L ∪ U
  have hI_ind : H.IsIndepSet (I : Set V) := by
    intro x hx y hy hxy hadj
    simp only [I, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    have hNotLL_LS : ∀ a ∈ L_L, ∀ b ∈ L_S, ¬H.Adj a b := fun a ha b hb h =>
      Finset.disjoint_left.mp hDisj_LS_LL hb (hNoEdge_LL a ha b h)
    have hNotLL_S : ∀ a ∈ L_L, ∀ b ∈ S, ¬H.Adj a b := fun a ha b hb h =>
      Finset.disjoint_left.mp hDisj_S_LL hb (hNoEdge_LL a ha b h)
    have hNotLS_LS : ∀ a ∈ L_S, ∀ b ∈ L_S, ¬H.Adj a b := by
      intro a ha b hb hab
      have ha1 := (Finset.mem_filter.mp ha).2.1
      obtain ⟨v, hvS, hav⟩ := (Finset.mem_filter.mp ha).2.2
      have hbv : b = v := hdeg1_uniq a ha1 b v hab hav
      subst hbv
      exact Finset.disjoint_left.mp hDisj_S_LS hvS hb
    rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
    · exact hIS_ind (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy hadj
    · exact hNotLL_S y (hIL_LL hy) x (hIS_S hx) hadj.symm
    · exact (Finset.mem_filter.mp hy).2 x hx hadj.symm
    · exact hNotLL_S x (hIL_LL hx) y (hIS_S hy) hadj
    · exact hIL_ind (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy hadj
    · exact hNotLL_LS x (hIL_LL hx) y (Finset.mem_filter.mp hy).1 hadj
    · exact (Finset.mem_filter.mp hx).2 y hy hadj
    · exact hNotLL_LS y (hIL_LL hy) x (Finset.mem_filter.mp hx).1 hadj.symm
    · exact hNotLS_LS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hadj
  have hI_dom : H.IsDominating (I : Set V) := by
    intro x
    have hxU : x ∈ S ∪ L_S ∪ L_L := hPart.symm ▸ Finset.mem_univ x
    simp only [Finset.mem_union] at hxU
    rcases hxU with (hxS | hxLS) | hxLL
    · rcases hIS_dom x hxS with hxIS | ⟨y, hyIS, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hxIS)))
      · exact Or.inr ⟨y, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hyIS)),
          hadj⟩
    · by_cases hdom : ∀ v ∈ I_S, ¬H.Adj x v
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxLS, hdom⟩)))
      · push Not at hdom
        obtain ⟨v, hvIS, hadj⟩ := hdom
        exact Or.inr ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hvIS)),
          hadj⟩
    · rcases hIL_dom x hxLL with hxIL | ⟨y, hyIL, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hxIL)))
      · exact Or.inr ⟨y, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hyIL)),
          hadj⟩
  -- Step 5: Compute |V \ I| = |L_L \ I_L| + |S \ I_S| + |L_S \ U|
  have hU_sub : U ⊆ L_S := Finset.filter_subset _ _
  have hLS_sdiff_U : L_S \ U = I_S.biUnion leafSet := by
    ext u
    simp only [Finset.mem_sdiff, U, Finset.mem_filter, Finset.mem_biUnion, leafSet,
      Finset.mem_inter, not_and, not_forall, Classical.not_not]
    constructor
    · rintro ⟨huLS, hex⟩
      obtain ⟨v, hvIS, hadj⟩ := hex huLS
      exact ⟨v, hvIS, (SimpleGraph.mem_neighborFinset H v u).mpr hadj.symm, huLS⟩
    · rintro ⟨v, hvIS, hadj, huLS⟩
      exact ⟨huLS, fun _ => ⟨v, hvIS, ((SimpleGraph.mem_neighborFinset H v u).mp hadj).symm⟩⟩
  have hLS_sdiff_card : (L_S \ U).card = ∑ v ∈ I_S, (leafSet v).card := by
    rw [hLS_sdiff_U, Finset.card_biUnion (hleaf_disj.subset (by exact_mod_cast hIS_S))]
  have hCompl_eq : Finset.univ \ I = (S \ I_S) ∪ (L_S \ U) ∪ (L_L \ I_L) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I, Finset.mem_union, not_or]
    have hxP : x ∈ S ∨ x ∈ L_S ∨ x ∈ L_L := by
      have : x ∈ S ∪ L_S ∪ L_L := hPart.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at this
      tauto
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hx3⟩
      rcases hxP with hxS | hxLS | hxLL
      · exact Or.inl (Or.inl ⟨hxS, hx1⟩)
      · exact Or.inl (Or.inr ⟨hxLS, hx3⟩)
      · exact Or.inr ⟨hxLL, hx2⟩
    · rintro ((⟨hxS, hx1⟩ | ⟨hxLS, hx3⟩) | ⟨hxLL, hx2⟩)
      · exact ⟨⟨hx1, fun h => Finset.disjoint_left.mp hDisj_S_LL hxS (hIL_LL h)⟩,
          fun h => Finset.disjoint_left.mp hDisj_S_LS hxS (hU_sub h)⟩
      · exact ⟨⟨fun h => Finset.disjoint_left.mp hDisj_S_LS (hIS_S h) hxLS,
          fun h => Finset.disjoint_left.mp hDisj_LS_LL hxLS (hIL_LL h)⟩, hx3⟩
      · exact ⟨⟨fun h => Finset.disjoint_left.mp hDisj_S_LL (hIS_S h) hxLL, hx2⟩,
          fun h => Finset.disjoint_left.mp hDisj_LS_LL (hU_sub h) hxLL⟩
  have hCompl_card : (Finset.univ \ I).card =
      (S \ I_S).card + (L_S \ U).card + (L_L \ I_L).card := by
    rw [hCompl_eq]
    have hd1 : Disjoint (S \ I_S) (L_S \ U) :=
      Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hDisj_S_LS
    have hd2 : Disjoint ((S \ I_S) ∪ (L_S \ U)) (L_L \ I_L) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hDisj_S_LL,
        Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hDisj_LS_LL⟩
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hV_card : Fintype.card V = S.card + L_S.card + L_L.card := by
    have h1 : (Finset.univ : Finset V).card = (S ∪ L_S ∪ L_L).card := by rw [hPart]
    rw [Finset.card_univ] at h1
    have hd2 : Disjoint (S ∪ L_S) L_L :=
      Finset.disjoint_union_left.mpr ⟨hDisj_S_LL, hDisj_LS_LL⟩
    rw [h1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hDisj_S_LS]
  -- Step 6: Rational lower bound on |V \ I|
  have hCompl_q : ((Finset.univ \ I).card : ℚ) =
      (S.card : ℚ) + (∑ v ∈ I_S, w v) + (L_L.card : ℚ) / 2 := by
    rw [hCompl_card, hLS_sdiff_card]
    push_cast
    have hS_split : ((S \ I_S).card : ℚ) = (S.card : ℚ) - (I_S.card : ℚ) := by
      have h1 : (S \ I_S).card + I_S.card = S.card := Finset.card_sdiff_add_card_eq_card hIS_S
      have h1q : ((S \ I_S).card : ℚ) + (I_S.card : ℚ) = (S.card : ℚ) := by exact_mod_cast h1
      linarith
    have hsum_w : ∑ v ∈ I_S, w v = (∑ v ∈ I_S, ((leafSet v).card : ℚ)) - (I_S.card : ℚ) := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hSum_I_S_ge : ∑ v ∈ A, w v ≤ ∑ v ∈ I_S, w v :=
    Finset.sum_le_sum_of_subset_of_nonneg hAI_S (fun v hv _ => hw_nonneg v (hIS_S hv))
  have hTerm_ge : ∀ v ∈ S,
      ((D : ℚ) / (M : ℚ)) * (((leafSet v).card : ℚ) + 1) ≤
        1 + w v / (((H.neighborFinset v ∩ S).card : ℚ) + 1) := by
    intro v hvS
    set a := (H.neighborFinset v ∩ S).card
    set b := (leafSet v).card
    have hab_eq : a + b = H.degree v := hDeg_split v hvS
    have hab_ge2 : 2 ≤ a + b := hab_eq ▸ (Finset.mem_filter.mp hvS).2
    have hab_leD : a + b ≤ D := hab_eq ▸ hDegLe v
    have hkey : D * (a + 1) * (b + 1) ≤ (a + b) * M := key_nat_ineq hab_ge2 hab_leD
    have hkey_q : (D : ℚ) * ((a : ℚ) + 1) * ((b : ℚ) + 1) ≤ ((a : ℚ) + (b : ℚ)) * (M : ℚ) := by
      exact_mod_cast hkey
    have hM_q : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
    have ha_q : (0 : ℚ) < (a : ℚ) + 1 := by positivity
    have hrew : 1 + ((b : ℚ) - 1) / ((a : ℚ) + 1) = ((a : ℚ) + (b : ℚ)) / ((a : ℚ) + 1) := by
      field_simp
      ring
    dsimp only [w]
    rw [hrew, div_mul_eq_mul_div, div_le_div_iff₀ hM_q ha_q]
    nlinarith
  have hSL_q : ((D : ℚ) / (M : ℚ)) * ((S.card : ℚ) + (L_S.card : ℚ)) ≤
      (S.card : ℚ) + ∑ v ∈ I_S, w v := by
    have hSL_sum : (S.card : ℚ) + (L_S.card : ℚ) = ∑ v ∈ S, (((leafSet v).card : ℚ) + 1) := by
      rw [hLS_card, Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    have h1 : ((D : ℚ) / (M : ℚ)) * ((S.card : ℚ) + (L_S.card : ℚ)) ≤
        ∑ v ∈ S, (1 + w v / (((H.neighborFinset v ∩ S).card : ℚ) + 1)) := by
      rw [hSL_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hTerm_ge
    have h2 : ∑ v ∈ S, (1 + w v / (((H.neighborFinset v ∩ S).card : ℚ) + 1)) =
        (S.card : ℚ) + ∑ v ∈ S, w v / (((H.neighborFinset v ∩ S).card : ℚ) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hLL_q : ((D : ℚ) / (M : ℚ)) * (L_L.card : ℚ) ≤ (L_L.card : ℚ) / 2 := by
    have h2DM_q : 2 * (D : ℚ) ≤ (M : ℚ) := by exact_mod_cast h2DM
    have hM_q : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
    have hDM_half : (D : ℚ) / (M : ℚ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hM_q (by norm_num)]
      linarith
    have hLL_nn : (0 : ℚ) ≤ (L_L.card : ℚ) := by positivity
    calc ((D : ℚ) / (M : ℚ)) * (L_L.card : ℚ) ≤ (1 / 2) * (L_L.card : ℚ) :=
          mul_le_mul_of_nonneg_right hDM_half hLL_nn
      _ = (L_L.card : ℚ) / 2 := by ring
  have hMain_q : ((D : ℚ) / (M : ℚ)) * (Fintype.card V : ℚ) ≤ ((Finset.univ \ I).card : ℚ) := by
    have hVq : (Fintype.card V : ℚ) = (S.card : ℚ) + (L_S.card : ℚ) + (L_L.card : ℚ) := by
      exact_mod_cast hV_card
    rw [hVq, hCompl_q]
    linarith
  have hI_compl : (Finset.univ \ I).card + I.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
  have hMI_le : M * I.card ≤ (M - D) * Fintype.card V := by
    have hM_q : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
    have h1 : (D : ℚ) * (Fintype.card V : ℚ) ≤ (M : ℚ) * ((Finset.univ \ I).card : ℚ) := by
      rw [div_mul_eq_mul_div] at hMain_q
      have := (div_le_iff₀ hM_q).mp hMain_q
      linarith
    have h1n : D * (Fintype.card V) ≤ M * (Finset.univ \ I).card := by exact_mod_cast h1
    have hDM : D ≤ M := by omega
    have h2 : M * (Finset.univ \ I).card + M * I.card = M * Fintype.card V := by
      rw [← Nat.mul_add, hI_compl]
    have h3 : (M - D) * Fintype.card V + D * Fintype.card V = M * Fintype.card V := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hDM]
    omega
  exact le_trans (Nat.mul_le_mul_left M (indepDominationNumber_le_card H I hI_ind hI_dom)) hMI_le

/-- Unified independent domination bound for any isolate-free graph. -/
private lemma unified_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hIso : 0 < G.minDegree) :
    let D := G.maxDegree
    let M := (D + 2) ^ 2 / 4
    M * G.indepDominationNumber ≤ (M - D) * Fintype.card V := by
  intro D M
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : G.minDegree = 0 := by
      simp [SimpleGraph.minDegree]
    omega
  have hDegGe : ∀ v : V, 1 ≤ G.degree v := fun v =>
    le_trans hIso (G.minDegree_le_degree v)
  have hD1 : 1 ≤ D := by
    obtain ⟨v⟩ := hne
    exact le_trans (hDegGe v) (G.degree_le_maxDegree v)
  obtain ⟨H, hDecH, hHle, hHis, hHind, hHrich⟩ := exists_leafRich_subgraph G hDegGe
  have hHdegLe : ∀ v : V, H.degree v ≤ D := by
    intro v
    have h1 : H.degree v ≤ G.degree v := by
      simp only [SimpleGraph.degree]
      apply Finset.card_le_card
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hHle hy
    exact le_trans h1 (G.degree_le_maxDegree v)
  exact le_trans (Nat.mul_le_mul_left M hHind)
    (leafRich_bound H D hD1 hHdegLe hHis hHrich)

end Helpers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/--
**Conjecture 1.6 (Even case).**
For a nonempty isolate-free graph $G$ on $n$ vertices,
if $D$ is even, then $(D + 2)^2 \cdot i(G) \leq (D^2 + 4) \cdot n$.

Proved by Cho, Kim, Kim and Oum ([arxiv/2202.09594](https://arxiv.org/abs/2202.09594),
Corollary 1.3).
-/
theorem independentDominationEven (hIso : 0 < G.minDegree) (hEven : Even G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 2)^2 * i ≤ (D^2 + 4) * n := by
  intro D i n
  have h := unified_bound G hIso
  rcases hEven with ⟨k, hk⟩
  have hM : (D + 2) ^ 2 / 4 = (k + 1) ^ 2 := by
    have : (D + 2) ^ 2 = 4 * (k + 1) ^ 2 := by dsimp [D]; rw [hk]; ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  have hM4 : 4 * ((D + 2) ^ 2 / 4) = (D + 2) ^ 2 := by
    rw [hM]; dsimp [D]; rw [hk]; ring
  have hDM : D ≤ (D + 2) ^ 2 / 4 := by
    rw [hM]; dsimp [D]; rw [hk]; nlinarith
  have hMD4 : 4 * ((D + 2) ^ 2 / 4 - D) = D ^ 2 + 4 := by
    have h1 : 4 * ((D + 2) ^ 2 / 4 - D) + 4 * D = 4 * ((D + 2) ^ 2 / 4) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hDM]
    have h2 : (D + 2) ^ 2 = (D ^ 2 + 4) + 4 * D := by ring
    omega
  have hmul : 4 * (((D + 2) ^ 2 / 4) * i) ≤ 4 * (((D + 2) ^ 2 / 4 - D) * n) :=
    Nat.mul_le_mul_left 4 h
  rw [← Nat.mul_assoc, hM4, ← Nat.mul_assoc, hMD4] at hmul
  exact hmul

/--
**Conjecture 1.6 (Odd case).**
For a nonempty isolate-free graph $G$ on $n$ vertices,
if $D$ is odd, then $(D + 1)(D + 3) \cdot i(G) \leq (D^2 + 3) \cdot n$.

Proved by Cho, Kim, Kim and Oum ([arxiv/2202.09594](https://arxiv.org/abs/2202.09594),
Corollary 1.3).
-/
theorem independentDominationOdd (hIso : 0 < G.minDegree) (hOdd : Odd G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 1) * (D + 3) * i ≤ (D^2 + 3) * n := by
  intro D i n
  have h := unified_bound G hIso
  rcases hOdd with ⟨k, hk⟩
  have hM : (D + 2) ^ 2 / 4 = (k + 1) * (k + 2) := by
    have : (D + 2) ^ 2 = 4 * ((k + 1) * (k + 2)) + 1 := by dsimp [D]; rw [hk]; ring
    rw [this]; omega
  have hM4 : 4 * ((D + 2) ^ 2 / 4) = (D + 1) * (D + 3) := by
    rw [hM]; dsimp [D]; rw [hk]; ring
  have hDM : D ≤ (D + 2) ^ 2 / 4 := by
    rw [hM]; dsimp [D]; rw [hk]; nlinarith
  have hMD4 : 4 * ((D + 2) ^ 2 / 4 - D) = D ^ 2 + 3 := by
    have h1 : 4 * ((D + 2) ^ 2 / 4 - D) + 4 * D = 4 * ((D + 2) ^ 2 / 4) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hDM]
    have h2 : (D + 1) * (D + 3) = (D ^ 2 + 3) + 4 * D := by ring
    omega
  have hmul : 4 * (((D + 2) ^ 2 / 4) * i) ≤ 4 * (((D + 2) ^ 2 / 4 - D) * n) :=
    Nat.mul_le_mul_left 4 h
  rw [← Nat.mul_assoc, hM4, ← Nat.mul_assoc, hMD4] at hmul
  exact hmul

end Arxiv.«2107.00295»
