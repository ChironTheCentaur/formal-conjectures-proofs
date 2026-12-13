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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Written on the Wall II - Conjecture 91 (Refutation)

Formalizes Max Talwar's 2026 11-vertex counterexample (graph6 `JBza_CB?wF_`) to
Written on the Wall II Conjecture 91: `K_{3,3}` minus an edge together with a `K_5`,
joined by two edges into one `K_5`-vertex, satisfying `b(G) ≥ 8`, `f(G) ≤ 6`, and `l(G) ≤ 2`,
so `b(G) ≥ 8 > 7 ≥ 1 + f(G) · ⌈l(G)⌉ / 2`.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The same quantity as a real number. -/
noncomputable def indepNeighbors (G : SimpleGraph α) (v : α) : ℝ :=
  (indepNeighborsCard G v : ℝ)

/-- Average of `indepNeighbors` over all vertices. -/
noncomputable def averageIndepNeighbors (G : SimpleGraph α) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)

/-- Abbreviation for the average independence number of the neighborhoods. -/
noncomputable abbrev l (G : SimpleGraph α) : ℝ := averageIndepNeighbors G

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture91

open SimpleGraph

/-- Adjacency predicate for Max Talwar's 11-vertex graph `JBza_CB?wF_`:
vertices `0,1,2` and `3,4,5` form `K_{3,3}` minus the edge `(0,3)`,
vertices `6,7,8,9,10` form a `K_5`, and `6` is joined to `1` and `3`. -/
private def adj91 (u v : Fin 11) : Prop :=
  (u.val ≤ 2 ∧ 3 ≤ v.val ∧ v.val ≤ 5 ∧ ¬(u.val = 0 ∧ v.val = 3)) ∨
  (v.val ≤ 2 ∧ 3 ≤ u.val ∧ u.val ≤ 5 ∧ ¬(v.val = 0 ∧ u.val = 3)) ∨
  (6 ≤ u.val ∧ 6 ≤ v.val ∧ u ≠ v) ∨
  (u.val = 6 ∧ (v.val = 1 ∨ v.val = 3)) ∨
  (v.val = 6 ∧ (u.val = 1 ∨ u.val = 3))

private instance : DecidableRel adj91 := fun _ _ => by unfold adj91; infer_instance

private def G91 : SimpleGraph (Fin 11) where
  Adj := adj91
  symm.symm u v h := by
    rcases h with h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  loopless.irrefl u h := by
    rcases h with h | h | h | h | h <;> omega

private instance : DecidableRel G91.Adj := inferInstanceAs (DecidableRel adj91)

private lemma G91_connected : G91.Connected := by
  have reach1 : ∀ v : Fin 11, G91.Reachable v 1 := by
    intro v
    fin_cases v
    · exact (Adj.reachable (show G91.Adj 0 4 by decide)).trans
        (Adj.reachable (show G91.Adj 4 1 by decide))
    · exact Reachable.refl 1
    · exact (Adj.reachable (show G91.Adj 2 3 by decide)).trans
        (Adj.reachable (show G91.Adj 3 1 by decide))
    · exact Adj.reachable (show G91.Adj 3 1 by decide)
    · exact Adj.reachable (show G91.Adj 4 1 by decide)
    · exact Adj.reachable (show G91.Adj 5 1 by decide)
    · exact Adj.reachable (show G91.Adj 6 1 by decide)
    · exact (Adj.reachable (show G91.Adj 7 6 by decide)).trans
        (Adj.reachable (show G91.Adj 6 1 by decide))
    · exact (Adj.reachable (show G91.Adj 8 6 by decide)).trans
        (Adj.reachable (show G91.Adj 6 1 by decide))
    · exact (Adj.reachable (show G91.Adj 9 6 by decide)).trans
        (Adj.reachable (show G91.Adj 6 1 by decide))
    · exact (Adj.reachable (show G91.Adj 10 6 by decide)).trans
        (Adj.reachable (show G91.Adj 6 1 by decide))
  exact Connected.mk fun u v => (reach1 u).trans (reach1 v).symm

/-- A triangle in an induced subgraph contradicts acyclicity. -/
private lemma not_isAcyclic_of_triangle {V : Type*} {G : SimpleGraph V} {s : Set V}
    {a b c : V} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ¬ (G.induce s).IsAcyclic := by
  intro hacyc
  let a' : s := ⟨a, ha⟩
  let b' : s := ⟨b, hb⟩
  let c' : s := ⟨c, hc⟩
  have hab' : (G.induce s).Adj a' b' := hab
  have hbc' : (G.induce s).Adj b' c' := hbc
  have hca' : (G.induce s).Adj c' a' := hca
  have hne_ab : a' ≠ b' := hab'.ne
  have hne_bc : b' ≠ c' := hbc'.ne
  have hne_ca : c' ≠ a' := hca'.ne
  let w : (G.induce s).Walk a' a' := .cons hab' (.cons hbc' (.cons hca' .nil))
  have hw : w.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · simp [w, hne_ab, hne_ab.symm, hne_bc, hne_ca, hne_ca.symm]
    · simp [w]
    · simp [w, hne_ab.symm, hne_bc, hne_ca]
  exact hacyc w hw

/-- A 4-cycle in an induced subgraph contradicts acyclicity. -/
private lemma not_isAcyclic_of_c4 {V : Type*} {G : SimpleGraph V} {s : Set V}
    {a b c d : V} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    ¬ (G.induce s).IsAcyclic := by
  intro hacyc
  let a' : s := ⟨a, ha⟩
  let b' : s := ⟨b, hb⟩
  let c' : s := ⟨c, hc⟩
  let d' : s := ⟨d, hd⟩
  have hab' : (G.induce s).Adj a' b' := hab
  have hbc' : (G.induce s).Adj b' c' := hbc
  have hcd' : (G.induce s).Adj c' d' := hcd
  have hda' : (G.induce s).Adj d' a' := hda
  have h1 : a' ≠ b' := fun h => hab_ne (congrArg Subtype.val h)
  have h2 : a' ≠ c' := fun h => hac_ne (congrArg Subtype.val h)
  have h3 : a' ≠ d' := fun h => had_ne (congrArg Subtype.val h)
  have h4 : b' ≠ c' := fun h => hbc_ne (congrArg Subtype.val h)
  have h5 : b' ≠ d' := fun h => hbd_ne (congrArg Subtype.val h)
  have h6 : c' ≠ d' := fun h => hcd_ne (congrArg Subtype.val h)
  let w : (G.induce s).Walk a' a' := .cons hab' (.cons hbc' (.cons hcd' (.cons hda' .nil)))
  have hw : w.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · simp [w, h1, h1.symm, h2, h2.symm, h3, h3.symm, h4, h5, h6]
    · simp [w]
    · simp [w, h1.symm, h2.symm, h3.symm, h4, h5, h6]
  exact hacyc w hw

/-- Every induced forest of `G91` has at most 6 vertices: at most 4 in `{0..5}` and at most 2 in `{6..10}`. -/
private lemma card_le_six_of_induce_isAcyclic (s : Finset (Fin 11))
    (hs : (G91.induce (s : Set (Fin 11))).IsAcyclic) : s.card ≤ 6 := by
  let s1 := s.filter (fun v : Fin 11 => v.val < 6)
  let s2 := s.filter (fun v : Fin 11 => ¬ v.val < 6)
  have hsplit : s1.card + s2.card = s.card := Finset.card_filter_add_card_filter_not _
  have hs2 : s2.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ s2.card := by omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h3
    rw [Finset.card_eq_three] at ht_card
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht_card
    have ha : a ∈ s2 := ht_sub (by simp)
    have hb : b ∈ s2 := ht_sub (by simp)
    have hc : c ∈ s2 := ht_sub (by simp)
    simp only [s2, Finset.mem_filter, not_lt] at ha hb hc
    have hadj_ab : G91.Adj a b := Or.inr (Or.inr (Or.inl ⟨ha.2, hb.2, hab⟩))
    have hadj_bc : G91.Adj b c := Or.inr (Or.inr (Or.inl ⟨hb.2, hc.2, hbc⟩))
    have hadj_ca : G91.Adj c a := Or.inr (Or.inr (Or.inl ⟨hc.2, ha.2, hac.symm⟩))
    exact not_isAcyclic_of_triangle ha.1 hb.1 hc.1 hadj_ab hadj_bc hadj_ca hs
  have hs1 : s1.card ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ s1.card := by omega
    have hsum : s1.card =
        (if (0 : Fin 11) ∈ s then 1 else 0) + (if (1 : Fin 11) ∈ s then 1 else 0) +
        (if (2 : Fin 11) ∈ s then 1 else 0) + (if (3 : Fin 11) ∈ s then 1 else 0) +
        (if (4 : Fin 11) ∈ s then 1 else 0) + (if (5 : Fin 11) ∈ s then 1 else 0) := by
      have hs1_eq : s1 = ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)).filter (· ∈ s) := by
        ext v
        simp only [s1, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, hlt⟩
          refine ⟨?_, hv⟩
          fin_cases v <;> simp_all
        · rintro ⟨hmem, hv⟩
          refine ⟨hv, ?_⟩
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs1_eq, Finset.card_filter]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton]
      omega
    have c4 : ∀ (a b c d : Fin 11),
        a ∈ s → b ∈ s → c ∈ s → d ∈ s →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        G91.Adj a b → G91.Adj b c → G91.Adj c d → G91.Adj d a → False :=
      fun a b c d ha hb hc hd h1 h2 h3 h4 h5' h6 e1 e2 e3 e4 =>
        not_isAcyclic_of_c4 ha hb hc hd h1 h2 h3 h4 h5' h6 e1 e2 e3 e4 hs
    by_cases h0 : (0 : Fin 11) ∈ s <;>
    by_cases h1 : (1 : Fin 11) ∈ s <;>
    by_cases h2 : (2 : Fin 11) ∈ s <;>
    by_cases h3 : (3 : Fin 11) ∈ s <;>
    by_cases h4 : (4 : Fin 11) ∈ s <;>
    by_cases h5' : (5 : Fin 11) ∈ s
    all_goals simp only [h0, h1, h2, h3, h4, h5', ite_true, ite_false] at hsum
    all_goals first
      | omega
      | exact c4 0 4 1 5 h0 h4 h1 h5' (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact c4 0 4 2 5 h0 h4 h2 h5' (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact c4 1 4 2 5 h1 h4 h2 h5' (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact c4 1 3 2 5 h1 h3 h2 h5' (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      | exact c4 1 3 2 4 h1 h3 h2 h4 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  omega

/-- Clique-cover upper bound on `indepNeighborsCard`: if `col : α → ℕ` maps neighbors of `w`
into `[0, k)` and assigns distinct colors to non-adjacent neighbors of `w`, then
`indepNeighborsCard G w ≤ k`. -/
private lemma indepNeighborsCard_le_of_cliqueCover {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (w : α) (k : ℕ) (col : α → ℕ)
    (hbound : ∀ u : α, G.Adj w u → col u < k)
    (hcol : ∀ u v : α, G.Adj w u → G.Adj w v → u ≠ v → col u = col v → G.Adj u v) :
    indepNeighborsCard G w ≤ k := by
  unfold indepNeighborsCard SimpleGraph.indepNum
  refine csSup_le ⟨0, ∅, ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩ ?_
  rintro n ⟨t, ht⟩
  rw [← ht.card_eq]
  have hinj : Set.InjOn (fun x : G.neighborSet w => col x.val) (t : Set (G.neighborSet w)) := by
    intro x hx y hy hxy
    by_contra hne
    have hval_ne : x.val ≠ y.val := fun h => hne (Subtype.ext h)
    have hadj : G.Adj x.val y.val := hcol x.val y.val x.prop y.prop hval_ne hxy
    exact ht.isIndepSet hx hy hne hadj
  have hsub : t.image (fun x : G.neighborSet w => col x.val) ⊆ Finset.range k := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
    exact Finset.mem_range.mpr (hbound x.val x.prop)
  calc t.card = (t.image (fun x : G.neighborSet w => col x.val)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card hsub
    _ = k := Finset.card_range k

/-- Local clique cover bound for each vertex `w` of `G91`. -/
private def lBound (w : Fin 11) : ℕ :=
  match w.val with
  | 0 => 2
  | 1 => 3
  | 2 => 3
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | 6 => 2
  | _ => 1

private def lColor (w u : Fin 11) : ℕ :=
  match w.val with
  | 0 => if u.val = 4 then 0 else 1
  | 1 => if u.val = 4 then 1 else if u.val = 5 then 2 else 0
  | 2 => if u.val = 3 then 0 else if u.val = 4 then 1 else 2
  | 3 => if u.val = 2 then 1 else 0
  | 4 => if u.val = 0 then 0 else if u.val = 1 then 1 else 2
  | 5 => if u.val = 0 then 0 else if u.val = 1 then 1 else 2
  | 6 => if u.val = 1 ∨ u.val = 3 then 0 else 1
  | _ => 0

private lemma lColor_lt :
    ∀ (w u : Fin 11), G91.Adj w u → lColor w u < lBound w := by
  decide

private lemma lColor_valid :
    ∀ (w u v : Fin 11), G91.Adj w u → G91.Adj w v → u ≠ v →
      lColor w u = lColor w v → G91.Adj u v := by
  decide

private lemma sum_lBound : ∑ w : Fin 11, lBound w = 22 := by decide

/-- Witness for `b(G91) ≥ 8`: the 8-vertex set `{0,1,2,3,4,5,7,8}` is bipartite. -/
private def bipSet : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 7, 8}

private def bipColor (v : Fin 11) : Fin 2 :=
  if v.val ≤ 2 ∨ v.val = 7 then 0 else 1

private lemma bipColor_valid :
    ∀ u ∈ bipSet, ∀ v ∈ bipSet, G91.Adj u v → bipColor u ≠ bipColor v := by
  decide

/--
WOWII [Conjecture 91](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
(disproved, 2026):

For a simple connected graph `G`,
`b(G) ≤ 1 + f(G) · ⌈avg_v l(v)⌉ / 2`
where `b(G)` is the largest induced bipartite subgraph size,
`f(G) = largestInducedForestSize G` is the largest induced forest size, and
`avg_v l(v) = l G` is the average independence number of the neighbourhoods.

Disproved by an 11-vertex counterexample (Max Talwar, 2026; graph6
`JBza_CB?wF_`) with `b(G) = 8`, `f(G) = 6` and `l G = 2`, violating
`8 ≤ 1 + 6·⌈2⌉/2 = 7`.
-/
theorem conjecture91 :
    ¬ ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) (_ : G.Connected),
        b G ≤ 1 + (G.largestInducedForestSize : ℝ) * ⌈l G⌉ / 2 := by
  intro hconj
  let G : SimpleGraph (ULift (Fin 11)) := G91.comap ULift.down
  have hG_conn : G.Connected := by
    let iso : G91 ≃g G :=
      { toEquiv := Equiv.ulift.symm
        map_rel_iff' := fun {a b} => Iff.rfl }
    exact iso.connected_iff.mp G91_connected
  have hineq := hconj G hG_conn
  -- 1. b G ≥ 8
  have hb : (8 : ℝ) ≤ b G := by
    unfold b largestInducedBipartiteSubgraphSize
    have hnat : 8 ≤ sSup { n | ∃ s : Finset (ULift (Fin 11)), (G.induce s).IsBipartite ∧ s.card = n } := by
      refine le_csSup ?_ ?_
      · exact ⟨11, by
          rintro n ⟨s, _, rfl⟩
          calc s.card ≤ Fintype.card (ULift (Fin 11)) := Finset.card_le_univ s
            _ = 11 := by simp⟩
      · let s : Finset (ULift (Fin 11)) := bipSet.map ⟨ULift.up, ULift.up_injective⟩
        refine ⟨s, ?_, ?_⟩
        · refine ⟨Coloring.mk (fun v => bipColor v.val.down) ?_⟩
          intro u v huv
          have hu : u.val.down ∈ bipSet := by
            have := u.prop
            simp only [s, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at this
            rcases this with ⟨x, hx, hxu⟩
            rw [← hxu]; exact hx
          have hv : v.val.down ∈ bipSet := by
            have := v.prop
            simp only [s, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at this
            rcases this with ⟨x, hx, hxv⟩
            rw [← hxv]; exact hx
          exact bipColor_valid u.val.down hu v.val.down hv huv
        · simp [s, bipSet]
    exact_mod_cast hnat
  -- 2. largestInducedForestSize G ≤ 6
  have hf : G.largestInducedForestSize ≤ 6 := by
    unfold largestInducedForestSize
    refine csSup_le ⟨0, ∅, ?_, rfl⟩ ?_
    · intro v w hw
      exact False.elim (by simpa using v.prop)
    · rintro n ⟨s, hs, rfl⟩
      let s0 : Finset (Fin 11) := s.map ⟨ULift.down, ULift.down_injective⟩
      have hcard : s.card = s0.card := (Finset.card_map _).symm
      rw [hcard]
      apply card_le_six_of_induce_isAcyclic s0
      let emb : (G91.induce (s0 : Set (Fin 11))) ↪g (G.induce (s : Set (ULift (Fin 11)))) :=
        { toFun := fun v => ⟨ULift.up v.val, by
            have hv := v.prop
            simp only [s0, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hv
            rcases hv with ⟨⟨x⟩, hx, rfl⟩
            exact hx⟩
          inj' := fun u v huv => Subtype.ext (congrArg (fun z : s => z.val.down) huv)
          map_rel_iff' := fun {u v} => Iff.rfl }
      exact hs.embedding emb
  -- 3. l G ≤ 2
  have hl : l G ≤ 2 := by
    unfold l averageIndepNeighbors
    have hcard : (Fintype.card (ULift (Fin 11)) : ℝ) = 11 := by simp
    rw [hcard, div_le_iff₀ (by norm_num : (0 : ℝ) < 11)]
    have hpt : ∀ w : ULift (Fin 11), indepNeighbors G w ≤ (lBound w.down : ℝ) := by
      intro w
      unfold indepNeighbors
      have hnat : indepNeighborsCard G w ≤ lBound w.down :=
        indepNeighborsCard_le_of_cliqueCover G w (lBound w.down) (fun u => lColor w.down u.down)
          (fun u hu => lColor_lt w.down u.down hu)
          (fun u v hu hv hne hcol =>
            lColor_valid w.down u.down v.down hu hv (fun h => hne (ULift.ext h)) hcol)
      exact_mod_cast hnat
    calc ∑ w ∈ Finset.univ, indepNeighbors G w
        ≤ ∑ w ∈ Finset.univ, (lBound w.down : ℝ) := Finset.sum_le_sum fun w _ => hpt w
      _ = ∑ w : Fin 11, (lBound w : ℝ) :=
          Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)
      _ = ((∑ w : Fin 11, lBound w : ℕ) : ℝ) := by push_cast; rfl
      _ = 22 := by rw [sum_lBound]; norm_num
      _ = 2 * 11 := by norm_num
  have hceil : (⌈l G⌉ : ℝ) ≤ 2 := by
    have hceil_int : ⌈l G⌉ ≤ (2 : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hl)
    exact_mod_cast hceil_int
  have hf_real : (G.largestInducedForestSize : ℝ) ≤ 6 := by exact_mod_cast hf
  have hf_nonneg : (0 : ℝ) ≤ (G.largestInducedForestSize : ℝ) := Nat.cast_nonneg _
  have hprod : (G.largestInducedForestSize : ℝ) * (⌈l G⌉ : ℝ) ≤ 12 := by
    calc (G.largestInducedForestSize : ℝ) * (⌈l G⌉ : ℝ)
        ≤ (G.largestInducedForestSize : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hceil hf_nonneg
      _ ≤ 6 * 2 := by linarith
      _ = 12 := by norm_num
  linarith


end WrittenOnTheWallII.GraphConjecture91
