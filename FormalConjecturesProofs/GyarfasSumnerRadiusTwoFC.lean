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

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The Gyárfás–Sumner conjecture for trees of radius two

Proof of the Kierstead–Penrice theorem (1994): every finite tree of radius at most `2`
specifies a `χ`-bounded class of graphs.

## Proof summary

1. **Reduction to regular radius-two trees (`RadTwoTree s`):** Every finite tree `T` with a
   root `c` satisfying `T.dist c w ≤ 2` for all `w` embeds as an induced subgraph into the
   complete regular radius-two tree `RadTwoTree s` (root with `s` children, each with `s` leaves)
   for `s = max |V(T)| 2`.
2. **Base case (`d = 2`, `K_{p,q}`-free + `RadTwoTree s`-free):** By induction on `p ≥ 1`,
   every graph excluding `RadTwoTree s` as an induced subgraph, excluding `K_{p,q}` as a
   subgraph, and having bounded clique number `ω(G) ≤ ω` has bounded degeneracy (hence bounded
   chromatic number). Using Ramsey's theorem, excluding a stable `(t, 2)`-core (induced `K_{t,t}`)
   forbids subgraph `K_{R(ω+1,t), R(ω+1,t)}`.
3. **Upward induction on complete multipartite cores (`d → d + 1`):** Following the template
   sequence hierarchy of Scott and Seymour (2024), assuming `χ`-boundedness for graphs with no
   stable `(t', d)`-core, we greedily extract a maximal sequence `(C_i, P_i)_{i ∈ I}` of stable
   `(w, d)`-templates until the remainder has no stable `(w, d)`-core. Each `P_i` has bounded
   chromatic number via common neighborhoods of `t`-subsets of parts of `C_i`. Iteratively
   refining the index set `I` using bounded out-degree digraph coloring (`2d + 1` colors) and
   `RadTwoTree s`-freeness through `1-nice` → `2-nice` → `3-nice` → `4-nice` → `5-nice` →
   `6-nice` → `7-nice` → `8-nice` sequences produces bounded cross-part degree, yielding a
   uniform coloring bound.
4. **Conclusion:** Setting `d = ω + 1` and `t = 1` (since a stable `(1, ω + 1)`-core is a
   clique `K_{ω+1}`) bounds `χ(G)` as a function of `ω(G)`.

*References:*
* H. A. Kierstead and S. G. Penrice (1994), "Radius two trees specify χ-bounded classes",
  *J. Graph Theory* 18, pp. 119–129.
* A. Scott and P. Seymour (2024), "Polynomial bounds for chromatic number. V. Excluding a tree
  of radius two and a complete multipartite graph", *J. Comb. Theory Ser. B* 164, pp. 473–491.
-/

@[expose] public section

open SimpleGraph

namespace GyarfasSumnerConjecture

/-- A class of graphs given by a forbidden induced subgraph `T` is **χ-bounded by `f`** if every
finite graph `G` with no induced copy of `T` satisfies `χ(G) ≤ f(ω(G))`. -/
def IsChiBoundedBy {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum

section Primitives

/-! ### Part 1: Ramsey numbers, degeneracy coloring, and digraph partitioning -/

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

private def ramseyNum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _, 0 => 1
  | p + 1, q + 1 => ramseyNum p (q + 1) + ramseyNum (p + 1) q

private lemma ramseyNum_pos (p q : ℕ) : 1 ≤ ramseyNum p q := by
  induction p generalizing q with
  | zero => simp [ramseyNum]
  | succ p ih =>
    cases q with
    | zero => simp [ramseyNum]
    | succ q =>
      simp only [ramseyNum]
      have h1 := ih (q + 1)
      omega

private lemma ramsey_clique_or_indep {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ p q (S : Finset V), ramseyNum p q ≤ S.card →
      (∃ K ⊆ S, K.card = p ∧ G.IsClique (K : Set V)) ∨
      (∃ I ⊆ S, I.card = q ∧ G.IsIndepSet (I : Set V))
  | 0, _, _, _ => Or.inl ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | _ + 1, 0, _, _ => Or.inr ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | p + 1, q + 1, S, hS => by
    have hpos : 0 < S.card := by
      have := ramseyNum_pos (p + 1) (q + 1)
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    let S' := S.erase v
    let A := S'.filter (G.Adj v)
    let B := S'.filter (fun u => ¬ G.Adj v u)
    have hAB : A.card + B.card = S'.card := card_filter_add_card_filter_not S' (G.Adj v)
    have hS' : S'.card + 1 = S.card := by
      rw [Finset.card_erase_of_mem hv]
      omega
    have hsum : ramseyNum p (q + 1) + ramseyNum (p + 1) q ≤ A.card + B.card + 1 := by
      simpa [ramseyNum, hAB, hS'] using hS
    by_cases hA : ramseyNum p (q + 1) ≤ A.card
    · rcases ramsey_clique_or_indep G p (q + 1) A hA with ⟨K, hKA, hKc, hKcl⟩ | ⟨I, hIA, hIc, hIin⟩
      · left
        have hvK : v ∉ K := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hKA h)).1).1 rfl
        refine ⟨insert v K, Finset.insert_subset hv (hKA.trans
          ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))),
          by rw [Finset.card_insert_of_notMem hvK, hKc], ?_⟩
        intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact (Finset.mem_filter.mp (hKA hb)).2
        · exact G.adj_symm (Finset.mem_filter.mp (hKA ha)).2
        · exact hKcl ha hb hab
      · right
        exact ⟨I, hIA.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hIc, hIin⟩
    · have hB : ramseyNum (p + 1) q ≤ B.card := by omega
      rcases ramsey_clique_or_indep G (p + 1) q B hB with ⟨K, hKB, hKc, hKcl⟩ | ⟨I, hIB, hIc, hIin⟩
      · left
        exact ⟨K, hKB.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hKc, hKcl⟩
      · right
        have hvI : v ∉ I := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hIB h)).1).1 rfl
        refine ⟨insert v I, Finset.insert_subset hv (hIB.trans
          ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))),
          by rw [Finset.card_insert_of_notMem hvI, hIc], ?_⟩
        intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact (Finset.mem_filter.mp (hIB hb)).2
        · exact fun hadj => (Finset.mem_filter.mp (hIB ha)).2 (G.adj_symm hadj)
        · exact hIin ha hb hab

private lemma exists_indep_of_cliqueNum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω q : ℕ}
    (hω : G.cliqueNum ≤ ω) {S : Finset V} (hS : ramseyNum (ω + 1) q ≤ S.card) :
    ∃ I ⊆ S, I.card = q ∧ G.IsIndepSet (I : Set V) := by
  rcases ramsey_clique_or_indep G (ω + 1) q S hS with ⟨K, _, hKc, hKcl⟩ | hI
  · exfalso
    have hle : K.card ≤ G.cliqueNum := hKcl.card_le_cliqueNum
    omega
  · exact hI

private lemma exists_indep_in_nbrhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω q : ℕ}
    (hω : G.cliqueNum ≤ ω) {v : V} {S : Finset V}
    (hSv : ∀ u ∈ S, G.Adj v u) (hS : ramseyNum ω q ≤ S.card) :
    ∃ I ⊆ S, I.card = q ∧ G.IsIndepSet (I : Set V) := by
  rcases ramsey_clique_or_indep G ω q S hS with ⟨K, hKS, hKc, hKcl⟩ | hI
  · exfalso
    have hvK : v ∉ K := fun h => G.loopless.irrefl v (hSv v (hKS h))
    have hcl : G.IsClique ((insert v K : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact hSv b (hKS hb)
      · exact G.adj_symm (hSv a (hKS ha))
      · exact hKcl ha hb hab
    have hle : (insert v K).card ≤ G.cliqueNum := hcl.card_le_cliqueNum
    rw [Finset.card_insert_of_notMem hvK, hKc] at hle
    omega
  · exact hI

private lemma colorable_induce_of_degeneracy {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (S : Finset V)
    (hdeg : ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card < D) :
    (G.induce (S : Set V)).Colorable D := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Coloring.mk (fun x => (Finset.notMem_empty x.1 x.2).elim) (fun {x} => (Finset.notMem_empty x.1 x.2).elim)⟩
    · obtain ⟨v, hvS, hvdeg⟩ := hdeg S (Finset.Subset.refl _) hne
      let S' := S.erase v
      have hcard : S'.card < n := by
        rw [← hn, Finset.card_erase_of_mem hvS]
        exact Nat.pred_lt (Finset.card_ne_zero.mpr hne)
      obtain ⟨c'⟩ := ih S'.card hcard S' (fun T hT hTne => hdeg T (hT.trans (Finset.erase_subset _ _)) hTne) rfl
      let nbrs := S'.filter (G.Adj v)
      have hnbrs_lt : nbrs.card < D := by
        have hsub : nbrs ⊆ S.filter (G.Adj v) := Finset.filter_subset_filter _ (Finset.erase_subset _ _)
        exact lt_of_le_of_lt (Finset.card_le_card hsub) hvdeg
      let used : Finset (Fin D) := nbrs.attach.image (fun x =>
        c' ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)
      have hused_lt : used.card < (Finset.univ : Finset (Fin D)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt (Finset.card_image_le.trans (by simp)) hnbrs_lt
      have hne_free : ((Finset.univ : Finset (Fin D)) \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin D)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨col, hcol⟩ := hne_free
      have hcol_not : col ∉ used := (Finset.mem_sdiff.mp hcol).2
      refine ⟨Coloring.mk (fun x =>
        if h : x.1 = v then col else c' ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩) ?_⟩
      intro a b hab
      have hadj : G.Adj a.1 b.1 := hab
      by_cases ha : a.1 = v
      · by_cases hb : b.1 = v
        · exact (G.loopless.irrefl a.1 (by have h := hadj; rw [hb, ← ha] at h; exact h)).elim
        · simp only [ha, ↓reduceDIte, hb]
          intro heq
          apply hcol_not
          refine Finset.mem_image.mpr ⟨⟨b.1, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hb, b.2⟩, ha ▸ hadj⟩⟩, Finset.mem_attach _ _, heq.symm⟩
      · by_cases hb : b.1 = v
        · simp only [ha, ↓reduceDIte, hb]
          intro heq
          apply hcol_not
          refine Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨ha, a.2⟩, G.adj_symm (hb ▸ hadj)⟩⟩, Finset.mem_attach _ _, heq⟩
        · simp only [ha, ↓reduceDIte, hb]
          exact c'.valid hadj

private lemma colorable_of_induce_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {D : ℕ}
    (h : (G.induce ((Finset.univ : Finset V) : Set V)).Colorable D) : G.Colorable D := by
  obtain ⟨c⟩ := h
  exact ⟨Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩) (fun hadj => c.valid hadj)⟩

private lemma colorable_induce_mono {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {S T : Finset V} {D : ℕ}
    (hST : S ⊆ T) (hT : (G.induce (T : Set V)).Colorable D) :
    (G.induce (S : Set V)).Colorable D := by
  obtain ⟨c⟩ := hT
  exact ⟨Coloring.mk (fun x => c ⟨x.1, hST x.2⟩) (fun hadj => c.valid hadj)⟩

private lemma colorable_induce_union {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {S₁ S₂ : Finset V} {D₁ D₂ : ℕ}
    (h₁ : (G.induce (S₁ : Set V)).Colorable D₁)
    (h₂ : (G.induce (S₂ : Set V)).Colorable D₂) :
    (G.induce ((S₁ ∪ S₂ : Finset V) : Set V)).Colorable (D₁ + D₂) := by
  obtain ⟨c₁⟩ := h₁
  obtain ⟨c₂⟩ := h₂
  refine ⟨Coloring.mk (fun x =>
    if h : x.1 ∈ S₁ then Fin.castAdd D₂ (c₁ ⟨x.1, h⟩)
    else Fin.natAdd D₁ (c₂ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left h⟩)) ?_⟩
  intro a b hab
  by_cases ha : a.1 ∈ S₁ <;> by_cases hb : b.1 ∈ S₁
  · simp only [ha, hb, ↓reduceDIte]
    intro heq
    exact c₁.valid (show (G.induce (S₁ : Set V)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ from hab)
      (Fin.castAdd_injective D₁ D₂ heq)
  · simp only [ha, hb, ↓reduceDIte]
    intro heq
    have hv := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have hlt := (c₁ ⟨a.1, ha⟩).2
    omega
  · simp only [ha, hb, ↓reduceDIte]
    intro heq
    have hv := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have hlt := (c₁ ⟨b.1, hb⟩).2
    omega
  · simp only [ha, hb, ↓reduceDIte]
    intro heq
    exact c₂.valid (show (G.induce (S₂ : Set V)).Adj ⟨a.1, (Finset.mem_union.mp a.2).resolve_left ha⟩
      ⟨b.1, (Finset.mem_union.mp b.2).resolve_left hb⟩ from hab)
      (Fin.natAdd_injective D₂ D₁ heq)

private lemma colorable_induce_biUnion {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) (I : Finset ι) (S : ι → Finset V) (D : ℕ)
    (h : ∀ i ∈ I, (G.induce ((S i) : Set V)).Colorable D) :
    (G.induce ((I.biUnion S : Finset V) : Set V)).Colorable (I.card * D) := by
  induction I using Finset.induction with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.card_empty, zero_mul]
    exact ⟨Coloring.mk (fun x => (Finset.notMem_empty x.1 x.2).elim) (fun {x} => (Finset.notMem_empty x.1 x.2).elim)⟩
  | @insert a I ha ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact colorable_induce_union G (h a (Finset.mem_insert_self a I))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma colorable_induce_biUnion_fin {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {k D : ℕ} (S : Fin k → Finset V)
    (h : ∀ i : Fin k, (G.induce ((S i) : Set V)).Colorable D) :
    (G.induce (((Finset.univ : Finset (Fin k)).biUnion S : Finset V) : Set V)).Colorable (k * D) := by
  simpa using colorable_induce_biUnion G (Finset.univ : Finset (Fin k)) S D (fun i _ => h i)

private lemma sum_deg_le_of_degeneracy {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (S : Finset V)
    (hdeg : ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card < D) :
    ∑ v ∈ S, (S.filter (G.Adj v)).card ≤ 2 * D * S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨v, hvS, hvdeg⟩ := hdeg S (Finset.Subset.refl _) hne
      let S' := S.erase v
      have hcard : S'.card < n := by
        rw [← hn, Finset.card_erase_of_mem hvS]
        exact Nat.pred_lt (Finset.card_ne_zero.mpr hne)
      have hih := ih S'.card hcard S' (fun T hT hTne =>
        hdeg T (hT.trans (Finset.erase_subset _ _)) hTne) rfl
      have hsum_split : ∑ u ∈ S, (S.filter (G.Adj u)).card =
          (S.filter (G.Adj v)).card + ∑ u ∈ S', (S.filter (G.Adj u)).card := by
        rw [← Finset.add_sum_erase S _ hvS]
      have hterm : ∀ u ∈ S', (S.filter (G.Adj u)).card =
          (S'.filter (G.Adj u)).card + if G.Adj v u then 1 else 0 := by
        intro u hu
        have hSu : S = insert v S' := (Finset.insert_erase hvS).symm
        conv_lhs => rw [hSu, Finset.filter_insert]
        by_cases hadj : G.Adj u v
        · have hadj' : G.Adj v u := G.adj_symm hadj
          simp only [hadj, hadj', ↓reduceIte]
          rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)]
        · have hadj' : ¬ G.Adj v u := fun h => hadj (G.adj_symm h)
          simp only [hadj, hadj', ↓reduceIte, add_zero]
      have hsum_S' : ∑ u ∈ S', (S.filter (G.Adj u)).card =
          (∑ u ∈ S', (S'.filter (G.Adj u)).card) + (S'.filter (G.Adj v)).card := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
      have hSv : (S'.filter (G.Adj v)).card = (S.filter (G.Adj v)).card := by
        congr 1
        ext u
        simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, huS⟩, hadj⟩; exact ⟨huS, hadj⟩
        · rintro ⟨huS, hadj⟩; exact ⟨⟨fun h => G.loopless.irrefl v (h ▸ hadj), huS⟩, hadj⟩
      have hS_card : S.card = S'.card + 1 := by
        rw [Finset.card_erase_of_mem hvS]
        have := Finset.card_pos.mpr hne
        omega
      rw [hsum_split, hsum_S', hSv, ← hn, hS_card, Nat.mul_succ]
      omega

private lemma digraph_partition {α : Type*} [DecidableEq α]
    (I : Finset α) (R : α → α → Prop) [DecidableRel R] {d : ℕ}
    (hout : ∀ i ∈ I, ((I.erase i).filter (R i)).card ≤ d) :
    ∃ c : α → Fin (2 * d + 1),
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i = c j → ¬ R i j ∧ ¬ R j i := by
  let H : SimpleGraph α := {
    Adj := fun x y => x ≠ y ∧ (R x y ∨ R y x)
    symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩
  }
  have : DecidableRel H.Adj := fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (R x y ∨ R y x)))
  have hcol : (H.induce (I : Set α)).Colorable (2 * d + 1) := by
    apply colorable_induce_of_degeneracy H I
    intro T hTI hTne
    by_contra hno
    push Not at hno
    have hlow : (2 * d + 1) * T.card ≤ ∑ x ∈ T, (T.filter (H.Adj x)).card := by
      calc (2 * d + 1) * T.card = ∑ _x ∈ T, (2 * d + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ T, (T.filter (H.Adj x)).card := Finset.sum_le_sum (fun x hx => hno x hx)
    have hle1 : ∀ x ∈ T, (T.filter (H.Adj x)).card ≤
        ((T.erase x).filter (R x)).card + ((T.erase x).filter (fun y => R y x)).card := by
      intro x _
      calc (T.filter (H.Adj x)).card
          ≤ (((T.erase x).filter (R x)) ∪ ((T.erase x).filter (fun y => R y x))).card := by
            apply Finset.card_le_card
            intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hyT, hxy, hR⟩
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            rcases hR with h1 | h2
            · exact Or.inl ⟨Finset.mem_erase.mpr ⟨hxy.symm, hyT⟩, h1⟩
            · exact Or.inr ⟨Finset.mem_erase.mpr ⟨hxy.symm, hyT⟩, h2⟩
        _ ≤ _ := Finset.card_union_le _ _
    have hsum1 : ∑ x ∈ T, ((T.erase x).filter (R x)).card ≤ d * T.card := by
      calc ∑ x ∈ T, ((T.erase x).filter (R x)).card
          ≤ ∑ x ∈ T, ((I.erase x).filter (R x)).card :=
            Finset.sum_le_sum (fun x _ => Finset.card_le_card
              (Finset.filter_subset_filter _ (Finset.erase_subset_erase x hTI)))
        _ ≤ ∑ _x ∈ T, d := Finset.sum_le_sum (fun x hx => hout x (hTI hx))
        _ = d * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ x ∈ T, ((T.erase x).filter (fun y => R y x)).card =
        ∑ y ∈ T, ((T.erase y).filter (R y)).card := by
      have h1 : ∀ x ∈ T, ((T.erase x).filter (fun y => R y x)).card =
          ∑ y ∈ T, if y ≠ x ∧ R y x then 1 else 0 := by
        intro x _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      have h2 : ∀ y ∈ T, ((T.erase y).filter (R y)).card =
          ∑ x ∈ T, if y ≠ x ∧ R y x then 1 else 0 := by
        intro y _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]; tauto
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
    have hupp : ∑ x ∈ T, (T.filter (H.Adj x)).card ≤ 2 * d * T.card := by
      calc ∑ x ∈ T, (T.filter (H.Adj x)).card
          ≤ ∑ x ∈ T, (((T.erase x).filter (R x)).card + ((T.erase x).filter (fun y => R y x)).card) :=
            Finset.sum_le_sum hle1
        _ = (∑ x ∈ T, ((T.erase x).filter (R x)).card) +
              (∑ x ∈ T, ((T.erase x).filter (fun y => R y x)).card) := Finset.sum_add_distrib
        _ ≤ d * T.card + d * T.card := by rw [hsum2]; exact Nat.add_le_add hsum1 hsum1
        _ = 2 * d * T.card := by ring
    have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
    nlinarith
  obtain ⟨col⟩ := hcol
  refine ⟨fun x => if h : x ∈ I then col ⟨x, h⟩ else ⟨0, Nat.succ_pos _⟩, ?_⟩
  intro i hi j hj hij hceq
  simp only [hi, hj, ↓reduceDIte] at hceq
  have hnotadj : ¬ H.Adj i j := fun hadj =>
    col.valid (show (H.induce (I : Set α)).Adj ⟨i, hi⟩ ⟨j, hj⟩ from hadj) hceq
  constructor
  · intro hR; exact hnotadj ⟨hij, Or.inl hR⟩
  · intro hR; exact hnotadj ⟨hij, Or.inr hR⟩

private lemma exists_fiber_ge {α : Type*} [DecidableEq α] {k m : ℕ}
    (hk : 1 ≤ k) (S : Finset α) (f : α → Fin k) (hS : k * m ≤ S.card) :
    ∃ c : Fin k, m ≤ (S.filter (fun x => f x = c)).card := by
  by_contra h
  push Not at h
  have hsum : S.card = ∑ c : Fin k, (S.filter (fun x => f x = c)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hlt : ∑ c : Fin k, (S.filter (fun x => f x = c)).card < ∑ _c : Fin k, m := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    · intro c _; exact h c
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  omega

private lemma colorable_induce_biUnion_of_bounded_cross_deg {V ι : Type*}
    [DecidableEq V] [DecidableEq ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset ι) (P : ι → Finset V) {C Δ : ℕ}
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i) (P j))
    (hcolP : ∀ i ∈ I, (G.induce ((P i) : Set V)).Colorable C)
    (hcross : ∀ i ∈ I, ∀ v ∈ P i, (((I.biUnion P) \ P i).filter (G.Adj v)).card < Δ) :
    (G.induce ((I.biUnion P : Finset V) : Set V)).Colorable (C * Δ) := by
  classical
  let U := I.biUnion P
  let colP (i : ι) (hi : i ∈ I) : (G.induce ((P i) : Set V)).Coloring (Fin C) :=
    Classical.choice (hcolP i hi)
  let layer (c : Fin C) : Finset V :=
    U.filter (fun v => ∃ (i : ι) (hi : i ∈ I) (hv : v ∈ P i), colP i hi ⟨v, hv⟩ = c)
  have hUsub : U ⊆ (Finset.univ : Finset (Fin C)).biUnion layer := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
    refine Finset.mem_biUnion.mpr ⟨colP i hi ⟨v, hvi⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨hv, i, hi, hvi, rfl⟩
  apply colorable_induce_mono G hUsub
  apply colorable_induce_biUnion_fin G layer
  intro c
  apply colorable_induce_of_degeneracy G (layer c)
  intro T hT hTne
  obtain ⟨v, hvT⟩ := hTne
  refine ⟨v, hvT, ?_⟩
  obtain ⟨hvU, i, hi, hvi, hcolv⟩ := Finset.mem_filter.mp (hT hvT)
  have hsub : T.filter (G.Adj v) ⊆ (U \ P i).filter (G.Adj v) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huT, hadj⟩
    obtain ⟨huU, j, hj, huj, hcolu⟩ := Finset.mem_filter.mp (hT huT)
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huU, ?_⟩, hadj⟩
    intro hui
    have hji : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj j hj i hi hne) huj hui
    subst hji
    exact (colP j hj).valid (show (G.induce ((P j) : Set V)).Adj ⟨v, hvi⟩ ⟨u, huj⟩ from hadj)
      (hcolv.trans hcolu.symm)
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (hcross i hi v hvi)

end Primitives

section RadiusTwoTree

/-! ### Part 2: Regular radius-two trees `RadTwoTree s` and induced reduction -/

/-- Vertices of the regular radius-two tree of branching factor `s`:
the root `inl ()`, `s` children `inr (inl i)`, and `s * s` leaves `inr (inr (i, j))`. -/
private abbrev RadTwoVert (s : ℕ) := Unit ⊕ Fin s ⊕ (Fin s × Fin s)

/-- The regular radius-two tree `T_{s, s}`: root adjacent to `s` children, each adjacent to `s`
private leaves. -/
private def RadTwoTree (s : ℕ) : SimpleGraph (RadTwoVert s) where
  Adj u v :=
    match u, v with
    | Sum.inl (), Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inl _), Sum.inl () => True
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (i', _)) => i = i'
    | Sum.inr (Sum.inr (i', _)), Sum.inr (Sum.inl i) => i = i'
    | _, _ => False
  symm := ⟨by
    intro u v h
    rcases u with ⟨⟩ | i | ⟨i, j⟩ <;> rcases v with ⟨⟩ | i' | ⟨i', j'⟩ <;> simp_all⟩
  loopless := ⟨by
    intro u
    rcases u with ⟨⟩ | i | ⟨i, j⟩ <;> simp⟩

private lemma radTwoTree_emb_of_witness {V : Type*} (G : SimpleGraph V) {s : ℕ}
    (x : V) (y : Fin s → V) (z : Fin s → Fin s → V)
    (hxy : ∀ i, G.Adj x (y i))
    (hxz : ∀ i j, ¬ G.Adj x (z i j))
    (hxz_ne : ∀ i j, x ≠ z i j)
    (hy_indep : ∀ i i', i ≠ i' → y i ≠ y i' ∧ ¬ G.Adj (y i) (y i'))
    (hyz_same : ∀ i j, G.Adj (y i) (z i j))
    (hyz_diff : ∀ i i' j, i ≠ i' → ¬ G.Adj (y i) (z i' j))
    (hz_same : ∀ i j j', j ≠ j' → z i j ≠ z i j' ∧ ¬ G.Adj (z i j) (z i j'))
    (hz_diff : ∀ i i' j j', i ≠ i' → z i j ≠ z i' j' ∧ ¬ G.Adj (z i j) (z i' j')) :
    SimpleGraph.IsIndContained (RadTwoTree s) G := by
  let f : RadTwoVert s → V
    | Sum.inl () => x
    | Sum.inr (Sum.inl i) => y i
    | Sum.inr (Sum.inr (i, j)) => z i j
  have hxy_ne : ∀ i, x ≠ y i := fun i h => G.loopless.irrefl x (h ▸ hxy i)
  have hyz_ne : ∀ i i' j, y i ≠ z i' j := fun i i' j h => hxz i' j (h ▸ hxy i)
  have hfinj : Function.Injective f := by
    intro u v h
    rcases u with ⟨⟩ | i | ⟨i, j⟩ <;> rcases v with ⟨⟩ | i' | ⟨i', j'⟩
    · rfl
    · exact (hxy_ne i' h).elim
    · exact (hxz_ne i' j' h).elim
    · exact (hxy_ne i h.symm).elim
    · by_contra hne
      exact (hy_indep i i' (fun heq => hne (congrArg _ (congrArg _ heq)))).1 h
    · exact (hyz_ne i i' j' h).elim
    · exact (hxz_ne i j h.symm).elim
    · exact (hyz_ne i' i j h.symm).elim
    · by_cases hi : i = i'
      · subst hi
        by_cases hj : j = j'
        · subst hj; rfl
        · exact ((hz_same i j j' hj).1 h).elim
      · exact ((hz_diff i i' j j' hi).1 h).elim
  refine ⟨⟨⟨f, hfinj⟩, ?_⟩⟩
  intro u v
  change G.Adj (f u) (f v) ↔ (RadTwoTree s).Adj u v
  rcases u with ⟨⟩ | i | ⟨i, j⟩ <;> rcases v with ⟨⟩ | i' | ⟨i', j'⟩
  · simp [f, RadTwoTree]
  · simp [f, RadTwoTree, hxy i']
  · simp [f, RadTwoTree, hxz i' j']
  · simp [f, RadTwoTree, G.adj_symm (hxy i)]
  · by_cases hi : i = i'
    · subst hi; simp [f, RadTwoTree]
    · simp [f, RadTwoTree, (hy_indep i i' hi).2]
  · by_cases hi : i = i'
    · subst hi; simp [f, RadTwoTree, hyz_same i j']
    · simp [f, RadTwoTree, hi, hyz_diff i i' j' hi]
  · simp only [f, RadTwoTree, iff_false]
    exact fun h => hxz i j (G.adj_symm h)
  · by_cases hi : i = i'
    · subst hi; simp [f, RadTwoTree, G.adj_symm (hyz_same i j)]
    · simp only [f, RadTwoTree, Ne.symm hi, iff_false]
      exact fun h => hyz_diff i' i j (Ne.symm hi) (G.adj_symm h)
  · by_cases hi : i = i'
    · subst hi
      by_cases hj : j = j'
      · subst hj; simp [f, RadTwoTree]
      · simp [f, RadTwoTree, (hz_same i j j' hj).2]
    · simp [f, RadTwoTree, (hz_diff i i' j j' hi).2]

private lemma tree_no_triangle {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {a b c : W} (hab : T.Adj a b) (hbc : T.Adj b c) (hca : T.Adj c a) : False := by
  have hac : a ≠ c := (T.ne_of_adj hca).symm
  have hbc_ne : b ≠ c := T.ne_of_adj hbc
  have hab_ne : a ≠ b := T.ne_of_adj hab
  let w : T.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have hcyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨by simp [w, Walk.edges, hab_ne, hab_ne.symm, hbc_ne, hac, hac.symm]⟩, by simp [w], ?_⟩
    simp [w, Walk.support, hab_ne.symm, hbc_ne, hac.symm]
  exact hT.isAcyclic w hcyc

private lemma tree_no_four_cycle {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {a b c d : W} (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c d) (hda : T.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hab_ne : a ≠ b := T.ne_of_adj hab
  have hbc_ne : b ≠ c := T.ne_of_adj hbc
  have hcd_ne : c ≠ d := T.ne_of_adj hcd
  have hda_ne : d ≠ a := T.ne_of_adj hda
  let w : T.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have hcyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨by simp [w, Walk.edges, hab_ne, hab_ne.symm, hbc_ne, hcd_ne, hda_ne, hda_ne.symm,
      hac, hac.symm, hbd]⟩, by simp [w], ?_⟩
    simp [w, Walk.support, hab_ne.symm, hbc_ne, hcd_ne, hda_ne, hac.symm, hbd]
  exact hT.isAcyclic w hcyc

private lemma tree_no_five_cycle {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {a b c d e : W}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c d) (hde : T.Adj d e) (hea : T.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  have hab_ne : a ≠ b := T.ne_of_adj hab
  have hbc_ne : b ≠ c := T.ne_of_adj hbc
  have hcd_ne : c ≠ d := T.ne_of_adj hcd
  have hde_ne : d ≠ e := T.ne_of_adj hde
  have hea_ne : e ≠ a := T.ne_of_adj hea
  let w : T.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hde (Walk.cons hea Walk.nil))))
  have hcyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨by simp [w, Walk.edges, hab_ne, hab_ne.symm, hbc_ne, hcd_ne, hde_ne, hea_ne,
      hea_ne.symm, hac, hac.symm, had, had.symm, hbd, hbe, hce]⟩, by simp [w], ?_⟩
    simp [w, Walk.support, hab_ne.symm, hbc_ne, hcd_ne, hde_ne, hea_ne,
      hac.symm, had.symm, hbd, hbe, hce]
  exact hT.isAcyclic w hcyc

private lemma tree_radius_two_embed {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (c : W) (hrad : ∀ w : W, T.dist c w ≤ 2) :
    Nonempty (T ↪g RadTwoTree (max (Fintype.card W) 2)) := by
  classical
  let s := max (Fintype.card W) 2
  have hle : Fintype.card W ≤ s := le_max_left _ _
  let idx : W → Fin s := fun w => Fin.castLE hle (Fintype.equivFin W w)
  have hidx_inj : Function.Injective idx :=
    (Fin.castLE_injective hle).comp (Fintype.equivFin W).injective
  have hparent_ex : ∀ w : W, w ≠ c → ¬ T.Adj c w → ∃ p : W, T.Adj c p ∧ T.Adj p w := by
    intro w hwc hncw
    have hreach : T.Reachable c w := hT.connected c w
    obtain ⟨p, hplen⟩ := hreach.exists_walk_length_eq_dist
    have hd_le : T.dist c w ≤ 2 := hrad w
    have hd_ne0 : T.dist c w ≠ 0 := fun h0 => hwc ((T.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right (not_not.mpr hreach)).symm
    have hd_ne1 : T.dist c w ≠ 1 := fun h1 => hncw (T.dist_eq_one_iff_adj.mp h1)
    have hd2 : p.length = 2 := by omega
    cases p with
    | nil => simp at hd2
    | @cons _ u _ hcu p1 =>
      cases p1 with
      | nil => simp at hd2
      | @cons _ z _ huz p2 =>
        cases p2 with
        | nil => exact ⟨u, hcu, huz⟩
        | cons _ _ => simp at hd2
  have hparent_uniq : ∀ {w p₁ p₂ : W}, w ≠ c → T.Adj c p₁ → T.Adj p₁ w →
      T.Adj c p₂ → T.Adj p₂ w → p₁ = p₂ := by
    intro w p₁ p₂ hwc h1 h1w h2 h2w
    by_contra hne
    exact tree_no_four_cycle hT h1 h1w (T.adj_symm h2w) (T.adj_symm h2) hwc.symm hne
  let parent (w : W) : W :=
    if h : w ≠ c ∧ ¬ T.Adj c w then Classical.choose (hparent_ex w h.1 h.2) else c
  have hparent_spec : ∀ w, w ≠ c → ¬ T.Adj c w → T.Adj c (parent w) ∧ T.Adj (parent w) w := by
    intro w h1 h2
    dsimp only [parent]
    split_ifs with h
    · exact Classical.choose_spec (hparent_ex w h.1 h.2)
    · exact (h ⟨h1, h2⟩).elim
  let emb : W → RadTwoVert s := fun w =>
    if w = c then Sum.inl ()
    else if T.Adj c w then Sum.inr (Sum.inl (idx w))
    else Sum.inr (Sum.inr (idx (parent w), idx w))
  have hemb_inj : Function.Injective emb := by
    intro u v h
    by_cases hu : u = c <;> by_cases hv : v = c
    · exact hu.trans hv.symm
    · simp only [emb, hu, hv, ↓reduceIte] at h
      split_ifs at h
    · simp only [emb, hu, hv, ↓reduceIte] at h
      split_ifs at h
    · simp only [emb, hu, hv, ↓reduceIte] at h
      by_cases hau : T.Adj c u <;> by_cases hav : T.Adj c v
      · simp only [hau, hav, ↓reduceIte] at h
        exact hidx_inj (Sum.inl.inj (Sum.inr.inj h))
      · simp only [hau, hav, ↓reduceIte] at h
        cases h
      · simp only [hau, hav, ↓reduceIte] at h
        cases h
      · simp only [hau, hav, ↓reduceIte] at h
        have hpair := Sum.inr.inj (Sum.inr.inj h)
        exact hidx_inj (Prod.mk.inj hpair).2
  refine ⟨⟨⟨emb, hemb_inj⟩, ?_⟩⟩
  intro u v
  change (RadTwoTree s).Adj (emb u) (emb v) ↔ T.Adj u v
  by_cases hu : u = c <;> by_cases hv : v = c
  · rw [hu, hv]; simp [emb, RadTwoTree]
  · rw [hu]
    simp only [emb, ↓reduceIte, hv]
    by_cases hcv : T.Adj c v
    · simp [hcv, RadTwoTree]
    · simp [hcv, RadTwoTree]
  · rw [hv]
    simp only [emb, ↓reduceIte, hu]
    by_cases hcu : T.Adj c u
    · simp [hcu, RadTwoTree, T.adj_symm hcu]
    · simp only [hcu, RadTwoTree, ↓reduceIte, false_iff]
      exact fun h => hcu (T.adj_symm h)
  · simp only [emb, hu, hv, ↓reduceIte]
    by_cases hcu : T.Adj c u <;> by_cases hcv : T.Adj c v
    · simp only [hcu, hcv, ↓reduceIte, RadTwoTree, false_iff]
      intro huv
      exact tree_no_triangle hT hcu huv (T.adj_symm hcv)
    · simp only [hcu, hcv, ↓reduceIte, RadTwoTree]
      obtain ⟨hcp, hpv⟩ := hparent_spec v hv hcv
      constructor
      · intro hidx_eq
        have heq : u = parent v := hidx_inj hidx_eq
        exact heq ▸ hpv
      · intro huv
        have heq : u = parent v := hparent_uniq hv hcu huv hcp hpv
        exact congrArg idx heq
    · simp only [hcu, hcv, ↓reduceIte, RadTwoTree]
      obtain ⟨hcp, hpu⟩ := hparent_spec u hu hcu
      constructor
      · intro hidx_eq
        have heq : v = parent u := hidx_inj hidx_eq
        exact heq ▸ T.adj_symm hpu
      · intro huv
        have heq : v = parent u := hparent_uniq hu hcv (T.adj_symm huv) hcp hpu
        exact congrArg idx heq
    · simp only [hcu, hcv, ↓reduceIte, RadTwoTree, false_iff]
      intro huv
      obtain ⟨hcpu, hpuu⟩ := hparent_spec u hu hcu
      obtain ⟨hcpv, hpvv⟩ := hparent_spec v hv hcv
      by_cases hp : parent u = parent v
      · exact tree_no_triangle hT hpuu huv (hp ▸ T.adj_symm hpvv)
      · have hne_upv : u ≠ parent v := fun h => hcu (h ▸ hcpv)
        have hne_vpu : v ≠ parent u := fun h => hcv (h ▸ hcpu)
        exact tree_no_five_cycle hT hcpu hpuu huv (T.adj_symm hpvv) (T.adj_symm hcpv)
          (Ne.symm hu) (Ne.symm hv) hne_vpu.symm hp hne_upv

end RadiusTwoTree

section BaseCaseKpq

/-! ### Part 3: Base case (`d = 2`) via `K_{p, q}`-free degeneracy -/

private def HasCompleteBipartite {V : Type*} (G : SimpleGraph V) (p q : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A.card = p ∧ B.card = q ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

private def yBound : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | 1, q, c => c * q
  | p + 2, q, c => c * yBound (p + 1) q (4 * c ^ 2)

private def hBound : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | 1, _, _ => 1
  | p + 2, q, c => max (2 * c) (4 * c ^ 2 * hBound (p + 1) q (4 * c ^ 2))

private lemma yBound_pos : ∀ p q c, 1 ≤ p → 1 ≤ q → 1 ≤ c → 1 ≤ yBound p q c
  | 0, _, _, hp, _, _ => by omega
  | 1, q, c, _, hq, hc => by simp only [yBound]; nlinarith
  | p + 2, q, c, _, hq, hc => by
    simp only [yBound]
    have hc' : 1 ≤ 4 * c ^ 2 := by nlinarith
    have ih := yBound_pos (p + 1) q (4 * c ^ 2) (by omega) hq hc'
    nlinarith

private lemma heavy_card_lt_of_no_Kpq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ p q c, 1 ≤ p → 1 ≤ q → 1 ≤ c →
      ∀ (X Y H : Finset V), Disjoint X Y → H ⊆ X →
        (∀ A ⊆ X, ∀ B ⊆ Y, A.card = p → B.card = q → ¬ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) →
        (∀ x ∈ H, Y.card ≤ c * (Y.filter (G.Adj x)).card) →
        yBound p q c ≤ Y.card →
        H.card < hBound p q c
  | 0, _, _, hp, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, q, c, _, hq, hc, X, Y, H, _, hHX, hnoK, hheavy, hY => by
    simp only [hBound]
    by_contra hge
    have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxH⟩ := hHne
    have hdeg : c * q ≤ c * (Y.filter (G.Adj x)).card :=
      le_trans (by simpa [yBound] using hY) (hheavy x hxH)
    have hqle : q ≤ (Y.filter (G.Adj x)).card := Nat.le_of_mul_le_mul_left hdeg (by omega)
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hqle
    refine hnoK {x} (Finset.singleton_subset_iff.mpr (hHX hxH))
      B (hBsub.trans (Finset.filter_subset _ _)) (Finset.card_singleton x) hBcard ?_
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha]
    exact (Finset.mem_filter.mp (hBsub hb)).2
  | p + 2, q, c, _, hq, hc, X, Y, H, hXY, hHX, hnoK, hheavy, hY => by
    by_contra hHge
    push Not at hHge
    have hH2c : 2 * c ≤ H.card := le_trans (le_max_left _ _) hHge
    have hHrec : 4 * c ^ 2 * hBound (p + 1) q (4 * c ^ 2) ≤ H.card :=
      le_trans (le_max_right _ _) hHge
    have hYpos : 0 < Y.card := by
      have := yBound_pos (p + 2) q c (by omega) hq hc
      omega
    have hHpos : 0 < H.card := by omega
    let d : V → ℕ := fun y => (H.filter (fun x => G.Adj x y)).card
    let E : ℕ := ∑ y ∈ Y, d y
    have hE_eq : E = ∑ x ∈ H, (Y.filter (G.Adj x)).card := by
      dsimp only [E]
      have h1 : ∀ y ∈ Y, d y = ∑ x ∈ H, if G.Adj x y then 1 else 0 := by
        intro y _; simp [d, Finset.sum_boole]
      have h2 : ∀ x ∈ H, (Y.filter (G.Adj x)).card = ∑ y ∈ Y, if G.Adj x y then 1 else 0 := by
        intro x _; simp [Finset.sum_boole]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
    have hcE : H.card * Y.card ≤ c * E := by
      rw [hE_eq, Finset.mul_sum]
      calc H.card * Y.card = ∑ _x ∈ H, Y.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ H, c * (Y.filter (G.Adj x)).card := Finset.sum_le_sum hheavy
    have hE2Y : 2 * Y.card ≤ E := by
      have h1 : c * (2 * Y.card) ≤ c * E := by
        calc c * (2 * Y.card) = (2 * c) * Y.card := by ring
          _ ≤ H.card * Y.card := Nat.mul_le_mul_right _ hH2c
          _ ≤ c * E := hcE
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have hCS_int : ((E : ℤ)) ^ 2 ≤ (Y.card : ℤ) * ∑ y ∈ Y, ((d y : ℤ)) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Y) (f := fun y => (d y : ℤ))
      simpa [E, Nat.cast_sum] using h
    have hCS : E ^ 2 ≤ Y.card * ∑ y ∈ Y, (d y) ^ 2 := by exact_mod_cast hCS_int
    have hpair_sum : ∑ x₀ ∈ H, ∑ x ∈ H.erase x₀,
        ((Y.filter (G.Adj x₀)).filter (G.Adj x)).card =
        ∑ y ∈ Y, d y * (d y - 1) := by
      have hL : ∀ x₀ ∈ H, ∑ x ∈ H.erase x₀, ((Y.filter (G.Adj x₀)).filter (G.Adj x)).card =
          ∑ y ∈ Y, if G.Adj x₀ y then ((H.erase x₀).filter (fun x => G.Adj x y)).card else 0 := by
        intro x₀ _
        have hinner : ∀ x ∈ H.erase x₀, ((Y.filter (G.Adj x₀)).filter (G.Adj x)).card =
            ∑ y ∈ Y, if G.Adj x₀ y ∧ G.Adj x y then 1 else 0 := by
          intro x _
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext y; simp [Finset.mem_filter, and_assoc]
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        by_cases h0 : G.Adj x₀ y
        · simp [h0, Finset.sum_boole]
        · simp [h0]
      rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      have hterm : ∀ x₀ ∈ H, (if G.Adj x₀ y then ((H.erase x₀).filter (fun x => G.Adj x y)).card else 0) =
          if G.Adj x₀ y then d y - 1 else 0 := by
        intro x₀ hx₀
        by_cases h0 : G.Adj x₀ y
        · simp only [h0, ↓reduceIte]
          have hmem : x₀ ∈ H.filter (fun x => G.Adj x y) := Finset.mem_filter.mpr ⟨hx₀, h0⟩
          have heq : (H.erase x₀).filter (fun x => G.Adj x y) = (H.filter (fun x => G.Adj x y)).erase x₀ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hmem]
        · simp [h0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul]
    have hsq_sub : ∀ y ∈ Y, d y * (d y - 1) + d y = (d y) ^ 2 := by
      intro y _
      cases hdy : d y with
      | zero => simp
      | succ k => simp; ring
    have hsum_sq : (∑ y ∈ Y, d y * (d y - 1)) + E = ∑ y ∈ Y, (d y) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsq_sub
    have hpair_lb : H.card ^ 2 * Y.card ≤
        2 * c ^ 2 * ∑ x₀ ∈ H, ∑ x ∈ H.erase x₀, ((Y.filter (G.Adj x₀)).filter (G.Adj x)).card := by
      have h1 : E ^ 2 ≤ 2 * Y.card * ∑ y ∈ Y, d y * (d y - 1) := by
        have h2 : 2 * Y.card * E ≤ E ^ 2 := by
          calc 2 * Y.card * E ≤ E * E := Nat.mul_le_mul_right E hE2Y
            _ = E ^ 2 := (sq E).symm
        have h3 : 2 * Y.card * (∑ y ∈ Y, d y * (d y - 1)) + 2 * Y.card * E =
            2 * (Y.card * ∑ y ∈ Y, (d y) ^ 2) := by
          rw [← Nat.mul_add, hsum_sq]; ring
        omega
      have hcE2 : H.card ^ 2 * Y.card ^ 2 ≤ c ^ 2 * E ^ 2 := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left hcE 2
      have h2 : H.card ^ 2 * Y.card * Y.card ≤ (2 * c ^ 2 * ∑ y ∈ Y, d y * (d y - 1)) * Y.card := by
        calc H.card ^ 2 * Y.card * Y.card = H.card ^ 2 * Y.card ^ 2 := by ring
          _ ≤ c ^ 2 * E ^ 2 := hcE2
          _ ≤ c ^ 2 * (2 * Y.card * ∑ y ∈ Y, d y * (d y - 1)) := Nat.mul_le_mul_left _ h1
          _ = (2 * c ^ 2 * ∑ y ∈ Y, d y * (d y - 1)) * Y.card := by ring
      rw [hpair_sum]
      exact Nat.le_of_mul_le_mul_right h2 hYpos
    have hex_x0 : ∃ x₀ ∈ H,
        H.card * Y.card ≤ 2 * c ^ 2 * ∑ x ∈ H.erase x₀, ((Y.filter (G.Adj x₀)).filter (G.Adj x)).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ x₀ ∈ H, (2 * c ^ 2 * ∑ x ∈ H.erase x₀, ((Y.filter (G.Adj x₀)).filter (G.Adj x)).card) <
          ∑ _x₀ ∈ H, (H.card * Y.card) :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hHpos) hall
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
      have hsq : H.card * (H.card * Y.card) = H.card ^ 2 * Y.card := by ring
      rw [hsq] at hlt
      omega
    obtain ⟨x₀, hx₀H, hx₀⟩ := hex_x0
    let Y' := Y.filter (G.Adj x₀)
    have hY'le : Y'.card ≤ Y.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hY'ge : yBound (p + 1) q (4 * c ^ 2) ≤ Y'.card := by
      have h1 : c * yBound (p + 1) q (4 * c ^ 2) ≤ c * Y'.card :=
        le_trans (by simpa [yBound] using hY) (hheavy x₀ hx₀H)
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have h4c2_pos : 1 ≤ 4 * c ^ 2 := by
      have : 1 ≤ c ^ 2 := by nlinarith
      omega
    have hY'pos : 0 < Y'.card := by
      have := yBound_pos (p + 1) q (4 * c ^ 2) (by omega) hq h4c2_pos
      omega
    let H' := (H.erase x₀).filter (fun x => Y'.card ≤ 4 * c ^ 2 * (Y'.filter (G.Adj x)).card)
    have hH'ge : hBound (p + 1) q (4 * c ^ 2) ≤ H'.card := by
      have hsplit : ∑ x ∈ H.erase x₀, (Y'.filter (G.Adj x)).card =
          (∑ x ∈ H', (Y'.filter (G.Adj x)).card) +
          (∑ x ∈ (H.erase x₀) \ H', (Y'.filter (G.Adj x)).card) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      have hpart1 : ∑ x ∈ H', (Y'.filter (G.Adj x)).card ≤ H'.card * Y'.card := by
        calc ∑ x ∈ H', (Y'.filter (G.Adj x)).card
            ≤ ∑ _x ∈ H', Y'.card := Finset.sum_le_sum (fun x _ => Finset.card_le_card (Finset.filter_subset _ _))
          _ = H'.card * Y'.card := by rw [Finset.sum_const, smul_eq_mul]
      have hpart2 : 4 * c ^ 2 * ∑ x ∈ (H.erase x₀) \ H', (Y'.filter (G.Adj x)).card ≤ H.card * Y'.card := by
        rw [Finset.mul_sum]
        calc ∑ x ∈ (H.erase x₀) \ H', 4 * c ^ 2 * (Y'.filter (G.Adj x)).card
            ≤ ∑ _x ∈ (H.erase x₀) \ H', Y'.card := by
              apply Finset.sum_le_sum
              intro x hx
              have hxmem := (Finset.mem_sdiff.mp hx).1
              have hxnot := (Finset.mem_sdiff.mp hx).2
              simp only [H', Finset.mem_filter, hxmem, true_and, not_le] at hxnot
              exact le_of_lt hxnot
          _ = ((H.erase x₀) \ H').card * Y'.card := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ H.card * Y'.card := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.sdiff_subset.trans (Finset.erase_subset _ _)))
      have h2sum : 2 * (H.card * Y'.card) ≤ 4 * c ^ 2 * ∑ x ∈ H.erase x₀, (Y'.filter (G.Adj x)).card := by
        calc 2 * (H.card * Y'.card) ≤ 2 * (H.card * Y.card) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left H.card hY'le)
          _ ≤ 2 * (2 * c ^ 2 * ∑ x ∈ H.erase x₀, (Y'.filter (G.Adj x)).card) :=
              Nat.mul_le_mul_left 2 hx₀
          _ = 4 * c ^ 2 * ∑ x ∈ H.erase x₀, (Y'.filter (G.Adj x)).card := by ring
      have hstep : 2 * (H.card * Y'.card) ≤ (4 * c ^ 2 * H'.card) * Y'.card + H.card * Y'.card := by
        rw [hsplit, Nat.mul_add] at h2sum
        have h1 : 4 * c ^ 2 * ∑ x ∈ H', (Y'.filter (G.Adj x)).card ≤ (4 * c ^ 2 * H'.card) * Y'.card := by
          rw [mul_assoc (4 * c ^ 2)]; exact Nat.mul_le_mul_left (4 * c ^ 2) hpart1
        omega
      have h4c2H'_mul : H.card * Y'.card ≤ (4 * c ^ 2 * H'.card) * Y'.card := by omega
      have h4c2H' : H.card ≤ 4 * c ^ 2 * H'.card := Nat.le_of_mul_le_mul_right h4c2H'_mul hY'pos
      exact Nat.le_of_mul_le_mul_left (le_trans hHrec h4c2H') h4c2_pos
    have hnoK' : ∀ A ⊆ X.erase x₀, ∀ B ⊆ Y', A.card = p + 1 → B.card = q →
        ¬ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
      intro A hAX B hBY hAc hBc hadj
      have hx₀A : x₀ ∉ A := fun h => (Finset.mem_erase.mp (hAX h)).1 rfl
      refine hnoK (insert x₀ A) (Finset.insert_subset (hHX hx₀H) (hAX.trans (Finset.erase_subset _ _)))
        B (hBY.trans (Finset.filter_subset _ _)) (by rw [Finset.card_insert_of_notMem hx₀A, hAc]) hBc ?_
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | haA
      · exact (Finset.mem_filter.mp (hBY hb)).2
      · exact hadj a haA b hb
    have hlt := heavy_card_lt_of_no_Kpq G (p + 1) q (4 * c ^ 2) (by omega) hq (by nlinarith)
      (X.erase x₀) Y' H'
      (hXY.mono (Finset.erase_subset _ _) (Finset.filter_subset _ _))
      ((Finset.filter_subset _ _).trans (Finset.erase_subset_erase x₀ hHX))
      hnoK' (fun x hx => (Finset.mem_filter.mp hx).2) hY'ge
    omega

private lemma radTwoTree_of_clean_sets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s ω p q d_req : ℕ}
    (hs : 2 ≤ s) (hq : 1 ≤ q)
    (hωG : G.cliqueNum ≤ ω)
    (hnoK : ¬ HasCompleteBipartite G (p + 1) q)
    (hd1 : 2 * yBound (p + 1) q (4 * s ^ 2) ≤ d_req)
    (hd2 : 4 * (ramseyNum ω s + s * hBound (p + 1) q (4 * s ^ 2)) ≤ d_req)
    (x : V) (y : Fin s → V) (A' : Fin s → Finset V)
    (hxy : ∀ i, G.Adj x (y i))
    (hy_indep : ∀ i i', i ≠ i' → y i ≠ y i' ∧ ¬ G.Adj (y i) (y i'))
    (hA'_nx : ∀ i, ∀ z ∈ A' i, ¬ G.Adj x z ∧ x ≠ z)
    (hA'_adj : ∀ i, ∀ z ∈ A' i, G.Adj (y i) z)
    (hA'_nonadj : ∀ i j, j ≠ i → ∀ z ∈ A' i, ¬ G.Adj (y j) z)
    (hA'_disj : ∀ i j, i ≠ j → Disjoint (A' i) (A' j))
    (hA'_card : ∀ i, 3 * d_req ≤ 4 * (A' i).card) :
    SimpleGraph.IsIndContained (RadTwoTree s) G := by
  let c₂ := 4 * s ^ 2
  let h₂ := hBound (p + 1) q c₂
  have hc₂_pos : 1 ≤ c₂ := by dsimp only [c₂]; nlinarith
  let Bad (i j : Fin s) : Finset V :=
    (A' i).filter (fun z => (A' j).card ≤ c₂ * ((A' j).filter (G.Adj z)).card)
  have hBad_lt : ∀ i j : Fin s, i ≠ j → (Bad i j).card < h₂ := by
    intro i j hij
    apply heavy_card_lt_of_no_Kpq G (p + 1) q c₂ (by omega) hq hc₂_pos
      (A' i) (A' j) (Bad i j) (hA'_disj i j hij) (Finset.filter_subset _ _)
    · intro A hA B hB hAc hBc hadj
      exact hnoK ⟨A, B, (hA'_disj i j hij).mono hA hB, hAc, hBc, hadj⟩
    · intro z hz; exact (Finset.mem_filter.mp hz).2
    · have h2 := hA'_card j
      dsimp only [c₂]
      omega
  have hpick_Z : ∀ k, ∀ hk : k ≤ s, ∃ Z : Fin k → Finset V,
      (∀ i : Fin k, Z i ⊆ A' (Fin.castLE hk i) ∧ (Z i).card = s ∧ G.IsIndepSet (Z i : Set V)) ∧
      (∀ i : Fin k, ∀ j : Fin s, (i : ℕ) < (j : ℕ) → ∀ z ∈ Z i, z ∉ Bad (Fin.castLE hk i) j) ∧
      (∀ i i' : Fin k, i ≠ i' → ∀ z ∈ Z i, ∀ z' ∈ Z i', ¬ G.Adj z z') := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨Z, hZsub, hZnb, hZanti⟩ := ih (by omega)
      let ik : Fin s := ⟨k, hk⟩
      let badOut := ((Finset.univ : Finset (Fin s)).filter (fun j : Fin s => k < (j : ℕ))).biUnion (fun j => Bad ik j)
      let badIn := (Finset.univ : Finset (Fin k)).biUnion (fun i =>
        (Z i).biUnion (fun z => (A' ik).filter (G.Adj z)))
      let Avail := (A' ik) \ (badOut ∪ badIn)
      have hbadOut_le : badOut.card ≤ s * h₂ := by
        calc badOut.card ≤ ∑ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j : Fin s => k < (j : ℕ)), (Bad ik j).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin s)).filter (fun j : Fin s => k < (j : ℕ)), h₂ := by
              apply Finset.sum_le_sum
              intro j hj
              have hkj : ik ≠ j := fun h => by
                have := (Finset.mem_filter.mp hj).2
                rw [← h] at this; exact Nat.lt_irrefl _ this
              exact le_of_lt (hBad_lt ik j hkj)
          _ ≤ s * h₂ := by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ (by
                calc ((Finset.univ : Finset (Fin s)).filter (fun j : Fin s => k < (j : ℕ))).card ≤ (Finset.univ : Finset (Fin s)).card :=
                      Finset.card_le_card (Finset.filter_subset _ _)
                  _ = s := by simp)
      have hbadIn_le : 4 * badIn.card ≤ (A' ik).card := by
        have h1 : c₂ * badIn.card ≤ k * s * (A' ik).card := by
          have hbi : badIn.card ≤ ∑ i : Fin k, ∑ z ∈ Z i, ((A' ik).filter (G.Adj z)).card := by
            calc badIn.card ≤ ∑ i : Fin k, ((Z i).biUnion (fun z => (A' ik).filter (G.Adj z))).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ i : Fin k, ∑ z ∈ Z i, ((A' ik).filter (G.Adj z)).card :=
                  Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le)
          calc c₂ * badIn.card ≤ c₂ * ∑ i : Fin k, ∑ z ∈ Z i, ((A' ik).filter (G.Adj z)).card :=
                Nat.mul_le_mul_left _ hbi
            _ = ∑ i : Fin k, ∑ z ∈ Z i, c₂ * ((A' ik).filter (G.Adj z)).card := by
                simp_rw [Finset.mul_sum]
            _ ≤ ∑ i : Fin k, ∑ _z ∈ Z i, (A' ik).card := by
                apply Finset.sum_le_sum
                intro i _
                apply Finset.sum_le_sum
                intro z hz
                have hnb := hZnb i ik i.2 z hz
                have hzA : z ∈ A' (Fin.castLE (by omega) i) := (hZsub i).1 hz
                simp only [Bad, Finset.mem_filter, hzA, true_and, not_le] at hnb
                exact le_of_lt hnb
            _ = k * s * (A' ik).card := by
                simp_rw [Finset.sum_const, smul_eq_mul]
                have hZcards : ∀ i : Fin k, (Z i).card = s := fun i => (hZsub i).2.1
                simp_rw [hZcards, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
        have hks : k * s ≤ s ^ 2 := by
          calc k * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
            _ = s ^ 2 := (sq s).symm
        have hmul : s ^ 2 * (4 * badIn.card) ≤ s ^ 2 * (A' ik).card := by
          calc s ^ 2 * (4 * badIn.card) = c₂ * badIn.card := by dsimp [c₂]; ring
            _ ≤ k * s * (A' ik).card := h1
            _ ≤ s ^ 2 * (A' ik).card := Nat.mul_le_mul_right _ hks
        have hs2_pos : 0 < s ^ 2 := by nlinarith
        exact Nat.le_of_mul_le_mul_left hmul hs2_pos
      have hAvail_ge : ramseyNum ω s ≤ Avail.card := by
        have hsdiff : (A' ik).card ≤ Avail.card + (badOut ∪ badIn).card := by
          have := Finset.card_sdiff_add_card_inter (A' ik) (badOut ∪ badIn)
          have hinter : (A' ik ∩ (badOut ∪ badIn)).card ≤ (badOut ∪ badIn).card :=
            Finset.card_le_card Finset.inter_subset_right
          dsimp only [Avail]
          omega
        have hunion : (badOut ∪ badIn).card ≤ badOut.card + badIn.card := Finset.card_union_le _ _
        have hAik := hA'_card ik
        dsimp only [h₂, c₂] at hbadOut_le
        omega
      obtain ⟨Zk, hZk_sub, hZk_card, hZk_indep⟩ := exists_indep_in_nbrhd G hωG
        (v := y ik) (S := Avail)
        (fun z hz => hA'_adj ik z (Finset.sdiff_subset hz)) hAvail_ge
      refine ⟨Fin.snoc Z Zk, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · have hik : Fin.castLE hk (Fin.last k) = ik := Fin.ext rfl
          rw [hik]
          simpa using And.intro (hZk_sub.trans Finset.sdiff_subset) (And.intro hZk_card hZk_indep)
        · simpa using hZsub i0
      · intro i
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · intro j hij z hz
          simp only [Fin.snoc_last] at hz
          have hnot : z ∉ badOut ∪ badIn := (Finset.mem_sdiff.mp (hZk_sub hz)).2
          intro hbad
          apply hnot
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hbad⟩)
        · intro j hij z hz
          simp only [Fin.snoc_castSucc] at hz
          exact hZnb i0 j hij z hz
      · intro i i'
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · refine Fin.lastCases (fun h => (h rfl).elim) (fun j0 _ z hz z' hz' => ?_) i'
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hz hz'
          have hnot : z ∉ badOut ∪ badIn := (Finset.mem_sdiff.mp (hZk_sub hz)).2
          intro hadj
          apply hnot
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j0, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨z', hz', Finset.mem_filter.mpr ⟨Finset.sdiff_subset (hZk_sub hz), G.adj_symm hadj⟩⟩⟩)
        · refine Fin.lastCases ?_ (fun j0 hii' z hz z' hz' => ?_) i'
          · intro _ z hz z' hz'
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hz hz'
            have hnot : z' ∉ badOut ∪ badIn := (Finset.mem_sdiff.mp (hZk_sub hz')).2
            intro hadj
            apply hnot
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _,
              Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.sdiff_subset (hZk_sub hz'), hadj⟩⟩⟩)
          · simp only [Fin.snoc_castSucc] at hz hz'
            exact hZanti i0 j0 (fun h => hii' (congrArg Fin.castSucc h)) z hz z' hz'
  obtain ⟨Z, hZsub, _, hZanti⟩ := hpick_Z s (le_refl s)
  let zfun (i : Fin s) (j : Fin s) : V :=
    (Z i).equivFinOfCardEq (hZsub i).2.1 |>.symm j |>.1
  have hz_mem : ∀ i j, zfun i j ∈ Z i := fun i j => ((Z i).equivFinOfCardEq (hZsub i).2.1 |>.symm j).2
  have hz_inj_j : ∀ i j j', j ≠ j' → zfun i j ≠ zfun i j' := fun i j j' hjj' heq =>
    hjj' (((Z i).equivFinOfCardEq (hZsub i).2.1).symm.injective (Subtype.ext heq))
  apply radTwoTree_emb_of_witness G x y zfun
  · exact hxy
  · intro i j; exact (hA'_nx i _ ((hZsub i).1 (hz_mem i j))).1
  · intro i j; exact (hA'_nx i _ ((hZsub i).1 (hz_mem i j))).2
  · exact hy_indep
  · intro i j; exact hA'_adj i _ ((hZsub i).1 (hz_mem i j))
  · intro i i' j hii'; exact hA'_nonadj i' i hii' _ ((hZsub i').1 (hz_mem i' j))
  · intro i j j' hjj'
    have hne := hz_inj_j i j j' hjj'
    exact ⟨hne, (hZsub i).2.2 (hz_mem i j) (hz_mem i j') hne⟩
  · intro i i' j j' hii'
    have hne : zfun i j ≠ zfun i' j' := fun heq =>
      Finset.disjoint_left.mp (hA'_disj i i' hii') ((hZsub i).1 (hz_mem i j))
        (heq ▸ (hZsub i').1 (hz_mem i' j'))
    exact ⟨hne, hZanti i i' hii' _ (hz_mem i j) _ (hz_mem i' j')⟩

private lemma degeneracy_of_no_Kpq (s ω q : ℕ) (hs : 2 ≤ s) (_hω : 1 ≤ ω) (hq : 1 ≤ q) :
    ∀ p : ℕ, 1 ≤ p → ∃ D : ℕ, 1 ≤ D ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        ¬ SimpleGraph.IsIndContained (RadTwoTree s) G →
        G.cliqueNum ≤ ω →
        ¬ HasCompleteBipartite G p q →
        ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card < D := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base =>
    refine ⟨q, hq, ?_⟩
    intro V _ _ G _ _ _ hnoK S hSne
    obtain ⟨v, hvS⟩ := hSne
    refine ⟨v, hvS, ?_⟩
    by_contra hge
    push Not at hge
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
    have hvB : v ∉ B := fun h => G.loopless.irrefl v (Finset.mem_filter.mp (hBsub h)).2
    refine hnoK ⟨{v}, B, Finset.disjoint_singleton_left.mpr hvB, Finset.card_singleton v, hBcard, ?_⟩
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha]
    exact (Finset.mem_filter.mp (hBsub hb)).2
  | succ p hp ih =>
    obtain ⟨Dp, hDp_pos, hDp⟩ := ih
    let c₁ := 64 * s ^ 2
    let c₂ := 4 * s ^ 2
    let h₁ := hBound p q c₁
    let h₂ := hBound (p + 1) q c₂
    let d_req := max (2 * yBound (p + 1) q c₂) (max 1 (4 * (ramseyNum ω s + s * h₂)))
    let m_req := max (yBound p q c₁) (4 * s)
    let D := max (2 * Dp * m_req) (1 + 4 * Dp + h₁ + d_req)
    refine ⟨D, by omega, ?_⟩
    intro V _ _ G _ hnoT hωG hnoK S hSne
    by_contra hmindeg
    push Not at hmindeg
    obtain ⟨x, hxS⟩ := hSne
    let N := S.filter (G.Adj x)
    let M := (S.erase x) \ N
    have hNcard : D ≤ N.card := hmindeg x hxS
    have hxN : x ∉ N := fun h => G.loopless.irrefl x (Finset.mem_filter.mp h).2
    have hMN_disj : Disjoint M N := Finset.disjoint_sdiff.symm
    have hN_deg : ∀ T ⊆ N, T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card < Dp := by
      intro T hTN hTne
      have hnoK_N : ¬ HasCompleteBipartite (G.induce (N : Set V)) p q := by
        rintro ⟨A, B, hdisj, hAc, hBc, hadj⟩
        let A' : Finset V := A.map ⟨Subtype.val, Subtype.val_injective⟩
        let B' : Finset V := B.map ⟨Subtype.val, Subtype.val_injective⟩
        have hxA' : x ∉ A' := fun h => by
          obtain ⟨a, _, ha_eq⟩ := Finset.mem_map.mp h
          exact hxN (ha_eq ▸ a.2)
        have hxB' : x ∉ B' := fun h => by
          obtain ⟨b, _, hb_eq⟩ := Finset.mem_map.mp h
          exact hxN (hb_eq ▸ b.2)
        have hAB' : Disjoint A' B' := by
          rw [Finset.disjoint_left]
          intro u huA huB
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp huA
          obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp huB
          exact Finset.disjoint_left.mp hdisj ha (Subtype.ext hab ▸ hb)
        refine hnoK ⟨insert x A', B', Finset.disjoint_insert_left.mpr ⟨hxB', hAB'⟩,
          by rw [Finset.card_insert_of_notMem hxA', Finset.card_map, hAc],
          by rw [Finset.card_map, hBc], ?_⟩
        intro a ha b hb
        obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp hb
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact (Finset.mem_filter.mp b0.2).2
        · obtain ⟨a0, ha0, rfl⟩ := Finset.mem_map.mp ha'
          exact hadj a0 ha0 b0 hb0
      have hnoT_N : ¬ SimpleGraph.IsIndContained (RadTwoTree s) (G.induce (N : Set V)) := by
        rintro ⟨e⟩
        exact hnoT ⟨(Embedding.induce (N : Set V)).comp e⟩
      have hω_N : (G.induce (N : Set V)).cliqueNum ≤ ω :=
        (cliqueNum_induce_le _).trans hωG
      let T' : Finset {v : V // v ∈ (N : Set V)} := T.attach.map
        ⟨fun a => ⟨a.1, hTN a.2⟩, fun a b h => Subtype.ext (by
          have hv : (⟨a.1, hTN a.2⟩ : {v : V // v ∈ (N : Set V)}).1 =
              (⟨b.1, hTN b.2⟩ : {v : V // v ∈ (N : Set V)}).1 := congrArg Subtype.val h
          exact hv)⟩
      have hT'ne : T'.Nonempty := by
        obtain ⟨v, hv⟩ := hTne
        exact ⟨⟨v, hTN hv⟩, Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩⟩
      obtain ⟨v, hvT', hvlt⟩ := hDp (G.induce (N : Set V)) hnoT_N hω_N hnoK_N T' hT'ne
      obtain ⟨⟨v0, hv0T⟩, _, rfl⟩ := Finset.mem_map.mp hvT'
      refine ⟨v0, hv0T, ?_⟩
      have hcard_eq : (T.filter (G.Adj v0)).card = (T'.filter ((G.induce (N : Set V)).Adj ⟨v0, hTN hv0T⟩)).card := by
        symm
        apply Finset.card_bij (fun a _ => a.1)
        · intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haT', hadj⟩
          obtain ⟨⟨u, huT⟩, _, rfl⟩ := Finset.mem_map.mp haT'
          exact Finset.mem_filter.mpr ⟨huT, hadj⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huT, hadj⟩
          exact ⟨⟨u, hTN huT⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_map.mpr ⟨⟨u, huT⟩, Finset.mem_attach _ _, rfl⟩, hadj⟩, rfl⟩
      rw [hcard_eq]
      exact hvlt
    have hsumN : ∑ y ∈ N, (N.filter (G.Adj y)).card ≤ 2 * Dp * N.card :=
      sum_deg_le_of_degeneracy G N hN_deg
    have hcolN : (G.induce (N : Set V)).Colorable Dp :=
      colorable_induce_of_degeneracy G N hN_deg
    let N_low := N.filter (fun y => (N.filter (G.Adj y)).card < 4 * Dp + 1)
    have hN_low_card : N.card ≤ 2 * N_low.card := by
      have hhi : (4 * Dp + 1) * (N \ N_low).card ≤ 2 * Dp * N.card := by
        calc (4 * Dp + 1) * (N \ N_low).card
            = ∑ _y ∈ N \ N_low, (4 * Dp + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ y ∈ N \ N_low, (N.filter (G.Adj y)).card := by
              apply Finset.sum_le_sum
              intro y hy
              have hyN := (Finset.mem_sdiff.mp hy).1
              have hynot := (Finset.mem_sdiff.mp hy).2
              simp only [N_low, Finset.mem_filter, hyN, true_and, not_lt] at hynot
              exact hynot
          _ ≤ ∑ y ∈ N, (N.filter (G.Adj y)).card := Finset.sum_le_sum_of_subset Finset.sdiff_subset
          _ ≤ 2 * Dp * N.card := hsumN
      have hsdiff : (N \ N_low).card + N_low.card = N.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      nlinarith
    obtain ⟨colN⟩ := hcolN
    let colFun : V → Fin Dp := fun y =>
      if h : y ∈ N then colN ⟨y, h⟩ else ⟨0, hDp_pos⟩
    have hN_low_ge : Dp * m_req ≤ N_low.card := by
      have hD1 : 2 * Dp * m_req ≤ N.card := le_trans (le_max_left _ _) hNcard
      nlinarith
    obtain ⟨c0, hc0⟩ := exists_fiber_ge hDp_pos N_low colFun hN_low_ge
    let Y₀ := N_low.filter (fun y => colFun y = c0)
    have hY₀_sub : Y₀ ⊆ N := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hY₀_indep : G.IsIndepSet (Y₀ : Set V) := by
      intro a ha b hb hab hadj
      have haN : a ∈ N := hY₀_sub ha
      have hbN : b ∈ N := hY₀_sub hb
      have hca : colN ⟨a, haN⟩ = c0 := by
        have := (Finset.mem_filter.mp ha).2
        simpa [colFun, haN] using this
      have hcb : colN ⟨b, hbN⟩ = c0 := by
        have := (Finset.mem_filter.mp hb).2
        simpa [colFun, hbN] using this
      exact colN.valid (show (G.induce (N : Set V)).Adj ⟨a, haN⟩ ⟨b, hbN⟩ from hadj) (hca.trans hcb.symm)
    let m := Y₀.card
    have hm_ge : m_req ≤ m := hc0
    have hm_pos : 0 < m := by
      have : 4 * s ≤ m := le_trans (le_max_right _ _) hm_ge
      omega
    have hnoK_MY : ∀ A ⊆ M, ∀ B ⊆ Y₀, A.card = p → B.card = q → ¬ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
      intro A hAM B hBY hAc hBc hadj
      have hxA : x ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hAM h)).1).1 rfl
      have hxB : x ∉ B := fun h => hxN (hY₀_sub (hBY h))
      have hAB : Disjoint A B := hMN_disj.mono hAM (hBY.trans hY₀_sub)
      refine hnoK ⟨insert x A, B, Finset.disjoint_insert_left.mpr ⟨hxB, hAB⟩,
        by rw [Finset.card_insert_of_notMem hxA, hAc], hBc, ?_⟩
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | haA
      · exact (Finset.mem_filter.mp (hY₀_sub (hBY hb))).2
      · exact hadj a haA b hb
    let H₁ := M.filter (fun z => m ≤ c₁ * (Y₀.filter (G.Adj z)).card)
    have hc₁_pos : 1 ≤ c₁ := by dsimp only [c₁]; nlinarith
    have hH₁_lt : H₁.card < h₁ :=
      heavy_card_lt_of_no_Kpq G p q c₁ hp hq hc₁_pos M Y₀ H₁
        (hMN_disj.mono_right hY₀_sub) (Finset.filter_subset _ _) hnoK_MY
        (fun z hz => (Finset.mem_filter.mp hz).2)
        (le_trans (le_max_left _ _) hm_ge)
    let M' := M \ H₁
    have hy_M'_ge : ∀ y ∈ Y₀, d_req ≤ (M'.filter (G.Adj y)).card := by
      intro y hy
      have hyNlow : y ∈ N_low := (Finset.mem_filter.mp hy).1
      have hyN : y ∈ N := (Finset.mem_filter.mp hyNlow).1
      have hyS : y ∈ S := (Finset.mem_filter.mp hyN).1
      have hy_low : (N.filter (G.Adj y)).card ≤ 4 * Dp := by
        have := (Finset.mem_filter.mp hyNlow).2; omega
      have hsub : S.filter (G.Adj y) ⊆ {x} ∪ (N.filter (G.Adj y)) ∪ H₁ ∪ (M'.filter (G.Adj y)) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzS, hyz⟩
        by_cases hzx : z = x
        · simp [hzx]
        · by_cases hzN : z ∈ N
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzN, hyz⟩)))
          · have hzM : z ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzx, hzS⟩, hzN⟩
            by_cases hzH : z ∈ H₁
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzH)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzM, hzH⟩, hyz⟩)
      have hcard_le : (S.filter (G.Adj y)).card ≤ 1 + (N.filter (G.Adj y)).card + H₁.card + (M'.filter (G.Adj y)).card := by
        calc (S.filter (G.Adj y)).card
            ≤ ({x} ∪ (N.filter (G.Adj y)) ∪ H₁ ∪ (M'.filter (G.Adj y))).card := Finset.card_le_card hsub
          _ ≤ ({x} ∪ (N.filter (G.Adj y)) ∪ H₁).card + (M'.filter (G.Adj y)).card := Finset.card_union_le _ _
          _ ≤ ({x} ∪ (N.filter (G.Adj y))).card + H₁.card + (M'.filter (G.Adj y)).card := by
              have := Finset.card_union_le ({x} ∪ N.filter (G.Adj y)) H₁; omega
          _ ≤ ({x} : Finset V).card + (N.filter (G.Adj y)).card + H₁.card + (M'.filter (G.Adj y)).card := by
              have := Finset.card_union_le {x} (N.filter (G.Adj y)); omega
          _ = 1 + (N.filter (G.Adj y)).card + H₁.card + (M'.filter (G.Adj y)).card := by simp
      have hD2 : 1 + 4 * Dp + h₁ + d_req ≤ D := le_max_right _ _
      have hyD : D ≤ (S.filter (G.Adj y)).card := hmindeg y hyS
      omega
    have hd_pos : 0 < d_req := by
      have : 1 ≤ d_req := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    let A_y (y : V) : Finset V :=
      if h : y ∈ Y₀ then Classical.choose (Finset.exists_subset_card_eq (hy_M'_ge y h)) else ∅
    have hAy_sub : ∀ y ∈ Y₀, A_y y ⊆ M'.filter (G.Adj y) := fun y hy => by
      simp only [A_y, hy, ↓reduceDIte]
      exact (Classical.choose_spec (Finset.exists_subset_card_eq (hy_M'_ge y hy))).1
    have hAy_card : ∀ y ∈ Y₀, (A_y y).card = d_req := fun y hy => by
      simp only [A_y, hy, ↓reduceDIte]
      exact (Classical.choose_spec (Finset.exists_subset_card_eq (hy_M'_ge y hy))).2
    have hsum_ov : c₁ * ∑ y' ∈ Y₀, ∑ y ∈ Y₀, ((A_y y').filter (G.Adj y)).card ≤ m ^ 2 * d_req := by
      have hinner : ∀ y' ∈ Y₀, c₁ * ∑ y ∈ Y₀, ((A_y y').filter (G.Adj y)).card ≤ d_req * m := by
        intro y' hy'
        have hswap : ∑ y ∈ Y₀, ((A_y y').filter (G.Adj y)).card =
            ∑ z ∈ A_y y', (Y₀.filter (G.Adj z)).card := by
          have h1 : ∀ y ∈ Y₀, ((A_y y').filter (G.Adj y)).card = ∑ z ∈ A_y y', if G.Adj y z then 1 else 0 := by
            intro y _; simp [Finset.sum_boole]
          have h2 : ∀ z ∈ A_y y', (Y₀.filter (G.Adj z)).card = ∑ y ∈ Y₀, if G.Adj y z then 1 else 0 := by
            intro z _; rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y
            simp [Finset.mem_filter, adj_comm]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
        rw [hswap, Finset.mul_sum]
        calc ∑ z ∈ A_y y', c₁ * (Y₀.filter (G.Adj z)).card
            ≤ ∑ _z ∈ A_y y', m := by
              apply Finset.sum_le_sum
              intro z hz
              have hzM' : z ∈ M' := (Finset.mem_filter.mp (hAy_sub y' hy' hz)).1
              have hzM : z ∈ M := (Finset.mem_sdiff.mp hzM').1
              have hznotH : z ∉ H₁ := (Finset.mem_sdiff.mp hzM').2
              simp only [H₁, Finset.mem_filter, hzM, true_and, not_le] at hznotH
              exact le_of_lt hznotH
          _ = (A_y y').card * m := by rw [Finset.sum_const, smul_eq_mul]
          _ = d_req * m := by rw [hAy_card y' hy']
      rw [Finset.mul_sum]
      calc ∑ y' ∈ Y₀, c₁ * ∑ y ∈ Y₀, ((A_y y').filter (G.Adj y)).card
          ≤ ∑ _y' ∈ Y₀, (d_req * m) := Finset.sum_le_sum hinner
        _ = m * (d_req * m) := by rw [Finset.sum_const, smul_eq_mul]
        _ = m ^ 2 * d_req := by ring
    let badPair (y y' : V) : Prop := y ≠ y' ∧ d_req ≤ 4 * s * ((A_y y').filter (G.Adj y)).card
    have : DecidableRel badPair := fun y y' =>
      inferInstanceAs (Decidable (y ≠ y' ∧ d_req ≤ 4 * s * ((A_y y').filter (G.Adj y)).card))
    let badDeg (y : V) : ℕ := (Y₀.filter (fun y' => badPair y y' ∨ badPair y' y)).card
    have hbad_sum : 8 * s * ∑ y ∈ Y₀, badDeg y ≤ m ^ 2 := by
      have hcnt1 : 16 * s * ∑ y' ∈ Y₀, (Y₀.filter (fun y => badPair y y')).card ≤ m ^ 2 := by
        have hstep : d_req * ∑ y' ∈ Y₀, (Y₀.filter (fun y => badPair y y')).card ≤
            4 * s * ∑ y' ∈ Y₀, ∑ y ∈ Y₀, ((A_y y').filter (G.Adj y)).card := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_le_sum
          intro y' _
          calc d_req * (Y₀.filter (fun y => badPair y y')).card
              = ∑ _y ∈ Y₀.filter (fun y => badPair y y'), d_req := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ y ∈ Y₀.filter (fun y => badPair y y'), 4 * s * ((A_y y').filter (G.Adj y)).card :=
                Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2.2)
            _ ≤ ∑ y ∈ Y₀, 4 * s * ((A_y y').filter (G.Adj y)).card :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = 4 * s * ∑ y ∈ Y₀, ((A_y y').filter (G.Adj y)).card := by rw [Finset.mul_sum]
        have hmul : c₁ * (d_req * ∑ y' ∈ Y₀, (Y₀.filter (fun y => badPair y y')).card) ≤
            4 * s * (m ^ 2 * d_req) := by
          calc c₁ * (d_req * ∑ y' ∈ Y₀, (Y₀.filter (fun y => badPair y y')).card)
              ≤ c₁ * (4 * s * ∑ y' ∈ Y₀, ∑ y ∈ Y₀, ((A_y y').filter (G.Adj y)).card) :=
                Nat.mul_le_mul_left _ hstep
            _ = 4 * s * (c₁ * ∑ y' ∈ Y₀, ∑ y ∈ Y₀, ((A_y y').filter (G.Adj y)).card) := by ring
            _ ≤ 4 * s * (m ^ 2 * d_req) := Nat.mul_le_mul_left _ hsum_ov
        have hkey : (4 * s * d_req) * (16 * s * ∑ y' ∈ Y₀, (Y₀.filter (fun y => badPair y y')).card) ≤
            (4 * s * d_req) * m ^ 2 := by
          calc (4 * s * d_req) * (16 * s * ∑ y' ∈ Y₀, (Y₀.filter (fun y => badPair y y')).card)
              = c₁ * (d_req * ∑ y' ∈ Y₀, (Y₀.filter (fun y => badPair y y')).card) := by dsimp [c₁]; ring
            _ ≤ 4 * s * (m ^ 2 * d_req) := hmul
            _ = (4 * s * d_req) * m ^ 2 := by ring
        have hpos_4sd : 0 < 4 * s * d_req := by
          have : 0 < 4 * s := by omega
          exact Nat.mul_pos this hd_pos
        exact Nat.le_of_mul_le_mul_left hkey hpos_4sd
      have hsymm : ∑ y ∈ Y₀, (Y₀.filter (fun y' => badPair y y')).card =
          ∑ y' ∈ Y₀, (Y₀.filter (fun y => badPair y y')).card := by
        have h1 : ∀ y ∈ Y₀, (Y₀.filter (fun y' => badPair y y')).card =
            ∑ y' ∈ Y₀, if badPair y y' then 1 else 0 := fun y _ => by simp [Finset.sum_boole]
        have h2 : ∀ y' ∈ Y₀, (Y₀.filter (fun y => badPair y y')).card =
            ∑ y ∈ Y₀, if badPair y y' then 1 else 0 := fun y' _ => by simp [Finset.sum_boole]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
      have hbad_le : ∑ y ∈ Y₀, badDeg y ≤
          (∑ y ∈ Y₀, (Y₀.filter (fun y' => badPair y y')).card) +
          (∑ y ∈ Y₀, (Y₀.filter (fun y' => badPair y' y)).card) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro y _
        calc badDeg y ≤ (Y₀.filter (fun y' => badPair y y') ∪ Y₀.filter (fun y' => badPair y' y)).card := by
              apply Finset.card_le_card
              intro y' hy'
              rcases Finset.mem_filter.mp hy' with ⟨hy'Y, h1 | h2⟩
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy'Y, h1⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy'Y, h2⟩)
          _ ≤ _ := Finset.card_union_le _ _
      rw [hsymm] at hbad_le
      nlinarith
    let Y_good := Y₀.filter (fun y => 4 * s * badDeg y < m)
    have hYgood_card : m ≤ 2 * Y_good.card := by
      have hcompl : m * (Y₀ \ Y_good).card ≤ 4 * s * ∑ y ∈ Y₀, badDeg y := by
        calc m * (Y₀ \ Y_good).card = ∑ _y ∈ Y₀ \ Y_good, m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ y ∈ Y₀ \ Y_good, 4 * s * badDeg y := by
              apply Finset.sum_le_sum
              intro y hy
              have hyY := (Finset.mem_sdiff.mp hy).1
              have hynot := (Finset.mem_sdiff.mp hy).2
              simp only [Y_good, Finset.mem_filter, hyY, true_and, not_lt] at hynot
              exact hynot
          _ ≤ ∑ y ∈ Y₀, 4 * s * badDeg y := Finset.sum_le_sum_of_subset Finset.sdiff_subset
          _ = 4 * s * ∑ y ∈ Y₀, badDeg y := by rw [Finset.mul_sum]
      have hsdiff : (Y₀ \ Y_good).card + Y_good.card = m :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      nlinarith
    have hpick_y : ∀ k ≤ s, ∃ f : Fin k → V,
        (∀ i, f i ∈ Y_good) ∧
        (∀ i j, i ≠ j → f i ≠ f j ∧ ¬ badPair (f i) (f j)) := by
      intro k hk
      induction k with
      | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
      | succ k ih =>
        obtain ⟨f, hfG, hfgood⟩ := ih (by omega)
        let forb := (Finset.univ : Finset (Fin k)).biUnion (fun i =>
          insert (f i) (Y₀.filter (fun y' => badPair (f i) y' ∨ badPair y' (f i))))
        have hforb_lt : forb.card < Y_good.card := by
          have h1 : forb.card ≤ ∑ i : Fin k, (1 + badDeg (f i)) := by
            calc forb.card ≤ ∑ i : Fin k, (insert (f i) (Y₀.filter (fun y' => badPair (f i) y' ∨ badPair y' (f i)))).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ i : Fin k, (1 + badDeg (f i)) :=
                  Finset.sum_le_sum (fun i _ => by
                    have := Finset.card_insert_le (f i) (Y₀.filter (fun y' => badPair (f i) y' ∨ badPair y' (f i)))
                    dsimp [badDeg]; omega)
          have h2 : 4 * s * forb.card < 2 * s * m := by
            have h3 : 4 * s * ∑ i : Fin k, (1 + badDeg (f i)) < 2 * s * m := by
              rw [Finset.mul_sum]
              have hterm : ∀ i : Fin k, 4 * s * (1 + badDeg (f i)) < 2 * m := by
                intro i
                have hdeg_i : 4 * s * badDeg (f i) < m := (Finset.mem_filter.mp (hfG i)).2
                have hm4s : 4 * s ≤ m := le_trans (le_max_right _ _) hm_ge
                nlinarith
              calc ∑ i : Fin k, 4 * s * (1 + badDeg (f i))
                  ≤ ∑ _i : Fin k, (2 * m) := Finset.sum_le_sum (fun i _ => le_of_lt (hterm i))
                _ = k * (2 * m) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                _ < s * (2 * m) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
                _ = 2 * s * m := by ring
            have hmul : 4 * s * forb.card ≤ 4 * s * ∑ i : Fin k, (1 + badDeg (f i)) :=
              Nat.mul_le_mul_left _ h1
            omega
          have h4s_lt : 4 * s * forb.card < 4 * s * Y_good.card := by
            have hY2 : 2 * s * m ≤ 4 * s * Y_good.card := by
              calc 2 * s * m ≤ 2 * s * (2 * Y_good.card) := Nat.mul_le_mul_left _ hYgood_card
                _ = 4 * s * Y_good.card := by ring
            omega
          exact Nat.lt_of_mul_lt_mul_left h4s_lt
        have hne : (Y_good \ forb).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          omega
        obtain ⟨y_new, hy_new⟩ := hne
        have hy_G : y_new ∈ Y_good := (Finset.mem_sdiff.mp hy_new).1
        have hy_not : y_new ∉ forb := (Finset.mem_sdiff.mp hy_new).2
        refine ⟨Fin.snoc f y_new, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa using hy_G
          · intro j; simpa using hfG j
        · intro i j
          refine Fin.lastCases ?_ (fun i0 => ?_) i
          · refine Fin.lastCases (fun h => (h rfl).elim) (fun j0 _ => ?_) j
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            have hnotj : y_new ∉ insert (f j0) (Y₀.filter (fun y' => badPair (f j0) y' ∨ badPair y' (f j0))) :=
              fun h => hy_not (Finset.mem_biUnion.mpr ⟨j0, Finset.mem_univ _, h⟩)
            have hne : y_new ≠ f j0 := fun h => hnotj (Finset.mem_insert.mpr (Or.inl h))
            have hnb : ¬ badPair y_new (f j0) := fun hb =>
              hnotj (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy_G).1, Or.inr hb⟩))
            exact ⟨hne, hnb⟩
          · refine Fin.lastCases ?_ (fun j0 hij => ?_) j
            · intro _
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              have hnoti : y_new ∉ insert (f i0) (Y₀.filter (fun y' => badPair (f i0) y' ∨ badPair y' (f i0))) :=
                fun h => hy_not (Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, h⟩)
              have hne : f i0 ≠ y_new := fun h => hnoti (Finset.mem_insert.mpr (Or.inl h.symm))
              have hnb : ¬ badPair (f i0) y_new := fun hb =>
                hnoti (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy_G).1, Or.inl hb⟩))
              exact ⟨hne, hnb⟩
            · simp only [Fin.snoc_castSucc]
              exact hfgood i0 j0 (fun h => hij (congrArg Fin.castSucc h))
    obtain ⟨y, hyG, hygood⟩ := hpick_y s (le_refl s)
    have hyY₀ : ∀ i, y i ∈ Y₀ := fun i => (Finset.mem_filter.mp (hyG i)).1
    let A' (i : Fin s) : Finset V :=
      (A_y (y i)).filter (fun z => ∀ j : Fin s, j ≠ i → ¬ G.Adj (y j) z)
    have hA'_sub : ∀ i, A' i ⊆ M' := fun i =>
      (Finset.filter_subset _ _).trans ((hAy_sub (y i) (hyY₀ i)).trans (Finset.filter_subset _ _))
    have hA'_adj : ∀ i, ∀ z ∈ A' i, G.Adj (y i) z := fun i z hz =>
      (Finset.mem_filter.mp (hAy_sub (y i) (hyY₀ i) (Finset.mem_filter.mp hz).1)).2
    have hA'_nonadj : ∀ i j, j ≠ i → ∀ z ∈ A' i, ¬ G.Adj (y j) z := fun i j hji z hz =>
      (Finset.mem_filter.mp hz).2 j hji
    have hA'_disj : ∀ i j, i ≠ j → Disjoint (A' i) (A' j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro z hzi hzj
      exact hA'_nonadj j i hij z hzj (hA'_adj i z hzi)
    have hA'_card : ∀ i, 3 * d_req ≤ 4 * (A' i).card := by
      intro i
      have hrem : (A_y (y i) \ A' i).card ≤ ∑ j ∈ (Finset.univ : Finset (Fin s)).erase i,
          ((A_y (y i)).filter (G.Adj (y j))).card := by
        calc (A_y (y i) \ A' i).card
            ≤ (((Finset.univ : Finset (Fin s)).erase i).biUnion (fun j => (A_y (y i)).filter (G.Adj (y j)))).card := by
              apply Finset.card_le_card
              intro z hz
              have hzA := (Finset.mem_sdiff.mp hz).1
              have hznot := (Finset.mem_sdiff.mp hz).2
              simp only [A', Finset.mem_filter, hzA, true_and, not_forall, not_not] at hznot
              obtain ⟨j, hji, hadj⟩ := hznot
              exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩,
                Finset.mem_filter.mpr ⟨hzA, hadj⟩⟩
          _ ≤ _ := Finset.card_biUnion_le
      have h4s : 4 * s * (A_y (y i) \ A' i).card ≤ (s - 1) * d_req := by
        calc 4 * s * (A_y (y i) \ A' i).card
            ≤ 4 * s * ∑ j ∈ (Finset.univ : Finset (Fin s)).erase i, ((A_y (y i)).filter (G.Adj (y j))).card :=
              Nat.mul_le_mul_left _ hrem
          _ = ∑ j ∈ (Finset.univ : Finset (Fin s)).erase i, 4 * s * ((A_y (y i)).filter (G.Adj (y j))).card := by
              rw [Finset.mul_sum]
          _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin s)).erase i, d_req := by
              apply Finset.sum_le_sum
              intro j hj
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              have hnb := (hygood j i hji).2
              have hne := (hygood j i hji).1
              have hlt : 4 * s * ((A_y (y i)).filter (G.Adj (y j))).card < d_req := by
                by_contra hge'
                push Not at hge'
                exact hnb ⟨hne, hge'⟩
              exact le_of_lt hlt
          _ = (s - 1) * d_req := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hsdiff : (A_y (y i) \ A' i).card + (A' i).card = d_req := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), hAy_card (y i) (hyY₀ i)]
      have h4s_le : 4 * s * (A_y (y i) \ A' i).card ≤ s * d_req :=
        le_trans h4s (Nat.mul_le_mul_right d_req (Nat.sub_le s 1))
      have h4_le : 4 * (A_y (y i) \ A' i).card ≤ d_req := by
        have h1 : s * (4 * (A_y (y i) \ A' i).card) ≤ s * d_req := by
          calc s * (4 * (A_y (y i) \ A' i).card) = 4 * s * (A_y (y i) \ A' i).card := by ring
            _ ≤ s * d_req := h4s_le
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      omega
    exact hnoT (radTwoTree_of_clean_sets G hs hq hωG hnoK (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)) x y A'
      (fun i => (Finset.mem_filter.mp (hY₀_sub (hyY₀ i))).2)
      (fun i i' hii' => ⟨(hygood i i' hii').1, hY₀_indep (hyY₀ i) (hyY₀ i') (hygood i i' hii').1⟩)
      (fun i z hz => by
        have hzM' : z ∈ M' := hA'_sub i hz
        have hzM : z ∈ M := (Finset.mem_sdiff.mp hzM').1
        have hzS : z ∈ S := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hzM).1).2
        have hznotN : z ∉ N := (Finset.mem_sdiff.mp hzM).2
        have hzne : z ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hzM).1).1
        exact ⟨fun hadj => hznotN (Finset.mem_filter.mpr ⟨hzS, hadj⟩), hzne.symm⟩)
      hA'_adj hA'_nonadj hA'_disj hA'_card)

end BaseCaseKpq

section TemplateInduction

/-! ### Part 4: Upward induction on stable `(t, d)`-cores via nice template sequences -/

private def IsStableCore {V : Type*} (G : SimpleGraph V) (w d : ℕ) (core : Fin d → Finset V) : Prop :=
  (∀ p, (core p).card = w) ∧
  (∀ p, G.IsIndepSet (core p : Set V)) ∧
  (∀ p q, p ≠ q → ∀ u ∈ core p, ∀ v ∈ core q, G.Adj u v)

private def HasStableCore {V : Type*} (G : SimpleGraph V) (w d : ℕ) : Prop :=
  ∃ core : Fin d → Finset V, IsStableCore G w d core

private def HasStableCoreIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (w d : ℕ) : Prop :=
  ∃ core : Fin d → Finset V, IsStableCore G w d core ∧ ∀ p, core p ⊆ S

private lemma not_hasStableCore_induce_of_not_in {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} {w d : ℕ}
    (h : ¬ HasStableCoreIn G S w d) :
    ¬ HasStableCore (G.induce (S : Set V)) w d := by
  rintro ⟨core, hcard, hind, hcomp⟩
  refine h ⟨fun p => (core p).map ⟨Subtype.val, Subtype.val_injective⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p; rw [Finset.card_map, hcard p]
  · intro p u hu v hv huv hadj
    obtain ⟨u0, hu0, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_map.mp hv
    exact hind p hu0 hv0 (fun heq => huv (congrArg Subtype.val heq)) hadj
  · intro p q hpq u hu v hv
    obtain ⟨u0, hu0, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_map.mp hv
    exact hcomp p q hpq u0 hu0 v0 hv0
  · intro p u hu
    obtain ⟨u0, _, rfl⟩ := Finset.mem_map.mp hu
    exact u0.2

private lemma isStableCore_disjoint {V : Type*} {G : SimpleGraph V} {w d : ℕ}
    {core : Fin d → Finset V} (hc : IsStableCore G w d core) {p q : Fin d} (hpq : p ≠ q) :
    Disjoint (core p) (core q) := by
  rw [Finset.disjoint_left]
  intro u hup huq
  exact G.loopless.irrefl u (hc.2.2 p q hpq u hup u huq)

private def coreV {V : Type*} [DecidableEq V] {d : ℕ} (core : ℕ → Fin d → Finset V) (i : ℕ) : Finset V :=
  Finset.univ.biUnion (core i)

private lemma coreV_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w d : ℕ}
    {core : ℕ → Fin d → Finset V} {i : ℕ} (hc : IsStableCore G w d (core i)) :
    (coreV core i).card = d * w := by
  unfold coreV
  rw [Finset.card_biUnion (fun p _ q _ hpq => isStableCore_disjoint hc hpq)]
  simp [hc.1]

private lemma colorable_of_no_stableCore_two (s ω t : ℕ) (hs : 2 ≤ s) (hω : 1 ≤ ω) (_ht : 1 ≤ t) :
    ∃ F : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ SimpleGraph.IsIndContained (RadTwoTree s) G →
      G.cliqueNum ≤ ω →
      ¬ HasStableCore G t 2 →
      G.Colorable F := by
  let R := ramseyNum (ω + 1) t
  have hRpos : 1 ≤ R := ramseyNum_pos (ω + 1) t
  obtain ⟨D, _, hD⟩ := degeneracy_of_no_Kpq s ω R hs hω hRpos R hRpos
  refine ⟨D, ?_⟩
  intro V _ _ G _ hnoT hωG hnoCore
  have hnoK : ¬ HasCompleteBipartite G R R := by
    rintro ⟨A, B, hdisj, hAc, hBc, hadj⟩
    obtain ⟨I₁, hI₁A, hI₁c, hI₁ind⟩ := exists_indep_of_cliqueNum_le G hωG (q := t) (S := A) (by omega)
    obtain ⟨I₂, hI₂B, hI₂c, hI₂ind⟩ := exists_indep_of_cliqueNum_le G hωG (q := t) (S := B) (by omega)
    refine hnoCore ⟨fun p : Fin 2 => if p.1 = 0 then I₁ else I₂, ?_, ?_, ?_⟩
    · intro p; fin_cases p
      · simp [hI₁c]
      · simp [hI₂c]
    · intro p; fin_cases p
      · simp [hI₁ind]
      · simp [hI₂ind]
    · intro p q hpq u hu v hv
      fin_cases p <;> fin_cases q
      · exact (hpq rfl).elim
      · simp only [↓reduceIte] at hu
        simp only [one_ne_zero, ↓reduceIte] at hv
        exact hadj u (hI₁A hu) v (hI₂B hv)
      · simp only [one_ne_zero, ↓reduceIte] at hu
        simp only [↓reduceIte] at hv
        exact G.adj_symm (hadj v (hI₁A hv) u (hI₂B hu))
      · exact (hpq rfl).elim
  exact colorable_of_induce_univ G (colorable_induce_of_degeneracy G Finset.univ
    (fun T _ hTne => hD G hnoT hωG hnoK T hTne))

/-- A `(w, d, a, b)`-template sequence indexed by `I : Finset ℕ`. -/
private structure IsTemplateSeq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w d a b : ℕ)
    (I : Finset ℕ) (core : ℕ → Fin d → Finset V) (part : ℕ → Finset V) : Prop where
  isCore : ∀ i ∈ I, IsStableCore G w d (core i)
  core_sub : ∀ i ∈ I, coreV core i ⊆ part i
  mem_part : ∀ i ∈ I, ∀ v ∈ part i \ coreV core i,
    (∃ p, a ≤ ((core i p).filter (G.Adj v)).card) ∧
    (∃ q, b ≤ ((core i q).filter (fun u => ¬ G.Adj v u)).card)
  disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (part i) (part j)
  ordered : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ v ∈ part j,
    (∀ p, ((core i p).filter (G.Adj v)).card < a) ∨
    (∀ q, ((core i q).filter (fun u => ¬ G.Adj v u)).card < b)

private lemma IsTemplateSeq.mono {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w d a b : ℕ}
    {I I' : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h : IsTemplateSeq G w d a b I core part) (hsub : I' ⊆ I) :
    IsTemplateSeq G w d a b I' core part where
  isCore := fun i hi => h.isCore i (hsub hi)
  core_sub := fun i hi => h.core_sub i (hsub hi)
  mem_part := fun i hi => h.mem_part i (hsub hi)
  disj := fun i hi j hj => h.disj i (hsub hi) j (hsub hj)
  ordered := fun i hi j hj => h.ordered i (hsub hi) j (hsub hj)

private lemma greedy_template_seq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w d a b : ℕ} (hw : 1 ≤ w) (hd : 1 ≤ d)
    (R : Finset V) (start : ℕ) :
    ∃ (I : Finset ℕ) (core : ℕ → Fin d → Finset V) (part : ℕ → Finset V),
      (∀ i ∈ I, start ≤ i) ∧
      I.biUnion part ⊆ R ∧
      IsTemplateSeq G w d a b I core part ∧
      ¬ HasStableCoreIn G (R \ I.biUnion part) w d := by
  classical
  induction hn : R.card using Nat.strong_induction_on generalizing R start with
  | h n ih =>
    by_cases hcore : HasStableCoreIn G R w d
    · obtain ⟨C₀, hC₀_core, hC₀_sub⟩ := hcore
      let CV₀ : Finset V := Finset.univ.biUnion C₀
      have hCV₀_sub : CV₀ ⊆ R := Finset.biUnion_subset.mpr (fun p _ => hC₀_sub p)
      let P₀ : Finset V := CV₀ ∪ (R \ CV₀).filter (fun v =>
        (∃ p, a ≤ ((C₀ p).filter (G.Adj v)).card) ∧
        (∃ q, b ≤ ((C₀ q).filter (fun u => ¬ G.Adj v u)).card))
      have hP₀_sub : P₀ ⊆ R := Finset.union_subset hCV₀_sub
        ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      have hCV₀_ne : CV₀.Nonempty := by
        have h0 : 0 < (C₀ ⟨0, hd⟩).card := by rw [hC₀_core.1]; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp h0
        exact ⟨u, Finset.mem_biUnion.mpr ⟨⟨0, hd⟩, Finset.mem_univ _, hu⟩⟩
      have hP₀_ne : P₀.Nonempty := hCV₀_ne.mono Finset.subset_union_left
      have hR'_lt : (R \ P₀).card < n := by
        rw [← hn]
        have hsdiff := Finset.card_sdiff_add_card_eq_card hP₀_sub
        have hpos := Finset.card_pos.mpr hP₀_ne
        omega
      obtain ⟨I', core', part', hge', hU'sub, hseq', hno'⟩ := ih (R \ P₀).card hR'_lt (R \ P₀) (start + 1) rfl
      have hnot_mem : start ∉ I' := fun h => by have := hge' start h; omega
      let I := insert start I'
      let core := Function.update core' start C₀
      let part := Function.update part' start P₀
      have hU_eq : I.biUnion part = P₀ ∪ I'.biUnion part' := by
        rw [Finset.biUnion_insert]
        congr 1
        · simp [part]
        · apply Finset.biUnion_congr rfl
          intro j hj
          have hne : j ≠ start := fun h => hnot_mem (h ▸ hj)
          simp [part, hne]
      have hU_sub : I.biUnion part ⊆ R := by
        rw [hU_eq]
        exact Finset.union_subset hP₀_sub (hU'sub.trans Finset.sdiff_subset)
      have hrem_eq : R \ I.biUnion part = (R \ P₀) \ I'.biUnion part' := by
        rw [hU_eq]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      refine ⟨I, core, part, ?_, hU_sub, ?_, hrem_eq ▸ hno'⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact le_refl _
        · have := hge' i hi'; omega
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simpa [core] using hC₀_core
          · have hne : i ≠ start := fun h => hnot_mem (h ▸ hi')
            simpa [core, hne] using hseq'.isCore i hi'
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp [coreV, core, part, P₀, CV₀]
          · have hne : i ≠ start := fun h => hnot_mem (h ▸ hi')
            simpa [coreV, core, part, hne] using hseq'.core_sub i hi'
        · intro i hi v hv
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp only [coreV, core, part, Function.update_self] at hv ⊢
            have hvP₀ := (Finset.mem_sdiff.mp hv).1
            have hvnot := (Finset.mem_sdiff.mp hv).2
            rcases Finset.mem_union.mp hvP₀ with h | h
            · exact (hvnot h).elim
            · exact (Finset.mem_filter.mp h).2
          · have hne : i ≠ start := fun h => hnot_mem (h ▸ hi')
            simpa [coreV, core, part, hne] using hseq'.mem_part i hi' v (by simpa [coreV, core, part, hne] using hv)
        · intro i hi j hj hij
          rcases Finset.mem_insert.mp hi with hi_eq | hi' <;> rcases Finset.mem_insert.mp hj with hj_eq | hj'
          · exact (hij (hi_eq.trans hj_eq.symm)).elim
          · have hne : j ≠ start := fun h => hnot_mem (h ▸ hj')
            rw [hi_eq]
            simp only [part, Function.update_self, Function.update_of_ne hne]
            exact Finset.disjoint_sdiff.mono_right ((Finset.subset_biUnion_of_mem part' hj').trans hU'sub)
          · have hne : i ≠ start := fun h => hnot_mem (h ▸ hi')
            rw [hj_eq]
            simp only [part, Function.update_self, Function.update_of_ne hne]
            exact Finset.disjoint_sdiff.symm.mono_left ((Finset.subset_biUnion_of_mem part' hi').trans hU'sub)
          · have hni : i ≠ start := fun h => hnot_mem (h ▸ hi')
            have hnj : j ≠ start := fun h => hnot_mem (h ▸ hj')
            simp only [part, Function.update_of_ne hni, Function.update_of_ne hnj]
            exact hseq'.disj i hi' j hj' hij
        · intro i hi j hj hij v hv
          rcases Finset.mem_insert.mp hi with hi_eq | hi' <;> rcases Finset.mem_insert.mp hj with hj_eq | hj'
          · exact (lt_irrefl _ (hi_eq ▸ hj_eq ▸ hij)).elim
          · have hnj : j ≠ start := fun h => hnot_mem (h ▸ hj')
            rw [hi_eq]
            simp only [part, Function.update_of_ne hnj] at hv
            simp only [core, Function.update_self]
            have hvRP₀ : v ∈ R \ P₀ := hU'sub (Finset.mem_biUnion.mpr ⟨j, hj', hv⟩)
            have hvR : v ∈ R := (Finset.mem_sdiff.mp hvRP₀).1
            have hvnotP₀ : v ∉ P₀ := (Finset.mem_sdiff.mp hvRP₀).2
            have hvnotCV₀ : v ∉ CV₀ := fun h => hvnotP₀ (Finset.mem_union_left _ h)
            have hnotprop : ¬ ((∃ p, a ≤ ((C₀ p).filter (G.Adj v)).card) ∧
                (∃ q, b ≤ ((C₀ q).filter (fun u => ¬ G.Adj v u)).card)) := fun h =>
              hvnotP₀ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvR, hvnotCV₀⟩, h⟩))
            rw [not_and_or] at hnotprop
            push Not at hnotprop
            exact hnotprop
          · have := hge' i hi'; rw [hj_eq] at hij; omega
          · have hni : i ≠ start := fun h => hnot_mem (h ▸ hi')
            have hnj : j ≠ start := fun h => hnot_mem (h ▸ hj')
            simp only [part, Function.update_of_ne hnj] at hv
            simp only [core, Function.update_of_ne hni]
            exact hseq'.ordered i hi' j hj' hij v hv
    · refine ⟨∅, fun _ _ => ∅, fun _ => ∅, fun _ h => (Finset.notMem_empty _ h).elim,
        by simp, ⟨fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim⟩, by simpa using hcore⟩

private lemma part_colorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s ω d t w a b Fdt : ℕ}
    (hnoT : ¬ SimpleGraph.IsIndContained (RadTwoTree s) G)
    (hωG : G.cliqueNum ≤ ω)
    (hnoCore : ¬ HasStableCore G t (d + 1))
    (hIH : ∀ {V' : Type} [Fintype V'] [DecidableEq V'] (H : SimpleGraph V') [DecidableRel H.Adj],
      ¬ SimpleGraph.IsIndContained (RadTwoTree s) H → H.cliqueNum ≤ ω →
      ¬ HasStableCore H t d → H.Colorable Fdt)
    (hat : t ≤ a)
    {I : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (hseq : IsTemplateSeq G w d a b I core part) {i : ℕ} (hi : i ∈ I) :
    (G.induce ((part i) : Set V)).Colorable (d + d * (w.choose t * Fdt)) := by
  have hcore_i := hseq.isCore i hi
  have hcol_core : (G.induce ((coreV core i) : Set V)).Colorable d := by
    have h1 : ∀ p : Fin d, (G.induce ((core i p) : Set V)).Colorable 1 := fun p =>
      ⟨Coloring.mk (fun _ => ⟨0, Nat.one_pos⟩) (fun {u v} hadj _ =>
        hcore_i.2.1 p u.2 v.2 (fun heq => G.loopless.irrefl u.1 (by
          have h : G.Adj u.1 v.1 := hadj
          rw [← heq] at h; exact h)) hadj)⟩
    simpa [coreV] using colorable_induce_biUnion_fin G (core i) h1
  let commonN (S : Finset V) : Finset V := Finset.univ.filter (fun v => ∀ u ∈ S, G.Adj v u)
  have hcol_common : ∀ p : Fin d, ∀ S ∈ (core i p).powersetCard t,
      (G.induce ((commonN S) : Set V)).Colorable Fdt := by
    intro p S hS
    rcases Finset.mem_powersetCard.mp hS with ⟨hSp, hSc⟩
    apply hIH (G.induce ((commonN S) : Set V))
    · rintro ⟨e⟩; exact hnoT ⟨(Embedding.induce _).comp e⟩
    · exact (cliqueNum_induce_le _).trans hωG
    · rintro ⟨B, hBc, hBind, hBcomp⟩
      let B' (q : Fin d) : Finset V := (B q).map ⟨Subtype.val, Subtype.val_injective⟩
      let bigCore : Fin (d + 1) → Finset V := Fin.cons S B'
      refine hnoCore ⟨bigCore, ?_, ?_, ?_⟩
      · intro r
        refine Fin.cases ?_ ?_ r
        · simpa [bigCore] using hSc
        · intro q; simp [bigCore, B', hBc q]
      · intro r
        refine Fin.cases ?_ ?_ r
        · intro u hu v hv huv hadj
          exact hcore_i.2.1 p (hSp hu) (hSp hv) huv hadj
        · intro q u hu v hv huv hadj
          obtain ⟨u0, hu0, rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨v0, hv0, rfl⟩ := Finset.mem_map.mp hv
          exact hBind q hu0 hv0 (fun heq => huv (congrArg Subtype.val heq)) hadj
      · intro r₁ r₂
        refine Fin.cases ?_ (fun q₁ => ?_) r₁
        · refine Fin.cases (fun h => (h rfl).elim) (fun q₂ _ u hu v hv => ?_) r₂
          simp only [bigCore, Fin.cons_zero, Fin.cons_succ] at hu hv
          obtain ⟨v0, _, rfl⟩ := Finset.mem_map.mp hv
          exact G.adj_symm ((Finset.mem_filter.mp v0.2).2 u hu)
        · refine Fin.cases ?_ (fun q₂ hr₁₂ u hu v hv => ?_) r₂
          · intro _ u hu v hv
            simp only [bigCore, Fin.cons_zero, Fin.cons_succ] at hu hv
            obtain ⟨u0, _, rfl⟩ := Finset.mem_map.mp hu
            exact (Finset.mem_filter.mp u0.2).2 v hv
          · simp only [bigCore, Fin.cons_succ] at hu hv
            obtain ⟨u0, hu0, rfl⟩ := Finset.mem_map.mp hu
            obtain ⟨v0, hv0, rfl⟩ := Finset.mem_map.mp hv
            exact hBcomp q₁ q₂ (fun h => hr₁₂ (congrArg Fin.succ h)) u0 hu0 v0 hv0
  let rest : Finset V := (Finset.univ : Finset (Fin d)).biUnion (fun p =>
    ((core i p).powersetCard t).biUnion commonN)
  have hcol_rest : (G.induce (rest : Set V)).Colorable (d * (w.choose t * Fdt)) := by
    apply colorable_induce_biUnion_fin G (fun p => ((core i p).powersetCard t).biUnion commonN)
    intro p
    have hcard : ((core i p).powersetCard t).card = w.choose t := by
      rw [Finset.card_powersetCard, hcore_i.1 p]
    rw [← hcard]
    exact colorable_induce_biUnion G ((core i p).powersetCard t) commonN Fdt (hcol_common p)
  have hPsub : part i ⊆ coreV core i ∪ rest := by
    intro v hv
    by_cases hvc : v ∈ coreV core i
    · exact Finset.mem_union_left _ hvc
    · refine Finset.mem_union_right _ ?_
      obtain ⟨⟨p, hp⟩, _⟩ := hseq.mem_part i hi v (Finset.mem_sdiff.mpr ⟨hv, hvc⟩)
      obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq (le_trans hat hp)
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.filter_subset _ _), hSc⟩, ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => (Finset.mem_filter.mp (hSsub hu)).2⟩
  exact colorable_induce_mono G hPsub (colorable_induce_union G hcol_core hcol_rest)

/-! #### The 8-stage nice template sequence hierarchy -/

private def Is1Nice {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w d a b : ℕ) (I : Finset ℕ) (core : ℕ → Fin d → Finset V) (part : ℕ → Finset V) : Prop :=
  IsTemplateSeq G w d a b I core part ∧
  ∀ i ∈ I, ∀ v ∈ I.biUnion part \ coreV core i,
    ∃ q : Fin d, b ≤ ((core i q).filter (fun u => ¬ G.Adj v u)).card

private def Is2Nice {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s w d a a' b : ℕ) (I : Finset ℕ) (core : ℕ → Fin d → Finset V) (part : ℕ → Finset V) : Prop :=
  Is1Nice G w d a b I core part ∧
  ∀ v ∈ I.biUnion part,
    (I.filter (fun i => v ∉ coreV core i ∧ ∃ p, a' ≤ ((core i p).filter (G.Adj v)).card)).card < s

private def Is3Nice {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s w d a a' b : ℕ) (I : Finset ℕ) (core : ℕ → Fin d → Finset V) (part : ℕ → Finset V) : Prop :=
  Is2Nice G s w d a a' b I core part ∧
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ u ∈ coreV core i, ∀ p : Fin d,
    ((core j p).filter (G.Adj u)).card < a'

private def Is4Nice {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s w d a a' b M₄ : ℕ) (I : Finset ℕ) (core : ℕ → Fin d → Finset V) (part : ℕ → Finset V) : Prop :=
  Is3Nice G s w d a a' b I core part ∧
  ∀ v ∈ I.biUnion part,
    (I.filter (fun i => v ∉ part i ∧ ∃ u ∈ coreV core i, G.Adj v u)).card < M₄

private def Is5Nice {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s w d a a' b M₄ : ℕ) (I : Finset ℕ) (core : ℕ → Fin d → Finset V) (part : ℕ → Finset V) : Prop :=
  Is4Nice G s w d a a' b M₄ I core part ∧
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ u ∈ coreV core i, ∀ v ∈ coreV core j, ¬ G.Adj u v

private def Is6Nice {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s w d a a' b M₄ M₆ : ℕ) (I : Finset ℕ) (core : ℕ → Fin d → Finset V) (part : ℕ → Finset V) : Prop :=
  Is5Nice G s w d a a' b M₄ I core part ∧
  ∀ v ∈ I.biUnion part,
    (I.filter (fun i => v ∉ part i ∧ ∃ u ∈ part i, G.Adj v u)).card < M₆

private def Is7Nice {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s w d a a' b M₄ M₆ K M₇ : ℕ) (I : Finset ℕ) (core : ℕ → Fin d → Finset V) (part : ℕ → Finset V) : Prop :=
  Is6Nice G s w d a a' b M₄ M₆ I core part ∧
  ∀ i ∈ I, ((I.erase i).filter (fun j => ∃ v ∈ part i, K ≤ ((part j).filter (G.Adj v)).card)).card < M₇

private lemma Is1Nice.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w d a b : ℕ} {I I' : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h : Is1Nice G w d a b I core part) (hsub : I' ⊆ I) :
    Is1Nice G w d a b I' core part :=
  ⟨h.1.mono hsub, fun i hi v hv =>
    h.2 i (hsub hi) v (Finset.mem_sdiff.mpr
      ⟨Finset.biUnion_subset_biUnion_of_subset_left part hsub (Finset.mem_sdiff.mp hv).1,
        (Finset.mem_sdiff.mp hv).2⟩)⟩

private lemma Is2Nice.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s w d a a' b : ℕ} {I I' : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h : Is2Nice G s w d a a' b I core part) (hsub : I' ⊆ I) :
    Is2Nice G s w d a a' b I' core part :=
  ⟨h.1.mono hsub, fun v hv =>
    lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
      (h.2 v (Finset.biUnion_subset_biUnion_of_subset_left part hsub hv))⟩

private lemma Is3Nice.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s w d a a' b : ℕ} {I I' : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h : Is3Nice G s w d a a' b I core part) (hsub : I' ⊆ I) :
    Is3Nice G s w d a a' b I' core part :=
  ⟨h.1.mono hsub, fun i hi j hj => h.2 i (hsub hi) j (hsub hj)⟩

private lemma Is4Nice.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s w d a a' b M₄ : ℕ} {I I' : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h : Is4Nice G s w d a a' b M₄ I core part) (hsub : I' ⊆ I) :
    Is4Nice G s w d a a' b M₄ I' core part :=
  ⟨h.1.mono hsub, fun v hv =>
    lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
      (h.2 v (Finset.biUnion_subset_biUnion_of_subset_left part hsub hv))⟩

private lemma Is5Nice.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s w d a a' b M₄ : ℕ} {I I' : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h : Is5Nice G s w d a a' b M₄ I core part) (hsub : I' ⊆ I) :
    Is5Nice G s w d a a' b M₄ I' core part :=
  ⟨h.1.mono hsub, fun i hi j hj => h.2 i (hsub hi) j (hsub hj)⟩

private lemma Is6Nice.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s w d a a' b M₄ M₆ : ℕ} {I I' : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h : Is6Nice G s w d a a' b M₄ M₆ I core part) (hsub : I' ⊆ I) :
    Is6Nice G s w d a a' b M₄ M₆ I' core part :=
  ⟨h.1.mono hsub, fun v hv =>
    lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
      (h.2 v (Finset.biUnion_subset_biUnion_of_subset_left part hsub hv))⟩

/-! #### Stage 1 → Stage 2: every 1-nice sequence is automatically 2-nice -/

private lemma is2Nice_of_is1Nice {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s w d a a' b : ℕ}
    (_hs : 2 ≤ s) (hd : 2 ≤ d)
    (hwb : b + a' ≤ w) (ha' : s * (s + 1) * a + 1 ≤ a') (hb : s * (s + 1) * a + s ≤ b)
    (hnoT : ¬ SimpleGraph.IsIndContained (RadTwoTree s) G)
    {I : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h1 : Is1Nice G w d a b I core part) :
    Is2Nice G s w d a a' b I core part := by
  refine ⟨h1, ?_⟩
  intro v hvU
  by_contra hge
  push Not at hge
  let J0 := I.filter (fun i => v ∉ coreV core i ∧ ∃ p, a' ≤ ((core i p).filter (G.Adj v)).card)
  obtain ⟨J, hJJ0, hJcard⟩ := Finset.exists_subset_card_eq hge
  let f : Fin s ↪o ℕ := J.orderEmbOfFin hJcard
  have hf_mem : ∀ ℓ : Fin s, f ℓ ∈ I := fun ℓ =>
    (Finset.mem_filter.mp (hJJ0 (J.orderEmbOfFin_mem hJcard ℓ))).1
  have hf_not : ∀ ℓ : Fin s, v ∉ coreV core (f ℓ) := fun ℓ =>
    (Finset.mem_filter.mp (hJJ0 (J.orderEmbOfFin_mem hJcard ℓ))).2.1
  have hf_pair : ∀ ℓ : Fin s, ∃ p q : Fin d, p ≠ q ∧
      a' ≤ ((core (f ℓ) p).filter (G.Adj v)).card ∧
      b ≤ ((core (f ℓ) q).filter (fun u => ¬ G.Adj v u)).card := by
    intro ℓ
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (hJJ0 (J.orderEmbOfFin_mem hJcard ℓ))).2.2
    obtain ⟨q, hq⟩ := h1.2 (f ℓ) (hf_mem ℓ) v (Finset.mem_sdiff.mpr ⟨hvU, hf_not ℓ⟩)
    by_cases hpq : p = q
    · subst hpq
      have hex_r : ∃ r : Fin d, r ≠ p := by
        by_cases hp0 : p = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, fun h => by rw [hp0] at h; exact absurd (congrArg Fin.val h) (by simp)⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm hp0⟩
      obtain ⟨r, hrp⟩ := hex_r
      by_cases hrb : b ≤ ((core (f ℓ) r).filter (fun u => ¬ G.Adj v u)).card
      · exact ⟨p, r, hrp.symm, hp, hrb⟩
      · push Not at hrb
        have hsum := card_filter_add_card_filter_not (s := core (f ℓ) r) (p := G.Adj v)
        rw [(h1.1.isCore (f ℓ) (hf_mem ℓ)).1 r] at hsum
        exact ⟨r, p, hrp, by omega, hq⟩
    · exact ⟨p, q, hpq, hp, hq⟩
  choose p q hpq hp_ge hq_ge using hf_pair
  have hlt_a : ∀ ℓ m : Fin s, ℓ < m → ∀ u ∈ coreV core (f m), ∀ r : Fin d,
      ((core (f ℓ) r).filter (G.Adj u)).card < a := by
    intro ℓ m hℓm u hu r
    have hflm : f ℓ < f m := f.strictMono hℓm
    have huP : u ∈ part (f m) := h1.1.core_sub (f m) (hf_mem m) hu
    have huU : u ∈ I.biUnion part := Finset.mem_biUnion.mpr ⟨f m, hf_mem m, huP⟩
    have hunot : u ∉ coreV core (f ℓ) := fun h =>
      Finset.disjoint_left.mp (h1.1.disj (f ℓ) (hf_mem ℓ) (f m) (hf_mem m) (ne_of_lt hflm))
        (h1.1.core_sub (f ℓ) (hf_mem ℓ) h) huP
    obtain ⟨q0, hq0⟩ := h1.2 (f ℓ) (hf_mem ℓ) u (Finset.mem_sdiff.mpr ⟨huU, hunot⟩)
    rcases h1.1.ordered (f ℓ) (hf_mem ℓ) (f m) (hf_mem m) hflm u huP with h | h
    · exact h r
    · exact absurd (h q0) (not_lt_of_ge hq0)
  -- Pick y_ℓ and Z_ℓ backwards from ℓ = s - 1 down to 0 via k = s - 1 - ℓ
  let idx (k : ℕ) (hk : k < s) : Fin s := ⟨s - 1 - k, by omega⟩
  have hpick : ∀ k, ∀ hk : k ≤ s, ∃ (y : Fin k → V) (Z : Fin k → Finset V),
      (∀ i : Fin k, y i ∈ (core (f (idx i.1 (Nat.lt_of_lt_of_le i.2 hk)))
        (p (idx i.1 (Nat.lt_of_lt_of_le i.2 hk)))).filter (G.Adj v)) ∧
      (∀ i : Fin k, Z i ⊆ (core (f (idx i.1 (Nat.lt_of_lt_of_le i.2 hk)))
        (q (idx i.1 (Nat.lt_of_lt_of_le i.2 hk)))).filter (fun u => ¬ G.Adj v u) ∧ (Z i).card = s) ∧
      (∀ i j : Fin k, i ≠ j →
        ¬ G.Adj (y i) (y j) ∧
        (∀ z ∈ Z j, ¬ G.Adj (y i) z) ∧
        (∀ z ∈ Z i, ∀ z' ∈ Z j, ¬ G.Adj z z')) := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨y, Z, hy, hZ, hanti⟩ := ih (by omega)
      let ℓ : Fin s := idx k hk
      let W : Finset V := (Finset.univ : Finset (Fin k)).biUnion (fun i => insert (y i) (Z i))
      have hW_card : W.card ≤ k * (s + 1) := by
        calc W.card ≤ ∑ i : Fin k, (insert (y i) (Z i)).card := Finset.card_biUnion_le
          _ ≤ ∑ i : Fin k, (1 + (Z i).card) := Finset.sum_le_sum (fun i _ => by
              have := Finset.card_insert_le (y i) (Z i); omega)
          _ = k * (s + 1) := by
              have hZc : ∀ i : Fin k, (Z i).card = s := fun i => (hZ i).2
              simp_rw [hZc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, add_comm]
      have hW_lt : ∀ u ∈ W, ∀ r : Fin d, ((core (f ℓ) r).filter (G.Adj u)).card < a := by
        intro u hu r
        obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
        have hℓm : ℓ < idx i.1 (by omega) := by
          change s - 1 - k < s - 1 - i.1
          omega
        have hu_core : u ∈ coreV core (f (idx i.1 (by omega))) := by
          rcases Finset.mem_insert.mp hui with rfl | huZ
          · exact Finset.mem_biUnion.mpr ⟨p _, Finset.mem_univ _, (Finset.mem_filter.mp (hy i)).1⟩
          · exact Finset.mem_biUnion.mpr ⟨q _, Finset.mem_univ _, (Finset.mem_filter.mp ((hZ i).1 huZ)).1⟩
        exact hlt_a ℓ (idx i.1 (by omega)) hℓm u hu_core r
      let Nℓ := (core (f ℓ) (p ℓ)).filter (G.Adj v)
      let Mℓ := (core (f ℓ) (q ℓ)).filter (fun u => ¬ G.Adj v u)
      let forbN := W.biUnion (fun u => (core (f ℓ) (p ℓ)).filter (G.Adj u))
      let forbM := W.biUnion (fun u => (core (f ℓ) (q ℓ)).filter (G.Adj u))
      have hforbN_lt : forbN.card < Nℓ.card := by
        have h1 : forbN.card ≤ W.card * a := by
          calc forbN.card ≤ ∑ u ∈ W, ((core (f ℓ) (p ℓ)).filter (G.Adj u)).card := Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ W, a := Finset.sum_le_sum (fun u hu => le_of_lt (hW_lt u hu (p ℓ)))
            _ = W.card * a := by rw [Finset.sum_const, smul_eq_mul]
        have h2 : W.card * a ≤ s * (s + 1) * a := Nat.mul_le_mul_right a (le_trans hW_card (Nat.mul_le_mul_right _ (by omega)))
        have h3 : a' ≤ Nℓ.card := hp_ge ℓ
        omega
      have hforbM_le : forbM.card + s ≤ Mℓ.card := by
        have h1 : forbM.card ≤ W.card * a := by
          calc forbM.card ≤ ∑ u ∈ W, ((core (f ℓ) (q ℓ)).filter (G.Adj u)).card := Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ W, a := Finset.sum_le_sum (fun u hu => le_of_lt (hW_lt u hu (q ℓ)))
            _ = W.card * a := by rw [Finset.sum_const, smul_eq_mul]
        have h2 : W.card * a ≤ s * (s + 1) * a := Nat.mul_le_mul_right a (le_trans hW_card (Nat.mul_le_mul_right _ (by omega)))
        have h3 : b ≤ Mℓ.card := hq_ge ℓ
        omega
      have hNne : (Nℓ \ forbN).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        omega
      obtain ⟨yk, hyk⟩ := hNne
      have hMge : s ≤ (Mℓ \ forbM).card := by
        have := Finset.card_sdiff_add_card_inter Mℓ forbM
        have hinter : (Mℓ ∩ forbM).card ≤ forbM.card := Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨Zk, hZk_sub, hZk_card⟩ := Finset.exists_subset_card_eq hMge
      refine ⟨Fin.snoc y yk, Fin.snoc Z Zk, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · simp only [Fin.snoc_last]; exact (Finset.mem_sdiff.mp hyk).1
        · simp only [Fin.snoc_castSucc]; exact hy i0
      · intro i
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · simp only [Fin.snoc_last]; exact And.intro (hZk_sub.trans Finset.sdiff_subset) hZk_card
        · simp only [Fin.snoc_castSucc]; exact hZ i0
      · intro i j
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · refine Fin.lastCases (fun h => (h rfl).elim) (fun j0 _ => ?_) j
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          have hyk_not : yk ∉ forbN := (Finset.mem_sdiff.mp hyk).2
          have hyk_core : yk ∈ core (f ℓ) (p ℓ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyk).1).1
          refine ⟨?_, ?_, ?_⟩
          · intro hadj
            exact hyk_not (Finset.mem_biUnion.mpr ⟨y j0,
              Finset.mem_biUnion.mpr ⟨j0, Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
              Finset.mem_filter.mpr ⟨hyk_core, G.adj_symm hadj⟩⟩)
          · intro z hz hadj
            exact hyk_not (Finset.mem_biUnion.mpr ⟨z,
              Finset.mem_biUnion.mpr ⟨j0, Finset.mem_univ _, Finset.mem_insert_of_mem hz⟩,
              Finset.mem_filter.mpr ⟨hyk_core, G.adj_symm hadj⟩⟩)
          · intro z hz z' hz' hadj
            have hz_not : z ∉ forbM := (Finset.mem_sdiff.mp (hZk_sub hz)).2
            have hz_core : z ∈ core (f ℓ) (q ℓ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hZk_sub hz)).1).1
            exact hz_not (Finset.mem_biUnion.mpr ⟨z',
              Finset.mem_biUnion.mpr ⟨j0, Finset.mem_univ _, Finset.mem_insert_of_mem hz'⟩,
              Finset.mem_filter.mpr ⟨hz_core, G.adj_symm hadj⟩⟩)
        · refine Fin.lastCases ?_ (fun j0 hij => ?_) j
          · intro _
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have hyk_not : yk ∉ forbN := (Finset.mem_sdiff.mp hyk).2
            have hyk_core : yk ∈ core (f ℓ) (p ℓ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyk).1).1
            refine ⟨?_, ?_, ?_⟩
            · intro hadj
              exact hyk_not (Finset.mem_biUnion.mpr ⟨y i0,
                Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
                Finset.mem_filter.mpr ⟨hyk_core, hadj⟩⟩)
            · intro z hz hadj
              have hz_not : z ∉ forbM := (Finset.mem_sdiff.mp (hZk_sub hz)).2
              have hz_core : z ∈ core (f ℓ) (q ℓ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hZk_sub hz)).1).1
              exact hz_not (Finset.mem_biUnion.mpr ⟨y i0,
                Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
                Finset.mem_filter.mpr ⟨hz_core, hadj⟩⟩)
            · intro z hz z' hz' hadj
              have hz'_not : z' ∉ forbM := (Finset.mem_sdiff.mp (hZk_sub hz')).2
              have hz'_core : z' ∈ core (f ℓ) (q ℓ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hZk_sub hz')).1).1
              exact hz'_not (Finset.mem_biUnion.mpr ⟨z,
                Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, Finset.mem_insert_of_mem hz⟩,
                Finset.mem_filter.mpr ⟨hz'_core, hadj⟩⟩)
          · simp only [Fin.snoc_castSucc]
            exact hanti i0 j0 (fun h => hij (congrArg Fin.castSucc h))
  obtain ⟨y, Z, hy, hZ, hanti⟩ := hpick s (le_refl s)
  let zfun (i j : Fin s) : V := ((Z i).equivFinOfCardEq (hZ i).2).symm j |>.1
  have hz_mem : ∀ i j, zfun i j ∈ Z i := fun i j => (((Z i).equivFinOfCardEq (hZ i).2).symm j).2
  have hidx_inj : ∀ i i' : Fin s, i ≠ i' → idx i.1 i.2 ≠ idx i'.1 i'.2 := by
    intro i i' hii' heq
    have hv := congrArg Fin.val heq
    dsimp [idx] at hv
    exact hii' (Fin.ext (by omega))
  have hdisj_cores : ∀ i i' : Fin s, i ≠ i' →
      Disjoint (coreV core (f (idx i.1 i.2))) (coreV core (f (idx i'.1 i'.2))) := by
    intro i i' hii'
    have hne : f (idx i.1 i.2) ≠ f (idx i'.1 i'.2) := fun h => hidx_inj i i' hii' (f.injective h)
    exact (h1.1.disj _ (hf_mem _) _ (hf_mem _) hne).mono
      (h1.1.core_sub _ (hf_mem _)) (h1.1.core_sub _ (hf_mem _))
  apply hnoT
  apply radTwoTree_emb_of_witness G v y zfun
  · intro i; exact (Finset.mem_filter.mp (hy i)).2
  · intro i j; exact (Finset.mem_filter.mp ((hZ i).1 (hz_mem i j))).2
  · intro i j heq
    exact hf_not (idx i.1 i.2) (heq ▸ Finset.mem_biUnion.mpr
      ⟨q _, Finset.mem_univ _, (Finset.mem_filter.mp ((hZ i).1 (hz_mem i j))).1⟩)
  · intro i i' hii'
    have hne : y i ≠ y i' := fun heq =>
      Finset.disjoint_left.mp (hdisj_cores i i' hii')
        (Finset.mem_biUnion.mpr ⟨p _, Finset.mem_univ _, (Finset.mem_filter.mp (hy i)).1⟩)
        (heq ▸ Finset.mem_biUnion.mpr ⟨p _, Finset.mem_univ _, (Finset.mem_filter.mp (hy i')).1⟩)
    exact ⟨hne, (hanti i i' hii').1⟩
  · intro i j
    exact (h1.1.isCore _ (hf_mem _)).2.2 _ _ (hpq _)
      _ (Finset.mem_filter.mp (hy i)).1 _ (Finset.mem_filter.mp ((hZ i).1 (hz_mem i j))).1
  · intro i i' j hii'; exact (hanti i i' hii').2.1 _ (hz_mem i' j)
  · intro i j j' hjj'
    have hne : zfun i j ≠ zfun i j' := fun heq =>
      hjj' (((Z i).equivFinOfCardEq (hZ i).2).symm.injective (Subtype.ext heq))
    exact ⟨hne, (h1.1.isCore _ (hf_mem _)).2.1 _
      (Finset.mem_filter.mp ((hZ i).1 (hz_mem i j))).1
      (Finset.mem_filter.mp ((hZ i).1 (hz_mem i j'))).1 hne⟩
  · intro i i' j j' hii'
    have hne : zfun i j ≠ zfun i' j' := fun heq =>
      Finset.disjoint_left.mp (hdisj_cores i i' hii')
        (Finset.mem_biUnion.mpr ⟨q _, Finset.mem_univ _, (Finset.mem_filter.mp ((hZ i).1 (hz_mem i j))).1⟩)
        (heq ▸ Finset.mem_biUnion.mpr ⟨q _, Finset.mem_univ _, (Finset.mem_filter.mp ((hZ i').1 (hz_mem i' j'))).1⟩)
    exact ⟨hne, (hanti i i' hii').2.2 _ (hz_mem i j) _ (hz_mem i' j')⟩

/-! #### Stage 3 → Stage 4: every 3-nice sequence is automatically 4-nice -/

private lemma is4Nice_of_is3Nice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s ω w d a a' b : ℕ}
    (hs : 2 ≤ s) (hd : 2 ≤ d) (hw : (s ^ 2 + 1) * a' + s ≤ w)
    (hnoT : ¬ SimpleGraph.IsIndContained (RadTwoTree s) G) (hωG : G.cliqueNum ≤ ω)
    {I : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h3 : Is3Nice G s w d a a' b I core part) :
    Is4Nice G s w d a a' b (s + ramseyNum ω s) I core part := by
  classical
  refine ⟨h3, ?_⟩
  intro v hvU
  by_contra hge
  push Not at hge
  let J := I.filter (fun i => v ∉ part i ∧ ∃ u ∈ coreV core i, G.Adj v u)
  let Jbad := I.filter (fun i => v ∉ coreV core i ∧ ∃ p, a' ≤ ((core i p).filter (G.Adj v)).card)
  have hJbad_lt : Jbad.card < s := h3.1.2 v hvU
  let J₁ := J \ Jbad
  have hJ₁_ge : ramseyNum ω s ≤ J₁.card := by
    have := Finset.card_sdiff_add_card_inter J Jbad
    have hinter : (J ∩ Jbad).card ≤ Jbad.card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [J, J₁] at *
    omega
  have hy_ex : ∀ i ∈ J₁, ∃ u ∈ coreV core i, G.Adj v u := fun i hi =>
    (Finset.mem_filter.mp (Finset.sdiff_subset hi)).2.2
  let y_of (i : ℕ) : V :=
    if h : i ∈ J₁ then Classical.choose (hy_ex i h) else v
  have hy_mem : ∀ i ∈ J₁, y_of i ∈ coreV core i := fun i hi => by
    simp only [y_of, hi, ↓reduceDIte]; exact (Classical.choose_spec (hy_ex i hi)).1
  have hy_adj : ∀ i ∈ J₁, G.Adj v (y_of i) := fun i hi => by
    simp only [y_of, hi, ↓reduceDIte]; exact (Classical.choose_spec (hy_ex i hi)).2
  have hy_inj : Set.InjOn y_of (J₁ : Set ℕ) := by
    intro i hi j hj heq
    by_contra hij
    have hiI : i ∈ I := (Finset.mem_filter.mp (Finset.sdiff_subset hi)).1
    have hjI : j ∈ I := (Finset.mem_filter.mp (Finset.sdiff_subset hj)).1
    exact Finset.disjoint_left.mp (h3.1.1.1.disj i hiI j hjI hij)
      (h3.1.1.1.core_sub i hiI (hy_mem i hi)) (heq ▸ h3.1.1.1.core_sub j hjI (hy_mem j hj))
  let Yimg := J₁.image y_of
  have hYimg_card : ramseyNum ω s ≤ Yimg.card := by
    rw [Finset.card_image_of_injOn hy_inj]; exact hJ₁_ge
  obtain ⟨Y, hYsub, hYcard, hYindep⟩ := exists_indep_in_nbrhd G hωG (v := v) (S := Yimg)
    (fun u hu => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu; exact hy_adj i hi) hYimg_card
  have hf_ex : ∀ ℓ : Fin s, ∃ i ∈ J₁, y_of i = ((Y.equivFinOfCardEq hYcard).symm ℓ).1 := by
    intro ℓ
    exact Finset.mem_image.mp (hYsub ((Y.equivFinOfCardEq hYcard).symm ℓ).2)
  choose f hfJ₁ hfy using hf_ex
  have hf_inj : Function.Injective f := by
    intro ℓ m heq
    have h1 : ((Y.equivFinOfCardEq hYcard).symm ℓ).1 = ((Y.equivFinOfCardEq hYcard).symm m).1 := by
      rw [← hfy ℓ, ← hfy m, heq]
    exact ((Y.equivFinOfCardEq hYcard).symm).injective (Subtype.ext h1)
  have hfI : ∀ ℓ, f ℓ ∈ I := fun ℓ => (Finset.mem_filter.mp (Finset.sdiff_subset (hfJ₁ ℓ))).1
  have hv_notP : ∀ ℓ, v ∉ part (f ℓ) := fun ℓ => (Finset.mem_filter.mp (Finset.sdiff_subset (hfJ₁ ℓ))).2.1
  have hp_ex : ∀ ℓ : Fin s, ∃ p : Fin d, y_of (f ℓ) ∈ core (f ℓ) p := fun ℓ => by
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (hy_mem (f ℓ) (hfJ₁ ℓ))
    exact ⟨p, hp⟩
  choose p hp_mem using hp_ex
  have hq_ex : ∀ ℓ : Fin s, ∃ q : Fin d, q ≠ p ℓ := fun ℓ => by
    by_cases h0 : p ℓ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h => by rw [h0] at h; exact absurd (congrArg Fin.val h) (by simp)⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  choose q hqp using hq_ex
  let M (ℓ : Fin s) : Finset V := (core (f ℓ) (q ℓ)).filter (fun u => ¬ G.Adj v u)
  have hM_ge : ∀ ℓ, w - a' ≤ (M ℓ).card := by
    intro ℓ
    have hnotbad : f ℓ ∉ Jbad := (Finset.mem_sdiff.mp (hfJ₁ ℓ)).2
    have hvnotC : v ∉ coreV core (f ℓ) := fun h => hv_notP ℓ (h3.1.1.1.core_sub _ (hfI ℓ) h)
    have hlt : ((core (f ℓ) (q ℓ)).filter (G.Adj v)).card < a' := by
      by_contra hge'
      push Not at hge'
      exact hnotbad (Finset.mem_filter.mpr ⟨hfI ℓ, hvnotC, q ℓ, hge'⟩)
    have hsum := card_filter_add_card_filter_not (s := core (f ℓ) (q ℓ)) (p := G.Adj v)
    rw [(h3.1.1.1.isCore _ (hfI ℓ)).1 (q ℓ)] at hsum
    dsimp [M]; omega
  have hpick_Z : ∀ k, ∀ hk : k ≤ s, ∃ Z : Fin k → Finset V,
      (∀ i : Fin k, Z i ⊆ M (Fin.castLE hk i) ∧ (Z i).card = s) ∧
      (∀ i : Fin k, ∀ m : Fin s, (i : ℕ) ≠ (m : ℕ) → ∀ z ∈ Z i, ¬ G.Adj (y_of (f m)) z) ∧
      (∀ i j : Fin k, i ≠ j → ∀ z ∈ Z i, ∀ z' ∈ Z j, ¬ G.Adj z z') := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨Z, hZsub, hZny, hZanti⟩ := ih (by omega)
      let ik : Fin s := ⟨k, hk⟩
      let W : Finset V :=
        (((Finset.univ : Finset (Fin s)).erase ik).image (fun m => y_of (f m))) ∪
        ((Finset.univ : Finset (Fin k)).biUnion Z)
      have hW_card : W.card ≤ s ^ 2 := by
        have h1 : (((Finset.univ : Finset (Fin s)).erase ik).image (fun m => y_of (f m))).card ≤ s - 1 := by
          calc _ ≤ ((Finset.univ : Finset (Fin s)).erase ik).card := Finset.card_image_le
            _ = s - 1 := by simp [Finset.card_erase_of_mem]
        have h2 : ((Finset.univ : Finset (Fin k)).biUnion Z).card ≤ k * s := by
          calc _ ≤ ∑ i : Fin k, (Z i).card := Finset.card_biUnion_le
            _ = k * s := by
                have hZc : ∀ i : Fin k, (Z i).card = s := fun i => (hZsub i).2
                simp_rw [hZc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have h3 := Finset.card_union_le (((Finset.univ : Finset (Fin s)).erase ik).image (fun m => y_of (f m)))
          ((Finset.univ : Finset (Fin k)).biUnion Z)
        have hks : (s - 1) + k * s ≤ s ^ 2 := by
          have hk_le : k ≤ s - 1 := by omega
          calc (s - 1) + k * s ≤ (s - 1) + (s - 1) * s := Nat.add_le_add_left (Nat.mul_le_mul_right s hk_le) _
            _ ≤ s + (s - 1) * s := Nat.add_le_add_right (by omega) _
            _ = (1 + (s - 1)) * s := by ring
            _ = s * s := by rw [show 1 + (s - 1) = s by omega]
            _ = s ^ 2 := (sq s).symm
        dsimp only [W]
        omega
      have hW_lt : ∀ u ∈ W, ((core (f ik) (q ik)).filter (G.Adj u)).card < a' := by
        intro u hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h1
          have hmik : m ≠ ik := (Finset.mem_erase.mp hm).1
          exact h3.2 (f m) (hfI m) (f ik) (hfI ik) (fun h => hmik (hf_inj h))
            _ (hy_mem (f m) (hfJ₁ m)) (q ik)
        · obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp h2
          have hiik : Fin.castLE (by omega) i ≠ ik := fun h => by
            have := congrArg Fin.val h; dsimp [ik] at this; omega
          have hu_core : u ∈ coreV core (f (Fin.castLE (by omega) i)) :=
            Finset.mem_biUnion.mpr ⟨q _, Finset.mem_univ _, (Finset.mem_filter.mp ((hZsub i).1 hui)).1⟩
          exact h3.2 _ (hfI _) _ (hfI ik) (fun h => hiik (hf_inj h)) _ hu_core (q ik)
      let forb := W.biUnion (fun u => (core (f ik) (q ik)).filter (G.Adj u))
      have hforb_le : forb.card ≤ s ^ 2 * a' := by
        calc forb.card ≤ ∑ u ∈ W, ((core (f ik) (q ik)).filter (G.Adj u)).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ W, a' := Finset.sum_le_sum (fun u hu => le_of_lt (hW_lt u hu))
          _ = W.card * a' := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ s ^ 2 * a' := Nat.mul_le_mul_right _ hW_card
      have hAvail : s ≤ (M ik \ forb).card := by
        have hM := hM_ge ik
        have hsdiff := Finset.card_sdiff_add_card_inter (M ik) forb
        have hinter : (M ik ∩ forb).card ≤ forb.card := Finset.card_le_card Finset.inter_subset_right
        have hw_exp : s ^ 2 * a' + a' + s ≤ w := by
          have : (s ^ 2 + 1) * a' = s ^ 2 * a' + a' := by ring
          omega
        omega
      obtain ⟨Zk, hZk_sub, hZk_card⟩ := Finset.exists_subset_card_eq hAvail
      refine ⟨Fin.snoc Z Zk, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · have hik : Fin.castLE hk (Fin.last k) = ik := Fin.ext rfl
          rw [hik]
          simpa using And.intro (hZk_sub.trans Finset.sdiff_subset) hZk_card
        · simpa using hZsub i0
      · intro i
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · intro m him z hz
          simp only [Fin.snoc_last] at hz
          have hnot : z ∉ forb := (Finset.mem_sdiff.mp (hZk_sub hz)).2
          have hzcore : z ∈ core (f ik) (q ik) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hZk_sub hz)).1).1
          intro hadj
          exact hnot (Finset.mem_biUnion.mpr ⟨y_of (f m),
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr
              ⟨fun h => him (congrArg Fin.val h).symm, Finset.mem_univ _⟩, rfl⟩),
            Finset.mem_filter.mpr ⟨hzcore, hadj⟩⟩)
        · intro m him z hz
          simp only [Fin.snoc_castSucc] at hz
          exact hZny i0 m him z hz
      · intro i j
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · refine Fin.lastCases (fun h => (h rfl).elim) (fun j0 _ z hz z' hz' => ?_) j
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hz hz'
          have hnot : z ∉ forb := (Finset.mem_sdiff.mp (hZk_sub hz)).2
          have hzcore : z ∈ core (f ik) (q ik) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hZk_sub hz)).1).1
          intro hadj
          exact hnot (Finset.mem_biUnion.mpr ⟨z',
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j0, Finset.mem_univ _, hz'⟩),
            Finset.mem_filter.mpr ⟨hzcore, G.adj_symm hadj⟩⟩)
        · refine Fin.lastCases ?_ (fun j0 hij z hz z' hz' => ?_) j
          · intro _ z hz z' hz'
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hz hz'
            have hnot : z' ∉ forb := (Finset.mem_sdiff.mp (hZk_sub hz')).2
            have hz'core : z' ∈ core (f ik) (q ik) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hZk_sub hz')).1).1
            intro hadj
            exact hnot (Finset.mem_biUnion.mpr ⟨z,
              Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, hz⟩),
              Finset.mem_filter.mpr ⟨hz'core, hadj⟩⟩)
          · simp only [Fin.snoc_castSucc] at hz hz'
            exact hZanti i0 j0 (fun h => hij (congrArg Fin.castSucc h)) z hz z' hz'
  obtain ⟨Z, hZsub, hZny, hZanti⟩ := hpick_Z s (le_refl s)
  let zfun (i j : Fin s) : V := ((Z i).equivFinOfCardEq (hZsub i).2).symm j |>.1
  have hz_mem : ∀ i j, zfun i j ∈ Z i := fun i j => (((Z i).equivFinOfCardEq (hZsub i).2).symm j).2
  apply hnoT
  apply radTwoTree_emb_of_witness G v (fun i => y_of (f i)) zfun
  · intro i; exact hy_adj (f i) (hfJ₁ i)
  · intro i j; exact (Finset.mem_filter.mp ((hZsub i).1 (hz_mem i j))).2
  · intro i j heq
    have hzP : zfun i j ∈ part (f i) := h3.1.1.1.core_sub _ (hfI i)
      (Finset.mem_biUnion.mpr ⟨q i, Finset.mem_univ _, (Finset.mem_filter.mp ((hZsub i).1 (hz_mem i j))).1⟩)
    exact hv_notP i (heq ▸ hzP)
  · intro i i' hii'
    have hne : y_of (f i) ≠ y_of (f i') := fun heq => hii' (hf_inj (hy_inj (hfJ₁ i) (hfJ₁ i') heq))
    have hiY : y_of (f i) ∈ Y := hfy i ▸ ((Y.equivFinOfCardEq hYcard).symm i).2
    have hi'Y : y_of (f i') ∈ Y := hfy i' ▸ ((Y.equivFinOfCardEq hYcard).symm i').2
    exact ⟨hne, hYindep hiY hi'Y hne⟩
  · intro i j
    exact (h3.1.1.1.isCore _ (hfI i)).2.2 (p i) (q i) (hqp i).symm
      _ (hp_mem i) _ (Finset.mem_filter.mp ((hZsub i).1 (hz_mem i j))).1
  · intro i i' j hii'
    exact hZny i' i (fun h => hii' (Fin.ext h.symm)) _ (hz_mem i' j)
  · intro i j j' hjj'
    have hne : zfun i j ≠ zfun i j' := fun heq =>
      hjj' (((Z i).equivFinOfCardEq (hZsub i).2).symm.injective (Subtype.ext heq))
    exact ⟨hne, (h3.1.1.1.isCore _ (hfI i)).2.1 (q i)
      (Finset.mem_filter.mp ((hZsub i).1 (hz_mem i j))).1
      (Finset.mem_filter.mp ((hZsub i).1 (hz_mem i j'))).1 hne⟩
  · intro i i' j j' hii'
    have hne : zfun i j ≠ zfun i' j' := fun heq =>
      Finset.disjoint_left.mp (h3.1.1.1.disj _ (hfI i) _ (hfI i') (fun h => hii' (hf_inj h)))
        (h3.1.1.1.core_sub _ (hfI i) (Finset.mem_biUnion.mpr ⟨q i, Finset.mem_univ _,
          (Finset.mem_filter.mp ((hZsub i).1 (hz_mem i j))).1⟩))
        (heq ▸ h3.1.1.1.core_sub _ (hfI i') (Finset.mem_biUnion.mpr ⟨q i', Finset.mem_univ _,
          (Finset.mem_filter.mp ((hZsub i').1 (hz_mem i' j'))).1⟩))
    exact ⟨hne, hZanti i i' hii' _ (hz_mem i j) _ (hz_mem i' j')⟩

/-! #### Stage 5 → Stage 6: every 5-nice sequence is automatically 6-nice -/

private lemma is6Nice_of_is5Nice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s ω w d a a' b M₄ : ℕ}
    (has : s ≤ a) (hnoT : ¬ SimpleGraph.IsIndContained (RadTwoTree s) G) (hωG : G.cliqueNum ≤ ω)
    {I : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h5 : Is5Nice G s w d a a' b M₄ I core part) :
    Is6Nice G s w d a a' b M₄ (M₄ + (2 * M₄ + 1) * ramseyNum ω s) I core part := by
  classical
  refine ⟨h5, ?_⟩
  intro v hvU
  by_contra hge
  push Not at hge
  let J := I.filter (fun i => v ∉ part i ∧ ∃ u ∈ part i, G.Adj v u)
  let Jcore := I.filter (fun i => v ∉ part i ∧ ∃ u ∈ coreV core i, G.Adj v u)
  have hJcore_lt : Jcore.card < M₄ := h5.1.2 v hvU
  let J₁ := J \ Jcore
  have hJ₁_ge : (2 * M₄ + 1) * ramseyNum ω s ≤ J₁.card := by
    have := Finset.card_sdiff_add_card_inter J Jcore
    have hinter : (J ∩ Jcore).card ≤ Jcore.card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [J, J₁] at *
    omega
  have hv_noCore : ∀ i ∈ J₁, ∀ u ∈ coreV core i, ¬ G.Adj v u := by
    intro i hi u hu hadj
    have hiJ := Finset.sdiff_subset hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hiJ).1, (Finset.mem_filter.mp hiJ).2.1, u, hu, hadj⟩)
  have hy_ex : ∀ i ∈ J₁, ∃ u ∈ part i \ coreV core i, G.Adj v u := by
    intro i hi
    obtain ⟨u, huP, hadj⟩ := (Finset.mem_filter.mp (Finset.sdiff_subset hi)).2.2
    exact ⟨u, Finset.mem_sdiff.mpr ⟨huP, fun huc => hv_noCore i hi u huc hadj⟩, hadj⟩
  let y_of (i : ℕ) : V :=
    if h : i ∈ J₁ then Classical.choose (hy_ex i h) else v
  have hy_mem : ∀ i ∈ J₁, y_of i ∈ part i \ coreV core i := fun i hi => by
    simp only [y_of, hi, ↓reduceDIte]; exact (Classical.choose_spec (hy_ex i hi)).1
  have hy_adj : ∀ i ∈ J₁, G.Adj v (y_of i) := fun i hi => by
    simp only [y_of, hi, ↓reduceDIte]; exact (Classical.choose_spec (hy_ex i hi)).2
  let Ry (i j : ℕ) : Prop := ∃ u ∈ coreV core j, G.Adj (y_of i) u
  have hout : ∀ i ∈ J₁, ((J₁.erase i).filter (Ry i)).card ≤ M₄ := by
    intro i hi
    have hiI : i ∈ I := (Finset.mem_filter.mp (Finset.sdiff_subset hi)).1
    have hyP : y_of i ∈ part i := (Finset.mem_sdiff.mp (hy_mem i hi)).1
    have hyU : y_of i ∈ I.biUnion part := Finset.mem_biUnion.mpr ⟨i, hiI, hyP⟩
    have hsub : (J₁.erase i).filter (Ry i) ⊆ I.filter (fun j => y_of i ∉ part j ∧ ∃ u ∈ coreV core j, G.Adj (y_of i) u) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hj', hR⟩
      rcases Finset.mem_erase.mp hj' with ⟨hji, hjJ₁⟩
      have hjI : j ∈ I := (Finset.mem_filter.mp (Finset.sdiff_subset hjJ₁)).1
      have hynot : y_of i ∉ part j := fun h =>
        Finset.disjoint_left.mp (h5.1.1.1.1.1.disj i hiI j hjI hji.symm) hyP h
      exact Finset.mem_filter.mpr ⟨hjI, hynot, hR⟩
    exact le_of_lt (lt_of_le_of_lt (Finset.card_le_card hsub) (h5.1.2 (y_of i) hyU))
  obtain ⟨col, hcol⟩ := digraph_partition J₁ Ry hout
  obtain ⟨c0, hc0⟩ := exists_fiber_ge (Nat.succ_pos _) J₁ col hJ₁_ge
  let J₂ := J₁.filter (fun i => col i = c0)
  have hJ₂_sub : J₂ ⊆ J₁ := Finset.filter_subset _ _
  have hy_inj : Set.InjOn y_of (J₂ : Set ℕ) := by
    intro i hi j hj heq
    by_contra hij
    have hiI : i ∈ I := (Finset.mem_filter.mp (Finset.sdiff_subset (hJ₂_sub hi))).1
    have hjI : j ∈ I := (Finset.mem_filter.mp (Finset.sdiff_subset (hJ₂_sub hj))).1
    exact Finset.disjoint_left.mp (h5.1.1.1.1.1.disj i hiI j hjI hij)
      (Finset.mem_sdiff.mp (hy_mem i (hJ₂_sub hi))).1
      (heq ▸ (Finset.mem_sdiff.mp (hy_mem j (hJ₂_sub hj))).1)
  let Yimg := J₂.image y_of
  have hYimg_ge : ramseyNum ω s ≤ Yimg.card := by
    rw [Finset.card_image_of_injOn hy_inj]; exact hc0
  obtain ⟨Y, hYsub, hYcard, hYindep⟩ := exists_indep_in_nbrhd G hωG (v := v) (S := Yimg)
    (fun u hu => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu; exact hy_adj i (hJ₂_sub hi)) hYimg_ge
  have hf_ex : ∀ ℓ : Fin s, ∃ i ∈ J₂, y_of i = ((Y.equivFinOfCardEq hYcard).symm ℓ).1 := fun ℓ =>
    Finset.mem_image.mp (hYsub ((Y.equivFinOfCardEq hYcard).symm ℓ).2)
  choose f hfJ₂ hfy using hf_ex
  have hf_inj : Function.Injective f := fun ℓ m heq =>
    ((Y.equivFinOfCardEq hYcard).symm).injective (Subtype.ext (by rw [← hfy ℓ, ← hfy m, heq]))
  have hfJ₁ : ∀ ℓ, f ℓ ∈ J₁ := fun ℓ => hJ₂_sub (hfJ₂ ℓ)
  have hfI : ∀ ℓ, f ℓ ∈ I := fun ℓ => (Finset.mem_filter.mp (Finset.sdiff_subset (hfJ₁ ℓ))).1
  have hZ_ex : ∀ ℓ : Fin s, ∃ (p : Fin d) (Z : Finset V),
      Z ⊆ (core (f ℓ) p).filter (G.Adj (y_of (f ℓ))) ∧ Z.card = s := by
    intro ℓ
    obtain ⟨⟨p, hp⟩, _⟩ := h5.1.1.1.1.1.mem_part (f ℓ) (hfI ℓ) (y_of (f ℓ)) (hy_mem (f ℓ) (hfJ₁ ℓ))
    obtain ⟨Z, hZsub, hZc⟩ := Finset.exists_subset_card_eq (le_trans has hp)
    exact ⟨p, Z, hZsub, hZc⟩
  choose p Z hZsub hZcard using hZ_ex
  let zfun (i j : Fin s) : V := ((Z i).equivFinOfCardEq (hZcard i)).symm j |>.1
  have hz_mem : ∀ i j, zfun i j ∈ Z i := fun i j => (((Z i).equivFinOfCardEq (hZcard i)).symm j).2
  have hz_coreV : ∀ i j, zfun i j ∈ coreV core (f i) := fun i j =>
    Finset.mem_biUnion.mpr ⟨p i, Finset.mem_univ _, (Finset.mem_filter.mp (hZsub i (hz_mem i j))).1⟩
  apply hnoT
  apply radTwoTree_emb_of_witness G v (fun i => y_of (f i)) zfun
  · intro i; exact hy_adj (f i) (hfJ₁ i)
  · intro i j; exact hv_noCore (f i) (hfJ₁ i) _ (hz_coreV i j)
  · intro i j heq
    have hvnotP : v ∉ part (f i) := (Finset.mem_filter.mp (Finset.sdiff_subset (hfJ₁ i))).2.1
    exact hvnotP (heq ▸ h5.1.1.1.1.1.core_sub _ (hfI i) (hz_coreV i j))
  · intro i i' hii'
    have hne : y_of (f i) ≠ y_of (f i') := fun heq => hii' (hf_inj (hy_inj (hfJ₂ i) (hfJ₂ i') heq))
    exact ⟨hne, hYindep (hfy i ▸ ((Y.equivFinOfCardEq hYcard).symm i).2)
      (hfy i' ▸ ((Y.equivFinOfCardEq hYcard).symm i').2) hne⟩
  · intro i j; exact (Finset.mem_filter.mp (hZsub i (hz_mem i j))).2
  · intro i i' j hii' hadj
    have hceq : col (f i) = col (f i') :=
      ((Finset.mem_filter.mp (hfJ₂ i)).2).trans ((Finset.mem_filter.mp (hfJ₂ i')).2).symm
    exact (hcol (f i) (hfJ₁ i) (f i') (hfJ₁ i') (fun h => hii' (hf_inj h)) hceq).1
      ⟨zfun i' j, hz_coreV i' j, hadj⟩
  · intro i j j' hjj'
    have hne : zfun i j ≠ zfun i j' := fun heq =>
      hjj' (((Z i).equivFinOfCardEq (hZcard i)).symm.injective (Subtype.ext heq))
    exact ⟨hne, (h5.1.1.1.1.1.isCore _ (hfI i)).2.1 (p i)
      (Finset.mem_filter.mp (hZsub i (hz_mem i j))).1
      (Finset.mem_filter.mp (hZsub i (hz_mem i j'))).1 hne⟩
  · intro i i' j j' hii'
    have hne : zfun i j ≠ zfun i' j' := fun heq =>
      Finset.disjoint_left.mp (h5.1.1.1.1.1.disj _ (hfI i) _ (hfI i') (fun h => hii' (hf_inj h)))
        (h5.1.1.1.1.1.core_sub _ (hfI i) (hz_coreV i j))
        (heq ▸ h5.1.1.1.1.1.core_sub _ (hfI i') (hz_coreV i' j'))
    exact ⟨hne, h5.2 _ (hfI i) _ (hfI i') (fun h => hii' (hf_inj h)) _ (hz_coreV i j) _ (hz_coreV i' j')⟩

/-! #### Stage 6 → Stage 7: every 6-nice sequence is automatically 7-nice -/

private lemma is7Nice_of_is6Nice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s ω w d a a' b M₄ M₆ : ℕ}
    (_hs : 2 ≤ s) (hw : 1 ≤ w) (hd : 1 ≤ d) (ha : 1 ≤ a) (hM₆ : 1 ≤ M₆)
    (hnoT : ¬ SimpleGraph.IsIndContained (RadTwoTree s) G) (hωG : G.cliqueNum ≤ ω)
    {I : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h6 : Is6Nice G s w d a a' b M₄ M₆ I core part) :
    Is7Nice G s w d a a' b M₄ M₆ (ramseyNum ω s)
      (M₆ * (d * w + d * w * (M₆ + (2 * M₆ + 1) * ramseyNum ω (s * (2 * s * M₆ + 1)))))
      I core part := by
  classical
  let K := ramseyNum ω s
  let N₇ := s * (2 * s * M₆ + 1)
  let M₇ := M₆ * (d * w + d * w * (M₆ + (2 * M₆ + 1) * ramseyNum ω N₇))
  refine ⟨h6, ?_⟩
  intro i hi
  by_contra hge
  push Not at hge
  let J := (I.erase i).filter (fun j => ∃ v ∈ part i, K ≤ ((part j).filter (G.Adj v)).card)
  have hKpos : 1 ≤ K := ramseyNum_pos ω s
  have hv_ex : ∀ j ∈ J, ∃ v ∈ part i, K ≤ ((part j).filter (G.Adj v)).card := fun j hj =>
    (Finset.mem_filter.mp hj).2
  let v_of (j : ℕ) : V :=
    if h : j ∈ J then Classical.choose (hv_ex j h) else
      Classical.choose (Finset.card_pos.mp (by
        have hc := coreV_card (h6.1.1.1.1.1.1.isCore i hi)
        have : 0 < d * w := by nlinarith
        omega : 0 < (coreV core i).card))
  have hv_mem : ∀ j ∈ J, v_of j ∈ part i := fun j hj => by
    simp only [v_of, hj, ↓reduceDIte]; exact (Classical.choose_spec (hv_ex j hj)).1
  have hv_deg : ∀ j ∈ J, K ≤ ((part j).filter (G.Adj (v_of j))).card := fun j hj => by
    simp only [v_of, hj, ↓reduceDIte]; exact (Classical.choose_spec (hv_ex j hj)).2
  let Vimg := J.image v_of
  have hJ_le : J.card ≤ M₆ * Vimg.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := v_of) (t := Vimg) (fun j hj => Finset.mem_image_of_mem _ hj)]
    calc ∑ u ∈ Vimg, (J.filter (fun j => v_of j = u)).card
        ≤ ∑ _u ∈ Vimg, M₆ := by
          apply Finset.sum_le_sum
          intro u hu
          obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.mp hu
          have huP : v_of j0 ∈ part i := hv_mem j0 hj0
          have huU : v_of j0 ∈ I.biUnion part := Finset.mem_biUnion.mpr ⟨i, hi, huP⟩
          have hsub : J.filter (fun j => v_of j = v_of j0) ⊆
              I.filter (fun j => v_of j0 ∉ part j ∧ ∃ z ∈ part j, G.Adj (v_of j0) z) := by
            intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjJ, hveq⟩
            rcases Finset.mem_erase.mp (Finset.mem_filter.mp hjJ).1 with ⟨hji, hjI⟩
            have hnot : v_of j0 ∉ part j := fun h =>
              Finset.disjoint_left.mp (h6.1.1.1.1.1.1.disj i hi j hjI hji.symm) huP h
            have hpos : 0 < ((part j).filter (G.Adj (v_of j0))).card := by
              rw [← hveq]; have := hv_deg j hjJ; omega
            obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
            exact Finset.mem_filter.mpr ⟨hjI, hnot, z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
          exact le_of_lt (lt_of_le_of_lt (Finset.card_le_card hsub) (h6.2 (v_of j0) huU))
      _ = M₆ * Vimg.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hVimg_ge : d * w + d * w * (M₆ + (2 * M₆ + 1) * ramseyNum ω N₇) ≤ Vimg.card := by
    have h1 : M₆ * (d * w + d * w * (M₆ + (2 * M₆ + 1) * ramseyNum ω N₇)) ≤ M₆ * Vimg.card :=
      le_trans hge hJ_le
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  let V₁ := Vimg \ coreV core i
  have hV₁_ge : d * w * (M₆ + (2 * M₆ + 1) * ramseyNum ω N₇) ≤ V₁.card := by
    have hCV := coreV_card (h6.1.1.1.1.1.1.isCore i hi)
    have hsdiff := Finset.card_sdiff_add_card_inter Vimg (coreV core i)
    have hinter : (Vimg ∩ coreV core i).card ≤ (coreV core i).card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [V₁] at *
    omega
  have hV₁_cover : V₁ ⊆ (coreV core i).biUnion (fun x => V₁.filter (G.Adj x)) := by
    intro u hu
    have huImg : u ∈ Vimg := (Finset.mem_sdiff.mp hu).1
    have hunotC : u ∉ coreV core i := (Finset.mem_sdiff.mp hu).2
    obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp huImg
    obtain ⟨⟨p, hp⟩, _⟩ := h6.1.1.1.1.1.1.mem_part i hi (v_of j) (Finset.mem_sdiff.mpr ⟨hv_mem j hjJ, hunotC⟩)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hp)
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩,
      Finset.mem_filter.mpr ⟨hu, G.adj_symm (Finset.mem_filter.mp hx).2⟩⟩
  have hex_x : ∃ x ∈ coreV core i, M₆ + (2 * M₆ + 1) * ramseyNum ω N₇ ≤ (V₁.filter (G.Adj x)).card := by
    by_contra hall
    push Not at hall
    have hlt : V₁.card < (coreV core i).card * (M₆ + (2 * M₆ + 1) * ramseyNum ω N₇) := by
      calc V₁.card ≤ ((coreV core i).biUnion (fun x => V₁.filter (G.Adj x))).card := Finset.card_le_card hV₁_cover
        _ ≤ ∑ x ∈ coreV core i, (V₁.filter (G.Adj x)).card := Finset.card_biUnion_le
        _ < ∑ _x ∈ coreV core i, (M₆ + (2 * M₆ + 1) * ramseyNum ω N₇) := by
            apply Finset.sum_lt_sum_of_nonempty
            · apply Finset.card_pos.mp
              rw [coreV_card (h6.1.1.1.1.1.1.isCore i hi)]; nlinarith
            · exact hall
        _ = (coreV core i).card * (M₆ + (2 * M₆ + 1) * ramseyNum ω N₇) := by
            rw [Finset.sum_const, smul_eq_mul]
    rw [coreV_card (h6.1.1.1.1.1.1.isCore i hi)] at hlt
    omega
  obtain ⟨x, hxCore, hx_ge⟩ := hex_x
  let V₂ := V₁.filter (G.Adj x)
  have hj_ex : ∀ u ∈ V₂, ∃ j ∈ J, v_of j = u := fun u hu =>
    Finset.mem_image.mp (Finset.sdiff_subset (Finset.filter_subset _ _ hu))
  let j_of (u : V) : ℕ := if h : u ∈ V₂ then Classical.choose (hj_ex u h) else 0
  have hj_mem : ∀ u ∈ V₂, j_of u ∈ J := fun u hu => by
    simp only [j_of, hu, ↓reduceDIte]; exact (Classical.choose_spec (hj_ex u hu)).1
  have hv_j_of : ∀ u ∈ V₂, v_of (j_of u) = u := fun u hu => by
    simp only [j_of, hu, ↓reduceDIte]; exact (Classical.choose_spec (hj_ex u hu)).2
  let J₂ := V₂.image j_of
  have hj_inj : Set.InjOn j_of (V₂ : Set V) := fun u₁ hu₁ u₂ hu₂ heq => by
    rw [← hv_j_of u₁ hu₁, ← hv_j_of u₂ hu₂, heq]
  have hJ₂_sub : J₂ ⊆ J := fun j hj => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj; exact hj_mem u hu
  have hJ₂_card : M₆ + (2 * M₆ + 1) * ramseyNum ω N₇ ≤ J₂.card := by
    rw [Finset.card_image_of_injOn hj_inj]; exact hx_ge
  have hv_inj_J₂ : Set.InjOn v_of (J₂ : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hj₂
    rw [hv_j_of u₁ hu₁, hv_j_of u₂ hu₂] at heq
    rw [heq]
  have hv_adj_x : ∀ j ∈ J₂, G.Adj x (v_of j) := by
    intro j hj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    rw [hv_j_of u hu]
    exact (Finset.mem_filter.mp hu).2
  have hv_notCore : ∀ j ∈ J₂, v_of j ∉ coreV core i := by
    intro j hj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    rw [hv_j_of u hu]
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
  have hxP : x ∈ part i := h6.1.1.1.1.1.1.core_sub i hi hxCore
  have hxU : x ∈ I.biUnion part := Finset.mem_biUnion.mpr ⟨i, hi, hxP⟩
  let Jx := I.filter (fun j => x ∉ part j ∧ ∃ z ∈ part j, G.Adj x z)
  have hJx_lt : Jx.card < M₆ := h6.2 x hxU
  let J₃ := J₂ \ Jx
  have hJ₃_ge : (2 * M₆ + 1) * ramseyNum ω N₇ ≤ J₃.card := by
    have := Finset.card_sdiff_add_card_inter J₂ Jx
    have hinter : (J₂ ∩ Jx).card ≤ Jx.card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [J₃] at *
    omega
  have hx_noPart : ∀ j ∈ J₃, ∀ z ∈ part j, ¬ G.Adj x z := by
    intro j hj z hz hadj
    have hjJ := hJ₂_sub (Finset.sdiff_subset hj)
    rcases Finset.mem_erase.mp (Finset.mem_filter.mp hjJ).1 with ⟨hji, hjI⟩
    have hxnot : x ∉ part j := fun h =>
      Finset.disjoint_left.mp (h6.1.1.1.1.1.1.disj i hi j hjI hji.symm) hxP h
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hjI, hxnot, z, hz, hadj⟩)
  let Rv (j₁ j₂ : ℕ) : Prop := ∃ z ∈ part j₂, G.Adj (v_of j₁) z
  have hout_v : ∀ j₁ ∈ J₃, ((J₃.erase j₁).filter (Rv j₁)).card ≤ M₆ := by
    intro j₁ hj₁
    have hvP : v_of j₁ ∈ part i := hv_mem j₁ (hJ₂_sub (Finset.sdiff_subset hj₁))
    have hvU : v_of j₁ ∈ I.biUnion part := Finset.mem_biUnion.mpr ⟨i, hi, hvP⟩
    have hsub : (J₃.erase j₁).filter (Rv j₁) ⊆
        I.filter (fun j₂ => v_of j₁ ∉ part j₂ ∧ ∃ z ∈ part j₂, G.Adj (v_of j₁) z) := by
      intro j₂ hj₂
      rcases Finset.mem_filter.mp hj₂ with ⟨hj₂', hR⟩
      have hj₂J := hJ₂_sub (Finset.sdiff_subset (Finset.erase_subset _ _ hj₂'))
      rcases Finset.mem_erase.mp (Finset.mem_filter.mp hj₂J).1 with ⟨hj₂i, hj₂I⟩
      have hnot : v_of j₁ ∉ part j₂ := fun h =>
        Finset.disjoint_left.mp (h6.1.1.1.1.1.1.disj i hi j₂ hj₂I hj₂i.symm) hvP h
      exact Finset.mem_filter.mpr ⟨hj₂I, hnot, hR⟩
    exact le_of_lt (lt_of_le_of_lt (Finset.card_le_card hsub) (h6.2 (v_of j₁) hvU))
  obtain ⟨colv, hcolv⟩ := digraph_partition J₃ Rv hout_v
  obtain ⟨c0, hc0⟩ := exists_fiber_ge (Nat.succ_pos _) J₃ colv hJ₃_ge
  let J₄ := J₃.filter (fun j => colv j = c0)
  have hJ₄_J₃ : J₄ ⊆ J₃ := Finset.filter_subset _ _
  have hJ₄_J₂ : J₄ ⊆ J₂ := hJ₄_J₃.trans Finset.sdiff_subset
  let Vimg4 := J₄.image v_of
  have hVimg4_ge : ramseyNum ω N₇ ≤ Vimg4.card := by
    rw [Finset.card_image_of_injOn (hv_inj_J₂.mono hJ₄_J₂)]; exact hc0
  obtain ⟨Y, hYsub, hYcard, hYindep⟩ := exists_indep_in_nbrhd G hωG (v := x) (S := Vimg4)
    (fun u hu => by obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu; exact hv_adj_x j (hJ₄_J₂ hj)) hVimg4_ge
  have hg_ex : ∀ p : Fin N₇, ∃ j ∈ J₄, v_of j = ((Y.equivFinOfCardEq hYcard).symm p).1 := fun p =>
    Finset.mem_image.mp (hYsub ((Y.equivFinOfCardEq hYcard).symm p).2)
  choose g hgJ₄ hgv using hg_ex
  have hg_inj : Function.Injective g := fun p q heq =>
    ((Y.equivFinOfCardEq hYcard).symm).injective (Subtype.ext (by rw [← hgv p, ← hgv q, heq]))
  have hgI : ∀ p, g p ∈ I := fun p =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp (hJ₂_sub (hJ₄_J₂ (hgJ₄ p)))).1).2
  have hg_nei : ∀ p, g p ≠ i := fun p =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp (hJ₂_sub (hJ₄_J₂ (hgJ₄ p)))).1).1
  have hZ_ex : ∀ p : Fin N₇, ∃ Z ⊆ (part (g p)).filter (G.Adj (v_of (g p))),
      Z.card = s ∧ G.IsIndepSet (Z : Set V) := fun p =>
    exists_indep_in_nbrhd G hωG (v := v_of (g p)) (S := (part (g p)).filter (G.Adj (v_of (g p))))
      (fun z hz => (Finset.mem_filter.mp hz).2)
      (hv_deg (g p) (hJ₂_sub (hJ₄_J₂ (hgJ₄ p))))
  choose Z hZsub hZcard hZindep using hZ_ex
  let RZ (p q : Fin N₇) : Prop := ∃ z ∈ Z p, ∃ z' ∈ part (g q), G.Adj z z'
  have hout_Z : ∀ p ∈ (Finset.univ : Finset (Fin N₇)),
      (((Finset.univ : Finset (Fin N₇)).erase p).filter (RZ p)).card ≤ s * M₆ := by
    intro p _
    have hsub : ((Finset.univ : Finset (Fin N₇)).erase p).filter (RZ p) ⊆
        (Z p).biUnion (fun z => ((Finset.univ : Finset (Fin N₇)).erase p).filter (fun q => ∃ z' ∈ part (g q), G.Adj z z')) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq', z, hzZ, z', hz'P, hadj⟩
      exact Finset.mem_biUnion.mpr ⟨z, hzZ, Finset.mem_filter.mpr ⟨hq', z', hz'P, hadj⟩⟩
    calc (((Finset.univ : Finset (Fin N₇)).erase p).filter (RZ p)).card
        ≤ ∑ z ∈ Z p, (((Finset.univ : Finset (Fin N₇)).erase p).filter (fun q => ∃ z' ∈ part (g q), G.Adj z z')).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Z p, M₆ := by
          apply Finset.sum_le_sum
          intro z hzZ
          have hzP : z ∈ part (g p) := (Finset.mem_filter.mp (hZsub p hzZ)).1
          have hzU : z ∈ I.biUnion part := Finset.mem_biUnion.mpr ⟨g p, hgI p, hzP⟩
          have himg_sub : (((Finset.univ : Finset (Fin N₇)).erase p).filter (fun q => ∃ z' ∈ part (g q), G.Adj z z')).image g ⊆
              I.filter (fun j => z ∉ part j ∧ ∃ z' ∈ part j, G.Adj z z') := by
            intro j hj
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
            rcases Finset.mem_filter.mp hq with ⟨hq', hRz⟩
            have hqp : q ≠ p := (Finset.mem_erase.mp hq').1
            have hznot : z ∉ part (g q) := fun h =>
              Finset.disjoint_left.mp (h6.1.1.1.1.1.1.disj (g p) (hgI p) (g q) (hgI q) (fun h => hqp (hg_inj h.symm))) hzP h
            exact Finset.mem_filter.mpr ⟨hgI q, hznot, hRz⟩
          have hcard_eq : ((((Finset.univ : Finset (Fin N₇)).erase p).filter (fun q => ∃ z' ∈ part (g q), G.Adj z z')).image g).card =
              (((Finset.univ : Finset (Fin N₇)).erase p).filter (fun q => ∃ z' ∈ part (g q), G.Adj z z')).card :=
            Finset.card_image_of_injective _ hg_inj
          rw [← hcard_eq]
          exact le_of_lt (lt_of_le_of_lt (Finset.card_le_card himg_sub) (h6.2 z hzU))
      _ = s * M₆ := by rw [Finset.sum_const, hZcard p, smul_eq_mul]
  obtain ⟨colZ, hcolZ⟩ := digraph_partition (Finset.univ : Finset (Fin N₇)) RZ hout_Z
  obtain ⟨cZ, hcZ⟩ := exists_fiber_ge (Nat.succ_pos _) (Finset.univ : Finset (Fin N₇)) colZ (by
    rw [Finset.card_univ, Fintype.card_fin]; dsimp [N₇]; ring_nf; exact le_refl _)
  obtain ⟨Sfin, hSfin_sub, hSfin_card⟩ := Finset.exists_subset_card_eq hcZ
  let h : Fin s → Fin N₇ := fun ℓ => ((Sfin.equivFinOfCardEq hSfin_card).symm ℓ).1
  have hh_inj : Function.Injective h := fun ℓ m heq =>
    ((Sfin.equivFinOfCardEq hSfin_card).symm).injective (Subtype.ext heq)
  have hh_col : ∀ ℓ, colZ (h ℓ) = cZ := fun ℓ =>
    (Finset.mem_filter.mp (hSfin_sub ((Sfin.equivFinOfCardEq hSfin_card).symm ℓ).2)).2
  let zfun (ℓ r : Fin s) : V := ((Z (h ℓ)).equivFinOfCardEq (hZcard (h ℓ))).symm r |>.1
  have hz_mem : ∀ ℓ r, zfun ℓ r ∈ Z (h ℓ) := fun ℓ r =>
    (((Z (h ℓ)).equivFinOfCardEq (hZcard (h ℓ))).symm r).2
  have hz_part : ∀ ℓ r, zfun ℓ r ∈ part (g (h ℓ)) := fun ℓ r =>
    (Finset.mem_filter.mp (hZsub (h ℓ) (hz_mem ℓ r))).1
  apply hnoT
  apply radTwoTree_emb_of_witness G x (fun ℓ => v_of (g (h ℓ))) zfun
  · intro ℓ; exact hv_adj_x (g (h ℓ)) (hJ₄_J₂ (hgJ₄ (h ℓ)))
  · intro ℓ r; exact hx_noPart (g (h ℓ)) (hJ₄_J₃ (hgJ₄ (h ℓ))) _ (hz_part ℓ r)
  · intro ℓ r heq
    exact Finset.disjoint_left.mp (h6.1.1.1.1.1.1.disj i hi (g (h ℓ)) (hgI (h ℓ)) (hg_nei (h ℓ)).symm)
      hxP (heq ▸ hz_part ℓ r)
  · intro ℓ ℓ' hℓℓ'
    have hne : v_of (g (h ℓ)) ≠ v_of (g (h ℓ')) := fun heq =>
      hℓℓ' (hh_inj (hg_inj (hv_inj_J₂ (hJ₄_J₂ (hgJ₄ (h ℓ))) (hJ₄_J₂ (hgJ₄ (h ℓ'))) heq)))
    exact ⟨hne, hYindep (hgv (h ℓ) ▸ ((Y.equivFinOfCardEq hYcard).symm (h ℓ)).2)
      (hgv (h ℓ') ▸ ((Y.equivFinOfCardEq hYcard).symm (h ℓ')).2) hne⟩
  · intro ℓ r; exact (Finset.mem_filter.mp (hZsub (h ℓ) (hz_mem ℓ r))).2
  · intro ℓ ℓ' r hℓℓ' hadj
    have hceq : colv (g (h ℓ)) = colv (g (h ℓ')) :=
      ((Finset.mem_filter.mp (hgJ₄ (h ℓ))).2).trans ((Finset.mem_filter.mp (hgJ₄ (h ℓ'))).2).symm
    exact (hcolv (g (h ℓ)) (hJ₄_J₃ (hgJ₄ (h ℓ))) (g (h ℓ')) (hJ₄_J₃ (hgJ₄ (h ℓ')))
      (fun heq => hℓℓ' (hh_inj (hg_inj heq))) hceq).1 ⟨zfun ℓ' r, hz_part ℓ' r, hadj⟩
  · intro ℓ r r' hrr'
    have hne : zfun ℓ r ≠ zfun ℓ r' := fun heq =>
      hrr' (((Z (h ℓ)).equivFinOfCardEq (hZcard (h ℓ))).symm.injective (Subtype.ext heq))
    exact ⟨hne, hZindep (h ℓ) (hz_mem ℓ r) (hz_mem ℓ r') hne⟩
  · intro ℓ ℓ' r r' hℓℓ'
    have hne : zfun ℓ r ≠ zfun ℓ' r' := fun heq =>
      Finset.disjoint_left.mp (h6.1.1.1.1.1.1.disj _ (hgI (h ℓ)) _ (hgI (h ℓ'))
        (fun h => hℓℓ' (hh_inj (hg_inj h)))) (hz_part ℓ r) (heq ▸ hz_part ℓ' r')
    refine ⟨hne, fun hadj => ?_⟩
    exact (hcolZ (h ℓ) (Finset.mem_univ _) (h ℓ') (Finset.mem_univ _) (fun heq => hℓℓ' (hh_inj heq))
      ((hh_col ℓ).trans (hh_col ℓ').symm)).1 ⟨zfun ℓ r, hz_mem ℓ r, zfun ℓ' r', hz_part ℓ' r', hadj⟩

/-! #### Closing the 8-stage hierarchy: coloring `I.biUnion part` from a template sequence -/

private lemma colorable_of_is7Nice {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s w d a a' b M₄ M₆ K M₇ C : ℕ}
    {I : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h7 : Is7Nice G s w d a a' b M₄ M₆ K M₇ I core part)
    (hcolP : ∀ i ∈ I, (G.induce ((part i) : Set V)).Colorable C) :
    (G.induce ((I.biUnion part : Finset V) : Set V)).Colorable
      ((2 * M₇ + 1) * (C * (M₆ * K + 1))) := by
  classical
  let R₇ (i j : ℕ) : Prop := ∃ v ∈ part i, K ≤ ((part j).filter (G.Adj v)).card
  obtain ⟨col, hcol⟩ := digraph_partition I R₇ (fun i hi => le_of_lt (h7.2 i hi))
  have hUsub : I.biUnion part ⊆ (Finset.univ : Finset (Fin (2 * M₇ + 1))).biUnion
      (fun c => (I.filter (fun i => col i = c)).biUnion part) := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨col i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩, hvi⟩⟩
  apply colorable_induce_mono G hUsub
  apply colorable_induce_biUnion_fin G (fun c => (I.filter (fun i => col i = c)).biUnion part)
  intro c
  let Ic := I.filter (fun i => col i = c)
  have hIc_sub : Ic ⊆ I := Finset.filter_subset _ _
  have h6c : Is6Nice G s w d a a' b M₄ M₆ Ic core part := h7.1.mono hIc_sub
  apply colorable_induce_biUnion_of_bounded_cross_deg G Ic part
    (fun i hi j hj => h6c.1.1.1.1.1.1.disj i hi j hj)
    (fun i hi => hcolP i (hIc_sub hi))
  intro i hi v hvi
  let Uc := Ic.biUnion part
  have hvUc : v ∈ Uc := Finset.mem_biUnion.mpr ⟨i, hi, hvi⟩
  let Jv := Ic.filter (fun j => v ∉ part j ∧ ∃ u ∈ part j, G.Adj v u)
  have hJv_lt : Jv.card < M₆ := h6c.2 v hvUc
  have hsub : (Uc \ part i).filter (G.Adj v) ⊆ Jv.biUnion (fun j => (part j).filter (G.Adj v)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huDiff, hadj⟩
    rcases Finset.mem_sdiff.mp huDiff with ⟨huUc, hunotPi⟩
    obtain ⟨j, hjIc, huj⟩ := Finset.mem_biUnion.mp huUc
    have hji : j ≠ i := fun h => hunotPi (h ▸ huj)
    have hvnotPj : v ∉ part j := fun h =>
      Finset.disjoint_left.mp (h6c.1.1.1.1.1.1.disj i hi j hjIc hji.symm) hvi h
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hjIc, hvnotPj, u, huj, hadj⟩,
      Finset.mem_filter.mpr ⟨huj, hadj⟩⟩
  have hle : ((Uc \ part i).filter (G.Adj v)).card ≤ M₆ * K := by
    calc ((Uc \ part i).filter (G.Adj v)).card
        ≤ ∑ j ∈ Jv, ((part j).filter (G.Adj v)).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Jv, K := by
          apply Finset.sum_le_sum
          intro j hj
          have hjIc : j ∈ Ic := (Finset.mem_filter.mp hj).1
          have hvnotPj : v ∉ part j := (Finset.mem_filter.mp hj).2.1
          have hji : j ≠ i := fun h => hvnotPj (h ▸ hvi)
          have hceq : col i = col j :=
            ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hjIc).2).symm
          have hnoR := (hcol i (hIc_sub hi) j (hIc_sub hjIc) hji.symm hceq).1
          by_contra hgt
          push Not at hgt
          exact hnoR ⟨v, hvi, le_of_lt hgt⟩
      _ = Jv.card * K := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M₆ * K := Nat.mul_le_mul_right _ (le_of_lt hJv_lt)
  dsimp only [Uc] at hle
  omega

private lemma colorable_of_is1Nice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s ω w d a a' b C : ℕ}
    (hs : 2 ≤ s) (hw : 1 ≤ w) (hd : 2 ≤ d) (ha : 1 ≤ a) (has : s ≤ a)
    (hwb : b + a' ≤ w) (ha' : s * (s + 1) * a + 1 ≤ a') (hb : s * (s + 1) * a + s ≤ b)
    (hw2 : (s ^ 2 + 1) * a' + s ≤ w)
    (hnoT : ¬ SimpleGraph.IsIndContained (RadTwoTree s) G) (hωG : G.cliqueNum ≤ ω)
    {I : Finset ℕ} {core : ℕ → Fin d → Finset V} {part : ℕ → Finset V}
    (h1 : Is1Nice G w d a b I core part)
    (hcolP : ∀ i ∈ I, (G.induce ((part i) : Set V)).Colorable C) :
    let M₄ := s + ramseyNum ω s
    let M₆ := M₄ + (2 * M₄ + 1) * ramseyNum ω s
    let K := ramseyNum ω s
    let M₇ := M₆ * (d * w + d * w * (M₆ + (2 * M₆ + 1) * ramseyNum ω (s * (2 * s * M₆ + 1))))
    (G.induce ((I.biUnion part : Finset V) : Set V)).Colorable
      ((2 * (d * w * s) + 1) * ((2 * (d * w * M₄) + 1) * ((2 * M₇ + 1) * (C * (M₆ * K + 1))))) := by
  classical
  dsimp only
  let M₄ := s + ramseyNum ω s
  let M₆ := M₄ + (2 * M₄ + 1) * ramseyNum ω s
  let K := ramseyNum ω s
  let M₇ := M₆ * (d * w + d * w * (M₆ + (2 * M₆ + 1) * ramseyNum ω (s * (2 * s * M₆ + 1))))
  have hM₆_pos : 1 ≤ M₆ := by
    have := ramseyNum_pos ω s; dsimp [M₆, M₄]; omega
  -- Step 1 → 2
  have h2 : Is2Nice G s w d a a' b I core part :=
    is2Nice_of_is1Nice G hs hd hwb ha' hb hnoT h1
  -- Step 2 → 3 via digraph partition
  let R₃ (i j : ℕ) : Prop := ∃ u ∈ coreV core i, ∃ p : Fin d, a' ≤ ((core j p).filter (G.Adj u)).card
  have hout3 : ∀ i ∈ I, ((I.erase i).filter (R₃ i)).card ≤ d * w * s := by
    intro i hi
    have hsub : (I.erase i).filter (R₃ i) ⊆ (coreV core i).biUnion (fun u =>
        I.filter (fun j => u ∉ coreV core j ∧ ∃ p : Fin d, a' ≤ ((core j p).filter (G.Adj u)).card)) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hj', u, huC, p, hp⟩
      rcases Finset.mem_erase.mp hj' with ⟨hji, hjI⟩
      have hunot : u ∉ coreV core j := fun h =>
        Finset.disjoint_left.mp (h1.1.disj i hi j hjI hji.symm)
          (h1.1.core_sub i hi huC) (h1.1.core_sub j hjI h)
      exact Finset.mem_biUnion.mpr ⟨u, huC, Finset.mem_filter.mpr ⟨hjI, hunot, p, hp⟩⟩
    calc ((I.erase i).filter (R₃ i)).card
        ≤ ∑ u ∈ coreV core i, (I.filter (fun j => u ∉ coreV core j ∧ ∃ p, a' ≤ ((core j p).filter (G.Adj u)).card)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ coreV core i, s := by
          apply Finset.sum_le_sum
          intro u hu
          have huU : u ∈ I.biUnion part := Finset.mem_biUnion.mpr ⟨i, hi, h1.1.core_sub i hi hu⟩
          exact le_of_lt (h2.2 u huU)
      _ = d * w * s := by rw [Finset.sum_const, coreV_card (h1.1.isCore i hi), smul_eq_mul]
  obtain ⟨col3, hcol3⟩ := digraph_partition I R₃ hout3
  have hUsub3 : I.biUnion part ⊆ (Finset.univ : Finset (Fin (2 * (d * w * s) + 1))).biUnion
      (fun c => (I.filter (fun i => col3 i = c)).biUnion part) := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨col3 i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩, hvi⟩⟩
  apply colorable_induce_mono G hUsub3
  apply colorable_induce_biUnion_fin G (fun c => (I.filter (fun i => col3 i = c)).biUnion part)
  intro c3
  let I₃ := I.filter (fun i => col3 i = c3)
  have hI₃_sub : I₃ ⊆ I := Finset.filter_subset _ _
  have h3 : Is3Nice G s w d a a' b I₃ core part := by
    refine ⟨h2.mono hI₃_sub, ?_⟩
    intro i hi j hj hij u hu p
    have hceq : col3 i = col3 j := ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2).symm
    have hnoR := (hcol3 i (hI₃_sub hi) j (hI₃_sub hj) hij hceq).1
    by_contra hge
    push Not at hge
    exact hnoR ⟨u, hu, p, hge⟩
  -- Step 3 → 4
  have h4 : Is4Nice G s w d a a' b M₄ I₃ core part :=
    is4Nice_of_is3Nice G hs hd hw2 hnoT hωG h3
  -- Step 4 → 5 via digraph partition
  let R₅ (i j : ℕ) : Prop := ∃ u ∈ coreV core i, ∃ v ∈ coreV core j, G.Adj u v
  have hout5 : ∀ i ∈ I₃, ((I₃.erase i).filter (R₅ i)).card ≤ d * w * M₄ := by
    intro i hi
    have hsub : (I₃.erase i).filter (R₅ i) ⊆ (coreV core i).biUnion (fun u =>
        I₃.filter (fun j => u ∉ part j ∧ ∃ v ∈ coreV core j, G.Adj u v)) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hj', u, huC, v, hvC, hadj⟩
      rcases Finset.mem_erase.mp hj' with ⟨hji, hjI⟩
      have hunot : u ∉ part j := fun h =>
        Finset.disjoint_left.mp (h3.1.1.1.disj i hi j hjI hji.symm)
          (h3.1.1.1.core_sub i hi huC) h
      exact Finset.mem_biUnion.mpr ⟨u, huC, Finset.mem_filter.mpr ⟨hjI, hunot, v, hvC, hadj⟩⟩
    calc ((I₃.erase i).filter (R₅ i)).card
        ≤ ∑ u ∈ coreV core i, (I₃.filter (fun j => u ∉ part j ∧ ∃ v ∈ coreV core j, G.Adj u v)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ coreV core i, M₄ := by
          apply Finset.sum_le_sum
          intro u hu
          have huU : u ∈ I₃.biUnion part := Finset.mem_biUnion.mpr ⟨i, hi, h3.1.1.1.core_sub i hi hu⟩
          exact le_of_lt (h4.2 u huU)
      _ = d * w * M₄ := by rw [Finset.sum_const, coreV_card (h3.1.1.1.isCore i hi), smul_eq_mul]
  obtain ⟨col5, hcol5⟩ := digraph_partition I₃ R₅ hout5
  have hUsub5 : I₃.biUnion part ⊆ (Finset.univ : Finset (Fin (2 * (d * w * M₄) + 1))).biUnion
      (fun c => (I₃.filter (fun i => col5 i = c)).biUnion part) := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨col5 i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩, hvi⟩⟩
  apply colorable_induce_mono G hUsub5
  apply colorable_induce_biUnion_fin G (fun c => (I₃.filter (fun i => col5 i = c)).biUnion part)
  intro c5
  let I₅ := I₃.filter (fun i => col5 i = c5)
  have hI₅_sub : I₅ ⊆ I₃ := Finset.filter_subset _ _
  have h5 : Is5Nice G s w d a a' b M₄ I₅ core part := by
    refine ⟨h4.mono hI₅_sub, ?_⟩
    intro i hi j hj hij u hu v hv hadj
    have hceq : col5 i = col5 j := ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2).symm
    exact (hcol5 i (hI₅_sub hi) j (hI₅_sub hj) hij hceq).1 ⟨u, hu, v, hv, hadj⟩
  -- Step 5 → 6 → 7 → 8
  have h6 : Is6Nice G s w d a a' b M₄ M₆ I₅ core part :=
    is6Nice_of_is5Nice G has hnoT hωG h5
  have h7 : Is7Nice G s w d a a' b M₄ M₆ K M₇ I₅ core part :=
    is7Nice_of_is6Nice G hs hw (by omega) ha hM₆_pos hnoT hωG h6
  exact colorable_of_is7Nice G h7 (fun i hi => hcolP i (hI₃_sub (hI₅_sub hi)))

/-! #### Upward induction on `d ≥ 2` -/

private theorem exists_colorable_bound_no_stableCore (s ω : ℕ) (hs : 2 ≤ s) (hω : 1 ≤ ω) :
    ∀ d : ℕ, 2 ≤ d → ∀ t : ℕ, 1 ≤ t →
      ∃ F : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        ¬ SimpleGraph.IsIndContained (RadTwoTree s) G →
        G.cliqueNum ≤ ω →
        ¬ HasStableCore G t d →
        G.Colorable F := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    intro t ht
    exact colorable_of_no_stableCore_two s ω t hs hω ht
  | succ d hd ih =>
    intro t ht
    let a := max s t
    let a' := s * (s + 1) * a + 1
    let b := s * (s + 1) * a + s
    let w := max (t * b + a') ((s ^ 2 + 1) * a' + s)
    have ha_s : s ≤ a := le_max_left s t
    have ha_t : t ≤ a := le_max_right s t
    have ha_pos : 1 ≤ a := by omega
    have hb_pos : 1 ≤ b := by dsimp only [b]; omega
    have hw_tb : t * b ≤ w := le_trans (Nat.le_add_right _ _) (le_max_left _ _)
    have hw_ba' : b + a' ≤ w := by
      have hbt : b ≤ t * b := Nat.le_mul_of_pos_left b (by omega)
      exact le_trans (by omega) (le_max_left _ _)
    have hw_2 : (s ^ 2 + 1) * a' + s ≤ w := le_max_right _ _
    have hw_pos : 1 ≤ w := by omega
    obtain ⟨Fdw, hFdw⟩ := ih w hw_pos
    obtain ⟨Fdt, hFdt⟩ := ih t ht
    let C := d + d * (w.choose t * Fdt)
    let M₄ := s + ramseyNum ω s
    let M₆ := M₄ + (2 * M₄ + 1) * ramseyNum ω s
    let K := ramseyNum ω s
    let M₇ := M₆ * (d * w + d * w * (M₆ + (2 * M₆ + 1) * ramseyNum ω (s * (2 * s * M₆ + 1))))
    let F₁ := (2 * (d * w * s) + 1) * ((2 * (d * w * M₄) + 1) * ((2 * M₇ + 1) * (C * (M₆ * K + 1))))
    let R₁ := ramseyNum (ω + 1) t
    refine ⟨Fdw + (2 * R₁ + 1) * F₁, ?_⟩
    intro V _ _ G _ hnoT hωG hnoCore
    classical
    obtain ⟨I, core, part, _, _, hseq, hnoRem⟩ :=
      greedy_template_seq G (w := w) (d := d) (a := a) (b := b) hw_pos (by omega) (Finset.univ : Finset V) 0
    let U := I.biUnion part
    have hcolRem : (G.induce (((Finset.univ : Finset V) \ U : Finset V) : Set V)).Colorable Fdw := by
      apply hFdw (G.induce (((Finset.univ : Finset V) \ U : Finset V) : Set V))
      · rintro ⟨e⟩; exact hnoT ⟨(Embedding.induce _).comp e⟩
      · exact (cliqueNum_induce_le _).trans hωG
      · exact not_hasStableCore_induce_of_not_in G hnoRem
    have hcolP : ∀ i ∈ I, (G.induce ((part i) : Set V)).Colorable C := fun i hi =>
      part_colorable G hnoT hωG hnoCore (fun H _ h1 h2 h3 => hFdt H h1 h2 h3) ha_t hseq hi
    -- Step 0 → 1 via digraph partition
    let B (i : ℕ) : Finset V := (U \ coreV core i).filter (fun v =>
      ∀ q : Fin d, ((core i q).filter (fun u => ¬ G.Adj v u)).card < b)
    have hB_lt : ∀ i ∈ I, (B i).card < R₁ := by
      intro i hi
      by_contra hge
      push Not at hge
      obtain ⟨S, hSB, hSc, hSind⟩ := exists_indep_of_cliqueNum_le G hωG hge
      have hcomm_ge : ∀ q : Fin d, t ≤ ((core i q).filter (fun u => ∀ v ∈ S, G.Adj v u)).card := by
        intro q
        let nonAdj := S.biUnion (fun v => (core i q).filter (fun u => ¬ G.Adj v u))
        have hnonAdj_le : nonAdj.card ≤ t * (b - 1) := by
          calc nonAdj.card ≤ ∑ v ∈ S, ((core i q).filter (fun u => ¬ G.Adj v u)).card := Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ S, (b - 1) := by
                apply Finset.sum_le_sum
                intro v hv
                have hvB := (Finset.mem_filter.mp (hSB hv)).2 q
                omega
            _ = t * (b - 1) := by rw [Finset.sum_const, hSc, smul_eq_mul]
        have hcompl_sub : core i q \ nonAdj ⊆ (core i q).filter (fun u => ∀ v ∈ S, G.Adj v u) := by
          intro u hu
          rcases Finset.mem_sdiff.mp hu with ⟨huq, hunot⟩
          refine Finset.mem_filter.mpr ⟨huq, fun v hv => ?_⟩
          by_contra hna
          exact hunot (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨huq, hna⟩⟩)
        have hsdiff := Finset.card_sdiff_add_card_inter (core i q) nonAdj
        have hinter : (core i q ∩ nonAdj).card ≤ nonAdj.card := Finset.card_le_card Finset.inter_subset_right
        have hqcard : (core i q).card = w := (hseq.isCore i hi).1 q
        have hle := Finset.card_le_card hcompl_sub
        have htb : t * (b - 1) + t = t * b := by
          cases hb' : b with
          | zero => omega
          | succ b' => simp [Nat.mul_succ]
        omega
      have hex_sub : ∀ q : Fin d, ∃ Aq ⊆ (core i q).filter (fun u => ∀ v ∈ S, G.Adj v u), Aq.card = t :=
        fun q => Finset.exists_subset_card_eq (hcomm_ge q)
      choose A' hA'sub hA'card using hex_sub
      refine hnoCore ⟨Fin.cons S A', ?_, ?_, ?_⟩
      · intro r
        refine Fin.cases ?_ ?_ r
        · simpa using hSc
        · intro q; simpa using hA'card q
      · intro r
        refine Fin.cases ?_ ?_ r
        · simpa using hSind
        · intro q u hu v hv huv hadj
          exact (hseq.isCore i hi).2.1 q (Finset.filter_subset _ _ (hA'sub q hu))
            (Finset.filter_subset _ _ (hA'sub q hv)) huv hadj
      · intro r₁ r₂
        refine Fin.cases ?_ (fun q₁ => ?_) r₁
        · refine Fin.cases (fun h => (h rfl).elim) (fun q₂ _ u hu v hv => ?_) r₂
          simp only [Fin.cons_zero, Fin.cons_succ] at hu hv
          exact (Finset.mem_filter.mp (hA'sub q₂ hv)).2 u hu
        · refine Fin.cases ?_ (fun q₂ hr₁₂ u hu v hv => ?_) r₂
          · intro _ u hu v hv
            simp only [Fin.cons_zero, Fin.cons_succ] at hu hv
            exact G.adj_symm ((Finset.mem_filter.mp (hA'sub q₁ hu)).2 v hv)
          · simp only [Fin.cons_succ] at hu hv
            exact (hseq.isCore i hi).2.2 q₁ q₂ (fun h => hr₁₂ (congrArg Fin.succ h))
              u (Finset.filter_subset _ _ (hA'sub q₁ hu))
              v (Finset.filter_subset _ _ (hA'sub q₂ hv))
    let R₁rel (i j : ℕ) : Prop := ∃ v ∈ part j, v ∈ B i
    have hout1 : ∀ i ∈ I, ((I.erase i).filter (R₁rel i)).card ≤ R₁ := by
      intro i hi
      let J₁ := (I.erase i).filter (R₁rel i)
      rcases J₁.eq_empty_or_nonempty with hJ₁e | ⟨j0, hj0⟩
      · change J₁.card ≤ R₁
        rw [hJ₁e]
        simp
      · have hv_ex : ∀ j ∈ J₁, ∃ v ∈ part j, v ∈ B i := fun j hj => (Finset.mem_filter.mp hj).2
        choose f hfP hfB using hv_ex
        have hcard_le : J₁.card ≤ (B i).card := by
          apply Finset.card_le_card_of_injOn (fun j => if h : j ∈ J₁ then f j h else f j0 hj0)
          · intro j hj
            have hj' : j ∈ J₁ := Finset.mem_coe.mp hj
            simp only [hj', ↓reduceDIte]
            exact Finset.mem_coe.mpr (hfB j hj')
          · intro j₁ hj₁ j₂ hj₂ heq
            have hj₁' : j₁ ∈ J₁ := Finset.mem_coe.mp hj₁
            have hj₂' : j₂ ∈ J₁ := Finset.mem_coe.mp hj₂
            simp only [hj₁', hj₂', ↓reduceDIte] at heq
            by_contra hne
            exact Finset.disjoint_left.mp
              (hseq.disj j₁ (Finset.mem_erase.mp (Finset.mem_filter.mp hj₁').1).2
                j₂ (Finset.mem_erase.mp (Finset.mem_filter.mp hj₂').1).2 hne)
              (hfP j₁ hj₁') (heq ▸ hfP j₂ hj₂')
        exact le_of_lt (lt_of_le_of_lt hcard_le (hB_lt i hi))
    obtain ⟨col1, hcol1⟩ := digraph_partition I R₁rel hout1
    have hUsub1 : U ⊆ (Finset.univ : Finset (Fin (2 * R₁ + 1))).biUnion
        (fun c => (I.filter (fun i => col1 i = c)).biUnion part) := by
      intro v hv
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨col1 i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩, hvi⟩⟩
    have hcolU : (G.induce (U : Set V)).Colorable ((2 * R₁ + 1) * F₁) := by
      apply colorable_induce_mono G hUsub1
      apply colorable_induce_biUnion_fin G (fun c => (I.filter (fun i => col1 i = c)).biUnion part)
      intro c1
      let I₁ := I.filter (fun i => col1 i = c1)
      have hI₁_sub : I₁ ⊆ I := Finset.filter_subset _ _
      have h1 : Is1Nice G w d a b I₁ core part := by
        refine ⟨hseq.mono hI₁_sub, ?_⟩
        intro i hi v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvU₁, hvnotC⟩
        obtain ⟨j, hjI₁, hvPj⟩ := Finset.mem_biUnion.mp hvU₁
        by_cases hij : i = j
        · subst hij
          exact (hseq.mem_part i (hI₁_sub hi) v (Finset.mem_sdiff.mpr ⟨hvPj, hvnotC⟩)).2
        · by_contra hall
          push Not at hall
          have hvU : v ∈ U := Finset.mem_biUnion.mpr ⟨j, hI₁_sub hjI₁, hvPj⟩
          have hvBi : v ∈ B i := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvU, hvnotC⟩, hall⟩
          have hceq : col1 i = col1 j :=
            ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hjI₁).2).symm
          exact (hcol1 i (hI₁_sub hi) j (hI₁_sub hjI₁) hij hceq).1 ⟨v, hvPj, hvBi⟩
      exact colorable_of_is1Nice G hs hw_pos hd ha_pos ha_s hw_ba' (le_refl _) (le_refl _) hw_2
        hnoT hωG h1 (fun i hi => hcolP i (hI₁_sub hi))
    have huniv : (Finset.univ : Finset V) ⊆ ((Finset.univ : Finset V) \ U) ∪ U := by
      intro v hv
      by_cases hvU : v ∈ U
      · exact Finset.mem_union_right _ hvU
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvU⟩)
    exact colorable_of_induce_univ G
      (colorable_induce_mono G huniv (colorable_induce_union G hcolRem hcolU))

end TemplateInduction

/--
**Trees of radius two (Kierstead–Penrice 1994).**

Every tree of radius at most $2$ (i.e. with a vertex within distance $2$ of every other vertex)
specifies a $\chi$-bounded class.

*Reference:* [KP94].
-/
theorem gyarfas_sumner_conjecture.variants.radius_two
    {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (hT : T.IsTree) (hrad : ∃ c : W, ∀ w : W, T.dist c w ≤ 2) :
    ∃ f : ℕ → ℕ, IsChiBoundedBy T f := by
  classical
  obtain ⟨c, hcrad⟩ := hrad
  obtain ⟨eT⟩ := tree_radius_two_embed T hT c hcrad
  let s := max (Fintype.card W) 2
  have hs : 2 ≤ s := le_max_right _ _
  have hbound : ∀ ω : ℕ, 1 ≤ ω →
      ∃ F : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        ¬ SimpleGraph.IsIndContained (RadTwoTree s) G →
        G.cliqueNum ≤ ω → G.Colorable F := by
    intro ω hω
    obtain ⟨F, hF⟩ := exists_colorable_bound_no_stableCore s ω hs hω (ω + 1) (by omega) 1 (le_refl 1)
    refine ⟨F, fun {V} _ _ G _ hnoT hωG => hF G hnoT hωG ?_⟩
    rintro ⟨core, hcard, _, hcomp⟩
    have hex : ∀ p : Fin (ω + 1), ∃ v : V, v ∈ core p := fun p =>
      Finset.card_pos.mp (by rw [hcard p]; exact Nat.one_pos)
    choose g hg using hex
    have hginj : Function.Injective g := by
      intro p q heq
      by_contra hpq
      exact G.loopless.irrefl (g p) (hcomp p q hpq (g p) (hg p) (g p) (heq ▸ hg q))
    let K : Finset V := (Finset.univ : Finset (Fin (ω + 1))).image g
    have hKcard : K.card = ω + 1 := by
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    have hKcl : G.IsClique (K : Set V) := by
      intro u hu v hv huv
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
      exact hcomp p q (fun h => huv (congrArg g h)) _ (hg p) _ (hg q)
    have hle : K.card ≤ G.cliqueNum := hKcl.card_le_cliqueNum
    omega
  let f : ℕ → ℕ := fun ω =>
    if h : 1 ≤ ω then Classical.choose (hbound ω h) else 0
  refine ⟨f, ?_⟩
  intro V _ _ G _ hnoT
  by_cases hω0 : G.cliqueNum = 0
  · have hVempty : IsEmpty V := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      obtain ⟨v⟩ := hne
      have hcl : G.IsClique (({v} : Finset V) : Set V) := by simp
      have hle : ({v} : Finset V).card ≤ G.cliqueNum := hcl.card_le_cliqueNum
      simp [hω0] at hle
    rw [G.chromaticNumber_eq_zero_of_isEmpty]
    exact bot_le
  · have hω1 : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero hω0
    have hnoRT : ¬ SimpleGraph.IsIndContained (RadTwoTree s) G := by
      rintro ⟨eG⟩
      exact hnoT ⟨eG.comp eT⟩
    have hcol : G.Colorable (f G.cliqueNum) := by
      simp only [f, hω1, ↓reduceDIte]
      exact Classical.choose_spec (hbound G.cliqueNum hω1) G hnoRT (le_refl _)
    exact hcol.chromaticNumber_le

end GyarfasSumnerConjecture
