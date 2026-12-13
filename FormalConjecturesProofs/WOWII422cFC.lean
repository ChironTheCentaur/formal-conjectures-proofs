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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases

/-!
# Written on the Wall II - Conjecture 422c (Refutation)

Formalizes Zixuan He's 162-vertex counterexample to Written on the Wall II Conjecture 422c:
the complete join of two copies of `K₉` with 8 leaves attached to each clique vertex.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

@[mk_iff]
structure IsNIndepDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture422c

open SimpleGraph

private inductive V422c : Type
  | clique (s : Fin 2) (i : Fin 9)
  | leaf (s : Fin 2) (i : Fin 9) (j : Fin 8)
  deriving DecidableEq

private instance : Nonempty V422c := ⟨.clique 0 0⟩

private def v422cEquiv : V422c ≃ (Fin 2 × Fin 9) ⊕ (Fin 2 × Fin 9 × Fin 8) where
  toFun
    | .clique s i => Sum.inl (s, i)
    | .leaf s i j => Sum.inr (s, i, j)
  invFun
    | Sum.inl (s, i) => .clique s i
    | Sum.inr (s, i, j) => .leaf s i j
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨s, i⟩ | ⟨s, i, j⟩ <;> rfl

private instance : Fintype V422c := Fintype.ofEquiv _ v422cEquiv.symm

private lemma card_V422c : Fintype.card V422c = 162 := by
  rw [Fintype.card_congr v422cEquiv]
  simp

private def side : V422c → Fin 2
  | .clique s _ => s
  | .leaf s _ _ => s

private lemma fin2_ne_iff_eq_sub (s s' : Fin 2) : s ≠ s' ↔ s' = 1 - s := by
  fin_cases s <;> fin_cases s' <;> decide

private lemma fin2_ne_one_sub (s : Fin 2) : s ≠ 1 - s := by
  fin_cases s <;> decide

private def adj422c (u v : V422c) : Prop :=
  side u ≠ side v ∨
  match u, v with
  | .clique s i, .clique s' i' => s = s' ∧ i ≠ i'
  | .clique s i, .leaf s' i' _ => s = s' ∧ i = i'
  | .leaf s i _, .clique s' i' => s = s' ∧ i = i'
  | .leaf _ _ _, .leaf _ _ _ => False

private instance : DecidableRel adj422c := by
  intro u v
  unfold adj422c
  cases u <;> cases v <;> infer_instance

private def G422c : SimpleGraph V422c where
  Adj := adj422c
  symm := ⟨fun u v h => by
    rcases h with hside | hmatch
    · exact Or.inl hside.symm
    · right
      cases u <;> cases v <;> simp only [] at hmatch ⊢
      · exact ⟨hmatch.1.symm, hmatch.2.symm⟩
      · exact ⟨hmatch.1.symm, hmatch.2.symm⟩
      · exact ⟨hmatch.1.symm, hmatch.2.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with hside | hmatch
    · exact hside rfl
    · cases u <;> simp at hmatch⟩

private instance : DecidableRel G422c.Adj := inferInstanceAs (DecidableRel adj422c)

private lemma G422c_connected : G422c.Connected := by
  have h01 : G422c.Adj (.clique 0 0) (.clique 1 0) := Or.inl (by decide)
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hu : G422c.Reachable u (.clique 0 0) := by
    by_cases hs : side u = 0
    · exact (SimpleGraph.Adj.reachable (Or.inl (show side u ≠ side (.clique 1 0) by
        change side u ≠ 1; rw [hs]; decide))).trans (SimpleGraph.Adj.reachable h01.symm)
    · exact SimpleGraph.Adj.reachable (Or.inl (show side u ≠ side (.clique 0 0) from hs))
  have hv : G422c.Reachable v (.clique 0 0) := by
    by_cases hs : side v = 0
    · exact (SimpleGraph.Adj.reachable (Or.inl (show side v ≠ side (.clique 1 0) by
        change side v ≠ 1; rw [hs]; decide))).trans (SimpleGraph.Adj.reachable h01.symm)
    · exact SimpleGraph.Adj.reachable (Or.inl (show side v ≠ side (.clique 0 0) from hs))
  exact hu.trans hv.symm

private lemma card_side (s : Fin 2) :
    (Finset.univ.filter fun v : V422c => side v = s).card = 81 := by
  let f : Fin 9 ⊕ (Fin 9 × Fin 8) ↪ V422c :=
    ⟨fun x => match x with
      | Sum.inl i => .clique s i
      | Sum.inr (i, j) => .leaf s i j,
     by
      rintro (i | ⟨i, j⟩) (i' | ⟨i', j'⟩) h <;> simp at h
      · subst h; rfl
      · rcases h with ⟨rfl, rfl⟩; rfl⟩
  have hset : Finset.univ.filter (fun v : V422c => side v = s) = Finset.univ.map f := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hv
      cases v with
      | clique s' i =>
        simp only [side] at hv; subst hv
        exact ⟨Sum.inl i, rfl⟩
      | leaf s' i j =>
        simp only [side] at hv; subst hv
        exact ⟨Sum.inr (i, j), rfl⟩
    · rintro ⟨x, rfl⟩
      rcases x with i | ⟨i, j⟩ <;> rfl
  rw [hset, Finset.card_map, Finset.card_univ]
  simp

private lemma degree_leaf (s : Fin 2) (i : Fin 9) (j : Fin 8) :
    G422c.degree (.leaf s i j) = 82 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let otherSide := Finset.univ.filter (fun v : V422c => side v = 1 - s)
  have hmem : V422c.clique s i ∉ otherSide := by
    intro hm
    have hs : s = 1 - s := (Finset.mem_filter.mp hm).2
    exact fin2_ne_one_sub s hs
  have heq : G422c.neighborFinset (.leaf s i j) = insert (.clique s i) otherSide := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, otherSide,
      Finset.mem_filter, Finset.mem_univ, true_and]
    change adj422c (.leaf s i j) v ↔ _
    unfold adj422c
    cases v with
    | clique s' i' =>
      simp only [side, V422c.clique.injEq]
      rw [fin2_ne_iff_eq_sub s s']
      tauto
    | leaf s' i' j' =>
      simp only [side, reduceCtorEq, false_or, or_false]
      exact fin2_ne_iff_eq_sub s s'
  rw [heq, Finset.card_insert_of_notMem hmem, card_side]

private lemma degree_clique (s : Fin 2) (i : Fin 9) :
    G422c.degree (.clique s i) = 97 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let otherSide := Finset.univ.filter (fun v : V422c => side v = 1 - s)
  let sameCliques : Finset V422c :=
    (Finset.univ.filter (· ≠ i)).map ⟨fun i' => .clique s i', fun a b h => by injection h⟩
  let ownLeaves : Finset V422c :=
    Finset.univ.map ⟨fun j => .leaf s i j, fun a b h => by injection h⟩
  have h1 : Disjoint otherSide sameCliques := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hs1 : side v = 1 - s := (Finset.mem_filter.mp hv1).2
    rcases Finset.mem_map.mp hv2 with ⟨_, _, rfl⟩
    exact fin2_ne_one_sub s hs1
  have h2 : Disjoint otherSide ownLeaves := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hs1 : side v = 1 - s := (Finset.mem_filter.mp hv1).2
    rcases Finset.mem_map.mp hv2 with ⟨_, _, rfl⟩
    exact fin2_ne_one_sub s hs1
  have h3 : Disjoint sameCliques ownLeaves := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_map.mp hv1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hv2 with ⟨_, _, h⟩
    cases h
  have heq : G422c.neighborFinset (.clique s i) = otherSide ∪ (sameCliques ∪ ownLeaves) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, otherSide, sameCliques, ownLeaves,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    change adj422c (.clique s i) v ↔ _
    unfold adj422c
    cases v with
    | clique s' i' =>
      simp only [side, reduceCtorEq, exists_false, or_false]
      rw [fin2_ne_iff_eq_sub s s']
      constructor
      · rintro (h | ⟨rfl, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i', hne.symm, rfl⟩
      · rintro (h | ⟨i'', hne, hcl⟩)
        · exact Or.inl h
        · injection hcl with hs hi
          exact Or.inr ⟨hs, hi ▸ hne.symm⟩
    | leaf s' i' j' =>
      simp only [side, reduceCtorEq, and_false, exists_false, false_or]
      rw [fin2_ne_iff_eq_sub s s']
      constructor
      · rintro (h | ⟨rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j', rfl⟩
      · rintro (h | ⟨j'', hlf⟩)
        · exact Or.inl h
        · injection hlf with hs hi _
          exact Or.inr ⟨hs, hi⟩
  rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨h1, h2⟩),
    Finset.card_union_of_disjoint h3, card_side]
  have hc1 : sameCliques.card = 8 := by
    simp only [sameCliques, Finset.card_map]
    rw [show (Finset.univ.filter (· ≠ i)) = Finset.univ.erase i by ext x; simp]
    simp
  have hc2 : ownLeaves.card = 8 := by simp [ownLeaves]
  omega

private lemma degree_le_97 (v : V422c) : G422c.degree v ≤ 97 := by
  cases v with
  | clique s i => rw [degree_clique]
  | leaf s i j => rw [degree_leaf]; omega

private lemma degree_ge_82 (v : V422c) : 82 ≤ G422c.degree v := by
  cases v with
  | clique s i => rw [degree_clique]; omega
  | leaf s i j => rw [degree_leaf]

private def leafEmb (s : Fin 2) : (Fin 9 × Fin 8) ↪ V422c :=
  ⟨fun p => .leaf s p.1 p.2, fun a b h => by
    injection h with _ h1 h2
    exact Prod.ext h1 h2⟩

private lemma card_ge_65_of_indepDom {D : Finset V422c}
    (hIndep : G422c.IsIndepSet (D : Set V422c)) (hDom : G422c.IsDominating (D : Set V422c)) :
    65 ≤ D.card := by
  have hne : D.Nonempty := by
    rcases hDom (.clique 0 0) with h | ⟨w, hw, _⟩
    · exact ⟨.clique 0 0, h⟩
    · exact ⟨w, hw⟩
  obtain ⟨v₀, hv₀⟩ := hne
  set s := side v₀
  have hside : ∀ w ∈ D, side w = s := by
    intro w hw
    by_contra hne_s
    exact hIndep (Finset.mem_coe.mpr hv₀) (Finset.mem_coe.mpr hw)
      (fun heq => hne_s (by rw [← heq])) (Or.inl (Ne.symm hne_s))
  have hleaf_mem : ∀ i : Fin 9, V422c.clique s i ∉ D →
      ∀ j : Fin 8, V422c.leaf s i j ∈ D := by
    intro i hnot j
    rcases hDom (.leaf s i j) with hmem | ⟨w, hw, hadj⟩
    · exact hmem
    · have hws : side w = s := hside w hw
      have hne_s : ¬ (side (.leaf s i j) ≠ side w) := by
        intro hne
        exact hne (show s = side w from hws.symm)
      rcases hadj with h | hmatch
      · exact (hne_s h).elim
      · cases w with
        | clique s' i' =>
          rcases hmatch with ⟨rfl, rfl⟩
          exact (hnot hw).elim
        | leaf s' i' j' => exact hmatch.elim
  by_cases hcl : ∃ i₀ : Fin 9, V422c.clique s i₀ ∈ D
  · obtain ⟨i₀, hi₀⟩ := hcl
    let L : Finset V422c :=
      ((Finset.univ.erase i₀) ×ˢ (Finset.univ : Finset (Fin 8))).map (leafEmb s)
    have hLsub : insert (.clique s i₀) L ⊆ D := by
      intro v hv
      simp only [Finset.mem_insert, L, Finset.mem_map, Finset.mem_product,
        Finset.mem_erase, Finset.mem_univ, and_true] at hv
      rcases hv with rfl | ⟨⟨i, j⟩, hi_ne, rfl⟩
      · exact hi₀
      · refine hleaf_mem i (fun hci => ?_) j
        have hvc_ne : V422c.clique s i₀ ≠ V422c.clique s i := by
          intro h; injection h with _ hi; exact hi_ne hi.symm
        exact hIndep (Finset.mem_coe.mpr hi₀) (Finset.mem_coe.mpr hci) hvc_ne
          (Or.inr ⟨rfl, hi_ne.symm⟩)
    have hnotmem : V422c.clique s i₀ ∉ L := by
      simp only [L, Finset.mem_map, not_exists, not_and]
      intro _ _ h; cases h
    have hcard : (insert (.clique s i₀) L).card = 65 := by
      rw [Finset.card_insert_of_notMem hnotmem]
      simp [L]
    exact hcard ▸ Finset.card_le_card hLsub
  · push Not at hcl
    let L : Finset V422c :=
      ((Finset.univ : Finset (Fin 9)) ×ˢ (Finset.univ : Finset (Fin 8))).map (leafEmb s)
    have hLsub : L ⊆ D := by
      intro v hv
      simp only [L, Finset.mem_map] at hv
      rcases hv with ⟨⟨i, j⟩, _, rfl⟩
      exact hleaf_mem i (hcl i) j
    have hcard : L.card = 72 := by simp [L]
    have := Finset.card_le_card hLsub
    omega

private lemma exists_indepDom : ∃ n D, G422c.IsNIndepDominatingSet n D := by
  let L : Finset V422c :=
    ((Finset.univ : Finset (Fin 9)) ×ˢ (Finset.univ : Finset (Fin 8))).map (leafEmb 0)
  refine ⟨L.card, L, ?_, ?_, rfl⟩
  · intro u hu v hv _ hadj
    simp only [Finset.mem_coe, L, Finset.mem_map] at hu hv
    rcases hu with ⟨⟨i, j⟩, _, rfl⟩
    rcases hv with ⟨⟨i', j'⟩, _, rfl⟩
    rcases hadj with h | h
    · exact h rfl
    · exact h
  · intro v
    cases v with
    | clique s i =>
      right
      refine ⟨.leaf 0 i 0, ?_, ?_⟩
      · simp only [Finset.mem_coe, L, Finset.mem_map, Finset.mem_product, Finset.mem_univ,
          and_self, true_and]
        exact ⟨(i, 0), rfl⟩
      · by_cases hs : s = 0
        · subst hs; exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl hs
    | leaf s i j =>
      by_cases hs : s = 0
      · subst hs
        left
        simp only [Finset.mem_coe, L, Finset.mem_map, Finset.mem_product, Finset.mem_univ,
          and_self, true_and]
        exact ⟨(i, j), rfl⟩
      · right
        refine ⟨.leaf 0 0 0, ?_, Or.inl hs⟩
        simp only [Finset.mem_coe, L, Finset.mem_map, Finset.mem_product, Finset.mem_univ,
          and_self, true_and]
        exact ⟨(0, 0), rfl⟩

open scoped Classical in
/--
WOWII Conjecture 422c is false (Zixuan He, 2026).
-/
theorem conjecture422c :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      let A := Finset.univ.filter fun v => 2 * G.degree v ≤ Fintype.card α
      G.indepDominationNumber ≤
        (G.induce (↑A : Set α)).indepNum + 2 * ((G.induce (↑Aᶜ : Set α)).maxDegree / 3) := by
  intro hall
  have h := hall V422c G422c G422c_connected (by rw [card_V422c]; omega)
  dsimp only at h
  have hA : (Finset.univ.filter fun v : V422c => 2 * G422c.degree v ≤ Fintype.card V422c) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _
    have hd := degree_ge_82 v
    rw [card_V422c]
    omega
  have hindep0 : (G422c.induce (↑(Finset.univ.filter fun v : V422c =>
      2 * G422c.degree v ≤ Fintype.card V422c) : Set V422c)).indepNum = 0 := by
    rw [hA]
    apply Nat.eq_zero_of_le_zero
    apply csSup_le'
    rintro n ⟨s, hs⟩
    have hempty : s = ∅ := by
      ext x
      exfalso
      simpa using x.2
    rw [← hs.card_eq, hempty]
    simp
  have hmax : (G422c.induce (↑(Finset.univ.filter fun v : V422c =>
      2 * G422c.degree v ≤ Fintype.card V422c)ᶜ : Set V422c)).maxDegree ≤ 97 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    have hdeg_le : (G422c.induce (↑(Finset.univ.filter fun v : V422c =>
        2 * G422c.degree v ≤ Fintype.card V422c)ᶜ : Set V422c)).degree v ≤ G422c.degree v.1 := by
      classical
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro w hw
      simpa using hw
    exact hdeg_le.trans (degree_le_97 v.1)
  have hdom : 65 ≤ G422c.indepDominationNumber := by
    refine le_csInf ?_ ?_
    · obtain ⟨n, D, hD⟩ := exists_indepDom
      exact ⟨n, D, hD⟩
    · rintro n ⟨D, hD⟩
      rw [← hD.card_eq]
      exact card_ge_65_of_indepDom hD.isIndep hD.isDominating
  omega


end WrittenOnTheWallII.GraphConjecture422c
