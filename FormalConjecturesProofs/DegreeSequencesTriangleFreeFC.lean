/-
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

public import Mathlib

@[expose] public section

open BigOperators
open scoped Finset

namespace DegreeSequencesTriangleFree

def IsCompactSequenceOn (d : ℕ → ℕ) (S : Set ℕ) : Prop :=
  ∀ k ∈ S, d (k + 2) = d k + 1

end DegreeSequencesTriangleFree

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

noncomputable def degreeSequenceMultiplicity (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  letI degs := degreeSequence G
  (List.max? (degs.map (fun d => degs.count d))).getD 0

def HasCompactdegreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  DegreeSequencesTriangleFree.IsCompactSequenceOn (fun k => (degreeSequence G).getD k 0) {k | k + 2 < Fintype.card α}

/-! ### Helper lemmas for degree sequences and multiplicities -/

private lemma list_max?_getD_ge_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.max?.getD 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.max?_cons, Option.getD_some]
    rcases List.mem_cons.mp hx with rfl | ht
    · cases hm : t.max? with
      | none => simp
      | some m => simp
    · cases hm : t.max? with
      | none =>
        rw [List.max?_eq_none_iff] at hm
        subst hm
        cases ht
      | some m =>
        have h1 : x ≤ m := by
          have := ih ht
          simpa [hm] using this
        simp [le_max_of_le_right h1]

private lemma list_max?_getD_le_of_forall {l : List ℕ} {k : ℕ} (h : ∀ x ∈ l, x ≤ k) :
    l.max?.getD 0 ≤ k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.max?_cons, Option.getD_some]
    have ha : a ≤ k := h a (by simp)
    have ht : t.max?.getD 0 ≤ k := ih (fun x hx => h x (by simp [hx]))
    cases hm : t.max? with
    | none => simpa using ha
    | some m =>
      simp only [hm, Option.getD_some] at ht
      simp [max_le ha ht]

private lemma list_max?_getD_mem_of_pos {l : List ℕ} (h : 0 < l.max?.getD 0) :
    l.max?.getD 0 ∈ l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.max?_cons, Option.getD_some] at h ⊢
    cases hm : t.max? with
    | none => simp
    | some m =>
      simp only [hm, Option.elim_some] at h ⊢
      rcases le_total a m with ham | hma
      · rw [max_eq_right ham] at h ⊢
        have hm_pos : 0 < t.max?.getD 0 := by simpa [hm] using h
        exact List.mem_cons_of_mem a (by simpa [hm] using ih hm_pos)
      · rw [max_eq_left hma]
        exact List.mem_cons_self

omit [DecidableEq α] in
private lemma degreeSequence_length (G : SimpleGraph α) [DecidableRel G.Adj] :
    (degreeSequence G).length = Fintype.card α := by
  simp [degreeSequence]

omit [DecidableEq α] in
private lemma degreeSequence_coe (G : SimpleGraph α) [DecidableRel G.Adj] :
    ((degreeSequence G : List ℕ) : Multiset ℕ) = Finset.univ.val.map (fun v : α => G.degree v) := by
  simp [degreeSequence]

omit [DecidableEq α] in
private lemma degreeSequence_pairwise (G : SimpleGraph α) [DecidableRel G.Adj] :
    (degreeSequence G).Pairwise (· ≤ ·) := by
  simp [degreeSequence]

omit [DecidableEq α] in
private lemma degreeSequence_count_eq (G : SimpleGraph α) [DecidableRel G.Adj] (d : ℕ) :
    (degreeSequence G).count d = (Finset.univ.filter fun v : α => G.degree v = d).card := by
  have h1 : (degreeSequence G).count d =
      ((degreeSequence G : List ℕ) : Multiset ℕ).count d := by
    rw [Multiset.coe_count]
  rw [h1, degreeSequence_coe, Multiset.count_map]
  simp only [← Finset.filter_val, Finset.card_val, eq_comm]

omit [DecidableEq α] in
private lemma count_le_degreeSequenceMultiplicity (G : SimpleGraph α) [DecidableRel G.Adj]
    (d : ℕ) : (degreeSequence G).count d ≤ degreeSequenceMultiplicity G := by
  by_cases hd : d ∈ degreeSequence G
  · apply list_max?_getD_ge_of_mem
    exact List.mem_map.mpr ⟨d, hd, rfl⟩
  · rw [List.count_eq_zero.mpr hd]
    exact Nat.zero_le _

omit [DecidableEq α] in
private lemma exists_count_eq_degreeSequenceMultiplicity (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : 0 < degreeSequenceMultiplicity G) :
    ∃ d ∈ degreeSequence G, (degreeSequence G).count d = degreeSequenceMultiplicity G := by
  have hmem := list_max?_getD_mem_of_pos h
  obtain ⟨d, hd, hcnt⟩ := List.mem_map.mp hmem
  exact ⟨d, hd, hcnt⟩

omit [DecidableEq α] in
private lemma degreeSequenceMultiplicity_eq_of_le_of_exists (G : SimpleGraph α) [DecidableRel G.Adj]
    {k : ℕ} (hle : ∀ d, (Finset.univ.filter fun v : α => G.degree v = d).card ≤ k)
    (hex : ∃ d, (Finset.univ.filter fun v : α => G.degree v = d).card = k) :
    degreeSequenceMultiplicity G = k := by
  apply le_antisymm
  · apply list_max?_getD_le_of_forall
    intro x hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
    rw [degreeSequence_count_eq]
    exact hle d
  · obtain ⟨d, hd⟩ := hex
    have hcnt : (degreeSequence G).count d = k := by
      rw [degreeSequence_count_eq, hd]
    rw [← hcnt]
    exact count_le_degreeSequenceMultiplicity G d

omit [DecidableEq α] in
private lemma degreeSequence_iso_eq {β : Type*} [Fintype β]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    {H : SimpleGraph β} [DecidableRel H.Adj]
    (φ : G ≃g H) :
    degreeSequence G = degreeSequence H := by
  unfold degreeSequence
  congr 1
  have hmap : Finset.univ.val.map (fun v : α => G.degree v) =
      (Finset.univ.val.map φ.toEquiv).map (fun w : β => H.degree w) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun v _ => ?_
    exact (φ.degree_eq v).symm
  rw [hmap]
  have huniv : Finset.univ.val.map φ.toEquiv = Finset.univ.val := by
    have : Finset.univ.map φ.toEquiv.toEmbedding = Finset.univ := by
      ext w
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
      exact ⟨φ.symm w, by simp⟩
    exact congrArg Finset.val this
  rw [huniv]

/-! ### Helper lemmas for Theorem 1 -/

omit [DecidableEq α] in
private lemma sorted_vertex_list (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ vs : List α,
      vs.Nodup ∧ (∀ v : α, v ∈ vs) ∧ vs.length = Fintype.card α ∧
      vs.map (fun v => G.degree v) = degreeSequence G := by
  let leDeg : α → α → Bool := fun u v => decide (G.degree u ≤ G.degree v)
  let vs := Finset.univ.toList.mergeSort leDeg
  have hperm : vs.Perm Finset.univ.toList := List.mergeSort_perm _ _
  have hnodup : vs.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem : ∀ v : α, v ∈ vs := fun v => hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v))
  have hlen : vs.length = Fintype.card α :=
    hperm.length_eq.trans ((Finset.length_toList Finset.univ).trans Finset.card_univ)
  have hpair_vs : vs.Pairwise (fun u v => leDeg u v = true) := by
    refine List.pairwise_mergeSort ?_ ?_ Finset.univ.toList
    · intro a b c hab hbc
      simp only [leDeg, decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc
    · intro a b
      simp only [leDeg, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (G.degree a) (G.degree b)
  have hpair_deg : (vs.map (fun v => G.degree v)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact hpair_vs.imp (by simp [leDeg])
  have hperm_deg : (vs.map (fun v => G.degree v)).Perm (degreeSequence G) := by
    rw [← Multiset.coe_eq_coe, degreeSequence_coe]
    have : (vs : Multiset α) = Finset.univ.val := by
      rw [Multiset.coe_eq_coe.mpr hperm]
      exact Finset.coe_toList Finset.univ
    simpa [Multiset.map_coe] using congrArg (Multiset.map fun v => G.degree v) this
  have heq : vs.map (fun v => G.degree v) = degreeSequence G :=
    hperm_deg.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpair_deg
      (degreeSequence_pairwise G)
  exact ⟨vs, hnodup, hmem, hlen, heq⟩

private lemma sum_inter_card_eq_twice_edges (G : SimpleGraph α) [DecidableRel G.Adj]
    (A : Finset α) :
    ∑ v ∈ A, (G.neighborFinset v ∩ A).card =
      2 * #(G.induce (A : Set α)).edgeFinset := by
  have hdeg : ∀ v : A, (G.induce (A : Set α)).degree v = (G.neighborFinset v.1 ∩ A).card := by
    intro v
    rw [SimpleGraph.degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw, w.2⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwA⟩
      refine ⟨⟨w, hwA⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hadj ⊢
      exact hadj
  have hsum : ∑ v ∈ A, (G.neighborFinset v ∩ A).card =
      ∑ v : A, (G.induce (A : Set α)).degree v := by
    rw [← Finset.sum_coe_sort A (fun v => (G.neighborFinset v ∩ A).card)]
    refine Finset.sum_congr rfl fun v _ => (hdeg v).symm
  rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]

private lemma sum_degree_partition_identity (G : SimpleGraph α) [DecidableRel G.Adj]
    (T S : Finset α) (hdisj : Disjoint T S) (hunion : T ∪ S = Finset.univ) :
    ∑ v ∈ S, G.degree v + 2 * #(G.induce (T : Set α)).edgeFinset =
      ∑ v ∈ T, G.degree v + 2 * #(G.induce (S : Set α)).edgeFinset := by
  have hsplit : ∀ v : α,
      G.degree v = (G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ T).card := by
    intro v
    rw [← Finset.card_union_of_disjoint]
    · have : G.neighborFinset v ∩ S ∪ G.neighborFinset v ∩ T = G.neighborFinset v := by
        rw [← Finset.inter_union_distrib_left, Finset.union_comm, hunion, Finset.inter_univ]
      rw [this, SimpleGraph.card_neighborFinset_eq_degree]
    · exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj.symm
  have hcross : ∑ v ∈ S, (G.neighborFinset v ∩ T).card =
      ∑ v ∈ T, (G.neighborFinset v ∩ S).card := by
    have h1 : ∀ A B : Finset α,
        ∑ v ∈ A, (G.neighborFinset v ∩ B).card =
          ∑ v ∈ A, ∑ w ∈ B, if G.Adj v w then 1 else 0 := by
      intro A B
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [h1 S T, h1 T S, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
    simp [G.adj_comm]
  have hS : ∑ v ∈ S, G.degree v =
      2 * #(G.induce (S : Set α)).edgeFinset + ∑ v ∈ S, (G.neighborFinset v ∩ T).card := by
    calc ∑ v ∈ S, G.degree v
        = ∑ v ∈ S, ((G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ T).card) :=
          Finset.sum_congr rfl fun v _ => hsplit v
      _ = ∑ v ∈ S, (G.neighborFinset v ∩ S).card + ∑ v ∈ S, (G.neighborFinset v ∩ T).card :=
          Finset.sum_add_distrib
      _ = 2 * #(G.induce (S : Set α)).edgeFinset + ∑ v ∈ S, (G.neighborFinset v ∩ T).card := by
          rw [sum_inter_card_eq_twice_edges]
  have hT : ∑ v ∈ T, G.degree v =
      ∑ v ∈ T, (G.neighborFinset v ∩ S).card + 2 * #(G.induce (T : Set α)).edgeFinset := by
    calc ∑ v ∈ T, G.degree v
        = ∑ v ∈ T, ((G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ T).card) :=
          Finset.sum_congr rfl fun v _ => hsplit v
      _ = ∑ v ∈ T, (G.neighborFinset v ∩ S).card + ∑ v ∈ T, (G.neighborFinset v ∩ T).card :=
          Finset.sum_add_distrib
      _ = ∑ v ∈ T, (G.neighborFinset v ∩ S).card + 2 * #(G.induce (T : Set α)).edgeFinset := by
          rw [sum_inter_card_eq_twice_edges]
  omega

omit [Fintype α] [DecidableEq α] in
private lemma induce_cliqueFree (G : SimpleGraph α) (hcf : G.CliqueFree 3) (A : Set α) :
    (G.induce A).CliqueFree 3 := by
  intro s hs
  refine hcf (s.map (Function.Embedding.subtype _)) ?_
  rw [SimpleGraph.isNClique_iff] at hs ⊢
  refine ⟨?_, by simp [hs.2]⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
  exact hs.1 ha hb hab

private lemma card_fin_mod_two_le (m r : ℕ) :
    (Finset.univ.filter fun i : Fin m => i.val % 2 = r).card ≤ (m + 1) / 2 := by
  have hcard : (Finset.univ : Finset (Fin ((m + 1) / 2))).card = (m + 1) / 2 := by
    simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun i : Fin m => ⟨i.val / 2, by omega⟩) ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hdiv : i.val / 2 = j.val / 2 := congrArg Fin.val hij
    exact Fin.ext (by omega)

private lemma isBipartite_and_deg_bound_of_turan (G : SimpleGraph α) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (T S : Finset α)
    (hdisj : Disjoint T S) (hunion : T ∪ S = Finset.univ)
    (hT0 : #(G.induce (T : Set α)).edgeFinset = 0)
    (hSmax : #(G.induce (S : Set α)).edgeFinset = turanNumber S.card 2) :
    G.IsBipartite ∧ ∀ u ∈ T, G.degree u ≤ (S.card + 1) / 2 := by
  classical
  have hcfS : (G.induce (S : Set α)).CliqueFree 3 := induce_cliqueFree G hcf (S : Set α)
  have hcardS : Fintype.card (S : Set α) = S.card := Fintype.card_coe S
  have htm : (G.induce (S : Set α)).IsTuranMaximal 2 := by
    refine ⟨hcfS, fun H _ hH => ?_⟩
    have hle := SimpleGraph.CliqueFree.card_edgeFinset_le (G := H) (r := 2) hH
    rw [hcardS] at hle
    exact hle.trans hSmax.symm.le
  obtain ⟨f⟩ := htm.nonempty_iso_turanGraph
  have hT_indep : ∀ u ∈ T, ∀ w ∈ T, ¬ G.Adj u w := by
    intro u hu w hw hadj
    have hmem : s(⟨u, hu⟩, ⟨w, hw⟩) ∈ (G.induce (T : Set α)).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]
      exact hadj
    have hpos : 0 < #(G.induce (T : Set α)).edgeFinset := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  have hmem_or : ∀ v : α, v ∈ T ∨ v ∈ S := fun v => by
    have : v ∈ T ∪ S := by rw [hunion]; exact Finset.mem_univ v
    exact Finset.mem_union.mp this
  have hnot_both : ∀ v : α, ¬ (v ∈ T ∧ v ∈ S) := fun v ⟨h1, h2⟩ =>
    Finset.disjoint_left.mp hdisj h1 h2
  have hno_mixed : ∀ u ∈ T, ∀ a : α, ∀ ha : a ∈ S, ∀ b : α, ∀ hb : b ∈ S,
      (f ⟨a, ha⟩).val % 2 = 0 → (f ⟨b, hb⟩).val % 2 = 1 →
      G.Adj u a → G.Adj u b → False := by
    intro u _ a ha b hb hfa hfb hua hub
    have hne : (f ⟨a, ha⟩).val % 2 ≠ (f ⟨b, hb⟩).val % 2 := by omega
    have hadj_t : (turanGraph (Fintype.card (S : Set α)) 2).Adj (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
      rwa [turanGraph_adj]
    have hab : G.Adj a b := (f.map_rel_iff).mp hadj_t
    refine hcf {u, a, b} ?_
    rw [SimpleGraph.is3Clique_iff]
    exact ⟨u, a, b, hua, hub, hab, rfl⟩
  -- Part 1: G is bipartite (2-colorable)
  have hbip : G.IsBipartite := by
    let col : α → Fin 2 := fun v =>
      if hv : v ∈ S then
        ⟨(f ⟨v, hv⟩).val % 2, Nat.mod_lt _ (by omega)⟩
      else
        if ∃ a : α, ∃ ha : a ∈ S, (f ⟨a, ha⟩).val % 2 = 0 ∧ G.Adj v a then 1 else 0
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [col, hu, hv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have hadj_t : (turanGraph (Fintype.card (S : Set α)) 2).Adj (f ⟨u, hu⟩) (f ⟨v, hv⟩) :=
        f.map_rel_iff.mpr huv
      exact turanGraph_adj.mp hadj_t
    · have hvT : v ∈ T := (hmem_or v).resolve_right hv
      simp only [col, hu, hv, ↓reduceDIte]
      have hmod : (f ⟨u, hu⟩).val % 2 = 0 ∨ (f ⟨u, hu⟩).val % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hex : ∃ a : α, ∃ ha : a ∈ S, (f ⟨a, ha⟩).val % 2 = 0 ∧ G.Adj v a :=
          ⟨u, hu, h0, huv.symm⟩
        simp only [hex, ↓reduceIte]
        intro heq
        have := congrArg Fin.val heq
        simp [h0] at this
      · have hnex : ¬ ∃ a : α, ∃ ha : a ∈ S, (f ⟨a, ha⟩).val % 2 = 0 ∧ G.Adj v a := by
          rintro ⟨a, ha, ha0, hva⟩
          exact hno_mixed v hvT a ha u hu ha0 h1 hva huv.symm
        simp only [hnex, ↓reduceIte]
        intro heq
        have := congrArg Fin.val heq
        simp [h1] at this
    · have huT : u ∈ T := (hmem_or u).resolve_right hu
      simp only [col, hu, hv, ↓reduceDIte]
      have hmod : (f ⟨v, hv⟩).val % 2 = 0 ∨ (f ⟨v, hv⟩).val % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hex : ∃ a : α, ∃ ha : a ∈ S, (f ⟨a, ha⟩).val % 2 = 0 ∧ G.Adj u a :=
          ⟨v, hv, h0, huv⟩
        simp only [hex, ↓reduceIte]
        intro heq
        have := congrArg Fin.val heq
        simp [h0] at this
      · have hnex : ¬ ∃ a : α, ∃ ha : a ∈ S, (f ⟨a, ha⟩).val % 2 = 0 ∧ G.Adj u a := by
          rintro ⟨a, ha, ha0, hua⟩
          exact hno_mixed u huT a ha v hv ha0 h1 hua huv
        simp only [hnex, ↓reduceIte]
        intro heq
        have := congrArg Fin.val heq
        simp [h1] at this
    · have huT : u ∈ T := (hmem_or u).resolve_right hu
      have hvT : v ∈ T := (hmem_or v).resolve_right hv
      exact absurd huv (hT_indep u huT v hvT)
  -- Part 2: Degree bound for u ∈ T
  have hdegT : ∀ u ∈ T, G.degree u ≤ (S.card + 1) / 2 := by
    intro u hu
    have hsubS : ∀ w ∈ G.neighborFinset u, w ∈ S := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases hmem_or w with hwT | hwS
      · exact absurd hw (hT_indep u hu w hwT)
      · exact hwS
    by_cases hex0 : ∃ a : α, ∃ ha : a ∈ S, (f ⟨a, ha⟩).val % 2 = 0 ∧ G.Adj u a
    · rcases hex0 with ⟨a, ha, ha0, hua⟩
      have hsub : G.neighborFinset u ⊆
          S.filter (fun w => ∃ hw : w ∈ S, (f ⟨w, hw⟩).val % 2 = 0) := by
        intro w hw
        have hwS : w ∈ S := hsubS w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        refine Finset.mem_filter.mpr ⟨hwS, hwS, ?_⟩
        by_contra hne0
        have h1 : (f ⟨w, hwS⟩).val % 2 = 1 := by omega
        exact hno_mixed u hu a ha w hwS ha0 h1 hua hw
      have hcard_le : G.degree u ≤
          (S.filter (fun w => ∃ hw : w ∈ S, (f ⟨w, hw⟩).val % 2 = 0)).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hsub
      have hbij : (S.filter (fun w => ∃ hw : w ∈ S, (f ⟨w, hw⟩).val % 2 = 0)).card ≤
          (Finset.univ.filter fun i : Fin (Fintype.card (S : Set α)) => i.val % 2 = 0).card := by
        refine Finset.card_le_card_of_injOn
          (fun w => if hw : w ∈ S then f ⟨w, hw⟩ else f ⟨a, ha⟩) ?_ ?_
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter] at hw ⊢
          rcases hw with ⟨hwS, _, hmod⟩
          simp [hwS, hmod]
        · intro w₁ hw₁ w₂ hw₂ hfeq
          simp only [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
          simp only [hw₁.1, hw₂.1, ↓reduceDIte] at hfeq
          exact congrArg Subtype.val (f.injective hfeq)
      have hbound : (Finset.univ.filter fun i : Fin (Fintype.card (S : Set α)) => i.val % 2 = 0).card ≤
          (S.card + 1) / 2 :=
        (card_fin_mod_two_le (Fintype.card (S : Set α)) 0).trans (by rw [hcardS])
      exact hcard_le.trans (hbij.trans hbound)
    · have hsub : G.neighborFinset u ⊆
          S.filter (fun w => ∃ hw : w ∈ S, (f ⟨w, hw⟩).val % 2 = 1) := by
        intro w hw
        have hwS : w ∈ S := hsubS w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        refine Finset.mem_filter.mpr ⟨hwS, hwS, ?_⟩
        by_contra hne1
        have h0 : (f ⟨w, hwS⟩).val % 2 = 0 := by omega
        exact hex0 ⟨w, hwS, h0, hw⟩
      have hcard_le : G.degree u ≤
          (S.filter (fun w => ∃ hw : w ∈ S, (f ⟨w, hw⟩).val % 2 = 1)).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hsub
      by_cases hSne : S.Nonempty
      · rcases hSne with ⟨s0, hs0⟩
        have hbij : (S.filter (fun w => ∃ hw : w ∈ S, (f ⟨w, hw⟩).val % 2 = 1)).card ≤
            (Finset.univ.filter fun i : Fin (Fintype.card (S : Set α)) => i.val % 2 = 1).card := by
          refine Finset.card_le_card_of_injOn
            (fun w => if hw : w ∈ S then f ⟨w, hw⟩ else f ⟨s0, hs0⟩) ?_ ?_
          · intro w hw
            simp only [Finset.mem_coe, Finset.mem_filter] at hw ⊢
            rcases hw with ⟨hwS, _, hmod⟩
            simp [hwS, hmod]
          · intro w₁ hw₁ w₂ hw₂ hfeq
            simp only [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
            simp only [hw₁.1, hw₂.1, ↓reduceDIte] at hfeq
            exact congrArg Subtype.val (f.injective hfeq)
        have hbound : (Finset.univ.filter fun i : Fin (Fintype.card (S : Set α)) => i.val % 2 = 1).card ≤
            (S.card + 1) / 2 :=
          (card_fin_mod_two_le (Fintype.card (S : Set α)) 1).trans (by rw [hcardS])
        exact hcard_le.trans (hbij.trans hbound)
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        have hne : G.neighborFinset u = ∅ :=
          Finset.eq_empty_of_forall_notMem fun w hw => by
            have := hsubS w hw; simp [hS0] at this
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hne]
        simp
  exact ⟨hbip, hdegT⟩

private lemma seq_step_mul {a : ℕ → ℕ} {N : ℕ}
    (hstep : ∀ k, k + 2 < N → a k + 1 ≤ a (k + 2)) :
    ∀ r k, k + 2 * r < N → a k + r ≤ a (k + 2 * r) := by
  intro r
  induction r with
  | zero => intro k _; simp
  | succ r ih =>
    intro k hk
    have h1 := ih k (by omega)
    have h2 := hstep (k + 2 * r) (by omega)
    rw [show k + 2 * (r + 1) = (k + 2 * r) + 2 by ring]
    omega

private lemma seq_first_step_eq {a : ℕ → ℕ} {N r k : ℕ}
    (hstep : ∀ i, i + 2 < N → a i + 1 ≤ a (i + 2))
    (hr : 0 < r) (hk : k + 2 * r < N) (heq : a (k + 2 * r) = a k + r) :
    a (k + 2) = a k + 1 := by
  have h1 := hstep k (by omega)
  have h2 := seq_step_mul hstep (r - 1) (k + 2) (by omega)
  rw [show k + 2 + 2 * (r - 1) = k + 2 * r by omega] at h2
  omega

private lemma seq_last_step_eq {a : ℕ → ℕ} {N r k : ℕ}
    (hstep : ∀ i, i + 2 < N → a i + 1 ≤ a (i + 2))
    (hr : 0 < r) (hk : k + 2 * r < N) (heq : a (k + 2 * r) = a k + r) :
    a (k + 2 * r) = a (k + 2 * (r - 1)) + 1 := by
  have h1 := seq_step_mul hstep (r - 1) k (by omega)
  have h2 := hstep (k + 2 * (r - 1)) (by omega)
  rw [show k + 2 * (r - 1) + 2 = k + 2 * r by omega] at h2
  omega

private lemma list_sum_eq_sum_range (l : List ℕ) :
    l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [add_comm]

private lemma partition_from_sorted_list (G : SimpleGraph α) [DecidableRel G.Adj]
    {vs : List α} (hnodup : vs.Nodup) (hmem : ∀ v : α, v ∈ vs)
    (hlen : vs.length = Fintype.card α) (hmap : vs.map (fun v => G.degree v) = degreeSequence G)
    (t : ℕ) (ht : t ≤ Fintype.card α) :
    let T := (vs.take t).toFinset
    let S := (vs.drop t).toFinset
    Disjoint T S ∧ T ∪ S = Finset.univ ∧
      T.card = t ∧ S.card = Fintype.card α - t ∧
      (∑ v ∈ T, G.degree v = ∑ i ∈ Finset.range t, (degreeSequence G).getD i 0) ∧
      (∑ v ∈ S, G.degree v = ∑ i ∈ Finset.Ico t (Fintype.card α), (degreeSequence G).getD i 0) ∧
      (∀ k (hk : k < t), vs[k]'(by omega) ∈ T ∧ G.degree (vs[k]'(by omega)) = (degreeSequence G).getD k 0) := by
  intro T S
  have hsplit_vs : vs.take t ++ vs.drop t = vs := List.take_append_drop t vs
  have hnodup_app : (vs.take t ++ vs.drop t).Nodup := hsplit_vs.symm ▸ hnodup
  have hnodup_T : (vs.take t).Nodup := (List.nodup_append.mp hnodup_app).1
  have hnodup_S : (vs.drop t).Nodup := (List.nodup_append.mp hnodup_app).2.1
  have hdisj_list : ∀ a ∈ vs.take t, ∀ b ∈ vs.drop t, a ≠ b :=
    (List.nodup_append.mp hnodup_app).2.2
  have hdisj : Disjoint T S := by
    rw [Finset.disjoint_left]
    intro v hvT hvS
    exact hdisj_list v (List.mem_toFinset.mp hvT) v (List.mem_toFinset.mp hvS) rfl
  have hunion : T ∪ S = Finset.univ := by
    ext v
    simp only [T, S, Finset.mem_union, List.mem_toFinset, Finset.mem_univ, iff_true]
    have hv : v ∈ vs.take t ++ vs.drop t := hsplit_vs.symm ▸ hmem v
    exact List.mem_append.mp hv
  have hcardT : T.card = t := by
    rw [List.toFinset_card_of_nodup hnodup_T, List.length_take, hlen, min_eq_left ht]
  have hcardS : S.card = Fintype.card α - t := by
    rw [List.toFinset_card_of_nodup hnodup_S, List.length_drop, hlen]
  have hdeg_at : ∀ k (hk : k < Fintype.card α),
      G.degree (vs[k]'(by omega)) = (degreeSequence G).getD k 0 := by
    intro k hk
    have hlen_ds : (degreeSequence G).length = Fintype.card α := degreeSequence_length G
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have h1 : (vs.map (fun v => G.degree v))[k]'(by simp [hlen, hk]) = G.degree (vs[k]'(by omega)) :=
      List.getElem_map _
    rw [← h1]
    congr 1
  have hsumT : ∑ v ∈ T, G.degree v = ∑ i ∈ Finset.range t, (degreeSequence G).getD i 0 := by
    rw [List.sum_toFinset _ hnodup_T, list_sum_eq_sum_range]
    have hlen_t : ((vs.take t).map (fun v => G.degree v)).length = t := by
      rw [List.length_map, List.length_take, hlen, min_eq_left ht]
    rw [hlen_t]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen_t]; exact hi),
      Option.getD_some, List.getElem_map, List.getElem_take]
    exact hdeg_at i (by omega)
  have hsumS : ∑ v ∈ S, G.degree v =
      ∑ i ∈ Finset.Ico t (Fintype.card α), (degreeSequence G).getD i 0 := by
    rw [List.sum_toFinset _ hnodup_S, list_sum_eq_sum_range]
    have hlen_s : ((vs.drop t).map (fun v => G.degree v)).length = Fintype.card α - t := by
      rw [List.length_map, List.length_drop, hlen]
    rw [hlen_s]
    have hreindex : ∑ i ∈ Finset.Ico t (Fintype.card α), (degreeSequence G).getD i 0 =
        ∑ i ∈ Finset.range (Fintype.card α - t), (degreeSequence G).getD (t + i) 0 := by
      rw [show Finset.Ico t (Fintype.card α) =
          (Finset.range (Fintype.card α - t)).image (t + ·) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - t, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega]
      rw [Finset.sum_image]
      intro a _ b _ hab; dsimp only at hab; omega
    rw [hreindex]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen_s]; exact hi),
      Option.getD_some, List.getElem_map, List.getElem_drop]
    exact hdeg_at (t + i) (by omega)
  have hmemT : ∀ k (hk : k < t),
      vs[k]'(by omega) ∈ T ∧ G.degree (vs[k]'(by omega)) = (degreeSequence G).getD k 0 := by
    intro k hk
    refine ⟨?_, hdeg_at k (by omega)⟩
    rw [List.mem_toFinset]
    have : (vs.take t)[k]'(by rw [List.length_take, hlen]; omega) = vs[k]'(by omega) :=
      List.getElem_take
    rw [← this]
    exact List.getElem_mem _
  exact ⟨hdisj, hunion, hcardT, hcardS, hsumT, hsumS, hmemT⟩

omit [DecidableEq α] in
/-- **Theorem 1.** If a triangle-free graph has `f = 2`,
then it is bipartite, has minimum degree `1`, and
its degree sequence is compact. -/
theorem theorem1 (G : SimpleGraph α) (h_conn: G.Connected) [DecidableRel G.Adj]
    (h₁ : G.CliqueFree 3) (h₂ : degreeSequenceMultiplicity G = 2) :
    G.IsBipartite ∧ G.minDegree = 1 ∧ HasCompactdegreeSequence G := by
  classical
  set N := Fintype.card α with hN_def
  let ds := degreeSequence G
  let a : ℕ → ℕ := fun k => ds.getD k 0
  have hds_len : ds.length = N := degreeSequence_length G
  have hds_pair : ds.Pairwise (· ≤ ·) := degreeSequence_pairwise G
  have hcount_le : ∀ d, ds.count d ≤ 2 := fun d => h₂ ▸ count_le_degreeSequenceMultiplicity G d
  have hN_ge_two : 2 ≤ N := by
    have hpos : 0 < degreeSequenceMultiplicity G := by omega
    obtain ⟨d, _, hd⟩ := exists_count_eq_degreeSequenceMultiplicity G hpos
    rw [h₂] at hd
    change ds.count d = 2 at hd
    have hle : ds.count d ≤ ds.length := List.count_le_length
    omega
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty α := inferInstance
  -- Properties of `a` on `[0, N)`
  have ha_mono : ∀ i j, i ≤ j → j < N → a i ≤ a j := by
    intro i j hij hj
    simp only [a, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < ds.length),
      List.getElem?_eq_getElem (by omega : j < ds.length), Option.getD_some]
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hds_pair i j (by omega) (by omega) hlt
  have ha_pos : ∀ k, k < N → 1 ≤ a k := by
    intro k hk
    have hmem_ds : a k ∈ ds := by
      simp only [a, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : k < ds.length), Option.getD_some]
      exact List.getElem_mem _
    have hmem_m : a k ∈ Finset.univ.val.map (fun v : α => G.degree v) := by
      rw [← degreeSequence_coe]; exact hmem_ds
    obtain ⟨v, _, hv⟩ := Multiset.mem_map.mp hmem_m
    rw [← hv]
    exact h_conn.preconnected.degree_pos_of_nontrivial v
  have ha_step : ∀ k, k + 2 < N → a k + 1 ≤ a (k + 2) := by
    intro k hk
    have h01 : a k ≤ a (k + 1) := ha_mono k (k + 1) (by omega) (by omega)
    have h12 : a (k + 1) ≤ a (k + 2) := ha_mono (k + 1) (k + 2) (by omega) hk
    by_contra hlt
    have heq1 : a (k + 1) = a k := by omega
    have heq2 : a (k + 2) = a k := by omega
    -- Three distinct indices k, k+1, k+2 in ds all equal a k
    have h3 : 3 ≤ ds.count (a k) := by
      have hk0 : ds[k]'(by omega) = a k := by
        simp [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < ds.length)]
      have hk1 : ds[k + 1]'(by omega) = a k := by
        simpa [a, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : k + 1 < ds.length)] using heq1
      have hk2 : ds[k + 2]'(by omega) = a k := by
        simpa [a, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : k + 2 < ds.length)] using heq2
      have hsplit : ds = ds.take k ++ [ds[k]'(by omega), ds[k + 1]'(by omega), ds[k + 2]'(by omega)] ++ ds.drop (k + 3) := by
        refine List.ext_getElem ?_ ?_
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_append, List.length_append, List.length_take, List.length_cons,
            List.length_nil, List.getElem_take, List.getElem_drop]
          split_ifs with hA hB
          · rfl
          · have hidx : i - min k ds.length = 0 ∨ i - min k ds.length = 1 ∨ i - min k ds.length = 2 := by omega
            rcases hidx with h0 | h1 | h2
            · simp [h0]; congr 1; omega
            · simp [h1]; congr 1; omega
            · simp [h2]; congr 1; omega
          · congr 1; omega
      conv_rhs => rw [hsplit]
      rw [hk0, hk1, hk2]
      simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_nil]
      omega
    have := hcount_le (a k)
    omega
  -- Helper: minDegree = a 0
  have hmin_eq : G.minDegree = a 0 := by
    apply le_antisymm
    · have hmem_ds : a 0 ∈ ds := by
        simp only [a, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 0 < ds.length), Option.getD_some]
        exact List.getElem_mem _
      have hmem_m : a 0 ∈ Finset.univ.val.map (fun v : α => G.degree v) := by
        rw [← degreeSequence_coe]; exact hmem_ds
      obtain ⟨v, _, hv⟩ := Multiset.mem_map.mp hmem_m
      rw [← hv]
      exact G.minDegree_le_degree v
    · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      have hmem_ds : G.minDegree ∈ ds := by
        have hmem_m : G.minDegree ∈ Finset.univ.val.map (fun w : α => G.degree w) :=
          Multiset.mem_map.mpr ⟨v, Finset.mem_univ v, hv.symm⟩
        rw [← degreeSequence_coe] at hmem_m
        exact hmem_m
      obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hmem_ds
      have h0le := ha_mono 0 k (Nat.zero_le k) (by omega)
      have hak : a k = G.minDegree := by
        simp [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hgk]
      omega
  obtain ⟨vs, hnodup, hmem_vs, hlen_vs, hmap_vs⟩ := sorted_vertex_list G
  -- Split N mod 4 into 4 cases
  set n := N / 4
  have hmod4 : N = 4 * n ∨ N = 4 * n + 1 ∨ N = 4 * n + 2 ∨ N = 4 * n + 3 := by omega
  rcases hmod4 with hN0 | hN1 | hN2 | hN3
  · -- Case N = 4 * n (n ≥ 1)
    have hn_pos : 1 ≤ n := by omega
    obtain ⟨hdisj, hunion, hcardT, hcardS, hsumT, hsumS, hmemT⟩ :=
      partition_from_sorted_list G hnodup hmem_vs hlen_vs hmap_vs (2 * n) (by omega)
    set T := (vs.take (2 * n)).toFinset
    set S := (vs.drop (2 * n)).toFinset
    change ∑ v ∈ T, G.degree v = ∑ i ∈ Finset.range (2 * n), a i at hsumT
    change ∑ v ∈ S, G.degree v = ∑ i ∈ Finset.Ico (2 * n) N, a i at hsumS
    have hid := sum_degree_partition_identity G T S hdisj hunion
    have hmantel : #(G.induce (S : Set α)).edgeFinset ≤ turanNumber S.card 2 := by
      have hle := SimpleGraph.CliqueFree.card_edgeFinset_le (G := G.induce (S : Set α)) (r := 2)
        (induce_cliqueFree G h₁ (S : Set α))
      have hcardS_coe : Fintype.card (S : Set α) = S.card := Fintype.card_coe S
      rwa [hcardS_coe] at hle
    have hturan_val : turanNumber S.card 2 = n * n := by
      rw [turanNumber_two, hcardS, show N - 2 * n = 2 * n by omega]
      have : (2 * n) ^ 2 = 4 * (n * n) := by ring
      rw [this]; omega
    have hreindex : ∑ i ∈ Finset.Ico (2 * n) N, a i =
        ∑ i ∈ Finset.range (2 * n), a (i + 2 * n) := by
      rw [show Finset.Ico (2 * n) N = (Finset.range (2 * n)).image (· + 2 * n) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 2 * n, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega]
      rw [Finset.sum_image]; intro x _ y _ hxy; dsimp only at hxy; omega
    have hpt : ∀ i ∈ Finset.range (2 * n), a i + n ≤ a (i + 2 * n) := fun i hi =>
      seq_step_mul ha_step n i (by simp only [Finset.mem_range] at hi; omega)
    have hmul : 2 * n * n = 2 * (n * n) := by ring
    have hlow : ∑ i ∈ Finset.range (2 * n), a i + 2 * (n * n) ≤
        ∑ i ∈ Finset.range (2 * n), a (i + 2 * n) := by
      calc ∑ i ∈ Finset.range (2 * n), a i + 2 * (n * n)
          = ∑ i ∈ Finset.range (2 * n), (a i + n) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hmul]
        _ ≤ ∑ i ∈ Finset.range (2 * n), a (i + 2 * n) := Finset.sum_le_sum hpt
    rw [hsumS, hsumT, hreindex] at hid
    have hT0 : #(G.induce (T : Set α)).edgeFinset = 0 := by omega
    have hSmax : #(G.induce (S : Set α)).edgeFinset = turanNumber S.card 2 := by omega
    have hsum_eq : ∑ i ∈ Finset.range (2 * n), (a i + n) =
        ∑ i ∈ Finset.range (2 * n), a (i + 2 * n) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hmul]
      omega
    have hpt_eq : ∀ i ∈ Finset.range (2 * n), a (i + 2 * n) = a i + n := fun i hi =>
      ((Finset.sum_eq_sum_iff_of_le hpt).mp hsum_eq i hi).symm
    obtain ⟨hbip, hdegT⟩ := isBipartite_and_deg_bound_of_turan G h₁ T S hdisj hunion hT0 hSmax
    have hmin1 : G.minDegree = 1 := by
      obtain ⟨huT, hudeq⟩ := hmemT (2 * n - 1) (by omega)
      change G.degree _ = a (2 * n - 1) at hudeq
      have hub : a (2 * n - 1) ≤ n := by
        have h1 := hdegT _ huT
        rw [hudeq, hcardS, show N - 2 * n = 2 * n by omega] at h1
        omega
      have hlb : a 1 + (n - 1) ≤ a (2 * n - 1) := by
        have := seq_step_mul ha_step (n - 1) 1 (by omega)
        rwa [show 1 + 2 * (n - 1) = 2 * n - 1 by omega] at this
      have h01 := ha_mono 0 1 (by omega) (by omega)
      have h0pos := ha_pos 0 (by omega)
      rw [hmin_eq]; omega
    have hcomp : HasCompactdegreeSequence G := by
      intro k hk
      change k + 2 < N at hk
      by_cases hkt : k < 2 * n
      · exact seq_first_step_eq ha_step hn_pos (by omega) (hpt_eq k (Finset.mem_range.mpr hkt))
      · have hi : k + 2 - 2 * n < 2 * n := by omega
        have heq := hpt_eq (k + 2 - 2 * n) (Finset.mem_range.mpr hi)
        have hlast := seq_last_step_eq ha_step hn_pos (by omega) heq
        rwa [show k + 2 - 2 * n + 2 * n = k + 2 by omega,
          show k + 2 - 2 * n + 2 * (n - 1) = k by omega] at hlast
    exact ⟨hbip, hmin1, hcomp⟩
  · -- Case N = 4 * n + 1 (impossible)
    obtain ⟨hdisj, hunion, hcardT, hcardS, hsumT, hsumS, _⟩ :=
      partition_from_sorted_list G hnodup hmem_vs hlen_vs hmap_vs (2 * n) (by omega)
    set T := (vs.take (2 * n)).toFinset
    set S := (vs.drop (2 * n)).toFinset
    change ∑ v ∈ T, G.degree v = ∑ i ∈ Finset.range (2 * n), a i at hsumT
    change ∑ v ∈ S, G.degree v = ∑ i ∈ Finset.Ico (2 * n) N, a i at hsumS
    have hid := sum_degree_partition_identity G T S hdisj hunion
    have hmantel : #(G.induce (S : Set α)).edgeFinset ≤ turanNumber S.card 2 := by
      have hle := SimpleGraph.CliqueFree.card_edgeFinset_le (G := G.induce (S : Set α)) (r := 2)
        (induce_cliqueFree G h₁ (S : Set α))
      have hcardS_coe : Fintype.card (S : Set α) = S.card := Fintype.card_coe S
      rwa [hcardS_coe] at hle
    have hturan_val : turanNumber S.card 2 = n * n + n := by
      rw [turanNumber_two, hcardS, show N - 2 * n = 2 * n + 1 by omega]
      have : (2 * n + 1) ^ 2 = 4 * (n * n + n) + 1 := by ring
      rw [this]; omega
    have hsplit_S : ∑ i ∈ Finset.Ico (2 * n) N, a i =
        ∑ i ∈ Finset.Ico (2 * n) (4 * n), a i + a (4 * n) := by
      rw [show Finset.Ico (2 * n) N = insert (4 * n) (Finset.Ico (2 * n) (4 * n)) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), add_comm]
    have hreindex : ∑ i ∈ Finset.Ico (2 * n) (4 * n), a i =
        ∑ i ∈ Finset.range (2 * n), a (i + 2 * n) := by
      rw [show Finset.Ico (2 * n) (4 * n) = (Finset.range (2 * n)).image (· + 2 * n) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 2 * n, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega]
      rw [Finset.sum_image]; intro x _ y _ hxy; dsimp only at hxy; omega
    have hmul : 2 * n * n = 2 * (n * n) := by ring
    have hlow1 : ∑ i ∈ Finset.range (2 * n), a i + 2 * (n * n) ≤
        ∑ i ∈ Finset.range (2 * n), a (i + 2 * n) := by
      calc ∑ i ∈ Finset.range (2 * n), a i + 2 * (n * n)
          = ∑ i ∈ Finset.range (2 * n), (a i + n) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hmul]
        _ ≤ ∑ i ∈ Finset.range (2 * n), a (i + 2 * n) :=
            Finset.sum_le_sum fun i hi =>
              seq_step_mul ha_step n i (by simp only [Finset.mem_range] at hi; omega)
    have hlast : 2 * n + 1 ≤ a (4 * n) := by
      have h0 := ha_pos 0 (by omega)
      have hstep := seq_step_mul ha_step (2 * n) 0 (by omega)
      rw [show 0 + 2 * (2 * n) = 4 * n by ring] at hstep
      omega
    rw [hsumS, hsumT, hsplit_S, hreindex] at hid
    omega
  · -- Case N = 4 * n + 2
    obtain ⟨hdisj, hunion, hcardT, hcardS, hsumT, hsumS, hmemT⟩ :=
      partition_from_sorted_list G hnodup hmem_vs hlen_vs hmap_vs (2 * n + 1) (by omega)
    set T := (vs.take (2 * n + 1)).toFinset
    set S := (vs.drop (2 * n + 1)).toFinset
    change ∑ v ∈ T, G.degree v = ∑ i ∈ Finset.range (2 * n + 1), a i at hsumT
    change ∑ v ∈ S, G.degree v = ∑ i ∈ Finset.Ico (2 * n + 1) N, a i at hsumS
    have hid := sum_degree_partition_identity G T S hdisj hunion
    have hmantel : #(G.induce (S : Set α)).edgeFinset ≤ turanNumber S.card 2 := by
      have hle := SimpleGraph.CliqueFree.card_edgeFinset_le (G := G.induce (S : Set α)) (r := 2)
        (induce_cliqueFree G h₁ (S : Set α))
      have hcardS_coe : Fintype.card (S : Set α) = S.card := Fintype.card_coe S
      rwa [hcardS_coe] at hle
    have hturan_val : turanNumber S.card 2 = n * n + n := by
      rw [turanNumber_two, hcardS, show N - (2 * n + 1) = 2 * n + 1 by omega]
      have : (2 * n + 1) ^ 2 = 4 * (n * n + n) + 1 := by ring
      rw [this]; omega
    have hsplit_S : ∑ i ∈ Finset.Ico (2 * n + 1) N, a i =
        a (2 * n + 1) + ∑ i ∈ Finset.Ico (2 * n + 2) N, a i := by
      rw [show Finset.Ico (2 * n + 1) N = insert (2 * n + 1) (Finset.Ico (2 * n + 2) N) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
    have hsplit_T : ∑ i ∈ Finset.range (2 * n + 1), a i =
        ∑ i ∈ Finset.range (2 * n), a i + a (2 * n) := by
      rw [Finset.sum_range_succ]
    have hreindex : ∑ i ∈ Finset.Ico (2 * n + 2) N, a i =
        ∑ i ∈ Finset.range (2 * n), a (i + 2 * (n + 1)) := by
      rw [show Finset.Ico (2 * n + 2) N = (Finset.range (2 * n)).image (· + 2 * (n + 1)) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 2 * (n + 1), by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega]
      rw [Finset.sum_image]; intro x _ y _ hxy; dsimp only at hxy; omega
    have hpt : ∀ i ∈ Finset.range (2 * n), a i + (n + 1) ≤ a (i + 2 * (n + 1)) := fun i hi =>
      seq_step_mul ha_step (n + 1) i (by simp only [Finset.mem_range] at hi; omega)
    have hmul : 2 * n * (n + 1) = 2 * (n * n + n) := by ring
    have hlow : ∑ i ∈ Finset.range (2 * n), a i + 2 * (n * n + n) ≤
        ∑ i ∈ Finset.range (2 * n), a (i + 2 * (n + 1)) := by
      calc ∑ i ∈ Finset.range (2 * n), a i + 2 * (n * n + n)
          = ∑ i ∈ Finset.range (2 * n), (a i + (n + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hmul]
        _ ≤ ∑ i ∈ Finset.range (2 * n), a (i + 2 * (n + 1)) := Finset.sum_le_sum hpt
    have hmid : a (2 * n) ≤ a (2 * n + 1) := ha_mono (2 * n) (2 * n + 1) (by omega) (by omega)
    rw [hsumS, hsumT, hsplit_S, hsplit_T, hreindex] at hid
    have hT0 : #(G.induce (T : Set α)).edgeFinset = 0 := by omega
    have hSmax : #(G.induce (S : Set α)).edgeFinset = turanNumber S.card 2 := by omega
    have hsum_eq : ∑ i ∈ Finset.range (2 * n), (a i + (n + 1)) =
        ∑ i ∈ Finset.range (2 * n), a (i + 2 * (n + 1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hmul]
      omega
    have hpt_eq : ∀ i ∈ Finset.range (2 * n), a (i + 2 * (n + 1)) = a i + (n + 1) := fun i hi =>
      ((Finset.sum_eq_sum_iff_of_le hpt).mp hsum_eq i hi).symm
    obtain ⟨hbip, hdegT⟩ := isBipartite_and_deg_bound_of_turan G h₁ T S hdisj hunion hT0 hSmax
    have hmin1 : G.minDegree = 1 := by
      obtain ⟨huT, hudeq⟩ := hmemT (2 * n) (by omega)
      change G.degree _ = a (2 * n) at hudeq
      have hub : a (2 * n) ≤ n + 1 := by
        have h1 := hdegT _ huT
        rw [hudeq, hcardS, show N - (2 * n + 1) = 2 * n + 1 by omega] at h1
        omega
      have hlb : a 0 + n ≤ a (2 * n) := by
        have := seq_step_mul ha_step n 0 (by omega)
        rwa [zero_add] at this
      have h0pos := ha_pos 0 (by omega)
      rw [hmin_eq]; omega
    have hcomp : HasCompactdegreeSequence G := by
      intro k hk
      change k + 2 < N at hk
      by_cases hkt : k < 2 * n
      · exact seq_first_step_eq ha_step (Nat.succ_pos n) (by omega)
          (hpt_eq k (Finset.mem_range.mpr hkt))
      · have hi : k - 2 * n < 2 * n := by omega
        have heq := hpt_eq (k - 2 * n) (Finset.mem_range.mpr hi)
        have hlast := seq_last_step_eq ha_step (Nat.succ_pos n) (by omega) heq
        rwa [show k - 2 * n + 2 * (n + 1) = k + 2 by omega,
          show k - 2 * n + 2 * (n + 1 - 1) = k by omega] at hlast
    exact ⟨hbip, hmin1, hcomp⟩
  · -- Case N = 4 * n + 3
    obtain ⟨hdisj, hunion, hcardT, hcardS, hsumT, hsumS, _⟩ :=
      partition_from_sorted_list G hnodup hmem_vs hlen_vs hmap_vs (2 * n + 1) (by omega)
    set T := (vs.take (2 * n + 1)).toFinset
    set S := (vs.drop (2 * n + 1)).toFinset
    change ∑ v ∈ T, G.degree v = ∑ i ∈ Finset.range (2 * n + 1), a i at hsumT
    change ∑ v ∈ S, G.degree v = ∑ i ∈ Finset.Ico (2 * n + 1) N, a i at hsumS
    have hid := sum_degree_partition_identity G T S hdisj hunion
    have hmantel : #(G.induce (S : Set α)).edgeFinset ≤ turanNumber S.card 2 := by
      have hle := SimpleGraph.CliqueFree.card_edgeFinset_le (G := G.induce (S : Set α)) (r := 2)
        (induce_cliqueFree G h₁ (S : Set α))
      have hcardS_coe : Fintype.card (S : Set α) = S.card := Fintype.card_coe S
      rwa [hcardS_coe] at hle
    have hturan_val : turanNumber S.card 2 = n * n + 2 * n + 1 := by
      rw [turanNumber_two, hcardS, show N - (2 * n + 1) = 2 * n + 2 by omega]
      have : (2 * n + 2) ^ 2 = 4 * (n * n + 2 * n + 1) := by ring
      rw [this]; omega
    have hsplit_S : ∑ i ∈ Finset.Ico (2 * n + 1) N, a i =
        a (2 * n + 1) + ∑ i ∈ Finset.Ico (2 * n + 2) N, a i := by
      rw [show Finset.Ico (2 * n + 1) N = insert (2 * n + 1) (Finset.Ico (2 * n + 2) N) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
    have hreindex : ∑ i ∈ Finset.Ico (2 * n + 2) N, a i =
        ∑ i ∈ Finset.range (2 * n + 1), a (i + 2 * (n + 1)) := by
      rw [show Finset.Ico (2 * n + 2) N = (Finset.range (2 * n + 1)).image (· + 2 * (n + 1)) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 2 * (n + 1), by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega]
      rw [Finset.sum_image]; intro x _ y _ hxy; dsimp only at hxy; omega
    have hpt : ∀ i ∈ Finset.range (2 * n + 1), a i + (n + 1) ≤ a (i + 2 * (n + 1)) := fun i hi =>
      seq_step_mul ha_step (n + 1) i (by simp only [Finset.mem_range] at hi; omega)
    have hmul : (2 * n + 1) * (n + 1) = 2 * (n * n) + 3 * n + 1 := by ring
    have hlow : ∑ i ∈ Finset.range (2 * n + 1), a i + (2 * (n * n) + 3 * n + 1) ≤
        ∑ i ∈ Finset.range (2 * n + 1), a (i + 2 * (n + 1)) := by
      calc ∑ i ∈ Finset.range (2 * n + 1), a i + (2 * (n * n) + 3 * n + 1)
          = ∑ i ∈ Finset.range (2 * n + 1), (a i + (n + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hmul]
        _ ≤ ∑ i ∈ Finset.range (2 * n + 1), a (i + 2 * (n + 1)) := Finset.sum_le_sum hpt
    have hmid : a 1 + n ≤ a (2 * n + 1) := by
      have := seq_step_mul ha_step n 1 (by omega)
      rwa [show 1 + 2 * n = 2 * n + 1 by ring] at this
    have h01 := ha_mono 0 1 (by omega) (by omega)
    have h0pos := ha_pos 0 (by omega)
    rw [hsumS, hsumT, hsplit_S, hreindex] at hid
    have hT0 : #(G.induce (T : Set α)).edgeFinset = 0 := by omega
    have hSmax : #(G.induce (S : Set α)).edgeFinset = turanNumber S.card 2 := by omega
    have hsum_eq : ∑ i ∈ Finset.range (2 * n + 1), (a i + (n + 1)) =
        ∑ i ∈ Finset.range (2 * n + 1), a (i + 2 * (n + 1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hmul]
      omega
    have hpt_eq : ∀ i ∈ Finset.range (2 * n + 1), a (i + 2 * (n + 1)) = a i + (n + 1) := fun i hi =>
      ((Finset.sum_eq_sum_iff_of_le hpt).mp hsum_eq i hi).symm
    obtain ⟨hbip, _⟩ := isBipartite_and_deg_bound_of_turan G h₁ T S hdisj hunion hT0 hSmax
    have hmin1 : G.minDegree = 1 := by rw [hmin_eq]; omega
    have hcomp : HasCompactdegreeSequence G := by
      intro k hk
      change k + 2 < N at hk
      by_cases hkt : k < 2 * n + 1
      · exact seq_first_step_eq ha_step (Nat.succ_pos n) (by omega)
          (hpt_eq k (Finset.mem_range.mpr hkt))
      · have hi : k - 2 * n < 2 * n + 1 := by omega
        have heq := hpt_eq (k - 2 * n) (Finset.mem_range.mpr hi)
        have hlast := seq_last_step_eq ha_step (Nat.succ_pos n) (by omega) heq
        rwa [show k - 2 * n + 2 * (n + 1) = k + 2 by omega,
          show k - 2 * n + 2 * (n + 1 - 1) = k by omega] at hlast
    exact ⟨hbip, hmin1, hcomp⟩

/-! ### Helper construction and lemmas for Theorem 2 -/

private def blockAdj {m : ℕ} (k l : Fin 4) (i j : Fin m) : Prop :=
  match k.val, l.val with
  | 0, 2 => m ≤ i.val + j.val + 1
  | 0, 3 => True
  | 1, 1 => True
  | 1, 3 => m ≤ i.val + j.val + 1
  | 2, 0 => m ≤ i.val + j.val + 1
  | 2, 1 => True
  | 2, 2 => True
  | 2, 3 => True
  | 3, 0 => True
  | 3, 1 => m ≤ i.val + j.val + 1
  | 3, 2 => True
  | 3, 3 => True
  | _, _ => False

private instance instDecidableBlockAdj {m : ℕ} (k l : Fin 4) (i j : Fin m) :
    Decidable (blockAdj k l i j) := by
  unfold blockAdj
  split <;> infer_instance

private lemma card_half_graph_row {m : ℕ} (i : Fin m) :
    (Finset.univ.filter fun j : Fin m => m ≤ i.val + j.val + 1).card = i.val + 1 := by
  have hbij : (Finset.univ.filter fun j : Fin m => m ≤ i.val + j.val + 1).card =
      (Finset.range (i.val + 1)).card := by
    refine Finset.card_bij (fun j _ => j.val - (m - 1 - i.val)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact Fin.ext (by omega)
    · intro t ht
      simp only [Finset.mem_range] at ht
      refine ⟨⟨t + (m - 1 - i.val), by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Finset.card_range]

private lemma card_half_graph_col {m : ℕ} (j : Fin m) :
    (Finset.univ.filter fun i : Fin m => m ≤ i.val + j.val + 1).card = j.val + 1 := by
  have : (Finset.univ.filter fun i : Fin m => m ≤ i.val + j.val + 1) =
      (Finset.univ.filter fun i : Fin m => m ≤ j.val + i.val + 1) := by
    ext i; simp [add_comm]
  rw [this, card_half_graph_row]

private lemma card_blockAdj_row {m : ℕ} (k : Fin 4) (i : Fin m) :
    (Finset.univ.filter fun p : Fin 4 × Fin m => blockAdj k p.1 i p.2).card =
      if k.val < 2 then m + i.val + 1 else 3 * m + i.val + 1 := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
  fin_cases k
  · simp [blockAdj, card_half_graph_row]; omega
  · simp [blockAdj, card_half_graph_row]; omega
  · simp [blockAdj, card_half_graph_row]; omega
  · simp [blockAdj, card_half_graph_row]; omega

private lemma card_blockAdj_col {m : ℕ} (l : Fin 4) (j : Fin m) :
    (Finset.univ.filter fun p : Fin 4 × Fin m => blockAdj p.1 l p.2 j).card =
      match l.val with
      | 0 => m + j.val + 1
      | 1 => 2 * m + j.val + 1
      | 2 => 2 * m + j.val + 1
      | _ => 3 * m + j.val + 1 := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
  fin_cases l
  · simp [blockAdj, card_half_graph_col]; omega
  · simp [blockAdj, card_half_graph_col]; omega
  · simp [blockAdj, card_half_graph_col]; omega
  · simp [blockAdj, card_half_graph_col]; omega

private lemma card_filter_le_one_of_inj {ι : Type*} [Fintype ι] {f : ι → ℕ}
    (hf : Function.Injective f) (d : ℕ) :
    (Finset.univ.filter fun x : ι => f x = d).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hf (ha.trans hb.symm)

private lemma card_filter_le_ite_of_range {ι : Type*} [Fintype ι] {f : ι → ℕ} {d : ℕ}
    (hf : Function.Injective f) {P : Prop} [Decidable P]
    (hP : ∀ x : ι, f x = d → P) :
    (Finset.univ.filter fun x : ι => f x = d).card ≤ if P then 1 else 0 := by
  split_ifs with hp
  · exact card_filter_le_one_of_inj hf d
  · exact Nat.le_zero.mpr (Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun x _ hx => hp (hP x hx)))

private lemma count_le_three_of_degrees {n m R : ℕ} (hm_ge_2n : 2 * n ≤ m)
    (hm_gt_R : R < m) (hm_pos : 0 < m)
    (deg : Fin n ⊕ (Bool × Fin 4 × Fin m) → ℕ)
    (hdeg_inl : ∀ u : Fin n, deg (Sum.inl u) = n + u.val)
    (hdeg_false : ∀ k : Fin 4, ∀ i : Fin m,
      deg (Sum.inr (false, k, i)) = if k.val < 2 then m + i.val + 1 else 3 * m + i.val + 1)
    (hdeg_true : ∀ l : Fin 4, ∀ j : Fin m,
      deg (Sum.inr (true, l, j)) =
        match l.val with
        | 0 => m + j.val + 1
        | 1 => 2 * m + j.val + 1 + (if j.val < R then 1 else 0)
        | 2 => 2 * m + j.val + 1
        | _ => 3 * m + j.val + 1) :
    (∀ d : ℕ, (Finset.univ.filter fun x => deg x = d).card ≤ 3) ∧
      (∃ d : ℕ, (Finset.univ.filter fun x => deg x = d).card = 3) := by
  let V := Fin n ⊕ (Bool × Fin 4 × Fin m)
  have hcount_le3 : ∀ d : ℕ, (Finset.univ.filter fun x : V => deg x = d).card ≤ 3 := by
    intro d
    have hsum : (Finset.univ.filter fun x : V => deg x = d).card =
        (Finset.univ.filter fun u : Fin n => deg (Sum.inl u) = d).card +
        ∑ k : Fin 4, (Finset.univ.filter fun i : Fin m => deg (Sum.inr (false, k, i)) = d).card +
        ∑ l : Fin 4, (Finset.univ.filter fun j : Fin m => deg (Sum.inr (true, l, j)) = d).card := by
      simp only [Finset.card_filter, V, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
      omega
    rw [hsum, Fin.sum_univ_four, Fin.sum_univ_four]
    have c_inl : (Finset.univ.filter fun u : Fin n => deg (Sum.inl u) = d).card ≤
        if d < 2 * n then 1 else 0 :=
      card_filter_le_ite_of_range
        (fun a b hab => Fin.ext (by rw [hdeg_inl, hdeg_inl] at hab; omega))
        (fun u hu => by rw [hdeg_inl] at hu; omega)
    have c_f0 : (Finset.univ.filter fun i : Fin m => deg (Sum.inr (false, 0, i)) = d).card ≤
        if m + 1 ≤ d ∧ d ≤ 2 * m then 1 else 0 :=
      card_filter_le_ite_of_range
        (fun a b hab => Fin.ext (by simp only [hdeg_false, Fin.val_zero, Nat.zero_lt_two, ↓reduceIte] at hab; omega))
        (fun i hi => by simp only [hdeg_false, Fin.val_zero, Nat.zero_lt_two, ↓reduceIte] at hi; omega)
    have c_f1 : (Finset.univ.filter fun i : Fin m => deg (Sum.inr (false, 1, i)) = d).card ≤
        if m + 1 ≤ d ∧ d ≤ 2 * m then 1 else 0 :=
      card_filter_le_ite_of_range
        (fun a b hab => Fin.ext (by simp only [hdeg_false, Fin.val_one, Nat.one_lt_two, ↓reduceIte] at hab; omega))
        (fun i hi => by simp only [hdeg_false, Fin.val_one, Nat.one_lt_two, ↓reduceIte] at hi; omega)
    have c_f2 : (Finset.univ.filter fun i : Fin m => deg (Sum.inr (false, 2, i)) = d).card ≤
        if 3 * m + 1 ≤ d ∧ d ≤ 4 * m then 1 else 0 :=
      card_filter_le_ite_of_range
        (fun a b hab => Fin.ext (by simp only [hdeg_false, Fin.val_two, lt_irrefl, ↓reduceIte] at hab; omega))
        (fun i hi => by simp only [hdeg_false, Fin.val_two, lt_irrefl, ↓reduceIte] at hi; omega)
    have c_f3 : (Finset.univ.filter fun i : Fin m => deg (Sum.inr (false, 3, i)) = d).card ≤
        if 3 * m + 1 ≤ d ∧ d ≤ 4 * m then 1 else 0 :=
      card_filter_le_ite_of_range
        (fun a b hab => Fin.ext (by
          have h3 : ¬ ((3 : Fin 4).val < 2) := by decide
          simp only [hdeg_false, h3, ↓reduceIte] at hab; omega))
        (fun i hi => by
          have h3 : ¬ ((3 : Fin 4).val < 2) := by decide
          simp only [hdeg_false, h3, ↓reduceIte] at hi; omega)
    have c_t0 : (Finset.univ.filter fun j : Fin m => deg (Sum.inr (true, 0, j)) = d).card ≤
        if m + 1 ≤ d ∧ d ≤ 2 * m then 1 else 0 :=
      card_filter_le_ite_of_range
        (fun a b hab => Fin.ext (by simp only [hdeg_true, Fin.val_zero] at hab; omega))
        (fun j hj => by simp only [hdeg_true, Fin.val_zero] at hj; omega)
    have c_t1 : (Finset.univ.filter fun j : Fin m => deg (Sum.inr (true, 1, j)) = d).card ≤
        if 2 * m + 1 ≤ d ∧ d ≤ 3 * m then 2 else 0 := by
      split_ifs with hd
      · have hsub : (Finset.univ.filter fun j : Fin m => deg (Sum.inr (true, 1, j)) = d) ⊆
            (Finset.univ.filter fun j : Fin m => 2 * m + j.val + 2 = d) ∪
            (Finset.univ.filter fun j : Fin m => 2 * m + j.val + 1 = d) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
          simp only [hdeg_true, Fin.val_one] at hj
          split_ifs at hj with hR
          · left; omega
          · right; omega
        have h1 : (Finset.univ.filter fun j : Fin m => 2 * m + j.val + 2 = d).card ≤ 1 :=
          card_filter_le_one_of_inj (fun a b hab => Fin.ext (by omega)) d
        have h2 : (Finset.univ.filter fun j : Fin m => 2 * m + j.val + 1 = d).card ≤ 1 :=
          card_filter_le_one_of_inj (fun a b hab => Fin.ext (by omega)) d
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      · exact Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ hj => by
          simp only [hdeg_true, Fin.val_one] at hj
          split_ifs at hj with hR <;> omega))
    have c_t2 : (Finset.univ.filter fun j : Fin m => deg (Sum.inr (true, 2, j)) = d).card ≤
        if 2 * m + 1 ≤ d ∧ d ≤ 3 * m then 1 else 0 :=
      card_filter_le_ite_of_range
        (fun a b hab => Fin.ext (by simp only [hdeg_true, Fin.val_two] at hab; omega))
        (fun j hj => by simp only [hdeg_true, Fin.val_two] at hj; omega)
    have c_t3 : (Finset.univ.filter fun j : Fin m => deg (Sum.inr (true, 3, j)) = d).card ≤
        if 3 * m + 1 ≤ d ∧ d ≤ 4 * m then 1 else 0 :=
      card_filter_le_ite_of_range
        (fun a b hab => Fin.ext (by
          have h3 : (3 : Fin 4).val = 3 := rfl
          simp only [hdeg_true, h3] at hab; omega))
        (fun j hj => by
          have h3 : (3 : Fin 4).val = 3 := rfl
          simp only [hdeg_true, h3] at hj; omega)
    by_cases h1 : d < 2 * n
    · have h2 : ¬ (m + 1 ≤ d ∧ d ≤ 2 * m) := by omega
      have h3 : ¬ (2 * m + 1 ≤ d ∧ d ≤ 3 * m) := by omega
      have h4 : ¬ (3 * m + 1 ≤ d ∧ d ≤ 4 * m) := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte] at c_inl c_f0 c_f1 c_f2 c_f3 c_t0 c_t1 c_t2 c_t3
      omega
    · by_cases h2 : m + 1 ≤ d ∧ d ≤ 2 * m
      · have h3 : ¬ (2 * m + 1 ≤ d ∧ d ≤ 3 * m) := by omega
        have h4 : ¬ (3 * m + 1 ≤ d ∧ d ≤ 4 * m) := by omega
        simp only [h1, h2, h3, h4, and_self, ↓reduceIte] at c_inl c_f0 c_f1 c_f2 c_f3 c_t0 c_t1 c_t2 c_t3
        omega
      · by_cases h3 : 2 * m + 1 ≤ d ∧ d ≤ 3 * m
        · have h4 : ¬ (3 * m + 1 ≤ d ∧ d ≤ 4 * m) := by omega
          simp only [h1, h2, h3, h4, and_self, ↓reduceIte] at c_inl c_f0 c_f1 c_f2 c_f3 c_t0 c_t1 c_t2 c_t3
          omega
        · by_cases h4 : 3 * m + 1 ≤ d ∧ d ≤ 4 * m
          · simp only [h1, h2, h3, h4, and_self, ↓reduceIte] at c_inl c_f0 c_f1 c_f2 c_f3 c_t0 c_t1 c_t2 c_t3
            omega
          · simp only [h1, h2, h3, h4, ↓reduceIte] at c_inl c_f0 c_f1 c_f2 c_f3 c_t0 c_t1 c_t2 c_t3
            omega
  have hex3 : ∃ d : ℕ, (Finset.univ.filter fun x : V => deg x = d).card = 3 := by
    refine ⟨m + 1, ?_⟩
    apply le_antisymm (hcount_le3 (m + 1))
    let z0 : Fin m := ⟨0, hm_pos⟩
    let S3 : Finset V :=
      {Sum.inr (false, 0, z0), Sum.inr (false, 1, z0), Sum.inr (true, 0, z0)}
    have hsub : S3 ⊆ Finset.univ.filter (fun x : V => deg x = m + 1) := by
      intro x hx
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      · simp only [hdeg_false, Fin.val_zero, Nat.zero_lt_two, ↓reduceIte, z0, add_zero]
      · simp only [hdeg_false, Fin.val_one, Nat.one_lt_two, ↓reduceIte, z0, add_zero]
      · simp only [hdeg_true, Fin.val_zero, z0, add_zero]
    have hcard3 : S3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        intro h; cases h
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_⟩ <;> (intro h; cases h)
    exact hcard3 ▸ Finset.card_le_card hsub
  exact ⟨hcount_le3, hex3⟩

private lemma exists_triangleFree_f3_base {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj) (_ : G ↪g H),
      H.CliqueFree 3 ∧ degreeSequenceMultiplicity H = 3 := by
  classical
  -- Target extra degree r(u) so that deg_G(u) + r(u) = n + u.val
  let r : Fin n → ℕ := fun u => n + u.val - G.degree u
  have hr_ge : ∀ u : Fin n, 1 ≤ r u := fun u => by
    have hlt : G.degree u < n := by simpa using G.degree_lt_card_verts u
    simp only [r]; omega
  have hr_add : ∀ u : Fin n, G.degree u + r u = n + u.val := fun u => by
    have hlt : G.degree u < n := by simpa using G.degree_lt_card_verts u
    simp only [r]; omega
  let offset : ℕ → ℕ := fun k => ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val < k), r u
  have hoffset_zero : offset 0 = 0 := by simp [offset]
  have hoffset_succ : ∀ u : Fin n, offset (u.val + 1) = offset u.val + r u := by
    intro u
    simp only [offset]
    have hset : Finset.univ.filter (fun w : Fin n => w.val < u.val + 1) =
        insert u (Finset.univ.filter (fun w : Fin n => w.val < u.val)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_insert (by simp), add_comm]
  have hoffset_mono : Monotone offset := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; omega)
  let R : ℕ := offset n
  have hoffset_le_R : ∀ u : Fin n, offset u.val + r u ≤ R := fun u => by
    rw [← hoffset_succ u]
    exact hoffset_mono (by omega)
  let m : ℕ := max (2 * n) (R + 1)
  have hm_ge_2n : 2 * n ≤ m := le_max_left _ _
  have hm_gt_R : R < m := by omega
  have hm_pos : 0 < m := by omega
  -- Disjointness and exact covering of [0, R) by intervals [offset u, offset u + r u)
  have hdisj_int : ∀ u v : Fin n, ∀ j : ℕ,
      offset u.val ≤ j → j < offset u.val + r u →
      offset v.val ≤ j → j < offset v.val + r v → u = v := by
    intro u v j hu1 hu2 hv1 hv2
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : offset u.val + r u ≤ offset v.val := by
        rw [← hoffset_succ u]
        exact hoffset_mono (by omega)
      omega
    · have h1 : offset v.val + r v ≤ offset u.val := by
        rw [← hoffset_succ v]
        exact hoffset_mono (by omega)
      omega
  have hcover : ∀ j : ℕ, j < R → ∃ u : Fin n, offset u.val ≤ j ∧ j < offset u.val + r u := by
    intro j hj
    let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n => j < offset (u.val + 1)
    have hSne : S.Nonempty := by
      refine ⟨⟨n - 1, by omega⟩, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [show n - 1 + 1 = n by omega]
    let u := S.min' hSne
    have hu_mem : u ∈ S := Finset.min'_mem S hSne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
    refine ⟨u, ?_, by rwa [← hoffset_succ u]⟩
    by_cases hu0 : u.val = 0
    · rw [hu0, hoffset_zero]; omega
    · let u' : Fin n := ⟨u.val - 1, by omega⟩
      have hu'_not : u' ∉ S := by
        intro hmem
        have hle : u ≤ u' := Finset.min'_le S u' hmem
        have : u.val ≤ u.val - 1 := hle
        omega
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu'_not
      rwa [show u'.val + 1 = u.val by simp [u']; omega] at hu'_not
  -- Construct graph H on V = Fin n ⊕ (Bool × Fin 4 × Fin m)
  let V := Fin n ⊕ (Bool × Fin 4 × Fin m)
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr (false, k, i), Sum.inr (true, l, j) => blockAdj k l i j
    | Sum.inr (true, l, j), Sum.inr (false, k, i) => blockAdj k l i j
    | Sum.inl u, Sum.inr (true, l, j) =>
        l.val = 1 ∧ offset u.val ≤ j.val ∧ j.val < offset u.val + r u
    | Sum.inr (true, l, j), Sum.inl u =>
        l.val = 1 ∧ offset u.val ≤ j.val ∧ j.val < offset u.val + r u
    | _, _ => False
  let H : SimpleGraph V :=
    { Adj := adj
      symm := ⟨by
        intro x y hxy
        rcases x with u | ⟨bx, kx, ix⟩ <;> rcases y with v | ⟨by_, ky, iy⟩
        · exact G.symm.symm u v hxy
        · cases by_ <;> exact hxy
        · cases bx <;> exact hxy
        · cases bx <;> cases by_ <;> exact hxy⟩
      loopless := ⟨by
        intro x hx
        rcases x with u | ⟨bx, kx, ix⟩
        · exact G.ne_of_adj hx rfl
        · cases bx <;> exact hx⟩ }
  -- Induced embedding G ↪g H
  let emb : G ↪g H :=
    { toFun := Sum.inl
      inj' := Sum.inl_injective
      map_rel_iff' := by intro u v; rfl }
  -- H is triangle-free
  have hH_cf : H.CliqueFree 3 := by
    intro s hs
    rw [SimpleGraph.is3Clique_iff] at hs
    rcases hs with ⟨x, y, z, hxy, hxz, hyz, -⟩
    rcases x with ux | ⟨bx, kx, ix⟩ <;>
      rcases y with uy | ⟨by_, ky, iy⟩ <;>
      rcases z with uz | ⟨bz, kz, iz⟩
    · refine hcf {ux, uy, uz} ?_
      rw [SimpleGraph.is3Clique_iff]
      exact ⟨ux, uy, uz, hxy, hxz, hyz, rfl⟩
    · cases bz
      · exact hxz
      · rcases hxz with ⟨_, h1, h2⟩
        rcases hyz with ⟨_, h3, h4⟩
        exact G.ne_of_adj hxy (hdisj_int ux uy iz.val h1 h2 h3 h4)
    · cases by_
      · exact hxy
      · rcases hxy with ⟨_, h1, h2⟩
        rcases hyz with ⟨_, h3, h4⟩
        exact G.ne_of_adj hxz (hdisj_int ux uz iy.val h1 h2 h3 h4)
    · cases by_ <;> cases bz
      · exact hxy
      · exact hxy
      · exact hxz
      · exact hyz
    · cases bx
      · exact hxy
      · rcases hxy with ⟨_, h1, h2⟩
        rcases hxz with ⟨_, h3, h4⟩
        exact G.ne_of_adj hyz (hdisj_int uy uz ix.val h1 h2 h3 h4)
    · cases bx <;> cases bz
      · exact hxy
      · exact hxy
      · exact hyz
      · exact hxz
    · cases bx <;> cases by_
      · exact hxz
      · exact hxz
      · exact hyz
      · exact hxy
    · cases bx <;> cases by_ <;> cases bz <;> simp [H, adj] at hxy hxz hyz
  -- Compute exact degree of every vertex of H
  have hdeg_inl : ∀ u : Fin n, H.degree (Sum.inl u) = n + u.val := by
    intro u
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    have hpart : (Finset.univ.filter fun y : V => H.Adj (Sum.inl u) y).card =
        (Finset.univ.filter fun v : Fin n => G.Adj u v).card +
        (Finset.univ.filter fun j : Fin m => offset u.val ≤ j.val ∧ j.val < offset u.val + r u).card := by
      have h1 : (Finset.univ.filter fun y : V => H.Adj (Sum.inl u) y).card =
          (Finset.univ.filter fun v : Fin n => H.Adj (Sum.inl u) (Sum.inl v)).card +
          (Finset.univ.filter fun q : Bool × Fin 4 × Fin m => H.Adj (Sum.inl u) (Sum.inr q)).card := by
        simp only [Finset.card_filter, V, Fintype.sum_sum_type]
        convert rfl
      rw [h1]
      congr 1
      refine Finset.card_bij (fun q _ => q.2.2) ?_ ?_ ?_
      · rintro ⟨b, l, j⟩ hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, adj] at hq ⊢
        cases b
        · exact False.elim hq
        · exact ⟨hq.2.1, hq.2.2⟩
      · rintro ⟨b₁, l₁, j₁⟩ h₁ ⟨b₂, l₂, j₂⟩ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, adj] at h₁ h₂
        cases b₁ <;> cases b₂
        · exact False.elim h₁
        · exact False.elim h₁
        · exact False.elim h₂
        · simp only at heq
          have hl : l₁ = l₂ := Fin.ext (h₁.1.trans h₂.1.symm)
          subst hl; subst heq; rfl
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨(true, ⟨1, by omega⟩, j), ?_, rfl⟩
        simp [H, adj, hj.1, hj.2]
    have hcard_int :
        (Finset.univ.filter fun j : Fin m => offset u.val ≤ j.val ∧ j.val < offset u.val + r u).card = r u := by
      have hbij : (Finset.univ.filter fun j : Fin m =>
          offset u.val ≤ j.val ∧ j.val < offset u.val + r u).card =
          (Finset.range (r u)).card := by
        refine Finset.card_bij (fun j _ => j.val - offset u.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact Fin.ext (by omega)
        · intro t ht
          simp only [Finset.mem_range] at ht
          have hle := hoffset_le_R u
          refine ⟨⟨offset u.val + t, by omega⟩, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hbij, Finset.card_range]
    have hcard_G : (Finset.univ.filter fun v : Fin n => G.Adj u v).card = G.degree u := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
      congr 1; ext v; simp
    have hset : (Set.toFinset (H.neighborSet (Sum.inl u))) =
        Finset.univ.filter (fun y : V => H.Adj (Sum.inl u) y) := by
      ext y; simp [SimpleGraph.mem_neighborSet]
    rw [hset, hpart, hcard_G, hcard_int, hr_add u]
  have hdeg_false : ∀ k : Fin 4, ∀ i : Fin m,
      H.degree (Sum.inr (false, k, i)) = if k.val < 2 then m + i.val + 1 else 3 * m + i.val + 1 := by
    intro k i
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    have hset : (Set.toFinset (H.neighborSet (Sum.inr (false, k, i)))) =
        Finset.univ.filter (fun y : V => H.Adj (Sum.inr (false, k, i)) y) := by
      ext y; simp [SimpleGraph.mem_neighborSet]
    rw [hset]
    have hcard : (Finset.univ.filter fun y : V => H.Adj (Sum.inr (false, k, i)) y).card =
        (Finset.univ.filter fun p : Fin 4 × Fin m => blockAdj k p.1 i p.2).card := by
      refine Finset.card_bij (fun y hy => match y with
          | Sum.inr (_, l, j) => (l, j)
          | Sum.inl _ => (0, ⟨0, hm_pos⟩)) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rcases y with u | ⟨b, l, j⟩
        · exact False.elim hy
        · cases b
          · exact False.elim hy
          · exact hy
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        rcases y₁ with u₁ | ⟨b₁, l₁, j₁⟩ <;> rcases y₂ with u₂ | ⟨b₂, l₂, j₂⟩
        · exact False.elim hy₁
        · exact False.elim hy₁
        · exact False.elim hy₂
        · cases b₁ <;> cases b₂
          · exact False.elim hy₁
          · exact False.elim hy₁
          · exact False.elim hy₂
          · simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩; rfl
      · rintro ⟨l, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨Sum.inr (true, l, j), ?_, rfl⟩
        simp [H, adj, hp]
    rw [hcard, card_blockAdj_row]
  have hdeg_true : ∀ l : Fin 4, ∀ j : Fin m,
      H.degree (Sum.inr (true, l, j)) =
        match l.val with
        | 0 => m + j.val + 1
        | 1 => 2 * m + j.val + 1 + (if j.val < R then 1 else 0)
        | 2 => 2 * m + j.val + 1
        | _ => 3 * m + j.val + 1 := by
    intro l j
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    have hset : (Set.toFinset (H.neighborSet (Sum.inr (true, l, j)))) =
        Finset.univ.filter (fun y : V => H.Adj (Sum.inr (true, l, j)) y) := by
      ext y; simp [SimpleGraph.mem_neighborSet]
    rw [hset]
    have hpart : (Finset.univ.filter fun y : V => H.Adj (Sum.inr (true, l, j)) y).card =
        (Finset.univ.filter fun u : Fin n =>
          l.val = 1 ∧ offset u.val ≤ j.val ∧ j.val < offset u.val + r u).card +
        (Finset.univ.filter fun p : Fin 4 × Fin m => blockAdj p.1 l p.2 j).card := by
      have h1 : (Finset.univ.filter fun y : V => H.Adj (Sum.inr (true, l, j)) y).card =
          (Finset.univ.filter fun u : Fin n => H.Adj (Sum.inr (true, l, j)) (Sum.inl u)).card +
          (Finset.univ.filter fun q : Bool × Fin 4 × Fin m =>
            H.Adj (Sum.inr (true, l, j)) (Sum.inr q)).card := by
        simp only [Finset.card_filter, V, Fintype.sum_sum_type]
        convert rfl
      rw [h1]
      congr 1
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · rintro ⟨b, k, i⟩ hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, adj] at hq ⊢
        cases b
        · exact hq
        · exact False.elim hq
      · rintro ⟨b₁, k₁, i₁⟩ h₁ ⟨b₂, k₂, i₂⟩ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, adj] at h₁ h₂
        cases b₁ <;> cases b₂
        · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
        · exact False.elim h₂
        · exact False.elim h₁
        · exact False.elim h₁
      · rintro ⟨k, i⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(false, k, i), ?_, rfl⟩
        simp [H, adj, hp]
    rw [hpart, card_blockAdj_col]
    have hcard_inl : (Finset.univ.filter fun u : Fin n =>
        l.val = 1 ∧ offset u.val ≤ j.val ∧ j.val < offset u.val + r u).card =
        if l.val = 1 ∧ j.val < R then 1 else 0 := by
      split_ifs with hc
      · rcases hc with ⟨hl1, hjR⟩
        obtain ⟨u0, hu0_le, hu0_lt⟩ := hcover j.val hjR
        have heq_set : (Finset.univ.filter fun u : Fin n =>
            l.val = 1 ∧ offset u.val ≤ j.val ∧ j.val < offset u.val + r u) = {u0} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h1, h2⟩; exact hdisj_int u u0 j.val h1 h2 hu0_le hu0_lt
          · rintro rfl; exact ⟨hl1, hu0_le, hu0_lt⟩
        rw [heq_set, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨hl1, h1, h2⟩
        have hle := hoffset_le_R u
        exact hc ⟨hl1, by omega⟩
    rw [hcard_inl]
    fin_cases l
    · simp
    · simp; omega
    · simp
    · simp
  -- Count multiplicity of every degree d using decoupled counting lemma
  obtain ⟨hcount_le3, hex3⟩ :=
    count_le_three_of_degrees hm_ge_2n hm_gt_R hm_pos (fun x => H.degree x)
      hdeg_inl hdeg_false hdeg_true
  have hmult : degreeSequenceMultiplicity H = 3 :=
    degreeSequenceMultiplicity_eq_of_le_of_exists H hcount_le3 hex3
  exact ⟨V, inferInstance, H, inferInstance, emb, hH_cf, hmult⟩

set_option linter.unusedVariables false in
omit [DecidableEq α] in
/-- **Theorem 2.** Every triangle-free graph is an induced subgraph of one
with `f = 3`. -/
theorem theorem2 (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn: G.Connected)
    (h : G.CliqueFree 3) :
    ∃ (β : Type*) (_ : Fintype β) (H : SimpleGraph β) (_ : DecidableRel H.Adj) (i : G ↪g H),
      H.CliqueFree 3 ∧ degreeSequenceMultiplicity H = 3 := by
  classical
  have : Nonempty α := h_conn.nonempty
  set n := Fintype.card α
  have hn : 0 < n := Fintype.card_pos
  let e : α ≃ Fin n := Fintype.equivFin α
  let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
  have hiso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp only [G', SimpleGraph.map_adj]
        constructor
        · rintro ⟨a, b, hab, ha, hb⟩
          have := e.injective ha; have := e.injective hb; subst this; subst ‹a = u›; exact hab
        · intro huv; exact ⟨u, v, huv, rfl, rfl⟩ }
  have hcf' : G'.CliqueFree 3 := by
    intro s hs
    refine h (s.map hiso.symm.toEquiv.toEmbedding) ?_
    rw [SimpleGraph.isNClique_iff] at hs ⊢
    refine ⟨?_, by simp [hs.2]⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h' => hxy (congrArg hiso.symm h')
    exact (hiso.symm.map_rel_iff).mpr (hs.1 ha hb hab)
  obtain ⟨V, hFV, H0, hDH0, emb0, hH0_cf, hH0_mult⟩ := exists_triangleFree_f3_base hn G' hcf'
  let H : SimpleGraph (ULift V) := H0.comap ULift.down
  let φ : H ≃g H0 :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := by intro x y; rfl }
  let i : G ↪g H := (φ.symm.toEmbedding.comp emb0).comp hiso.toEmbedding
  have hH_cf : H.CliqueFree 3 := by
    intro s hs
    refine hH0_cf (s.map Equiv.ulift.toEmbedding) ?_
    rw [SimpleGraph.isNClique_iff] at hs ⊢
    refine ⟨?_, by simp [hs.2]⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h' => hxy (congrArg ULift.down h')
    exact (φ.map_rel_iff).mpr (hs.1 ha hb hab)
  have hH_mult : degreeSequenceMultiplicity H = 3 := by
    unfold degreeSequenceMultiplicity
    rw [degreeSequence_iso_eq φ]
    exact hH0_mult
  exact ⟨ULift V, inferInstance, H, inferInstance, i, hH_cf, hH_mult⟩

end SimpleGraph
