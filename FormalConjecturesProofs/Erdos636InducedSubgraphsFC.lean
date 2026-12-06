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

open Filter

namespace Erdos636

/--
`G` contains at least `k` many induced subgraphs which pairwise differ in either the number of
vertices or the number of edges, that is, there is a family of at least `k` many sets of vertices
such that any two of them have different sizes or induce different numbers of edges.
-/
def HasManyDistinctInducedSubgraphs {V : Type*} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∃ 𝒮 : Set (Set V), 𝒮.Pairwise (fun s t => s.ncard ≠ t.ncard ∨
      (G.induce s).edgeSet.ncard ≠ (G.induce t).edgeSet.ncard) ∧
    k ≤ (𝒮.ncard : ℝ)

/-! ### Shared Finite Graph & Induced Edge-Count Helpers -/

private def nonDiagPairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

private def pairsIn {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (nonDiagPairs n).filter (fun e => ∀ v ∈ e, v ∈ S)

private def subEdgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (pairsIn S).filter (fun e => e ∈ G.edgeSet)

private def subEdgeCard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : ℕ :=
  (subEdgeFinset G S).card

private lemma mem_pairsIn_iff {n : ℕ} {S : Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ pairsIn S ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S := by
  simp [pairsIn, nonDiagPairs]

private lemma pairsIn_subset_nonDiagPairs {n : ℕ} (S : Finset (Fin n)) :
    pairsIn S ⊆ nonDiagPairs n :=
  Finset.filter_subset _ _

private lemma pairsIn_card {n : ℕ} (S : Finset (Fin n)) :
    (pairsIn S).card = S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h : pairsIn (∅ : Finset (Fin n)) = ∅ := by
      ext e
      simp only [mem_pairsIn_iff, Finset.notMem_empty, iff_false]
      rintro ⟨_, hmem⟩
      rcases e with ⟨u, v⟩
      exact hmem u (Sym2.mem_mk_left u v)
    simp [h]
  | @insert a S ha ih =>
    have hEq : pairsIn (insert a S) = pairsIn S ∪ S.image (fun b => s(a, b)) := by
      ext e
      simp only [mem_pairsIn_iff, Finset.mem_union, Finset.mem_image, Finset.mem_insert]
      rcases e with ⟨u, v⟩
      constructor
      · rintro ⟨hnd, hmem⟩
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hu := hmem u (Sym2.mem_mk_left u v)
        have hv := hmem v (Sym2.mem_mk_right u v)
        rcases hu with rfl | huS
        · rcases hv with rfl | hvS
          · exact (huv rfl).elim
          · exact Or.inr ⟨v, hvS, rfl⟩
        · rcases hv with rfl | hvS
          · exact Or.inr ⟨u, huS, Sym2.eq_swap⟩
          · refine Or.inl ⟨hnd, fun x hx => ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      · rintro (⟨hnd, hmem⟩ | ⟨b, hbS, hEq⟩)
        · exact ⟨hnd, fun x hx => Or.inr (hmem x hx)⟩
        · rw [← hEq]
          refine ⟨?_, ?_⟩
          · rw [Sym2.mk_isDiag_iff]
            rintro rfl
            exact ha hbS
          · intro x hx
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr hbS
    have hDisj : Disjoint (pairsIn S) (S.image (fun b => s(a, b))) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he2 with ⟨b, _, rfl⟩
      exact ha ((mem_pairsIn_iff.mp he1).2 a (Sym2.mem_mk_left a b))
    have hInj : Set.InjOn (fun b : Fin n => s(a, b)) (S : Set (Fin n)) := by
      intro b1 hb1 b2 hb2 hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, hb1a⟩
      · rfl
      · exact (ha (hb1a ▸ hb1)).elim
    rw [hEq, Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injOn hInj, ih,
      Finset.card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma nonDiagPairs_card (n : ℕ) : (nonDiagPairs n).card = n.choose 2 := by
  have h : nonDiagPairs n = pairsIn (Finset.univ : Finset (Fin n)) := by
    ext e
    simp [pairsIn, nonDiagPairs]
  rw [h, pairsIn_card, Finset.card_univ, Fintype.card_fin]

private lemma induce_edgeSet_ncard_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (G.induce (S : Set (Fin n))).edgeSet.ncard = subEdgeCard G S := by
  let emb : ↥(S : Set (Fin n)) → Fin n := Subtype.val
  have hImg : (Sym2.map emb) ''
      (G.induce (S : Set (Fin n))).edgeSet = (subEdgeFinset G S : Set (Sym2 (Fin n))) := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, subEdgeFinset, Finset.mem_filter, mem_pairsIn_iff]
    constructor
    · rintro ⟨e', he', rfl⟩
      rcases e' with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa [Sym2.mk_isDiag_iff, emb] using G.ne_of_adj he'
      · intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hu
        · exact hv
      · exact he'
    · rintro ⟨⟨_, hmem⟩, hAdj⟩
      rcases e with ⟨u, v⟩
      have hu : u ∈ S := hmem u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := hmem v (Sym2.mem_mk_right u v)
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
      exact hAdj
  have hInj : Function.Injective (Sym2.map emb) :=
    Sym2.map.injective Subtype.val_injective
  rw [← Set.ncard_image_of_injective _ hInj, hImg, Set.ncard_coe_finset]
  rfl

private lemma induce_edgeSet_ncard_eq_of_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s : Set (Fin n)} {S : Finset (Fin n)} (hS : (S : Set (Fin n)) = s) :
    (G.induce s).edgeSet.ncard = subEdgeCard G S := by
  subst hS
  exact induce_edgeSet_ncard_eq G S

private lemma subEdgeCard_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    subEdgeCard G S + subEdgeCard Gᶜ S = S.card.choose 2 := by
  classical
  have hEq : subEdgeFinset G S ∪ subEdgeFinset Gᶜ S = pairsIn S := by
    ext e
    simp only [Finset.mem_union, subEdgeFinset, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hnd : ¬ e.IsDiag := (mem_pairsIn_iff.mp h).1
      rcases e with ⟨u, v⟩
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
      by_cases hadj : G.Adj u v
      · exact Or.inl ⟨h, hadj⟩
      · exact Or.inr ⟨h, ⟨huv, hadj⟩⟩
  have hDisj : Disjoint (subEdgeFinset G S) (subEdgeFinset Gᶜ S) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases e with ⟨u, v⟩
    simp only [subEdgeFinset, Finset.mem_filter, SimpleGraph.mem_edgeSet,
      SimpleGraph.compl_adj] at h1 h2
    exact h2.2.2 h1.2
  rw [subEdgeCard, subEdgeCard, ← Finset.card_union_of_disjoint hDisj, hEq, pairsIn_card]

private lemma hasMany_compl_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℝ) :
    HasManyDistinctInducedSubgraphs Gᶜ k ↔ HasManyDistinctInducedSubgraphs G k := by
  classical
  have hOne : ∀ H : SimpleGraph (Fin n),
      HasManyDistinctInducedSubgraphs H k → HasManyDistinctInducedSubgraphs Hᶜ k := by
    rintro H ⟨𝒮, hPair, hk⟩
    refine ⟨𝒮, ?_, hk⟩
    intro s hs t ht hne
    rcases hPair hs ht hne with hCard | hEdge
    · exact Or.inl hCard
    · by_cases hEqCard : s.ncard = t.ncard
      · refine Or.inr ?_
        intro hEqEdge
        apply hEdge
        have hs' := induce_edgeSet_ncard_eq_of_eq H (Set.coe_toFinset s)
        have ht' := induce_edgeSet_ncard_eq_of_eq H (Set.coe_toFinset t)
        have hsc' := induce_edgeSet_ncard_eq_of_eq Hᶜ (Set.coe_toFinset s)
        have htc' := induce_edgeSet_ncard_eq_of_eq Hᶜ (Set.coe_toFinset t)
        have hCardFin : s.toFinset.card = t.toFinset.card := by
          rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, Set.coe_toFinset, Set.coe_toFinset]
          exact hEqCard
        have h1 := subEdgeCard_add_compl H s.toFinset
        have h2 := subEdgeCard_add_compl H t.toFinset
        rw [hCardFin] at h1
        rw [hs', ht']
        rw [hsc', htc'] at hEqEdge
        omega
      · exact Or.inl hEqCard
  constructor
  · intro h
    simpa [compl_compl] using hOne Gᶜ h
  · exact hOne G

/-! ### Proof of `erdos_636.variants.best_possible` -/

private def graphOf {n : ℕ} (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ ⟨hne, hmem⟩ => ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private instance graphOfDecidableRel {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    DecidableRel (graphOf E).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ E))

private lemma subEdgeFinset_graphOf {n : ℕ} (E : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) :
    subEdgeFinset (graphOf E) S = E ∩ pairsIn S := by
  ext e
  simp only [subEdgeFinset, Finset.mem_filter, Finset.mem_inter, mem_pairsIn_iff]
  rcases e with ⟨u, v⟩
  simp only [SimpleGraph.mem_edgeSet, graphOf, Sym2.mk_isDiag_iff]
  tauto

private lemma graphOf_isNClique_iff {n : ℕ} {E : Finset (Sym2 (Fin n))} {r : ℕ}
    {R : Finset (Fin n)} :
    (graphOf E).IsNClique r R ↔ R.card = r ∧ pairsIn R ⊆ E := by
  rw [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff]
  constructor
  · rintro ⟨hClique, hCard⟩
    refine ⟨hCard, fun e he => ?_⟩
    rcases e with ⟨u, v⟩
    rcases mem_pairsIn_iff.mp he with ⟨hnd, hmem⟩
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hu : u ∈ R := hmem u (Sym2.mem_mk_left u v)
    have hv : v ∈ R := hmem v (Sym2.mem_mk_right u v)
    exact (hClique hu hv huv).2
  · rintro ⟨hCard, hSub⟩
    refine ⟨fun u hu v hv huv => ⟨huv, hSub ?_⟩, hCard⟩
    rw [mem_pairsIn_iff]
    refine ⟨by simpa [Sym2.mk_isDiag_iff] using huv, fun x hx => ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

private lemma graphOf_isNIndepSet_iff {n : ℕ} {E : Finset (Sym2 (Fin n))} {r : ℕ}
    {R : Finset (Fin n)} :
    (graphOf E).IsNIndepSet r R ↔ R.card = r ∧ Disjoint E (pairsIn R) := by
  rw [SimpleGraph.isNIndepSet_iff, SimpleGraph.isIndepSet_iff]
  constructor
  · rintro ⟨hIndep, hCard⟩
    refine ⟨hCard, Finset.disjoint_left.mpr fun e heE heP => ?_⟩
    rcases e with ⟨u, v⟩
    rcases mem_pairsIn_iff.mp heP with ⟨hnd, hmem⟩
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hu : u ∈ R := hmem u (Sym2.mem_mk_left u v)
    have hv : v ∈ R := hmem v (Sym2.mem_mk_right u v)
    exact hIndep hu hv huv ⟨huv, heE⟩
  · rintro ⟨hCard, hDisj⟩
    refine ⟨fun u hu v hv huv ⟨_, heE⟩ => ?_, hCard⟩
    refine Finset.disjoint_left.mp hDisj heE ?_
    rw [mem_pairsIn_iff]
    refine ⟨by simpa [Sym2.mk_isDiag_iff] using huv, fun x hx => ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

private lemma exp_add_exp_neg_le {t : ℝ} :
    Real.exp t + Real.exp (-t) ≤ 2 * Real.exp (t ^ 2 / 2) := by
  have hNonneg : ∀ x : ℝ, 0 ≤ x → Real.exp x + Real.exp (-x) ≤ 2 * Real.exp (x ^ 2 / 2) := by
    intro x hx
    let k : ℝ → ℝ := fun y => y * (Real.exp y + Real.exp (-y)) - (Real.exp y - Real.exp (-y))
    have hk_deriv : ∀ y : ℝ, HasDerivAt k (y * (Real.exp y - Real.exp (-y))) y := by
      intro y
      have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp y) y := Real.hasDerivAt_exp y
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-y) * (-1)) y :=
        (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
      have h3 := (hasDerivAt_id y).mul (h1.add h2)
      have h4 := h1.sub h2
      have h5 := h3.sub h4
      have hEqFun : ((id * ((fun y : ℝ => Real.exp y) + fun y : ℝ => Real.exp (-y))) -
          ((fun y : ℝ => Real.exp y) - fun y : ℝ => Real.exp (-y))) = k := by
        funext z; simp [k]
      rw [hEqFun] at h5
      convert h5 using 1
      simp only [Pi.add_apply, id_eq]
      ring
    have hk_mono : MonotoneOn k (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (fun y _ => (hk_deriv y).continuousAt.continuousWithinAt)
      · exact (fun y _ => (hk_deriv y).differentiableAt.differentiableWithinAt)
      · intro y hy
        rw [interior_Ici, Set.mem_Ioi] at hy
        rw [(hk_deriv y).deriv]
        have hExp : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
        exact mul_nonneg (le_of_lt hy) (sub_nonneg.mpr hExp)
    have hk_nonneg : ∀ y : ℝ, 0 ≤ y → 0 ≤ k y := by
      intro y hy
      have h0 : k 0 = 0 := by simp [k]
      rw [← h0]
      exact hk_mono Set.self_mem_Ici hy hy
    let h : ℝ → ℝ := fun y => Real.exp (-(y ^ 2 / 2)) * (Real.exp y + Real.exp (-y))
    have hh_deriv : ∀ y : ℝ, HasDerivAt h (-Real.exp (-(y ^ 2 / 2)) * k y) y := by
      intro y
      have hsq : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-y) y := by
        have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
          simpa using hasDerivAt_pow 2 y
        convert (hpow.div_const 2).neg using 1
        ring
      have he : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
          (Real.exp (-(y ^ 2 / 2)) * (-y)) y := (Real.hasDerivAt_exp _).comp y hsq
      have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp y) y := Real.hasDerivAt_exp y
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-y) * (-1)) y :=
        (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
      have h3 := he.mul (h1.add h2)
      have hEqFun : ((fun y : ℝ => Real.exp (-(y ^ 2 / 2))) *
          ((fun y : ℝ => Real.exp y) + fun y : ℝ => Real.exp (-y))) = h := by
        funext z; simp [h]
      rw [hEqFun] at h3
      convert h3 using 1
      simp only [Pi.add_apply, k]
      ring
    have hh_anti : AntitoneOn h (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact (fun y _ => (hh_deriv y).continuousAt.continuousWithinAt)
      · exact (fun y _ => (hh_deriv y).differentiableAt.differentiableWithinAt)
      · intro y hy
        rw [interior_Ici, Set.mem_Ioi] at hy
        rw [(hh_deriv y).deriv]
        have hke : 0 ≤ Real.exp (-(y ^ 2 / 2)) * k y :=
          mul_nonneg (le_of_lt (Real.exp_pos _)) (hk_nonneg y (le_of_lt hy))
        linarith
    have hx_le : h x ≤ h 0 := hh_anti Set.self_mem_Ici hx hx
    have h0 : h 0 = 2 := by norm_num [h]
    rw [h0] at hx_le
    have hMul := mul_le_mul_of_nonneg_left hx_le (le_of_lt (Real.exp_pos (x ^ 2 / 2)))
    have hCancel : Real.exp (x ^ 2 / 2) * h x = Real.exp x + Real.exp (-x) := by
      simp only [h]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hCancel] at hMul
    linarith
  rcases le_total 0 t with ht | ht
  · exact hNonneg t ht
  · have h := hNonneg (-t) (by linarith)
    simpa [neg_neg, add_comm, neg_sq] using h

private lemma powerset_exp_sum {α : Type*} [DecidableEq α] (P : Finset α) (t : ℝ) :
    ∑ F ∈ P.powerset, Real.exp (t * (2 * (F.card : ℝ) - (P.card : ℝ))) =
      (Real.exp t + Real.exp (-t)) ^ P.card := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [Finset.card_insert_of_notMem ha, pow_succ]
        have h1 : ∑ F ∈ P.powerset,
            Real.exp (t * (2 * (F.card : ℝ) - ((P.card + 1 : ℕ) : ℝ))) =
            Real.exp (-t) * ∑ F ∈ P.powerset,
              Real.exp (t * (2 * (F.card : ℝ) - (P.card : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun F _ => ?_
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        have h2 : ∑ F ∈ P.powerset,
            Real.exp (t * (2 * ((insert a F).card : ℝ) - ((P.card + 1 : ℕ) : ℝ))) =
            Real.exp t * ∑ F ∈ P.powerset,
              Real.exp (t * (2 * (F.card : ℝ) - (P.card : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun F hF => ?_
          have haF : a ∉ F := fun h => ha (Finset.mem_powerset.mp hF h)
          rw [Finset.card_insert_of_notMem haF, ← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [h1, h2, ih]
        ring
      · intro F1 hF1 F2 hF2 hEq
        have ha1 : a ∉ F1 := fun h => ha (Finset.mem_powerset.mp hF1 h)
        have ha2 : a ∉ F2 := fun h => ha (Finset.mem_powerset.mp hF2 h)
        have := congrArg (fun S => S.erase a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro F hF1 hF2
      rcases Finset.mem_image.mp hF2 with ⟨G, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hF1 (Finset.mem_insert_self a G))

private lemma powerset_inter_exp_sum {α : Type*} [DecidableEq α] {U P : Finset α}
    (hPU : P ⊆ U) (t : ℝ) :
    ∑ E ∈ U.powerset, Real.exp (t * (2 * ((E ∩ P).card : ℝ) - (P.card : ℝ))) =
      (2 : ℝ) ^ (U.card - P.card) * (Real.exp t + Real.exp (-t)) ^ P.card := by
  have hBij : ∑ E ∈ U.powerset, Real.exp (t * (2 * ((E ∩ P).card : ℝ) - (P.card : ℝ))) =
      ∑ p ∈ P.powerset ×ˢ (U \ P).powerset,
        Real.exp (t * (2 * (p.1.card : ℝ) - (P.card : ℝ))) := by
    refine Finset.sum_bij (fun E _ => (E ∩ P, E \ P)) ?_ ?_ ?_ ?_
    · intro E hE
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hE) subset_rfl⟩
    · intro E1 _ E2 _ hEq
      have h1 : E1 ∩ P = E2 ∩ P := congrArg Prod.fst hEq
      have h2 : E1 \ P = E2 \ P := congrArg Prod.snd hEq
      ext x
      by_cases hx : x ∈ P
      · have := Finset.ext_iff.mp h1 x
        simpa [hx] using this
      · have := Finset.ext_iff.mp h2 x
        simpa [hx] using this
    · rintro ⟨F1, F2⟩ hF
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hF
      refine ⟨F1 ∪ F2, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        exact Finset.union_subset (hF.1.trans hPU) (hF.2.trans Finset.sdiff_subset)
      · have hDisj : Disjoint F2 P :=
          Finset.disjoint_of_subset_left hF.2 Finset.sdiff_disjoint
        refine Prod.ext ?_ ?_
        · ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hxP⟩
            · exact h1
            · exact (Finset.disjoint_left.mp hDisj h2 hxP).elim
          · intro hx1
            exact ⟨Or.inl hx1, hF.1 hx1⟩
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hxP⟩
            · exact (hxP (hF.1 h1)).elim
            · exact h2
          · intro hx2
            exact ⟨Or.inr hx2, Finset.disjoint_left.mp hDisj hx2⟩
    · intro E _; rfl
  rw [hBij, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
    Finset.card_sdiff, Finset.inter_eq_left.mpr hPU]
  rw [← Finset.mul_sum, powerset_exp_sum]
  push_cast
  ring

private lemma card_powerset_discrepancy_le {α : Type*} [DecidableEq α] {U P : Finset α}
    (hPU : P ⊆ U) {t B : ℝ} (ht : 0 < t) :
    ((U.powerset.filter (fun E => B < |(2 * ((E ∩ P).card : ℝ) - (P.card : ℝ))|)).card : ℝ) ≤
      2 * (2 : ℝ) ^ U.card * Real.exp (t ^ 2 * (P.card : ℝ) / 2 - t * B) := by
  have hOneSide : ∀ s : ℝ, s = t ∨ s = -t →
      ((U.powerset.filter (fun E => B < (if s = t then 1 else -1) *
          (2 * ((E ∩ P).card : ℝ) - (P.card : ℝ)))).card : ℝ) ≤
        (2 : ℝ) ^ U.card * Real.exp (t ^ 2 * (P.card : ℝ) / 2 - t * B) := by
    intro s hs
    have hMul : ((U.powerset.filter (fun E => B < (if s = t then 1 else -1) *
          (2 * ((E ∩ P).card : ℝ) - (P.card : ℝ)))).card : ℝ) * Real.exp (t * B) ≤
        ∑ E ∈ U.powerset, Real.exp (s * (2 * ((E ∩ P).card : ℝ) - (P.card : ℝ))) := by
      calc
        ((U.powerset.filter _).card : ℝ) * Real.exp (t * B)
            = ∑ _ ∈ U.powerset.filter _, Real.exp (t * B) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ E ∈ U.powerset.filter _, Real.exp (s * (2 * ((E ∩ P).card : ℝ) - (P.card : ℝ))) := by
              refine Finset.sum_le_sum fun E hE => ?_
              have hB := (Finset.mem_filter.mp hE).2
              apply Real.exp_le_exp.mpr
              rcases hs with rfl | rfl
              · simp only [↓reduceIte, one_mul] at hB
                nlinarith
              · have hne : -t ≠ t := by linarith
                simp only [hne, ↓reduceIte, neg_mul, one_mul] at hB
                nlinarith
        _ ≤ ∑ E ∈ U.powerset, Real.exp (s * (2 * ((E ∩ P).card : ℝ) - (P.card : ℝ))) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
              intro _ _ _
              exact le_of_lt (Real.exp_pos _)
    have hSum : ∑ E ∈ U.powerset, Real.exp (s * (2 * ((E ∩ P).card : ℝ) - (P.card : ℝ))) ≤
        (2 : ℝ) ^ U.card * Real.exp (t ^ 2 * (P.card : ℝ) / 2) := by
      rw [powerset_inter_exp_sum hPU s]
      have hsSq : s ^ 2 = t ^ 2 := by rcases hs with rfl | rfl <;> ring
      have hCosh : (Real.exp s + Real.exp (-s)) ^ P.card ≤
          (2 * Real.exp (t ^ 2 / 2)) ^ P.card := by
        apply pow_le_pow_left₀ (by positivity)
        rw [← hsSq]; exact exp_add_exp_neg_le
      calc
        (2 : ℝ) ^ (U.card - P.card) * (Real.exp s + Real.exp (-s)) ^ P.card
            ≤ (2 : ℝ) ^ (U.card - P.card) * (2 * Real.exp (t ^ 2 / 2)) ^ P.card := by
              gcongr
        _ = (2 : ℝ) ^ (U.card - P.card + P.card) * Real.exp ((P.card : ℝ) * (t ^ 2 / 2)) := by
              rw [mul_pow, ← mul_assoc, ← pow_add, ← Real.exp_nat_mul]
        _ = (2 : ℝ) ^ U.card * Real.exp (t ^ 2 * (P.card : ℝ) / 2) := by
              rw [Nat.sub_add_cancel (Finset.card_le_card hPU)]
              congr 2; ring
    have hPos : 0 < Real.exp (t * B) := Real.exp_pos _
    have hComb := hMul.trans hSum
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    have hDiv := (le_div_iff₀ hPos).mpr hComb
    simpa [div_eq_mul_inv, mul_assoc] using hDiv
  have hSub : U.powerset.filter (fun E => B < |(2 * ((E ∩ P).card : ℝ) - (P.card : ℝ))|) ⊆
      U.powerset.filter (fun E => B < (if t = t then 1 else -1) *
          (2 * ((E ∩ P).card : ℝ) - (P.card : ℝ))) ∪
      U.powerset.filter (fun E => B < (if -t = t then 1 else -1) *
          (2 * ((E ∩ P).card : ℝ) - (P.card : ℝ))) := by
    intro E hE
    rcases Finset.mem_filter.mp hE with ⟨hE1, hE2⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have hne : -t ≠ t := by linarith
    simp only [↓reduceIte, hne, one_mul, neg_mul]
    rcases lt_or_ge (2 * ((E ∩ P).card : ℝ) - (P.card : ℝ)) 0 with hNeg | hPos
    · right
      refine ⟨hE1, ?_⟩
      rwa [abs_of_neg hNeg] at hE2
    · left
      refine ⟨hE1, ?_⟩
      rwa [abs_of_nonneg hPos] at hE2
  calc
    ((U.powerset.filter _).card : ℝ)
        ≤ ((U.powerset.filter _ ∪ U.powerset.filter _).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hSub
    _ ≤ ((U.powerset.filter _).card : ℝ) + ((U.powerset.filter _).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
    _ ≤ (2 : ℝ) ^ U.card * Real.exp (t ^ 2 * (P.card : ℝ) / 2 - t * B) +
        (2 : ℝ) ^ U.card * Real.exp (t ^ 2 * (P.card : ℝ) / 2 - t * B) :=
          add_le_add (hOneSide t (Or.inl rfl)) (hOneSide (-t) (Or.inr rfl))
    _ = 2 * (2 : ℝ) ^ U.card * Real.exp (t ^ 2 * (P.card : ℝ) / 2 - t * B) := by ring

private lemma card_powerset_superset {α : Type*} [DecidableEq α] {U P : Finset α} (hPU : P ⊆ U) :
    (U.powerset.filter (fun E => P ⊆ E)).card = 2 ^ (U.card - P.card) := by
  have hEq : U.powerset.filter (fun E => P ⊆ E) = (U \ P).powerset.image (fun F => F ∪ P) := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hEU, hPE⟩
      refine ⟨E \ P, Finset.sdiff_subset_sdiff hEU subset_rfl, ?_⟩
      exact Finset.sdiff_union_of_subset hPE
    · rintro ⟨F, hF, rfl⟩
      exact ⟨Finset.union_subset (hF.trans Finset.sdiff_subset) hPU, Finset.subset_union_right⟩
  rw [hEq, Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hPU]
  intro F1 hF1 F2 hF2 hU
  have hd1 : Disjoint F1 P :=
    Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hF1) Finset.sdiff_disjoint
  have hd2 : Disjoint F2 P :=
    Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hF2) Finset.sdiff_disjoint
  have := congrArg (fun S => S \ P) hU
  simpa [Finset.union_sdiff_cancel_right hd1, Finset.union_sdiff_cancel_right hd2] using this

private lemma card_powerset_disjoint {α : Type*} [DecidableEq α] {U P : Finset α} (hPU : P ⊆ U) :
    (U.powerset.filter (fun E => Disjoint E P)).card = 2 ^ (U.card - P.card) := by
  have hEq : U.powerset.filter (fun E => Disjoint E P) = (U \ P).powerset := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
  rw [hEq, Finset.card_powerset, Finset.card_sdiff, Finset.inter_eq_left.mpr hPU]

/--
Erdős, Faudree, and Sós note that the exponent $5/2$ would be best possible: there are graphs on
$n$ vertices with no complete graph or independent set on $\gg \log n$ many vertices which contain
only $O(n^{5/2})$ induced subgraphs that pairwise differ in either the number of vertices or the
number of edges. For example, the random graph $G(n, 1/2)$ has this property with high
probability. This is the remark following Theorem 1.1 in [KwSu21], where it is proved in sketch
form by a concentration inequality and a union bound; see also [AlKo09, Section 4].
-/
theorem erdos_636.variants.best_possible :
    ∃ C > (0 : ℝ), ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) < C * Real.log n ∧ (G.indepNum : ℝ) < C * Real.log n ∧
        ¬ HasManyDistinctInducedSubgraphs G (K * (n : ℝ) ^ (5 / 2 : ℝ)) := by
  refine ⟨5, by norm_num, 20, ?_⟩
  have hEvLog : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 10)
  filter_upwards [hEvLog, eventually_ge_atTop 100] with n hLog hn100
  set U := nonDiagPairs n
  set M := U.card
  have hM : M = n.choose 2 := nonDiagPairs_card n
  set r : ℕ := ⌈4 * Real.log (n : ℝ)⌉₊
  have hr_ge : 4 * Real.log (n : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_lt : (r : ℝ) < 4 * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hr_lt_5log : (r : ℝ) < 5 * Real.log (n : ℝ) := by linarith
  have hr_ge_40 : 40 ≤ r := by
    have : (40 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set badClique :=
    (Finset.univ.powersetCard r).biUnion fun R =>
      U.powerset.filter (fun E => pairsIn R ⊆ E)
  set badIndep :=
    (Finset.univ.powersetCard r).biUnion fun R =>
      U.powerset.filter (fun E => Disjoint E (pairsIn R))
  set B : ℝ := 4 * (n : ℝ) ^ (3 / 2 : ℝ)
  set badDisc :=
    (Finset.univ : Finset (Finset (Fin n))).biUnion fun S =>
      U.powerset.filter (fun E => B < |(2 * ((E ∩ pairsIn S).card : ℝ) - ((pairsIn S).card : ℝ))|)
  have hBad1 : (badClique.card : ℝ) + (badIndep.card : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ M := by
    have hC : (badClique.card : ℝ) ≤
        ((Finset.univ : Finset (Fin n)).powersetCard r).card * (2 : ℝ) ^ (M - r.choose 2) := by
      have h1 : badClique.card ≤
          ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (U.powerset.filter (fun E => pairsIn R ⊆ E)).card := Finset.card_biUnion_le
      have h2 : ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (U.powerset.filter (fun E => pairsIn R ⊆ E)).card =
          ((Finset.univ : Finset (Fin n)).powersetCard r).card * 2 ^ (M - r.choose 2) := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun R hR => ?_
        rw [card_powerset_superset (pairsIn_subset_nonDiagPairs R), pairsIn_card,
          (Finset.mem_powersetCard.mp hR).2]
      rw [h2] at h1
      exact_mod_cast h1
    have hI : (badIndep.card : ℝ) ≤
        ((Finset.univ : Finset (Fin n)).powersetCard r).card * (2 : ℝ) ^ (M - r.choose 2) := by
      have h1 : badIndep.card ≤
          ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (U.powerset.filter (fun E => Disjoint E (pairsIn R))).card := Finset.card_biUnion_le
      have h2 : ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (U.powerset.filter (fun E => Disjoint E (pairsIn R))).card =
          ((Finset.univ : Finset (Fin n)).powersetCard r).card * 2 ^ (M - r.choose 2) := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun R hR => ?_
        rw [card_powerset_disjoint (pairsIn_subset_nonDiagPairs R), pairsIn_card,
          (Finset.mem_powersetCard.mp hR).2]
      rw [h2] at h1
      exact_mod_cast h1
    have hChooseCard : (((Finset.univ : Finset (Fin n)).powersetCard r).card : ℝ) ≤ (n : ℝ) ^ r := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_le_pow n r
    have hr_le_n : r ≤ n := by
      have h5log : 5 * Real.log (n : ℝ) ≤ (n : ℝ) := by
        have hsub : Real.log ((n : ℝ) / 10) ≤ (n : ℝ) / 10 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h10 : Real.log 10 ≤ 3 := by
          have h1' := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
          norm_num [Finset.sum_range_succ, Nat.factorial] at h1'
          have h3a : (10 : ℝ) ≤ (5 / 2 : ℝ) ^ 3 := by norm_num
          have h3b : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1' 3
          have h3' : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          exact (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith)
        have hsplit : Real.log (n : ℝ) = Real.log ((n : ℝ) / 10) + Real.log 10 := by
          rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
        have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        linarith
      have : (r : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hChLeM : r.choose 2 ≤ M := by
      rw [hM]
      exact Nat.choose_le_choose 2 hr_le_n
    have hPowSplit : (2 : ℝ) ^ (M - r.choose 2) = (2 : ℝ) ^ M / (2 : ℝ) ^ (r.choose 2) := by
      rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hChLeM]
    have hRatio : 2 * (n : ℝ) ^ r / (2 : ℝ) ^ (r.choose 2) < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have hLog2 : (0.69 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hChReal : ((r.choose 2 : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right]
        have hr1 : 1 ≤ r := by omega
        have hEven : 2 ∣ r * (r - 1) := Nat.even_mul_pred_self r |>.two_dvd
        rw [Nat.cast_div hEven (by norm_num), Nat.cast_mul, Nat.cast_sub hr1]
        norm_num
      have hExp : (n : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
      have hExp2 : (2 : ℝ) ^ (r.choose 2) = Real.exp (((r.choose 2 : ℕ) : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      rw [hExp, hExp2, hChReal]
      have h4 : (4 : ℝ) < Real.exp 2 := by
        have h1' := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at h1'
        have hsq : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith
      have hDiff : (r : ℝ) * Real.log (n : ℝ) + 2 < ((r : ℝ) * ((r : ℝ) - 1) / 2) * Real.log 2 := by
        have hr40' : (40 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge_40
        have hA : (39 / 20 : ℝ) * Real.log (n : ℝ) ≤ ((r : ℝ) - 1) / 2 := by linarith
        have h1 : (1.3 : ℝ) * Real.log (n : ℝ) ≤ ((r : ℝ) - 1) / 2 * Real.log 2 := by nlinarith
        nlinarith
      have hExpLt : Real.exp ((r : ℝ) * Real.log (n : ℝ) + 2) <
          Real.exp (((r : ℝ) * ((r : ℝ) - 1) / 2) * Real.log 2) := Real.exp_lt_exp.mpr hDiff
      rw [Real.exp_add] at hExpLt
      nlinarith [Real.exp_pos ((r : ℝ) * Real.log (n : ℝ))]
    calc
      (badClique.card : ℝ) + (badIndep.card : ℝ)
          ≤ 2 * (((Finset.univ : Finset (Fin n)).powersetCard r).card * (2 : ℝ) ^ (M - r.choose 2)) := by
            linarith
      _ ≤ 2 * ((n : ℝ) ^ r * (2 : ℝ) ^ (M - r.choose 2)) := by gcongr
      _ = (2 * (n : ℝ) ^ r / (2 : ℝ) ^ (r.choose 2)) * (2 : ℝ) ^ M := by
            rw [hPowSplit]; ring
      _ < (1 / 2 : ℝ) * (2 : ℝ) ^ M := by gcongr
  have hBad2 : (badDisc.card : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ M := by
    have hUnionNat : badDisc.card ≤
        ∑ S : Finset (Fin n),
          (U.powerset.filter (fun E => B < |(2 * ((E ∩ pairsIn S).card : ℝ) - ((pairsIn S).card : ℝ))|)).card :=
      Finset.card_biUnion_le
    have hUnion : (badDisc.card : ℝ) ≤
        ∑ S : Finset (Fin n),
          ((U.powerset.filter (fun E => B < |(2 * ((E ∩ pairsIn S).card : ℝ) - ((pairsIn S).card : ℝ))|)).card : ℝ) := by
      exact_mod_cast hUnionNat
    set t : ℝ := 4 / Real.sqrt (n : ℝ)
    have ht_pos : 0 < t := by positivity
    have hEach : ∀ S : Finset (Fin n),
        ((U.powerset.filter (fun E => B < |(2 * ((E ∩ pairsIn S).card : ℝ) - ((pairsIn S).card : ℝ))|)).card : ℝ) ≤
          2 * (2 : ℝ) ^ M * Real.exp (-12 * (n : ℝ)) := by
      intro S
      have h1 := card_powerset_discrepancy_le (pairsIn_subset_nonDiagPairs S) (B := B) ht_pos
      refine h1.trans ?_
      gcongr
      have hPS : ((pairsIn S).card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        rw [pairsIn_card, Nat.choose_two_right]
        have hSn : S.card ≤ n := by
          simpa using Finset.card_le_univ S
        have hDiv : (S.card * (S.card - 1) / 2 : ℕ) ≤ (n * n) / 2 := by
          apply Nat.div_le_div_right
          exact Nat.mul_le_mul hSn (Nat.sub_le _ _ |>.trans hSn)
        have hCast : ((S.card * (S.card - 1) / 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) / 2 := by
          have : ((S.card * (S.card - 1) / 2 : ℕ) : ℝ) ≤ ((n * n / 2 : ℕ) : ℝ) := by
            exact_mod_cast hDiv
          have h2 : ((n * n / 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) / 2 := by
            exact Nat.cast_div_le
          linarith
        simpa [sq] using hCast
      have hSq : t ^ 2 = 16 / (n : ℝ) := by
        simp only [t, div_pow, Real.sq_sqrt (le_of_lt hn_pos)]
        norm_num
      have htB : t * B = 16 * (n : ℝ) := by
        have h32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hn_pos) (by norm_num)]
          congr 1; norm_num
        simp only [t, B, h32]
        have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
        field_simp [hsq_ne]
        ring
      have hTerm1 : t ^ 2 * ((pairsIn S).card : ℝ) / 2 ≤ 4 * (n : ℝ) := by
        rw [hSq]
        have hpos : (0 : ℝ) < (n : ℝ) := hn_pos
        calc
          16 / (n : ℝ) * ((pairsIn S).card : ℝ) / 2
              ≤ 16 / (n : ℝ) * ((n : ℝ) ^ 2 / 2) / 2 := by gcongr
          _ = 4 * (n : ℝ) := by field_simp [ne_of_gt hpos]; ring
      linarith
    have hSum : (badDisc.card : ℝ) ≤
        (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ M * Real.exp (-12 * (n : ℝ))) := by
      calc
        (badDisc.card : ℝ)
            ≤ ∑ _S : Finset (Fin n), (2 * (2 : ℝ) ^ M * Real.exp (-12 * (n : ℝ))) :=
              hUnion.trans (Finset.sum_le_sum fun S _ => hEach S)
        _ = (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ M * Real.exp (-12 * (n : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast; rfl
    have hExp12 : (16 : ℝ) < Real.exp 12 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4a : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      have h4 : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := h4a ▸ pow_le_pow_left₀ (by norm_num) h1 4
      have h12 : (Real.exp 1) ^ 4 < (Real.exp 1) ^ 12 :=
        pow_lt_pow_right₀ (by linarith) (by norm_num)
      have hEq : (Real.exp 1) ^ 12 = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hBase : 2 * Real.exp (-12) < (1 / 8 : ℝ) := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp 12 := Real.exp_pos 12
      rw [show (2 : ℝ) * (Real.exp 12)⁻¹ = 2 / Real.exp 12 by ring, div_lt_iff₀ hpos]
      linarith
    have hPowN : (2 * Real.exp (-12)) ^ n < (1 / 4 : ℝ) := by
      have h1 : (2 * Real.exp (-12)) ^ n ≤ (1 / 8 : ℝ) ^ n :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hBase) n
      have h2 : (1 / 8 : ℝ) ^ n ≤ (1 / 8 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hRew : (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ M * Real.exp (-12 * (n : ℝ))) =
        2 * (2 * Real.exp (-12)) ^ n * (2 : ℝ) ^ M := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have hmul : (n : ℝ) * (-12 : ℝ) = -12 * (n : ℝ) := by ring
      rw [hmul]; ring
    rw [hRew] at hSum
    have hMpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    nlinarith
  have hExists : ∃ E ∈ U.powerset, E ∉ badClique ∧ E ∉ badIndep ∧ E ∉ badDisc := by
    by_contra hAll
    push Not at hAll
    have hCov : U.powerset ⊆ badClique ∪ badIndep ∪ badDisc := by
      intro E hE
      by_cases h1 : E ∈ badClique
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases h2 : E ∈ badIndep
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
        · exact Finset.mem_union_right _ (hAll E hE h1 h2)
    have hCard : (U.powerset.card : ℝ) ≤ (badClique.card : ℝ) + (badIndep.card : ℝ) + (badDisc.card : ℝ) := by
      have h1 := Finset.card_le_card hCov
      have h2 := Finset.card_union_le (badClique ∪ badIndep) badDisc
      have h3 := Finset.card_union_le badClique badIndep
      exact_mod_cast (h1.trans (h2.trans (Nat.add_le_add_right h3 _)))
    rw [Finset.card_powerset] at hCard
    push_cast at hCard
    linarith
  rcases hExists with ⟨E, hEU, hNoClique, hNoIndep, hNoDisc⟩
  refine ⟨graphOf E, ?_, ?_, ?_⟩
  · have hLt : (graphOf E).cliqueNum < r := by
      by_contra hGe
      push Not at hGe
      rcases (graphOf E).exists_isNClique_cliqueNum with ⟨K, hK⟩
      rcases Finset.exists_subset_card_eq (hK.2.symm ▸ hGe) with ⟨R, hRK, hRcard⟩
      have hRclq : (graphOf E).IsNClique r R :=
        ⟨fun x hx y hy hne => hK.1 (hRK hx) (hRK hy) hne, hRcard⟩
      have hSub : pairsIn R ⊆ E := (graphOf_isNClique_iff.mp hRclq).2
      apply hNoClique
      rw [Finset.mem_biUnion]
      exact ⟨R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hRcard⟩,
        Finset.mem_filter.mpr ⟨hEU, hSub⟩⟩
    exact lt_trans (by exact_mod_cast hLt) hr_lt_5log
  · have hLt : (graphOf E).indepNum < r := by
      by_contra hGe
      push Not at hGe
      rcases (graphOf E).exists_isNIndepSet_indepNum with ⟨I, hI⟩
      rcases Finset.exists_subset_card_eq (hI.2.symm ▸ hGe) with ⟨R, hRI, hRcard⟩
      have hRind : (graphOf E).IsNIndepSet r R :=
        ⟨fun x hx y hy hne => hI.1 (hRI hx) (hRI hy) hne, hRcard⟩
      have hDisj : Disjoint E (pairsIn R) := (graphOf_isNIndepSet_iff.mp hRind).2
      apply hNoIndep
      rw [Finset.mem_biUnion]
      exact ⟨R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hRcard⟩,
        Finset.mem_filter.mpr ⟨hEU, hDisj⟩⟩
    exact lt_trans (by exact_mod_cast hLt) hr_lt_5log
  · classical
    rintro ⟨𝒮, hPair, hCardGe⟩
    set Bnat : ℕ := ⌈B⌉₊
    have hB_le : B ≤ (Bnat : ℝ) := Nat.le_ceil B
    have hBnat_lt : (Bnat : ℝ) < B + 1 := Nat.ceil_lt_add_one (by positivity)
    have hDisc : ∀ S : Finset (Fin n),
        |(2 * (subEdgeCard (graphOf E) S : ℝ) - ((S.card.choose 2 : ℕ) : ℝ))| ≤ (Bnat : ℝ) := by
      intro S
      have hNot : ¬ (B < |(2 * ((E ∩ pairsIn S).card : ℝ) - ((pairsIn S).card : ℝ))|) := by
        intro hBad
        apply hNoDisc
        rw [Finset.mem_biUnion]
        exact ⟨S, Finset.mem_univ S, Finset.mem_filter.mpr ⟨hEU, hBad⟩⟩
      push Not at hNot
      rw [subEdgeCard, subEdgeFinset_graphOf, ← pairsIn_card S]
      exact hNot.trans hB_le
    let f : Set (Fin n) → ℕ × ℕ := fun s =>
      let S := s.toFinset
      (S.card, 2 * subEdgeCard (graphOf E) S + Bnat - S.card.choose 2)
    have hf_inj : Set.InjOn f 𝒮 := by
      intro s hs t ht hEq
      by_contra hne
      have hCardEq : s.toFinset.card = t.toFinset.card := congrArg Prod.fst hEq
      have hSncard : s.ncard = t.ncard := by
        rw [← Set.coe_toFinset s, ← Set.coe_toFinset t, Set.ncard_coe_finset, Set.ncard_coe_finset]
        exact hCardEq
      rcases hPair hs ht hne with hNeCard | hNeEdge
      · exact hNeCard hSncard
      · apply hNeEdge
        have hEdgeEq : 2 * subEdgeCard (graphOf E) s.toFinset + Bnat - s.toFinset.card.choose 2 =
            2 * subEdgeCard (graphOf E) t.toFinset + Bnat - t.toFinset.card.choose 2 :=
          congrArg Prod.snd hEq
        have hGeS : s.toFinset.card.choose 2 ≤ 2 * subEdgeCard (graphOf E) s.toFinset + Bnat := by
          have h := (abs_le.mp (hDisc s.toFinset)).1
          have : ((s.toFinset.card.choose 2 : ℕ) : ℝ) ≤
              (2 * subEdgeCard (graphOf E) s.toFinset + Bnat : ℕ) := by
            push_cast; linarith
          exact_mod_cast this
        have hGeT : t.toFinset.card.choose 2 ≤ 2 * subEdgeCard (graphOf E) t.toFinset + Bnat := by
          have h := (abs_le.mp (hDisc t.toFinset)).1
          have : ((t.toFinset.card.choose 2 : ℕ) : ℝ) ≤
              (2 * subEdgeCard (graphOf E) t.toFinset + Bnat : ℕ) := by
            push_cast; linarith
          exact_mod_cast this
        have hSubEq : subEdgeCard (graphOf E) s.toFinset = subEdgeCard (graphOf E) t.toFinset := by
          rw [hCardEq] at hEdgeEq hGeS
          omega
        have hs' := induce_edgeSet_ncard_eq_of_eq (graphOf E) (Set.coe_toFinset s)
        have ht' := induce_edgeSet_ncard_eq_of_eq (graphOf E) (Set.coe_toFinset t)
        rw [hs', ht', hSubEq]
    let target : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range (2 * Bnat + 1)
    let 𝒮f : Finset (Set (Fin n)) := 𝒮.toFinset
    have hImgSub : 𝒮f.image f ⊆ target := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨s, _, rfl⟩
      simp only [target, Finset.mem_product, Finset.mem_range, f]
      refine ⟨?_, ?_⟩
      · have hle : s.toFinset.card ≤ n := by simpa using Finset.card_le_univ s.toFinset
        omega
      · have hUp := (abs_le.mp (hDisc s.toFinset)).2
        have hNat : 2 * subEdgeCard (graphOf E) s.toFinset ≤
            s.toFinset.card.choose 2 + Bnat := by
          have : ((2 * subEdgeCard (graphOf E) s.toFinset : ℕ) : ℝ) ≤
              ((s.toFinset.card.choose 2 + Bnat : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast this
        omega
    have hNcardLe : 𝒮.ncard ≤ target.card := by
      have hInjF : Set.InjOn f (𝒮f : Set (Set (Fin n))) := by
        simpa [𝒮f, Set.coe_toFinset] using hf_inj
      have h1 : 𝒮f.card = (𝒮f.image f).card := (Finset.card_image_of_injOn hInjF).symm
      have h2 : (𝒮f.image f).card ≤ target.card := Finset.card_le_card hImgSub
      have h3 : 𝒮.ncard = 𝒮f.card := by
        rw [← Set.ncard_coe_finset 𝒮f]
        simp [𝒮f]
      omega
    have hTargetCard : (target.card : ℝ) < 20 * (n : ℝ) ^ (5 / 2 : ℝ) := by
      simp only [target, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
      have h52 : (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' (le_of_lt hn_pos) (by norm_num)]
        congr 1; norm_num
      have h32_ge : (1000 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
        have h32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hn_pos) (by norm_num)]
          congr 1; norm_num
        rw [h32]
        have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        have hsq : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
          exact Real.sqrt_le_sqrt (by linarith)
        nlinarith
      have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      rw [h52]
      simp only [B] at hBnat_lt
      nlinarith
    have hLeReal : (𝒮.ncard : ℝ) ≤ (target.card : ℝ) := by exact_mod_cast hNcardLe
    linarith

/-! ### Helpers for `erdos_636.variants.erdos_faudree_sos` -/

private def degIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (v : Fin n) : ℕ :=
  (L.filter (G.Adj v)).card

private def adjInd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : ℝ :=
  if G.Adj u v then 1 else 0

private lemma degIn_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (v : Fin n) :
    degIn G A v ≤ degIn G B v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hAB)

private lemma degIn_le_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (v : Fin n) :
    degIn G L v ≤ L.card :=
  Finset.card_filter_le _ _

private lemma sum_adjInd_eq_degIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (v : Fin n) :
    ∑ u ∈ L, adjInd G v u = (degIn G L v : ℝ) := by
  simp only [adjInd, degIn, Finset.sum_boole]

private lemma sum_adjInd_left_eq_degIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (v : Fin n) :
    ∑ u ∈ L, adjInd G u v = (degIn G L v : ℝ) := by
  have h : ∀ u, adjInd G u v = adjInd G v u := fun u => by
    simp only [adjInd, G.adj_comm]
  simp_rw [h]
  exact sum_adjInd_eq_degIn G L v

private lemma subEdgeCard_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    subEdgeCard G A ≤ subEdgeCard G B := by
  apply Finset.card_le_card
  intro e he
  simp only [subEdgeFinset, Finset.mem_filter, mem_pairsIn_iff] at he ⊢
  exact ⟨⟨he.1.1, fun v hv => hAB (he.1.2 v hv)⟩, he.2⟩

private lemma subEdgeCard_empty {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    subEdgeCard G (∅ : Finset (Fin n)) = 0 := by
  have h : subEdgeFinset G (∅ : Finset (Fin n)) = ∅ := by
    ext e
    simp only [subEdgeFinset, Finset.mem_filter, mem_pairsIn_iff, Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, hmem⟩, _⟩
    rcases e with ⟨u, v⟩
    exact hmem u (Sym2.mem_mk_left u v)
  simp [subEdgeCard, h]

private lemma subEdgeCard_insert {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : Finset (Fin n)} {a : Fin n} (ha : a ∉ L) :
    subEdgeCard G (insert a L) = subEdgeCard G L + degIn G L a := by
  have hEq : subEdgeFinset G (insert a L) =
      subEdgeFinset G L ∪ (L.filter (G.Adj a)).image (fun b => s(a, b)) := by
    ext e
    simp only [subEdgeFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      mem_pairsIn_iff, Finset.mem_insert]
    rcases e with ⟨u, v⟩
    simp only [SimpleGraph.mem_edgeSet, Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨⟨huv, hmem⟩, hAdj⟩
      have hu := hmem u (Sym2.mem_mk_left u v)
      have hv := hmem v (Sym2.mem_mk_right u v)
      rcases hu with rfl | huL
      · rcases hv with rfl | hvL
        · exact (huv rfl).elim
        · exact Or.inr ⟨v, ⟨hvL, hAdj⟩, rfl⟩
      · rcases hv with rfl | hvL
        · exact Or.inr ⟨u, ⟨huL, (G.adj_comm _ _).mp hAdj⟩, Sym2.eq_swap⟩
        · refine Or.inl ⟨⟨huv, fun x hx => ?_⟩, hAdj⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · rintro (⟨⟨huv, hmem⟩, hAdj⟩ | ⟨b, ⟨hbL, hAdj⟩, hEq⟩)
      · exact ⟨⟨huv, fun x hx => Or.inr (hmem x hx)⟩, hAdj⟩
      · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨⟨?_, ?_⟩, hAdj⟩
          · rintro rfl; exact ha hbL
          · intro x hx
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr hbL
        · refine ⟨⟨?_, ?_⟩, (G.adj_comm _ _).mp hAdj⟩
          · rintro rfl; exact ha hbL
          · intro x hx
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Or.inr hbL
            · exact Or.inl rfl
  have hDisj : Disjoint (subEdgeFinset G L) ((L.filter (G.Adj a)).image (fun b => s(a, b))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he2 with ⟨b, _, rfl⟩
    have hmem := (mem_pairsIn_iff.mp (Finset.mem_filter.mp he1).1).2 a (Sym2.mem_mk_left a b)
    exact ha hmem
  have hInj : Set.InjOn (fun b : Fin n => s(a, b)) ((L.filter (G.Adj a)) : Set (Fin n)) := by
    intro b1 hb1 b2 hb2 hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, hb1a⟩
    · rfl
    · have hb1L : b1 ∈ L := (Finset.mem_filter.mp hb1).1
      exact (ha (hb1a ▸ hb1L)).elim
  rw [subEdgeCard, hEq, Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injOn hInj]
  rfl

private lemma subEdgeCard_erase {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : Finset (Fin n)} {a : Fin n} (ha : a ∈ L) :
    subEdgeCard G L = subEdgeCard G (L.erase a) + degIn G (L.erase a) a := by
  have h := subEdgeCard_insert G (L := L.erase a) (a := a) (Finset.notMem_erase a L)
  rwa [Finset.insert_erase ha] at h

private lemma subEdgeCard_union_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hDisj : Disjoint A B) :
    subEdgeCard G (A ∪ B) = subEdgeCard G A + subEdgeCard G B + ∑ b ∈ B, degIn G A b := by
  induction B using Finset.induction_on with
  | empty => simp [subEdgeCard_empty]
  | @insert b B hb ih =>
    have hDisj' : Disjoint A B :=
      Finset.disjoint_of_subset_right (Finset.subset_insert b B) hDisj
    have hbA : b ∉ A := Finset.disjoint_right.mp hDisj (Finset.mem_insert_self b B)
    have hbAB : b ∉ A ∪ B := by simp [hbA, hb]
    have hUnion : A ∪ insert b B = insert b (A ∪ B) := by ext x; simp
    rw [hUnion, subEdgeCard_insert G hbAB, subEdgeCard_insert G hb,
      Finset.sum_insert hb, ih hDisj']
    have hDeg : degIn G (A ∪ B) b = degIn G A b + degIn G B b := by
      simp only [degIn, Finset.filter_union]
      exact Finset.card_union_of_disjoint
        (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hDisj'))
    rw [hDeg]
    omega

private lemma sum_degIn_eq_two_mul_subEdgeCard {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (L : Finset (Fin n)) :
    ∑ v ∈ L, degIn G L v = 2 * subEdgeCard G L := by
  induction L using Finset.induction_on with
  | empty => simp [subEdgeCard_empty]
  | @insert a L ha ih =>
    rw [Finset.sum_insert ha, subEdgeCard_insert G ha]
    have hDegA : degIn G (insert a L) a = degIn G L a := by
      simp only [degIn, Finset.filter_insert, G.loopless.irrefl a, ↓reduceIte]
    have hDegV : ∀ v ∈ L, degIn G (insert a L) v = degIn G L v + if G.Adj a v then 1 else 0 := by
      intro v hv
      have hne : a ∉ L.filter (G.Adj v) := fun h => ha (Finset.mem_filter.mp h).1
      simp only [degIn, Finset.filter_insert, G.adj_comm v a]
      split_ifs
      · rw [Finset.card_insert_of_notMem hne]
      · rfl
    rw [hDegA, Finset.sum_congr rfl hDegV, Finset.sum_add_distrib, ih]
    have hSumBoole : ∑ v ∈ L, (if G.Adj a v then 1 else 0) = degIn G L a := by
      simp [degIn]
    rw [hSumBoole]
    omega

private lemma subEdgeCard_eq_zero_imp_indep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (h0 : subEdgeCard G L = 0) :
    L.card ≤ G.indepNum := by
  have hInd : G.IsIndepSet (L : Set (Fin n)) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv huv hAdj
    have hmem : s(u, v) ∈ subEdgeFinset G L := by
      simp only [subEdgeFinset, Finset.mem_filter, mem_pairsIn_iff, Sym2.mk_isDiag_iff,
        SimpleGraph.mem_edgeSet]
      refine ⟨⟨huv, fun x hx => ?_⟩, hAdj⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    have hPos : 0 < (subEdgeFinset G L).card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
    exact (Nat.ne_of_gt hPos) h0
  exact hInd.card_le_indepNum

/-! ### Discrete Step-Counting & Swap-Path Helpers -/

private lemma card_image_ge_of_step (g : ℕ → ℕ) (T D : ℕ) (hD : 0 < D)
    (hStep : ∀ t < T, g (t + 1) ≤ g t + D) :
    ((g T - g 0 : ℕ) : ℝ) / (D : ℝ) ≤ (((Finset.range (T + 1)).image g).card : ℝ) := by
  classical
  set a := g 0
  set b := g T
  by_cases hab : a ≤ b
  · set q := (b - a) / D
    have hBucket : ∀ k ∈ Finset.range (q + 1),
        ∃ v ∈ (Finset.range (T + 1)).image g, a + k * D ≤ v ∧ v < a + (k + 1) * D := by
      intro k hk
      have hk_le : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hx_le_b : a + k * D ≤ b := by
        have h1 : k * D ≤ q * D := Nat.mul_le_mul_right D hk_le
        have h2 : q * D ≤ b - a := Nat.div_mul_le_self (b - a) D
        omega
      have hEx : ∃ t ≤ T, a + k * D ≤ g t := ⟨T, le_rfl, hx_le_b⟩
      let t := Nat.find hEx
      have ht_spec : t ≤ T ∧ a + k * D ≤ g t := Nat.find_spec hEx
      refine ⟨g t, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_le ht_spec.1), rfl⟩,
        ht_spec.2, ?_⟩
      cases ht0 : t with
      | zero =>
        have hge : a + k * D ≤ a := by simpa [a, ht0] using ht_spec.2
        have hk0 : k = 0 := by nlinarith
        subst hk0
        simp [a, hD]
      | succ t' =>
        have ht'_lt : t' < t := by omega
        have hNot := Nat.find_min hEx ht'_lt
        have ht'_le : t' ≤ T := by omega
        have hgt'_lt : g t' < a + k * D := by
          by_contra hGe
          push Not at hGe
          exact hNot ⟨ht'_le, hGe⟩
        have hSt := hStep t' (by omega)
        calc
          g (t' + 1) ≤ g t' + D := hSt
          _ < a + k * D + D := Nat.add_lt_add_right hgt'_lt D
          _ = a + (k + 1) * D := by ring
    have hCardGe : q + 1 ≤ ((Finset.range (T + 1)).image g).card := by
      have hInj : ∀ k ∈ Finset.range (q + 1),
          ∃ v ∈ (Finset.range (T + 1)).image g, (v - a) / D = k := by
        intro k hk
        rcases hBucket k hk with ⟨v, hv, hlo, hhi⟩
        refine ⟨v, hv, ?_⟩
        have h1 : k * D ≤ v - a := by omega
        have h2 : v - a < (k + 1) * D := by
          have : a + (k + 1) * D = a + k * D + D := by ring
          omega
        have hd1 : (v - a) / D * D ≤ v - a := Nat.div_mul_le_self (v - a) D
        have hd2 : v - a < D * ((v - a) / D + 1) := Nat.lt_mul_div_succ (v - a) hD
        nlinarith
      have hSub : Finset.range (q + 1) ⊆ ((Finset.range (T + 1)).image g).image (fun v => (v - a) / D) := by
        intro k hk
        rcases hInj k hk with ⟨v, hv, rfl⟩
        exact Finset.mem_image_of_mem _ hv
      calc
        q + 1 = (Finset.range (q + 1)).card := (Finset.card_range _).symm
        _ ≤ (((Finset.range (T + 1)).image g).image (fun v => (v - a) / D)).card :=
          Finset.card_le_card hSub
        _ ≤ ((Finset.range (T + 1)).image g).card := Finset.card_image_le
    have hDivLe : ((b - a : ℕ) : ℝ) / (D : ℝ) ≤ (q + 1 : ℕ) := by
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      rw [div_le_iff₀ hDpos]
      have hNat : b - a ≤ (q + 1) * D := by
        have h1 : b - a < D * (q + 1) := Nat.lt_mul_div_succ (b - a) hD
        have h2 : D * (q + 1) = (q + 1) * D := mul_comm _ _
        omega
      exact_mod_cast hNat
    exact hDivLe.trans (by exact_mod_cast hCardGe)
  · have hZero : b - a = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hab)
    simp only [b, a] at hZero
    rw [hZero]
    simp

private lemma exists_swap_path {n : ℕ} {H : Finset (Fin n)} {S₁ S₂ : Finset (Fin n)}
    (h1 : S₁ ⊆ H) (h2 : S₂ ⊆ H) (hCard : S₁.card = S₂.card) :
    ∃ (T : ℕ) (P : ℕ → Finset (Fin n)),
      P 0 = S₁ ∧ P T = S₂ ∧
      (∀ t ≤ T, P t ⊆ H ∧ (P t).card = S₁.card) ∧
      ∀ t < T, ∃ x ∈ P t, ∃ y ∈ H, y ∉ P t ∧ P (t + 1) = insert y ((P t).erase x) := by
  suffices ∀ d : ℕ, ∀ S₁ S₂ : Finset (Fin n), S₁ ⊆ H → S₂ ⊆ H → S₁.card = S₂.card →
      (S₁ \ S₂).card = d →
      ∃ (T : ℕ) (P : ℕ → Finset (Fin n)),
        P 0 = S₁ ∧ P T = S₂ ∧
        (∀ t ≤ T, P t ⊆ H ∧ (P t).card = S₁.card) ∧
        ∀ t < T, ∃ x ∈ P t, ∃ y ∈ H, y ∉ P t ∧ P (t + 1) = insert y ((P t).erase x) by
    exact this (S₁ \ S₂).card S₁ S₂ h1 h2 hCard rfl
  intro d
  induction d with
  | zero =>
    intro S₁ S₂ h1 _ hCard hDiff
    have hSub : S₁ ⊆ S₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hDiff)
    have hEq : S₁ = S₂ := Finset.eq_of_subset_of_card_le hSub (le_of_eq hCard.symm)
    refine ⟨0, fun _ => S₁, rfl, hEq, fun _ _ => ⟨h1, rfl⟩, fun t ht => (Nat.not_lt_zero t ht).elim⟩
  | succ d ih =>
    intro S₁ S₂ h1 h2 hCard hDiff
    have hPos1 : 0 < (S₁ \ S₂).card := by omega
    rcases Finset.card_pos.mp hPos1 with ⟨x, hx⟩
    have hx1 : x ∈ S₁ := (Finset.mem_sdiff.mp hx).1
    have hx2 : x ∉ S₂ := (Finset.mem_sdiff.mp hx).2
    have hDiffEq : (S₂ \ S₁).card = (S₁ \ S₂).card := by
      have hA := Finset.card_sdiff_add_card_inter S₁ S₂
      have hB := Finset.card_sdiff_add_card_inter S₂ S₁
      rw [Finset.inter_comm] at hB
      omega
    rcases Finset.card_pos.mp (by omega : 0 < (S₂ \ S₁).card) with ⟨y, hy⟩
    have hy2 : y ∈ S₂ := (Finset.mem_sdiff.mp hy).1
    have hy1 : y ∉ S₁ := (Finset.mem_sdiff.mp hy).2
    let S₁' := insert y (S₁.erase x)
    have h1' : S₁' ⊆ H := Finset.insert_subset (h2 hy2) ((Finset.erase_subset x S₁).trans h1)
    have hy_not_er : y ∉ S₁.erase x := fun h => hy1 (Finset.mem_of_mem_erase h)
    have hCard' : S₁'.card = S₁.card := by
      rw [Finset.card_insert_of_notMem hy_not_er, Finset.card_erase_of_mem hx1]
      have : 0 < S₁.card := Finset.card_pos.mpr ⟨x, hx1⟩
      omega
    have hDiff' : (S₁' \ S₂).card = d := by
      have hEqDiff : S₁' \ S₂ = (S₁ \ S₂).erase x := by
        ext z
        simp only [S₁', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hzx, hz1⟩, hz2⟩
          · exact (hz2 hy2).elim
          · exact ⟨hzx, hz1, hz2⟩
        · rintro ⟨hzx, hz1, hz2⟩
          exact ⟨Or.inr ⟨hzx, hz1⟩, hz2⟩
      rw [hEqDiff, Finset.card_erase_of_mem hx, hDiff]
      omega
    rcases ih S₁' S₂ h1' h2 (hCard'.trans hCard) hDiff' with ⟨T', P', hP0, hPT, hPinv, hPstep⟩
    let P : ℕ → Finset (Fin n) := fun t => if t = 0 then S₁ else P' (t - 1)
    refine ⟨T' + 1, P, by simp [P], by simp [P, hPT], ?_, ?_⟩
    · intro t ht
      rcases t with _ | t
      · simp [P, h1]
      · simp only [P, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have h := hPinv t (by omega)
        exact ⟨h.1, h.2.trans hCard'⟩
    · intro t ht
      rcases t with _ | t
      · simp only [P, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.sub_self, hP0]
        exact ⟨x, hx1, y, h2 hy2, hy1, rfl⟩
      · simp only [P, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        exact hPstep t (by omega)

private lemma edge_image_card_ge_of_diff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {H : Finset (Fin n)} {k D : ℕ} (hD : 0 < D) (hDegBound : ∀ v ∈ H, degIn G H v ≤ D)
    {S₁ S₂ : Finset (Fin n)} (h1 : S₁ ∈ H.powersetCard k) (h2 : S₂ ∈ H.powersetCard k) :
    ((subEdgeCard G S₂ - subEdgeCard G S₁ : ℕ) : ℝ) / (D : ℝ) ≤
      (((H.powersetCard k).image (subEdgeCard G)).card : ℝ) := by
  rcases Finset.mem_powersetCard.mp h1 with ⟨h1Sub, h1Card⟩
  rcases Finset.mem_powersetCard.mp h2 with ⟨h2Sub, h2Card⟩
  rcases exists_swap_path h1Sub h2Sub (h1Card.trans h2Card.symm) with
    ⟨T, P, hP0, hPT, hPinv, hPstep⟩
  let g : ℕ → ℕ := fun t => subEdgeCard G (P t)
  have hStep : ∀ t < T, g (t + 1) ≤ g t + D := by
    intro t ht
    rcases hPstep t ht with ⟨x, hx, y, hyH, hyNot, hEq⟩
    have hyNotEr : y ∉ (P t).erase x := fun h => hyNot (Finset.mem_of_mem_erase h)
    have hPsub : (P t).erase x ⊆ H := (Finset.erase_subset x (P t)).trans (hPinv t (le_of_lt ht)).1
    calc
      g (t + 1) = subEdgeCard G (insert y ((P t).erase x)) := by simp only [g, hEq]
      _ = subEdgeCard G ((P t).erase x) + degIn G ((P t).erase x) y :=
        subEdgeCard_insert G hyNotEr
      _ ≤ subEdgeCard G (P t) + degIn G H y :=
        Nat.add_le_add (subEdgeCard_mono G (Finset.erase_subset x (P t))) (degIn_mono G hPsub y)
      _ ≤ g t + D := Nat.add_le_add_left (hDegBound y hyH) _
  have hBnd := card_image_ge_of_step g T D hD hStep
  have hImgSub : (Finset.range (T + 1)).image g ⊆ (H.powersetCard k).image (subEdgeCard G) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
    have htLe : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hPt := hPinv t htLe
    exact Finset.mem_image.mpr ⟨P t, Finset.mem_powersetCard.mpr ⟨hPt.1, hPt.2.trans h1Card⟩, rfl⟩
  have hCardLe : (((Finset.range (T + 1)).image g).card : ℝ) ≤
      (((H.powersetCard k).image (subEdgeCard G)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hImgSub
  have hg0 : g 0 = subEdgeCard G S₁ := by simp [g, hP0]
  have hgT : g T = subEdgeCard G S₂ := by simp [g, hPT]
  rw [hg0, hgT] at hBnd
  exact hBnd.trans hCardLe

private lemma hasMany_of_sum_edgeCard_counts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (Kset : Finset ℕ) (bound : ℝ)
    (hSum : bound ≤ ∑ k ∈ Kset, (((H.powersetCard k).image (subEdgeCard G)).card : ℝ)) :
    HasManyDistinctInducedSubgraphs G bound := by
  classical
  let idx : Finset ((k : ℕ) × ℕ) :=
    Kset.sigma (fun k => (H.powersetCard k).image (subEdgeCard G))
  have hWit : ∀ p ∈ idx, ∃ S : Finset (Fin n), S ∈ H.powersetCard p.1 ∧ subEdgeCard G S = p.2 := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hImg⟩
    exact Finset.mem_image.mp hImg
  let chooseSet : ((k : ℕ) × ℕ) → Set (Fin n) := fun p =>
    if hp : p ∈ idx then ((Classical.choose (hWit p hp) : Finset (Fin n)) : Set (Fin n)) else ∅
  have hChooseSpec : ∀ p (hp : p ∈ idx),
      (chooseSet p).ncard = p.1 ∧ (G.induce (chooseSet p)).edgeSet.ncard = p.2 := by
    intro p hp
    have hEq : ((Classical.choose (hWit p hp) : Finset (Fin n)) : Set (Fin n)) = chooseSet p := by
      simp [chooseSet, hp]
    have hSpec := Classical.choose_spec (hWit p hp)
    refine ⟨?_, ?_⟩
    · rw [← hEq, Set.ncard_coe_finset]
      exact (Finset.mem_powersetCard.mp hSpec.1).2
    · rw [induce_edgeSet_ncard_eq_of_eq G hEq]
      exact hSpec.2
  let 𝒮f : Finset (Set (Fin n)) := idx.image chooseSet
  have hInj : Set.InjOn chooseSet (idx : Set ((k : ℕ) × ℕ)) := by
    intro p1 hp1 p2 hp2 hEq
    have h1 := hChooseSpec p1 hp1
    have h2 := hChooseSpec p2 hp2
    rw [hEq] at h1
    rcases p1 with ⟨k1, e1⟩
    rcases p2 with ⟨k2, e2⟩
    have hk : k1 = k2 := h1.1.symm.trans h2.1
    have he : e1 = e2 := h1.2.symm.trans h2.2
    subst hk; subst he; rfl
  refine ⟨(𝒮f : Set (Set (Fin n))), ?_, ?_⟩
  · intro s hs t ht hne
    rcases Finset.mem_image.mp hs with ⟨p1, hp1, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨p2, hp2, rfl⟩
    have hpne : p1 ≠ p2 := fun h => hne (by rw [h])
    have h1 := hChooseSpec p1 hp1
    have h2 := hChooseSpec p2 hp2
    by_cases hk : p1.1 = p2.1
    · right
      rw [h1.2, h2.2]
      intro he
      apply hpne
      rcases p1 with ⟨k1, e1⟩
      rcases p2 with ⟨k2, e2⟩
      simp only at hk he
      subst hk; subst he; rfl
    · left
      rw [h1.1, h2.1]
      exact hk
  · rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hInj, Finset.card_sigma]
    exact_mod_cast hSum

/-! ### High-Degree Pruning Lemma -/

private def pruneStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : ℕ) (L : Finset (Fin n)) : Finset (Fin n) :=
  L \ L.filter (fun v => 200 * 2 ^ i * (2 * subEdgeCard G L) < degIn G L v * L.card)

private def pruneSeq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → Finset (Fin n)
  | 0 => Finset.univ
  | i + 1 => pruneStep G i (pruneSeq G i)

private lemma exists_pruned_subgraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 100000 ≤ n) (hEdges : 4 * subEdgeCard G Finset.univ ≤ n ^ 2)
    (hIndep : 100 * G.indepNum < 99 * n) :
    ∃ (i : ℕ) (H : Finset (Fin n)),
      99 * n ≤ 100 * H.card ∧
      1 ≤ subEdgeCard G H ∧
      (2 * (subEdgeCard G H : ℝ)) / (H.card : ℝ) ^ 2 ≤ (6 / 10 : ℝ) / (16 : ℝ) ^ i ∧
      ∀ v ∈ H, (degIn G H v : ℝ) ≤
        (3200 * (2 : ℝ) ^ i) * ((2 * (subEdgeCard G H : ℝ)) / (H.card : ℝ) ^ 2) * (H.card : ℝ) := by
  have hInv : ∀ j : ℕ,
      ((n : ℝ) - ((pruneSeq G j).card : ℝ)) ≤ (n : ℝ) / 100 * (1 - (1 / 2 : ℝ) ^ j) ∧
      1 ≤ subEdgeCard G (pruneSeq G j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simp [pruneSeq], ?_⟩
      by_contra h0
      have hEq0 : subEdgeCard G (pruneSeq G 0) = 0 := by omega
      have hLe := subEdgeCard_eq_zero_imp_indep G (pruneSeq G 0) hEq0
      simp only [pruneSeq, Finset.card_univ, Fintype.card_fin] at hLe
      omega
    | succ j ih =>
      set L := pruneSeq G j
      set D := L.filter (fun v => 200 * 2 ^ j * (2 * subEdgeCard G L) < degIn G L v * L.card)
      have hDsub : D ⊆ L := Finset.filter_subset _ _
      have hDcard : D.card * (200 * 2 ^ j) ≤ n := by
        have hSum1 : D.card * (200 * 2 ^ j * (2 * subEdgeCard G L)) ≤
            ∑ v ∈ D, degIn G L v * L.card := by
          calc
            D.card * (200 * 2 ^ j * (2 * subEdgeCard G L))
                = ∑ _v ∈ D, (200 * 2 ^ j * (2 * subEdgeCard G L)) := by
                  rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ v ∈ D, degIn G L v * L.card :=
                  Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.mp hv).2
        have hSum2 : ∑ v ∈ D, degIn G L v * L.card ≤ (2 * subEdgeCard G L) * L.card := by
          calc
            ∑ v ∈ D, degIn G L v * L.card
                ≤ ∑ v ∈ L, degIn G L v * L.card :=
                  Finset.sum_le_sum_of_subset hDsub
            _ = (∑ v ∈ L, degIn G L v) * L.card := (Finset.sum_mul _ _ _).symm
            _ = (2 * subEdgeCard G L) * L.card := by rw [sum_degIn_eq_two_mul_subEdgeCard]
        have hPos : 0 < 2 * subEdgeCard G L := by have := ih.2; omega
        have hMul : D.card * (200 * 2 ^ j) * (2 * subEdgeCard G L) ≤ L.card * (2 * subEdgeCard G L) := by
          calc
            D.card * (200 * 2 ^ j) * (2 * subEdgeCard G L)
                = D.card * (200 * 2 ^ j * (2 * subEdgeCard G L)) := by ring
            _ ≤ (2 * subEdgeCard G L) * L.card := hSum1.trans hSum2
            _ = L.card * (2 * subEdgeCard G L) := mul_comm _ _
        have hLeL : D.card * (200 * 2 ^ j) ≤ L.card := Nat.le_of_mul_le_mul_right hMul hPos
        exact hLeL.trans (by simpa using Finset.card_le_univ L)
      have hDreal : (D.card : ℝ) ≤ (n : ℝ) / 100 * ((1 / 2 : ℝ) ^ j / 2) := by
        have h1 : (D.card : ℝ) * (200 * (2 : ℝ) ^ j) ≤ (n : ℝ) := by exact_mod_cast hDcard
        have h2 : (0 : ℝ) < 200 * (2 : ℝ) ^ j := by positivity
        have h3 := (le_div_iff₀ h2).mpr h1
        have hEq : (n : ℝ) / (200 * (2 : ℝ) ^ j) = (n : ℝ) / 100 * ((1 / 2 : ℝ) ^ j / 2) := by
          rw [one_div_pow]
          field_simp
          ring
        linarith
      have hStepCard : ((pruneSeq G (j + 1)).card : ℝ) = (L.card : ℝ) - (D.card : ℝ) := by
        have hNat : (pruneSeq G (j + 1)).card + D.card = L.card := by
          change (L \ D).card + D.card = L.card
          rw [Finset.card_sdiff_add_card_eq_card hDsub]
        have hCast : ((pruneSeq G (j + 1)).card : ℝ) + (D.card : ℝ) = (L.card : ℝ) := by
          exact_mod_cast hNat
        linarith
      have hNextCard : ((n : ℝ) - ((pruneSeq G (j + 1)).card : ℝ)) ≤
          (n : ℝ) / 100 * (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
        rw [hStepCard]
        have hPow : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j / 2 := by rw [pow_succ]; ring
        rw [hPow]
        linarith [ih.1, hDreal]
      refine ⟨hNextCard, ?_⟩
      have h99 : 99 * n ≤ 100 * (pruneSeq G (j + 1)).card := by
        have hPos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
        have hR : (99 : ℝ) * (n : ℝ) ≤ 100 * ((pruneSeq G (j + 1)).card : ℝ) := by nlinarith
        exact_mod_cast hR
      by_contra h0
      have hEq0 : subEdgeCard G (pruneSeq G (j + 1)) = 0 := by omega
      have hLe := subEdgeCard_eq_zero_imp_indep G (pruneSeq G (j + 1)) hEq0
      omega
  have hStopEx : ∃ i : ℕ, subEdgeCard G (pruneSeq G i) ≤ 16 * subEdgeCard G (pruneSeq G (i + 1)) := by
    by_contra hAll
    push Not at hAll
    have hDecay : ∀ k : ℕ, 16 ^ k * subEdgeCard G (pruneSeq G k) ≤ subEdgeCard G Finset.univ := by
      intro k
      induction k with
      | zero => simp [pruneSeq]
      | succ k ih =>
        have hk := hAll k
        calc
          16 ^ (k + 1) * subEdgeCard G (pruneSeq G (k + 1))
              = 16 ^ k * (16 * subEdgeCard G (pruneSeq G (k + 1))) := by ring
          _ ≤ 16 ^ k * subEdgeCard G (pruneSeq G k) := Nat.mul_le_mul_left _ (le_of_lt hk)
          _ ≤ subEdgeCard G Finset.univ := ih
    have hBig := hDecay (n ^ 2)
    have hPos := (hInv (n ^ 2)).2
    have h16 : n ^ 2 < 16 ^ (n ^ 2) := by
      have h2 : n ^ 2 < 2 ^ (n ^ 2) := Nat.lt_two_pow_self
      have hLe : 2 ^ (n ^ 2) ≤ 16 ^ (n ^ 2) := Nat.pow_le_pow_left (by norm_num) _
      omega
    have hLe : 16 ^ (n ^ 2) ≤ n ^ 2 := by
      calc
        16 ^ (n ^ 2) = 16 ^ (n ^ 2) * 1 := (mul_one _).symm
        _ ≤ 16 ^ (n ^ 2) * subEdgeCard G (pruneSeq G (n ^ 2)) := Nat.mul_le_mul_left _ hPos
        _ ≤ subEdgeCard G Finset.univ := hBig
        _ ≤ n ^ 2 := by omega
    omega
  classical
  let i := Nat.find hStopEx
  have hi_spec : subEdgeCard G (pruneSeq G i) ≤ 16 * subEdgeCard G (pruneSeq G (i + 1)) :=
    Nat.find_spec hStopEx
  have hi_min : ∀ j < i, 16 * subEdgeCard G (pruneSeq G (j + 1)) < subEdgeCard G (pruneSeq G j) := by
    intro j hj
    have := Nat.find_min hStopEx hj
    omega
  have hDecayI : 16 ^ i * subEdgeCard G (pruneSeq G i) ≤ subEdgeCard G Finset.univ := by
    suffices ∀ k ≤ i, 16 ^ k * subEdgeCard G (pruneSeq G k) ≤ subEdgeCard G Finset.univ from
      this i le_rfl
    intro k
    induction k with
    | zero => intro _; simp [pruneSeq]
    | succ k ih =>
      intro hk
      have hk' := hi_min k (by omega)
      calc
        16 ^ (k + 1) * subEdgeCard G (pruneSeq G (k + 1))
            = 16 ^ k * (16 * subEdgeCard G (pruneSeq G (k + 1))) := by ring
        _ ≤ 16 ^ k * subEdgeCard G (pruneSeq G k) := Nat.mul_le_mul_left _ (le_of_lt hk')
        _ ≤ subEdgeCard G Finset.univ := ih (by omega)
  let H := pruneSeq G (i + 1)
  have hH_sub : H ⊆ pruneSeq G i := Finset.sdiff_subset
  have hH_99 : 99 * n ≤ 100 * H.card := by
    have h1 := (hInv (i + 1)).1
    have hPos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (i + 1) := by positivity
    have hR : (99 : ℝ) * (n : ℝ) ≤ 100 * (H.card : ℝ) := by nlinarith
    exact_mod_cast hR
  have hH_pos : 1 ≤ subEdgeCard G H := (hInv (i + 1)).2
  have hH_card_pos : (0 : ℝ) < (H.card : ℝ) := by
    have : 0 < H.card := by omega
    exact_mod_cast this
  refine ⟨i, H, hH_99, hH_pos, ?_, ?_⟩
  · -- q ≤ (6 / 10) / 16^i
    have hE1 : 16 ^ i * subEdgeCard G H ≤ subEdgeCard G Finset.univ := by
      calc
        16 ^ i * subEdgeCard G H ≤ 16 ^ i * subEdgeCard G (pruneSeq G i) :=
          Nat.mul_le_mul_left _ (subEdgeCard_mono G hH_sub)
        _ ≤ subEdgeCard G Finset.univ := hDecayI
    have hE2 : 4 * (16 ^ i * subEdgeCard G H) ≤ n ^ 2 := by omega
    have hE2R : 4 * ((16 : ℝ) ^ i * (subEdgeCard G H : ℝ)) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hE2
    have h99R : (99 : ℝ) * (n : ℝ) ≤ 100 * (H.card : ℝ) := by exact_mod_cast hH_99
    have hSq : (99 : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ 100 ^ 2 * (H.card : ℝ) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · -- degIn G H v ≤ 3200 * 2^i * q * H.card
    intro v hv
    have hvL : v ∈ pruneSeq G i := hH_sub hv
    have hvNotD : ¬ (200 * 2 ^ i * (2 * subEdgeCard G (pruneSeq G i)) <
        degIn G (pruneSeq G i) v * (pruneSeq G i).card) := by
      intro hBad
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvL, hBad⟩)
    have hDegNat : degIn G H v * H.card ≤ 200 * 2 ^ i * (2 * (16 * subEdgeCard G H)) := by
      calc
        degIn G H v * H.card ≤ degIn G (pruneSeq G i) v * (pruneSeq G i).card :=
          Nat.mul_le_mul (degIn_mono G hH_sub v) (Finset.card_le_card hH_sub)
        _ ≤ 200 * 2 ^ i * (2 * subEdgeCard G (pruneSeq G i)) := le_of_not_gt hvNotD
        _ ≤ 200 * 2 ^ i * (2 * (16 * subEdgeCard G H)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi_spec)
    have hDegR : (degIn G H v : ℝ) * (H.card : ℝ) ≤
        6400 * (2 : ℝ) ^ i * (subEdgeCard G H : ℝ) := by
      have : ((degIn G H v * H.card : ℕ) : ℝ) ≤
          ((200 * 2 ^ i * (2 * (16 * subEdgeCard G H)) : ℕ) : ℝ) := by exact_mod_cast hDegNat
      push_cast at this
      linarith
    have hEqR : (3200 * (2 : ℝ) ^ i) * ((2 * (subEdgeCard G H : ℝ)) / (H.card : ℝ) ^ 2) *
        (H.card : ℝ) = (6400 * (2 : ℝ) ^ i * (subEdgeCard G H : ℝ)) / (H.card : ℝ) := by
      field_simp [ne_of_gt hH_card_pos]
      ring
    rw [hEqR, le_div_iff₀ hH_card_pos]
    exact hDegR

/-! ### Exact 4-Tuple Variance Identity & Averaging Lemmas -/

private lemma four_tuple_sum_identity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (hH : 0 < H.card) :
    let m : ℝ := H.card
    let e : ℝ := subEdgeCard G H
    let q : ℝ := 2 * e / m ^ 2
    (∑ u ∈ H, ∑ v ∈ H, ∑ w ∈ H, ∑ z ∈ H,
        (adjInd G u w - adjInd G v w - adjInd G u z + adjInd G v z) ^ 2) +
      8 * m * ∑ w ∈ H, ((degIn G H w : ℝ) - q * m) ^ 2 =
      4 * m ^ 4 * q * (1 - q) := by
  intro m e q
  have hm_pos : 0 < m := by dsimp only [m]; exact_mod_cast hH
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hSumDeg : ∑ w ∈ H, (degIn G H w : ℝ) = 2 * e := by
    dsimp only [e]; exact_mod_cast sum_degIn_eq_two_mul_subEdgeCard G H
  have hAdjSq : ∀ x y, adjInd G x y ^ 2 = adjInd G x y := fun x y => by
    simp only [adjInd]; split_ifs <;> norm_num
  have hInner : ∀ u v : Fin n,
      ∑ w ∈ H, ∑ z ∈ H, (adjInd G u w - adjInd G v w - adjInd G u z + adjInd G v z) ^ 2 =
        2 * m * ∑ w ∈ H, (adjInd G u w - adjInd G v w) ^ 2 -
        2 * ((degIn G H u : ℝ) - (degIn G H v : ℝ)) ^ 2 := by
    intro u v
    let B : Fin n → ℝ := fun w => adjInd G u w - adjInd G v w
    have hExp : ∀ w z, (adjInd G u w - adjInd G v w - adjInd G u z + adjInd G v z) ^ 2 =
        (B w) ^ 2 - 2 * B w * B z + (B z) ^ 2 := fun w z => by simp only [B]; ring
    simp_rw [hExp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hS1 : ∑ w ∈ H, ∑ _z ∈ H, (B w) ^ 2 = m * ∑ w ∈ H, (B w) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, m]
    have hS3 : ∑ _w ∈ H, ∑ z ∈ H, (B z) ^ 2 = m * ∑ z ∈ H, (B z) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, m]
    have hS2 : ∑ w ∈ H, ∑ z ∈ H, 2 * B w * B z = 2 * (∑ w ∈ H, B w) ^ 2 := by
      have : ∀ w, ∑ z ∈ H, 2 * B w * B z = 2 * B w * ∑ z ∈ H, B z := fun w => by
        rw [Finset.mul_sum]
      simp_rw [this, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
      ring
    have hSumB : ∑ w ∈ H, B w = (degIn G H u : ℝ) - (degIn G H v : ℝ) := by
      simp only [B, Finset.sum_sub_distrib, sum_adjInd_eq_degIn]
    rw [hS1, hS2, hS3, hSumB]
    ring
  simp_rw [hInner, Finset.sum_sub_distrib]
  have hPart1 : ∑ u ∈ H, ∑ v ∈ H, 2 * m * ∑ w ∈ H, (adjInd G u w - adjInd G v w) ^ 2 =
      8 * m ^ 2 * e - 4 * m * ∑ w ∈ H, (degIn G H w : ℝ) ^ 2 := by
    simp_rw [← Finset.mul_sum]
    have hSwap : ∑ u ∈ H, ∑ v ∈ H, ∑ w ∈ H, (adjInd G u w - adjInd G v w) ^ 2 =
        ∑ w ∈ H, ∑ u ∈ H, ∑ v ∈ H, (adjInd G u w - adjInd G v w) ^ 2 := by
      calc
        ∑ u ∈ H, ∑ v ∈ H, ∑ w ∈ H, (adjInd G u w - adjInd G v w) ^ 2
            = ∑ u ∈ H, ∑ w ∈ H, ∑ v ∈ H, (adjInd G u w - adjInd G v w) ^ 2 :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ w ∈ H, ∑ u ∈ H, ∑ v ∈ H, (adjInd G u w - adjInd G v w) ^ 2 := Finset.sum_comm
    rw [hSwap]
    have hEachW : ∀ w ∈ H, ∑ u ∈ H, ∑ v ∈ H, (adjInd G u w - adjInd G v w) ^ 2 =
        2 * m * (degIn G H w : ℝ) - 2 * (degIn G H w : ℝ) ^ 2 := by
      intro w _
      have hSq : ∀ u v, (adjInd G u w - adjInd G v w) ^ 2 =
          adjInd G u w - 2 * adjInd G u w * adjInd G v w + adjInd G v w := fun u v => by
        have h1 := hAdjSq u w
        have h2 := hAdjSq v w
        nlinarith
      simp_rw [hSq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hA : ∑ u ∈ H, ∑ _v ∈ H, adjInd G u w = m * (degIn G H w : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, sum_adjInd_left_eq_degIn, m]
      have hC : ∑ _u ∈ H, ∑ v ∈ H, adjInd G v w = m * (degIn G H w : ℝ) := by
        simp only [sum_adjInd_left_eq_degIn, Finset.sum_const, nsmul_eq_mul, m]
      have hB : ∑ u ∈ H, ∑ v ∈ H, 2 * adjInd G u w * adjInd G v w = 2 * (degIn G H w : ℝ) ^ 2 := by
        have : ∀ u, ∑ v ∈ H, 2 * adjInd G u w * adjInd G v w =
            2 * adjInd G u w * (degIn G H w : ℝ) := fun u => by
          rw [← Finset.mul_sum, sum_adjInd_left_eq_degIn]
        simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, sum_adjInd_left_eq_degIn]
        ring
      rw [hA, hB, hC]
      ring
    rw [Finset.sum_congr rfl hEachW, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hSumDeg]
    ring
  have hPart2 : ∑ u ∈ H, ∑ v ∈ H, 2 * ((degIn G H u : ℝ) - (degIn G H v : ℝ)) ^ 2 =
      4 * m * ∑ u ∈ H, (degIn G H u : ℝ) ^ 2 - 16 * e ^ 2 := by
    have hExp : ∀ u v, 2 * ((degIn G H u : ℝ) - (degIn G H v : ℝ)) ^ 2 =
        2 * (degIn G H u : ℝ) ^ 2 - 4 * (degIn G H u : ℝ) * (degIn G H v : ℝ) +
          2 * (degIn G H v : ℝ) ^ 2 := fun u v => by ring
    simp_rw [hExp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ u ∈ H, ∑ _v ∈ H, 2 * (degIn G H u : ℝ) ^ 2 =
        2 * m * ∑ u ∈ H, (degIn G H u : ℝ) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, m]
      ring
    have h3 : ∑ _u ∈ H, ∑ v ∈ H, 2 * (degIn G H v : ℝ) ^ 2 =
        2 * m * ∑ v ∈ H, (degIn G H v : ℝ) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, m]
      ring
    have h2 : ∑ u ∈ H, ∑ v ∈ H, 4 * (degIn G H u : ℝ) * (degIn G H v : ℝ) = 16 * e ^ 2 := by
      have : ∀ u, ∑ v ∈ H, 4 * (degIn G H u : ℝ) * (degIn G H v : ℝ) =
          4 * (degIn G H u : ℝ) * (2 * e) := fun u => by
        rw [← Finset.mul_sum, hSumDeg]
      simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, hSumDeg]
      ring
    rw [h1, h2, h3]
    ring
  have hVar : ∑ w ∈ H, ((degIn G H w : ℝ) - q * m) ^ 2 =
      ∑ w ∈ H, (degIn G H w : ℝ) ^ 2 - 4 * e ^ 2 / m := by
    have hExp : ∀ w, ((degIn G H w : ℝ) - q * m) ^ 2 =
        (degIn G H w : ℝ) ^ 2 - 2 * q * m * (degIn G H w : ℝ) + (q * m) ^ 2 := fun w => by ring
    simp_rw [hExp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hSumDeg, Finset.sum_const, nsmul_eq_mul]
    simp only [m, q]
    field_simp [hm_ne]
    ring
  rw [hPart1, hPart2, hVar]
  simp only [q]
  field_simp [hm_ne]
  ring

private lemma exists_powersetCard_sum_ge {α : Type*} [DecidableEq α] (S : Finset α)
    (k : ℕ) (hk : k ≤ S.card) (f : α → ℝ) :
    ∃ T ∈ S.powersetCard k, (k : ℝ) * ∑ x ∈ S, f x ≤ (S.card : ℝ) * ∑ x ∈ T, f x := by
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨∅, Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, rfl⟩, by simp⟩
  have hNonempty : (S.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  have hDouble : ∑ T ∈ S.powersetCard k, ∑ x ∈ T, f x =
      (((S.card - 1).choose (k - 1) : ℕ) : ℝ) * ∑ x ∈ S, f x := by
    have h1 : ∑ T ∈ S.powersetCard k, ∑ x ∈ T, f x =
        ∑ T ∈ S.powersetCard k, ∑ x ∈ S, if x ∈ T then f x else 0 := by
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hT).1]
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hFilt : (S.powersetCard k).filter (fun T => x ∈ T) =
        ((S.erase x).powersetCard (k - 1)).image (insert x) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨⟨hTS, hTcard⟩, hxT⟩
        refine ⟨T.erase x, ⟨Finset.erase_subset_erase x hTS, ?_⟩, Finset.insert_erase hxT⟩
        rw [Finset.card_erase_of_mem hxT, hTcard]
      · rintro ⟨U, ⟨hUsub, hUcard⟩, rfl⟩
        have hxU : x ∉ U := fun h => (Finset.notMem_erase x S) (hUsub h)
        refine ⟨⟨Finset.insert_subset hx (hUsub.trans (Finset.erase_subset x S)), ?_⟩,
          Finset.mem_insert_self x U⟩
        rw [Finset.card_insert_of_notMem hxU, hUcard]
        omega
    rw [hFilt, Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx]
    · intro U1 hU1 U2 hU2 hEq
      have hx1 : x ∉ U1 := fun h => (Finset.notMem_erase x S) ((Finset.mem_powersetCard.mp hU1).1 h)
      have hx2 : x ∉ U2 := fun h => (Finset.notMem_erase x S) ((Finset.mem_powersetCard.mp hU2).1 h)
      have := congrArg (fun W => W.erase x) hEq
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
  have hIdent : S.card * (S.card - 1).choose (k - 1) = k * S.card.choose k := by
    obtain ⟨n', hn'⟩ : ∃ n', S.card = n' + 1 := ⟨S.card - 1, by omega⟩
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hn', hk']
    simp only [Nat.add_sub_cancel]
    have := Nat.add_one_mul_choose_eq n' k'
    linarith
  have hSumEq : ∑ T ∈ S.powersetCard k, ((S.card : ℝ) * ∑ x ∈ T, f x) =
      ∑ _T ∈ S.powersetCard k, ((k : ℝ) * ∑ x ∈ S, f x) := by
    rw [← Finset.mul_sum, hDouble, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    have hIdR : (S.card : ℝ) * (((S.card - 1).choose (k - 1) : ℕ) : ℝ) =
        (k : ℝ) * ((S.card.choose k : ℕ) : ℝ) := by exact_mod_cast hIdent
    calc
      (S.card : ℝ) * ((((S.card - 1).choose (k - 1) : ℕ) : ℝ) * ∑ x ∈ S, f x)
          = ((S.card : ℝ) * (((S.card - 1).choose (k - 1) : ℕ) : ℝ)) * ∑ x ∈ S, f x := by ring
      _ = ((k : ℝ) * ((S.card.choose k : ℕ) : ℝ)) * ∑ x ∈ S, f x := by rw [hIdR]
      _ = ((S.card.choose k : ℕ) : ℝ) * ((k : ℝ) * ∑ x ∈ S, f x) := by ring
  rcases Finset.exists_le_of_sum_le hNonempty (le_of_eq hSumEq.symm) with ⟨T, hT, hLe⟩
  exact ⟨T, hT, hLe⟩

private lemma exists_powersetCard_sum_le {α : Type*} [DecidableEq α] (S : Finset α)
    (k : ℕ) (hk : k ≤ S.card) (f : α → ℝ) :
    ∃ T ∈ S.powersetCard k, (S.card : ℝ) * ∑ x ∈ T, f x ≤ (k : ℝ) * ∑ x ∈ S, f x := by
  rcases exists_powersetCard_sum_ge S k hk (fun x => -f x) with ⟨T, hT, hGe⟩
  refine ⟨T, hT, ?_⟩
  simp only [Finset.sum_neg_distrib, mul_neg] at hGe
  linarith

private lemma sum_powersetCard_subEdgeCard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (k : ℕ) (hk2 : 2 ≤ k) (hkA : k ≤ A.card) :
    ∑ T ∈ A.powersetCard k, subEdgeCard G T =
      (A.card - 2).choose (k - 2) * subEdgeCard G A := by
  have h1 : ∑ T ∈ A.powersetCard k, subEdgeCard G T =
      ∑ T ∈ A.powersetCard k, ∑ e ∈ subEdgeFinset G A, if e ∈ subEdgeFinset G T then 1 else 0 := by
    refine Finset.sum_congr rfl fun T hT => ?_
    have hSub : subEdgeFinset G T ⊆ subEdgeFinset G A := by
      intro e he
      simp only [subEdgeFinset, Finset.mem_filter, mem_pairsIn_iff] at he ⊢
      exact ⟨⟨he.1.1, fun v hv => (Finset.mem_powersetCard.mp hT).1 (he.1.2 v hv)⟩, he.2⟩
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSub,
      Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  rw [h1, Finset.sum_comm, mul_comm, subEdgeCard, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rcases e with ⟨u, v⟩
  have heP := mem_pairsIn_iff.mp (Finset.mem_filter.mp he).1
  have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using heP.1
  have huA : u ∈ A := heP.2 u (Sym2.mem_mk_left u v)
  have hvA : v ∈ A := heP.2 v (Sym2.mem_mk_right u v)
  have hAdj : G.Adj u v := (Finset.mem_filter.mp he).2
  let R := (A.erase u).erase v
  have hRcard : R.card = A.card - 2 := by
    have hvEr : v ∈ A.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvA⟩
    rw [Finset.card_erase_of_mem hvEr, Finset.card_erase_of_mem huA]
    omega
  have hFilt : (A.powersetCard k).filter (fun T => s(u, v) ∈ subEdgeFinset G T) =
      (R.powersetCard (k - 2)).image (fun U => insert u (insert v U)) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨hTA, hTcard⟩, heT⟩
      have heTP := mem_pairsIn_iff.mp (Finset.mem_filter.mp heT).1
      have huT : u ∈ T := heTP.2 u (Sym2.mem_mk_left u v)
      have hvT : v ∈ T := heTP.2 v (Sym2.mem_mk_right u v)
      refine ⟨(T.erase u).erase v, ⟨?_, ?_⟩, ?_⟩
      · exact Finset.erase_subset_erase v (Finset.erase_subset_erase u hTA)
      · have hvEr : v ∈ T.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvT⟩
        rw [Finset.card_erase_of_mem hvEr, Finset.card_erase_of_mem huT, hTcard]
        omega
      · have hvEr : v ∈ T.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvT⟩
        rw [Finset.insert_erase hvEr, Finset.insert_erase huT]
    · rintro ⟨U, ⟨hUR, hUcard⟩, rfl⟩
      have hvU : v ∉ U := fun h => (Finset.notMem_erase v _) (hUR h)
      have huU : u ∉ U := fun h =>
        (Finset.notMem_erase u A) (Finset.mem_of_mem_erase (hUR h))
      have huIns : u ∉ insert v U := by simp [huv, huU]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Finset.insert_subset huA (Finset.insert_subset hvA
          (hUR.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))))
      · rw [Finset.card_insert_of_notMem huIns, Finset.card_insert_of_notMem hvU, hUcard]
        omega
      · simp only [subEdgeFinset, Finset.mem_filter, mem_pairsIn_iff, Sym2.mk_isDiag_iff,
          SimpleGraph.mem_edgeSet]
        refine ⟨⟨huv, fun x hx => ?_⟩, hAdj⟩
        rcases Sym2.mem_iff.mp hx with hxu | hxv
        · rw [hxu]; exact Finset.mem_insert_self u _
        · rw [hxv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
  rw [hFilt, Finset.card_image_of_injOn, Finset.card_powersetCard, hRcard]
  intro U1 hU1 U2 hU2 hEq
  have hv1 : v ∉ U1 := fun h => (Finset.notMem_erase v _) ((Finset.mem_powersetCard.mp hU1).1 h)
  have hu1 : u ∉ U1 := fun h =>
    (Finset.notMem_erase u A) (Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp hU1).1 h))
  have hv2 : v ∉ U2 := fun h => (Finset.notMem_erase v _) ((Finset.mem_powersetCard.mp hU2).1 h)
  have hu2 : u ∉ U2 := fun h =>
    (Finset.notMem_erase u A) (Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp hU2).1 h))
  have h1 := congrArg (fun W => (W.erase u).erase v) hEq
  have huIns1 : u ∉ insert v U1 := by simp [huv, hu1]
  have huIns2 : u ∉ insert v U2 := by simp [huv, hu2]
  simpa [Finset.erase_insert huIns1, Finset.erase_insert huIns2,
    Finset.erase_insert hv1, Finset.erase_insert hv2] using h1

private lemma choose_two_mul_ident {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    m * (m - 1) * (m - 2).choose (k - 2) = k * (k - 1) * m.choose k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : (m' + 1) * m'.choose k' = (k' + 1) * (m' + 1).choose (k' + 1) := by
    have := Nat.add_one_mul_choose_eq m' k'
    linarith
  have h2 : (m' + 2) * (m' + 1).choose (k' + 1) = (k' + 2) * (m' + 2).choose (k' + 2) := by
    have := Nat.add_one_mul_choose_eq (m' + 1) (k' + 1)
    linarith
  calc
    (m' + 2) * (m' + 1) * m'.choose k'
        = (m' + 2) * ((m' + 1) * m'.choose k') := by ring
    _ = (m' + 2) * ((k' + 1) * (m' + 1).choose (k' + 1)) := by rw [h1]
    _ = (k' + 1) * ((m' + 2) * (m' + 1).choose (k' + 1)) := by ring
    _ = (k' + 1) * ((k' + 2) * (m' + 2).choose (k' + 2)) := by rw [h2]
    _ = (k' + 2) * (k' + 1) * (m' + 2).choose (k' + 2) := by ring

private lemma exists_powersetCard_subEdgeCard_ge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A : Finset (Fin n)) (k : ℕ) (hk2 : 2 ≤ k) (hkA : k ≤ A.card) :
    ∃ T ∈ A.powersetCard k,
      k * (k - 1) * subEdgeCard G A ≤ A.card * (A.card - 1) * subEdgeCard G T := by
  have hNonempty : (A.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hkA
  have hSum : ∑ T ∈ A.powersetCard k, (A.card * (A.card - 1) * subEdgeCard G T) =
      ∑ _T ∈ A.powersetCard k, (k * (k - 1) * subEdgeCard G A) := by
    rw [← Finset.mul_sum, sum_powersetCard_subEdgeCard G A k hk2 hkA,
      Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    calc
      A.card * (A.card - 1) * ((A.card - 2).choose (k - 2) * subEdgeCard G A)
          = (A.card * (A.card - 1) * (A.card - 2).choose (k - 2)) * subEdgeCard G A := by ring
      _ = (k * (k - 1) * A.card.choose k) * subEdgeCard G A := by
        rw [choose_two_mul_ident hk2 hkA]
      _ = A.card.choose k * (k * (k - 1) * subEdgeCard G A) := by ring
  have hSumR : ∑ T ∈ A.powersetCard k, ((A.card * (A.card - 1) * subEdgeCard G T : ℕ) : ℝ) =
      ∑ _T ∈ A.powersetCard k, ((k * (k - 1) * subEdgeCard G A : ℕ) : ℝ) := by exact_mod_cast hSum
  rcases Finset.exists_le_of_sum_le hNonempty (le_of_eq hSumR.symm) with ⟨T, hT, hLe⟩
  exact ⟨T, hT, by exact_mod_cast hLe⟩

private lemma exists_powersetCard_subEdgeCard_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A : Finset (Fin n)) (k : ℕ) (hk2 : 2 ≤ k) (hkA : k ≤ A.card) :
    ∃ T ∈ A.powersetCard k,
      A.card * (A.card - 1) * subEdgeCard G T ≤ k * (k - 1) * subEdgeCard G A := by
  have hNonempty : (A.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hkA
  have hSum : ∑ T ∈ A.powersetCard k, (A.card * (A.card - 1) * subEdgeCard G T) =
      ∑ _T ∈ A.powersetCard k, (k * (k - 1) * subEdgeCard G A) := by
    rw [← Finset.mul_sum, sum_powersetCard_subEdgeCard G A k hk2 hkA,
      Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    calc
      A.card * (A.card - 1) * ((A.card - 2).choose (k - 2) * subEdgeCard G A)
          = (A.card * (A.card - 1) * (A.card - 2).choose (k - 2)) * subEdgeCard G A := by ring
      _ = (k * (k - 1) * A.card.choose k) * subEdgeCard G A := by
        rw [choose_two_mul_ident hk2 hkA]
      _ = A.card.choose k * (k * (k - 1) * subEdgeCard G A) := by ring
  have hSumR : ∑ T ∈ A.powersetCard k, (-((A.card * (A.card - 1) * subEdgeCard G T : ℕ) : ℝ)) =
      ∑ _T ∈ A.powersetCard k, (-((k * (k - 1) * subEdgeCard G A : ℕ) : ℝ)) := by
    simp only [Finset.sum_neg_distrib]
    exact congrArg Neg.neg (by exact_mod_cast hSum)
  rcases Finset.exists_le_of_sum_le hNonempty (le_of_eq hSumR.symm) with ⟨T, hT, hLe⟩
  have hLeR : ((A.card * (A.card - 1) * subEdgeCard G T : ℕ) : ℝ) ≤
      ((k * (k - 1) * subEdgeCard G A : ℕ) : ℝ) := by linarith
  exact ⟨T, hT, by exact_mod_cast hLeR⟩

/-! ### Rademacher Khintchine Inequality -/

private def radSign {ℓ : ℕ} (ε : Fin ℓ → Bool) (a : Fin ℓ) : ℝ :=
  if ε a then 1 else -1

private lemma radSign_sq {ℓ : ℕ} (ε : Fin ℓ → Bool) (a : Fin ℓ) :
    radSign ε a * radSign ε a = 1 := by
  simp only [radSign]; split_ifs <;> norm_num

private lemma radSign_flip_sum_zero {ℓ : ℕ} (a : Fin ℓ) (g : (Fin ℓ → Bool) → ℝ)
    (hg : ∀ ε, g (Function.update ε a (!ε a)) = -g ε) :
    ∑ ε : Fin ℓ → Bool, g ε = 0 := by
  let flip : (Fin ℓ → Bool) ≃ (Fin ℓ → Bool) :=
    { toFun := fun ε => Function.update ε a (!ε a)
      invFun := fun ε => Function.update ε a (!ε a)
      left_inv := fun ε => by
        funext x
        by_cases hx : x = a
        · subst hx; simp
        · simp [hx]
      right_inv := fun ε => by
        funext x
        by_cases hx : x = a
        · subst hx; simp
        · simp [hx] }
  have hEq : ∑ ε : Fin ℓ → Bool, g ε = ∑ ε : Fin ℓ → Bool, g (flip ε) :=
    (Equiv.sum_comp flip g).symm
  have hNeg : ∑ ε : Fin ℓ → Bool, g (flip ε) = -(∑ ε : Fin ℓ → Bool, g ε) := by
    simp_rw [show ∀ ε, g (flip ε) = -g ε from hg, Finset.sum_neg_distrib]
  linarith

private lemma radSign_sum_pair {ℓ : ℕ} (a b : Fin ℓ) :
    ∑ ε : Fin ℓ → Bool, radSign ε a * radSign ε b = if a = b then (2 : ℝ) ^ ℓ else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, radSign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; rfl
  · simp only [hab, ↓reduceIte]
    refine radSign_flip_sum_zero a _ fun ε => ?_
    have h1 : radSign (Function.update ε a (!ε a)) a = -radSign ε a := by
      simp only [radSign, Function.update_self]; cases ε a <;> norm_num
    have h2 : radSign (Function.update ε a (!ε a)) b = radSign ε b := by
      simp only [radSign, Function.update_of_ne (Ne.symm hab)]
    rw [h1, h2]; ring

private lemma radSign_sum_quad_eq_zero {ℓ : ℕ} {a b c d : Fin ℓ}
    (h : ¬ ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    ∑ ε : Fin ℓ → Bool, radSign ε a * radSign ε b * radSign ε c * radSign ε d = 0 := by
  have hFlip : ∀ x : Fin ℓ,
      (x = a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) ∨
      (x ≠ a ∧ x = b ∧ x ≠ c ∧ x ≠ d) ∨
      (x ≠ a ∧ x ≠ b ∧ x = c ∧ x ≠ d) ∨
      (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x = d) →
      ∑ ε : Fin ℓ → Bool, radSign ε a * radSign ε b * radSign ε c * radSign ε d = 0 := by
    intro x hx
    refine radSign_flip_sum_zero x _ fun ε => ?_
    have hSelf : radSign (Function.update ε x (!ε x)) x = -radSign ε x := by
      simp only [radSign, Function.update_self]; cases ε x <;> norm_num
    have hNe : ∀ y, y ≠ x → radSign (Function.update ε x (!ε x)) y = radSign ε y := fun y hy => by
      simp only [radSign, Function.update_of_ne hy]
    rcases hx with ⟨rfl, h1, h2, h3⟩ | ⟨h1, rfl, h2, h3⟩ | ⟨h1, h2, rfl, h3⟩ | ⟨h1, h2, h3, rfl⟩
    · rw [hSelf, hNe _ h1.symm, hNe _ h2.symm, hNe _ h3.symm]; ring
    · rw [hNe _ h1.symm, hSelf, hNe _ h2.symm, hNe _ h3.symm]; ring
    · rw [hNe _ h1.symm, hNe _ h2.symm, hSelf, hNe _ h3.symm]; ring
    · rw [hNe _ h1.symm, hNe _ h2.symm, hNe _ h3.symm, hSelf]; ring
  by_cases hab : a = b
  · subst hab
    have hcd : c ≠ d := fun hcd => h (Or.inl ⟨rfl, hcd⟩)
    by_cases hac : a = c
    · subst hac
      exact hFlip d (Or.inr (Or.inr (Or.inr ⟨hcd.symm, hcd.symm, hcd.symm, rfl⟩)))
    · exact hFlip c (Or.inr (Or.inr (Or.inl ⟨Ne.symm hac, Ne.symm hac, rfl, hcd⟩)))
  · by_cases hac : a = c
    · subst hac
      have hbd : b ≠ d := fun hbd => h (Or.inr (Or.inl ⟨rfl, hbd⟩))
      by_cases had : a = d
      · subst had
        exact hFlip b (Or.inr (Or.inl ⟨Ne.symm hab, rfl, Ne.symm hab, hbd⟩))
      · exact hFlip d (Or.inr (Or.inr (Or.inr ⟨Ne.symm had, Ne.symm hbd, Ne.symm had, rfl⟩)))
    · by_cases had : a = d
      · subst had
        have hbc : b ≠ c := fun hbc => h (Or.inr (Or.inr ⟨rfl, hbc⟩))
        exact hFlip b (Or.inr (Or.inl ⟨Ne.symm hab, rfl, hbc, Ne.symm hab⟩))
      · exact hFlip a (Or.inl ⟨rfl, hab, hac, had⟩)

private lemma rademacher_khintchine {ℓ : ℕ} (c : Fin ℓ → ℝ) :
    (2 : ℝ) ^ ℓ * Real.sqrt (∑ a : Fin ℓ, (c a) ^ 2) ≤
      Real.sqrt 3 * ∑ ε : Fin ℓ → Bool, |∑ a : Fin ℓ, radSign ε a * c a| := by
  let X : (Fin ℓ → Bool) → ℝ := fun ε => ∑ a : Fin ℓ, radSign ε a * c a
  let K : ℝ := ∑ a : Fin ℓ, (c a) ^ 2
  have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS2 : ∑ ε : Fin ℓ → Bool, (X ε) ^ 2 = (2 : ℝ) ^ ℓ * K := by
    have hExp : ∀ ε, (X ε) ^ 2 = ∑ a : Fin ℓ, ∑ b : Fin ℓ,
        (radSign ε a * radSign ε b) * (c a * c b) := fun ε => by
      simp only [X, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hExp]
    rw [Finset.sum_comm]
    have hSwap : ∀ a : Fin ℓ, ∑ ε : Fin ℓ → Bool, ∑ b : Fin ℓ,
        (radSign ε a * radSign ε b) * (c a * c b) =
        ∑ b : Fin ℓ, (∑ ε : Fin ℓ → Bool, radSign ε a * radSign ε b) * (c a * c b) := fun a => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    simp_rw [hSwap, radSign_sum_pair]
    have hEach : ∀ a : Fin ℓ, ∑ b : Fin ℓ,
        (if a = b then (2 : ℝ) ^ ℓ else 0) * (c a * c b) = (2 : ℝ) ^ ℓ * (c a) ^ 2 := fun a => by
      simp [sq]
    simp_rw [hEach, ← Finset.mul_sum, K]
  have hS4 : ∑ ε : Fin ℓ → Bool, (X ε) ^ 4 ≤ 3 * (2 : ℝ) ^ ℓ * K ^ 2 := by
    have hExp : ∀ ε, (X ε) ^ 4 =
        ∑ a : Fin ℓ, ∑ b : Fin ℓ, ∑ c' : Fin ℓ, ∑ d : Fin ℓ,
          (radSign ε a * radSign ε b * radSign ε c' * radSign ε d) *
            (c a * c b * c c' * c d) := fun ε => by
      have h4 : (X ε) ^ 4 = X ε * X ε * X ε * X ε := by ring
      rw [h4]
      simp only [X, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hExp]
    have hSwap : ∑ ε : Fin ℓ → Bool, ∑ a : Fin ℓ, ∑ b : Fin ℓ, ∑ c' : Fin ℓ, ∑ d : Fin ℓ,
        (radSign ε a * radSign ε b * radSign ε c' * radSign ε d) * (c a * c b * c c' * c d) =
        ∑ a : Fin ℓ, ∑ b : Fin ℓ, ∑ c' : Fin ℓ, ∑ d : Fin ℓ,
          (∑ ε : Fin ℓ → Bool, radSign ε a * radSign ε b * radSign ε c' * radSign ε d) *
            (c a * c b * c c' * c d) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => (Finset.sum_mul _ _ _).symm
    rw [hSwap]
    have hEach : ∀ a b c' d : Fin ℓ,
        (∑ ε : Fin ℓ → Bool, radSign ε a * radSign ε b * radSign ε c' * radSign ε d) *
          (c a * c b * c c' * c d) ≤
        (2 : ℝ) ^ ℓ * ((if a = b ∧ c' = d then (c a) ^ 2 * (c c') ^ 2 else 0) +
          (if a = c' ∧ b = d then (c a) ^ 2 * (c b) ^ 2 else 0) +
          (if a = d ∧ b = c' then (c a) ^ 2 * (c b) ^ 2 else 0)) := by
      intro a b c' d
      have hCard2 : (∑ _ε : Fin ℓ → Bool, (1 : ℝ)) = (2 : ℝ) ^ ℓ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; rfl
      have hSumLe : ∀ s : (Fin ℓ → Bool) → ℝ, (∀ ε, s ε = 1) →
          ∑ ε : Fin ℓ → Bool, s ε = (2 : ℝ) ^ ℓ := fun s hs => by
        simp_rw [hs]; exact hCard2
      by_cases hP : (a = b ∧ c' = d) ∨ (a = c' ∧ b = d) ∨ (a = d ∧ b = c')
      · rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 : ∀ ε, radSign ε a * radSign ε a * radSign ε c' * radSign ε c' = 1 := fun ε => by
            rw [radSign_sq, one_mul, radSign_sq]
          rw [hSumLe _ h1]
          have hnn : 0 ≤ (c a) ^ 2 * (c c') ^ 2 := by positivity
          have hProd : c a * c a * c c' * c c' = (c a) ^ 2 * (c c') ^ 2 := by ring
          rw [hProd]
          have hI1 : (if a = a ∧ c' = c' then (c a) ^ 2 * (c c') ^ 2 else 0) = (c a) ^ 2 * (c c') ^ 2 := by
            simp
          have hI2 : 0 ≤ if a = c' ∧ a = c' then (c a) ^ 2 * (c a) ^ 2 else 0 := by split_ifs <;> positivity
          have hI3 : 0 ≤ if a = c' ∧ a = c' then (c a) ^ 2 * (c a) ^ 2 else 0 := by split_ifs <;> positivity
          rw [hI1]
          have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ := by positivity
          nlinarith
        · have h1 : ∀ ε, radSign ε a * radSign ε b * radSign ε a * radSign ε b = 1 := fun ε => by
            calc
              radSign ε a * radSign ε b * radSign ε a * radSign ε b
                  = (radSign ε a * radSign ε a) * (radSign ε b * radSign ε b) := by ring
              _ = 1 := by rw [radSign_sq, radSign_sq, mul_one]
          rw [hSumLe _ h1]
          have hProd : c a * c b * c a * c b = (c a) ^ 2 * (c b) ^ 2 := by ring
          rw [hProd]
          have hI2 : (if a = a ∧ b = b then (c a) ^ 2 * (c b) ^ 2 else 0) = (c a) ^ 2 * (c b) ^ 2 := by
            simp
          have hI1 : 0 ≤ if a = b ∧ a = b then (c a) ^ 2 * (c a) ^ 2 else 0 := by split_ifs <;> positivity
          have hI3 : 0 ≤ if a = b ∧ b = a then (c a) ^ 2 * (c b) ^ 2 else 0 := by split_ifs <;> positivity
          rw [hI2]
          have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ := by positivity
          nlinarith
        · have h1 : ∀ ε, radSign ε a * radSign ε b * radSign ε b * radSign ε a = 1 := fun ε => by
            calc
              radSign ε a * radSign ε b * radSign ε b * radSign ε a
                  = (radSign ε a * radSign ε a) * (radSign ε b * radSign ε b) := by ring
              _ = 1 := by rw [radSign_sq, radSign_sq, mul_one]
          rw [hSumLe _ h1]
          have hProd : c a * c b * c b * c a = (c a) ^ 2 * (c b) ^ 2 := by ring
          rw [hProd]
          have hI3 : (if a = a ∧ b = b then (c a) ^ 2 * (c b) ^ 2 else 0) = (c a) ^ 2 * (c b) ^ 2 := by
            simp
          have hI1 : 0 ≤ if a = b ∧ b = a then (c a) ^ 2 * (c b) ^ 2 else 0 := by split_ifs <;> positivity
          have hI2 : 0 ≤ if a = b ∧ b = a then (c a) ^ 2 * (c b) ^ 2 else 0 := by split_ifs <;> positivity
          rw [hI3]
          have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ := by positivity
          nlinarith
      · rw [radSign_sum_quad_eq_zero hP, zero_mul]
        positivity
    have hBound := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
        Finset.sum_le_sum fun c' (_ : c' ∈ Finset.univ) =>
          Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hEach a b c' d
    refine hBound.trans_eq ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hT1 : ∑ a : Fin ℓ, ∑ b : Fin ℓ, ∑ c' : Fin ℓ, ∑ d : Fin ℓ,
        (if a = b ∧ c' = d then (c a) ^ 2 * (c c') ^ 2 else 0) = K ^ 2 := by
      have hIn : ∀ a b c' : Fin ℓ, ∑ d : Fin ℓ,
          (if a = b ∧ c' = d then (c a) ^ 2 * (c c') ^ 2 else 0) =
          if a = b then (c a) ^ 2 * (c c') ^ 2 else 0 := fun a b c' => by
        by_cases hab : a = b <;> simp [hab]
      simp_rw [hIn]
      have hIn2 : ∀ a b : Fin ℓ, ∑ c' : Fin ℓ,
          (if a = b then (c a) ^ 2 * (c c') ^ 2 else 0) =
          if a = b then (c a) ^ 2 * K else 0 := fun a b => by
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte, ← Finset.mul_sum, K]
        · simp [hab]
      simp_rw [hIn2]
      simp [K, ← Finset.sum_mul, sq]
    have hT2 : ∑ a : Fin ℓ, ∑ b : Fin ℓ, ∑ c' : Fin ℓ, ∑ d : Fin ℓ,
        (if a = c' ∧ b = d then (c a) ^ 2 * (c b) ^ 2 else 0) = K ^ 2 := by
      have hIn : ∀ a b c' : Fin ℓ, ∑ d : Fin ℓ,
          (if a = c' ∧ b = d then (c a) ^ 2 * (c b) ^ 2 else 0) =
          if a = c' then (c a) ^ 2 * (c b) ^ 2 else 0 := fun a b c' => by
        by_cases hac : a = c' <;> simp [hac]
      simp_rw [hIn]
      simp [K, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hT3 : ∑ a : Fin ℓ, ∑ b : Fin ℓ, ∑ c' : Fin ℓ, ∑ d : Fin ℓ,
        (if a = d ∧ b = c' then (c a) ^ 2 * (c b) ^ 2 else 0) = K ^ 2 := by
      have hIn : ∀ a b c' : Fin ℓ, ∑ d : Fin ℓ,
          (if a = d ∧ b = c' then (c a) ^ 2 * (c b) ^ 2 else 0) =
          if b = c' then (c a) ^ 2 * (c b) ^ 2 else 0 := fun a b c' => by
        by_cases hbc : b = c' <;> simp [hbc]
      simp_rw [hIn]
      simp [K, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hT1, hT2, hT3]
    ring
  -- Combine hS2 and hS4 via two Cauchy-Schwarz inequalities
  by_cases hK0 : K = 0
  · rw [show ∑ a : Fin ℓ, (c a) ^ 2 = K from rfl, hK0, Real.sqrt_zero, mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg 3) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hKpos : 0 < K := lt_of_le_of_ne hK_nonneg (Ne.symm hK0)
  have hCS1 : (∑ ε : Fin ℓ → Bool, (X ε) ^ 2) ^ 2 ≤
      (∑ ε : Fin ℓ → Bool, |X ε|) * ∑ ε : Fin ℓ → Bool, |X ε| ^ 3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin ℓ → Bool))
      (fun ε => Real.sqrt |X ε|) (fun ε => |X ε| * Real.sqrt |X ε|)
    have hL : ∀ ε, Real.sqrt |X ε| * (|X ε| * Real.sqrt |X ε|) = (X ε) ^ 2 := fun ε => by
      calc
        Real.sqrt |X ε| * (|X ε| * Real.sqrt |X ε|)
            = |X ε| * (Real.sqrt |X ε| * Real.sqrt |X ε|) := by ring
        _ = |X ε| * |X ε| := by rw [Real.mul_self_sqrt (abs_nonneg _)]
        _ = (X ε) ^ 2 := by rw [← sq, sq_abs]
    have hR1 : ∀ ε, (Real.sqrt |X ε|) ^ 2 = |X ε| := fun ε => Real.sq_sqrt (abs_nonneg _)
    have hR2 : ∀ ε, (|X ε| * Real.sqrt |X ε|) ^ 2 = |X ε| ^ 3 := fun ε => by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    simpa only [hL, hR1, hR2] using h
  have hCS2 : (∑ ε : Fin ℓ → Bool, |X ε| ^ 3) ^ 2 ≤
      (∑ ε : Fin ℓ → Bool, (X ε) ^ 2) * ∑ ε : Fin ℓ → Bool, (X ε) ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin ℓ → Bool))
      (fun ε => |X ε|) (fun ε => (X ε) ^ 2)
    have hL : ∀ ε, |X ε| * (X ε) ^ 2 = |X ε| ^ 3 := fun ε => by
      rw [← sq_abs (X ε)]; ring
    have hR1 : ∀ ε, |X ε| ^ 2 = (X ε) ^ 2 := fun ε => sq_abs (X ε)
    have hR2 : ∀ ε, ((X ε) ^ 2) ^ 2 = (X ε) ^ 4 := fun ε => by ring
    simpa only [hL, hR1, hR2] using h
  have hS2pos : 0 < ∑ ε : Fin ℓ → Bool, (X ε) ^ 2 := by rw [hS2]; positivity
  have hPow4 : (∑ ε : Fin ℓ → Bool, (X ε) ^ 2) ^ 4 ≤
      (∑ ε : Fin ℓ → Bool, |X ε|) ^ 2 *
        ((∑ ε : Fin ℓ → Bool, (X ε) ^ 2) * ∑ ε : Fin ℓ → Bool, (X ε) ^ 4) := by
    have hSq := pow_le_pow_left₀ (by positivity) hCS1 2
    calc
      (∑ ε : Fin ℓ → Bool, (X ε) ^ 2) ^ 4
          = ((∑ ε : Fin ℓ → Bool, (X ε) ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ ε : Fin ℓ → Bool, |X ε|) * ∑ ε : Fin ℓ → Bool, |X ε| ^ 3) ^ 2 := hSq
      _ = (∑ ε : Fin ℓ → Bool, |X ε|) ^ 2 * (∑ ε : Fin ℓ → Bool, |X ε| ^ 3) ^ 2 := mul_pow _ _ 2
      _ ≤ (∑ ε : Fin ℓ → Bool, |X ε|) ^ 2 *
            ((∑ ε : Fin ℓ → Bool, (X ε) ^ 2) * ∑ ε : Fin ℓ → Bool, (X ε) ^ 4) := by
          gcongr
  have hCube : (∑ ε : Fin ℓ → Bool, (X ε) ^ 2) ^ 3 ≤
      (∑ ε : Fin ℓ → Bool, |X ε|) ^ 2 * ∑ ε : Fin ℓ → Bool, (X ε) ^ 4 := by
    have hMul : (∑ ε : Fin ℓ → Bool, (X ε) ^ 2) ^ 3 * (∑ ε : Fin ℓ → Bool, (X ε) ^ 2) ≤
        ((∑ ε : Fin ℓ → Bool, |X ε|) ^ 2 * ∑ ε : Fin ℓ → Bool, (X ε) ^ 4) *
          (∑ ε : Fin ℓ → Bool, (X ε) ^ 2) := by
      linarith [hPow4]
    exact le_of_mul_le_mul_right hMul hS2pos
  have hSqFinal : ((2 : ℝ) ^ ℓ * Real.sqrt K) ^ 2 ≤ (Real.sqrt 3 * ∑ ε : Fin ℓ → Bool, |X ε|) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hK_nonneg, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hSubst : ((2 : ℝ) ^ ℓ * K) ^ 3 ≤ (∑ ε : Fin ℓ → Bool, |X ε|) ^ 2 * (3 * (2 : ℝ) ^ ℓ * K ^ 2) := by
      rw [← hS2]
      exact hCube.trans (mul_le_mul_of_nonneg_left hS4 (sq_nonneg _))
    have hFactor : ((2 : ℝ) ^ ℓ) ^ 2 * K * ((2 : ℝ) ^ ℓ * K ^ 2) ≤
        (3 * (∑ ε : Fin ℓ → Bool, |X ε|) ^ 2) * ((2 : ℝ) ^ ℓ * K ^ 2) := by
      linarith [hSubst]
    exact le_of_mul_le_mul_right hFactor (by positivity)
  have hRHS_nn : 0 ≤ Real.sqrt 3 * ∑ ε : Fin ℓ → Bool, |X ε| :=
    mul_nonneg (Real.sqrt_nonneg 3) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hLHS_nn : 0 ≤ (2 : ℝ) ^ ℓ * Real.sqrt K := by positivity
  nlinarith [sq_nonneg ((2 : ℝ) ^ ℓ * Real.sqrt K - Real.sqrt 3 * ∑ ε : Fin ℓ → Bool, |X ε|)]

/-! ### Permutation 4-Tuple Averaging -/

private def distinct4 (m : ℕ) : Finset (Fin m × Fin m × Fin m × Fin m) :=
  Finset.univ.filter fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
    t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2

private lemma exists_perm_map_four {m : ℕ}
    {i1 i2 i3 i4 j1 j2 j3 j4 : Fin m}
    (hi12 : i1 ≠ i2) (hi13 : i1 ≠ i3) (hi14 : i1 ≠ i4)
    (hi23 : i2 ≠ i3) (hi24 : i2 ≠ i4) (hi34 : i3 ≠ i4)
    (hj12 : j1 ≠ j2) (hj13 : j1 ≠ j3) (hj14 : j1 ≠ j4)
    (hj23 : j2 ≠ j3) (hj24 : j2 ≠ j4) (hj34 : j3 ≠ j4) :
    ∃ τ : Equiv.Perm (Fin m), τ i1 = j1 ∧ τ i2 = j2 ∧ τ i3 = j3 ∧ τ i4 = j4 := by
  let τ1 : Equiv.Perm (Fin m) := Equiv.swap i1 j1
  have h1_1 : τ1 i1 = j1 := Equiv.swap_apply_left i1 j1
  have h1_2ne1 : τ1 i2 ≠ j1 := fun h => hi12 (τ1.injective (h1_1.trans h.symm))
  let τ2 : Equiv.Perm (Fin m) := Equiv.swap (τ1 i2) j2 * τ1
  have h2_1 : τ2 i1 = j1 := by
    simp only [τ2, Equiv.Perm.coe_mul, Function.comp_apply, h1_1]
    exact Equiv.swap_apply_of_ne_of_ne h1_2ne1.symm hj12
  have h2_2 : τ2 i2 = j2 := by
    simp only [τ2, Equiv.Perm.coe_mul, Function.comp_apply]
    exact Equiv.swap_apply_left _ _
  have h2_3ne1 : τ2 i3 ≠ j1 := fun h => hi13 (τ2.injective (h2_1.trans h.symm))
  have h2_3ne2 : τ2 i3 ≠ j2 := fun h => hi23 (τ2.injective (h2_2.trans h.symm))
  let τ3 : Equiv.Perm (Fin m) := Equiv.swap (τ2 i3) j3 * τ2
  have h3_1 : τ3 i1 = j1 := by
    simp only [τ3, Equiv.Perm.coe_mul, Function.comp_apply, h2_1]
    exact Equiv.swap_apply_of_ne_of_ne h2_3ne1.symm hj13
  have h3_2 : τ3 i2 = j2 := by
    simp only [τ3, Equiv.Perm.coe_mul, Function.comp_apply, h2_2]
    exact Equiv.swap_apply_of_ne_of_ne h2_3ne2.symm hj23
  have h3_3 : τ3 i3 = j3 := by
    simp only [τ3, Equiv.Perm.coe_mul, Function.comp_apply]
    exact Equiv.swap_apply_left _ _
  have h3_4ne1 : τ3 i4 ≠ j1 := fun h => hi14 (τ3.injective (h3_1.trans h.symm))
  have h3_4ne2 : τ3 i4 ≠ j2 := fun h => hi24 (τ3.injective (h3_2.trans h.symm))
  have h3_4ne3 : τ3 i4 ≠ j3 := fun h => hi34 (τ3.injective (h3_3.trans h.symm))
  let τ4 : Equiv.Perm (Fin m) := Equiv.swap (τ3 i4) j4 * τ3
  refine ⟨τ4, ?_, ?_, ?_, ?_⟩
  · simp only [τ4, Equiv.Perm.coe_mul, Function.comp_apply, h3_1]
    exact Equiv.swap_apply_of_ne_of_ne h3_4ne1.symm hj14
  · simp only [τ4, Equiv.Perm.coe_mul, Function.comp_apply, h3_2]
    exact Equiv.swap_apply_of_ne_of_ne h3_4ne2.symm hj24
  · simp only [τ4, Equiv.Perm.coe_mul, Function.comp_apply, h3_3]
    exact Equiv.swap_apply_of_ne_of_ne h3_4ne3.symm hj34
  · simp only [τ4, Equiv.Perm.coe_mul, Function.comp_apply]
    exact Equiv.swap_apply_left _ _

private lemma perm_four_tuple_avg {m : ℕ} (F : Fin m → Fin m → Fin m → Fin m → ℝ)
    {i1 i2 i3 i4 : Fin m}
    (hi12 : i1 ≠ i2) (hi13 : i1 ≠ i3) (hi14 : i1 ≠ i4)
    (hi23 : i2 ≠ i3) (hi24 : i2 ≠ i4) (hi34 : i3 ≠ i4) :
    ((distinct4 m).card : ℝ) * ∑ σ : Equiv.Perm (Fin m), F (σ i1) (σ i2) (σ i3) (σ i4) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        ∑ t ∈ distinct4 m, F t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  have hConst : ∀ t ∈ distinct4 m,
      ∑ σ : Equiv.Perm (Fin m), F (σ t.1) (σ t.2.1) (σ t.2.2.1) (σ t.2.2.2) =
      ∑ σ : Equiv.Perm (Fin m), F (σ i1) (σ i2) (σ i3) (σ i4) := by
    intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h13, h14, h23, h24, h34⟩
    rcases exists_perm_map_four hi12 hi13 hi14 hi23 hi24 hi34 h12 h13 h14 h23 h24 h34 with
      ⟨τ, hτ1, hτ2, hτ3, hτ4⟩
    have hBij := Equiv.sum_comp (Equiv.mulRight τ)
      (fun σ : Equiv.Perm (Fin m) => F (σ i1) (σ i2) (σ i3) (σ i4))
    simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply,
      hτ1, hτ2, hτ3, hτ4] at hBij
    exact hBij
  calc
    ((distinct4 m).card : ℝ) * ∑ σ : Equiv.Perm (Fin m), F (σ i1) (σ i2) (σ i3) (σ i4)
        = ∑ t ∈ distinct4 m, ∑ σ : Equiv.Perm (Fin m), F (σ t.1) (σ t.2.1) (σ t.2.2.1) (σ t.2.2.2) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun t ht => (hConst t ht).symm
    _ = ∑ σ : Equiv.Perm (Fin m), ∑ t ∈ distinct4 m, F (σ t.1) (σ t.2.1) (σ t.2.2.1) (σ t.2.2.2) :=
          Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin m), ∑ t ∈ distinct4 m, F t.1 t.2.1 t.2.2.1 t.2.2.2 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          refine Finset.sum_bij (fun t _ => (σ t.1, σ t.2.1, σ t.2.2.1, σ t.2.2.2)) ?_ ?_ ?_ ?_
          · intro t ht
            rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h13, h14, h23, h24, h34⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              σ.injective.ne h12, σ.injective.ne h13, σ.injective.ne h14,
              σ.injective.ne h23, σ.injective.ne h24, σ.injective.ne h34⟩
          · intro t1 _ t2 _ hEq
            have c1 : t1.1 = t2.1 := σ.injective (congrArg Prod.fst hEq)
            have c2 : t1.2.1 = t2.2.1 := σ.injective (congrArg (fun p => p.2.1) hEq)
            have c3 : t1.2.2.1 = t2.2.2.1 := σ.injective (congrArg (fun p => p.2.2.1) hEq)
            have c4 : t1.2.2.2 = t2.2.2.2 := σ.injective (congrArg (fun p => p.2.2.2) hEq)
            exact Prod.ext c1 (Prod.ext c2 (Prod.ext c3 c4))
          · intro t ht
            rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h13, h14, h23, h24, h34⟩
            refine ⟨(σ⁻¹ t.1, σ⁻¹ t.2.1, σ⁻¹ t.2.2.1, σ⁻¹ t.2.2.2), ?_, by simp⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              σ⁻¹.injective.ne h12, σ⁻¹.injective.ne h13, σ⁻¹.injective.ne h14,
              σ⁻¹.injective.ne h23, σ⁻¹.injective.ne h24, σ⁻¹.injective.ne h34⟩
          · intro _ _; rfl
    _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
          ∑ t ∈ distinct4 m, F t.1 t.2.1 t.2.2.1 t.2.2.2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma nonDistinct4_sum_le {m : ℕ} (a : Fin m → Fin m → ℝ)
    (ha01 : ∀ x y, a x y = 0 ∨ a x y = 1) (haSym : ∀ x y, a x y = a y x)
    (haDiag : ∀ x, a x x = 0) :
    let F : Fin m → Fin m → Fin m → Fin m → ℝ :=
      fun u v w z => (a u w - a v w - a u z + a v z) ^ 2
    ∑ t ∈ Finset.univ \ distinct4 m, F t.1 t.2.1 t.2.2.1 t.2.2.2 ≤
      48 * (m : ℝ) * ∑ x : Fin m, ∑ y : Fin m, a x y := by
  intro F
  have hFle : ∀ u v w z, F u v w z ≤ 4 * (a u w + a v w + a u z + a v z) := fun u v w z => by
    simp only [F]
    rcases ha01 u w with h1 | h1 <;> rcases ha01 v w with h2 | h2 <;>
      rcases ha01 u z with h3 | h3 <;> rcases ha01 v z with h4 | h4 <;>
      rw [h1, h2, h3, h4] <;> norm_num
  have hFnn : ∀ t : Fin m × Fin m × Fin m × Fin m, 0 ≤ F t.1 t.2.1 t.2.2.1 t.2.2.2 :=
    fun _ => sq_nonneg _
  set Esum : ℝ := ∑ x : Fin m, ∑ y : Fin m, a x y
  have hS_xy : ∑ x : Fin m, ∑ y : Fin m, ∑ _z : Fin m, a x y = (m : ℝ) * Esum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Esum]
  have hS_yx : ∑ x : Fin m, ∑ y : Fin m, ∑ _z : Fin m, a y x = (m : ℝ) * Esum := by
    simp_rw [haSym]; exact hS_xy
  have hS_xz : ∑ x : Fin m, ∑ _y : Fin m, ∑ z : Fin m, a x z = (m : ℝ) * Esum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Esum]
  have hS_yz : ∑ _x : Fin m, ∑ y : Fin m, ∑ z : Fin m, a y z = (m : ℝ) * Esum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Esum]
  let S1 : Finset (Fin m × Fin m × Fin m × Fin m) := Finset.univ.filter fun t => t.1 = t.2.1
  let S2 : Finset (Fin m × Fin m × Fin m × Fin m) := Finset.univ.filter fun t => t.2.2.1 = t.2.2.2
  let S3 : Finset (Fin m × Fin m × Fin m × Fin m) := Finset.univ.filter fun t => t.1 = t.2.2.1
  let S4 : Finset (Fin m × Fin m × Fin m × Fin m) := Finset.univ.filter fun t => t.1 = t.2.2.2
  let S5 : Finset (Fin m × Fin m × Fin m × Fin m) := Finset.univ.filter fun t => t.2.1 = t.2.2.1
  let S6 : Finset (Fin m × Fin m × Fin m × Fin m) := Finset.univ.filter fun t => t.2.1 = t.2.2.2
  let cov := S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6
  have hSubCov : Finset.univ \ distinct4 m ⊆ cov := by
    intro t ht
    have hNot : ¬ (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2) := by
      intro hAll
      exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAll⟩)
    simp only [cov, S1, S2, S3, S4, S5, S6, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hZero1 : ∑ t ∈ S1, F t.1 t.2.1 t.2.2.1 t.2.2.2 = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have h : t.1 = t.2.1 := (Finset.mem_filter.mp ht).2
    simp only [F, h]; ring
  have hZero2 : ∑ t ∈ S2, F t.1 t.2.1 t.2.2.1 t.2.2.2 = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have h : t.2.2.1 = t.2.2.2 := (Finset.mem_filter.mp ht).2
    simp only [F, h]; ring
  have hC1 : ∑ t ∈ S3, F t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ 12 * (m : ℝ) * Esum := by
    have hBij : ∑ t ∈ S3, F t.1 t.2.1 t.2.2.1 t.2.2.2 =
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m)), F p.1 p.2.1 p.1 p.2.2 := by
      refine Finset.sum_bij (fun t _ => (t.1, t.2.1, t.2.2.2)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro t1 ht1 t2 ht2 hEq
        rcases Prod.mk.inj hEq with ⟨e1, h2⟩
        rcases Prod.mk.inj h2 with ⟨e2, e4⟩
        have e3 : t1.2.2.1 = t2.2.2.1 := by
          rw [← (Finset.mem_filter.mp ht1).2, ← (Finset.mem_filter.mp ht2).2, e1]
        exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
      · rintro ⟨u, v, z⟩ _
        exact ⟨(u, v, u, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro t ht
        rw [(Finset.mem_filter.mp ht).2]
    rw [hBij]
    simp_rw [Fintype.sum_prod_type]
    calc
      ∑ u : Fin m, ∑ v : Fin m, ∑ z : Fin m, F u v u z
          ≤ ∑ u : Fin m, ∑ v : Fin m, ∑ z : Fin m, 4 * (a u u + a v u + a u z + a v z) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => hFle _ _ _ _
      _ = 4 * (∑ u : Fin m, ∑ v : Fin m, ∑ z : Fin m, a v u +
               ∑ u : Fin m, ∑ v : Fin m, ∑ z : Fin m, a u z +
               ∑ u : Fin m, ∑ v : Fin m, ∑ z : Fin m, a v z) := by
            simp_rw [haDiag, zero_add, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 12 * (m : ℝ) * Esum := by rw [hS_yx, hS_xz, hS_yz]; ring
  have hC2 : ∑ t ∈ S4, F t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ 12 * (m : ℝ) * Esum := by
    have hBij : ∑ t ∈ S4, F t.1 t.2.1 t.2.2.1 t.2.2.2 =
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m)), F p.1 p.2.1 p.2.2 p.1 := by
      refine Finset.sum_bij (fun t _ => (t.1, t.2.1, t.2.2.1)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro t1 ht1 t2 ht2 hEq
        rcases Prod.mk.inj hEq with ⟨e1, h2⟩
        rcases Prod.mk.inj h2 with ⟨e2, e3⟩
        have e4 : t1.2.2.2 = t2.2.2.2 := by
          rw [← (Finset.mem_filter.mp ht1).2, ← (Finset.mem_filter.mp ht2).2, e1]
        exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
      · rintro ⟨u, v, w⟩ _
        exact ⟨(u, v, w, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro t ht
        rw [(Finset.mem_filter.mp ht).2]
    rw [hBij]
    simp_rw [Fintype.sum_prod_type]
    calc
      ∑ u : Fin m, ∑ v : Fin m, ∑ w : Fin m, F u v w u
          ≤ ∑ u : Fin m, ∑ v : Fin m, ∑ w : Fin m, 4 * (a u w + a v w + a u u + a v u) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => hFle _ _ _ _
      _ = 4 * (∑ u : Fin m, ∑ v : Fin m, ∑ w : Fin m, a u w +
               ∑ u : Fin m, ∑ v : Fin m, ∑ w : Fin m, a v w +
               ∑ u : Fin m, ∑ v : Fin m, ∑ w : Fin m, a v u) := by
            simp_rw [haDiag, add_zero, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 12 * (m : ℝ) * Esum := by rw [hS_xz, hS_yz, hS_yx]; ring
  have hC3 : ∑ t ∈ S5, F t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ 12 * (m : ℝ) * Esum := by
    have hBij : ∑ t ∈ S5, F t.1 t.2.1 t.2.2.1 t.2.2.2 =
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m)), F p.1 p.2.1 p.2.1 p.2.2 := by
      refine Finset.sum_bij (fun t _ => (t.1, t.2.1, t.2.2.2)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro t1 ht1 t2 ht2 hEq
        rcases Prod.mk.inj hEq with ⟨e1, h2⟩
        rcases Prod.mk.inj h2 with ⟨e2, e4⟩
        have e3 : t1.2.2.1 = t2.2.2.1 := by
          rw [← (Finset.mem_filter.mp ht1).2, ← (Finset.mem_filter.mp ht2).2, e2]
        exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
      · rintro ⟨u, v, z⟩ _
        exact ⟨(u, v, v, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro t ht
        rw [(Finset.mem_filter.mp ht).2]
    rw [hBij]
    simp_rw [Fintype.sum_prod_type]
    calc
      ∑ u : Fin m, ∑ v : Fin m, ∑ z : Fin m, F u v v z
          ≤ ∑ u : Fin m, ∑ v : Fin m, ∑ z : Fin m, 4 * (a u v + a v v + a u z + a v z) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => hFle _ _ _ _
      _ = 4 * (∑ u : Fin m, ∑ v : Fin m, ∑ z : Fin m, a u v +
               ∑ u : Fin m, ∑ v : Fin m, ∑ z : Fin m, a u z +
               ∑ u : Fin m, ∑ v : Fin m, ∑ z : Fin m, a v z) := by
            simp_rw [haDiag, add_zero, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 12 * (m : ℝ) * Esum := by rw [hS_xy, hS_xz, hS_yz]; ring
  have hC4 : ∑ t ∈ S6, F t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ 12 * (m : ℝ) * Esum := by
    have hBij : ∑ t ∈ S6, F t.1 t.2.1 t.2.2.1 t.2.2.2 =
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m × Fin m)), F p.1 p.2.1 p.2.2 p.2.1 := by
      refine Finset.sum_bij (fun t _ => (t.1, t.2.1, t.2.2.1)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro t1 ht1 t2 ht2 hEq
        rcases Prod.mk.inj hEq with ⟨e1, h2⟩
        rcases Prod.mk.inj h2 with ⟨e2, e3⟩
        have e4 : t1.2.2.2 = t2.2.2.2 := by
          rw [← (Finset.mem_filter.mp ht1).2, ← (Finset.mem_filter.mp ht2).2, e2]
        exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
      · rintro ⟨u, v, w⟩ _
        exact ⟨(u, v, w, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro t ht
        rw [(Finset.mem_filter.mp ht).2]
    rw [hBij]
    simp_rw [Fintype.sum_prod_type]
    calc
      ∑ u : Fin m, ∑ v : Fin m, ∑ w : Fin m, F u v w v
          ≤ ∑ u : Fin m, ∑ v : Fin m, ∑ w : Fin m, 4 * (a u w + a v w + a u v + a v v) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => hFle _ _ _ _
      _ = 4 * (∑ u : Fin m, ∑ v : Fin m, ∑ w : Fin m, a u w +
               ∑ u : Fin m, ∑ v : Fin m, ∑ w : Fin m, a v w +
               ∑ u : Fin m, ∑ v : Fin m, ∑ w : Fin m, a u v) := by
            simp_rw [haDiag, add_zero, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 12 * (m : ℝ) * Esum := by rw [hS_xz, hS_yz, hS_xy]; ring
  have hUnion : ∀ (A B : Finset (Fin m × Fin m × Fin m × Fin m)),
      ∑ t ∈ A ∪ B, F t.1 t.2.1 t.2.2.1 t.2.2.2 ≤
        ∑ t ∈ A, F t.1 t.2.1 t.2.2.1 t.2.2.2 + ∑ t ∈ B, F t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    intro A B
    have hEq := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun t => F t.1 t.2.1 t.2.2.1 t.2.2.2)
    have hInter : 0 ≤ ∑ t ∈ A ∩ B, F t.1 t.2.1 t.2.2.1 t.2.2.2 :=
      Finset.sum_nonneg fun t _ => hFnn t
    linarith
  calc
    ∑ t ∈ Finset.univ \ distinct4 m, F t.1 t.2.1 t.2.2.1 t.2.2.2
        ≤ ∑ t ∈ cov, F t.1 t.2.1 t.2.2.1 t.2.2.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubCov (fun t _ _ => hFnn t)
    _ ≤ 0 + 0 + 12 * (m : ℝ) * Esum + 12 * (m : ℝ) * Esum +
          12 * (m : ℝ) * Esum + 12 * (m : ℝ) * Esum := by
          have u1 := hUnion (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6
          have u2 := hUnion (S1 ∪ S2 ∪ S3 ∪ S4) S5
          have u3 := hUnion (S1 ∪ S2 ∪ S3) S4
          have u4 := hUnion (S1 ∪ S2) S3
          have u5 := hUnion S1 S2
          dsimp only [cov]
          linarith [u1, u2, u3, u4, u5, hZero1, hZero2, hC1, hC2, hC3, hC4]
    _ = 48 * (m : ℝ) * Esum := by ring

/-! ### Case 1 (Large Degree Variance) & Case 2 (Large 4-Tuple Sum) -/

private lemma case1_exists_half_diff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (hH_ge : 10 ^ 8 ≤ H.card)
    (hVar : (1 / 5120000 : ℝ) * (H.card : ℝ) ^ 3 ≤
      ∑ w ∈ H, ((degIn G H w : ℝ) - (2 * (subEdgeCard G H : ℝ) / (H.card : ℝ) ^ 2) * (H.card : ℝ)) ^ 2) :
    ∃ A_half B_half : Finset (Fin n),
      A_half ⊆ H ∧ B_half ⊆ H ∧ A_half.card = H.card / 2 ∧ B_half.card = H.card / 2 ∧
      (1 / 40000000 : ℝ) * (H.card : ℝ) ^ 2 ≤ (subEdgeCard G A_half : ℝ) - (subEdgeCard G B_half : ℝ) := by
  set m : ℝ := (H.card : ℝ)
  set q : ℝ := 2 * (subEdgeCard G H : ℝ) / m ^ 2
  have hm_pos : 0 < m := by
    have : 0 < H.card := by omega
    dsimp only [m]; exact_mod_cast this
  have hm_ge : (10 ^ 8 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hH_ge
  let d : Fin n → ℝ := fun w => (degIn G H w : ℝ) - q * m
  have hqm_le_m : q * m ≤ m := by
    have he : 2 * subEdgeCard G H ≤ H.card * H.card := by
      have hsum := sum_degIn_eq_two_mul_subEdgeCard G H
      calc
        2 * subEdgeCard G H = ∑ v ∈ H, degIn G H v := hsum.symm
        _ ≤ ∑ _v ∈ H, H.card := Finset.sum_le_sum fun v _ => degIn_le_card G H v
        _ = H.card * H.card := by rw [Finset.sum_const, smul_eq_mul]
    have heR : 2 * (subEdgeCard G H : ℝ) ≤ m ^ 2 := by
      have : ((2 * subEdgeCard G H : ℕ) : ℝ) ≤ ((H.card * H.card : ℕ) : ℝ) := by exact_mod_cast he
      push_cast at this
      simpa [m, sq] using this
    have hEq : q * m = 2 * (subEdgeCard G H : ℝ) / m := by
      simp only [q]; field_simp [ne_of_gt hm_pos]
    rw [hEq, div_le_iff₀ hm_pos]
    nlinarith only [heR]
  have hd_abs_le : ∀ w ∈ H, |d w| ≤ m := by
    intro w _
    have h0 : (0 : ℝ) ≤ (degIn G H w : ℝ) := by positivity
    have h1 : (degIn G H w : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast degIn_le_card G H w
    have hqm0 : 0 ≤ q * m := by positivity
    rw [abs_le]
    exact ⟨by simp only [d]; linarith, by simp only [d]; linarith⟩
  have hSumAbs : (1 / 5120000 : ℝ) * m ^ 2 ≤ ∑ w ∈ H, |d w| := by
    have h1 : ∑ w ∈ H, (d w) ^ 2 ≤ m * ∑ w ∈ H, |d w| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      rw [← sq_abs (d w), sq]
      exact mul_le_mul_of_nonneg_right (hd_abs_le w hw) (abs_nonneg _)
    have h2 : (1 / 5120000 : ℝ) * m ^ 3 ≤ m * ∑ w ∈ H, |d w| := hVar.trans h1
    nlinarith only [h2, hm_pos]
  have hSumD0 : ∑ w ∈ H, d w = 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hSumDeg : ∑ w ∈ H, (degIn G H w : ℝ) = 2 * (subEdgeCard G H : ℝ) := by
      exact_mod_cast sum_degIn_eq_two_mul_subEdgeCard G H
    rw [hSumDeg]
    simp only [m, q]
    field_simp [ne_of_gt hm_pos]
    ring
  let A := H.filter (fun w => 0 ≤ d w)
  let B := H.filter (fun w => ¬ 0 ≤ d w)
  have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hAB_union : A ∪ B = H := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases h : 0 ≤ d x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hSumA : ∑ w ∈ A, d w = (1 / 2 : ℝ) * ∑ w ∈ H, |d w| := by
    have hS0 : ∑ w ∈ A, d w + ∑ w ∈ B, d w = 0 := by
      rw [← Finset.sum_union hAB_disj, hAB_union, hSumD0]
    have hSAbs : ∑ w ∈ H, |d w| = ∑ w ∈ A, d w - ∑ w ∈ B, d w := by
      rw [← hAB_union, Finset.sum_union hAB_disj]
      have h1 : ∑ w ∈ A, |d w| = ∑ w ∈ A, d w :=
        Finset.sum_congr rfl fun w hw => abs_of_nonneg (Finset.mem_filter.mp hw).2
      have h2 : ∑ w ∈ B, |d w| = -∑ w ∈ B, d w := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun w hw => abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hw).2)
      rw [h1, h2]; ring
    linarith
  have hSumA_ge : (1 / 10240000 : ℝ) * m ^ 2 ≤ ∑ w ∈ A, d w := by linarith
  have hA_nn : 0 ≤ ∑ w ∈ A, d w := by nlinarith only [hSumA_ge, sq_nonneg m]
  set h : ℕ := H.card / 2
  have hh_le : h ≤ H.card := Nat.div_le_self _ _
  have hExistsHalf : ∃ A_half ∈ H.powersetCard h, (1 / 30000000 : ℝ) * m ^ 2 ≤ ∑ w ∈ A_half, d w := by
    by_cases hAh : A.card ≤ h
    · have hRem : h - A.card ≤ B.card := by
        have hCardSum : A.card + B.card = H.card := by
          rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
        omega
      rcases exists_powersetCard_sum_ge B (h - A.card) hRem d with ⟨C, hC, hCge⟩
      rcases Finset.mem_powersetCard.mp hC with ⟨hCB, hCcard⟩
      have hDisjAC : Disjoint A C := Finset.disjoint_of_subset_right hCB hAB_disj
      refine ⟨A ∪ C, Finset.mem_powersetCard.mpr ⟨Finset.union_subset (Finset.filter_subset _ _)
        (hCB.trans (Finset.filter_subset _ _)), by rw [Finset.card_union_of_disjoint hDisjAC, hCcard]; omega⟩, ?_⟩
      rw [Finset.sum_union hDisjAC]
      have hSumB : ∑ w ∈ B, d w = -∑ w ∈ A, d w := by
        have : ∑ w ∈ A, d w + ∑ w ∈ B, d w = 0 := by
          rw [← Finset.sum_union hAB_disj, hAB_union, hSumD0]
        linarith
      rw [hSumB] at hCge
      have hBcard_pos : (0 : ℝ) < (B.card : ℝ) := by
        have hCardSum : A.card + B.card = H.card := by
          rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
        have : 0 < B.card := by omega
        exact_mod_cast this
      have hSumC_ge : -((h - A.card : ℕ) : ℝ) / (B.card : ℝ) * ∑ w ∈ A, d w ≤ ∑ w ∈ C, d w := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hBcard_pos]
        linarith
      have hCardSum : (A.card : ℝ) + (B.card : ℝ) = m := by
        have : A.card + B.card = H.card := by
          rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
        dsimp only [m]; exact_mod_cast this
      have hB_le_m : (B.card : ℝ) ≤ m := by
        have : B.card ≤ H.card := Finset.card_le_card (Finset.filter_subset _ _)
        dsimp only [m]; exact_mod_cast this
      have hFrac : (1 / 2 : ℝ) ≤ 1 - ((h - A.card : ℕ) : ℝ) / (B.card : ℝ) := by
        have hSubCast : ((h - A.card : ℕ) : ℝ) = (h : ℝ) - (A.card : ℝ) := Nat.cast_sub hAh
        rw [hSubCast, one_sub_div (ne_of_gt hBcard_pos), le_div_iff₀ hBcard_pos]
        have h2h : 2 * (h : ℝ) ≤ m := by
          have : 2 * h ≤ H.card := Nat.mul_div_le H.card 2
          dsimp only [m]; exact_mod_cast this
        linarith
      calc
        (1 / 30000000 : ℝ) * m ^ 2 ≤ (1 / 2 : ℝ) * ∑ w ∈ A, d w := by nlinarith only [hSumA_ge, sq_nonneg m]
        _ ≤ (1 - ((h - A.card : ℕ) : ℝ) / (B.card : ℝ)) * ∑ w ∈ A, d w := by gcongr
        _ = ∑ w ∈ A, d w + (-((h - A.card : ℕ) : ℝ) / (B.card : ℝ) * ∑ w ∈ A, d w) := by ring
        _ ≤ ∑ w ∈ A, d w + ∑ w ∈ C, d w := by linarith
    · push Not at hAh
      rcases exists_powersetCard_sum_ge A h (le_of_lt hAh) d with ⟨T, hT, hTge⟩
      rcases Finset.mem_powersetCard.mp hT with ⟨hTA, hTcard⟩
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨hTA.trans (Finset.filter_subset _ _), hTcard⟩, ?_⟩
      have hA_le_m : (A.card : ℝ) ≤ m := by
        have : A.card ≤ H.card := Finset.card_le_card (Finset.filter_subset _ _)
        dsimp only [m]; exact_mod_cast this
      have hh_ge : (2 / 5 : ℝ) * m ≤ (h : ℝ) := by
        have : 2 * H.card ≤ 5 * h := by omega
        have : 2 * m ≤ 5 * (h : ℝ) := by dsimp only [m]; exact_mod_cast this
        linarith
      have hA_pos : (0 : ℝ) < (A.card : ℝ) := by
        have : 0 < A.card := by omega
        exact_mod_cast this
      have hMul1 : (2 / 5 : ℝ) * m * ∑ w ∈ A, d w ≤ (h : ℝ) * ∑ w ∈ A, d w := by gcongr
      have hMul2 : (A.card : ℝ) * ∑ w ∈ T, d w ≤ m * ∑ w ∈ T, d w := by
        have hTnn : 0 ≤ ∑ w ∈ T, d w := by
          have : 0 ≤ (A.card : ℝ) * ∑ w ∈ T, d w := (mul_nonneg (by positivity) hA_nn).trans hTge
          exact nonneg_of_mul_nonneg_right this hA_pos
        exact mul_le_mul_of_nonneg_right hA_le_m hTnn
      nlinarith only [hSumA_ge, hMul1, hTge, hMul2, hm_pos]
  rcases hExistsHalf with ⟨A_half, hAh_mem, hAh_sum⟩
  rcases Finset.mem_powersetCard.mp hAh_mem with ⟨hAh_sub, hAh_card⟩
  let B_rest := H \ A_half
  have hABr_disj : Disjoint A_half B_rest := Finset.disjoint_sdiff
  have hABr_union : A_half ∪ B_rest = H := Finset.union_sdiff_of_subset hAh_sub
  have hBr_card : h ≤ B_rest.card := by
    have : A_half.card + B_rest.card = H.card := by
      rw [← Finset.card_union_of_disjoint hABr_disj, hABr_union]
    omega
  rcases Finset.exists_subset_card_eq hBr_card with ⟨B_half, hBh_sub, hBh_card⟩
  refine ⟨A_half, B_half, hAh_sub, hBh_sub.trans Finset.sdiff_subset, hAh_card, hBh_card, ?_⟩
  have hDegA : ∑ a ∈ A_half, degIn G H a = 2 * subEdgeCard G A_half + ∑ a ∈ A_half, degIn G B_rest a := by
    have hSplit : ∀ a ∈ A_half, degIn G H a = degIn G A_half a + degIn G B_rest a := fun a _ => by
      rw [← hABr_union]
      simp only [degIn, Finset.filter_union]
      exact Finset.card_union_of_disjoint
        (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hABr_disj))
    rw [Finset.sum_congr rfl hSplit, Finset.sum_add_distrib, sum_degIn_eq_two_mul_subEdgeCard]
  have hDegB : ∑ b ∈ B_rest, degIn G H b = 2 * subEdgeCard G B_rest + ∑ b ∈ B_rest, degIn G A_half b := by
    have hSplit : ∀ b ∈ B_rest, degIn G H b = degIn G B_rest b + degIn G A_half b := fun b _ => by
      rw [← hABr_union, Finset.union_comm]
      simp only [degIn, Finset.filter_union]
      exact Finset.card_union_of_disjoint
        (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hABr_disj.symm))
    rw [Finset.sum_congr rfl hSplit, Finset.sum_add_distrib, sum_degIn_eq_two_mul_subEdgeCard]
  have hCross : ∑ a ∈ A_half, degIn G B_rest a = ∑ b ∈ B_rest, degIn G A_half b := by
    have h1 : ∀ a, degIn G B_rest a = ∑ b ∈ B_rest, if G.Adj a b then 1 else 0 := fun a => by
      simp [degIn]
    have h2 : ∀ b, degIn G A_half b = ∑ a ∈ A_half, if G.Adj b a then 1 else 0 := fun b => by
      simp [degIn]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
      simp [G.adj_comm]
  have hDiffR : 2 * ((subEdgeCard G A_half : ℝ) - (subEdgeCard G B_rest : ℝ)) =
      (∑ a ∈ A_half, (degIn G H a : ℝ)) - ∑ b ∈ B_rest, (degIn G H b : ℝ) := by
    have hA_R : ∑ a ∈ A_half, (degIn G H a : ℝ) =
        2 * (subEdgeCard G A_half : ℝ) + ∑ a ∈ A_half, (degIn G B_rest a : ℝ) := by
      exact_mod_cast hDegA
    have hB_R : ∑ b ∈ B_rest, (degIn G H b : ℝ) =
        2 * (subEdgeCard G B_rest : ℝ) + ∑ b ∈ B_rest, (degIn G A_half b : ℝ) := by
      exact_mod_cast hDegB
    have hC_R : ∑ a ∈ A_half, (degIn G B_rest a : ℝ) = ∑ b ∈ B_rest, (degIn G A_half b : ℝ) := by
      exact_mod_cast hCross
    linarith
  have hSumD_rest : ∑ b ∈ B_rest, d b = -∑ a ∈ A_half, d a := by
    have : ∑ a ∈ A_half, d a + ∑ b ∈ B_rest, d b = 0 := by
      rw [← Finset.sum_union hABr_disj, hABr_union, hSumD0]
    linarith
  have hDiffD : (∑ a ∈ A_half, (degIn G H a : ℝ)) - ∑ b ∈ B_rest, (degIn G H b : ℝ) ≥
      2 * ∑ a ∈ A_half, d a - m := by
    have hA_d : ∑ a ∈ A_half, d a = (∑ a ∈ A_half, (degIn G H a : ℝ)) - (A_half.card : ℝ) * (q * m) := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hB_d : ∑ b ∈ B_rest, d b = (∑ b ∈ B_rest, (degIn G H b : ℝ)) - (B_rest.card : ℝ) * (q * m) := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hCardDiff : (B_rest.card : ℝ) - (A_half.card : ℝ) ≤ 1 := by
      have : A_half.card + B_rest.card = H.card := by
        rw [← Finset.card_union_of_disjoint hABr_disj, hABr_union]
      have hNat : B_rest.card ≤ A_half.card + 1 := by omega
      have : (B_rest.card : ℝ) ≤ (A_half.card : ℝ) + 1 := by exact_mod_cast hNat
      linarith
    have hqm_nn : 0 ≤ q * m := by positivity
    have hCardDiff_nn : 0 ≤ (B_rest.card : ℝ) - (A_half.card : ℝ) := by
      have : A_half.card ≤ B_rest.card := by omega
      have : (A_half.card : ℝ) ≤ (B_rest.card : ℝ) := by exact_mod_cast this
      linarith
    nlinarith only [hA_d, hB_d, hSumD_rest, hCardDiff, hCardDiff_nn, hqm_le_m, hqm_nn]
  have hMono : (subEdgeCard G B_half : ℝ) ≤ (subEdgeCard G B_rest : ℝ) := by
    exact_mod_cast subEdgeCard_mono G hBh_sub
  nlinarith only [hDiffR, hDiffD, hAh_sum, hMono, hm_ge]

private lemma case1_large_variance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (hH_ge : 10 ^ 8 ≤ H.card)
    (hVar : (1 / 5120000 : ℝ) * (H.card : ℝ) ^ 3 ≤
      ∑ w ∈ H, ((degIn G H w : ℝ) - (2 * (subEdgeCard G H : ℝ) / (H.card : ℝ) ^ 2) * (H.card : ℝ)) ^ 2) :
    HasManyDistinctInducedSubgraphs G ((1 / 10 ^ 12 : ℝ) * (H.card : ℝ) ^ (3 / 2 : ℝ)) := by
  set m : ℝ := (H.card : ℝ)
  set h : ℕ := H.card / 2
  have hm_pos : 0 < m := by
    have : 0 < H.card := by omega
    dsimp only [m]; exact_mod_cast this
  have hm_ge : (10 ^ 8 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hH_ge
  rcases case1_exists_half_diff G H hH_ge hVar with
    ⟨A_half, B_half, hAh_sub, hBh_sub, hAh_card, hBh_card, hEdgeDiff⟩
  let Kset := Finset.Icc (H.card / 4) h
  refine hasMany_of_sum_edgeCard_counts G H Kset ((1 / 10 ^ 12 : ℝ) * m ^ (3 / 2 : ℝ)) ?_
  have hEachK : ∀ k ∈ Kset,
      (1 / 200000000 : ℝ) * m ≤ (((H.powersetCard k).image (subEdgeCard G)).card : ℝ) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
    have hk2 : 2 ≤ k := by omega
    rcases exists_powersetCard_subEdgeCard_ge G A_half k hk2 (hAh_card.symm ▸ hk_hi) with
      ⟨S₂, hS₂, hS₂ge⟩
    rcases exists_powersetCard_subEdgeCard_le G B_half k hk2 (hBh_card.symm ▸ hk_hi) with
      ⟨S₁, hS₁, hS₁le⟩
    have hS₂H : S₂ ∈ H.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hS₂).1.trans hAh_sub,
        (Finset.mem_powersetCard.mp hS₂).2⟩
    have hS₁H : S₁ ∈ H.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hS₁).1.trans hBh_sub,
        (Finset.mem_powersetCard.mp hS₁).2⟩
    have hStep := edge_image_card_ge_of_diff G (H := H) (k := k) (D := H.card) (by omega)
      (fun v _ => degIn_le_card G H v) hS₁H hS₂H
    have hDiffK : (1 / 200000000 : ℝ) * m ^ 2 ≤ ((subEdgeCard G S₂ - subEdgeCard G S₁ : ℕ) : ℝ) := by
      rw [hAh_card] at hS₂ge
      rw [hBh_card] at hS₁le
      have hS₂R : ((k * (k - 1) : ℕ) : ℝ) * (subEdgeCard G A_half : ℝ) ≤
          ((h * (h - 1) : ℕ) : ℝ) * (subEdgeCard G S₂ : ℝ) := by exact_mod_cast hS₂ge
      have hS₁R : ((h * (h - 1) : ℕ) : ℝ) * (subEdgeCard G S₁ : ℝ) ≤
          ((k * (k - 1) : ℕ) : ℝ) * (subEdgeCard G B_half : ℝ) := by exact_mod_cast hS₁le
      have hDiffReal : ((k * (k - 1) : ℕ) : ℝ) * ((subEdgeCard G A_half : ℝ) - (subEdgeCard G B_half : ℝ)) ≤
          ((h * (h - 1) : ℕ) : ℝ) * ((subEdgeCard G S₂ : ℝ) - (subEdgeCard G S₁ : ℝ)) := by linarith
      have hhhPos : (0 : ℝ) < ((h * (h - 1) : ℕ) : ℝ) := by
        have : 0 < h * (h - 1) := Nat.mul_pos (by omega) (by omega)
        exact_mod_cast this
      have hRatio : (1 / 5 : ℝ) * ((h * (h - 1) : ℕ) : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) := by
        have hNat : h * (h - 1) ≤ 5 * (k * (k - 1)) := by
          have h1 : h ≤ 2 * k + 2 := by omega
          have hk100 : 100 ≤ k := by omega
          zify [show 1 ≤ h by omega, show 1 ≤ k by omega] at h1 hk100 ⊢
          nlinarith only [h1, hk100]
        have : ((h * (h - 1) : ℕ) : ℝ) ≤ 5 * ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hNat
        linarith
      have hSubPos : 0 ≤ (subEdgeCard G A_half : ℝ) - (subEdgeCard G B_half : ℝ) := by
        nlinarith only [hEdgeDiff, sq_nonneg m]
      have hSubGe : (1 / 200000000 : ℝ) * m ^ 2 ≤ (subEdgeCard G S₂ : ℝ) - (subEdgeCard G S₁ : ℝ) := by
        nlinarith only [hDiffReal, hRatio, hEdgeDiff, hSubPos, hhhPos]
      have hLeNat : subEdgeCard G S₁ ≤ subEdgeCard G S₂ := by
        have : (subEdgeCard G S₁ : ℝ) ≤ (subEdgeCard G S₂ : ℝ) := by nlinarith only [hSubGe, sq_nonneg m]
        exact_mod_cast this
      rw [Nat.cast_sub hLeNat]
      exact hSubGe
    have hDiv : (1 / 200000000 : ℝ) * m ≤ ((subEdgeCard G S₂ - subEdgeCard G S₁ : ℕ) : ℝ) / m := by
      rw [le_div_iff₀ hm_pos]; nlinarith only [hDiffK]
    exact hDiv.trans hStep
  have hKcard : (1 / 5 : ℝ) * m ≤ (Kset.card : ℝ) := by
    have hNat : H.card ≤ 5 * Kset.card := by
      simp only [Kset, Nat.card_Icc]
      omega
    have : m ≤ 5 * (Kset.card : ℝ) := by dsimp only [m]; exact_mod_cast hNat
    linarith
  have hSumGe : (1 / 1000000000 : ℝ) * m ^ 2 ≤
      ∑ k ∈ Kset, (((H.powersetCard k).image (subEdgeCard G)).card : ℝ) := by
    calc
      (1 / 1000000000 : ℝ) * m ^ 2 = (1 / 5 : ℝ) * m * ((1 / 200000000 : ℝ) * m) := by ring
      _ ≤ (Kset.card : ℝ) * ((1 / 200000000 : ℝ) * m) := by gcongr
      _ = ∑ _k ∈ Kset, ((1 / 200000000 : ℝ) * m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Kset, (((H.powersetCard k).image (subEdgeCard G)).card : ℝ) :=
            Finset.sum_le_sum hEachK
  have hm32_le : m ^ (3 / 2 : ℝ) ≤ m ^ 2 := by
    have h1 : (1 : ℝ) ≤ m := by linarith
    calc
      m ^ (3 / 2 : ℝ) ≤ m ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = m ^ 2 := Real.rpow_two m
  nlinarith only [hSumGe, hm32_le, sq_nonneg m]

private lemma case2_exists_good_perm_signs {n mNat ℓ r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (Δ : ℕ) (hΔ_pos : 0 < Δ) (hDegLeΔ : ∀ v ∈ H, degIn G H v ≤ Δ)
    (hm4 : 4 ≤ mNat) (h2lr : 2 * ℓ + 2 * r ≤ mNat)
    (φ : Fin mNat → Fin n) (hφ_mem : ∀ x, φ x ∈ H)
    (hSumTransfer : ∀ f : Fin n → ℝ, ∑ x : Fin mNat, f (φ x) = ∑ v ∈ H, f v)
    (q : ℝ) (hq_pos : 0 < q)
    (hDistinctS4 : (3 / 5 : ℝ) * (mNat : ℝ) ^ 4 * q ≤
      ∑ t ∈ distinct4 mNat,
        (adjInd G (φ t.1) (φ t.2.2.1) - adjInd G (φ t.2.1) (φ t.2.2.1) -
         adjInd G (φ t.1) (φ t.2.2.2) + adjInd G (φ t.2.1) (φ t.2.2.2)) ^ 2) :
    ∃ (σ : Equiv.Perm (Fin mNat)) (ε : Fin ℓ → Bool),
      (3 / 5 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / Real.sqrt (24 * (Δ : ℝ)) ≤
      ∑ b : Fin r, |∑ x : Fin ℓ, radSign ε x *
        (adjInd G (φ (σ ⟨2 * x.1, by omega⟩)) (φ (σ ⟨2 * ℓ + 2 * b.1, by omega⟩)) -
         adjInd G (φ (σ ⟨2 * x.1 + 1, by omega⟩)) (φ (σ ⟨2 * ℓ + 2 * b.1, by omega⟩)) -
         adjInd G (φ (σ ⟨2 * x.1, by omega⟩)) (φ (σ ⟨2 * ℓ + 2 * b.1 + 1, by omega⟩)) +
         adjInd G (φ (σ ⟨2 * x.1 + 1, by omega⟩)) (φ (σ ⟨2 * ℓ + 2 * b.1 + 1, by omega⟩)))| := by
  set m : ℝ := (mNat : ℝ)
  let a : Fin mNat → Fin mNat → ℝ := fun x y => adjInd G (φ x) (φ y)
  let F : Fin mNat → Fin mNat → Fin mNat → Fin mNat → ℝ :=
    fun u v w z => (a u w - a v w - a u z + a v z) ^ 2
  let idxU : Fin ℓ → Fin mNat := fun x => ⟨2 * x.1, by omega⟩
  let idxV : Fin ℓ → Fin mNat := fun x => ⟨2 * x.1 + 1, by omega⟩
  let idxW : Fin r → Fin mNat := fun b => ⟨2 * ℓ + 2 * b.1, by omega⟩
  let idxZ : Fin r → Fin mNat := fun b => ⟨2 * ℓ + 2 * b.1 + 1, by omega⟩
  have hPermK : ∀ (σ : Equiv.Perm (Fin mNat)) (b : Fin r),
      ∑ x : Fin ℓ, F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) ≤ 8 * (Δ : ℝ) := by
    intro σ b
    have hTermLe : ∀ x : Fin ℓ,
        F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) ≤
        4 * (a (σ (idxU x)) (σ (idxW b)) + a (σ (idxV x)) (σ (idxW b)) +
             a (σ (idxU x)) (σ (idxZ b)) + a (σ (idxV x)) (σ (idxZ b))) := fun x => by
      simp only [F]
      have ha01 : ∀ p q', a p q' = 0 ∨ a p q' = 1 := fun p q' => by
        simp only [a, adjInd]; split_ifs <;> simp
      rcases ha01 _ _ with h1 | h1 <;> rcases ha01 _ _ with h2 | h2 <;>
        rcases ha01 _ _ with h3 | h3 <;> rcases ha01 _ _ with h4 | h4 <;>
        rw [h1, h2, h3, h4] <;> norm_num
    have hPairSumLe : ∀ y : Fin mNat,
        ∑ x : Fin ℓ, (a (σ (idxU x)) y + a (σ (idxV x)) y) ≤ (Δ : ℝ) := by
      intro y
      let S1 : Finset (Fin mNat) := Finset.univ.image (fun x : Fin ℓ => σ (idxU x))
      let S2 : Finset (Fin mNat) := Finset.univ.image (fun x : Fin ℓ => σ (idxV x))
      have hInj1 : Function.Injective (fun x : Fin ℓ => σ (idxU x)) := by
        intro x1 x2 hEq
        have := σ.injective hEq
        have hVal := congrArg Fin.val this
        exact Fin.ext (by simp [idxU] at hVal; omega)
      have hInj2 : Function.Injective (fun x : Fin ℓ => σ (idxV x)) := by
        intro x1 x2 hEq
        have := σ.injective hEq
        have hVal := congrArg Fin.val this
        exact Fin.ext (by simp [idxV] at hVal; omega)
      have hDisj12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨x1, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨x2, _, hEq⟩
        have hVal := congrArg Fin.val (σ.injective hEq)
        simp only [idxU, idxV] at hVal
        omega
      calc
        ∑ x : Fin ℓ, (a (σ (idxU x)) y + a (σ (idxV x)) y)
            = ∑ z ∈ S1, a z y + ∑ z ∈ S2, a z y := by
              rw [Finset.sum_add_distrib, Finset.sum_image (fun _ _ _ _ h => hInj1 h),
                Finset.sum_image (fun _ _ _ _ h => hInj2 h)]
        _ = ∑ z ∈ S1 ∪ S2, a z y := (Finset.sum_union hDisj12).symm
        _ ≤ ∑ z : Fin mNat, a z y :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => by simp only [a, adjInd]; split_ifs <;> norm_num)
        _ = (degIn G H (φ y) : ℝ) := by
              simp only [a]
              rw [hSumTransfer (fun u => adjInd G u (φ y)), sum_adjInd_left_eq_degIn]
        _ ≤ (Δ : ℝ) := by exact_mod_cast hDegLeΔ (φ y) (hφ_mem y)
    calc
      ∑ x : Fin ℓ, F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b))
          ≤ ∑ x : Fin ℓ, 4 * (a (σ (idxU x)) (σ (idxW b)) + a (σ (idxV x)) (σ (idxW b)) +
              a (σ (idxU x)) (σ (idxZ b)) + a (σ (idxV x)) (σ (idxZ b))) :=
            Finset.sum_le_sum fun x _ => hTermLe x
      _ = 4 * (∑ x : Fin ℓ, (a (σ (idxU x)) (σ (idxW b)) + a (σ (idxV x)) (σ (idxW b))) +
               ∑ x : Fin ℓ, (a (σ (idxU x)) (σ (idxZ b)) + a (σ (idxV x)) (σ (idxZ b)))) := by
            rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 4 * ((Δ : ℝ) + (Δ : ℝ)) := by
            gcongr
            · exact hPairSumLe (σ (idxW b))
            · exact hPairSumLe (σ (idxZ b))
      _ = 8 * (Δ : ℝ) := by ring
  -- Define the signed coefficient c σ b x and sum over (σ, ε)
  let c : Equiv.Perm (Fin mNat) → Fin r → Fin ℓ → ℝ := fun σ b x =>
    a (σ (idxU x)) (σ (idxW b)) - a (σ (idxV x)) (σ (idxW b)) -
    a (σ (idxU x)) (σ (idxZ b)) + a (σ (idxV x)) (σ (idxZ b))
  have hAvgSum :
      (Fintype.card (Equiv.Perm (Fin mNat)) : ℝ) * (2 : ℝ) ^ ℓ *
        ((3 / 5 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / Real.sqrt (24 * (Δ : ℝ))) ≤
      ∑ σ : Equiv.Perm (Fin mNat), ∑ ε : Fin ℓ → Bool,
        ∑ b : Fin r, |∑ x : Fin ℓ, radSign ε x * c σ b x| := by
    have hStep1 : ∀ σ : Equiv.Perm (Fin mNat),
        (2 : ℝ) ^ ℓ / Real.sqrt (24 * (Δ : ℝ)) *
          ∑ b : Fin r, ∑ x : Fin ℓ, F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) ≤
        ∑ ε : Fin ℓ → Bool, ∑ b : Fin r, |∑ x : Fin ℓ, radSign ε x * c σ b x| := by
      intro σ
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have hKh := rademacher_khintchine (c σ b)
      have hKeq : ∑ x : Fin ℓ, (c σ b x) ^ 2 =
          ∑ x : Fin ℓ, F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) := rfl
      rw [hKeq] at hKh
      set Kb : ℝ := ∑ x : Fin ℓ, F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b))
      have hKb_nn : 0 ≤ Kb := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hKb_le : Kb ≤ 8 * (Δ : ℝ) := hPermK σ b
      have hSqrtGe : Kb / Real.sqrt (8 * (Δ : ℝ)) ≤ Real.sqrt Kb := by
        have hpos : 0 < Real.sqrt (8 * (Δ : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        rw [div_le_iff₀ hpos]
        have h1 : Real.sqrt Kb * Real.sqrt Kb ≤ Real.sqrt Kb * Real.sqrt (8 * (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hKb_le) (Real.sqrt_nonneg _)
        rwa [Real.mul_self_sqrt hKb_nn] at h1
      have hSqrt24 : Real.sqrt (24 * (Δ : ℝ)) = Real.sqrt 3 * Real.sqrt (8 * (Δ : ℝ)) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1; ring
      have hPos24 : 0 < Real.sqrt (24 * (Δ : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hPos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_mul_eq_mul_div, div_le_iff₀ hPos24, hSqrt24]
      have hMul : (2 : ℝ) ^ ℓ * Kb ≤ (2 : ℝ) ^ ℓ * (Real.sqrt Kb * Real.sqrt (8 * (Δ : ℝ))) := by
        have hpos8 : 0 < Real.sqrt (8 * (Δ : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        have := (div_le_iff₀ hpos8).mp hSqrtGe
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ℓ]
      have hPos8 : 0 ≤ Real.sqrt (8 * (Δ : ℝ)) := Real.sqrt_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hKh hPos8]
    have hSumPerm :
        (Fintype.card (Equiv.Perm (Fin mNat)) : ℝ) * ((3 / 5 : ℝ) * q * (ℓ : ℝ) * (r : ℝ)) ≤
        ∑ σ : Equiv.Perm (Fin mNat), ∑ b : Fin r, ∑ x : Fin ℓ,
          F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) := by
      have hSwap : ∑ σ : Equiv.Perm (Fin mNat), ∑ b : Fin r, ∑ x : Fin ℓ,
          F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) =
          ∑ b : Fin r, ∑ x : Fin ℓ, ∑ σ : Equiv.Perm (Fin mNat),
            F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hSwap]
      have hDistCardLe : ((distinct4 mNat).card : ℝ) ≤ m ^ 4 := by
        have hNat : (distinct4 mNat).card ≤ mNat ^ 4 := by
          calc
            (distinct4 mNat).card ≤ (Finset.univ : Finset (Fin mNat × Fin mNat × Fin mNat × Fin mNat)).card :=
              Finset.card_le_card (Finset.subset_univ _)
            _ = mNat ^ 4 := by simp [pow_succ]; ring
        dsimp only [m]
        exact_mod_cast hNat
      have hDistPos : (0 : ℝ) < ((distinct4 mNat).card : ℝ) := by
        have hMem : ((⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩) :
            Fin mNat × Fin mNat × Fin mNat × Fin mNat) ∈ distinct4 mNat := by
          simp [distinct4]
        have : 0 < (distinct4 mNat).card := Finset.card_pos.mpr ⟨_, hMem⟩
        exact_mod_cast this
      have hEachBX : ∀ (b : Fin r) (x : Fin ℓ),
          (Fintype.card (Equiv.Perm (Fin mNat)) : ℝ) * ((3 / 5 : ℝ) * q) ≤
          ∑ σ : Equiv.Perm (Fin mNat), F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) := by
        intro b x
        have hAvg := perm_four_tuple_avg F
          (i1 := idxU x) (i2 := idxV x) (i3 := idxW b) (i4 := idxZ b)
          (by intro h; have := congrArg Fin.val h; dsimp only [idxU, idxV] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [idxU, idxW] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [idxU, idxZ] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [idxV, idxW] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [idxV, idxZ] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp only [idxW, idxZ] at this; omega)
        have hCardPos : (0 : ℝ) ≤ (Fintype.card (Equiv.Perm (Fin mNat)) : ℝ) := by positivity
        have h1 : (Fintype.card (Equiv.Perm (Fin mNat)) : ℝ) * ((3 / 5 : ℝ) * m ^ 4 * q) ≤
            ((distinct4 mNat).card : ℝ) * ∑ σ : Equiv.Perm (Fin mNat),
              F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) := by
          rw [hAvg]
          exact mul_le_mul_of_nonneg_left hDistinctS4 hCardPos
        have h2 : ((distinct4 mNat).card : ℝ) * ((Fintype.card (Equiv.Perm (Fin mNat)) : ℝ) * ((3 / 5 : ℝ) * q)) ≤
            ((distinct4 mNat).card : ℝ) * ∑ σ : Equiv.Perm (Fin mNat),
              F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) := by
          have h3 : ((distinct4 mNat).card : ℝ) * ((Fintype.card (Equiv.Perm (Fin mNat)) : ℝ) * ((3 / 5 : ℝ) * q)) ≤
              m ^ 4 * ((Fintype.card (Equiv.Perm (Fin mNat)) : ℝ) * ((3 / 5 : ℝ) * q)) := by
            gcongr
          linarith
        exact le_of_mul_le_mul_left h2 hDistPos
      calc
        (Fintype.card (Equiv.Perm (Fin mNat)) : ℝ) * ((3 / 5 : ℝ) * q * (ℓ : ℝ) * (r : ℝ))
            = ∑ _b : Fin r, ∑ _x : Fin ℓ,
                (Fintype.card (Equiv.Perm (Fin mNat)) : ℝ) * ((3 / 5 : ℝ) * q) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
        _ ≤ ∑ b : Fin r, ∑ x : Fin ℓ, ∑ σ : Equiv.Perm (Fin mNat),
              F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) :=
              Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ => hEachBX b x
    calc
      (Fintype.card (Equiv.Perm (Fin mNat)) : ℝ) * (2 : ℝ) ^ ℓ *
          ((3 / 5 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / Real.sqrt (24 * (Δ : ℝ)))
          = (2 : ℝ) ^ ℓ / Real.sqrt (24 * (Δ : ℝ)) *
              ((Fintype.card (Equiv.Perm (Fin mNat)) : ℝ) * ((3 / 5 : ℝ) * q * (ℓ : ℝ) * (r : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ ℓ / Real.sqrt (24 * (Δ : ℝ)) *
            ∑ σ : Equiv.Perm (Fin mNat), ∑ b : Fin r, ∑ x : Fin ℓ,
              F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) := by gcongr
      _ = ∑ σ : Equiv.Perm (Fin mNat), (2 : ℝ) ^ ℓ / Real.sqrt (24 * (Δ : ℝ)) *
            ∑ b : Fin r, ∑ x : Fin ℓ, F (σ (idxU x)) (σ (idxV x)) (σ (idxW b)) (σ (idxZ b)) :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ σ : Equiv.Perm (Fin mNat), ∑ ε : Fin ℓ → Bool,
            ∑ b : Fin r, |∑ x : Fin ℓ, radSign ε x * c σ b x| :=
            Finset.sum_le_sum fun σ _ => hStep1 σ
  -- Pigeonhole: extract (σ, ε) achieving at least the average
  have hExistsSE : ∃ (σ : Equiv.Perm (Fin mNat)) (ε : Fin ℓ → Bool),
      (3 / 5 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / Real.sqrt (24 * (Δ : ℝ)) ≤
      ∑ b : Fin r, |∑ x : Fin ℓ, radSign ε x * c σ b x| := by
    have hConst : ∑ _p ∈ (Finset.univ : Finset (Equiv.Perm (Fin mNat) × (Fin ℓ → Bool))),
        ((3 / 5 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / Real.sqrt (24 * (Δ : ℝ))) ≤
        ∑ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin mNat) × (Fin ℓ → Bool))),
          ∑ b : Fin r, |∑ x : Fin ℓ, radSign p.2 x * c p.1 b x| := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_pi, nsmul_eq_mul,
        Fintype.sum_prod_type]
      simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      exact hAvgSum
    have hNonempty : (Finset.univ : Finset (Equiv.Perm (Fin mNat) × (Fin ℓ → Bool))).Nonempty :=
      ⟨(1, fun _ => false), Finset.mem_univ _⟩
    rcases Finset.exists_le_of_sum_le hNonempty hConst with ⟨⟨σ, ε⟩, _, hLe⟩
    exact ⟨σ, ε, hLe⟩
  exact hExistsSE

private lemma case2_each_r {n mNat ℓ r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (Δ : ℕ) (hΔ_pos : 0 < Δ) (hDegLeΔ : ∀ v ∈ H, degIn G H v ≤ Δ)
    (hm4 : 4 ≤ mNat) (h2lr : 2 * ℓ + 2 * r ≤ mNat)
    (φ : Fin mNat → Fin n) (hφ_mem : ∀ x, φ x ∈ H) (hφ_inj : Function.Injective φ)
    (hSumTransfer : ∀ f : Fin n → ℝ, ∑ x : Fin mNat, f (φ x) = ∑ v ∈ H, f v)
    (q : ℝ) (hq_pos : 0 < q)
    (hDistinctS4 : (3 / 5 : ℝ) * (mNat : ℝ) ^ 4 * q ≤
      ∑ t ∈ distinct4 mNat,
        (adjInd G (φ t.1) (φ t.2.2.1) - adjInd G (φ t.2.1) (φ t.2.2.1) -
         adjInd G (φ t.1) (φ t.2.2.2) + adjInd G (φ t.2.1) (φ t.2.2.2)) ^ 2) :
    (3 / 10 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / ((Δ : ℝ) * Real.sqrt (24 * (Δ : ℝ))) ≤
      (((H.powersetCard (ℓ + r)).image (subEdgeCard G)).card : ℝ) := by
  let a : Fin mNat → Fin mNat → ℝ := fun x y => adjInd G (φ x) (φ y)
  let idxU : Fin ℓ → Fin mNat := fun x => ⟨2 * x.1, by omega⟩
  let idxV : Fin ℓ → Fin mNat := fun x => ⟨2 * x.1 + 1, by omega⟩
  let idxW : Fin r → Fin mNat := fun b => ⟨2 * ℓ + 2 * b.1, by omega⟩
  let idxZ : Fin r → Fin mNat := fun b => ⟨2 * ℓ + 2 * b.1 + 1, by omega⟩
  let c : Equiv.Perm (Fin mNat) → Fin r → Fin ℓ → ℝ := fun σ b x =>
    a (σ (idxU x)) (σ (idxW b)) - a (σ (idxV x)) (σ (idxW b)) -
    a (σ (idxU x)) (σ (idxZ b)) + a (σ (idxV x)) (σ (idxZ b))
  rcases case2_exists_good_perm_signs G H Δ hΔ_pos hDegLeΔ hm4 h2lr φ hφ_mem hSumTransfer q hq_pos hDistinctS4
    with ⟨σ, ε, hGood⟩
  -- Build the 4 subsets of H of exact cardinality ℓ + r
  let pickU : Fin ℓ → Fin n := fun x => φ (σ (if ε x then idxU x else idxV x))
  let pickUb : Fin ℓ → Fin n := fun x => φ (σ (if ε x then idxV x else idxU x))
  let U : Finset (Fin n) := Finset.univ.image pickU
  let Ub : Finset (Fin n) := Finset.univ.image pickUb
  have hPickU_inj : Function.Injective pickU := by
    intro x1 x2 hEq
    have hVal := congrArg Fin.val (σ.injective (hφ_inj hEq))
    cases h1 : ε x1 <;> cases h2 : ε x2 <;>
      (simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, idxU, idxV] at hVal; exact Fin.ext (by omega))
  have hPickUb_inj : Function.Injective pickUb := by
    intro x1 x2 hEq
    have hVal := congrArg Fin.val (σ.injective (hφ_inj hEq))
    cases h1 : ε x1 <;> cases h2 : ε x2 <;>
      (simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, idxU, idxV] at hVal; exact Fin.ext (by omega))
  have hU_card : U.card = ℓ := by
    rw [Finset.card_image_of_injective _ hPickU_inj, Finset.card_univ, Fintype.card_fin]
  have hUb_card : Ub.card = ℓ := by
    rw [Finset.card_image_of_injective _ hPickUb_inj, Finset.card_univ, Fintype.card_fin]
  have hU_sub : U ⊆ H := Finset.image_subset_iff.mpr fun _ _ => hφ_mem _
  have hUb_sub : Ub ⊆ H := Finset.image_subset_iff.mpr fun _ _ => hφ_mem _
  let fDeg : Fin n → ℝ := fun v => (degIn G U v : ℝ) - (degIn G Ub v : ℝ)
  have hDiffDeg : ∀ b : Fin r,
      fDeg (φ (σ (idxW b))) - fDeg (φ (σ (idxZ b))) =
      ∑ x : Fin ℓ, radSign ε x * c σ b x := by
    intro b
    have hDegU : ∀ v : Fin n, (degIn G U v : ℝ) = ∑ x : Fin ℓ, adjInd G (pickU x) v := fun v => by
      rw [← sum_adjInd_left_eq_degIn G U v, Finset.sum_image (fun _ _ _ _ h => hPickU_inj h)]
    have hDegUb : ∀ v : Fin n, (degIn G Ub v : ℝ) = ∑ x : Fin ℓ, adjInd G (pickUb x) v := fun v => by
      rw [← sum_adjInd_left_eq_degIn G Ub v, Finset.sum_image (fun _ _ _ _ h => hPickUb_inj h)]
    simp only [fDeg, hDegU, hDegUb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [pickU, pickUb, radSign, c, a]
    cases ε x <;> simp <;> ring
  let pickWmax : Fin r → Fin n := fun b =>
    if fDeg (φ (σ (idxZ b))) ≤ fDeg (φ (σ (idxW b))) then φ (σ (idxW b)) else φ (σ (idxZ b))
  let pickWmin : Fin r → Fin n := fun b =>
    if fDeg (φ (σ (idxZ b))) ≤ fDeg (φ (σ (idxW b))) then φ (σ (idxZ b)) else φ (σ (idxW b))
  let Wmax : Finset (Fin n) := Finset.univ.image pickWmax
  let Wmin : Finset (Fin n) := Finset.univ.image pickWmin
  have hWmax_inj : Function.Injective pickWmax := by
    intro b1 b2 hEq
    dsimp only [pickWmax] at hEq
    split_ifs at hEq <;>
      (have hv := congrArg Fin.val (σ.injective (hφ_inj hEq)); dsimp only [idxW, idxZ] at hv; exact Fin.ext (by omega))
  have hWmin_inj : Function.Injective pickWmin := by
    intro b1 b2 hEq
    dsimp only [pickWmin] at hEq
    split_ifs at hEq <;>
      (have hv := congrArg Fin.val (σ.injective (hφ_inj hEq)); dsimp only [idxW, idxZ] at hv; exact Fin.ext (by omega))
  have hWmax_card : Wmax.card = r := by
    rw [Finset.card_image_of_injective _ hWmax_inj, Finset.card_univ, Fintype.card_fin]
  have hWmin_card : Wmin.card = r := by
    rw [Finset.card_image_of_injective _ hWmin_inj, Finset.card_univ, Fintype.card_fin]
  have hWmax_sub : Wmax ⊆ H := Finset.image_subset_iff.mpr fun b _ => by
    dsimp only [pickWmax]; split_ifs <;> exact hφ_mem _
  have hWmin_sub : Wmin ⊆ H := Finset.image_subset_iff.mpr fun b _ => by
    dsimp only [pickWmin]; split_ifs <;> exact hφ_mem _
  -- Direct disjointness proofs:
  have hDisj_U_Wmax : Disjoint U Wmax := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨b, _, hEq⟩
    dsimp only [pickU, pickWmax] at hEq
    cases hε : ε x <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at hEq <;>
      split_ifs at hEq <;>
      (have hv := congrArg Fin.val (σ.injective (hφ_inj hEq)); dsimp only [idxU, idxV, idxW, idxZ] at hv; omega)
  have hDisj_Ub_Wmax : Disjoint Ub Wmax := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨b, _, hEq⟩
    dsimp only [pickUb, pickWmax] at hEq
    cases hε : ε x <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at hEq <;>
      split_ifs at hEq <;>
      (have hv := congrArg Fin.val (σ.injective (hφ_inj hEq)); dsimp only [idxU, idxV, idxW, idxZ] at hv; omega)
  have hDisj_U_Wmin : Disjoint U Wmin := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨b, _, hEq⟩
    dsimp only [pickU, pickWmin] at hEq
    cases hε : ε x <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at hEq <;>
      split_ifs at hEq <;>
      (have hv := congrArg Fin.val (σ.injective (hφ_inj hEq)); dsimp only [idxU, idxV, idxW, idxZ] at hv; omega)
  have hDisj_Ub_Wmin : Disjoint Ub Wmin := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨b, _, hEq⟩
    dsimp only [pickUb, pickWmin] at hEq
    cases hε : ε x <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at hEq <;>
      split_ifs at hEq <;>
      (have hv := congrArg Fin.val (σ.injective (hφ_inj hEq)); dsimp only [idxU, idxV, idxW, idxZ] at hv; omega)
  -- Compute the 4-set edge identity
  have h4Id :
      ((subEdgeCard G (U ∪ Wmax) : ℝ) - (subEdgeCard G (Ub ∪ Wmax) : ℝ)) -
      ((subEdgeCard G (U ∪ Wmin) : ℝ) - (subEdgeCard G (Ub ∪ Wmin) : ℝ)) =
      ∑ b : Fin r, |∑ x : Fin ℓ, radSign ε x * c σ b x| := by
    have h1 : (subEdgeCard G (U ∪ Wmax) : ℝ) =
        (subEdgeCard G U : ℝ) + (subEdgeCard G Wmax : ℝ) + ∑ w ∈ Wmax, (degIn G U w : ℝ) := by
      exact_mod_cast subEdgeCard_union_disjoint G hDisj_U_Wmax
    have h2 : (subEdgeCard G (Ub ∪ Wmax) : ℝ) =
        (subEdgeCard G Ub : ℝ) + (subEdgeCard G Wmax : ℝ) + ∑ w ∈ Wmax, (degIn G Ub w : ℝ) := by
      exact_mod_cast subEdgeCard_union_disjoint G hDisj_Ub_Wmax
    have h3 : (subEdgeCard G (U ∪ Wmin) : ℝ) =
        (subEdgeCard G U : ℝ) + (subEdgeCard G Wmin : ℝ) + ∑ w ∈ Wmin, (degIn G U w : ℝ) := by
      exact_mod_cast subEdgeCard_union_disjoint G hDisj_U_Wmin
    have h4 : (subEdgeCard G (Ub ∪ Wmin) : ℝ) =
        (subEdgeCard G Ub : ℝ) + (subEdgeCard G Wmin : ℝ) + ∑ w ∈ Wmin, (degIn G Ub w : ℝ) := by
      exact_mod_cast subEdgeCard_union_disjoint G hDisj_Ub_Wmin
    rw [h1, h2, h3, h4]
    have hSumMax : ∑ w ∈ Wmax, (degIn G U w : ℝ) - ∑ w ∈ Wmax, (degIn G Ub w : ℝ) =
        ∑ b : Fin r, fDeg (pickWmax b) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_image (fun _ _ _ _ h => hWmax_inj h)]
    have hSumMin : ∑ w ∈ Wmin, (degIn G U w : ℝ) - ∑ w ∈ Wmin, (degIn G Ub w : ℝ) =
        ∑ b : Fin r, fDeg (pickWmin b) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_image (fun _ _ _ _ h => hWmin_inj h)]
    have hComb : ∑ b : Fin r, (fDeg (pickWmax b) - fDeg (pickWmin b)) =
        ∑ b : Fin r, |∑ x : Fin ℓ, radSign ε x * c σ b x| := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hDiffDeg b]
      dsimp only [pickWmax, pickWmin]
      split_ifs with hle
      · rw [abs_of_nonneg (by linarith)]
      · rw [abs_of_neg (by linarith)]; ring
    rw [← hComb, Finset.sum_sub_distrib]
    linarith [hSumMax, hSumMin]
  -- One of the two pairs has edge diff ≥ (1/2) * hGood
  have hMem1 : U ∪ Wmax ∈ H.powersetCard (ℓ + r) :=
    Finset.mem_powersetCard.mpr ⟨Finset.union_subset hU_sub hWmax_sub,
      by rw [Finset.card_union_of_disjoint hDisj_U_Wmax, hU_card, hWmax_card]⟩
  have hMem2 : Ub ∪ Wmax ∈ H.powersetCard (ℓ + r) :=
    Finset.mem_powersetCard.mpr ⟨Finset.union_subset hUb_sub hWmax_sub,
      by rw [Finset.card_union_of_disjoint hDisj_Ub_Wmax, hUb_card, hWmax_card]⟩
  have hMem3 : U ∪ Wmin ∈ H.powersetCard (ℓ + r) :=
    Finset.mem_powersetCard.mpr ⟨Finset.union_subset hU_sub hWmin_sub,
      by rw [Finset.card_union_of_disjoint hDisj_U_Wmin, hU_card, hWmin_card]⟩
  have hMem4 : Ub ∪ Wmin ∈ H.powersetCard (ℓ + r) :=
    Finset.mem_powersetCard.mpr ⟨Finset.union_subset hUb_sub hWmin_sub,
      by rw [Finset.card_union_of_disjoint hDisj_Ub_Wmin, hUb_card, hWmin_card]⟩
  have hExistsPair : ∃ S₁ ∈ H.powersetCard (ℓ + r), ∃ S₂ ∈ H.powersetCard (ℓ + r),
      (3 / 10 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / Real.sqrt (24 * (Δ : ℝ)) ≤
      ((subEdgeCard G S₂ - subEdgeCard G S₁ : ℕ) : ℝ) := by
    set val : ℝ := (3 / 5 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / Real.sqrt (24 * (Δ : ℝ))
    have hHalf : val / 2 = (3 / 10 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / Real.sqrt (24 * (Δ : ℝ)) := by
      simp only [val]; ring
    have hTri : val / 2 ≤ |(subEdgeCard G (U ∪ Wmax) : ℝ) - (subEdgeCard G (Ub ∪ Wmax) : ℝ)| ∨
        val / 2 ≤ |(subEdgeCard G (U ∪ Wmin) : ℝ) - (subEdgeCard G (Ub ∪ Wmin) : ℝ)| := by
      by_contra hBoth
      push Not at hBoth
      have h1 : |(subEdgeCard G (U ∪ Wmax) : ℝ) - (subEdgeCard G (Ub ∪ Wmax) : ℝ) -
          ((subEdgeCard G (U ∪ Wmin) : ℝ) - (subEdgeCard G (Ub ∪ Wmin) : ℝ))| ≤
          |(subEdgeCard G (U ∪ Wmax) : ℝ) - (subEdgeCard G (Ub ∪ Wmax) : ℝ)| +
          |(subEdgeCard G (U ∪ Wmin) : ℝ) - (subEdgeCard G (Ub ∪ Wmin) : ℝ)| := abs_sub _ _
      have h2 : val ≤ (subEdgeCard G (U ∪ Wmax) : ℝ) - (subEdgeCard G (Ub ∪ Wmax) : ℝ) -
          ((subEdgeCard G (U ∪ Wmin) : ℝ) - (subEdgeCard G (Ub ∪ Wmin) : ℝ)) := by
        rw [h4Id]; exact hGood
      have h3 := le_abs_self ((subEdgeCard G (U ∪ Wmax) : ℝ) - (subEdgeCard G (Ub ∪ Wmax) : ℝ) -
          ((subEdgeCard G (U ∪ Wmin) : ℝ) - (subEdgeCard G (Ub ∪ Wmin) : ℝ)))
      linarith
    rw [← hHalf]
    rcases hTri with hA | hB
    · rcases le_total (subEdgeCard G (Ub ∪ Wmax)) (subEdgeCard G (U ∪ Wmax)) with hle | hle
      · refine ⟨Ub ∪ Wmax, hMem2, U ∪ Wmax, hMem1, ?_⟩
        rw [Nat.cast_sub hle]
        have hleR : (subEdgeCard G (Ub ∪ Wmax) : ℝ) ≤ (subEdgeCard G (U ∪ Wmax) : ℝ) := by exact_mod_cast hle
        rwa [abs_of_nonneg (by linarith)] at hA
      · refine ⟨U ∪ Wmax, hMem1, Ub ∪ Wmax, hMem2, ?_⟩
        rw [Nat.cast_sub hle]
        have hleR : (subEdgeCard G (U ∪ Wmax) : ℝ) ≤ (subEdgeCard G (Ub ∪ Wmax) : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonpos (by linarith)] at hA
        linarith
    · rcases le_total (subEdgeCard G (Ub ∪ Wmin)) (subEdgeCard G (U ∪ Wmin)) with hle | hle
      · refine ⟨Ub ∪ Wmin, hMem4, U ∪ Wmin, hMem3, ?_⟩
        rw [Nat.cast_sub hle]
        have hleR : (subEdgeCard G (Ub ∪ Wmin) : ℝ) ≤ (subEdgeCard G (U ∪ Wmin) : ℝ) := by exact_mod_cast hle
        rwa [abs_of_nonneg (by linarith)] at hB
      · refine ⟨U ∪ Wmin, hMem3, Ub ∪ Wmin, hMem4, ?_⟩
        rw [Nat.cast_sub hle]
        have hleR : (subEdgeCard G (U ∪ Wmin) : ℝ) ≤ (subEdgeCard G (Ub ∪ Wmin) : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonpos (by linarith)] at hB
        linarith
  rcases hExistsPair with ⟨S₁, hS₁, S₂, hS₂, hDiff⟩
  have hStep := edge_image_card_ge_of_diff G hΔ_pos hDegLeΔ hS₁ hS₂
  have hΔposR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ_pos
  have hDiv : (3 / 10 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / ((Δ : ℝ) * Real.sqrt (24 * (Δ : ℝ))) ≤
      ((subEdgeCard G S₂ - subEdgeCard G S₁ : ℕ) : ℝ) / (Δ : ℝ) := by
    have hEq : (3 / 10 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / ((Δ : ℝ) * Real.sqrt (24 * (Δ : ℝ))) =
        ((3 / 10 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / Real.sqrt (24 * (Δ : ℝ))) / (Δ : ℝ) := by
      rw [div_div, mul_comm (Real.sqrt _)]
    rw [hEq]
    exact div_le_div_of_nonneg_right hDiff (le_of_lt hΔposR)
  exact hDiv.trans hStep

private lemma case2_large_four_tuple {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : ℕ) (H : Finset (Fin n)) (hH_ge : 10000 ≤ H.card)
    (hEdgesPos : 1 ≤ subEdgeCard G H)
    (hq_le : (2 * (subEdgeCard G H : ℝ)) / (H.card : ℝ) ^ 2 ≤ (6 / 10 : ℝ) / (16 : ℝ) ^ i)
    (hDegLe : ∀ v ∈ H, (degIn G H v : ℝ) ≤
      (3200 * (2 : ℝ) ^ i) * ((2 * (subEdgeCard G H : ℝ)) / (H.card : ℝ) ^ 2) * (H.card : ℝ))
    (hS4 : (4 / 5 : ℝ) * (H.card : ℝ) ^ 4 * ((2 * (subEdgeCard G H : ℝ)) / (H.card : ℝ) ^ 2) ≤
      ∑ u ∈ H, ∑ v ∈ H, ∑ w ∈ H, ∑ z ∈ H,
        (adjInd G u w - adjInd G v w - adjInd G u z + adjInd G v z) ^ 2) :
    HasManyDistinctInducedSubgraphs G ((1 / 10 ^ 12 : ℝ) * (H.card : ℝ) ^ (3 / 2 : ℝ)) := by
  set mNat : ℕ := H.card
  set m : ℝ := (mNat : ℝ)
  set q : ℝ := 2 * (subEdgeCard G H : ℝ) / m ^ 2
  have hm_pos : 0 < m := by
    have : 0 < mNat := by omega
    dsimp only [m]; exact_mod_cast this
  have hm_ge : (10000 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hH_ge
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (subEdgeCard G H : ℝ) := by exact_mod_cast hEdgesPos
    positivity
  -- Maximum degree Δ in H
  have hH_nonempty : H.Nonempty := Finset.card_pos.mp (by omega)
  set Δ : ℕ := (H.image (degIn G H)).max' (hH_nonempty.image _)
  have hDegLeΔ : ∀ v ∈ H, degIn G H v ≤ Δ := fun v hv =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hv)
  have hΔ_pos : 0 < Δ := by
    by_contra h0
    have hAll0 : ∀ v ∈ H, degIn G H v = 0 := fun v hv => by
      have := hDegLeΔ v hv; omega
    have hSum0 := sum_degIn_eq_two_mul_subEdgeCard G H
    rw [Finset.sum_eq_zero hAll0] at hSum0
    omega
  have hΔ_le : (Δ : ℝ) ≤ (3200 * (2 : ℝ) ^ i) * q * m := by
    have hMem : Δ ∈ H.image (degIn G H) := Finset.max'_mem _ (hH_nonempty.image _)
    rcases Finset.mem_image.mp hMem with ⟨v, hv, hvEq⟩
    rw [← hvEq]
    exact hDegLe v hv
  -- Identify H with Fin mNat via Fintype.equivFinOfCardEq
  have hCardSub : Fintype.card ↥(H : Set (Fin n)) = mNat := Fintype.card_coe H
  let idxEquiv : Fin mNat ≃ ↥(H : Set (Fin n)) := (Fintype.equivFinOfCardEq hCardSub).symm
  let φ : Fin mNat → Fin n := fun x => (idxEquiv x).1
  have hφ_mem : ∀ x, φ x ∈ H := fun x => (idxEquiv x).2
  have hφ_inj : Function.Injective φ := Subtype.val_injective.comp idxEquiv.injective
  let a : Fin mNat → Fin mNat → ℝ := fun x y => adjInd G (φ x) (φ y)
  let F : Fin mNat → Fin mNat → Fin mNat → Fin mNat → ℝ :=
    fun u v w z => (a u w - a v w - a u z + a v z) ^ 2
  have hSumTransfer : ∀ f : Fin n → ℝ, ∑ x : Fin mNat, f (φ x) = ∑ v ∈ H, f v := by
    intro f
    refine Finset.sum_bij (fun x _ => φ x) (fun x _ => hφ_mem x)
      (fun _ _ _ _ h => hφ_inj h) ?_ (fun _ _ => rfl)
    intro v hv
    exact ⟨idxEquiv.symm ⟨v, hv⟩, Finset.mem_univ _, by simp [φ]⟩
  have hTotalS4 : (4 / 5 : ℝ) * m ^ 4 * q ≤
      ∑ t : Fin mNat × Fin mNat × Fin mNat × Fin mNat, F t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    simp_rw [Fintype.sum_prod_type]
    have hEq : ∑ u : Fin mNat, ∑ v : Fin mNat, ∑ w : Fin mNat, ∑ z : Fin mNat, F u v w z =
        ∑ u ∈ H, ∑ v ∈ H, ∑ w ∈ H, ∑ z ∈ H,
          (adjInd G u w - adjInd G v w - adjInd G u z + adjInd G v z) ^ 2 := by
      simp only [F, a]
      rw [hSumTransfer (fun u => ∑ v : Fin mNat, ∑ w : Fin mNat, ∑ z : Fin mNat,
        (adjInd G u (φ w) - adjInd G (φ v) (φ w) - adjInd G u (φ z) + adjInd G (φ v) (φ z)) ^ 2)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hSumTransfer (fun v => ∑ w : Fin mNat, ∑ z : Fin mNat,
        (adjInd G u (φ w) - adjInd G v (φ w) - adjInd G u (φ z) + adjInd G v (φ z)) ^ 2)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hSumTransfer (fun w => ∑ z : Fin mNat,
        (adjInd G u w - adjInd G v w - adjInd G u (φ z) + adjInd G v (φ z)) ^ 2)]
      refine Finset.sum_congr rfl fun w _ => ?_
      exact hSumTransfer (fun z => (adjInd G u w - adjInd G v w - adjInd G u z + adjInd G v z) ^ 2)
    rw [hEq]
    exact hS4
  have hEsumEq : ∑ x : Fin mNat, ∑ y : Fin mNat, a x y = q * m ^ 2 := by
    have h1 : ∑ x : Fin mNat, ∑ y : Fin mNat, a x y = ∑ u ∈ H, ∑ v ∈ H, adjInd G u v := by
      simp only [a]
      rw [hSumTransfer (fun u => ∑ y : Fin mNat, adjInd G u (φ y))]
      refine Finset.sum_congr rfl fun u _ => hSumTransfer (fun v => adjInd G u v)
    rw [h1]
    simp_rw [sum_adjInd_eq_degIn]
    have h2 : ∑ u ∈ H, (degIn G H u : ℝ) = 2 * (subEdgeCard G H : ℝ) := by
      exact_mod_cast sum_degIn_eq_two_mul_subEdgeCard G H
    rw [h2]
    simp only [q]
    field_simp [ne_of_gt hm_pos]
  have hDistinctS4 : (3 / 5 : ℝ) * m ^ 4 * q ≤
      ∑ t ∈ distinct4 mNat, F t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    have hSplit := Finset.sum_sdiff (Finset.subset_univ (distinct4 mNat))
      (f := fun t : Fin mNat × Fin mNat × Fin mNat × Fin mNat => F t.1 t.2.1 t.2.2.1 t.2.2.2)
    have hNonDist := nonDistinct4_sum_le a
      (fun x y => by simp only [a, adjInd]; split_ifs <;> simp)
      (fun x y => by simp only [a, adjInd, G.adj_comm])
      (fun x => by simp only [a, adjInd, G.loopless.irrefl, ↓reduceIte])
    rw [hEsumEq] at hNonDist
    have hSmall : 48 * m * (q * m ^ 2) ≤ (1 / 5 : ℝ) * m ^ 4 * q := by
      have hm3 : 0 ≤ m ^ 3 * q := by positivity
      have h1 : 48 * (m ^ 3 * q) ≤ (1 / 5 : ℝ) * m * (m ^ 3 * q) := by nlinarith
      linarith
    have hNonDist' : ∑ t ∈ Finset.univ \ distinct4 mNat, F t.1 t.2.1 t.2.2.1 t.2.2.2 ≤
        48 * m * (q * m ^ 2) := hNonDist
    linarith
  -- Now fix ℓ = mNat / 4 and vary r ∈ Icc (mNat / 8) (mNat / 4)
  set ℓ : ℕ := mNat / 4
  let Rset : Finset ℕ := Finset.Icc (mNat / 8) (mNat / 4)
  let Kset : Finset ℕ := Rset.image (fun r => ℓ + r)
  have hEachR : ∀ r ∈ Rset,
      (3 / 10 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / ((Δ : ℝ) * Real.sqrt (24 * (Δ : ℝ))) ≤
        (((H.powersetCard (ℓ + r)).image (subEdgeCard G)).card : ℝ) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr_lo, hr_hi⟩
    exact case2_each_r G H Δ hΔ_pos hDegLeΔ (by omega) (by omega) φ hφ_mem hφ_inj hSumTransfer q hq_pos hDistinctS4
  -- Bound Δ * √(24 Δ) ≤ 3200^2 * q * m * √m
  have hDenom : (Δ : ℝ) * Real.sqrt (24 * (Δ : ℝ)) ≤ (3200 : ℝ) ^ 2 * q * m * Real.sqrt m := by
    have hΔnn : (0 : ℝ) ≤ (Δ : ℝ) := by positivity
    have hCube : 24 * (Δ : ℝ) ^ 3 ≤ ((3200 : ℝ) ^ 2 * q * m * Real.sqrt m) ^ 2 := by
      have hPow3 : (Δ : ℝ) ^ 3 ≤ ((3200 * (2 : ℝ) ^ i) * q * m) ^ 3 :=
        pow_le_pow_left₀ hΔnn hΔ_le 3
      have h8q : (8 : ℝ) ^ i * q ≤ 1 := by
        have h1 : (8 : ℝ) ^ i * q ≤ (8 : ℝ) ^ i * ((6 / 10 : ℝ) / (16 : ℝ) ^ i) := by gcongr
        have h2 : (8 : ℝ) ^ i * ((6 / 10 : ℝ) / (16 : ℝ) ^ i) = (6 / 10 : ℝ) * (1 / 2 : ℝ) ^ i := by
          rw [one_div_pow]
          have h16 : (16 : ℝ) ^ i = (8 : ℝ) ^ i * (2 : ℝ) ^ i := by rw [← mul_pow]; norm_num
          rw [h16]
          field_simp
        have h3 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have h2cube : ((2 : ℝ) ^ i) ^ 3 = (8 : ℝ) ^ i := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hRHS : ((3200 : ℝ) ^ 2 * q * m * Real.sqrt m) ^ 2 = (3200 : ℝ) ^ 4 * q ^ 2 * m ^ 3 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]
        ring
      rw [hRHS]
      calc
        24 * (Δ : ℝ) ^ 3 ≤ 24 * ((3200 * (2 : ℝ) ^ i) * q * m) ^ 3 := by gcongr
        _ = 24 * (3200 : ℝ) ^ 3 * ((8 : ℝ) ^ i * q) * (q ^ 2 * m ^ 3) := by
              rw [mul_pow, mul_pow, mul_pow, h2cube]; ring
        _ ≤ 24 * (3200 : ℝ) ^ 3 * 1 * (q ^ 2 * m ^ 3) := by gcongr
        _ ≤ (3200 : ℝ) ^ 4 * q ^ 2 * m ^ 3 := by
              have hnn : 0 ≤ q ^ 2 * m ^ 3 := by positivity
              nlinarith only [hnn]
    have hLHS : ((Δ : ℝ) * Real.sqrt (24 * (Δ : ℝ))) ^ 2 = 24 * (Δ : ℝ) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hLnn : 0 ≤ (Δ : ℝ) * Real.sqrt (24 * (Δ : ℝ)) := by positivity
    have hRnn : 0 ≤ (3200 : ℝ) ^ 2 * q * m * Real.sqrt m := by positivity
    nlinarith only [hCube, hLHS, hLnn, hRnn, sq_nonneg ((Δ : ℝ) * Real.sqrt (24 * (Δ : ℝ)) - (3200 : ℝ) ^ 2 * q * m * Real.sqrt m)]
  -- Sum over Kset = Rset.image (ℓ + ·)
  refine hasMany_of_sum_edgeCard_counts G H Kset ((1 / 10 ^ 12 : ℝ) * m ^ (3 / 2 : ℝ)) ?_
  have hInjAdd : Set.InjOn (fun r => ℓ + r) (Rset : Set ℕ) := fun _ _ _ _ h => Nat.add_left_cancel h
  rw [Finset.sum_image hInjAdd]
  have hEachR' : ∀ r ∈ Rset,
      (3 / (10 * 5 * 9 * (3200 : ℝ) ^ 2)) * Real.sqrt m ≤
        (((H.powersetCard (ℓ + r)).image (subEdgeCard G)).card : ℝ) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr_lo, _⟩
    have hℓ_ge : (1 / 5 : ℝ) * m ≤ (ℓ : ℝ) := by
      have : mNat ≤ 5 * ℓ := by omega
      have : m ≤ 5 * (ℓ : ℝ) := by dsimp only [m]; exact_mod_cast this
      linarith
    have hr_ge : (1 / 9 : ℝ) * m ≤ (r : ℝ) := by
      have : mNat ≤ 9 * r := by omega
      have : m ≤ 9 * (r : ℝ) := by dsimp only [m]; exact_mod_cast this
      linarith
    have h1 : (3 / (10 * 5 * 9 * (3200 : ℝ) ^ 2)) * Real.sqrt m ≤
        (3 / 10 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / ((3200 : ℝ) ^ 2 * q * m * Real.sqrt m) := by
      have hSqm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (le_of_lt hm_pos)
      have hDenPos : 0 < (3200 : ℝ) ^ 2 * q * m * Real.sqrt m := by positivity
      rw [le_div_iff₀ hDenPos]
      have hNum : (1 / 45 : ℝ) * m ^ 2 ≤ (ℓ : ℝ) * (r : ℝ) := by nlinarith
      have hL : (3 / (10 * 5 * 9 * (3200 : ℝ) ^ 2)) * Real.sqrt m *
          ((3200 : ℝ) ^ 2 * q * m * Real.sqrt m) = (3 / 450 : ℝ) * q * m ^ 2 := by
        calc
          (3 / (10 * 5 * 9 * (3200 : ℝ) ^ 2)) * Real.sqrt m *
              ((3200 : ℝ) ^ 2 * q * m * Real.sqrt m)
              = (3 / 450 : ℝ) * q * m * (Real.sqrt m * Real.sqrt m) := by ring
          _ = (3 / 450 : ℝ) * q * m ^ 2 := by rw [hSqm]; ring
      rw [hL]
      nlinarith
    have h2 : (3 / 10 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / ((3200 : ℝ) ^ 2 * q * m * Real.sqrt m) ≤
        (3 / 10 : ℝ) * q * (ℓ : ℝ) * (r : ℝ) / ((Δ : ℝ) * Real.sqrt (24 * (Δ : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hDenom
    exact h1.trans (h2.trans (hEachR r hr))
  have hRcard : (1 / 10 : ℝ) * m ≤ (Rset.card : ℝ) := by
    have hNat : mNat ≤ 10 * Rset.card := by
      simp only [Rset, Nat.card_Icc]
      omega
    have : m ≤ 10 * (Rset.card : ℝ) := by dsimp only [m]; exact_mod_cast hNat
    linarith
  have hm32 : m ^ (3 / 2 : ℝ) = m * Real.sqrt m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hm_pos) (by norm_num)]
    congr 1; norm_num
  rw [hm32]
  calc
    (1 / 10 ^ 12 : ℝ) * (m * Real.sqrt m)
        ≤ (1 / 10 : ℝ) * m * ((3 / (10 * 5 * 9 * (3200 : ℝ) ^ 2)) * Real.sqrt m) := by
          have hnn : 0 ≤ m * Real.sqrt m := by positivity
          nlinarith
    _ ≤ (Rset.card : ℝ) * ((3 / (10 * 5 * 9 * (3200 : ℝ) ^ 2)) * Real.sqrt m) := by gcongr
    _ = ∑ _r ∈ Rset, ((3 / (10 * 5 * 9 * (3200 : ℝ) ^ 2)) * Real.sqrt m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ Rset, (((H.powersetCard (ℓ + r)).image (subEdgeCard G)).card : ℝ) :=
          Finset.sum_le_sum hEachR'

/-! ### Main Theorem `erdos_636.variants.erdos_faudree_sos` -/

/--
Erdős, Faudree, and Sós proved that there exist $\gg n^{3/2}$ many such subgraphs, as stated on
erdosproblems.com. Section 2 of [KwSu21] describes two short proofs of this weaker bound.
-/
theorem erdos_636.variants.erdos_faudree_sos :
    ∀ C > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (G.cliqueNum : ℝ) < C * Real.log n → (G.indepNum : ℝ) < C * Real.log n →
        HasManyDistinctInducedSubgraphs G (γ * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  intro C hC
  refine ⟨1 / (2 * 10 ^ 12 : ℝ), by positivity, ?_⟩
  have hLogSmall : ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ (98 / 100 : ℝ) * (n : ℝ) := by
    have hTend : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    have hEv := hTend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 98 / (100 * C)))
    filter_upwards [hEv, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : Real.log (n : ℝ) < (98 / (100 * C)) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hn
    have h2 : C * Real.log (n : ℝ) < C * ((98 / (100 * C)) * (n : ℝ)) :=
      mul_lt_mul_of_pos_left h1 hC
    have h3 : C * ((98 / (100 * C)) * (n : ℝ)) = (98 / 100 : ℝ) * (n : ℝ) := by
      field_simp [ne_of_gt hC]
    linarith
  filter_upwards [hLogSmall, eventually_ge_atTop (10 ^ 9)] with n hClog hnBig
  -- Helper proving the claim assuming 4 * e(G) ≤ n^2
  have hSparse : ∀ H0 : SimpleGraph (Fin n),
      (H0.indepNum : ℝ) < C * Real.log (n : ℝ) →
      ∀ [DecidableRel H0.Adj], 4 * subEdgeCard H0 Finset.univ ≤ n ^ 2 →
      HasManyDistinctInducedSubgraphs H0 ((1 / (2 * 10 ^ 12 : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
    intro H0 hIndep _ hEdges
    have hIndepNat : 100 * H0.indepNum < 99 * n := by
      have h1 : (H0.indepNum : ℝ) < (98 / 100 : ℝ) * (n : ℝ) := lt_of_lt_of_le hIndep hClog
      have h2 : (100 * H0.indepNum : ℝ) < (99 * n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        linarith
      exact_mod_cast h2
    rcases exists_pruned_subgraph H0 (by omega) hEdges hIndepNat with
      ⟨i, H, hH99, hHpos, hqLe, hDegLe⟩
    have hHge : 10 ^ 8 ≤ H.card := by omega
    have hH10000 : 10000 ≤ H.card := by omega
    set m : ℝ := (H.card : ℝ)
    set e : ℝ := (subEdgeCard H0 H : ℝ)
    set q : ℝ := 2 * e / m ^ 2
    have hm_pos : 0 < m := by
      have : 0 < H.card := by omega
      dsimp only [m]
      exact_mod_cast this
    have hq_pos : 0 < q := by
      have : (0 : ℝ) < e := by dsimp only [e]; exact_mod_cast hHpos
      positivity
    have hId := four_tuple_sum_identity H0 H (by omega)
    have hq_le_6 : q ≤ 6 / 10 := by
      have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      have h1 : (6 / 10 : ℝ) / (16 : ℝ) ^ i ≤ 6 / 10 :=
        div_le_self (by norm_num) h16
      exact hqLe.trans h1
    have hRHS_ge : (8 / 5 : ℝ) * m ^ 4 * q ≤ 4 * m ^ 4 * q * (1 - q) := by
      have hnn : 0 ≤ m ^ 4 * q := by positivity
      nlinarith
    have hH32 : (1 / (2 * 10 ^ 12 : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        (1 / 10 ^ 12 : ℝ) * m ^ (3 / 2 : ℝ) := by
      have h99R : (99 / 100 : ℝ) * (n : ℝ) ≤ m := by
        have : (99 : ℝ) * (n : ℝ) ≤ 100 * m := by dsimp only [m]; exact_mod_cast hH99
        linarith
      have hPow : ((99 / 100 : ℝ) * (n : ℝ)) ^ (3 / 2 : ℝ) ≤ m ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h99R (by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hPow
      have hC99 : (1 / 2 : ℝ) ≤ (99 / 100 : ℝ) ^ (3 / 2 : ℝ) := by
        have hSq : ((1 / 2 : ℝ)) ^ 2 ≤ ((99 / 100 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast ((99 / 100 : ℝ) ^ (3 / 2 : ℝ)) 2,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 100) (3 / 2 : ℝ)]
      have hn32_nn : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
      nlinarith
    have hWeaken : HasManyDistinctInducedSubgraphs H0 ((1 / 10 ^ 12 : ℝ) * m ^ (3 / 2 : ℝ)) →
        HasManyDistinctInducedSubgraphs H0 ((1 / (2 * 10 ^ 12 : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
      rintro ⟨𝒮, hP, hC⟩
      exact ⟨𝒮, hP, hH32.trans hC⟩
    by_cases hCase1 : (4 / 5 : ℝ) * m ^ 4 * q ≤
        8 * m * ∑ w ∈ H, ((degIn H0 H w : ℝ) - q * m) ^ 2
    · apply hWeaken
      -- Show q ≥ 1 / 512000 from upper bound on variance
      have hVarUpper : 8 * m * ∑ w ∈ H, ((degIn H0 H w : ℝ) - q * m) ^ 2 ≤
          8 * (3200 * (2 : ℝ) ^ i) * q ^ 2 * m ^ 4 := by
        have hVarEq : ∑ w ∈ H, ((degIn H0 H w : ℝ) - q * m) ^ 2 ≤
            ∑ w ∈ H, (degIn H0 H w : ℝ) ^ 2 := by
          have hSumDeg : ∑ w ∈ H, (degIn H0 H w : ℝ) = 2 * e := by
            dsimp only [e]
            exact_mod_cast sum_degIn_eq_two_mul_subEdgeCard H0 H
          have hExp : ∑ w ∈ H, ((degIn H0 H w : ℝ) - q * m) ^ 2 =
              ∑ w ∈ H, (degIn H0 H w : ℝ) ^ 2 - 4 * e ^ 2 / m := by
            have h1 : ∀ w, ((degIn H0 H w : ℝ) - q * m) ^ 2 =
                (degIn H0 H w : ℝ) ^ 2 - 2 * q * m * (degIn H0 H w : ℝ) + (q * m) ^ 2 :=
              fun _ => by ring
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hSumDeg, Finset.sum_const, nsmul_eq_mul]
            simp only [m, q]; field_simp [ne_of_gt hm_pos]; ring
          rw [hExp]
          have : 0 ≤ 4 * e ^ 2 / m := by positivity
          linarith
        have hDegSq : ∑ w ∈ H, (degIn H0 H w : ℝ) ^ 2 ≤
            ((3200 * (2 : ℝ) ^ i) * q * m) * (q * m ^ 2) := by
          have hSumDeg : ∑ w ∈ H, (degIn H0 H w : ℝ) = q * m ^ 2 := by
            have h1 : ∑ w ∈ H, (degIn H0 H w : ℝ) = 2 * e := by
              dsimp only [e]
              exact_mod_cast sum_degIn_eq_two_mul_subEdgeCard H0 H
            rw [h1]; simp only [q]; field_simp [ne_of_gt hm_pos]
          rw [← hSumDeg, Finset.mul_sum]
          refine Finset.sum_le_sum fun w hw => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hDegLe w hw) (by positivity)
        have h1 : 8 * m * ∑ w ∈ H, ((degIn H0 H w : ℝ) - q * m) ^ 2 ≤
            8 * m * (((3200 * (2 : ℝ) ^ i) * q * m) * (q * m ^ 2)) :=
          mul_le_mul_of_nonneg_left (hVarEq.trans hDegSq) (by positivity)
        linarith
      have h10Mq : 1 ≤ 10 * (3200 * (2 : ℝ) ^ i) * q := by
        have h1 : (4 / 5 : ℝ) * m ^ 4 * q ≤ 8 * (3200 * (2 : ℝ) ^ i) * q ^ 2 * m ^ 4 :=
          hCase1.trans hVarUpper
        have h2 : (4 / 5 : ℝ) * (m ^ 4 * q) ≤ (8 * (3200 * (2 : ℝ) ^ i) * q) * (m ^ 4 * q) := by
          linarith
        have h3 := le_of_mul_le_mul_right h2 (by positivity : 0 < m ^ 4 * q)
        linarith
      have hi_le4 : i ≤ 4 := by
        by_contra h5
        have hGe5 : 5 ≤ i := by omega
        have h16 : (16 : ℝ) ^ i = (2 : ℝ) ^ i * (8 : ℝ) ^ i := by rw [← mul_pow]; norm_num
        have hProd : 10 * (3200 * (2 : ℝ) ^ i) * q ≤ 32000 * (6 / 10 : ℝ) / (8 : ℝ) ^ i := by
          calc
            10 * (3200 * (2 : ℝ) ^ i) * q
                ≤ 10 * (3200 * (2 : ℝ) ^ i) * ((6 / 10 : ℝ) / (16 : ℝ) ^ i) := by gcongr
            _ = 32000 * (6 / 10 : ℝ) / (8 : ℝ) ^ i := by rw [h16]; field_simp; ring
        have h8_5 : (32768 : ℝ) ≤ (8 : ℝ) ^ i := by
          have : (8 : ℝ) ^ 5 ≤ (8 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hGe5
          norm_num at this; exact this
        have hSmall : 32000 * (6 / 10 : ℝ) / (8 : ℝ) ^ i < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have h2i_le16 : (2 : ℝ) ^ i ≤ 16 := by
        have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hi_le4
        norm_num at this; exact this
      have hq_ge : (1 / 512000 : ℝ) ≤ q := by
        have h1 : 10 * (3200 * (2 : ℝ) ^ i) * q ≤ 512000 * q := by nlinarith
        linarith
      have hVarGe : (1 / 5120000 : ℝ) * m ^ 3 ≤ ∑ w ∈ H, ((degIn H0 H w : ℝ) - q * m) ^ 2 := by
        have h1 : (4 / 5 : ℝ) * m ^ 4 * (1 / 512000 : ℝ) ≤
            8 * m * ∑ w ∈ H, ((degIn H0 H w : ℝ) - q * m) ^ 2 := by
          have : (4 / 5 : ℝ) * m ^ 4 * (1 / 512000 : ℝ) ≤ (4 / 5 : ℝ) * m ^ 4 * q := by gcongr
          exact this.trans hCase1
        nlinarith
      exact case1_large_variance H0 H hHge hVarGe
    · apply hWeaken
      have hS4Ge : (4 / 5 : ℝ) * m ^ 4 * q ≤
          ∑ u ∈ H, ∑ v ∈ H, ∑ w ∈ H, ∑ z ∈ H,
            (adjInd H0 u w - adjInd H0 v w - adjInd H0 u z + adjInd H0 v z) ^ 2 := by
        linarith [hId, hRHS_ge]
      exact case2_large_four_tuple H0 i H hH10000 hHpos hqLe hDegLe hS4Ge
  -- Apply complement symmetry to reduce to 4 * e(G) ≤ n^2
  intro G hClique hIndep
  classical
  by_cases hE : 4 * subEdgeCard G Finset.univ ≤ n ^ 2
  · exact hSparse G hIndep hE
  · rw [← hasMany_compl_iff G]
    have hIndepC : (Gᶜ.indepNum : ℝ) < C * Real.log (n : ℝ) := by
      rwa [SimpleGraph.indepNum_compl]
    have hEc : 4 * subEdgeCard Gᶜ Finset.univ ≤ n ^ 2 := by
      have hAdd := subEdgeCard_add_compl G Finset.univ
      rw [Finset.card_univ, Fintype.card_fin, Nat.choose_two_right] at hAdd
      have hHalf : n * (n - 1) / 2 ≤ n ^ 2 / 2 := by
        apply Nat.div_le_div_right
        calc
          n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
          _ = n ^ 2 := (sq n).symm
      omega
    exact hSparse Gᶜ hIndepC hEc

end Erdos636
