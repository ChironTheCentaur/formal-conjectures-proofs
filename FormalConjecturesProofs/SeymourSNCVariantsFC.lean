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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Variants of Seymour's Second Neighbourhood Conjecture

Proves two landmark theorems on Seymour's Second Neighbourhood Conjecture:
1. **Chen–Shen–Yuster (2003)** (`chen_shen_yuster`): every finite nonempty oriented graph contains
   a vertex `v` with `γ * |N⁺(v)| ≤ |N⁺⁺(v)|`, where `2 * γ ^ 3 + γ ^ 2 - 1 = 0` and `0 < γ`.
2. **Kaneko–Locke (2001)** (`min_outdegree_le_six`): every finite nonempty oriented graph with
   minimum out-degree at most `6` contains a vertex `v` with `|N⁺(v)| ≤ |N⁺⁺(v)|`.
-/

@[expose] public section

open Finset

namespace SeymourSecondNeighborhoodConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A digraph is an **oriented graph** if it has no loops and no pair of opposite arcs. -/
def IsOriented (D : Digraph V) : Prop :=
  (∀ v, ¬ D.Adj v v) ∧ ∀ u v, D.Adj u v → ¬ D.Adj v u

/-- The (first) out-neighbourhood `N⁺(v)` of `v`: the vertices `w` with an arc `v → w`. -/
def outNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => D.Adj v w

/-- The **second out-neighbourhood** `N⁺⁺(v)` of `v`: the vertices at directed distance exactly
`2` from `v`, i.e. those `w ≠ v` that are not out-neighbours of `v` but are out-neighbours of
some out-neighbour of `v`. -/
def secondOutNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u, D.Adj v u ∧ D.Adj u w

section Helpers

omit [DecidableEq V] in
private lemma outNeighbors_dec_eq (D : Digraph V) (d₁ d₂ : DecidableRel D.Adj) (v : V) :
    @outNeighbors V _ D d₁ v = @outNeighbors V _ D d₂ v := by
  ext w
  simp [outNeighbors]

private lemma secondOutNeighbors_dec_eq (D : Digraph V) (d₁ d₂ : DecidableRel D.Adj) (v : V) :
    @secondOutNeighbors V _ _ D d₁ v = @secondOutNeighbors V _ _ D d₂ v := by
  ext w
  simp [secondOutNeighbors]

private noncomputable def edgeCount (D : Digraph V) : ℕ :=
  letI := Classical.decRel D.Adj
  (univ.filter fun p : V × V => D.Adj p.1 p.2).card

private noncomputable def outN (D : Digraph V) (v : V) : Finset V :=
  letI := Classical.decRel D.Adj
  outNeighbors D v

private noncomputable def secondOutN (D : Digraph V) (v : V) : Finset V :=
  letI := Classical.decRel D.Adj
  secondOutNeighbors D v

omit [DecidableEq V] in
private lemma mem_outN {D : Digraph V} {v w : V} : w ∈ outN D v ↔ D.Adj v w := by
  simp [outN, outNeighbors]

private lemma mem_secondOutN {D : Digraph V} {v w : V} :
    w ∈ secondOutN D v ↔ w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u, D.Adj v u ∧ D.Adj u w := by
  simp [secondOutN, secondOutNeighbors]

omit [DecidableEq V] in
private lemma outN_eq_outNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    outN D v = outNeighbors D v :=
  outNeighbors_dec_eq D _ _ v

private lemma secondOutN_eq_secondOutNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    secondOutN D v = secondOutNeighbors D v :=
  secondOutNeighbors_dec_eq D _ _ v

private noncomputable def setOutN (D : Digraph V) (A : Finset V) : Finset V :=
  letI := Classical.decRel D.Adj
  univ.filter fun w => w ∉ A ∧ ∃ a ∈ A, D.Adj a w

private lemma mem_setOutN {D : Digraph V} {A : Finset V} {w : V} :
    w ∈ setOutN D A ↔ w ∉ A ∧ ∃ a ∈ A, D.Adj a w := by
  simp [setOutN]

private lemma setOutN_empty (D : Digraph V) : setOutN D ∅ = ∅ := by
  ext w
  simp [mem_setOutN]

private lemma setOutN_outN_eq_secondOutN {D : Digraph V} (hD : IsOriented D) (v : V) :
    setOutN D (outN D v) = secondOutN D v := by
  ext w
  simp only [mem_setOutN, mem_outN, mem_secondOutN]
  constructor
  · rintro ⟨hw, a, hva, haw⟩
    refine ⟨?_, hw, a, hva, haw⟩
    intro heq
    subst heq
    exact hD.2 w a hva haw
  · rintro ⟨_, hw, a, hva, haw⟩
    exact ⟨hw, a, hva, haw⟩

private def IsMuCE (D : Digraph V) (μ : ℝ) : Prop :=
  ∀ v : V, ((secondOutN D v).card : ℝ) < μ * ((outN D v).card : ℝ)

private def IsSubgraph (H D : Digraph V) : Prop :=
  ∀ u v, H.Adj u v → D.Adj u v

omit [Fintype V] [DecidableEq V] in
private lemma isOriented_of_isSubgraph {H D : Digraph V}
    (hHD : IsSubgraph H D) (hD : IsOriented D) : IsOriented H :=
  ⟨fun v hv => hD.1 v (hHD v v hv), fun u v huv hvu => hD.2 u v (hHD u v huv) (hHD v u hvu)⟩

omit [DecidableEq V] in
private lemma outN_subset_of_isSubgraph {H D : Digraph V}
    (hHD : IsSubgraph H D) (v : V) : outN H v ⊆ outN D v := by
  intro w hw
  rw [mem_outN] at hw ⊢
  exact hHD v w hw

omit [DecidableEq V] in
private lemma edgeCount_lt_of_isSubgraph {H D : Digraph V}
    (hHD : IsSubgraph H D) {a b : V} (hDab : D.Adj a b) (hHab : ¬ H.Adj a b) :
    edgeCount H < edgeCount D := by
  classical
  unfold edgeCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(a, b), ?_, ?_⟩
    · simp [hDab]
    · simp [hHab]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hHD p.1 p.2 hp

/-- Existence of a minimum-edge `μ`-counterexample subgraph of `D` on the same vertex set `V`. -/
private lemma exists_minEdgeMuCE {D : Digraph V} {μ : ℝ}
    (hD : IsOriented D) (hCE : IsMuCE D μ) :
    ∃ D₀ : Digraph V, IsOriented D₀ ∧ IsSubgraph D₀ D ∧ IsMuCE D₀ μ ∧
      ∀ H : Digraph V, IsSubgraph H D₀ → edgeCount H < edgeCount D₀ → ¬ IsMuCE H μ := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ D₀ : Digraph V, IsSubgraph D₀ D ∧ IsMuCE D₀ μ ∧ edgeCount D₀ = m
  have hex : ∃ m, P m := ⟨edgeCount D, D, fun _ _ h => h, hCE, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨D₀, hsub, hCE₀, hcard₀⟩ := Nat.find_spec hex
  refine ⟨D₀, isOriented_of_isSubgraph hsub hD, hsub, hCE₀, ?_⟩
  intro H hHD₀ hlt hCEH
  have hsubH : IsSubgraph H D := fun u v h => hsub u v (hHD₀ u v h)
  have hm : edgeCount H < m₀ := by
    change edgeCount H < Nat.find hex
    rw [← hcard₀]
    exact hlt
  exact Nat.find_min hex hm ⟨H, hsubH, hCEH, rfl⟩

/-- Basic `Finset` cardinality identity: `|P| + |Q \ P| = |Q| + |P \ Q|`. -/
private lemma card_add_card_sdiff_comm {α : Type*} [DecidableEq α] (P Q : Finset α) :
    P.card + (Q \ P).card = Q.card + (P \ Q).card := by
  have h1 := Finset.card_union_of_disjoint (Finset.disjoint_sdiff : Disjoint P (Q \ P))
  have h2 := Finset.card_union_of_disjoint (Finset.disjoint_sdiff : Disjoint Q (P \ Q))
  rw [Finset.union_sdiff_self_eq_union] at h1 h2
  rw [Finset.union_comm] at h2
  omega

/--
**Chen–Shen–Yuster (2003), Lemma 4 (set out-neighborhood bound):**
In a minimum-edge `μ`-counterexample `D`, for every subset `S ⊆ V`, letting `B = N⁺(S)` and
`C = N⁺(B) \ S`, we have `|C| ≤ μ * |B|`, and strictly `|C| < μ * |B|` whenever `B` is nonempty.
-/
private lemma csy_lemma4 {D : Digraph V} {μ : ℝ}
    (hCE : IsMuCE D μ)
    (hmin : ∀ H : Digraph V, IsSubgraph H D → edgeCount H < edgeCount D → ¬ IsMuCE H μ)
    (S : Finset V) :
    let B := setOutN D S
    (((setOutN D B \ S).card : ℝ) ≤ μ * (B.card : ℝ)) ∧
    (B.Nonempty → ((setOutN D B \ S).card : ℝ) < μ * (B.card : ℝ)) := by
  classical
  intro B
  let U : Finset V → Finset V := fun B₀ => setOutN D B₀ \ S
  have step : ∀ B₀ : Finset V, B₀ ⊆ B → B₀ ≠ B → ((U B₀).card : ℝ) ≤ μ * (B₀.card : ℝ) →
      ∃ B₁ : Finset V, B₁ ⊆ B ∧ B₀.card < B₁.card ∧ ((U B₁).card : ℝ) < μ * (B₁.card : ℝ) := by
    intro B₀ hB₀B hne hU₀
    have hdiff_ne : (B \ B₀).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hne (Finset.Subset.antisymm hB₀B hsub)
    obtain ⟨b₀, hb₀⟩ := hdiff_ne
    have hb₀B : b₀ ∈ B := (Finset.mem_sdiff.mp hb₀).1
    obtain ⟨_, s₀, hs₀S, hs₀b₀⟩ := mem_setOutN.mp hb₀B
    let H : Digraph V :=
      { Adj := fun u v => D.Adj u v ∧ ¬ (u ∈ S ∧ v ∈ B \ B₀) }
    have hHD : IsSubgraph H D := fun _ _ h => h.1
    have hlt : edgeCount H < edgeCount D :=
      edgeCount_lt_of_isSubgraph hHD hs₀b₀ (fun h => h.2 ⟨hs₀S, hb₀⟩)
    have hnotCE : ¬ IsMuCE H μ := hmin H hHD hlt
    unfold IsMuCE at hnotCE
    push Not at hnotCE
    obtain ⟨x, hx⟩ := hnotCE
    have hxS : x ∈ S := by
      by_contra hxnotS
      have hout : outN H x = outN D x := by
        ext w
        simp only [mem_outN, H]
        exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hxnotS h'.1⟩⟩
      have hsec : secondOutN H x ⊆ secondOutN D x := by
        intro w hw
        rw [mem_secondOutN] at hw ⊢
        refine ⟨hw.1, ?_, ?_⟩
        · intro hDxw
          exact hw.2.1 ⟨hDxw, fun h' => hxnotS h'.1⟩
        · obtain ⟨u, hxu, huw⟩ := hw.2.2
          exact ⟨u, hxu.1, huw.1⟩
      have hcard_le : ((secondOutN H x).card : ℝ) ≤ ((secondOutN D x).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsec
      have hce_x := hCE x
      rw [hout] at hx
      linarith
    let A := outN H x
    let T := outN D x \ outN H x
    have hAD : A ⊆ outN D x := outN_subset_of_isSubgraph hHD x
    have hAT_card : (outN D x).card = A.card + T.card := by
      have h := Finset.card_sdiff_add_card_eq_card hAD
      change T.card + A.card = (outN D x).card at h
      omega
    have hA_sub : A ⊆ S ∪ B₀ := by
      intro v hv
      have hHv : H.Adj x v := mem_outN.mp hv
      by_cases hvS : v ∈ S
      · exact Finset.mem_union_left _ hvS
      · have hvB : v ∈ B := mem_setOutN.mpr ⟨hvS, x, hxS, hHv.1⟩
        by_cases hvB₀ : v ∈ B₀
        · exact Finset.mem_union_right _ hvB₀
        · exfalso
          exact hHv.2 ⟨hxS, Finset.mem_sdiff.mpr ⟨hvB, hvB₀⟩⟩
    have hT_sub : T ⊆ B \ B₀ := by
      intro v hv
      rw [Finset.mem_sdiff, mem_outN, mem_outN] at hv
      have hnotH : ¬ (D.Adj x v ∧ ¬ (x ∈ S ∧ v ∈ B \ B₀)) := hv.2
      by_contra hvnot
      exact hnotH ⟨hv.1, fun h => hvnot h.2⟩
    have hT_ne : T.Nonempty := by
      by_contra hTe
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hTe
      have hout : outN H x = outN D x := Finset.Subset.antisymm hAD hTe
      have hsec : secondOutN H x ⊆ secondOutN D x := by
        intro w hw
        rw [mem_secondOutN] at hw ⊢
        refine ⟨hw.1, ?_, ?_⟩
        · intro hDxw
          have hwH : w ∈ outN H x := hout.symm ▸ (mem_outN.mpr hDxw)
          exact hw.2.1 (mem_outN.mp hwH)
        · obtain ⟨u, hxu, huw⟩ := hw.2.2
          exact ⟨u, hxu.1, huw.1⟩
      have hcard_le : ((secondOutN H x).card : ℝ) ≤ ((secondOutN D x).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsec
      have hce_x := hCE x
      rw [hout] at hx
      linarith
    have hdisj_B₀T : Disjoint B₀ T := by
      rw [Finset.disjoint_left]
      intro v hvB₀ hvT
      exact (Finset.mem_sdiff.mp (hT_sub hvT)).2 hvB₀
    have hinc1 : secondOutN H x \ secondOutN D x ⊆ T ∩ U B₀ := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      obtain ⟨hzH, hznotD⟩ := hz
      obtain ⟨hzx, hnotHxz, a, hHxa, hHaz⟩ := mem_secondOutN.mp hzH
      have hDxz : D.Adj x z := by
        by_contra hnotDxz
        exact hznotD (mem_secondOutN.mpr ⟨hzx, hnotDxz, a, hHxa.1, hHaz.1⟩)
      have hzT : z ∈ T := Finset.mem_sdiff.mpr ⟨mem_outN.mpr hDxz, fun h => hnotHxz (mem_outN.mp h)⟩
      have hzBB₀ : z ∈ B \ B₀ := hT_sub hzT
      have hznotS : z ∉ S := (mem_setOutN.mp (Finset.mem_sdiff.mp hzBB₀).1).1
      have hznotB₀ : z ∉ B₀ := (Finset.mem_sdiff.mp hzBB₀).2
      have haA : a ∈ A := mem_outN.mpr hHxa
      have haB₀ : a ∈ B₀ := by
        rcases Finset.mem_union.mp (hA_sub haA) with haS | haB₀
        · exfalso; exact hHaz.2 ⟨haS, hzBB₀⟩
        · exact haB₀
      exact Finset.mem_inter.mpr ⟨hzT, Finset.mem_sdiff.mpr ⟨mem_setOutN.mpr ⟨hznotB₀, a, haB₀, hHaz.1⟩, hznotS⟩⟩
    have hinc2 : U (B₀ ∪ T) \ U B₀ ⊆ secondOutN D x \ secondOutN H x := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      obtain ⟨hzU1, hznotU0⟩ := hz
      rw [Finset.mem_sdiff] at hzU1
      obtain ⟨hzSet, hznotS⟩ := hzU1
      obtain ⟨hznotB0T, b, hbB0T, hDbz⟩ := mem_setOutN.mp hzSet
      have hznotB₀ : z ∉ B₀ := fun h => hznotB0T (Finset.mem_union_left _ h)
      have hznotT : z ∉ T := fun h => hznotB0T (Finset.mem_union_right _ h)
      have hbT : b ∈ T := by
        rcases Finset.mem_union.mp hbB0T with hbB₀ | hbT
        · exfalso
          exact hznotU0 (Finset.mem_sdiff.mpr ⟨mem_setOutN.mpr ⟨hznotB₀, b, hbB₀, hDbz⟩, hznotS⟩)
        · exact hbT
      have hDxb : D.Adj x b := mem_outN.mp (Finset.mem_sdiff.mp hbT).1
      have hnotDxz : ¬ D.Adj x z := by
        intro hDxz
        have hzD : z ∈ outN D x := mem_outN.mpr hDxz
        by_cases hzA : z ∈ A
        · rcases Finset.mem_union.mp (hA_sub hzA) with hzS | hzB₀
          · exact hznotS hzS
          · exact hznotB₀ hzB₀
        · exact hznotT (Finset.mem_sdiff.mpr ⟨hzD, hzA⟩)
      have hzx : z ≠ x := fun h => hznotS (h ▸ hxS)
      have hzSecD : z ∈ secondOutN D x := mem_secondOutN.mpr ⟨hzx, hnotDxz, b, hDxb, hDbz⟩
      have hzNotSecH : z ∉ secondOutN H x := by
        intro hzSecH
        obtain ⟨_, _, a, hHxa, hHaz⟩ := mem_secondOutN.mp hzSecH
        have haA : a ∈ A := mem_outN.mpr hHxa
        rcases Finset.mem_union.mp (hA_sub haA) with haS | haB₀
        · have hzB : z ∈ B := mem_setOutN.mpr ⟨hznotS, a, haS, hHaz.1⟩
          exact hHaz.2 ⟨haS, Finset.mem_sdiff.mpr ⟨hzB, hznotB₀⟩⟩
        · exact hznotU0 (Finset.mem_sdiff.mpr ⟨mem_setOutN.mpr ⟨hznotB₀, a, haB₀, hHaz.1⟩, hznotS⟩)
      exact Finset.mem_sdiff.mpr ⟨hzSecD, hzNotSecH⟩
    have hinc3 : T ∩ U B₀ ⊆ U B₀ \ U (B₀ ∪ T) := by
      intro z hz
      obtain ⟨hzT, hzU0⟩ := Finset.mem_inter.mp hz
      refine Finset.mem_sdiff.mpr ⟨hzU0, ?_⟩
      intro hzU1
      have hzSet := (Finset.mem_sdiff.mp hzU1).1
      exact (mem_setOutN.mp hzSet).1 (Finset.mem_union_right _ hzT)
    have hcard_comb : (secondOutN H x).card + (U (B₀ ∪ T)).card ≤
        (secondOutN D x).card + (U B₀).card := by
      have hid1 := card_add_card_sdiff_comm (secondOutN D x) (secondOutN H x)
      have hid2 := card_add_card_sdiff_comm (U (B₀ ∪ T)) (U B₀)
      have hc1 := Finset.card_le_card hinc1
      have hc2 := Finset.card_le_card hinc2
      have hc3 := Finset.card_le_card hinc3
      omega
    have hB1_sub : B₀ ∪ T ⊆ B :=
      Finset.union_subset hB₀B (Finset.Subset.trans hT_sub Finset.sdiff_subset)
    have hB1_card : (B₀ ∪ T).card = B₀.card + T.card := Finset.card_union_of_disjoint hdisj_B₀T
    have hT_pos : 0 < T.card := Finset.card_pos.mpr hT_ne
    refine ⟨B₀ ∪ T, hB1_sub, by omega, ?_⟩
    have hcomb_real : ((secondOutN H x).card : ℝ) + ((U (B₀ ∪ T)).card : ℝ) ≤
        ((secondOutN D x).card : ℝ) + ((U B₀).card : ℝ) := by
      exact_mod_cast hcard_comb
    have hce_x : ((secondOutN D x).card : ℝ) < μ * ((A.card : ℝ) + (T.card : ℝ)) := by
      have h := hCE x
      rw [hAT_card, Nat.cast_add] at h
      exact h
    have hB1_cast : ((B₀ ∪ T).card : ℝ) = (B₀.card : ℝ) + (T.card : ℝ) := by
      exact_mod_cast hB1_card
    rw [hB1_cast]
    have hx' : μ * (A.card : ℝ) ≤ ((secondOutN H x).card : ℝ) := hx
    linarith
  -- Strong induction on `(B \ B₀).card` to reach `B₀ = B`.
  have hreach : ∀ k : ℕ, ∀ B₀ : Finset V, B₀ ⊆ B → (B \ B₀).card = k →
      ((U B₀).card : ℝ) ≤ μ * (B₀.card : ℝ) →
      (B₀.Nonempty → ((U B₀).card : ℝ) < μ * (B₀.card : ℝ)) →
      (((U B).card : ℝ) ≤ μ * (B.card : ℝ)) ∧
      (B.Nonempty → ((U B).card : ℝ) < μ * (B.card : ℝ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro B₀ hB₀B hk hle hlt
      by_cases hEq : B₀ = B
      · subst hEq; exact ⟨hle, hlt⟩
      · obtain ⟨B₁, hB₁B, hcard_gt, hU₁_lt⟩ := step B₀ hB₀B hEq hle
        have hlt_k : (B \ B₁).card < k := by
          have h1 := Finset.card_sdiff_add_card_eq_card hB₀B
          have h2 := Finset.card_sdiff_add_card_eq_card hB₁B
          omega
        exact ih (B \ B₁).card hlt_k B₁ hB₁B rfl (le_of_lt hU₁_lt) (fun _ => hU₁_lt)
  refine hreach (B \ ∅).card ∅ (Finset.empty_subset B) rfl ?_ ?_
  · simp [U, setOutN_empty]
  · intro h; exact absurd h Finset.not_nonempty_empty

private lemma card_filter_eq_sum {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.filter_insert, Finset.sum_insert ha]
    split_ifs <;> simp [Finset.card_insert_of_notMem, ha, ih, Nat.add_comm]

/-- In an oriented graph, twice the number of arcs inside any subset `W` is at most `|W|*(|W|-1)`. -/
private lemma two_mul_sum_outN_inter_le {D : Digraph V} (hD : IsOriented D) (W : Finset V) :
    2 * ∑ u ∈ W, (outN D u ∩ W).card ≤ W.card * (W.card - 1) := by
  classical
  let E : Finset (V × V) := (W ×ˢ W).filter fun p => D.Adj p.1 p.2
  let Erev : Finset (V × V) := E.image Prod.swap
  let Off : Finset (V × V) := (W ×ˢ W).filter fun p => p.1 ≠ p.2
  have hsum : ∑ u ∈ W, (outN D u ∩ W).card = E.card := by
    rw [card_filter_eq_sum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro u _
    have hfilt : outN D u ∩ W = W.filter (fun v => D.Adj u v) := by
      ext v
      simp only [Finset.mem_inter, mem_outN, Finset.mem_filter, and_comm]
    rw [hfilt, card_filter_eq_sum]
  have hE_sub : E ⊆ Off := by
    intro ⟨u, v⟩ hp
    simp only [E, Off, Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨hp.1, ?_⟩
    intro heq
    subst heq
    exact hD.1 u hp.2
  have hErev_sub : Erev ⊆ Off := by
    intro ⟨u, v⟩ hp
    simp only [Erev, E, Off, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, hswap⟩ := hp
    have h1 : b = u := (Prod.mk.inj hswap).1
    have h2 : a = v := (Prod.mk.inj hswap).2
    subst h1; subst h2
    refine ⟨⟨hb, ha⟩, ?_⟩
    intro heq
    subst heq
    exact hD.1 b hab
  have hdisj : Disjoint E Erev := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [E, Erev, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at h1 h2
    obtain ⟨⟨a, b⟩, ⟨_, hab⟩, hswap⟩ := h2
    have h1' : b = u := (Prod.mk.inj hswap).1
    have h2' : a = v := (Prod.mk.inj hswap).2
    subst h1'; subst h2'
    exact hD.2 a b hab h1.2
  have hcard_rev : Erev.card = E.card :=
    Finset.card_image_of_injective E Prod.swap_injective
  have hcard_union : (E ∪ Erev).card ≤ Off.card :=
    Finset.card_le_card (Finset.union_subset hE_sub hErev_sub)
  rw [Finset.card_union_of_disjoint hdisj, hcard_rev] at hcard_union
  have hOff_card : Off.card = W.card * (W.card - 1) := by
    have hdiag : (W ×ˢ W) \ Off = W.image (fun u => (u, u)) := by
      ext ⟨u, v⟩
      simp only [Off, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Prod.mk.injEq, not_and, not_not]
      constructor
      · rintro ⟨⟨hu, hv⟩, h⟩
        exact ⟨u, hu, rfl, h ⟨hu, hv⟩⟩
      · rintro ⟨a, ha, rfl, rfl⟩
        exact ⟨⟨ha, ha⟩, fun _ => rfl⟩
    have hOff_sub : Off ⊆ W ×ˢ W := Finset.filter_subset _ _
    have h1 := Finset.card_sdiff_add_card_eq_card hOff_sub
    rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_product] at h1
    rcases Nat.eq_zero_or_pos W.card with hw | hw
    · simp [hw] at h1 ⊢; omega
    · have : W.card * W.card = W.card + W.card * (W.card - 1) := by
        cases hc : W.card with
        | zero => omega
        | succ n => simp [Nat.mul_succ, Nat.add_comm]
      omega
  rw [hsum]
  omega

/-- Key counting inequality around a minimum-outdegree vertex `v` in an oriented graph `D`. -/
private lemma min_outdeg_counting {D : Digraph V} (hD : IsOriented D) (v : V)
    (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card) :
    let X := outN D v
    let Y := secondOutN D v
    let C := setOutN D Y \ X
    2 * (X.card * (X.card + Y.card)) ≤
      (X.card + Y.card) * (X.card + Y.card - 1) + 2 * ∑ y ∈ Y, (outN D y ∩ C).card := by
  classical
  intro X Y C
  have hdisjXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro w hwX hwY
    exact (mem_secondOutN.mp hwY).2.1 (mem_outN.mp hwX)
  have hXY_card : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hdisjXY
  have hX_sub : ∀ u ∈ X, outN D u ⊆ X ∪ Y := by
    intro u hu w hw
    rw [mem_outN] at hu hw
    by_cases hvw : D.Adj v w
    · exact Finset.mem_union_left _ (mem_outN.mpr hvw)
    · refine Finset.mem_union_right _ (mem_secondOutN.mpr ⟨?_, hvw, u, hu, hw⟩)
      intro heq
      subst heq
      exact hD.2 w u hu hw
  have hY_sub : ∀ y ∈ Y, outN D y ⊆ (X ∪ Y) ∪ C := by
    intro y hy w hw
    rw [mem_outN] at hw
    by_cases hwXY : w ∈ X ∪ Y
    · exact Finset.mem_union_left _ hwXY
    · rw [Finset.mem_union, not_or] at hwXY
      exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨mem_setOutN.mpr ⟨hwXY.2, y, hy, hw⟩, hwXY.1⟩)
  have hdisj_XY_C : Disjoint (X ∪ Y) C := by
    rw [Finset.disjoint_left]
    intro w hwXY hwC
    rw [Finset.mem_sdiff] at hwC
    rcases Finset.mem_union.mp hwXY with hwX | hwY
    · exact hwC.2 hwX
    · exact (mem_setOutN.mp hwC.1).1 hwY
  have hsum_lower : X.card * (X.card + Y.card) ≤ ∑ u ∈ X ∪ Y, (outN D u).card := by
    calc X.card * (X.card + Y.card)
        = (X ∪ Y).card * X.card := by rw [hXY_card, Nat.mul_comm]
      _ = ∑ _u ∈ X ∪ Y, X.card := by simp [Finset.sum_const]
      _ ≤ ∑ u ∈ X ∪ Y, (outN D u).card := Finset.sum_le_sum fun u _ => hmin_v u
  have hsum_split : ∑ u ∈ X ∪ Y, (outN D u).card =
      ∑ u ∈ X ∪ Y, (outN D u ∩ (X ∪ Y)).card + ∑ y ∈ Y, (outN D y ∩ C).card := by
    rw [Finset.sum_union hdisjXY, Finset.sum_union hdisjXY]
    have h1 : ∑ u ∈ X, (outN D u).card = ∑ u ∈ X, (outN D u ∩ (X ∪ Y)).card := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.inter_eq_left.mpr (hX_sub u hu)]
    have h2 : ∑ y ∈ Y, (outN D y).card =
        ∑ y ∈ Y, (outN D y ∩ (X ∪ Y)).card + ∑ y ∈ Y, (outN D y ∩ C).card := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      have hunion : outN D y = (outN D y ∩ (X ∪ Y)) ∪ (outN D y ∩ C) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hY_sub y hy)]
      have hdisj_y : Disjoint (outN D y ∩ (X ∪ Y)) (outN D y ∩ C) :=
        hdisj_XY_C.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_union_of_disjoint hdisj_y, ← hunion]
    omega
  have hedges := two_mul_sum_outN_inter_le hD (X ∪ Y)
  rw [hXY_card] at hedges
  omega

end Helpers

/--
**Chen–Shen–Yuster (2003): a constant-factor version.**

Every oriented graph has a vertex $v$ with $|N^{++}(v)| \ge \gamma\,|N^{+}(v)|$, where
$\gamma = 0.657\ldots$ is the unique real root of $2x^3 + x^2 - 1 = 0$.

*Reference:* [CSY03].
-/
theorem seymour_second_neighborhood_conjecture.variants.chen_shen_yuster
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : IsOriented D) (γ : ℝ) (hγ : 2 * γ ^ 3 + γ ^ 2 - 1 = 0) (hγ₀ : 0 < γ) :
    ∃ v, γ * (outNeighbors D v).card ≤ (secondOutNeighbors D v).card := by
  classical
  by_contra hcontra
  push Not at hcontra
  have hCE : IsMuCE D γ := by
    intro v
    rw [outN_eq_outNeighbors, secondOutN_eq_secondOutNeighbors]
    exact hcontra v
  obtain ⟨D₀, hD₀, _, hCE₀, hmin₀⟩ := exists_minEdgeMuCE hD hCE
  -- Pick a vertex `v` of minimum out-degree in `D₀`.
  obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image Finset.univ (fun u => (outN D₀ u).card)
    Finset.univ_nonempty
  have hmin_v : ∀ u : V, (outN D₀ v).card ≤ (outN D₀ u).card := fun u => hv_min u (Finset.mem_univ u)
  let X := outN D₀ v
  let Y := secondOutN D₀ v
  let C := setOutN D₀ Y \ X
  have hcount := min_outdeg_counting hD₀ v hmin_v
  have hYC_sum : ∑ y ∈ Y, (outN D₀ y ∩ C).card ≤ Y.card * C.card := by
    calc ∑ y ∈ Y, (outN D₀ y ∩ C).card
        ≤ ∑ _y ∈ Y, C.card := Finset.sum_le_sum fun y _ => Finset.card_le_card Finset.inter_subset_right
      _ = Y.card * C.card := by simp [Finset.sum_const]
  have hlem4 := (csy_lemma4 hCE₀ hmin₀ X).1
  rw [setOutN_outN_eq_secondOutN hD₀ v] at hlem4
  have hX_pos : 0 < X.card := by
    by_contra h0
    have hX0 : X.card = 0 := Nat.eq_zero_of_not_pos h0
    have hcv := hCE₀ v
    simp only [X] at hX0
    rw [hX0] at hcv
    simp only [Nat.cast_zero, mul_zero] at hcv
    have : (0 : ℝ) ≤ ((secondOutN D₀ v).card : ℝ) := Nat.cast_nonneg _
    linarith
  have hY_lt : (Y.card : ℝ) < γ * (X.card : ℝ) := hCE₀ v
  have hC_le : (C.card : ℝ) ≤ γ * (Y.card : ℝ) := hlem4
  have hcount_real :
      2 * ((X.card : ℝ) * ((X.card : ℝ) + (Y.card : ℝ))) ≤
        ((X.card : ℝ) + (Y.card : ℝ)) * ((X.card : ℝ) + (Y.card : ℝ) - 1) +
        2 * ((Y.card : ℝ) * (C.card : ℝ)) := by
    have hcount' : 2 * (X.card * (X.card + Y.card)) ≤
        (X.card + Y.card) * (X.card + Y.card - 1) + 2 * ∑ y ∈ Y, (outN D₀ y ∩ C).card := hcount
    have hnat : 2 * (X.card * (X.card + Y.card)) ≤
        (X.card + Y.card) * (X.card + Y.card - 1) + 2 * (Y.card * C.card) := by omega
    have hge1 : 1 ≤ X.card + Y.card := by omega
    have hcast : ((2 * (X.card * (X.card + Y.card)) : ℕ) : ℝ) ≤
        (((X.card + Y.card) * (X.card + Y.card - 1) + 2 * (Y.card * C.card) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hge1] at hcast
    exact hcast
  have hx_pos_r : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX_pos
  have hy_nonneg : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
  have hγ_pos : 0 < 2 * γ + 1 := by linarith
  have hY_sq_lt : (Y.card : ℝ) ^ 2 < γ ^ 2 * (X.card : ℝ) ^ 2 := by
    nlinarith
  have hYC_mul : (Y.card : ℝ) * (C.card : ℝ) ≤ γ * (Y.card : ℝ) ^ 2 := by
    nlinarith
  have hpoly : (2 * γ + 1) * (γ ^ 2 * (X.card : ℝ) ^ 2) = (X.card : ℝ) ^ 2 := by
    have : (2 * γ + 1) * γ ^ 2 = 1 := by linarith
    calc (2 * γ + 1) * (γ ^ 2 * (X.card : ℝ) ^ 2)
        = ((2 * γ + 1) * γ ^ 2) * (X.card : ℝ) ^ 2 := by ring
      _ = 1 * (X.card : ℝ) ^ 2 := by rw [this]
      _ = (X.card : ℝ) ^ 2 := one_mul _
  nlinarith

section MinOutdegHelpers

private noncomputable def arcCount (D : Digraph V) (A B : Finset V) : ℕ :=
  ∑ a ∈ A, (outN D a ∩ B).card

private noncomputable def nonEdgeCount (D : Digraph V) (A B : Finset V) : ℕ :=
  letI := Classical.decRel D.Adj
  ∑ a ∈ A, (B.filter fun b => b ≠ a ∧ ¬ D.Adj a b ∧ ¬ D.Adj b a).card

private lemma arcCount_union_left (D : Digraph V) {A₁ A₂ : Finset V} (h : Disjoint A₁ A₂)
    (B : Finset V) : arcCount D (A₁ ∪ A₂) B = arcCount D A₁ B + arcCount D A₂ B :=
  Finset.sum_union h

private lemma arcCount_union_right (D : Digraph V) (A : Finset V) {B₁ B₂ : Finset V}
    (h : Disjoint B₁ B₂) : arcCount D A (B₁ ∪ B₂) = arcCount D A B₁ + arcCount D A B₂ := by
  unfold arcCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.inter_union_distrib_left]
  exact Finset.card_union_of_disjoint (h.mono Finset.inter_subset_right Finset.inter_subset_right)

private lemma arcCount_le_mul (D : Digraph V) (A B : Finset V) :
    arcCount D A B ≤ A.card * B.card := by
  calc arcCount D A B
      ≤ ∑ _a ∈ A, B.card := Finset.sum_le_sum fun a _ => Finset.card_le_card Finset.inter_subset_right
    _ = A.card * B.card := by simp [Finset.sum_const]

private lemma arcCount_eq_sum_in (D : Digraph V) (A B : Finset V) :
    letI := Classical.decRel D.Adj
    arcCount D A B = ∑ b ∈ B, (A.filter fun a => D.Adj a b).card := by
  classical
  unfold arcCount
  have h1 : ∀ a ∈ A, (outN D a ∩ B).card = ∑ b ∈ B, if D.Adj a b then 1 else 0 := by
    intro a _
    have hf : outN D a ∩ B = B.filter (fun b => D.Adj a b) := by
      ext b; simp only [Finset.mem_inter, mem_outN, Finset.mem_filter, and_comm]
    rw [hf, card_filter_eq_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [card_filter_eq_sum]

omit [Fintype V] in
private lemma nonEdgeCount_symm (D : Digraph V) (A B : Finset V) :
    nonEdgeCount D A B = nonEdgeCount D B A := by
  classical
  unfold nonEdgeCount
  have h1 : ∀ a ∈ A,
      (B.filter fun b => b ≠ a ∧ ¬ D.Adj a b ∧ ¬ D.Adj b a).card =
        ∑ b ∈ B, if b ≠ a ∧ ¬ D.Adj a b ∧ ¬ D.Adj b a then 1 else 0 :=
    fun a _ => card_filter_eq_sum B _
  have h2 : ∀ b ∈ B,
      (A.filter fun a => a ≠ b ∧ ¬ D.Adj b a ∧ ¬ D.Adj a b).card =
        ∑ a ∈ A, if a ≠ b ∧ ¬ D.Adj b a ∧ ¬ D.Adj a b then 1 else 0 :=
    fun b _ => card_filter_eq_sum A _
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩

omit [Fintype V] in
private lemma nonEdgeCount_union_left (D : Digraph V) {A₁ A₂ : Finset V} (h : Disjoint A₁ A₂)
    (B : Finset V) : nonEdgeCount D (A₁ ∪ A₂) B = nonEdgeCount D A₁ B + nonEdgeCount D A₂ B :=
  Finset.sum_union h

omit [Fintype V] in
private lemma nonEdgeCount_union_right (D : Digraph V) (A : Finset V) {B₁ B₂ : Finset V}
    (h : Disjoint B₁ B₂) : nonEdgeCount D A (B₁ ∪ B₂) = nonEdgeCount D A B₁ + nonEdgeCount D A B₂ := by
  rw [nonEdgeCount_symm D A (B₁ ∪ B₂), nonEdgeCount_union_left D h A,
    nonEdgeCount_symm D B₁ A, nonEdgeCount_symm D B₂ A]

omit [Fintype V] in
private lemma nonEdgeCount_partition (D : Digraph V) {P Q : Finset V} (h : Disjoint P Q) :
    nonEdgeCount D (P ∪ Q) (P ∪ Q) =
      nonEdgeCount D P P + 2 * nonEdgeCount D P Q + nonEdgeCount D Q Q := by
  rw [nonEdgeCount_union_left D h, nonEdgeCount_union_right D P h,
    nonEdgeCount_union_right D Q h, nonEdgeCount_symm D Q P]
  omega

private lemma arcCount_add_arcCount_add_nonEdgeCount_disj {D : Digraph V} (hD : IsOriented D)
    {A B : Finset V} (hAB : Disjoint A B) :
    arcCount D A B + arcCount D B A + nonEdgeCount D A B = A.card * B.card := by
  classical
  have hBA : arcCount D B A = ∑ a ∈ A, (B.filter fun b => D.Adj b a).card :=
    arcCount_eq_sum_in D B A
  rw [hBA]
  unfold arcCount nonEdgeCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ a ∈ A,
      (outN D a ∩ B).card + (B.filter fun b => D.Adj b a).card +
        (B.filter fun b => b ≠ a ∧ ¬ D.Adj a b ∧ ¬ D.Adj b a).card = B.card := by
    intro a ha
    have h1 : outN D a ∩ B = B.filter fun b => D.Adj a b := by
      ext b; simp only [Finset.mem_inter, mem_outN, Finset.mem_filter, and_comm]
    rw [h1, card_filter_eq_sum, card_filter_eq_sum, card_filter_eq_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ b ∈ B, ((if D.Adj a b then 1 else 0) + (if D.Adj b a then 1 else 0) +
          (if b ≠ a ∧ ¬ D.Adj a b ∧ ¬ D.Adj b a then 1 else 0))
        = ∑ _b ∈ B, 1 := by
          apply Finset.sum_congr rfl
          intro b hb
          have hne : b ≠ a := fun heq => Finset.disjoint_left.mp hAB ha (heq ▸ hb)
          by_cases hab : D.Adj a b
          · have hba : ¬ D.Adj b a := hD.2 a b hab
            simp [hab, hba]
          · by_cases hba : D.Adj b a
            · simp [hab, hba]
            · simp [hne, hab, hba]
      _ = B.card := by simp
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.sum_const]

private lemma two_mul_arcCount_add_nonEdgeCount_self {D : Digraph V} (hD : IsOriented D)
    (W : Finset V) :
    2 * arcCount D W W + nonEdgeCount D W W = W.card * (W.card - 1) := by
  classical
  have hW_in : arcCount D W W = ∑ a ∈ W, (W.filter fun b => D.Adj b a).card :=
    arcCount_eq_sum_in D W W
  have h2 : 2 * arcCount D W W = arcCount D W W + arcCount D W W := by omega
  rw [h2]
  conv_lhs => arg 1; arg 2; rw [hW_in]
  unfold arcCount nonEdgeCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ a ∈ W,
      (outN D a ∩ W).card + (W.filter fun b => D.Adj b a).card +
        (W.filter fun b => b ≠ a ∧ ¬ D.Adj a b ∧ ¬ D.Adj b a).card = W.card - 1 := by
    intro a ha
    have h1 : outN D a ∩ W = W.filter fun b => D.Adj a b := by
      ext b; simp only [Finset.mem_inter, mem_outN, Finset.mem_filter, and_comm]
    rw [h1, card_filter_eq_sum, card_filter_eq_sum, card_filter_eq_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hsum : ∑ b ∈ W, ((if D.Adj a b then 1 else 0) + (if D.Adj b a then 1 else 0) +
          (if b ≠ a ∧ ¬ D.Adj a b ∧ ¬ D.Adj b a then 1 else 0)) =
        ∑ b ∈ W, if b ≠ a then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hne : b = a
      · subst hne; simp [hD.1 b]
      · by_cases hab : D.Adj a b
        · have hba : ¬ D.Adj b a := hD.2 a b hab
          simp [hne, hab, hba]
        · by_cases hba : D.Adj b a
          · simp [hne, hab, hba]
          · simp [hne, hab, hba]
    rw [hsum, ← card_filter_eq_sum]
    have herase : W.filter (fun b => b ≠ a) = W.erase a := by
      ext b; simp [Finset.mem_erase, and_comm]
    rw [herase, Finset.card_erase_of_mem ha]
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.sum_const]

private lemma arcCount_zero_of_no_adj {D : Digraph V} {A B : Finset V}
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬ D.Adj a b) : arcCount D A B = 0 := by
  unfold arcCount
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro b hb
  rw [Finset.mem_inter, mem_outN] at hb
  exact h a ha b hb.2 hb.1

omit [Fintype V] in
private lemma one_le_nonEdgeCount_of_mem {D : Digraph V} {A B : Finset V} {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) (hne : b ≠ a) (h1 : ¬ D.Adj a b) (h2 : ¬ D.Adj b a) :
    1 ≤ nonEdgeCount D A B := by
  classical
  unfold nonEdgeCount
  have hsingle := Finset.single_le_sum (f := fun x => (B.filter fun y => y ≠ x ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x).card)
    (fun _ _ => Nat.zero_le _) ha
  have hpos : 0 < (B.filter fun y => y ≠ a ∧ ¬ D.Adj a y ∧ ¬ D.Adj y a).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hne, h1, h2⟩⟩
  omega

private lemma one_le_arcCount_of_mem {D : Digraph V} {A B : Finset V} {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) (hab : D.Adj a b) : 1 ≤ arcCount D A B := by
  unfold arcCount
  have hsingle := Finset.single_le_sum (f := fun x => (outN D x ∩ B).card)
    (fun _ _ => Nat.zero_le _) ha
  have hpos : 0 < (outN D a ∩ B).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨mem_outN.mpr hab, hb⟩⟩
  omega

private noncomputable def slack (D : Digraph V) (δ : ℕ) (u : V) : ℕ :=
  (outN D u).card - δ

/-- Exact `X ∪ Y` accounting equations around a minimum-outdegree vertex `v`. -/
private lemma exact_XY_equations {D : Digraph V} (hD : IsOriented D) (v : V)
    (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card) :
    let X := outN D v
    let Y := secondOutN D v
    let C := setOutN D Y \ X
    let U := X ∪ Y
    let δ := X.card
    let K₂ := 2 * (∑ u ∈ U, slack D δ u) + nonEdgeCount D U U
    let KX₂ := 2 * (∑ u ∈ X, slack D δ u) + nonEdgeCount D X X + 2 * nonEdgeCount D X Y
    (Disjoint X Y) ∧
    (Disjoint U C) ∧
    (∀ u ∈ X, outN D u ⊆ U) ∧
    (∀ y ∈ Y, outN D y ⊆ U ∪ C) ∧
    (K₂ = KX₂ + 2 * (∑ y ∈ Y, slack D δ y) + nonEdgeCount D Y Y) ∧
    (2 * arcCount D Y C + Y.card * Y.card = δ * δ + δ + Y.card + K₂) ∧
    (2 * arcCount D Y X + KX₂ + δ * (δ + 1) = 2 * δ * Y.card) ∧
    (2 * arcCount D Y X + 2 * arcCount D Y C + Y.card * (Y.card - 1) =
      2 * δ * Y.card + 2 * (∑ y ∈ Y, slack D δ y) + nonEdgeCount D Y Y) := by
  classical
  intro X Y C U δ K₂ KX₂
  have hdisjXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro w hwX hwY
    exact (mem_secondOutN.mp hwY).2.1 (mem_outN.mp hwX)
  have hdisjUC : Disjoint U C := by
    rw [Finset.disjoint_left]
    intro w hwU hwC
    rw [Finset.mem_sdiff] at hwC
    rcases Finset.mem_union.mp hwU with hwX | hwY
    · exact hwC.2 hwX
    · exact (mem_setOutN.mp hwC.1).1 hwY
  have hX_sub : ∀ u ∈ X, outN D u ⊆ U := by
    intro u hu w hw
    rw [mem_outN] at hu hw
    by_cases hvw : D.Adj v w
    · exact Finset.mem_union_left _ (mem_outN.mpr hvw)
    · refine Finset.mem_union_right _ (mem_secondOutN.mpr ⟨?_, hvw, u, hu, hw⟩)
      intro heq; subst heq; exact hD.2 w u hu hw
  have hY_sub : ∀ y ∈ Y, outN D y ⊆ U ∪ C := by
    intro y hy w hw
    rw [mem_outN] at hw
    by_cases hwU : w ∈ U
    · exact Finset.mem_union_left _ hwU
    · rw [Finset.mem_union, not_or] at hwU
      exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨mem_setOutN.mpr ⟨hwU.2, y, hy, hw⟩, hwU.1⟩)
  have hK₂_split : K₂ = KX₂ + 2 * (∑ y ∈ Y, slack D δ y) + nonEdgeCount D Y Y := by
    dsimp only [K₂, KX₂, U]
    rw [Finset.sum_union hdisjXY, nonEdgeCount_partition D hdisjXY]
    omega
  have hsum_X : ∑ u ∈ X, (outN D u).card = δ * δ + ∑ u ∈ X, slack D δ u := by
    have h1 : ∀ u ∈ X, (outN D u).card = δ + slack D δ u := fun u _ => by
      have := hmin_v u; dsimp only [slack, δ, X]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp [Finset.sum_const, δ]
  have hsum_Y : ∑ y ∈ Y, (outN D y).card = Y.card * δ + ∑ y ∈ Y, slack D δ y := by
    have h1 : ∀ y ∈ Y, (outN D y).card = δ + slack D δ y := fun y _ => by
      have := hmin_v y; dsimp only [slack, δ, X]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp [Finset.sum_const]
  have hX_arcs : ∑ u ∈ X, (outN D u).card = arcCount D X X + arcCount D X Y := by
    rw [← arcCount_union_right D X hdisjXY]
    unfold arcCount
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.inter_eq_left.mpr (hX_sub u hu)]
  have hY_arcs : ∑ y ∈ Y, (outN D y).card = arcCount D Y X + arcCount D Y Y + arcCount D Y C := by
    rw [← arcCount_union_right D Y hdisjXY, ← arcCount_union_right D Y hdisjUC]
    unfold arcCount
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.inter_eq_left.mpr (hY_sub y hy)]
  have hXX : 2 * arcCount D X X + nonEdgeCount D X X = δ * (δ - 1) :=
    two_mul_arcCount_add_nonEdgeCount_self hD X
  have hYY := two_mul_arcCount_add_nonEdgeCount_self hD Y
  have hXY : arcCount D X Y + arcCount D Y X + nonEdgeCount D X Y = δ * Y.card :=
    arcCount_add_arcCount_add_nonEdgeCount_disj hD hdisjXY
  have heYX : 2 * arcCount D Y X + KX₂ + δ * (δ + 1) = 2 * δ * Y.card := by
    have hδ : δ * (δ - 1) + 2 * δ = δ * (δ + 1) ∨ δ = 0 := by
      cases hc : δ with
      | zero => right; rfl
      | succ n => left; simp only [Nat.add_sub_cancel]; ring
    rcases hδ with hδ | hδ
    · dsimp only [KX₂]
      linarith
    · have hX0 : X.card = 0 := hδ
      have hX_e : X = ∅ := Finset.card_eq_zero.mp hX0
      have hY_e : Y = ∅ := by
        ext w; simp only [Y, mem_secondOutN, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, u, hvu, _⟩
        exact Finset.notMem_empty u (hX_e ▸ mem_outN.mpr hvu)
      simp [KX₂, hX_e, hY_e, hδ, arcCount, nonEdgeCount]
  have heYXYC : 2 * arcCount D Y X + 2 * arcCount D Y C + Y.card * (Y.card - 1) =
      2 * δ * Y.card + 2 * (∑ y ∈ Y, slack D δ y) + nonEdgeCount D Y Y := by
    have hcomm : Y.card * δ = δ * Y.card := Nat.mul_comm _ _
    linarith
  have heYC : 2 * arcCount D Y C + Y.card * Y.card = δ * δ + δ + Y.card + K₂ := by
    have hy : Y.card * (Y.card - 1) + Y.card = Y.card * Y.card := by
      cases hc : Y.card with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; ring
    have hd : δ * (δ + 1) = δ * δ + δ := by ring
    linarith
  exact ⟨hdisjXY, hdisjUC, hX_sub, hY_sub, hK₂_split, heYC, heYX, heYXYC⟩

/--
**Master `R_x` identity (exact in `ℕ`):**
For any `x ∈ X`, partition `U = X ∪ Y` into `Q = {x} ∪ N⁺(x)`, `S = N⁺⁺(x) ∩ U`, and `R = U \ (Q ∪ S)`.
Since no vertex of `Q` has an arc to `R`, `K₂` decomposes exactly in terms of `R`, `S`, and `U \ R`.
-/
private lemma exact_Rx_identity {D : Digraph V} (hD : IsOriented D) (v : V)
    (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    {x : V} (hx : x ∈ outN D v) :
    let X := outN D v
    let Y := secondOutN D v
    let C := setOutN D Y \ X
    let U := X ∪ Y
    let δ := X.card
    let Q := insert x (outN D x)
    let S := secondOutN D x ∩ U
    let R := U \ (Q ∪ S)
    let K₂ := 2 * (∑ u ∈ U, slack D δ u) + nonEdgeCount D U U
    let KX₂ := 2 * (∑ u ∈ X, slack D δ u) + nonEdgeCount D X X + 2 * nonEdgeCount D X Y
    (Q ⊆ U) ∧ (Q.card = 1 + (outN D x).card) ∧ (Disjoint Q S) ∧
    (U.card = Q.card + S.card + R.card) ∧
    (∀ w ∈ R, ∀ q ∈ Q, ¬ D.Adj q w) ∧
    (K₂ = 2 * (∑ u ∈ U \ R, slack D δ u)
        + 2 * R.card * (1 + slack D δ x)
        + R.card * (R.card - 1)
        + 2 * arcCount D R S
        + 2 * arcCount D R C
        + 2 * nonEdgeCount D R S
        + nonEdgeCount D (U \ R) (U \ R)) ∧
    (R ⊆ X →
      KX₂ = 2 * (∑ u ∈ X \ R, slack D δ u)
          + 2 * R.card * (1 + slack D δ x)
          + R.card * (R.card - 1)
          + 2 * arcCount D R S
          + 2 * nonEdgeCount D R S
          + nonEdgeCount D (X \ R) (X \ R)
          + 2 * nonEdgeCount D (X \ R) Y) := by
  classical
  intro X Y C U δ Q S R K₂ KX₂
  obtain ⟨hdisjXY, hdisjUC, hX_sub, hY_sub, hK₂_split, _, _, _⟩ := exact_XY_equations hD v hmin_v
  have hQ_sub : Q ⊆ U :=
    Finset.insert_subset (Finset.mem_union_left _ hx) (hX_sub x hx)
  have hx_not_out : x ∉ outN D x := fun h => hD.1 x (mem_outN.mp h)
  have hQ_card : Q.card = 1 + (outN D x).card := by
    rw [Finset.card_insert_of_notMem hx_not_out, Nat.add_comm]
  have hdisjQS : Disjoint Q S := by
    rw [Finset.disjoint_left]
    intro w hwQ hwS
    have hsec := mem_secondOutN.mp (Finset.mem_inter.mp hwS).1
    rcases Finset.mem_insert.mp hwQ with rfl | hwout
    · exact hsec.1 rfl
    · exact hsec.2.1 (mem_outN.mp hwout)
  have hQS_sub : Q ∪ S ⊆ U := Finset.union_subset hQ_sub Finset.inter_subset_right
  have hR_sub : R ⊆ U := Finset.sdiff_subset
  have hU_sdiff_R : U \ R = Q ∪ S := by
    ext w
    simp only [R, Finset.mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hwU, h⟩ => h hwU, fun hwQS => ⟨hQS_sub hwQS, fun _ => hwQS⟩⟩
  have hU_card : U.card = Q.card + S.card + R.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hQS_sub
    have h2 := Finset.card_union_of_disjoint hdisjQS
    change R.card + (Q ∪ S).card = U.card at h1
    omega
  have hno_QR : ∀ w ∈ R, ∀ q ∈ Q, ¬ D.Adj q w := by
    intro w hwR q hqQ hqw
    have hwU : w ∈ U := (Finset.mem_sdiff.mp hwR).1
    have hw_notQS : w ∉ Q ∪ S := (Finset.mem_sdiff.mp hwR).2
    have hw_notQ : w ∉ Q := fun h => hw_notQS (Finset.mem_union_left _ h)
    have hwx : w ≠ x := fun h => hw_notQ (h ▸ Finset.mem_insert_self x _)
    have hnot_xw : ¬ D.Adj x w := fun h => hw_notQ (Finset.mem_insert_of_mem (mem_outN.mpr h))
    rcases Finset.mem_insert.mp hqQ with rfl | hqout
    · exact hnot_xw hqw
    · exact hw_notQS (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨mem_secondOutN.mpr ⟨hwx, hnot_xw, q, mem_outN.mp hqout, hqw⟩, hwU⟩))
  have hdisj_UR_R : Disjoint (U \ R) R := Finset.sdiff_disjoint
  have hUR_union_R : (U \ R) ∪ R = U := Finset.sdiff_union_of_subset hR_sub
  have hdisj_QR : Disjoint Q R := by
    rw [Finset.disjoint_left]
    intro w hwQ hwR
    exact (Finset.mem_sdiff.mp hwR).2 (Finset.mem_union_left _ hwQ)
  have hdisj_SR : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro w hwS hwR
    exact (Finset.mem_sdiff.mp hwR).2 (Finset.mem_union_right _ hwS)
  have hQR_zero : arcCount D Q R = 0 := arcCount_zero_of_no_adj fun q hq w hw => hno_QR w hw q hq
  have hRQ_add := arcCount_add_arcCount_add_nonEdgeCount_disj hD hdisj_QR.symm
  rw [hQR_zero, Nat.add_zero] at hRQ_add
  have hRR := two_mul_arcCount_add_nonEdgeCount_self hD R
  -- Split `∑ w ∈ R, (outN D w).card` across `Q ∪ S ∪ R ∪ C`.
  have hR_out : ∀ w ∈ R, outN D w ⊆ U ∪ C := by
    intro w hw
    rcases Finset.mem_union.mp (hR_sub hw) with hwX | hwY
    · exact Finset.Subset.trans (hX_sub w hwX) Finset.subset_union_left
    · exact hY_sub w hwY
  have hR_sum_out : ∑ w ∈ R, (outN D w).card =
      arcCount D R Q + arcCount D R S + arcCount D R R + arcCount D R C := by
    have hdisj_QSR : Disjoint (Q ∪ S) R := by rw [← hU_sdiff_R]; exact hdisj_UR_R
    rw [← arcCount_union_right D R hdisjQS, ← arcCount_union_right D R hdisj_QSR,
      ← hU_sdiff_R, hUR_union_R, ← arcCount_union_right D R hdisjUC]
    unfold arcCount
    apply Finset.sum_congr rfl
    intro w hw
    rw [Finset.inter_eq_left.mpr (hR_out w hw)]
  have hR_slack : ∑ w ∈ R, (outN D w).card = R.card * δ + ∑ w ∈ R, slack D δ w := by
    have h1 : ∀ w ∈ R, (outN D w).card = δ + slack D δ w := fun w _ => by
      have := hmin_v w; dsimp only [slack, δ, X]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp [Finset.sum_const]
  have hx_deg : (outN D x).card = δ + slack D δ x := by
    have := hmin_v x; dsimp only [slack, δ, X]; omega
  have hRQ_mul : R.card * Q.card = R.card * δ + R.card * (1 + slack D δ x) := by
    rw [hQ_card, hx_deg]; ring
  have hK₂_eq : K₂ = 2 * (∑ u ∈ U \ R, slack D δ u)
      + 2 * R.card * (1 + slack D δ x)
      + R.card * (R.card - 1)
      + 2 * arcCount D R S
      + 2 * arcCount D R C
      + 2 * nonEdgeCount D R S
      + nonEdgeCount D (U \ R) (U \ R) := by
    have hK₂_unfold : K₂ = 2 * (∑ u ∈ U \ R, slack D δ u) + 2 * (∑ w ∈ R, slack D δ w)
        + nonEdgeCount D (U \ R) (U \ R) + 2 * nonEdgeCount D R Q + 2 * nonEdgeCount D R S
        + nonEdgeCount D R R := by
      dsimp only [K₂]
      conv_lhs => rw [← hUR_union_R]
      rw [Finset.sum_union hdisj_UR_R, nonEdgeCount_partition D hdisj_UR_R,
        nonEdgeCount_symm D (U \ R) R, hU_sdiff_R, nonEdgeCount_union_right D R hdisjQS,
        ← hU_sdiff_R]
      omega
    have hmul2 : 2 * (R.card * (1 + slack D δ x)) = 2 * R.card * (1 + slack D δ x) := by ring
    linarith [hK₂_unfold, hRQ_add, hRQ_mul, hRR, hR_sum_out, hR_slack, hmul2]
  have hKX₂_eq : R ⊆ X →
      KX₂ = 2 * (∑ u ∈ X \ R, slack D δ u)
          + 2 * R.card * (1 + slack D δ x)
          + R.card * (R.card - 1)
          + 2 * arcCount D R S
          + 2 * nonEdgeCount D R S
          + nonEdgeCount D (X \ R) (X \ R)
          + 2 * nonEdgeCount D (X \ R) Y := by
    intro hRX
    have hdisj_XR_Y : Disjoint (X \ R) Y :=
      hdisjXY.mono_left Finset.sdiff_subset
    have hUR_eq : U \ R = (X \ R) ∪ Y := by
      ext w
      simp only [U, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hwX | hwY, hwR⟩
        · exact Or.inl ⟨hwX, hwR⟩
        · exact Or.inr hwY
      · rintro (⟨hwX, hwR⟩ | hwY)
        · exact ⟨Or.inl hwX, hwR⟩
        · exact ⟨Or.inr hwY, fun hwR => Finset.disjoint_left.mp hdisjXY (hRX hwR) hwY⟩
    have hRC_zero : arcCount D R C = 0 := by
      apply arcCount_zero_of_no_adj
      intro w hw c hc hwc
      have hwX : w ∈ X := hRX hw
      have hcU : c ∈ U := hX_sub w hwX (mem_outN.mpr hwc)
      exact Finset.disjoint_left.mp hdisjUC hcU hc
    have hK₂_s : K₂ = KX₂ + 2 * (∑ y ∈ Y, slack D δ y) + nonEdgeCount D Y Y := hK₂_split
    rw [hK₂_s, hUR_eq, Finset.sum_union hdisj_XR_Y,
      nonEdgeCount_partition D hdisj_XR_Y, hRC_zero] at hK₂_eq
    omega
  exact ⟨hQ_sub, hQ_card, hdisjQS, hU_card, hno_QR, hK₂_eq, hKX₂_eq⟩

/-- Second out-neighbourhood of `a` inside the induced subgraph on `A`. -/
private noncomputable def secondOutNIn (D : Digraph V) (A : Finset V) (a : V) : Finset V :=
  letI := Classical.decRel D.Adj
  A.filter fun w => w ≠ a ∧ ¬ D.Adj a w ∧ ∃ u ∈ A, D.Adj a u ∧ D.Adj u w

/--
**Lemma S (Induced Seymour vertex in any subset `A` with an outgoing arc):**
In a minimum-edge `1`-counterexample `D`, for any subset `A ⊆ V` with `(setOutN D A).Nonempty`,
there exists `a₀ ∈ A` that is a Seymour vertex of `D[A]`. Moreover, letting `P = N⁺(a₀) \ A`,
we have `1 + 2 * |N⁺(a₀) ∩ A| ≤ |A|`, `P` is nonempty, and `|N⁺⁺(a₀) \ A| < |P|`.
-/
private lemma induced_seymour_vertex {D : Digraph V} (hD : IsOriented D)
    (hCE : IsMuCE D 1)
    (hmin : ∀ H : Digraph V, IsSubgraph H D → edgeCount H < edgeCount D → ¬ IsMuCE H 1)
    (A : Finset V) (hA_out : (setOutN D A).Nonempty) :
    ∃ a₀ ∈ A,
      (outN D a₀ ∩ A).card ≤ (secondOutNIn D A a₀).card ∧
      1 + 2 * (outN D a₀ ∩ A).card ≤ A.card ∧
      (outN D a₀ \ A).Nonempty ∧
      (secondOutN D a₀ \ A).card < (outN D a₀ \ A).card := by
  classical
  obtain ⟨b₀, hb₀⟩ := hA_out
  obtain ⟨hb₀_notA, s₀, hs₀A, hs₀b₀⟩ := mem_setOutN.mp hb₀
  let H : Digraph V :=
    { Adj := fun u v => D.Adj u v ∧ ¬ (u ∈ A ∧ v ∉ A) }
  have hHD : IsSubgraph H D := fun _ _ h => h.1
  have hlt : edgeCount H < edgeCount D :=
    edgeCount_lt_of_isSubgraph hHD hs₀b₀ (fun h => h.2 ⟨hs₀A, hb₀_notA⟩)
  have hnotCE : ¬ IsMuCE H 1 := hmin H hHD hlt
  unfold IsMuCE at hnotCE
  push Not at hnotCE
  obtain ⟨a₀, ha₀_ineq⟩ := hnotCE
  have ha₀A : a₀ ∈ A := by
    by_contra ha₀_notA
    have hout : outN H a₀ = outN D a₀ := by
      ext w; simp only [mem_outN, H]
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => ha₀_notA h'.1⟩⟩
    have hsec : secondOutN H a₀ ⊆ secondOutN D a₀ := by
      intro w hw
      rw [mem_secondOutN] at hw ⊢
      refine ⟨hw.1, fun hD => hw.2.1 ⟨hD, fun h' => ha₀_notA h'.1⟩, ?_⟩
      obtain ⟨u, hu1, hu2⟩ := hw.2.2
      exact ⟨u, hu1.1, hu2.1⟩
    have hcard_le : ((secondOutN H a₀).card : ℝ) ≤ ((secondOutN D a₀).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsec
    have hce := hCE a₀
    rw [hout] at ha₀_ineq
    linarith
  have houtH : outN H a₀ = outN D a₀ ∩ A := by
    ext w
    simp only [mem_outN, Finset.mem_inter, H]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hwA
      exact h2 ⟨ha₀A, hwA⟩
    · rintro ⟨h1, hwA⟩
      exact ⟨h1, fun h => h.2 hwA⟩
  have hsecH : secondOutN H a₀ = secondOutNIn D A a₀ := by
    ext w
    simp only [mem_secondOutN, secondOutNIn, Finset.mem_filter, H]
    constructor
    · rintro ⟨hne, hnotH, u, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have huA : u ∈ A := by by_contra hu; exact h2 ⟨ha₀A, hu⟩
      have hwA : w ∈ A := by by_contra hw; exact h4 ⟨huA, hw⟩
      exact ⟨hwA, hne, fun hD => hnotH ⟨hD, fun h => h.2 hwA⟩, u, huA, h1, h3⟩
    · rintro ⟨hwA, hne, hnotD, u, huA, h1, h3⟩
      exact ⟨hne, fun h => hnotD h.1, u, ⟨h1, fun h => h.2 huA⟩, ⟨h3, fun h => h.2 hwA⟩⟩
  rw [houtH, hsecH, one_mul] at ha₀_ineq
  have hseymourA : (outN D a₀ ∩ A).card ≤ (secondOutNIn D A a₀).card := by
    exact_mod_cast ha₀_ineq
  have h12 : 1 + 2 * (outN D a₀ ∩ A).card ≤ A.card := by
    have hsub : insert a₀ ((outN D a₀ ∩ A) ∪ secondOutNIn D A a₀) ⊆ A := by
      refine Finset.insert_subset ha₀A (Finset.union_subset Finset.inter_subset_right ?_)
      intro w hw; exact (Finset.mem_filter.mp hw).1
    have hdisj1 : Disjoint (outN D a₀ ∩ A) (secondOutNIn D A a₀) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_filter.mp hw2).2.2.1 (mem_outN.mp (Finset.mem_inter.mp hw1).1)
    have hnot_in : a₀ ∉ (outN D a₀ ∩ A) ∪ secondOutNIn D A a₀ := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hD.1 a₀ (mem_outN.mp (Finset.mem_inter.mp h1).1)
      · exact (Finset.mem_filter.mp h2).2.1 rfl
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot_in, Finset.card_union_of_disjoint hdisj1] at hcard
    omega
  have hce_nat : (secondOutN D a₀).card < (outN D a₀).card := by
    have h := hCE a₀
    rw [one_mul] at h
    exact_mod_cast h
  have hsecA_sub : secondOutNIn D A a₀ ⊆ secondOutN D a₀ ∩ A := by
    intro w hw
    obtain ⟨hwA, hne, hnotD, u, _, h1, h2⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_inter.mpr ⟨mem_secondOutN.mpr ⟨hne, hnotD, u, h1, h2⟩, hwA⟩
  have hout_split : (outN D a₀).card = (outN D a₀ ∩ A).card + (outN D a₀ \ A).card := by
    have h := Finset.card_sdiff_add_card_inter (outN D a₀) A
    omega
  have hsec_split : (secondOutN D a₀).card = (secondOutN D a₀ ∩ A).card + (secondOutN D a₀ \ A).card := by
    have h := Finset.card_sdiff_add_card_inter (secondOutN D a₀) A
    omega
  have hsecA_le : (secondOutNIn D A a₀).card ≤ (secondOutN D a₀ ∩ A).card :=
    Finset.card_le_card hsecA_sub
  have hP_lt : (secondOutN D a₀ \ A).card < (outN D a₀ \ A).card := by omega
  have hP_ne : (outN D a₀ \ A).Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨a₀, ha₀A, hseymourA, h12, hP_ne, hP_lt⟩

/-- `δ ≤ 4` is killed immediately by `csy_lemma4` at `μ = 1` + `exact_XY_equations`. -/
private lemma min_outdeg_ge_five {D : Digraph V} (hD : IsOriented D)
    (hCE : IsMuCE D 1)
    (hmin : ∀ H : Digraph V, IsSubgraph H D → edgeCount H < edgeCount D → ¬ IsMuCE H 1)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card) :
    5 ≤ (outN D v).card := by
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  have hY_lt : Y.card < X.card := by
    have h := hCE v; rw [one_mul] at h; exact_mod_cast h
  have hX_pos : 0 < X.card := by omega
  have hlem4 := csy_lemma4 hCE hmin X
  rw [setOutN_outN_eq_secondOutN hD v] at hlem4
  obtain ⟨_, _, _, _, _, heYC, _, _⟩ := exact_XY_equations hD v hmin_v
  change 2 * arcCount D Y C + Y.card * Y.card =
    X.card * X.card + X.card + Y.card + _ at heYC
  have hYC_le : arcCount D Y C ≤ Y.card * C.card := arcCount_le_mul D Y C
  rcases Nat.eq_zero_or_pos Y.card with hY0 | hYpos
  · have hC0 : C.card = 0 := by
      have h := hlem4.1
      rw [hY0] at h; simp at h
      exact Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr h)
    nlinarith
  · have hC_lt : C.card < Y.card := by
      have h := hlem4.2 (Finset.card_pos.mp hYpos)
      rw [one_mul] at h
      exact_mod_cast h
    have hineq : X.card * X.card + X.card + Y.card ≤ 2 * (Y.card * C.card) + Y.card * Y.card := by
      omega
    by_contra hlt5
    have hX4 : X.card ≤ 4 := by omega
    have hY3 : Y.card ≤ 3 := by omega
    have hC2 : C.card ≤ 2 := by omega
    nlinarith

/-- For any `x ∈ X`, `secondOutN D x` splits disjointly into `secondOutN D x ∩ U` and
`secondOutN D x ∩ C`. -/
private lemma secondOutN_card_split_UC {D : Digraph V} (hD : IsOriented D) (v : V)
    (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card) {x : V} (hx : x ∈ outN D v) :
    let X := outN D v
    let Y := secondOutN D v
    let C := setOutN D Y \ X
    let U := X ∪ Y
    (secondOutN D x).card = (secondOutN D x ∩ U).card + (secondOutN D x ∩ C).card := by
  intro X Y C U
  obtain ⟨_, hdisjUC, hX_sub, hY_sub, _, _, _, _⟩ := exact_XY_equations hD v hmin_v
  have hsub : secondOutN D x ⊆ U ∪ C := by
    intro w hw
    obtain ⟨_, _, u, hxu, huw⟩ := mem_secondOutN.mp hw
    have huU : u ∈ U := hX_sub x hx (mem_outN.mpr hxu)
    rcases Finset.mem_union.mp huU with huX | huY
    · exact Finset.mem_union_left _ (hX_sub u huX (mem_outN.mpr huw))
    · exact hY_sub u huY (mem_outN.mpr huw)
  have hunion : secondOutN D x = (secondOutN D x ∩ U) ∪ (secondOutN D x ∩ C) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  have hdisj : Disjoint (secondOutN D x ∩ U) (secondOutN D x ∩ C) :=
    hdisjUC.mono Finset.inter_subset_right Finset.inter_subset_right
  conv_lhs => rw [hunion]
  exact Finset.card_union_of_disjoint hdisj

/-- If `x ∈ X` has an arc to `y ∈ Y` and `y` has an arc to `c ∈ C`, then `c ∈ secondOutN D x`. -/
private lemma mem_secondOutN_of_YC {D : Digraph V} (hD : IsOriented D) (v : V)
    (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    {x y c : V} (hx : x ∈ outN D v) (_hy : y ∈ secondOutN D v)
    (hc : c ∈ setOutN D (secondOutN D v) \ outN D v)
    (hxy : D.Adj x y) (hyc : D.Adj y c) :
    c ∈ secondOutN D x := by
  obtain ⟨_, hdisjUC, hX_sub, _, _, _, _, _⟩ := exact_XY_equations hD v hmin_v
  refine mem_secondOutN.mpr ⟨?_, ?_, y, hxy, hyc⟩
  · intro heq; subst heq
    exact Finset.disjoint_left.mp hdisjUC (Finset.mem_union_left _ hx) hc
  · intro hxc
    exact Finset.disjoint_left.mp hdisjUC (hX_sub x hx (mem_outN.mpr hxc)) hc

/-- If `A ⊆ outN D x ∩ Y` is large enough relative to `arcCount D Y C`, then `C ⊆ secondOutN D x`. -/
private lemma C_subset_secondOutN_of_arcCount {D : Digraph V} (hD : IsOriented D) (v : V)
    (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    {x : V} (hx : x ∈ outN D v) {A : Finset V}
    (hAY : A ⊆ secondOutN D v) (hAx : A ⊆ outN D x)
    (hcnt : A.card * ((setOutN D (secondOutN D v) \ outN D v).card - 1) +
        (secondOutN D v \ A).card * (setOutN D (secondOutN D v) \ outN D v).card <
      arcCount D (secondOutN D v) (setOutN D (secondOutN D v) \ outN D v)) :
    setOutN D (secondOutN D v) \ outN D v ⊆ secondOutN D x := by
  classical
  set Y := secondOutN D v
  set C := setOutN D Y \ outN D v
  intro c hc
  by_contra hc_not
  have hno : ∀ y ∈ A, ¬ D.Adj y c := fun y hy hyc =>
    hc_not (mem_secondOutN_of_YC hD v hmin_v hx (hAY hy) hc (mem_outN.mp (hAx hy)) hyc)
  have hA_le : arcCount D A C ≤ A.card * (C.card - 1) := by
    calc arcCount D A C
        = ∑ y ∈ A, (outN D y ∩ C).card := rfl
      _ ≤ ∑ _y ∈ A, (C.erase c).card := by
          apply Finset.sum_le_sum
          intro y hy
          apply Finset.card_le_card
          intro w hw
          rw [Finset.mem_inter, mem_outN] at hw
          refine Finset.mem_erase.mpr ⟨?_, hw.2⟩
          rintro rfl
          exact hno y hy hw.1
      _ = A.card * (C.card - 1) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hc]
  have hYA_le : arcCount D (Y \ A) C ≤ (Y \ A).card * C.card := arcCount_le_mul D (Y \ A) C
  have hsplit : arcCount D Y C = arcCount D (Y \ A) C + arcCount D A C := by
    conv_lhs => rw [← Finset.sdiff_union_of_subset hAY]
    exact arcCount_union_left D Finset.sdiff_disjoint C
  omega

/-- If `Y ⊆ outN D x` (for `x ∈ X`), then `C ⊆ secondOutN D x`. -/
private lemma C_subset_secondOutN_of_Y_sub {D : Digraph V} (hD : IsOriented D) (v : V)
    (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    {x : V} (hx : x ∈ outN D v) (hYx : secondOutN D v ⊆ outN D x) :
    setOutN D (secondOutN D v) \ outN D v ⊆ secondOutN D x := by
  intro c hc
  obtain ⟨_, y, hyY, hyc⟩ := mem_setOutN.mp (Finset.mem_sdiff.mp hc).1
  exact mem_secondOutN_of_YC hD v hmin_v hx hyY hc (mem_outN.mp (hYx hyY)) hyc

omit [Fintype V] in
/-- If `nonEdgeCount D A B = 0`, any distinct `a ∈ A, b ∈ B` with `¬ D.Adj a b` satisfies `D.Adj b a`. -/
private lemma adj_of_nonEdgeCount_zero {D : Digraph V} {A B : Finset V}
    (h0 : nonEdgeCount D A B = 0) {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hne : b ≠ a)
    (hnot : ¬ D.Adj a b) : D.Adj b a := by
  by_contra hba
  have := one_le_nonEdgeCount_of_mem ha hb hne hnot hba
  omega

omit [DecidableEq V] in
/-- `slack D δ u = 0` gives `(outN D u).card = δ`. -/
private lemma card_outN_eq_of_slack_zero {D : Digraph V} {δ : ℕ} {u : V}
    (hle : δ ≤ (outN D u).card) (hs : slack D δ u = 0) : (outN D u).card = δ := by
  unfold slack at hs; omega

omit [Fintype V] in
/-- If `s.card = 2`, extract two distinct elements with `¬ D.Adj a₁ a₂` (oriented graph). -/
private lemma exists_pair_not_adj {D : Digraph V} (hD : IsOriented D) {s : Finset V}
    (hs : s.card = 2) : ∃ a₁ a₂, a₁ ≠ a₂ ∧ s = {a₁, a₂} ∧ ¬ D.Adj a₁ a₂ := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  by_cases h : D.Adj x y
  · exact ⟨y, x, hxy.symm, Finset.pair_comm x y, hD.2 x y h⟩
  · exact ⟨x, y, hxy, rfl, h⟩

/-- Reusable `d⁺(x) = 5` `R_x` tightness lemma for `δ = 5, |Y| = 4, |C| = 3`. -/
private lemma delta5_deg5_Rx {D : Digraph V} (hD : IsOriented D)
    (hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h5 : (outN D v).card = 5)
    (hY4 : (secondOutN D v).card = 4)
    (hC3 : (setOutN D (secondOutN D v) \ outN D v).card = 3)
    {x : V} (hx : x ∈ outN D v) (hx5 : (outN D x).card = 5)
    (hCsub : setOutN D (secondOutN D v) \ outN D v ⊆ secondOutN D x) :
    let X := outN D v
    let Y := secondOutN D v
    let C := setOutN D Y \ X
    let U := X ∪ Y
    let K₂ := 2 * (∑ u ∈ U, slack D X.card u) + nonEdgeCount D U U
    let Q := insert x (outN D x)
    let S := secondOutN D x ∩ U
    let R := U \ (Q ∪ S)
    R.card = 2 ∧ R ⊆ X ∧ K₂ = 6 ∧ arcCount D Y C = 12 ∧
    (∀ u ∈ U \ R, slack D 5 u = 0) ∧
    arcCount D R S = 0 ∧ nonEdgeCount D R S = 0 ∧ nonEdgeCount D (U \ R) (U \ R) = 0 := by
  classical
  intro X Y C U K₂ Q S R
  obtain ⟨hdisjXY, _, _, _, _, heYC, _, _⟩ := exact_XY_equations hD v hmin_v
  have heYC' : 2 * arcCount D Y C + Y.card * Y.card = X.card * X.card + X.card + Y.card + K₂ := heYC
  rw [h5, hY4] at heYC'
  have hYC_le : arcCount D Y C ≤ 12 := by
    have := arcCount_le_mul D Y C; rw [hY4, hC3] at this; exact this
  have hK₂_le6 : K₂ ≤ 6 := by omega
  have hU_card : U.card = 9 := by rw [Finset.card_union_of_disjoint hdisjXY, h5, hY4]
  have h_yC_ge : ∀ y ∈ Y, K₂ ≤ 2 * (outN D y ∩ C).card := by
    intro y hy
    have hsplit : arcCount D Y C = (outN D y ∩ C).card + arcCount D (Y.erase y) C := by
      unfold arcCount; rw [← Finset.add_sum_erase _ _ hy]
    have her : arcCount D (Y.erase y) C ≤ (Y.erase y).card * C.card := arcCount_le_mul D _ _
    rw [Finset.card_erase_of_mem hy, hY4, hC3] at her
    omega
  obtain ⟨_, hQ_card, _, hU_split, _, hRx_K₂, _⟩ := exact_Rx_identity hD v hmin_v hx
  have hRx_K₂' : K₂ = 2 * ∑ u ∈ U \ R, slack D X.card u + 2 * R.card * (1 + slack D X.card x) +
      R.card * (R.card - 1) + 2 * arcCount D R S + 2 * arcCount D R C + 2 * nonEdgeCount D R S +
      nonEdgeCount D (U \ R) (U \ R) := hRx_K₂
  have hsplit_x : (secondOutN D x).card = S.card + (secondOutN D x ∩ C).card :=
    secondOutN_card_split_UC hD v hmin_v hx
  have hCinter : (secondOutN D x ∩ C).card = 3 := by
    rw [Finset.inter_eq_right.mpr hCsub, hC3]
  have hsec_lt : (secondOutN D x).card < 5 := by have := hCE_nat x; omega
  have hS_le1 : S.card ≤ 1 := by omega
  have hQ6 : Q.card = 6 := by rw [hQ_card, hx5]
  have hR_ge2 : 2 ≤ R.card := by change U.card = Q.card + S.card + R.card at hU_split; omega
  have hsx : slack D X.card x = 0 := by unfold slack; rw [h5, hx5]
  have hR_le2 : R.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ R.card := by omega
    have hge2 : 2 ≤ R.card - 1 := by omega
    have hmul : 6 ≤ R.card * (R.card - 1) := Nat.mul_le_mul hge3 hge2
    rw [hsx] at hRx_K₂'
    omega
  have hR2 : R.card = 2 := by omega
  have hR_sub_X : R ⊆ X := by
    intro w hw
    have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
    rcases Finset.mem_union.mp hwU with hwX | hwY
    · exact hwX
    · exfalso
      have h1 : (outN D w ∩ C).card ≤ arcCount D R C :=
        Finset.single_le_sum (f := fun z => (outN D z ∩ C).card) (fun _ _ => Nat.zero_le _) hw
      have h2 := h_yC_ge w hwY
      rw [hR2, hsx] at hRx_K₂'
      omega
  rw [hR2, hsx] at hRx_K₂'
  have hK6 : K₂ = 6 := by omega
  have he12 : arcCount D Y C = 12 := by omega
  have hsum0 : ∑ u ∈ U \ R, slack D X.card u = 0 := by omega
  have hall0 : ∀ u ∈ U \ R, slack D 5 u = 0 := by
    intro u hu
    have := (Finset.sum_eq_zero_iff.mp hsum0) u hu
    rwa [h5] at this
  exact ⟨hR2, hR_sub_X, hK6, he12, hall0, by omega, by omega, by omega⟩

/-- Subcase 5B(i): in `δ = 5, |Y| = 4, |C| = 3`, no `x₀ ∈ X` has `d⁺_X(x₀) = 1` and `Y ⊆ outN D x₀`. -/
private lemma delta5_deg14_false {D : Digraph V} (hD : IsOriented D)
    (hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h5 : (outN D v).card = 5) (hY4 : (secondOutN D v).card = 4)
    (hC3 : (setOutN D (secondOutN D v) \ outN D v).card = 3)
    {x₀ : V} (hx₀X : x₀ ∈ outN D v) (ha1_1 : (outN D x₀ ∩ outN D v).card = 1)
    (hYx₀ : secondOutN D v ⊆ outN D x₀) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  obtain ⟨hdisjXY, hdisjUC, hX_sub, _, _, _, _, _⟩ := exact_XY_equations hD v hmin_v
  have hx₀_split : (outN D x₀).card = (outN D x₀ ∩ X).card + (outN D x₀ ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub x₀ hx₀X)]
  have hx₀Y4 : (outN D x₀ ∩ Y).card = 4 := by rw [Finset.inter_eq_right.mpr hYx₀, hY4]
  have hx₀5 : (outN D x₀).card = 5 := by omega
  have hCx₀ : C ⊆ secondOutN D x₀ := C_subset_secondOutN_of_Y_sub hD v hmin_v hx₀X hYx₀
  set Q₀ := insert x₀ (outN D x₀)
  set S₀ := secondOutN D x₀ ∩ U
  set R₀ := U \ (Q₀ ∪ S₀)
  obtain ⟨hR0_2, _, _, _, hall0, hR0S0_arc, hR0S0_ne, _⟩ :=
    delta5_deg5_Rx hD hCE_nat v hmin_v h5 hY4 hC3 hx₀X hx₀5 hCx₀
  change R₀.card = 2 at hR0_2
  change arcCount D R₀ S₀ = 0 at hR0S0_arc
  change nonEdgeCount D R₀ S₀ = 0 at hR0S0_ne
  obtain ⟨_, hQ0_card, _, hU0_split, hno_Q0R0, _, _⟩ := exact_Rx_identity hD v hmin_v hx₀X
  have hU9 : U.card = 9 := by rw [Finset.card_union_of_disjoint hdisjXY, h5, hY4]
  have hS0_1 : S₀.card = 1 := by
    change Q₀.card = 1 + (outN D x₀).card at hQ0_card
    change U.card = Q₀.card + S₀.card + R₀.card at hU0_split
    omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp ha1_1
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hS0_1
  have haA₁ : a ∈ outN D x₀ ∩ X := ha_eq ▸ Finset.mem_singleton_self a
  have haX : a ∈ X := (Finset.mem_inter.mp haA₁).2
  have hx₀a : D.Adj x₀ a := mem_outN.mp (Finset.mem_inter.mp haA₁).1
  have haQ₀ : a ∈ Q₀ := Finset.mem_insert_of_mem (Finset.mem_inter.mp haA₁).1
  have hbS₀ : b ∈ S₀ := hb_eq ▸ Finset.mem_singleton_self b
  have ha_not_R₀ : a ∉ R₀ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ haQ₀)
  have hb_not_R₀ : b ∉ R₀ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hbS₀)
  have ha_deg5 : (outN D a).card = 5 :=
    card_outN_eq_of_slack_zero (by have := hmin_v a; omega)
      (hall0 a (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ haX, ha_not_R₀⟩))
  have ha_outX_sub : outN D a ∩ X ⊆ {b} := by
    intro w hw
    rw [Finset.mem_inter, mem_outN] at hw
    have hw_not_R₀ : w ∉ R₀ := fun hR => hno_Q0R0 w hR a haQ₀ hw.1
    have hw_in_QS : w ∈ Q₀ ∪ S₀ := by
      by_contra hnot
      exact hw_not_R₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hw.2, hnot⟩)
    rcases Finset.mem_union.mp hw_in_QS with hQ | hS
    · rcases Finset.mem_insert.mp hQ with heq | hout
      · subst heq; exact absurd hw.1 (hD.2 w a hx₀a)
      · have hwA₁ : w ∈ outN D x₀ ∩ X := Finset.mem_inter.mpr ⟨hout, hw.2⟩
        rw [ha_eq, Finset.mem_singleton] at hwA₁
        subst hwA₁
        exact absurd hw.1 (hD.1 w)
    · rw [← hb_eq]; exact hS
  have ha_outX_le1 : (outN D a ∩ X).card ≤ 1 := by
    have := Finset.card_le_card ha_outX_sub; rw [Finset.card_singleton] at this; exact this
  have ha_out_split : (outN D a).card = (outN D a ∩ X).card + (outN D a ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub a haX)]
  have ha_outY_4 : (outN D a ∩ Y).card = 4 := by
    have : (outN D a ∩ Y).card ≤ 4 := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D a) (s₂ := Y)); omega
    omega
  have ha_outX_1 : (outN D a ∩ X).card = 1 := by omega
  have hYa : Y ⊆ outN D a := by
    have heq : outN D a ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    rw [← heq]; exact Finset.inter_subset_left
  have hab : D.Adj a b := by
    have heq : outN D a ∩ X = {b} :=
      Finset.eq_of_subset_of_card_le ha_outX_sub (by rw [Finset.card_singleton]; exact le_of_eq ha_outX_1.symm)
    have : b ∈ outN D a ∩ X := heq ▸ Finset.mem_singleton_self b
    exact mem_outN.mp (Finset.mem_inter.mp this).1
  have hb_to_R₀ : ∀ w ∈ R₀, D.Adj b w := fun w hwR =>
    adj_of_nonEdgeCount_zero hR0S0_ne hwR hbS₀ (fun heq => hb_not_R₀ (heq ▸ hwR))
      (fun hwb => by have := one_le_arcCount_of_mem hwR hbS₀ hwb; omega)
  have hR0_sec_a : R₀ ⊆ secondOutN D a := fun w hwR =>
    mem_secondOutN.mpr ⟨fun heq => ha_not_R₀ (heq ▸ hwR), hno_Q0R0 w hwR a haQ₀, b, hab, hb_to_R₀ w hwR⟩
  have hC_sec_a : C ⊆ secondOutN D a := C_subset_secondOutN_of_Y_sub hD v hmin_v haX hYa
  have hsec_a_ge5 : 5 ≤ (secondOutN D a).card := by
    have hcard := Finset.card_le_card (Finset.union_subset hR0_sec_a hC_sec_a)
    rw [Finset.card_union_of_disjoint (hdisjUC.mono Finset.sdiff_subset (Finset.Subset.refl C)),
      hR0_2, hC3] at hcard
    exact hcard
  have := hCE_nat a
  omega

/-- Subcase 5B(ii): `δ = 5, |Y| = 4, |C| = 3`, `x₀ ∈ X` has `d⁺_X(x₀) = 2`, `d⁺⁺_X(x₀) ≥ 2`, `Y ⊆ outN D x₀`. -/
private lemma delta5_deg24_false {D : Digraph V} (hD : IsOriented D)
    (hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h5 : (outN D v).card = 5) (hY4 : (secondOutN D v).card = 4)
    (hC3 : (setOutN D (secondOutN D v) \ outN D v).card = 3)
    {x₀ : V} (hx₀X : x₀ ∈ outN D v) (ha1_2 : (outN D x₀ ∩ outN D v).card = 2)
    (hx₀_sey : (outN D x₀ ∩ outN D v).card ≤ (secondOutNIn D (outN D v) x₀).card)
    (hYx₀ : secondOutN D v ⊆ outN D x₀) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set K₂ := 2 * (∑ u ∈ U, slack D X.card u) + nonEdgeCount D U U
  obtain ⟨hdisjXY, _, hX_sub, _, _, heYC, _, _⟩ := exact_XY_equations hD v hmin_v
  have heYC' : 2 * arcCount D Y C + Y.card * Y.card = X.card * X.card + X.card + Y.card + K₂ := heYC
  rw [h5, hY4] at heYC'
  have hYC_le : arcCount D Y C ≤ 12 := by
    have := arcCount_le_mul D Y C; rw [hY4, hC3] at this; exact this
  have hK₂_le6 : K₂ ≤ 6 := by omega
  set A₁ := outN D x₀ ∩ X
  set B_X := secondOutNIn D X x₀
  have hx₀_split : (outN D x₀).card = A₁.card + (outN D x₀ ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub x₀ hx₀X)]
  have hx₀6 : (outN D x₀).card = 6 := by rw [hx₀_split, ha1_2, Finset.inter_eq_right.mpr hYx₀, hY4]
  have hsx₀ : slack D X.card x₀ = 1 := by unfold slack; omega
  have hK₂_ge2 : 2 ≤ K₂ := by
    have h1 : slack D X.card x₀ ≤ ∑ u ∈ U, slack D X.card u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_union_left _ hx₀X)
    omega
  have heYC_ge10 : 10 ≤ arcCount D Y C := by omega
  have h3Y_reach_C : ∀ u ∈ X, 3 ≤ (outN D u ∩ Y).card → C ⊆ secondOutN D u := by
    intro u hu h3
    apply C_subset_secondOutN_of_arcCount hD v hmin_v hu Finset.inter_subset_right Finset.inter_subset_left
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := outN D u) (s₂ := Y))
    have hle4 : (outN D u ∩ Y).card ≤ 4 := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D u) (s₂ := Y)); omega
    change (outN D u ∩ Y).card * (C.card - 1) + (Y \ (outN D u ∩ Y)).card * C.card < arcCount D Y C
    rw [hC3]; omega
  have hBX_sub_X : B_X ⊆ X := fun w hw => (Finset.mem_filter.mp hw).1
  have hdisj_AB : Disjoint A₁ B_X := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    exact (Finset.mem_filter.mp hw2).2.2.1 (mem_outN.mp (Finset.mem_inter.mp hw1).1)
  have hx₀_not : x₀ ∉ A₁ ∪ B_X := by
    intro hm; rcases Finset.mem_union.mp hm with h1 | h2
    · exact hD.1 x₀ (mem_outN.mp (Finset.mem_inter.mp h1).1)
    · exact (Finset.mem_filter.mp h2).2.1 rfl
  have hsub_X : insert x₀ (A₁ ∪ B_X) ⊆ X :=
    Finset.insert_subset hx₀X (Finset.union_subset Finset.inter_subset_right hBX_sub_X)
  have hBX_card : B_X.card = 2 := by
    have hcard := Finset.card_le_card hsub_X
    rw [Finset.card_insert_of_notMem hx₀_not, Finset.card_union_of_disjoint hdisj_AB] at hcard
    omega
  have hX_eq : X = insert x₀ (A₁ ∪ B_X) := by
    refine (Finset.eq_of_subset_of_card_le hsub_X ?_).symm
    rw [Finset.card_insert_of_notMem hx₀_not, Finset.card_union_of_disjoint hdisj_AB]
    omega
  obtain ⟨a₁, a₂, ha₁₂_ne, hA₁_eq, hnot_a₁a₂⟩ := exists_pair_not_adj hD ha1_2
  have ha₁A₁ : a₁ ∈ A₁ := hA₁_eq ▸ Finset.mem_insert_self a₁ {a₂}
  have ha₂A₁ : a₂ ∈ A₁ := hA₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
  have ha₁X : a₁ ∈ X := (Finset.mem_inter.mp ha₁A₁).2
  have ha₂X : a₂ ∈ X := (Finset.mem_inter.mp ha₂A₁).2
  have hx₀a₁ : D.Adj x₀ a₁ := mem_outN.mp (Finset.mem_inter.mp ha₁A₁).1
  have hx₀a₂ : D.Adj x₀ a₂ := mem_outN.mp (Finset.mem_inter.mp ha₂A₁).1
  have ha₁_outX_sub : outN D a₁ ∩ X ⊆ B_X := by
    intro w hw
    rw [Finset.mem_inter, mem_outN] at hw
    have hw' := hw.2; rw [hX_eq] at hw'
    rcases Finset.mem_insert.mp hw' with heq | hwAB
    · subst heq; exact absurd hw.1 (hD.2 w a₁ hx₀a₁)
    · rcases Finset.mem_union.mp hwAB with hwA | hwB
      · rw [hA₁_eq] at hwA
        rcases Finset.mem_insert.mp hwA with heq | hw2
        · subst heq; exact absurd hw.1 (hD.1 w)
        · rw [Finset.mem_singleton.mp hw2] at hw; exact absurd hw.1 hnot_a₁a₂
      · exact hwB
  have ha₁_split : (outN D a₁).card = (outN D a₁ ∩ X).card + (outN D a₁ ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub a₁ ha₁X)]
  have ha₁_outX_le2 : (outN D a₁ ∩ X).card ≤ 2 := by have := Finset.card_le_card ha₁_outX_sub; omega
  have ha₁_outY_le4 : (outN D a₁ ∩ Y).card ≤ 4 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D a₁) (s₂ := Y)); omega
  have ha₁_ge5 : 5 ≤ (outN D a₁).card := by have := hmin_v a₁; omega
  have ha₁_outY_ge3 : 3 ≤ (outN D a₁ ∩ Y).card := by omega
  have hCa₁ : C ⊆ secondOutN D a₁ := h3Y_reach_C a₁ ha₁X ha₁_outY_ge3
  rcases (show (outN D a₁).card = 5 ∨ (outN D a₁).card = 6 by omega) with ha₁5 | ha₁6
  · -- `(outN D a₁).card = 5`: either `(outN D a₁ ∩ X).card = 1` (calls `delta5_deg14_false`!) or `= 2`.
    rcases (show (outN D a₁ ∩ X).card = 1 ∨ (outN D a₁ ∩ X).card = 2 by omega) with ha₁X1 | ha₁X2
    · have hYa₁ : Y ⊆ outN D a₁ := by
        have heq : outN D a₁ ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        rw [← heq]; exact Finset.inter_subset_left
      exact delta5_deg14_false hD hCE_nat v hmin_v h5 hY4 hC3 ha₁X ha₁X1 hYa₁
    · set Qa := insert a₁ (outN D a₁)
      set Sa := secondOutN D a₁ ∩ U
      set Ra := U \ (Qa ∪ Sa)
      obtain ⟨_, hRa_X, _, _, hall0, hRaSa_arc, _, _⟩ :=
        delta5_deg5_Rx hD hCE_nat v hmin_v h5 hY4 hC3 ha₁X ha₁5 hCa₁
      change arcCount D Ra Sa = 0 at hRaSa_arc
      have hx₀_Ra : x₀ ∈ Ra := by
        by_contra hnot
        have h0 := hall0 x₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx₀X, hnot⟩)
        unfold slack at h0; omega
      have hy'_ex : (Y \ outN D a₁).Nonempty := by
        apply Finset.card_pos.mp
        have h1 := Finset.card_sdiff_add_card_inter Y (outN D a₁)
        rw [Finset.inter_comm] at h1; omega
      obtain ⟨y', hy'⟩ := hy'_ex
      have hy'Y : y' ∈ Y := (Finset.mem_sdiff.mp hy').1
      have hy'_not_out : y' ∉ outN D a₁ := (Finset.mem_sdiff.mp hy').2
      have hy'_not_Ra : y' ∉ Ra := fun h => Finset.disjoint_left.mp hdisjXY (hRa_X h) hy'Y
      have hy'_not_Qa : y' ∉ Qa := by
        intro hm; rcases Finset.mem_insert.mp hm with rfl | hout
        · exact Finset.disjoint_left.mp hdisjXY ha₁X hy'Y
        · exact hy'_not_out hout
      have hy'_Sa : y' ∈ Sa := by
        have h1 : y' ∈ Qa ∪ Sa := by
          by_contra hnot; exact hy'_not_Ra (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hy'Y, hnot⟩)
        rcases Finset.mem_union.mp h1 with hQ | hS
        · exact absurd hQ hy'_not_Qa
        · exact hS
      have := one_le_arcCount_of_mem hx₀_Ra hy'_Sa (mem_outN.mp (hYx₀ hy'Y))
      omega
  · -- `(outN D a₁).card = 6`: `outN D a₁ ∩ X = B_X` and `Y ⊆ outN D a₁`.
    have ha₁_outX_2 : (outN D a₁ ∩ X).card = 2 := by omega
    have hBX_sub_a₁ : B_X ⊆ outN D a₁ := by
      have heq : outN D a₁ ∩ X = B_X := Finset.eq_of_subset_of_card_le ha₁_outX_sub (by omega)
      rw [← heq]; exact Finset.inter_subset_left
    have hsa₁ : slack D X.card a₁ = 1 := by unfold slack; omega
    have hx₀a₁_ne : x₀ ≠ a₁ := fun heq => hD.1 x₀ (heq ▸ hx₀a₁)
    obtain ⟨b₁, b₂, hb₁₂_ne, hBX_eq, hnot_b₁b₂⟩ := exists_pair_not_adj hD hBX_card
    have hb₁BX : b₁ ∈ B_X := hBX_eq ▸ Finset.mem_insert_self b₁ {b₂}
    have hb₂BX : b₂ ∈ B_X := hBX_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
    have hb₁X : b₁ ∈ X := hBX_sub_X hb₁BX
    have hb₂X : b₂ ∈ X := hBX_sub_X hb₂BX
    have ha₁b₁ : D.Adj a₁ b₁ := mem_outN.mp (hBX_sub_a₁ hb₁BX)
    have ha₁b₂ : D.Adj a₁ b₂ := mem_outN.mp (hBX_sub_a₁ hb₂BX)
    have hb₁_outX_sub : outN D b₁ ∩ X ⊆ {x₀, a₂} := by
      intro w hw; rw [Finset.mem_inter, mem_outN] at hw
      have hw' := hw.2; rw [hX_eq] at hw'
      rcases Finset.mem_insert.mp hw' with heq | hwAB
      · subst heq; exact Finset.mem_insert_self w {a₂}
      · rcases Finset.mem_union.mp hwAB with hwA | hwB
        · rw [hA₁_eq] at hwA
          rcases Finset.mem_insert.mp hwA with heq | h2
          · subst heq; exact absurd hw.1 (hD.2 w b₁ ha₁b₁)
          · exact Finset.mem_insert_of_mem h2
        · rw [hBX_eq] at hwB
          rcases Finset.mem_insert.mp hwB with heq | h2
          · subst heq; exact absurd hw.1 (hD.1 w)
          · rw [Finset.mem_singleton.mp h2] at hw; exact absurd hw.1 hnot_b₁b₂
    have hb₁_split : (outN D b₁).card = (outN D b₁ ∩ X).card + (outN D b₁ ∩ Y).card := by
      rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub b₁ hb₁X)]
    have hb₁_outX_le2 : (outN D b₁ ∩ X).card ≤ 2 := by
      have := Finset.card_le_card hb₁_outX_sub
      have : ({x₀, a₂} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    have hb₁_outY_le4 : (outN D b₁ ∩ Y).card ≤ 4 := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D b₁) (s₂ := Y)); omega
    have hb₁_ge5 : 5 ≤ (outN D b₁).card := by have := hmin_v b₁; omega
    have hb₁_outY_ge3 : 3 ≤ (outN D b₁ ∩ Y).card := by omega
    have hCb₁ : C ⊆ secondOutN D b₁ := h3Y_reach_C b₁ hb₁X hb₁_outY_ge3
    rcases (show (outN D b₁).card = 5 ∨ (outN D b₁).card = 6 by omega) with hb₁5 | hb₁6
    · set Qb := insert b₁ (outN D b₁)
      set Sb := secondOutN D b₁ ∩ U
      set Rb := U \ (Qb ∪ Sb)
      obtain ⟨hRb_2, _, _, _, hall0, hRbSb_arc, _, _⟩ :=
        delta5_deg5_Rx hD hCE_nat v hmin_v h5 hY4 hC3 hb₁X hb₁5 hCb₁
      change Rb.card = 2 at hRb_2
      change arcCount D Rb Sb = 0 at hRbSb_arc
      have hx₀_Rb : x₀ ∈ Rb := by
        by_contra hnot
        have h0 := hall0 x₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx₀X, hnot⟩)
        unfold slack at h0; omega
      have ha₁_Rb : a₁ ∈ Rb := by
        by_contra hnot
        have h0 := hall0 a₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha₁X, hnot⟩)
        unfold slack at h0; omega
      have hRb_eq : Rb = {x₀, a₁} :=
        (Finset.eq_of_subset_of_card_le (Finset.insert_subset hx₀_Rb (Finset.singleton_subset_iff.mpr ha₁_Rb))
          (by rw [Finset.card_pair hx₀a₁_ne, hRb_2])).symm
      have hb₂_not_Rb : b₂ ∉ Rb := by
        rw [hRb_eq]; intro hm; rcases Finset.mem_insert.mp hm with rfl | h2
        · exact (Finset.mem_filter.mp hb₂BX).2.1 rfl
        · rw [Finset.mem_singleton.mp h2] at hb₂BX
          exact (Finset.mem_filter.mp hb₂BX).2.2.1 hx₀a₁
      have hb₂_not_Qb : b₂ ∉ Qb := by
        intro hm; rcases Finset.mem_insert.mp hm with h1 | hout
        · exact hb₁₂_ne h1.symm
        · exact hnot_b₁b₂ (mem_outN.mp hout)
      have hb₂_Sb : b₂ ∈ Sb := by
        have h1 : b₂ ∈ Qb ∪ Sb := by
          by_contra hnot; exact hb₂_not_Rb (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hb₂X, hnot⟩)
        rcases Finset.mem_union.mp h1 with hQ | hS
        · exact absurd hQ hb₂_not_Qb
        · exact hS
      have := one_le_arcCount_of_mem ha₁_Rb hb₂_Sb ha₁b₂
      omega
    · have hsb₁ : slack D X.card b₁ = 1 := by unfold slack; omega
      have hb₁_ne_x₀ : b₁ ≠ x₀ := (Finset.mem_filter.mp hb₁BX).2.1
      have hb₁_ne_a₁ : b₁ ≠ a₁ := fun heq => hD.1 a₁ (heq ▸ ha₁b₁)
      have hS3_sub : ({x₀, a₁, b₁} : Finset V) ⊆ U :=
        Finset.insert_subset (Finset.mem_union_left _ hx₀X)
          (Finset.insert_subset (Finset.mem_union_left _ ha₁X)
            (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hb₁X)))
      have hS3_sum_eq : ∑ u ∈ ({x₀, a₁, b₁} : Finset V), slack D X.card u = 3 := by
        rw [Finset.sum_insert (by simp [hx₀a₁_ne, hb₁_ne_x₀.symm]),
          Finset.sum_insert (by simp [hb₁_ne_a₁.symm]), Finset.sum_singleton]
        omega
      have hS3_sum : 3 ≤ ∑ u ∈ U, slack D X.card u := hS3_sum_eq ▸ Finset.sum_le_sum_of_subset hS3_sub
      have hsum_eq3 : ∑ u ∈ U, slack D X.card u = 3 := by omega
      have he12 : arcCount D Y C = 12 := by omega
      have hb₂_not_S3 : b₂ ∉ ({x₀, a₁, b₁} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.mem_filter.mp hb₂BX).2.1, fun h => hD.1 a₁ (h ▸ ha₁b₂), hb₁₂_ne.symm⟩
      have hsum_rest : ∑ u ∈ U \ ({x₀, a₁, b₁} : Finset V), slack D X.card u = 0 := by
        have hsplit := Finset.sum_sdiff hS3_sub (f := slack D X.card)
        omega
      have hb₂_deg5 : (outN D b₂).card = 5 :=
        card_outN_eq_of_slack_zero (by have := hmin_v b₂; omega)
          (by have := (Finset.sum_eq_zero_iff.mp hsum_rest) b₂
                (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hb₂X, hb₂_not_S3⟩)
              rwa [h5] at this)
      have hb₂_outY_ne : (outN D b₂ ∩ Y).Nonempty := by
        apply Finset.card_pos.mp
        have hsplit : (outN D b₂).card = (outN D b₂ ∩ X).card + (outN D b₂ ∩ Y).card := by
          rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
            ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub b₂ hb₂X)]
        have hX_le4 : (outN D b₂ ∩ X).card ≤ 4 := by
          have hsub : outN D b₂ ∩ X ⊆ X.erase b₂ := fun w hw =>
            Finset.mem_erase.mpr ⟨by rintro rfl; exact hD.1 w (mem_outN.mp (Finset.mem_inter.mp hw).1),
              (Finset.mem_inter.mp hw).2⟩
          have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hb₂X] at this; omega
        omega
      obtain ⟨y₂, hy₂⟩ := hb₂_outY_ne
      have hCb₂ : C ⊆ secondOutN D b₂ := by
        have hy₂C3 : (outN D y₂ ∩ C).card = 3 := by
          have hsplit : arcCount D Y C = (outN D y₂ ∩ C).card + arcCount D (Y.erase y₂) C := by
            unfold arcCount; rw [← Finset.add_sum_erase _ _ (Finset.mem_inter.mp hy₂).2]
          have her : arcCount D (Y.erase y₂) C ≤ (Y.erase y₂).card * C.card := arcCount_le_mul D _ _
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hy₂).2, hY4, hC3] at her
          have h2 : (outN D y₂ ∩ C).card ≤ 3 := by
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D y₂) (s₂ := C)); omega
          omega
        have hCy₂ : C ⊆ outN D y₂ := by
          have heq : outN D y₂ ∩ C = C := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          rw [← heq]; exact Finset.inter_subset_left
        intro c hc
        exact mem_secondOutN_of_YC hD v hmin_v hb₂X (Finset.mem_inter.mp hy₂).2 hc
          (mem_outN.mp (Finset.mem_inter.mp hy₂).1) (mem_outN.mp (hCy₂ hc))
      set Qb₂ := insert b₂ (outN D b₂)
      set Sb₂ := secondOutN D b₂ ∩ U
      set Rb₂ := U \ (Qb₂ ∪ Sb₂)
      obtain ⟨hRb₂_2, _, _, _, hall0, _, _, _⟩ :=
        delta5_deg5_Rx hD hCE_nat v hmin_v h5 hY4 hC3 hb₂X hb₂_deg5 hCb₂
      change Rb₂.card = 2 at hRb₂_2
      have hS3_sub_Rb₂ : ({x₀, a₁, b₁} : Finset V) ⊆ Rb₂ := by
        intro u hu
        by_contra hnot
        have h0 := hall0 u (Finset.mem_sdiff.mpr ⟨hS3_sub hu, hnot⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> (unfold slack at h0; omega)
      have h3_le2 := Finset.card_le_card hS3_sub_Rb₂
      rw [Finset.card_insert_of_notMem (by simp [hx₀a₁_ne, hb₁_ne_x₀.symm]),
        Finset.card_insert_of_notMem (by simp [hb₁_ne_a₁.symm]), Finset.card_singleton] at h3_le2
      omega

/-- **Kaneko–Locke (2001), `δ = 5` case:** no minimum-edge `1`-counterexample has `δ = 5`. -/
private lemma min_outdeg_ne_five {D : Digraph V} (hD : IsOriented D)
    (hCE : IsMuCE D 1)
    (hmin : ∀ H : Digraph V, IsSubgraph H D → edgeCount H < edgeCount D → ¬ IsMuCE H 1)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h5 : (outN D v).card = 5) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set K₂ := 2 * (∑ u ∈ U, slack D X.card u) + nonEdgeCount D U U
  have hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card := fun u => by
    have h := hCE u; rw [one_mul] at h; exact_mod_cast h
  have hY_lt : Y.card < 5 := by have h := hCE_nat v; change Y.card < X.card at h; omega
  have hlem4 := csy_lemma4 hCE hmin X
  rw [setOutN_outN_eq_secondOutN hD v] at hlem4
  obtain ⟨hdisjXY, hdisjUC, hX_sub, _, _, heYC, _, _⟩ := exact_XY_equations hD v hmin_v
  have heYC' : 2 * arcCount D Y C + Y.card * Y.card = X.card * X.card + X.card + Y.card + K₂ := heYC
  rw [h5] at heYC'
  have hYC_le : arcCount D Y C ≤ Y.card * C.card := arcCount_le_mul D Y C
  have hY4 : Y.card = 4 := by
    rcases Nat.eq_zero_or_pos Y.card with hY0 | hYpos
    · rw [hY0] at heYC' hYC_le; linarith only [heYC', hYC_le]
    · have hC_lt : C.card < Y.card := by
        have h := hlem4.2 (Finset.card_pos.mp hYpos); rw [one_mul] at h; exact_mod_cast h
      have hbound : 30 + Y.card ≤ 2 * (Y.card * C.card) + Y.card * Y.card := by
        linarith only [heYC', hYC_le]
      nlinarith only [hbound, hY_lt, hC_lt]
  have hC3 : C.card = 3 := by
    have hC_lt : C.card < 4 := by
      have h := hlem4.2 (Finset.card_pos.mp (show 0 < Y.card by omega)); rw [one_mul] at h
      have : C.card < Y.card := by exact_mod_cast h
      omega
    rw [hY4] at heYC' hYC_le
    nlinarith only [heYC', hYC_le, hC_lt]
  have hK₂_eq_eYC : 2 * arcCount D Y C = 18 + K₂ := by rw [hY4] at heYC'; linarith only [heYC']
  have hX_out_ne : (setOutN D X).Nonempty := by
    rw [setOutN_outN_eq_secondOutN hD v]; exact Finset.card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨x₀, hx₀X, hx₀_sey, hx₀_a1_bound, _, hx₀_out_lt⟩ := induced_seymour_vertex hD hCE hmin X hX_out_ne
  set A₁ := outN D x₀ ∩ X
  set B₁ := outN D x₀ \ X
  have hB₁_sub_Y : B₁ ⊆ Y := by
    intro y hy; rw [Finset.mem_sdiff] at hy
    rcases Finset.mem_union.mp (hX_sub x₀ hx₀X hy.1) with hX | hY
    · exact absurd hX hy.2
    · exact hY
  have hAB_card : A₁.card + B₁.card = (outN D x₀).card := by
    have h := Finset.card_sdiff_add_card_inter (outN D x₀) X
    change B₁.card + A₁.card = (outN D x₀).card at h
    omega
  have ha1_le2 : A₁.card ≤ 2 := by omega
  have hb1_le4 : B₁.card ≤ 4 := by have := Finset.card_le_card hB₁_sub_Y; omega
  have hx₀_ge5 : 5 ≤ (outN D x₀).card := by have := hmin_v x₀; omega
  rcases (show B₁.card = 3 ∨ B₁.card = 4 by omega) with hb1_3 | hb1_4
  · -- Case 5A: `B₁.card = 3`.
    have hsec_out_le2 : (secondOutN D x₀ \ X).card ≤ 2 := by omega
    set C₁ := secondOutN D x₀ ∩ C
    have hC₁_sub : C₁ ⊆ secondOutN D x₀ \ X := fun c hc =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hc).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hc).2).2⟩
    have hC₁_le2 : C₁.card ≤ 2 := le_trans (Finset.card_le_card hC₁_sub) hsec_out_le2
    have hB₁C_le : arcCount D B₁ C ≤ B₁.card * C₁.card := by
      calc arcCount D B₁ C
          ≤ ∑ _b ∈ B₁, C₁.card := Finset.sum_le_sum fun b hb => Finset.card_le_card fun c hc => by
            rw [Finset.mem_inter] at hc ⊢
            exact ⟨mem_secondOutN_of_YC hD v hmin_v hx₀X (hB₁_sub_Y hb) hc.2
              (mem_outN.mp (Finset.mem_sdiff.mp hb).1) (mem_outN.mp hc.1), hc.2⟩
        _ = B₁.card * C₁.card := by simp [Finset.sum_const]
    have hYB₁_card : (Y \ B₁).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hB₁_sub_Y; omega
    obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp hYB₁_card
    have hy₀Y : y₀ ∈ Y := (Finset.mem_sdiff.mp (hy₀_eq ▸ Finset.mem_singleton_self y₀)).1
    have hsplit_YC : arcCount D Y C = arcCount D (Y \ B₁) C + arcCount D B₁ C := by
      conv_lhs => rw [← Finset.sdiff_union_of_subset hB₁_sub_Y]
      exact arcCount_union_left D Finset.sdiff_disjoint C
    have hy₀C_le3 : arcCount D (Y \ B₁) C ≤ 3 := by
      have := arcCount_le_mul D (Y \ B₁) C; rw [hYB₁_card, hC3] at this; exact this
    have hB₁C_le6 : arcCount D B₁ C ≤ 6 := by nlinarith only [hB₁C_le, hb1_3, hC₁_le2]
    have hK₂_zero : K₂ = 0 := by omega
    have hC₁_eq2 : C₁.card = 2 := by
      by_contra hne
      have hle1 : C₁.card ≤ 1 := by omega
      have : arcCount D B₁ C ≤ 3 := by nlinarith only [hB₁C_le, hb1_3, hle1]
      omega
    have hy₀_not_sec : y₀ ∉ secondOutN D x₀ := by
      intro hy₀sec
      have hy₀_notX : y₀ ∉ X := fun hX => Finset.disjoint_left.mp hdisjXY hX hy₀Y
      have hy₀_notC₁ : y₀ ∉ C₁ := fun h =>
        Finset.disjoint_left.mp hdisjUC (Finset.mem_union_right _ hy₀Y) (Finset.mem_inter.mp h).2
      have hcard := Finset.card_le_card (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hy₀sec, hy₀_notX⟩) hC₁_sub)
      rw [Finset.card_insert_of_notMem hy₀_notC₁] at hcard; omega
    obtain ⟨_, _, _, _, _, hRx_K₂, _⟩ := exact_Rx_identity hD v hmin_v hx₀X
    set R₀ := U \ (insert x₀ (outN D x₀) ∪ secondOutN D x₀ ∩ U)
    have hRx_K₂' : K₂ = 2 * ∑ u ∈ U \ R₀, slack D X.card u + 2 * R₀.card * (1 + slack D X.card x₀) +
        R₀.card * (R₀.card - 1) + 2 * arcCount D R₀ (secondOutN D x₀ ∩ U) +
        2 * arcCount D R₀ C + 2 * nonEdgeCount D R₀ (secondOutN D x₀ ∩ U) +
        nonEdgeCount D (U \ R₀) (U \ R₀) := hRx_K₂
    have hy₀_R : y₀ ∈ R₀ := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hy₀Y, ?_⟩
      intro hmem; rcases Finset.mem_union.mp hmem with hQ | hS
      · rcases Finset.mem_insert.mp hQ with rfl | hout
        · exact Finset.disjoint_left.mp hdisjXY hx₀X hy₀Y
        · exact (Finset.mem_sdiff.mp (hy₀_eq ▸ Finset.mem_singleton_self y₀)).2
            (Finset.mem_sdiff.mpr ⟨hout, fun hX => Finset.disjoint_left.mp hdisjXY hX hy₀Y⟩)
      · exact hy₀_not_sec (Finset.mem_inter.mp hS).1
    have hR_pos : 1 ≤ R₀.card := Finset.card_pos.mpr ⟨y₀, hy₀_R⟩
    have : 2 ≤ 2 * R₀.card * (1 + slack D X.card x₀) := by nlinarith only [hR_pos]
    omega
  · -- Case 5B: `B₁.card = 4`, so `Y ⊆ outN D x₀`, split on `A₁.card = 1` vs `2`.
    have hB₁_eq_Y : B₁ = Y := Finset.eq_of_subset_of_card_le hB₁_sub_Y (by omega)
    have hYx₀ : Y ⊆ outN D x₀ := hB₁_eq_Y ▸ Finset.sdiff_subset
    rcases (show A₁.card = 1 ∨ A₁.card = 2 by omega) with ha1_1 | ha1_2
    · exact delta5_deg14_false hD hCE_nat v hmin_v h5 hY4 hC3 hx₀X ha1_1 hYx₀
    · exact delta5_deg24_false hD hCE_nat v hmin_v h5 hY4 hC3 hx₀X ha1_2 hx₀_sey hYx₀

/-- Universal lower bound `K₂ ≥ 6` (i.e. `arcCount D Y C ≥ 14`) for `δ = 6, |Y| = 5`. -/
private lemma delta6_K2_ge_six {D : Digraph V} (hD : IsOriented D)
    (hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5) :
    let X := outN D v
    let Y := secondOutN D v
    let U := X ∪ Y
    6 ≤ 2 * (∑ u ∈ U, slack D X.card u) + nonEdgeCount D U U := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set K₂ := 2 * (∑ u ∈ U, slack D X.card u) + nonEdgeCount D U U
  obtain ⟨hdisjXY, hdisjUC, hX_sub, hY_sub, hK₂_split, heYC, _, _⟩ := exact_XY_equations hD v hmin_v
  have heYC' : 2 * arcCount D Y C + Y.card * Y.card = X.card * X.card + X.card + Y.card + K₂ := heYC
  rw [h6, hY5] at heYC'
  have heYC_ge11 : 11 ≤ arcCount D Y C := by omega
  -- Some `y* ∈ Y` has `(outN D y* ∩ C).card ≥ 3`.
  have hy_ex : ∃ y ∈ Y, 3 ≤ (outN D y ∩ C).card := by
    by_contra hno
    push Not at hno
    have hle10 : arcCount D Y C ≤ 10 := by
      calc arcCount D Y C
          ≤ ∑ _y ∈ Y, 2 := Finset.sum_le_sum fun y hy => by have := hno y hy; omega
        _ = Y.card * 2 := by simp [Finset.sum_const]
        _ = 10 := by rw [hY5]
    omega
  obtain ⟨y, hyY, hyC3⟩ := hy_ex
  set InX := X.filter fun x => D.Adj x y
  have hdisj_Xy : Disjoint X {y} := by
    rw [Finset.disjoint_singleton_right]
    exact fun hX => Finset.disjoint_left.mp hdisjXY hX hyY
  have hpair := arcCount_add_arcCount_add_nonEdgeCount_disj hD hdisj_Xy
  have hXy_eq : arcCount D X {y} = InX.card := by
    rw [arcCount_eq_sum_in, Finset.sum_singleton]
  have hyX_eq : arcCount D {y} X = (outN D y ∩ X).card := by
    unfold arcCount; rw [Finset.sum_singleton]
  have hy_deg : (outN D y).card = (outN D y ∩ X).card + (outN D y ∩ Y).card + (outN D y ∩ C).card := by
    have hsub : outN D y ⊆ (X ∪ Y) ∪ C := hY_sub y hyY
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left,
      ← Finset.card_union_of_disjoint (hdisjUC.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  have hy_slack : (outN D y).card = 6 + slack D X.card y := by
    have := hmin_v y; unfold slack; omega
  have hcard_pair : InX.card + (outN D y ∩ X).card + nonEdgeCount D X {y} = 6 := by
    rw [hXy_eq, hyX_eq, Finset.card_singleton, h6, Nat.mul_one] at hpair; omega
  have hineq3 : 3 ≤ InX.card + slack D X.card y + nonEdgeCount D X {y} := by omega
  change 6 ≤ K₂
  by_cases hall : ∀ x ∈ InX, 1 ≤ slack D X.card x
  · have hInX_sub_X : InX ⊆ X := Finset.filter_subset _ _
    have hInX_sum : InX.card ≤ ∑ u ∈ X, slack D X.card u := by
      calc InX.card = ∑ _x ∈ InX, 1 := by simp [Finset.sum_const]
        _ ≤ ∑ x ∈ InX, slack D X.card x := Finset.sum_le_sum hall
        _ ≤ ∑ u ∈ X, slack D X.card u := Finset.sum_le_sum_of_subset hInX_sub_X
    have hy_sum : slack D X.card y ≤ ∑ u ∈ Y, slack D X.card u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hyY
    have hne_le : nonEdgeCount D X {y} ≤ nonEdgeCount D X Y := by
      rw [nonEdgeCount_symm D X {y}, nonEdgeCount_symm D X Y]
      unfold nonEdgeCount
      exact Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hyY)
    have hK₂_s : K₂ = (2 * ∑ u ∈ X, slack D X.card u + nonEdgeCount D X X + 2 * nonEdgeCount D X Y) +
        2 * ∑ u ∈ Y, slack D X.card u + nonEdgeCount D Y Y := hK₂_split
    omega
  · push Not at hall
    obtain ⟨x, hxInX, hx_sl0⟩ := hall
    have hxX : x ∈ X := (Finset.mem_filter.mp hxInX).1
    have hxy : D.Adj x y := (Finset.mem_filter.mp hxInX).2
    have hx6 : (outN D x).card = 6 := card_outN_eq_of_slack_zero (by have := hmin_v x; omega) (by rw [← h6]; omega)
    have hCsub : outN D y ∩ C ⊆ secondOutN D x ∩ C := fun c hc => by
      rw [Finset.mem_inter] at hc ⊢
      exact ⟨mem_secondOutN_of_YC hD v hmin_v hxX hyY hc.2 hxy (mem_outN.mp hc.1), hc.2⟩
    have hCge3 : 3 ≤ (secondOutN D x ∩ C).card := le_trans hyC3 (Finset.card_le_card hCsub)
    set Q := insert x (outN D x)
    set S := secondOutN D x ∩ U
    set R := U \ (Q ∪ S)
    have hsplit_x : (secondOutN D x).card = S.card + (secondOutN D x ∩ C).card :=
      secondOutN_card_split_UC hD v hmin_v hxX
    have hsec_lt : (secondOutN D x).card < 6 := by have := hCE_nat x; omega
    have hS_le2 : S.card ≤ 2 := by omega
    obtain ⟨_, hQ_card, _, hU_split, _, hRx_K₂, _⟩ := exact_Rx_identity hD v hmin_v hxX
    have hU11 : U.card = 11 := by rw [Finset.card_union_of_disjoint hdisjXY, h6, hY5]
    have hQ7 : Q.card = 7 := by change Q.card = 1 + (outN D x).card at hQ_card; omega
    have hR_ge2 : 2 ≤ R.card := by change U.card = Q.card + S.card + R.card at hU_split; omega
    have hRmul : 2 ≤ R.card * (R.card - 1) := Nat.mul_le_mul hR_ge2 (show 1 ≤ R.card - 1 by omega)
    have hRx_K₂' : K₂ = 2 * ∑ u ∈ U \ R, slack D X.card u + 2 * R.card * (1 + slack D X.card x) +
        R.card * (R.card - 1) + 2 * arcCount D R S + 2 * arcCount D R C + 2 * nonEdgeCount D R S +
        nonEdgeCount D (U \ R) (U \ R) := hRx_K₂
    have hterm1 : 4 ≤ 2 * R.card * (1 + slack D X.card x) := by nlinarith only [hR_ge2]
    omega

/-- In `δ = 6, |Y| = 5, |C| ∈ {3, 4}`, no induced Seymour vertex `x₀ ∈ X` has `|N⁺(x₀) \ X| = 4`. -/
private lemma delta6_b1_four_false {D : Digraph V} (hD : IsOriented D)
    (hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC_le4 : (setOutN D (secondOutN D v) \ outN D v).card ≤ 4)
    {x₀ : V} (hx₀X : x₀ ∈ outN D v)
    (ha1_le2 : (outN D x₀ ∩ outN D v).card ≤ 2)
    (hb1_4 : (outN D x₀ \ outN D v).card = 4)
    (hx₀_out_lt : (secondOutN D x₀ \ outN D v).card < (outN D x₀ \ outN D v).card) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set K₂ := 2 * (∑ u ∈ U, slack D X.card u) + nonEdgeCount D U U
  set B₁ := outN D x₀ \ X
  obtain ⟨hdisjXY, hdisjUC, hX_sub, _, _, heYC, _, _⟩ := exact_XY_equations hD v hmin_v
  have heYC' : 2 * arcCount D Y C + Y.card * Y.card = X.card * X.card + X.card + Y.card + K₂ := heYC
  rw [h6, hY5] at heYC'
  have hK₂_ge6 : 6 ≤ K₂ := delta6_K2_ge_six hD hCE_nat v hmin_v h6 hY5
  have heYC_ge14 : 14 ≤ arcCount D Y C := by omega
  have hB₁_sub_Y : B₁ ⊆ Y := by
    intro y hy; rw [Finset.mem_sdiff] at hy
    rcases Finset.mem_union.mp (hX_sub x₀ hx₀X hy.1) with hX | hY
    · exact absurd hX hy.2
    · exact hY
  have hx₀6 : (outN D x₀).card = 6 := by
    have h1 := Finset.card_sdiff_add_card_inter (outN D x₀) X
    have h2 := hmin_v x₀
    change B₁.card + (outN D x₀ ∩ X).card = (outN D x₀).card at h1
    omega
  have hYB₁_1 : (Y \ B₁).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hB₁_sub_Y; omega
  obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp hYB₁_1
  have hy₀Y : y₀ ∈ Y := (Finset.mem_sdiff.mp (hy₀_eq ▸ Finset.mem_singleton_self y₀)).1
  have hy₀_notB₁ : y₀ ∉ B₁ := (Finset.mem_sdiff.mp (hy₀_eq ▸ Finset.mem_singleton_self y₀)).2
  set C₁ := secondOutN D x₀ ∩ C
  have hC₁_sub : C₁ ⊆ secondOutN D x₀ \ X := fun c hc =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hc).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hc).2).2⟩
  have hC₁_le3 : C₁.card ≤ 3 := by
    have := Finset.card_le_card hC₁_sub; omega
  have hB₁C_le : arcCount D B₁ C ≤ 4 * C₁.card := by
    calc arcCount D B₁ C
        ≤ ∑ _b ∈ B₁, C₁.card := Finset.sum_le_sum fun b hb => Finset.card_le_card fun c hc => by
          rw [Finset.mem_inter] at hc ⊢
          exact ⟨mem_secondOutN_of_YC hD v hmin_v hx₀X (hB₁_sub_Y hb) hc.2
            (mem_outN.mp (Finset.mem_sdiff.mp hb).1) (mem_outN.mp hc.1), hc.2⟩
      _ = B₁.card * C₁.card := by simp [Finset.sum_const]
      _ = 4 * C₁.card := by rw [hb1_4]
  have hsplit_YC : arcCount D Y C = (outN D y₀ ∩ C).card + arcCount D B₁ C := by
    have h1 : arcCount D Y C = arcCount D (Y \ B₁) C + arcCount D B₁ C := by
      conv_lhs => rw [← Finset.sdiff_union_of_subset hB₁_sub_Y]
      exact arcCount_union_left D Finset.sdiff_disjoint C
    rw [h1, hy₀_eq]; unfold arcCount; rw [Finset.sum_singleton]
  have hy₀C_le4 : (outN D y₀ ∩ C).card ≤ 4 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D y₀) (s₂ := C)); omega
  have hC₁_eq3 : C₁.card = 3 := by
    by_contra hne
    have hle2 : C₁.card ≤ 2 := by omega
    omega
  have hy₀_not_sec : y₀ ∉ secondOutN D x₀ := by
    intro hsec
    have hy₀_notX : y₀ ∉ X := fun hX => Finset.disjoint_left.mp hdisjXY hX hy₀Y
    have hy₀_notC₁ : y₀ ∉ C₁ := fun h =>
      Finset.disjoint_left.mp hdisjUC (Finset.mem_union_right _ hy₀Y) (Finset.mem_inter.mp h).2
    have hcard := Finset.card_le_card (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hsec, hy₀_notX⟩) hC₁_sub)
    rw [Finset.card_insert_of_notMem hy₀_notC₁] at hcard; omega
  set Q₀ := insert x₀ (outN D x₀)
  set S₀ := secondOutN D x₀ ∩ U
  set R₀ := U \ (Q₀ ∪ S₀)
  obtain ⟨_, hQ0_card, _, hU0_split, _, hRx_K₂, _⟩ := exact_Rx_identity hD v hmin_v hx₀X
  have hsplit_x₀ : (secondOutN D x₀).card = S₀.card + C₁.card := secondOutN_card_split_UC hD v hmin_v hx₀X
  have hsec_lt : (secondOutN D x₀).card < 6 := by have := hCE_nat x₀; omega
  have hS0_le2 : S₀.card ≤ 2 := by omega
  have hU11 : U.card = 11 := by rw [Finset.card_union_of_disjoint hdisjXY, h6, hY5]
  have hQ0_7 : Q₀.card = 7 := by change Q₀.card = 1 + (outN D x₀).card at hQ0_card; omega
  have hR0_ge2 : 2 ≤ R₀.card := by change U.card = Q₀.card + S₀.card + R₀.card at hU0_split; omega
  have hy₀_R₀ : y₀ ∈ R₀ := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hy₀Y, ?_⟩
    intro hm; rcases Finset.mem_union.mp hm with hQ | hS
    · rcases Finset.mem_insert.mp hQ with rfl | hout
      · exact Finset.disjoint_left.mp hdisjXY hx₀X hy₀Y
      · exact hy₀_notB₁ (Finset.mem_sdiff.mpr ⟨hout, fun hX => Finset.disjoint_left.mp hdisjXY hX hy₀Y⟩)
    · exact hy₀_not_sec (Finset.mem_inter.mp hS).1
  have hy₀_arc : (outN D y₀ ∩ C).card ≤ arcCount D R₀ C :=
    Finset.single_le_sum (f := fun z => (outN D z ∩ C).card) (fun _ _ => Nat.zero_le _) hy₀_R₀
  have hRx_K₂' : K₂ = 2 * ∑ u ∈ U \ R₀, slack D X.card u + 2 * R₀.card * (1 + slack D X.card x₀) +
      R₀.card * (R₀.card - 1) + 2 * arcCount D R₀ S₀ + 2 * arcCount D R₀ C + 2 * nonEdgeCount D R₀ S₀ +
      nonEdgeCount D (U \ R₀) (U \ R₀) := hRx_K₂
  have hRmul : 2 ≤ R₀.card * (R₀.card - 1) := Nat.mul_le_mul hR0_ge2 (show 1 ≤ R₀.card - 1 by omega)
  have hRterm : 4 ≤ 2 * R₀.card * (1 + slack D X.card x₀) := by nlinarith only [hR0_ge2]
  omega

/-- In `δ = 6, |Y| = 5, |C| = 4`, `arcCount D Y X = 0` is impossible (via Lemma S on `Y`). -/
private lemma delta6_eYX_zero_false {D : Digraph V} (hD : IsOriented D)
    (hCE : IsMuCE D 1)
    (hmin : ∀ H : Digraph V, IsSubgraph H D → edgeCount H < edgeCount D → ¬ IsMuCE H 1)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC4 : (setOutN D (secondOutN D v) \ outN D v).card = 4)
    (heYX0 : arcCount D (secondOutN D v) (outN D v) = 0) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  obtain ⟨hdisjXY, hdisjUC, _, hY_sub, _, _, _, heYXYC⟩ := exact_XY_equations hD v hmin_v
  have heYXYC' : 2 * arcCount D Y X + 2 * arcCount D Y C + Y.card * (Y.card - 1) =
      2 * X.card * Y.card + 2 * (∑ y ∈ Y, slack D X.card y) + nonEdgeCount D Y Y := heYXYC
  rw [h6, hY5, heYX0] at heYXYC'
  have hYC_le20 : arcCount D Y C ≤ 20 := by
    have := arcCount_le_mul D Y C; rw [hY5, hC4] at this; exact this
  have hYC_eq20 : arcCount D Y C = 20 := by omega
  -- Every `y ∈ Y` has `C ⊆ outN D y` and no arcs to `X`.
  have hYC_all : ∀ y ∈ Y, ∀ c ∈ C, D.Adj y c := by
    intro y hy c hc
    by_contra hnot
    have hyC_le3 : (outN D y ∩ C).card ≤ 3 := by
      have hsub : outN D y ∩ C ⊆ C.erase c := fun w hw =>
        Finset.mem_erase.mpr ⟨by rintro rfl; exact hnot (mem_outN.mp (Finset.mem_inter.mp hw).1),
          (Finset.mem_inter.mp hw).2⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hc, hC4] at this; exact this
    have hsplit : arcCount D Y C = (outN D y ∩ C).card + arcCount D (Y.erase y) C := by
      unfold arcCount; rw [← Finset.add_sum_erase _ _ hy]
    have her : arcCount D (Y.erase y) C ≤ 16 := by
      have := arcCount_le_mul D (Y.erase y) C; rw [Finset.card_erase_of_mem hy, hY5, hC4] at this; exact this
    omega
  have hYX_none : ∀ y ∈ Y, ∀ x ∈ X, ¬ D.Adj y x := fun y hy x hx hyx => by
    have := one_le_arcCount_of_mem hy hx hyx; omega
  -- Apply Lemma S to `A = Y`.
  have hY_out_ne : (setOutN D Y).Nonempty := by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    exact ⟨c, (Finset.mem_sdiff.mp hc).1⟩
  obtain ⟨y₀, hy₀Y, _, _, _, hy₀_lt⟩ := induced_seymour_vertex hD hCE hmin Y hY_out_ne
  have hy₀_out_sdiff : outN D y₀ \ Y = C := by
    ext w
    simp only [Finset.mem_sdiff, mem_outN]
    constructor
    · rintro ⟨hw, hwY⟩
      rcases Finset.mem_union.mp (hY_sub y₀ hy₀Y (mem_outN.mpr hw)) with hwU | hwC
      · rcases Finset.mem_union.mp hwU with hwX | hwY'
        · exact absurd hw (hYX_none y₀ hy₀Y w hwX)
        · exact absurd hwY' hwY
      · exact hwC
    · intro hwC
      exact ⟨hYC_all y₀ hy₀Y w hwC, fun hwY => Finset.disjoint_left.mp hdisjUC (Finset.mem_union_right _ hwY) hwC⟩
  have hsec_le3 : (secondOutN D y₀ \ Y).card ≤ 3 := by rw [hy₀_out_sdiff, hC4] at hy₀_lt; omega
  -- In `C` (`|C| = 4`), `2 * arcCount D C C ≤ 12`, so some `c* ∈ C` has `(outN D c* ∩ C).card ≤ 1`.
  have hCC := two_mul_arcCount_add_nonEdgeCount_self hD C
  rw [hC4] at hCC
  have hc_ex : ∃ c ∈ C, (outN D c ∩ C).card ≤ 1 := by
    by_contra hno; push Not at hno
    have hge8 : 8 ≤ arcCount D C C := by
      calc 8 = C.card * 2 := by rw [hC4]
        _ = ∑ _c ∈ C, 2 := by simp [Finset.sum_const]
        _ ≤ arcCount D C C := Finset.sum_le_sum fun c hc => by have := hno c hc; omega
    omega
  obtain ⟨c, hcC, hcC_le1⟩ := hc_ex
  -- `c` has no arcs to `Y` (since `Y → C` is complete) and `≤ 1` arc to `C`, so `≥ 5` arcs outside `Y ∪ C`.
  have hc_no_Y : ∀ y ∈ Y, ¬ D.Adj c y := fun y hy => hD.2 y c (hYC_all y hy c hcC)
  have hc_sub : outN D c \ (Y ∪ C) ⊆ secondOutN D y₀ \ Y := by
    intro w hw
    rw [Finset.mem_sdiff, mem_outN, Finset.mem_union, not_or] at hw
    refine Finset.mem_sdiff.mpr ⟨mem_secondOutN.mpr ⟨?_, ?_, c, hYC_all y₀ hy₀Y c hcC, hw.1⟩, hw.2.1⟩
    · rintro rfl; exact hw.2.1 hy₀Y
    · intro hy₀w
      rcases Finset.mem_union.mp (hY_sub y₀ hy₀Y (mem_outN.mpr hy₀w)) with hwU | hwC
      · rcases Finset.mem_union.mp hwU with hwX | hwY
        · exact hYX_none y₀ hy₀Y w hwX hy₀w
        · exact hw.2.1 hwY
      · exact hw.2.2 hwC
  have hc_ge6 : 6 ≤ (outN D c).card := by have := hmin_v c; omega
  have hc_inter_YC : (outN D c ∩ (Y ∪ C)).card ≤ 1 := by
    have hsub : outN D c ∩ (Y ∪ C) ⊆ outN D c ∩ C := by
      intro w hw; rw [Finset.mem_inter, Finset.mem_union] at hw
      rcases hw.2 with hwY | hwC
      · exact absurd (mem_outN.mp hw.1) (hc_no_Y w hwY)
      · exact Finset.mem_inter.mpr ⟨hw.1, hwC⟩
    exact le_trans (Finset.card_le_card hsub) hcC_le1
  have hc_sdiff_ge5 : 5 ≤ (outN D c \ (Y ∪ C)).card := by
    have := Finset.card_sdiff_add_card_inter (outN D c) (Y ∪ C); omega
  have h5_le3 := le_trans hc_sdiff_ge5 (Finset.card_le_card hc_sub)
  omega

/-- General `(1, 5)` lemma for `δ = 6, |Y| = 5, |C| = 4`: any `u ∈ X` with `|N⁺(u) ∩ X| = 1`
and `Y ⊆ N⁺(u)` forces `arcCount D Y X = 0` (and hence `False`). -/
private lemma delta6_z4_deg15_false {D : Digraph V} (hD : IsOriented D)
    (hCE : IsMuCE D 1)
    (hmin : ∀ H : Digraph V, IsSubgraph H D → edgeCount H < edgeCount D → ¬ IsMuCE H 1)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC4 : (setOutN D (secondOutN D v) \ outN D v).card = 4)
    {u : V} (huX : u ∈ outN D v) (huX1 : (outN D u ∩ outN D v).card = 1)
    (hYu : secondOutN D v ⊆ outN D u) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set KX₂ := 2 * (∑ x ∈ X, slack D X.card x) + nonEdgeCount D X X + 2 * nonEdgeCount D X Y
  have hCE_nat : ∀ w : V, (secondOutN D w).card < (outN D w).card := fun w => by
    have h := hCE w; rw [one_mul] at h; exact_mod_cast h
  obtain ⟨hdisjXY, hdisjUC, hX_sub, _, _, _, heYX, _⟩ := exact_XY_equations hD v hmin_v
  have heYX' : 2 * arcCount D Y X + KX₂ + X.card * (X.card + 1) = 2 * X.card * Y.card := heYX
  rw [h6, hY5] at heYX'
  have hu_split : (outN D u).card = (outN D u ∩ X).card + (outN D u ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub u huX)]
  have hu6 : (outN D u).card = 6 := by rw [hu_split, huX1, Finset.inter_eq_right.mpr hYu, hY5]
  have hCu : C ⊆ secondOutN D u := C_subset_secondOutN_of_Y_sub hD v hmin_v huX hYu
  set Qu := insert u (outN D u)
  set Su := secondOutN D u ∩ U
  set Ru := U \ (Qu ∪ Su)
  obtain ⟨_, hQu_card, _, hU_split, hno_QuRu, _, hRu_KX₂⟩ := exact_Rx_identity hD v hmin_v huX
  have hU11 : U.card = 11 := by rw [Finset.card_union_of_disjoint hdisjXY, h6, hY5]
  have hQu7 : Qu.card = 7 := by change Qu.card = 1 + (outN D u).card at hQu_card; omega
  have hsplit_u : (secondOutN D u).card = Su.card + (secondOutN D u ∩ C).card :=
    secondOutN_card_split_UC hD v hmin_v huX
  have hCu4 : (secondOutN D u ∩ C).card = 4 := by rw [Finset.inter_eq_right.mpr hCu, hC4]
  have hSu_le1 : Su.card ≤ 1 := by have := hCE_nat u; omega
  have hRu_ge3 : 3 ≤ Ru.card := by change U.card = Qu.card + Su.card + Ru.card at hU_split; omega
  have hRu_sub_X : Ru ⊆ X := by
    intro w hw; rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hw).1 with hX | hY
    · exact hX
    · exact absurd (Finset.mem_union_left _ (Finset.mem_insert_of_mem (hYu hY))) (Finset.mem_sdiff.mp hw).2
  have hKX₂_eq := hRu_KX₂ hRu_sub_X
  change KX₂ = 2 * ∑ x ∈ X \ Ru, slack D X.card x + 2 * Ru.card * (1 + slack D X.card u) +
    Ru.card * (Ru.card - 1) + 2 * arcCount D Ru Su + 2 * nonEdgeCount D Ru Su +
    nonEdgeCount D (X \ Ru) (X \ Ru) + 2 * nonEdgeCount D (X \ Ru) Y at hKX₂_eq
  have hsu : slack D X.card u = 0 := by unfold slack; omega
  have hRu_le3 : Ru.card ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ Ru.card := by omega
    have hmul : 12 ≤ Ru.card * (Ru.card - 1) := Nat.mul_le_mul hge4 (show 3 ≤ Ru.card - 1 by omega)
    rw [hsu] at hKX₂_eq; omega
  have hRu3 : Ru.card = 3 := by omega
  have hSu1 : Su.card = 1 := by change U.card = Qu.card + Su.card + Ru.card at hU_split; omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp huX1
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hSu1
  have ha_mem : a ∈ outN D u ∩ X := ha_eq ▸ Finset.mem_singleton_self a
  have haX : a ∈ X := (Finset.mem_inter.mp ha_mem).2
  have hua : D.Adj u a := mem_outN.mp (Finset.mem_inter.mp ha_mem).1
  have haQu : a ∈ Qu := Finset.mem_insert_of_mem (Finset.mem_inter.mp ha_mem).1
  have hbSu : b ∈ Su := hb_eq ▸ Finset.mem_singleton_self b
  have hbX : b ∈ X := by
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hbSu).2 with hbX | hbY
    · exact hbX
    · exact absurd (mem_outN.mp (hYu hbY)) (mem_secondOutN.mp (Finset.mem_inter.mp hbSu).1).2.1
  have ha_not_Ru : a ∉ Ru := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ haQu)
  have hb_not_Ru : b ∉ Ru := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hbSu)
  -- `a` has `outN D a ∩ X ⊆ {b}` ⇒ `D.Adj a b`, `Y ⊆ outN D a`, `(outN D a).card = 6`.
  have ha_outX_sub : outN D a ∩ X ⊆ {b} := by
    intro w hw; rw [Finset.mem_inter, mem_outN] at hw
    have hw_not_Ru : w ∉ Ru := fun hR => hno_QuRu w hR a haQu hw.1
    have hwQS : w ∈ Qu ∪ Su := by
      by_contra hnot; exact hw_not_Ru (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hw.2, hnot⟩)
    rcases Finset.mem_union.mp hwQS with hQ | hS
    · rcases Finset.mem_insert.mp hQ with heq | hout
      · subst heq; exact absurd hw.1 (hD.2 w a hua)
      · have hw_a : w ∈ outN D u ∩ X := Finset.mem_inter.mpr ⟨hout, hw.2⟩
        rw [ha_eq, Finset.mem_singleton] at hw_a; subst hw_a; exact absurd hw.1 (hD.1 w)
    · rw [← hb_eq]; exact hS
  have ha_split : (outN D a).card = (outN D a ∩ X).card + (outN D a ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub a haX)]
  have ha_outX_le1 : (outN D a ∩ X).card ≤ 1 := by
    have := Finset.card_le_card ha_outX_sub; rw [Finset.card_singleton] at this; exact this
  have ha_outY_le5 : (outN D a ∩ Y).card ≤ 5 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D a) (s₂ := Y)); omega
  have ha_ge6 : 6 ≤ (outN D a).card := by have := hmin_v a; omega
  have ha6 : (outN D a).card = 6 := by omega
  have ha_outX_1 : (outN D a ∩ X).card = 1 := by omega
  have hYa : Y ⊆ outN D a := by
    have heq : outN D a ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    rw [← heq]; exact Finset.inter_subset_left
  have hab : D.Adj a b := by
    have heq : outN D a ∩ X = {b} :=
      Finset.eq_of_subset_of_card_le ha_outX_sub (by rw [Finset.card_singleton]; omega)
    exact mem_outN.mp (Finset.mem_inter.mp (heq ▸ Finset.mem_singleton_self b)).1
  have hCa : C ⊆ secondOutN D a := C_subset_secondOutN_of_Y_sub hD v hmin_v haX hYa
  -- Let `K_b := outN D b ∩ Ru`. Every `w ∈ K_b` is in `secondOutN D a`, disjoint from `C`.
  have hKb_sec : outN D b ∩ Ru ⊆ secondOutN D a := fun w hw => by
    rw [Finset.mem_inter, mem_outN] at hw
    exact mem_secondOutN.mpr ⟨fun heq => ha_not_Ru (heq ▸ hw.2), hno_QuRu w hw.2 a haQu, b, hab, hw.1⟩
  have hKb_le1 : (outN D b ∩ Ru).card ≤ 1 := by
    have hdisj : Disjoint (outN D b ∩ Ru) C :=
      hdisjUC.mono (Finset.Subset.trans Finset.inter_subset_right Finset.sdiff_subset) (Finset.Subset.refl C)
    have hcard := Finset.card_le_card (Finset.union_subset hKb_sec hCa)
    rw [Finset.card_union_of_disjoint hdisj, hC4] at hcard
    have := hCE_nat a; omega
  have hdisj_RuSu : Disjoint Ru Su := by
    rw [Finset.disjoint_left]; intro w hwR hwS
    exact (Finset.mem_sdiff.mp hwR).2 (Finset.mem_union_right _ hwS)
  have hRuSu_add := arcCount_add_arcCount_add_nonEdgeCount_disj hD hdisj_RuSu
  have hSuRu_eq : arcCount D Su Ru = (outN D b ∩ Ru).card := by
    rw [hb_eq]; unfold arcCount; rw [Finset.sum_singleton]
  rw [hRu3, hSu1, hSuRu_eq] at hRuSu_add
  rw [hRu3, hsu] at hKX₂_eq
  -- If `arcCount D Y X = 0`, done by `delta6_eYX_zero_false`!
  rcases Nat.eq_zero_or_pos (arcCount D Y X) with heYX0 | heYX_pos
  · exact delta6_eYX_zero_false hD hCE hmin v hmin_v h6 hY5 hC4 heYX0
  · -- So `arcCount D Y X = 1` and `(outN D b ∩ Ru).card = 1`.
    have hKb1 : (outN D b ∩ Ru).card = 1 := by omega
    -- No vertex of `Y` points to `u`, `a`, or `Ru`; so some `y ∈ Y` points to `b`.
    have hyb_ex : ∃ y ∈ Y, D.Adj y b := by
      by_contra hno; push Not at hno
      have h0 : arcCount D Y X = 0 := by
        apply arcCount_zero_of_no_adj
        intro y hy w hwX hyw
        have hw_not_Ru : w ∉ Ru := fun hR => hno_QuRu w hR y (Finset.mem_insert_of_mem (hYu hy)) hyw
        have hwQS : w ∈ Qu ∪ Su := by
          by_contra hnot; exact hw_not_Ru (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hwX, hnot⟩)
        rcases Finset.mem_union.mp hwQS with hQ | hS
        · rcases Finset.mem_insert.mp hQ with rfl | hout
          · exact hD.2 w y (mem_outN.mp (hYu hy)) hyw
          · have hwa : w ∈ outN D u ∩ X := Finset.mem_inter.mpr ⟨hout, hwX⟩
            rw [ha_eq, Finset.mem_singleton] at hwa; subst hwa
            exact hD.2 w y (mem_outN.mp (hYa hy)) hyw
        · rw [hb_eq, Finset.mem_singleton] at hS; subst hS; exact hno y hy hyw
      omega
    obtain ⟨y, hyY, hyb⟩ := hyb_ex
    have hb_outY_le4 : (outN D b ∩ Y).card ≤ 4 := by
      have hsub : outN D b ∩ Y ⊆ Y.erase y := fun w hw =>
        Finset.mem_erase.mpr ⟨by rintro rfl; exact hD.2 w b hyb (mem_outN.mp (Finset.mem_inter.mp hw).1),
          (Finset.mem_inter.mp hw).2⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hyY, hY5] at this; exact this
    -- `outN D b ∩ X ⊆ insert u (outN D b ∩ Ru)` (since `b ↛ a`, `b ↛ b`, and `X = {u, a, b} ∪ Ru`).
    have hbu : D.Adj b u := by
      by_contra hnot_bu
      have hsub : outN D b ∩ X ⊆ outN D b ∩ Ru := by
        intro w hw; rw [Finset.mem_inter, mem_outN] at hw
        refine Finset.mem_inter.mpr ⟨mem_outN.mpr hw.1, ?_⟩
        by_contra hw_not_Ru
        have hwQS : w ∈ Qu ∪ Su := by
          by_contra hnot; exact hw_not_Ru (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hw.2, hnot⟩)
        rcases Finset.mem_union.mp hwQS with hQ | hS
        · rcases Finset.mem_insert.mp hQ with rfl | hout
          · exact hnot_bu hw.1
          · have hwa : w ∈ outN D u ∩ X := Finset.mem_inter.mpr ⟨hout, hw.2⟩
            rw [ha_eq, Finset.mem_singleton] at hwa; subst hwa
            exact hD.2 w b hab hw.1
        · rw [hb_eq, Finset.mem_singleton] at hS; subst hS; exact hD.1 w hw.1
      have hb_split : (outN D b).card = (outN D b ∩ X).card + (outN D b ∩ Y).card := by
        rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
          ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub b hbX)]
      have hb_ge6 : 6 ≤ (outN D b).card := by have := hmin_v b; omega
      have hle1 : (outN D b ∩ X).card ≤ 1 := le_trans (Finset.card_le_card hsub) (by omega)
      omega
    -- Now `u ∈ secondOutN D a` (via `a → b → u`), disjoint from `(outN D b ∩ Ru) ∪ C`, giving `6 ≤ d⁺⁺(a)`!
    have hu_sec_a : u ∈ secondOutN D a :=
      mem_secondOutN.mpr ⟨fun heq => hD.1 u (heq ▸ hua), hD.2 u a hua, b, hab, hbu⟩
    have hu_not_Ru : u ∉ Ru := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_insert_self u _))
    have hu_not_in : u ∉ (outN D b ∩ Ru) ∪ C := by
      intro hm; rcases Finset.mem_union.mp hm with h1 | h2
      · exact hu_not_Ru (Finset.mem_inter.mp h1).2
      · exact Finset.disjoint_left.mp hdisjUC (Finset.mem_union_left _ huX) h2
    have hdisj : Disjoint (outN D b ∩ Ru) C :=
      hdisjUC.mono (Finset.Subset.trans Finset.inter_subset_right Finset.sdiff_subset) (Finset.Subset.refl C)
    have hcard := Finset.card_le_card (Finset.insert_subset hu_sec_a (Finset.union_subset hKb_sec hCa))
    rw [Finset.card_insert_of_notMem hu_not_in, Finset.card_union_of_disjoint hdisj, hKb1, hC4] at hcard
    have := hCE_nat a; omega

/-- Helper for `δ = 6, |Y| = 5, |C| = 4`: if `w ∈ X` has no incoming arc from `S_in ⊆ U \ {w}`,
then `2 * (S_in.card - 6) ≤ 2 * slack w + 2 * nonEdgeCount D {w} S_in`. -/
private lemma no_in_bound {D : Digraph V} (hD : IsOriented D) (v : V)
    (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card) (h6 : (outN D v).card = 6)
    {w : V} (_hwX : w ∈ outN D v) {S_in : Finset V} (hw_not : w ∉ S_in)
    (hno : ∀ q ∈ S_in, ¬ D.Adj q w) :
    S_in.card ≤ 6 + slack D (outN D v).card w + nonEdgeCount D {w} S_in := by
  have hdisj : Disjoint {w} S_in := Finset.disjoint_singleton_left.mpr hw_not
  have hpair := arcCount_add_arcCount_add_nonEdgeCount_disj hD hdisj
  have hzero : arcCount D S_in {w} = 0 := arcCount_zero_of_no_adj fun q hq z hz => by
    rw [Finset.mem_singleton.mp hz]; exact hno q hq
  have hout : arcCount D {w} S_in = (outN D w ∩ S_in).card := by unfold arcCount; rw [Finset.sum_singleton]
  have hle : (outN D w ∩ S_in).card ≤ (outN D w).card := Finset.card_le_card Finset.inter_subset_left
  have hw_deg : (outN D w).card = 6 + slack D (outN D v).card w := by
    have := hmin_v w; unfold slack; omega
  rw [hzero, hout, Finset.card_singleton, Nat.one_mul] at hpair
  omega

/-- Sub-subcase (I.1) of `δ = 6, z = 4`: `(outN D a₁).card = 6` with `outN D a₁ ∩ X = B_X`. -/
private lemma delta6_z4_a1_two_deg6 {D : Digraph V} (hD : IsOriented D)
    (hCE : IsMuCE D 1)
    (hmin : ∀ H : Digraph V, IsSubgraph H D → edgeCount H < edgeCount D → ¬ IsMuCE H 1)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC4 : (setOutN D (secondOutN D v) \ outN D v).card = 4)
    {x₀ a₁ a₂ w : V} (hx₀X : x₀ ∈ outN D v) (ha₁X : a₁ ∈ outN D v)
    (ha₂X : a₂ ∈ outN D v) (hwX : w ∈ outN D v)
    (hx₀_deg7 : (outN D x₀).card = 7) (hYx₀ : secondOutN D v ⊆ outN D x₀)
    (hx₀a₁ : D.Adj x₀ a₁) (hx₀a₂ : D.Adj x₀ a₂) (hnot_a₁a₂ : ¬ D.Adj a₁ a₂)
    (ha₁₂_ne : a₁ ≠ a₂) (hw_not_Q₀ : ∀ q ∈ insert x₀ (outN D x₀), ¬ D.Adj q w)
    (hw_ne_x₀ : w ≠ x₀) (hw_ne_a₁ : w ≠ a₁) (hw_ne_a₂ : w ≠ a₂)
    (ha₁6 : (outN D a₁).card = 6) (ha₁Y4 : (outN D a₁ ∩ secondOutN D v).card = 4) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set K₂ := 2 * (∑ u ∈ U, slack D X.card u) + nonEdgeCount D U U
  set KX₂ := 2 * (∑ u ∈ X, slack D X.card u) + nonEdgeCount D X X + 2 * nonEdgeCount D X Y
  have hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card := fun u => by
    have h := hCE u; rw [one_mul] at h; exact_mod_cast h
  obtain ⟨hdisjXY, _, hX_sub, _, _, heYC, heYX, _⟩ := exact_XY_equations hD v hmin_v
  have heYC' : 2 * arcCount D Y C + Y.card * Y.card = X.card * X.card + X.card + Y.card + K₂ := heYC
  rw [h6, hY5] at heYC'
  have heYX' : 2 * arcCount D Y X + KX₂ + X.card * (X.card + 1) = 2 * X.card * Y.card := heYX
  rw [h6, hY5] at heYX'
  have hYC_le20 : arcCount D Y C ≤ 20 := by
    have := arcCount_le_mul D Y C; rw [hY5, hC4] at this; exact this
  have hK₂_le18 : K₂ ≤ 18 := by omega
  have hK₂_ge6 : 6 ≤ K₂ := delta6_K2_ge_six hD hCE_nat v hmin_v h6 hY5
  have hU11 : U.card = 11 := by rw [Finset.card_union_of_disjoint hdisjXY, h6, hY5]
  -- Extract the unique `y' ∈ Y \ outN D a₁`.
  have hY_sdiff1 : (Y \ (outN D a₁ ∩ Y)).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := outN D a₁) (s₂ := Y)); omega
  obtain ⟨y', hy'_eq⟩ := Finset.card_eq_one.mp hY_sdiff1
  have hy'Y : y' ∈ Y := (Finset.mem_sdiff.mp (hy'_eq ▸ Finset.mem_singleton_self y')).1
  have hy'_not_a₁ : y' ∉ outN D a₁ := fun h =>
    (Finset.mem_sdiff.mp (hy'_eq ▸ Finset.mem_singleton_self y')).2 (Finset.mem_inter.mpr ⟨h, hy'Y⟩)
  set Ca := secondOutN D a₁ ∩ C
  set Qa := insert a₁ (outN D a₁)
  set Sa := secondOutN D a₁ ∩ U
  set Ra := U \ (Qa ∪ Sa)
  obtain ⟨_, hQa_card, _, hUa_split, _, hRa_K₂, hRa_KX₂⟩ := exact_Rx_identity hD v hmin_v ha₁X
  have hQa7 : Qa.card = 7 := by change Qa.card = 1 + (outN D a₁).card at hQa_card; omega
  have hsplit_a₁ : (secondOutN D a₁).card = Sa.card + Ca.card := secondOutN_card_split_UC hD v hmin_v ha₁X
  have hsec_lt : (secondOutN D a₁).card < 6 := by have := hCE_nat a₁; omega
  have hCa_le4 : Ca.card ≤ 4 := by
    have h := Finset.card_le_card (Finset.inter_subset_right (s₁ := secondOutN D a₁) (s₂ := C))
    change Ca.card ≤ C.card at h; omega
  have ha₁YC_le : arcCount D (outN D a₁ ∩ Y) C ≤ 4 * Ca.card := by
    calc arcCount D (outN D a₁ ∩ Y) C
        ≤ ∑ _y ∈ outN D a₁ ∩ Y, Ca.card := Finset.sum_le_sum fun y hy => Finset.card_le_card fun c hc => by
          rw [Finset.mem_inter] at hy hc ⊢
          exact ⟨mem_secondOutN_of_YC hD v hmin_v ha₁X hy.2 hc.2 (mem_outN.mp hy.1) (mem_outN.mp hc.1), hc.2⟩
      _ = (outN D a₁ ∩ Y).card * Ca.card := by simp [Finset.sum_const]
      _ = 4 * Ca.card := by rw [ha₁Y4]
  have hYC_split : arcCount D Y C = (outN D y' ∩ C).card + arcCount D (outN D a₁ ∩ Y) C := by
    have h1 : arcCount D Y C = arcCount D (Y \ (outN D a₁ ∩ Y)) C + arcCount D (outN D a₁ ∩ Y) C := by
      conv_lhs => rw [← Finset.sdiff_union_of_subset (Finset.inter_subset_right (s₁ := outN D a₁) (s₂ := Y))]
      exact arcCount_union_left D Finset.sdiff_disjoint C
    rw [h1, hy'_eq]; unfold arcCount; rw [Finset.sum_singleton]
  have hy'C_le4 : (outN D y' ∩ C).card ≤ 4 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D y') (s₂ := C)); omega
  have hCa_ge3 : 3 ≤ Ca.card := by omega
  have hRa_K₂' : K₂ = 2 * ∑ u ∈ U \ Ra, slack D X.card u + 2 * Ra.card * (1 + slack D X.card a₁) +
      Ra.card * (Ra.card - 1) + 2 * arcCount D Ra Sa + 2 * arcCount D Ra C + 2 * nonEdgeCount D Ra Sa +
      nonEdgeCount D (U \ Ra) (U \ Ra) := hRa_K₂
  have hsa₁ : slack D X.card a₁ = 0 := by unfold slack; omega
  rw [hsa₁] at hRa_K₂'
  -- Notice `Ra ⊆ {x₀, a₂, w, y'}` since `outN D a₁ ∩ X` has size 2 (`B_X`), so `Qa` has 3 vertices of `X` and 4 of `Y`.
  have ha₁X2 : (outN D a₁ ∩ X).card = 2 := by
    have hsplit : (outN D a₁).card = (outN D a₁ ∩ X).card + (outN D a₁ ∩ Y).card := by
      rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub a₁ ha₁X)]
    omega
  have hx₀_not_Qa : x₀ ∉ Qa := by
    intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
    · exact hD.1 x₀ (h1 ▸ hx₀a₁)
    · exact hD.2 x₀ a₁ hx₀a₁ (mem_outN.mp h2)
  have ha₂_not_Qa : a₂ ∉ Qa := by
    intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
    · exact ha₁₂_ne h1.symm
    · exact hnot_a₁a₂ (mem_outN.mp h2)
  have hw_not_Qa : w ∉ Qa := by
    intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
    · exact hw_ne_a₁ h1
    · exact hw_not_Q₀ a₁ (Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₁)) (mem_outN.mp h2)
  have hy'_not_Qa : y' ∉ Qa := by
    intro hm; rcases Finset.mem_insert.mp hm with rfl | h2
    · exact Finset.disjoint_left.mp hdisjXY ha₁X hy'Y
    · exact hy'_not_a₁ h2
  have hx₀a₂_ne : x₀ ≠ a₂ := fun heq => hD.1 x₀ (heq ▸ hx₀a₂)
  have hQ_sub_U : Qa ⊆ U := Finset.insert_subset (Finset.mem_union_left _ ha₁X) (hX_sub a₁ ha₁X)
  have hU_sdiff_Qa_eq : U \ Qa = {x₀, a₂, w, y'} := by
    have hsub : ({x₀, a₂, w, y'} : Finset V) ⊆ U \ Qa := by
      refine Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx₀X, hx₀_not_Qa⟩)
        (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha₂X, ha₂_not_Qa⟩)
          (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hwX, hw_not_Qa⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hy'Y, hy'_not_Qa⟩))))
    have hcard4 : ({x₀, a₂, w, y'} : Finset V).card = 4 := by
      have hy'x₀ : y' ≠ x₀ := fun h => Finset.disjoint_left.mp hdisjXY hx₀X (h ▸ hy'Y)
      have hy'a₂ : y' ≠ a₂ := fun h => Finset.disjoint_left.mp hdisjXY ha₂X (h ▸ hy'Y)
      have hy'w : y' ≠ w := fun h => Finset.disjoint_left.mp hdisjXY hwX (h ▸ hy'Y)
      rw [Finset.card_insert_of_notMem (by simp [hx₀a₂_ne, hw_ne_x₀.symm, hy'x₀.symm]),
        Finset.card_insert_of_notMem (by simp [hw_ne_a₂.symm, hy'a₂.symm]),
        Finset.card_insert_of_notMem (by simp [hy'w.symm]), Finset.card_singleton]
    have hdiff4 : (U \ Qa).card = 4 := by
      have := Finset.card_sdiff_add_card_eq_card hQ_sub_U; omega
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hRa_sub_4 : Ra ⊆ {x₀, a₂, w, y'} := by
    rw [← hU_sdiff_Qa_eq]
    intro z hz; rw [Finset.mem_sdiff] at hz ⊢
    exact ⟨hz.1, fun hQ => hz.2 (Finset.mem_union_left _ hQ)⟩
  have hSa_sub_4 : Sa ⊆ {x₀, a₂, w, y'} := by
    rw [← hU_sdiff_Qa_eq]
    intro z hz; refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).2, fun hQ => ?_⟩
    have hsec := mem_secondOutN.mp (Finset.mem_inter.mp hz).1
    rcases Finset.mem_insert.mp hQ with rfl | hout
    · exact hsec.1 rfl
    · exact hsec.2.1 (mem_outN.mp hout)
  -- Split on `Ca.card = 4` vs `Ca.card = 3`.
  rcases (show Ca.card = 4 ∨ Ca.card = 3 by omega) with hCa4 | hCa3
  · -- `Ca.card = 4`: `Sa.card ≤ 1`, `Ra.card ≥ 3`, `Ra.card ≤ 3` (else `K₂ ≥ 20 > 18`).
    have hSa_le1 : Sa.card ≤ 1 := by omega
    have hRa_ge3 : 3 ≤ Ra.card := by change U.card = Qa.card + Sa.card + Ra.card at hUa_split; omega
    have hRa_le3 : Ra.card ≤ 3 := by
      by_contra hgt; have hge4 : 4 ≤ Ra.card := by omega
      have hmul : 12 ≤ Ra.card * (Ra.card - 1) := Nat.mul_le_mul hge4 (show 3 ≤ Ra.card - 1 by omega)
      omega
    have hRa3 : Ra.card = 3 := by omega
    have hSa1 : Sa.card = 1 := by change U.card = Qa.card + Sa.card + Ra.card at hUa_split; omega
    -- Cannot have `y' ∈ Ra` (else `K₂ ≥ 12 + 2*(outN D y' ∩ C).card` vs `K₂ ≤ 10 + 2*(outN D y' ∩ C).card`).
    have hy'_not_Ra : y' ∉ Ra := by
      intro hy'Ra
      have h1 : (outN D y' ∩ C).card ≤ arcCount D Ra C :=
        Finset.single_le_sum (f := fun z => (outN D z ∩ C).card) (fun _ _ => Nat.zero_le _) hy'Ra
      rw [hRa3] at hRa_K₂'; omega
    -- Hence `Ra = {x₀, a₂, w} ⊆ X` and `Sa = {y'}`!
    have hRa_eq : Ra = {x₀, a₂, w} := by
      have hsub : Ra ⊆ {x₀, a₂, w} := fun z hz => by
        have h4 := hRa_sub_4 hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
        rcases h4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hz hy'_not_Ra
      have hcard3 : ({x₀, a₂, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx₀a₂_ne, hw_ne_x₀.symm]),
          Finset.card_insert_of_notMem (by simp [hw_ne_a₂.symm]), Finset.card_singleton]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hy'_Sa : y' ∈ Sa := by
      have h1 : y' ∈ Qa ∪ Sa := by
        by_contra hnot; exact hy'_not_Ra (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hy'Y, hnot⟩)
      rcases Finset.mem_union.mp h1 with hQ | hS
      · exact absurd hQ hy'_not_Qa
      · exact hS
    have hSa_eq : Sa = {y'} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hy'_Sa) (by rw [Finset.card_singleton]; omega)).symm
    have hRa_sub_X : Ra ⊆ X := by
      rw [hRa_eq]; exact Finset.insert_subset hx₀X (Finset.insert_subset ha₂X (Finset.singleton_subset_iff.mpr hwX))
    have hKX₂_eq := hRa_KX₂ hRa_sub_X
    change KX₂ = 2 * ∑ x ∈ X \ Ra, slack D X.card x + 2 * Ra.card * (1 + slack D X.card a₁) +
      Ra.card * (Ra.card - 1) + 2 * arcCount D Ra Sa + 2 * nonEdgeCount D Ra Sa +
      nonEdgeCount D (X \ Ra) (X \ Ra) + 2 * nonEdgeCount D (X \ Ra) Y at hKX₂_eq
    rw [hRa3, hsa₁] at hKX₂_eq
    have hx₀Ra : x₀ ∈ Ra := hRa_eq ▸ Finset.mem_insert_self x₀ _
    have ha₂Ra : a₂ ∈ Ra := hRa_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self a₂ _)
    have hwRa : w ∈ Ra := hRa_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    -- `x₀ → y'` and `y' ↛ w` ⇒ `arcCount D Sa Ra ≤ 1`, so `arcCount D Ra Sa + nonEdgeCount D Ra Sa ≥ 2`!
    have hdisj_RaSa : Disjoint Ra Sa := by
      rw [Finset.disjoint_left]; intro z hzR hzS
      exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_right _ hzS)
    have hRaSa_add := arcCount_add_arcCount_add_nonEdgeCount_disj hD hdisj_RaSa
    rw [hRa3, hSa1, Nat.mul_one] at hRaSa_add
    have hSaRa_eq : arcCount D Sa Ra = (outN D y' ∩ Ra).card := by
      rw [hSa_eq]; unfold arcCount; rw [Finset.sum_singleton]
    have hSaRa_sub : outN D y' ∩ Ra ⊆ {a₂} := by
      intro z hz; rw [Finset.mem_inter, mem_outN] at hz
      have h2 := hz.2; rw [hRa_eq] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      · exact absurd hz.1 (hD.2 z y' (mem_outN.mp (hYx₀ hy'Y)))
      · exact Finset.mem_singleton_self z
      · exact absurd hz.1 (hw_not_Q₀ y' (Finset.mem_insert_of_mem (hYx₀ hy'Y)))
    have hSaRa_le1 : arcCount D Sa Ra ≤ 1 := by
      rw [hSaRa_eq]; have := Finset.card_le_card hSaRa_sub; rw [Finset.card_singleton] at this; exact this
    rcases Nat.eq_zero_or_pos (arcCount D Y X) with heYX0 | heYX_pos
    · exact delta6_eYX_zero_false hD hCE hmin v hmin_v h6 hY5 hC4 heYX0
    · -- `arcCount D Y X = 1`, `KX₂ = 16`, `arcCount D Sa Ra = 1` (so `y' → a₂`), AND `nonEdgeCount D (X \ Ra) Y = 0` (so `y' → a₁`)!
      have hSaRa1 : (outN D y' ∩ Ra).card = 1 := by omega
      have hne_zero : nonEdgeCount D (X \ Ra) Y = 0 := by omega
      have hy'a₂ : D.Adj y' a₂ := by
        have heq : outN D y' ∩ Ra = {a₂} :=
          Finset.eq_of_subset_of_card_le hSaRa_sub (by rw [Finset.card_singleton]; omega)
        exact mem_outN.mp (Finset.mem_inter.mp (heq ▸ Finset.mem_singleton_self a₂)).1
      have ha₁_not_Ra : a₁ ∉ Ra := fun h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_insert_self a₁ _))
      have hy'a₁ : D.Adj y' a₁ :=
        adj_of_nonEdgeCount_zero hne_zero (Finset.mem_sdiff.mpr ⟨ha₁X, ha₁_not_Ra⟩) hy'Y
          (fun h => Finset.disjoint_left.mp hdisjXY ha₁X (h ▸ hy'Y)) (fun h => hy'_not_a₁ (mem_outN.mpr h))
      have h2_le : 2 ≤ arcCount D Y X := by
        have h1 : (outN D y' ∩ X).card ≤ arcCount D Y X :=
          Finset.single_le_sum (f := fun z => (outN D z ∩ X).card) (fun _ _ => Nat.zero_le _) hy'Y
        have hsub : ({a₁, a₂} : Finset V) ⊆ outN D y' ∩ X :=
          Finset.insert_subset (Finset.mem_inter.mpr ⟨mem_outN.mpr hy'a₁, ha₁X⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_outN.mpr hy'a₂, ha₂X⟩))
        have hcard := Finset.card_le_card hsub; rw [Finset.card_pair ha₁₂_ne] at hcard
        omega
      omega
  · -- `Ca.card = 3`: `K₂ ≤ 2 + 2*(outN D y' ∩ C).card ≤ 10`, `Sa.card ≤ 2`, `Ra.card ≥ 2`.
    have hK₂_le_y' : K₂ ≤ 2 + 2 * (outN D y' ∩ C).card := by omega
    have hK₂_le10 : K₂ ≤ 10 := by omega
    have hSa_le2 : Sa.card ≤ 2 := by omega
    have hRa_ge2 : 2 ≤ Ra.card := by change U.card = Qa.card + Sa.card + Ra.card at hUa_split; omega
    have hRa_le2 : Ra.card ≤ 2 := by
      by_contra hgt; have hge3 : 3 ≤ Ra.card := by omega
      have hmul : 6 ≤ Ra.card * (Ra.card - 1) := Nat.mul_le_mul hge3 (show 2 ≤ Ra.card - 1 by omega)
      omega
    have hRa2 : Ra.card = 2 := by omega
    have hSa2 : Sa.card = 2 := by change U.card = Qa.card + Sa.card + Ra.card at hUa_split; omega
    rw [hRa2] at hRa_K₂'
    have hy'_not_Ra : y' ∉ Ra := by
      intro hy'Ra
      have h1 : (outN D y' ∩ C).card ≤ arcCount D Ra C :=
        Finset.single_le_sum (f := fun z => (outN D z ∩ C).card) (fun _ _ => Nat.zero_le _) hy'Ra
      omega
    have hy'_Sa : y' ∈ Sa := by
      have h1 : y' ∈ Qa ∪ Sa := by
        by_contra hnot; exact hy'_not_Ra (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hy'Y, hnot⟩)
      rcases Finset.mem_union.mp h1 with hQ | hS
      · exact absurd hQ hy'_not_Qa
      · exact hS
    have hRa_sub3 : Ra ⊆ {x₀, a₂, w} := fun z hz => by
      have h4 := hRa_sub_4 hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
      rcases h4 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hz hy'_not_Ra
    have hdisj_RaSa : Disjoint Ra Sa := by
      rw [Finset.disjoint_left]; intro z hzR hzS
      exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_right _ hzS)
    have hRaSa_add := arcCount_add_arcCount_add_nonEdgeCount_disj hD hdisj_RaSa
    rw [hRa2, hSa2] at hRaSa_add
    by_cases hx₀_Ra : x₀ ∈ Ra
    · by_cases hw_Ra : w ∈ Ra
      · -- `Ra = {x₀, w}`, `Sa = {a₂, y'}`: `arcCount D Sa Ra = 0`, so `arcCount D Ra Sa + nonEdgeCount D Ra Sa = 4` ⇒ `K₂ ≥ 14 > 10`!
        have hRa_eq : Ra = {x₀, w} :=
          (Finset.eq_of_subset_of_card_le (Finset.insert_subset hx₀_Ra (Finset.singleton_subset_iff.mpr hw_Ra))
            (by rw [Finset.card_pair hw_ne_x₀.symm, hRa2])).symm
        have ha₂_Sa : a₂ ∈ Sa := by
          have ha₂_not_Ra : a₂ ∉ Ra := by rw [hRa_eq]; simp [hx₀a₂_ne.symm, hw_ne_a₂.symm]
          have h1 : a₂ ∈ Qa ∪ Sa := by
            by_contra hnot; exact ha₂_not_Ra (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha₂X, hnot⟩)
          rcases Finset.mem_union.mp h1 with hQ | hS
          · exact absurd hQ ha₂_not_Qa
          · exact hS
        have hSa_eq : Sa = {a₂, y'} :=
          (Finset.eq_of_subset_of_card_le (Finset.insert_subset ha₂_Sa (Finset.singleton_subset_iff.mpr hy'_Sa))
            (by rw [Finset.card_pair (fun h => Finset.disjoint_left.mp hdisjXY ha₂X (by rw [h]; exact hy'Y)), hSa2])).symm
        have hSaRa0 : arcCount D Sa Ra = 0 := by
          apply arcCount_zero_of_no_adj
          intro s hs r hr hsr
          rw [hSa_eq] at hs; rw [hRa_eq] at hr
          rcases Finset.mem_insert.mp hs with rfl | hs2
          · rcases Finset.mem_insert.mp hr with rfl | hr2
            · exact hD.2 r s hx₀a₂ hsr
            · rw [Finset.mem_singleton.mp hr2] at hsr
              exact hw_not_Q₀ s (Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₂)) hsr
          · rw [Finset.mem_singleton.mp hs2] at hsr
            rcases Finset.mem_insert.mp hr with rfl | hr2
            · exact hD.2 r y' (mem_outN.mp (hYx₀ hy'Y)) hsr
            · rw [Finset.mem_singleton.mp hr2] at hsr
              exact hw_not_Q₀ y' (Finset.mem_insert_of_mem (hYx₀ hy'Y)) hsr
        omega
      · -- `Ra = {x₀, a₂}`, `Sa = {w, y'}`: use `no_in_bound` on `w` + `x₀ → y'` ⇒ `K₂ ≥ 6 + 4 + 2 = 12 > 10`!
        have ha₂_Ra : a₂ ∈ Ra := by
          by_contra ha₂_not
          have hsub : Ra ⊆ {x₀} := fun z hz => by
            have h3 := hRa_sub3 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢
            rcases h3 with rfl | rfl | rfl
            · rfl
            · exact absurd hz ha₂_not
            · exact absurd hz hw_Ra
          have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
        have hRa_eq : Ra = {x₀, a₂} :=
          (Finset.eq_of_subset_of_card_le (Finset.insert_subset hx₀_Ra (Finset.singleton_subset_iff.mpr ha₂_Ra))
            (by rw [Finset.card_pair hx₀a₂_ne, hRa2])).symm
        have hw_Sa : w ∈ Sa := by
          have h1 : w ∈ Qa ∪ Sa := by
            by_contra hnot; exact hw_Ra (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hwX, hnot⟩)
          rcases Finset.mem_union.mp h1 with hQ | hS
          · exact absurd hQ hw_not_Qa
          · exact hS
        -- `S_in := Ra ∪ (insert a₁ Y)` has size `2 + 6 = 8`, disjoint from `{w}`, no arcs to `w`.
        set B_in := insert a₁ Y
        have hdisj_RaB : Disjoint Ra B_in := by
          rw [hRa_eq, Finset.disjoint_left]; intro z hz1 hz2
          rcases Finset.mem_insert.mp hz2 with rfl | hzY
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with h1 | h2
            · exact hD.1 x₀ (h1 ▸ hx₀a₁)
            · exact ha₁₂_ne h2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact Finset.disjoint_left.mp hdisjXY hx₀X hzY
            · exact Finset.disjoint_left.mp hdisjXY ha₂X hzY
        have hB_card : B_in.card = 6 := by
          rw [Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hdisjXY ha₁X h), hY5]
        have hw_not_in : w ∉ Ra ∪ B_in := by
          intro hm; rcases Finset.mem_union.mp hm with h1 | h2
          · exact hw_Ra h1
          · rcases Finset.mem_insert.mp h2 with rfl | hY
            · exact hw_ne_a₁ rfl
            · exact Finset.disjoint_left.mp hdisjXY hwX hY
        have hno_w : ∀ q ∈ Ra ∪ B_in, ¬ D.Adj q w := by
          intro q hq
          rcases Finset.mem_union.mp hq with h1 | h2
          · rw [hRa_eq] at h1; rcases Finset.mem_insert.mp h1 with rfl | h1'
            · exact hw_not_Q₀ q (Finset.mem_insert_self q _)
            · rw [Finset.mem_singleton.mp h1']
              exact hw_not_Q₀ a₂ (Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₂))
          · rcases Finset.mem_insert.mp h2 with rfl | hY
            · exact hw_not_Q₀ q (Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₁))
            · exact hw_not_Q₀ q (Finset.mem_insert_of_mem (hYx₀ hY))
        have hwb := no_in_bound hD v hmin_v h6 hwX hw_not_in hno_w
        change (Ra ∪ B_in).card ≤ 6 + slack D X.card w + nonEdgeCount D {w} (Ra ∪ B_in) at hwb
        rw [Finset.card_union_of_disjoint hdisj_RaB, hRa2, hB_card,
          nonEdgeCount_union_right D {w} hdisj_RaB] at hwb
        -- `2 * nonEdgeCount D {w} B_in ≤ nonEdgeCount D (U \ Ra) (U \ Ra)` since `w ∈ U \ Ra` and `B_in ⊆ (U \ Ra).erase w`!
        have hw_URa : w ∈ U \ Ra := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hwX, hw_Ra⟩
        have hB_sub_er : B_in ⊆ (U \ Ra).erase w := by
          intro z hz; refine Finset.mem_erase.mpr ⟨fun heq => hw_not_in (Finset.mem_union_right _ (heq ▸ hz)), ?_⟩
          refine Finset.mem_sdiff.mpr ⟨?_, fun hR => Finset.disjoint_left.mp hdisj_RaB hR hz⟩
          rcases Finset.mem_insert.mp hz with rfl | hY
          · exact Finset.mem_union_left _ ha₁X
          · exact Finset.mem_union_right _ hY
        have hne_URa : 2 * nonEdgeCount D {w} B_in ≤ nonEdgeCount D (U \ Ra) (U \ Ra) := by
          have hpart : U \ Ra = {w} ∪ (U \ Ra).erase w := (Finset.insert_erase hw_URa).symm
          have hdisj_w : Disjoint {w} ((U \ Ra).erase w) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase w _)
          have h1 := nonEdgeCount_partition D hdisj_w
          rw [← hpart] at h1
          have h2 : nonEdgeCount D {w} B_in ≤ nonEdgeCount D {w} ((U \ Ra).erase w) := by
            rw [nonEdgeCount_symm D {w} B_in, nonEdgeCount_symm D {w} ((U \ Ra).erase w)]
            unfold nonEdgeCount; exact Finset.sum_le_sum_of_subset hB_sub_er
          omega
        have hne_RaSa : nonEdgeCount D {w} Ra ≤ nonEdgeCount D Ra Sa := by
          rw [nonEdgeCount_symm D {w} Ra, nonEdgeCount_symm D Ra Sa, nonEdgeCount_symm D Ra {w}]
          unfold nonEdgeCount; exact Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hw_Sa)
        have hsw_le : slack D X.card w ≤ ∑ u ∈ U \ Ra, slack D X.card u :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw_URa
        have harc_ge1 : 1 ≤ arcCount D Ra Sa :=
          one_le_arcCount_of_mem hx₀_Ra hy'_Sa (mem_outN.mp (hYx₀ hy'Y))
        omega
    · -- `x₀ ∉ Ra`: `Ra = {a₂, w}`, `Sa = {x₀, y'}`: `slack x₀ = 1` + `w` has no arcs from `{x₀, y'}` ⇒ `K₂ ≥ 6 + 2 + 4 = 12 > 10`!
      have ha₂_Ra : a₂ ∈ Ra := by
        by_contra hnot
        have hsub : Ra ⊆ {w} := fun z hz => by
          have h3 := hRa_sub3 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢
          rcases h3 with rfl | rfl | rfl
          · exact absurd hz hx₀_Ra
          · exact absurd hz hnot
          · rfl
        have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
      have hw_Ra : w ∈ Ra := by
        by_contra hnot
        have hsub : Ra ⊆ {a₂} := fun z hz => by
          have h3 := hRa_sub3 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢
          rcases h3 with rfl | rfl | rfl
          · exact absurd hz hx₀_Ra
          · rfl
          · exact absurd hz hnot
        have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
      have hx₀_Sa : x₀ ∈ Sa := by
        have h1 : x₀ ∈ Qa ∪ Sa := by
          by_contra hnot; exact hx₀_Ra (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx₀X, hnot⟩)
        rcases Finset.mem_union.mp h1 with hQ | hS
        · exact absurd hQ hx₀_not_Qa
        · exact hS
      have hSa_eq : Sa = {x₀, y'} :=
        (Finset.eq_of_subset_of_card_le (Finset.insert_subset hx₀_Sa (Finset.singleton_subset_iff.mpr hy'_Sa))
          (by rw [Finset.card_pair (fun h => Finset.disjoint_left.mp hdisjXY hx₀X (by rw [h]; exact hy'Y)), hSa2])).symm
      have hRa_eq : Ra = {a₂, w} :=
        (Finset.eq_of_subset_of_card_le (Finset.insert_subset ha₂_Ra (Finset.singleton_subset_iff.mpr hw_Ra))
          (by rw [Finset.card_pair hw_ne_a₂.symm, hRa2])).symm
      -- `w` has no incoming arc from `Sa = {x₀, y'}`, so `arcCount D Sa {w} = 0`, hence `arcCount D Sa Ra ≤ 2`.
      have hSaRa_le2 : arcCount D Sa Ra ≤ 2 := by
        have hsplit : arcCount D Sa Ra = arcCount D Sa {a₂} + arcCount D Sa {w} := by
          rw [hRa_eq]; exact arcCount_union_right D Sa (Finset.disjoint_singleton.mpr hw_ne_a₂.symm)
        have hw0 : arcCount D Sa {w} = 0 := by
          apply arcCount_zero_of_no_adj; intro s hs z hz
          rw [Finset.mem_singleton.mp hz]
          rw [hSa_eq] at hs
          rcases Finset.mem_insert.mp hs with rfl | hs2
          · exact hw_not_Q₀ s (Finset.mem_insert_self s _)
          · rw [Finset.mem_singleton.mp hs2]; exact hw_not_Q₀ y' (Finset.mem_insert_of_mem (hYx₀ hy'Y))
        have ha₂_le2 : arcCount D Sa {a₂} ≤ 2 := by
          have := arcCount_le_mul D Sa {a₂}; rw [hSa2, Finset.card_singleton] at this; exact this
        omega
      have hsx₀_le : 1 ≤ ∑ u ∈ U \ Ra, slack D X.card u := by
        have h1 : slack D X.card x₀ ≤ ∑ u ∈ U \ Ra, slack D X.card u :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx₀X, hx₀_Ra⟩)
        have h2 : slack D X.card x₀ = 1 := by unfold slack; omega
        omega
      omega

/-- Sub-subcase (I.2) of `δ = 6, z = 4`: `(outN D a₁).card = 7`, `outN D a₁ ∩ X = B_X`, `Y ⊆ outN D a₁`. -/
private lemma delta6_z4_a1_two_deg7 {D : Digraph V} (hD : IsOriented D)
    (hCE : IsMuCE D 1)
    (hmin : ∀ H : Digraph V, IsSubgraph H D → edgeCount H < edgeCount D → ¬ IsMuCE H 1)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC4 : (setOutN D (secondOutN D v) \ outN D v).card = 4)
    {x₀ a₁ a₂ b₁ b₂ w : V}
    (hx₀X : x₀ ∈ outN D v) (ha₁X : a₁ ∈ outN D v) (ha₂X : a₂ ∈ outN D v)
    (hb₁X : b₁ ∈ outN D v) (hb₂X : b₂ ∈ outN D v) (hwX : w ∈ outN D v)
    (hX_eq : outN D v = {x₀, a₁, a₂, b₁, b₂, w})
    (hX_disj_all : x₀ ≠ a₁ ∧ x₀ ≠ a₂ ∧ x₀ ≠ b₁ ∧ x₀ ≠ b₂ ∧ x₀ ≠ w ∧
      a₁ ≠ a₂ ∧ a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₁ ≠ w ∧
      a₂ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₂ ≠ w ∧ b₁ ≠ b₂ ∧ b₁ ≠ w ∧ b₂ ≠ w)
    (hx₀_deg7 : (outN D x₀).card = 7) (hYx₀ : secondOutN D v ⊆ outN D x₀)
    (hx₀a₁ : D.Adj x₀ a₁) (hx₀a₂ : D.Adj x₀ a₂)
    (hnot_x₀b₁ : ¬ D.Adj x₀ b₁) (hnot_x₀b₂ : ¬ D.Adj x₀ b₂)
    (hw_not_Q₀ : ∀ q ∈ insert x₀ (outN D x₀), ¬ D.Adj q w)
    (ha₁_deg7 : (outN D a₁).card = 7) (hYa₁ : secondOutN D v ⊆ outN D a₁)
    (ha₁b₁ : D.Adj a₁ b₁) (ha₁b₂ : D.Adj a₁ b₂) (hnot_b₁b₂ : ¬ D.Adj b₁ b₂) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set K₂ := 2 * (∑ u ∈ U, slack D X.card u) + nonEdgeCount D U U
  set KX₂ := 2 * (∑ u ∈ X, slack D X.card u) + nonEdgeCount D X X + 2 * nonEdgeCount D X Y
  have hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card := fun u => by
    have h := hCE u; rw [one_mul] at h; exact_mod_cast h
  obtain ⟨hdisjXY, hdisjUC, hX_sub, _, hK₂_split, heYC, heYX, _⟩ := exact_XY_equations hD v hmin_v
  have heYC' : 2 * arcCount D Y C + Y.card * Y.card = X.card * X.card + X.card + Y.card + K₂ := heYC
  rw [h6, hY5] at heYC'
  have heYX' : 2 * arcCount D Y X + KX₂ + X.card * (X.card + 1) = 2 * X.card * Y.card := heYX
  rw [h6, hY5] at heYX'
  have hK₂_s : K₂ = KX₂ + 2 * ∑ y ∈ Y, slack D X.card y + nonEdgeCount D Y Y := hK₂_split
  have hU11 : U.card = 11 := by rw [Finset.card_union_of_disjoint hdisjXY, h6, hY5]
  -- Look at `Ra` for `a₁`: `C ⊆ secondOutN D a₁`, `Sa.card ≤ 2`, `Ra.card ≥ 1`, `Ra ⊆ {x₀, a₂, w}`.
  set Qa := insert a₁ (outN D a₁)
  set Sa := secondOutN D a₁ ∩ U
  set Ra := U \ (Qa ∪ Sa)
  obtain ⟨_, hQa_card, _, hUa_split, hno_QaRa, _, _⟩ := exact_Rx_identity hD v hmin_v ha₁X
  have hQa8 : Qa.card = 8 := by change Qa.card = 1 + (outN D a₁).card at hQa_card; omega
  have hCa₁ : C ⊆ secondOutN D a₁ := C_subset_secondOutN_of_Y_sub hD v hmin_v ha₁X hYa₁
  have hsplit_a₁ : (secondOutN D a₁).card = Sa.card + (secondOutN D a₁ ∩ C).card :=
    secondOutN_card_split_UC hD v hmin_v ha₁X
  have hCa₁4 : (secondOutN D a₁ ∩ C).card = 4 := by rw [Finset.inter_eq_right.mpr hCa₁, hC4]
  have hSa_le2 : Sa.card ≤ 2 := by have := hCE_nat a₁; omega
  have hRa_ge1 : 1 ≤ Ra.card := by change U.card = Qa.card + Sa.card + Ra.card at hUa_split; omega
  have hRa_sub3 : Ra ⊆ {x₀, a₂, w} := by
    intro z hz
    have hzU := (Finset.mem_sdiff.mp hz).1
    have hz_notQ : z ∉ Qa := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h)
    rcases Finset.mem_union.mp hzU with hzX | hzY
    · rw [hX_eq] at hzX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzX ⊢
      rcases hzX with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd (Finset.mem_insert_self z _) hz_notQ
      · exact Or.inr (Or.inl rfl)
      · exact absurd (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₁)) hz_notQ
      · exact absurd (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₂)) hz_notQ
      · exact Or.inr (Or.inr rfl)
    · exact absurd (Finset.mem_insert_of_mem (hYa₁ hzY)) hz_notQ
  -- `b₁` cannot point to `a₁`, `b₁`, `b₂`, or `Ra`, so `outN D b₁ ∩ X ⊆ {x₀, a₂, w} \ Ra`.
  have hb₁_outX_sub : outN D b₁ ∩ X ⊆ ({x₀, a₂, w} : Finset V) \ Ra := by
    intro z hz; rw [Finset.mem_inter, mem_outN] at hz
    have hz_not_Ra : z ∉ Ra := fun hR =>
      hno_QaRa z hR b₁ (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₁)) hz.1
    refine Finset.mem_sdiff.mpr ⟨?_, hz_not_Ra⟩
    have hzX := hz.2; rw [hX_eq] at hzX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzX ⊢
    rcases hzX with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hz.1 (hD.2 z b₁ ha₁b₁)
    · exact Or.inr (Or.inl rfl)
    · exact absurd hz.1 (hD.1 z)
    · exact absurd hz.1 hnot_b₁b₂
    · exact Or.inr (Or.inr rfl)
  have hb₁_split : (outN D b₁).card = (outN D b₁ ∩ X).card + (outN D b₁ ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub b₁ hb₁X)]
  have hb₁_ge6 : 6 ≤ (outN D b₁).card := by have := hmin_v b₁; omega
  have hb₁_Y_le5 : (outN D b₁ ∩ Y).card ≤ 5 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D b₁) (s₂ := Y)); omega
  -- If `(outN D b₁ ∩ X).card ≤ 1`, then `= 1` and `Y ⊆ outN D b₁`, done by `delta6_z4_deg15_false`!
  by_cases hb₁X_le1 : (outN D b₁ ∩ X).card ≤ 1
  · have hb₁X1 : (outN D b₁ ∩ X).card = 1 := by omega
    have hYb₁ : Y ⊆ outN D b₁ := by
      have heq : outN D b₁ ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← heq]; exact Finset.inter_subset_left
    exact delta6_z4_deg15_false hD hCE hmin v hmin_v h6 hY5 hC4 hb₁X hb₁X1 hYb₁
  -- So `2 ≤ (outN D b₁ ∩ X).card`, hence `Ra.card = 1` and `outN D b₁ ∩ X = {x₀, a₂, w} \ Ra`!
  have h3_card : ({x₀, a₂, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hX_disj_all.2.1, hX_disj_all.2.2.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.1]), Finset.card_singleton]
  have hsdiff_card : (({x₀, a₂, w} : Finset V) \ Ra).card + Ra.card = 3 := by
    have := Finset.card_sdiff_add_card_eq_card hRa_sub3; omega
  have hle_sdiff := Finset.card_le_card hb₁_outX_sub
  have hRa1 : Ra.card = 1 := by omega
  have hb₁X2 : (outN D b₁ ∩ X).card = 2 := by omega
  have hb₁_outX_eq : outN D b₁ ∩ X = ({x₀, a₂, w} : Finset V) \ Ra :=
    Finset.eq_of_subset_of_card_le hb₁_outX_sub (by omega)
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hRa1
  have hr_Ra : r ∈ Ra := hr_eq ▸ Finset.mem_singleton_self r
  have hr_mem3 : r ∈ ({x₀, a₂, w} : Finset V) := hRa_sub3 hr_Ra
  -- Helper: once `12 ≤ KX₂`, `arcCount D Y C ≥ 17`, so any 4 vertices of `Y` reach all 4 of `C`!
  have h4Y_C : 12 ≤ KX₂ → ∀ u ∈ X, 4 ≤ (outN D u ∩ Y).card → C ⊆ secondOutN D u := by
    intro h12 u hu h4
    apply C_subset_secondOutN_of_arcCount hD v hmin_v hu Finset.inter_subset_right Finset.inter_subset_left
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := outN D u) (s₂ := Y))
    have hle5 : (outN D u ∩ Y).card ≤ 5 := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D u) (s₂ := Y)); omega
    change (outN D u ∩ Y).card * (C.card - 1) + (Y \ (outN D u ∩ Y)).card * C.card < arcCount D Y C
    rw [hC4]; omega
  -- Helper: `w`'s contribution from `S_w = {x₀, a₁, a₂} ∪ Y` (size 8).
  have hw_bound8 : 4 ≤ 2 * slack D X.card w + 2 * nonEdgeCount D {w} ({x₀, a₁, a₂} : Finset V) +
      2 * nonEdgeCount D {w} Y := by
    have hdisj_3Y : Disjoint ({x₀, a₁, a₂} : Finset V) Y := by
      rw [Finset.disjoint_left]; intro z hz hzY
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hdisjXY hx₀X hzY
      · exact Finset.disjoint_left.mp hdisjXY ha₁X hzY
      · exact Finset.disjoint_left.mp hdisjXY ha₂X hzY
    have hw_not_in : w ∉ ({x₀, a₁, a₂} : Finset V) ∪ Y := by
      intro hm; rcases Finset.mem_union.mp hm with h1 | h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h | h
        · exact hX_disj_all.2.2.2.2.1 h.symm
        · exact hX_disj_all.2.2.2.2.2.2.2.2.1 h.symm
        · exact hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.1 h.symm
      · exact Finset.disjoint_left.mp hdisjXY hwX h2
    have hno : ∀ q ∈ ({x₀, a₁, a₂} : Finset V) ∪ Y, ¬ D.Adj q w := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl
        · exact hw_not_Q₀ q (Finset.mem_insert_self q _)
        · exact hw_not_Q₀ q (Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₁))
        · exact hw_not_Q₀ q (Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₂))
      · exact hw_not_Q₀ q (Finset.mem_insert_of_mem (hYx₀ h2))
    have hwb := no_in_bound hD v hmin_v h6 hwX hw_not_in hno
    change (({x₀, a₁, a₂} : Finset V) ∪ Y).card ≤ 6 + slack D X.card w + nonEdgeCount D {w} (({x₀, a₁, a₂} : Finset V) ∪ Y) at hwb
    have hc3 : ({x₀, a₁, a₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hX_disj_all.1, hX_disj_all.2.1]),
        Finset.card_insert_of_notMem (by simp [hX_disj_all.2.2.2.2.2.1]), Finset.card_singleton]
    rw [Finset.card_union_of_disjoint hdisj_3Y, hc3, hY5, nonEdgeCount_union_right D {w} hdisj_3Y] at hwb
    omega
  -- Helper: `2 * nonEdgeCount D {w} A ≤ nonEdgeCount D X X` for `A ⊆ X.erase w`.
  have hne_w_XX : ∀ A : Finset V, A ⊆ X.erase w → 2 * nonEdgeCount D {w} A ≤ nonEdgeCount D X X := by
    intro A hA
    have hpart : X = {w} ∪ X.erase w := (Finset.insert_erase hwX).symm
    have hdisj : Disjoint {w} (X.erase w) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase w _)
    have h1 := nonEdgeCount_partition D hdisj; rw [← hpart] at h1
    have h2 : nonEdgeCount D {w} A ≤ nonEdgeCount D {w} (X.erase w) := by
      rw [nonEdgeCount_symm D {w} A, nonEdgeCount_symm D {w} (X.erase w)]
      unfold nonEdgeCount; exact Finset.sum_le_sum_of_subset hA
    omega
  have hsx₀ : slack D X.card x₀ = 1 := by unfold slack; omega
  have hsa₁ : slack D X.card a₁ = 1 := by unfold slack; omega
  -- Helper: when `b₁` reaches `a₂`, `w` has no in-neighbors in `Y`, `x₀, a₁, b₁ → Y`, and `KX₂ ≥ 14`,
  -- we can eliminate `a₂` and `b₂` cleanly!
  -- Split into the 3 cases `r = x₀`, `r = a₂`, `r = w`!
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem3
  rcases hr_mem3 with hrx₀ | hra₂ | hrw
  · subst r
    -- CASE `r = x₀`: `x₀ ∈ Ra`, so `b₁ → a₂`, `b₁ → w`, AND `m(x₀, {b₁, b₂}) = 2` ⇒ `KX₂ ≥ 12`!
    have hb₁a₂ : D.Adj b₁ a₂ := by
      have : a₂ ∈ outN D b₁ ∩ X := by
        rw [hb₁_outX_eq, hr_eq]; simp [hX_disj_all.2.1.symm]
      exact mem_outN.mp (Finset.mem_inter.mp this).1
    have hb₁w : D.Adj b₁ w := by
      have : w ∈ outN D b₁ ∩ X := by
        rw [hb₁_outX_eq, hr_eq]; simp [hX_disj_all.2.2.2.2.1.symm]
      exact mem_outN.mp (Finset.mem_inter.mp this).1
    -- Prove `12 ≤ KX₂`: `4` from `slack x₀ + slack a₁`, `4` from `w`, `4` from `nonEdgeCount D {x₀} {b₁, b₂}`!
    have hKX₂_ge12 : 12 ≤ KX₂ := by
      have hne_x₀B : 2 ≤ nonEdgeCount D {x₀} ({b₁, b₂} : Finset V) := by
        have h1 : 1 ≤ nonEdgeCount D {x₀} {b₁} :=
          one_le_nonEdgeCount_of_mem (Finset.mem_singleton_self x₀) (Finset.mem_singleton_self b₁)
            hX_disj_all.2.2.1.symm hnot_x₀b₁ (hno_QaRa x₀ hr_Ra b₁ (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₁)))
        have h2 : 1 ≤ nonEdgeCount D {x₀} {b₂} :=
          one_le_nonEdgeCount_of_mem (Finset.mem_singleton_self x₀) (Finset.mem_singleton_self b₂)
            hX_disj_all.2.2.2.1.symm hnot_x₀b₂ (hno_QaRa x₀ hr_Ra b₂ (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₂)))
        rw [show ({b₁, b₂} : Finset V) = {b₁} ∪ {b₂} from rfl,
          nonEdgeCount_union_right D {x₀} (Finset.disjoint_singleton.mpr hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.2.1)]
        omega
      -- Partition `X = {w} ∪ {x₀} ∪ {a₁, a₂, b₁, b₂}` so `2 * nonEdgeCount D {w} {x₀, a₁, a₂} + 2 * nonEdgeCount D {x₀} {b₁, b₂} ≤ nonEdgeCount D X X`!
      have hne_XX : 2 * nonEdgeCount D {w} ({x₀, a₁, a₂} : Finset V) +
          2 * nonEdgeCount D {x₀} ({b₁, b₂} : Finset V) ≤ nonEdgeCount D X X := by
        have hpart1 : X = {w} ∪ X.erase w := (Finset.insert_erase hwX).symm
        have hdisj1 : Disjoint {w} (X.erase w) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase w _)
        have hp1 := nonEdgeCount_partition D hdisj1; rw [← hpart1] at hp1
        have hx₀_er : x₀ ∈ X.erase w := Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.1, hx₀X⟩
        have hpart2 : X.erase w = {x₀} ∪ (X.erase w).erase x₀ := (Finset.insert_erase hx₀_er).symm
        have hdisj2 : Disjoint {x₀} ((X.erase w).erase x₀) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x₀ _)
        have hp2 := nonEdgeCount_partition D hdisj2; rw [← hpart2] at hp2
        have hsub1 : ({x₀, a₁, a₂} : Finset V) ⊆ X.erase w := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hx₀_er
          · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.1, ha₁X⟩
          · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.1, ha₂X⟩
        have hsub2 : ({b₁, b₂} : Finset V) ⊆ (X.erase w).erase x₀ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.1.symm, Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb₁X⟩⟩
          · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.1.symm, Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hb₂X⟩⟩
        have hl1 : nonEdgeCount D {w} ({x₀, a₁, a₂} : Finset V) ≤ nonEdgeCount D {w} (X.erase w) := by
          rw [nonEdgeCount_symm D {w} _, nonEdgeCount_symm D {w} _]; unfold nonEdgeCount
          exact Finset.sum_le_sum_of_subset hsub1
        have hl2 : nonEdgeCount D {x₀} ({b₁, b₂} : Finset V) ≤ nonEdgeCount D {x₀} ((X.erase w).erase x₀) := by
          rw [nonEdgeCount_symm D {x₀} _, nonEdgeCount_symm D {x₀} _]; unfold nonEdgeCount
          exact Finset.sum_le_sum_of_subset hsub2
        omega
      have hne_wY : nonEdgeCount D {w} Y ≤ nonEdgeCount D X Y := by
        unfold nonEdgeCount; exact Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hwX)
      have hsum_3 : slack D X.card x₀ + slack D X.card a₁ + slack D X.card w ≤ ∑ u ∈ X, slack D X.card u := by
        have hsub : ({x₀, a₁, w} : Finset V) ⊆ X :=
          Finset.insert_subset hx₀X (Finset.insert_subset ha₁X (Finset.singleton_subset_iff.mpr hwX))
        have hle := Finset.sum_le_sum_of_subset (f := slack D X.card) hsub
        rw [Finset.sum_insert (by simp [hX_disj_all.1, hX_disj_all.2.2.2.2.1]),
          Finset.sum_insert (by simp [hX_disj_all.2.2.2.2.2.2.2.2.1]), Finset.sum_singleton] at hle
        omega
      omega
    -- Now split on `(outN D b₁).card = 6` vs `7`!
    rcases (show (outN D b₁).card = 6 ∨ (outN D b₁).card = 7 by omega) with hb₁6 | hb₁7
    · -- `(outN D b₁).card = 6`, `(outN D b₁ ∩ Y).card = 4`: `C ⊆ secondOutN D b₁`, `Rb₁.card = 3`!
      have hb₁Y4 : (outN D b₁ ∩ Y).card = 4 := by omega
      have hCb₁ : C ⊆ secondOutN D b₁ := h4Y_C hKX₂_ge12 b₁ hb₁X (by omega)
      set Qb₁ := insert b₁ (outN D b₁)
      set Sb₁ := secondOutN D b₁ ∩ U
      set Rb₁ := U \ (Qb₁ ∪ Sb₁)
      obtain ⟨_, hQb₁_card, _, hUb₁_split, _, hRb₁_K₂, hRb₁_KX₂⟩ := exact_Rx_identity hD v hmin_v hb₁X
      have hQb₁7 : Qb₁.card = 7 := by change Qb₁.card = 1 + (outN D b₁).card at hQb₁_card; omega
      have hsplit_b₁ : (secondOutN D b₁).card = Sb₁.card + (secondOutN D b₁ ∩ C).card :=
        secondOutN_card_split_UC hD v hmin_v hb₁X
      have hCb₁4 : (secondOutN D b₁ ∩ C).card = 4 := by rw [Finset.inter_eq_right.mpr hCb₁, hC4]
      have hSb₁_le1 : Sb₁.card ≤ 1 := by have := hCE_nat b₁; omega
      have hRb₁_ge3 : 3 ≤ Rb₁.card := by change U.card = Qb₁.card + Sb₁.card + Rb₁.card at hUb₁_split; omega
      have hRb₁_K₂' : K₂ = 2 * ∑ u ∈ U \ Rb₁, slack D X.card u + 2 * Rb₁.card * (1 + slack D X.card b₁) +
          Rb₁.card * (Rb₁.card - 1) + 2 * arcCount D Rb₁ Sb₁ + 2 * arcCount D Rb₁ C +
          2 * nonEdgeCount D Rb₁ Sb₁ + nonEdgeCount D (U \ Rb₁) (U \ Rb₁) := hRb₁_K₂
      have hsb₁ : slack D X.card b₁ = 0 := by unfold slack; omega
      rw [hsb₁] at hRb₁_K₂'
      have hYC_le20 : arcCount D Y C ≤ 20 := by
        have := arcCount_le_mul D Y C; rw [hY5, hC4] at this; exact this
      have hK₂_le18 : K₂ ≤ 18 := by omega
      have hRb₁_le3 : Rb₁.card ≤ 3 := by
        by_contra hgt; have hge4 : 4 ≤ Rb₁.card := by omega
        have hmul : 12 ≤ Rb₁.card * (Rb₁.card - 1) := Nat.mul_le_mul hge4 (show 3 ≤ Rb₁.card - 1 by omega)
        omega
      have hRb₁3 : Rb₁.card = 3 := by omega
      have hSb₁1 : Sb₁.card = 1 := by change U.card = Qb₁.card + Sb₁.card + Rb₁.card at hUb₁_split; omega
      -- Extract `y' ∈ Y \ outN D b₁`.
      have hYs1 : (Y \ (outN D b₁ ∩ Y)).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := outN D b₁) (s₂ := Y)); omega
      obtain ⟨y', hy'_eq⟩ := Finset.card_eq_one.mp hYs1
      have hy'Y : y' ∈ Y := (Finset.mem_sdiff.mp (hy'_eq ▸ Finset.mem_singleton_self y')).1
      have hy'_not_b₁ : y' ∉ outN D b₁ := fun h =>
        (Finset.mem_sdiff.mp (hy'_eq ▸ Finset.mem_singleton_self y')).2 (Finset.mem_inter.mpr ⟨h, hy'Y⟩)
      have hy'_not_Rb₁ : y' ∉ Rb₁ := by
        intro hy'R
        have h1 : (outN D y' ∩ C).card ≤ arcCount D Rb₁ C :=
          Finset.single_le_sum (f := fun z => (outN D z ∩ C).card) (fun _ _ => Nat.zero_le _) hy'R
        have hsplit : arcCount D Y C = (outN D y' ∩ C).card + arcCount D (Y.erase y') C := by
          unfold arcCount; rw [← Finset.add_sum_erase _ _ hy'Y]
        have her : arcCount D (Y.erase y') C ≤ 16 := by
          have := arcCount_le_mul D (Y.erase y') C; rw [Finset.card_erase_of_mem hy'Y, hY5, hC4] at this; exact this
        rw [hRb₁3] at hRb₁_K₂'; omega
      -- So `Rb₁ ⊆ X` (`Rb₁ = {x₀, a₁, b₂}`) and `Sb₁ = {y'}`!
      have hy'_not_Qb₁ : y' ∉ Qb₁ := by
        intro hm; rcases Finset.mem_insert.mp hm with rfl | h2
        · exact Finset.disjoint_left.mp hdisjXY hb₁X hy'Y
        · exact hy'_not_b₁ h2
      have hy'_Sb₁ : y' ∈ Sb₁ := by
        have h1 : y' ∈ Qb₁ ∪ Sb₁ := by
          by_contra hnot; exact hy'_not_Rb₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hy'Y, hnot⟩)
        rcases Finset.mem_union.mp h1 with hQ | hS
        · exact absurd hQ hy'_not_Qb₁
        · exact hS
      have hSb₁_eq : Sb₁ = {y'} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hy'_Sb₁)
          (by rw [Finset.card_singleton]; omega)).symm
      have hRb₁_sub_X : Rb₁ ⊆ X := by
        intro z hz; rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hz).1 with hzX | hzY
        · exact hzX
        · by_cases hzy' : z = y'
          · exact absurd (hzy' ▸ hz) hy'_not_Rb₁
          · exfalso
            have hz_out : z ∈ outN D b₁ := by
              by_contra hnot
              have : z ∈ Y \ (outN D b₁ ∩ Y) := Finset.mem_sdiff.mpr ⟨hzY, fun h => hnot (Finset.mem_inter.mp h).1⟩
              rw [hy'_eq, Finset.mem_singleton] at this; exact hzy' this
            exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem hz_out))
      have hRb₁_eq : Rb₁ = {x₀, a₁, b₂} := by
        have hsub : Rb₁ ⊆ {x₀, a₁, b₂} := fun z hz => by
          have hzX := hRb₁_sub_X hz; rw [hX_eq] at hzX
          have hz_notQ : z ∉ Qb₁ := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzX ⊢
          rcases hzX with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd (Finset.mem_insert_of_mem (mem_outN.mpr hb₁a₂)) hz_notQ
          · exact absurd (Finset.mem_insert_self z _) hz_notQ
          · exact Or.inr (Or.inr rfl)
          · exact absurd (Finset.mem_insert_of_mem (mem_outN.mpr hb₁w)) hz_notQ
        have hc3 : ({x₀, a₁, b₂} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hX_disj_all.1, hX_disj_all.2.2.2.1]),
            Finset.card_insert_of_notMem (by simp [hX_disj_all.2.2.2.2.2.2.2.1]), Finset.card_singleton]
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      have hKX₂_b₁ := hRb₁_KX₂ hRb₁_sub_X
      change KX₂ = 2 * ∑ x ∈ X \ Rb₁, slack D X.card x + 2 * Rb₁.card * (1 + slack D X.card b₁) +
        Rb₁.card * (Rb₁.card - 1) + 2 * arcCount D Rb₁ Sb₁ + 2 * nonEdgeCount D Rb₁ Sb₁ +
        nonEdgeCount D (X \ Rb₁) (X \ Rb₁) + 2 * nonEdgeCount D (X \ Rb₁) Y at hKX₂_b₁
      rw [hRb₁3, hsb₁] at hKX₂_b₁
      have hdisj_RS : Disjoint Rb₁ Sb₁ := by
        rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _ h2)
      have hRS_add := arcCount_add_arcCount_add_nonEdgeCount_disj hD hdisj_RS
      rw [hRb₁3, hSb₁1, Nat.mul_one] at hRS_add
      have hSR_eq : arcCount D Sb₁ Rb₁ = (outN D y' ∩ Rb₁).card := by
        rw [hSb₁_eq]; unfold arcCount; rw [Finset.sum_singleton]
      have hSR_sub : outN D y' ∩ Rb₁ ⊆ {b₂} := fun z hz => by
        rw [Finset.mem_inter, mem_outN] at hz
        have h2 := hz.2; rw [hRb₁_eq] at h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl
        · exact absurd hz.1 (hD.2 z y' (mem_outN.mp (hYx₀ hy'Y)))
        · exact absurd hz.1 (hD.2 z y' (mem_outN.mp (hYa₁ hy'Y)))
        · exact Finset.mem_singleton_self z
      have hSR_le1 : arcCount D Sb₁ Rb₁ ≤ 1 := by
        rw [hSR_eq]; have := Finset.card_le_card hSR_sub; rw [Finset.card_singleton] at this; exact this
      rcases Nat.eq_zero_or_pos (arcCount D Y X) with heYX0 | heYX_pos
      · exact delta6_eYX_zero_false hD hCE hmin v hmin_v h6 hY5 hC4 heYX0
      · -- `arcCount D Y X = 1`, `KX₂ = 16`, so `y' → b₂` AND `nonEdgeCount D (X \ Rb₁) Y = 0` ⇒ `y' → b₁`, contradiction!
        have hSR1 : (outN D y' ∩ Rb₁).card = 1 := by omega
        have hne0 : nonEdgeCount D (X \ Rb₁) Y = 0 := by omega
        have hy'b₂ : D.Adj y' b₂ := by
          have heq : outN D y' ∩ Rb₁ = {b₂} :=
            Finset.eq_of_subset_of_card_le hSR_sub (by rw [Finset.card_singleton]; omega)
          exact mem_outN.mp (Finset.mem_inter.mp (heq ▸ Finset.mem_singleton_self b₂)).1
        have hb₁_not_Rb₁ : b₁ ∉ Rb₁ := fun h =>
          (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_insert_self b₁ _))
        have hy'b₁ : D.Adj y' b₁ :=
          adj_of_nonEdgeCount_zero hne0 (Finset.mem_sdiff.mpr ⟨hb₁X, hb₁_not_Rb₁⟩) hy'Y
            (fun h => Finset.disjoint_left.mp hdisjXY hb₁X (h ▸ hy'Y)) (fun h => hy'_not_b₁ (mem_outN.mpr h))
        have h2_le : 2 ≤ arcCount D Y X := by
          have h1 : (outN D y' ∩ X).card ≤ arcCount D Y X :=
            Finset.single_le_sum (f := fun z => (outN D z ∩ X).card) (fun _ _ => Nat.zero_le _) hy'Y
          have hsub : ({b₁, b₂} : Finset V) ⊆ outN D y' ∩ X :=
            Finset.insert_subset (Finset.mem_inter.mpr ⟨mem_outN.mpr hy'b₁, hb₁X⟩)
              (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_outN.mpr hy'b₂, hb₂X⟩))
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.2.1] at hcard; omega
        omega
    · -- `(outN D b₁).card = 7`: `Y ⊆ outN D b₁`, `slack b₁ = 1`!
      have hYb₁ : Y ⊆ outN D b₁ := by
        have heq : outN D b₁ ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        rw [← heq]; exact Finset.inter_subset_left
      have hsb₁ : slack D X.card b₁ = 1 := by unfold slack; omega
      -- Now `outN D a₂ ∩ X ⊆ {a₁, b₂}` (since `a₂ ↛ x₀`, `a₂ ↛ b₁`, `a₂ ↛ w`, `a₂ ↛ a₂`)!
      have ha₂_outX_sub : outN D a₂ ∩ X ⊆ {a₁, b₂} := fun z hz => by
        rw [Finset.mem_inter, mem_outN] at hz
        have hzX := hz.2; rw [hX_eq] at hzX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzX ⊢
        rcases hzX with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hz.1 (hD.2 z a₂ hx₀a₂)
        · exact Or.inl rfl
        · exact absurd hz.1 (hD.1 z)
        · exact absurd hz.1 (hD.2 z a₂ hb₁a₂)
        · exact Or.inr rfl
        · exact absurd hz.1 (hw_not_Q₀ a₂ (Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₂)))
      have ha₂_split : (outN D a₂).card = (outN D a₂ ∩ X).card + (outN D a₂ ∩ Y).card := by
        rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
          ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub a₂ ha₂X)]
      have ha₂_ge6 : 6 ≤ (outN D a₂).card := by have := hmin_v a₂; omega
      have ha₂_X_le2 : (outN D a₂ ∩ X).card ≤ 2 := by
        have := Finset.card_le_card ha₂_outX_sub; have : ({a₁, b₂} : Finset V).card ≤ 2 := Finset.card_le_two; omega
      have ha₂_Y_le5 : (outN D a₂ ∩ Y).card ≤ 5 := by
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D a₂) (s₂ := Y)); omega
      by_cases ha₂X1 : (outN D a₂ ∩ X).card ≤ 1
      · have h1 : (outN D a₂ ∩ X).card = 1 := by omega
        have hYa₂ : Y ⊆ outN D a₂ := by
          have heq : outN D a₂ ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          rw [← heq]; exact Finset.inter_subset_left
        exact delta6_z4_deg15_false hD hCE hmin v hmin_v h6 hY5 hC4 ha₂X h1 hYa₂
      · -- `outN D a₂ ∩ X = {a₁, b₂}`, so `a₂ → a₁` and `a₂ → b₂`!
        have ha₂_eq : outN D a₂ ∩ X = {a₁, b₂} :=
          Finset.eq_of_subset_of_card_le ha₂_outX_sub
            (by rw [Finset.card_pair hX_disj_all.2.2.2.2.2.2.2.1]; omega)
        have ha₂a₁ : D.Adj a₂ a₁ := mem_outN.mp (Finset.mem_inter.mp (ha₂_eq ▸ Finset.mem_insert_self a₁ {b₂})).1
        have ha₂b₂ : D.Adj a₂ b₂ :=
          mem_outN.mp (Finset.mem_inter.mp (ha₂_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))).1
        rcases (show (outN D a₂).card = 6 ∨ (outN D a₂).card = 7 by omega) with ha₂6 | ha₂7
        · -- `(outN D a₂).card = 6`, `(outN D a₂ ∩ Y).card = 4`: `a₂ → a₁ → y'` and `a₂ → a₁ → b₁` + `C(4)` ⇒ `d⁺⁺(a₂) ≥ 6`!
          have hCa₂ : C ⊆ secondOutN D a₂ := h4Y_C hKX₂_ge12 a₂ ha₂X (by omega)
          have hYs1 : (Y \ (outN D a₂ ∩ Y)).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := outN D a₂) (s₂ := Y)); omega
          obtain ⟨y', hy'_eq⟩ := Finset.card_eq_one.mp hYs1
          have hy'Y : y' ∈ Y := (Finset.mem_sdiff.mp (hy'_eq ▸ Finset.mem_singleton_self y')).1
          have hy'_not_a₂ : ¬ D.Adj a₂ y' := fun h =>
            (Finset.mem_sdiff.mp (hy'_eq ▸ Finset.mem_singleton_self y')).2 (Finset.mem_inter.mpr ⟨mem_outN.mpr h, hy'Y⟩)
          have hy'_sec : y' ∈ secondOutN D a₂ :=
            mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hdisjXY ha₂X (h ▸ hy'Y), hy'_not_a₂,
              a₁, ha₂a₁, mem_outN.mp (hYa₁ hy'Y)⟩
          have hb₁_sec : b₁ ∈ secondOutN D a₂ :=
            mem_secondOutN.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.1.symm, hD.2 b₁ a₂ hb₁a₂, a₁, ha₂a₁, ha₁b₁⟩
          have hsub : insert b₁ (insert y' C) ⊆ secondOutN D a₂ :=
            Finset.insert_subset hb₁_sec (Finset.insert_subset hy'_sec hCa₂)
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by
              intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
              · exact Finset.disjoint_left.mp hdisjXY hb₁X (h1 ▸ hy'Y)
              · exact Finset.disjoint_left.mp hdisjUC (Finset.mem_union_left _ hb₁X) h2),
            Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hdisjUC (Finset.mem_union_right _ hy'Y) h),
            hC4] at hcard
          have := hCE_nat a₂; omega
        · -- `(outN D a₂).card = 7`: `Y ⊆ outN D a₂` too! So `Y` has NO arcs to `x₀, a₁, a₂, b₁, w` — ONLY `b₂`!
          have hYa₂ : Y ⊆ outN D a₂ := by
            have heq : outN D a₂ ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            rw [← heq]; exact Finset.inter_subset_left
          rcases Nat.eq_zero_or_pos (arcCount D Y X) with heYX0 | heYX_pos
          · exact delta6_eYX_zero_false hD hCE hmin v hmin_v h6 hY5 hC4 heYX0
          · -- Some `y' ∈ Y` points to `b₂`, so `(outN D b₂ ∩ Y).card ≤ 4`; meanwhile `outN D b₂ ∩ X ⊆ {b₁, w}`!
            have hy'b₂_ex : ∃ y' ∈ Y, D.Adj y' b₂ := by
              by_contra hno; push Not at hno
              have h0 : arcCount D Y X = 0 := by
                apply arcCount_zero_of_no_adj; intro y hy z hzX hyz
                rw [hX_eq] at hzX; simp only [Finset.mem_insert, Finset.mem_singleton] at hzX
                rcases hzX with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hD.2 z y (mem_outN.mp (hYx₀ hy)) hyz
                · exact hD.2 z y (mem_outN.mp (hYa₁ hy)) hyz
                · exact hD.2 z y (mem_outN.mp (hYa₂ hy)) hyz
                · exact hD.2 z y (mem_outN.mp (hYb₁ hy)) hyz
                · exact hno y hy hyz
                · exact hw_not_Q₀ y (Finset.mem_insert_of_mem (hYx₀ hy)) hyz
              omega
            obtain ⟨y', hy'Y, hy'b₂⟩ := hy'b₂_ex
            have hb₂_outX_sub : outN D b₂ ∩ X ⊆ {b₁, w} := fun z hz => by
              rw [Finset.mem_inter, mem_outN] at hz
              have hzX := hz.2; rw [hX_eq] at hzX
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzX ⊢
              rcases hzX with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hz.1 (hno_QaRa z hr_Ra b₂ (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₂)))
              · exact absurd hz.1 (hD.2 z b₂ ha₁b₂)
              · exact absurd hz.1 (hD.2 z b₂ ha₂b₂)
              · exact Or.inl rfl
              · exact absurd hz.1 (hD.1 z)
              · exact Or.inr rfl
            have hb₂_Y_le4 : (outN D b₂ ∩ Y).card ≤ 4 := by
              have hsub : outN D b₂ ∩ Y ⊆ Y.erase y' := fun z hz =>
                Finset.mem_erase.mpr ⟨by rintro rfl; exact hD.2 z b₂ hy'b₂ (mem_outN.mp (Finset.mem_inter.mp hz).1),
                  (Finset.mem_inter.mp hz).2⟩
              have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hy'Y, hY5] at this; exact this
            have hb₂_split : (outN D b₂).card = (outN D b₂ ∩ X).card + (outN D b₂ ∩ Y).card := by
              rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
                ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub b₂ hb₂X)]
            have hb₂_ge6 : 6 ≤ (outN D b₂).card := by have := hmin_v b₂; omega
            have hb₂_X_le2 : (outN D b₂ ∩ X).card ≤ 2 := by
              have := Finset.card_le_card hb₂_outX_sub; have : ({b₁, w} : Finset V).card ≤ 2 := Finset.card_le_two; omega
            have hb₂6 : (outN D b₂).card = 6 := by omega
            have hb₂_eq : outN D b₂ ∩ X = {b₁, w} :=
              Finset.eq_of_subset_of_card_le hb₂_outX_sub
                (by rw [Finset.card_pair hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
            have hb₂b₁ : D.Adj b₂ b₁ := mem_outN.mp (Finset.mem_inter.mp (hb₂_eq ▸ Finset.mem_insert_self b₁ {w})).1
            have hCb₂ : C ⊆ secondOutN D b₂ := h4Y_C hKX₂_ge12 b₂ hb₂X (by omega)
            have hy'_sec : y' ∈ secondOutN D b₂ :=
              mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hdisjXY hb₂X (h ▸ hy'Y),
                hD.2 y' b₂ hy'b₂, b₁, hb₂b₁, mem_outN.mp (hYb₁ hy'Y)⟩
            have ha₂_sec : a₂ ∈ secondOutN D b₂ :=
              mem_secondOutN.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.1, hD.2 a₂ b₂ ha₂b₂, b₁, hb₂b₁, hb₁a₂⟩
            have hcard := Finset.card_le_card (Finset.insert_subset ha₂_sec (Finset.insert_subset hy'_sec hCb₂))
            rw [Finset.card_insert_of_notMem (by
                intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
                · exact Finset.disjoint_left.mp hdisjXY ha₂X (h1 ▸ hy'Y)
                · exact Finset.disjoint_left.mp hdisjUC (Finset.mem_union_left _ ha₂X) h2),
              Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hdisjUC (Finset.mem_union_right _ hy'Y) h),
              hC4] at hcard
            have := hCE_nat b₂; omega
  · subst r
    -- CASE `r = a₂`: `a₂ ∈ Ra`, so `b₁ → x₀`, `b₁ → w`, AND `KX₂ ≥ 12`!
    have hb₁x₀ : D.Adj b₁ x₀ := by
      have : x₀ ∈ outN D b₁ ∩ X := by
        rw [hb₁_outX_eq, hr_eq]; simp [hX_disj_all.2.1]
      exact mem_outN.mp (Finset.mem_inter.mp this).1
    have hb₁w : D.Adj b₁ w := by
      have : w ∈ outN D b₁ ∩ X := by
        rw [hb₁_outX_eq, hr_eq]; simp [hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.1.symm]
      exact mem_outN.mp (Finset.mem_inter.mp this).1
    -- `a₂`'s bound from `{a₁, b₁, b₂} ∪ Y` (size 8), disjoint from `w`'s bound!
    have ha₂_bound8 : 4 ≤ 2 * slack D X.card a₂ + 2 * nonEdgeCount D {a₂} ({a₁, b₁, b₂} : Finset V) +
        2 * nonEdgeCount D {a₂} Y := by
      have hdisj_3Y : Disjoint ({a₁, b₁, b₂} : Finset V) Y := by
        rw [Finset.disjoint_left]; intro z hz hzY
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdisjXY ha₁X hzY
        · exact Finset.disjoint_left.mp hdisjXY hb₁X hzY
        · exact Finset.disjoint_left.mp hdisjXY hb₂X hzY
      have ha₂_not_in : a₂ ∉ ({a₁, b₁, b₂} : Finset V) ∪ Y := by
        intro hm; rcases Finset.mem_union.mp hm with h1 | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h | h | h
          · exact hX_disj_all.2.2.2.2.2.1 h.symm
          · exact hX_disj_all.2.2.2.2.2.2.2.2.2.1 h
          · exact hX_disj_all.2.2.2.2.2.2.2.2.2.2.1 h
        · exact Finset.disjoint_left.mp hdisjXY ha₂X h2
      have hno : ∀ q ∈ ({a₁, b₁, b₂} : Finset V) ∪ Y, ¬ D.Adj q a₂ := by
        intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl
          · exact hno_QaRa a₂ hr_Ra q (Finset.mem_insert_self q _)
          · exact hno_QaRa a₂ hr_Ra q (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₁))
          · exact hno_QaRa a₂ hr_Ra q (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₂))
        · exact hno_QaRa a₂ hr_Ra q (Finset.mem_insert_of_mem (hYa₁ h2))
      have ha₂b := no_in_bound hD v hmin_v h6 ha₂X ha₂_not_in hno
      change (({a₁, b₁, b₂} : Finset V) ∪ Y).card ≤ 6 + slack D X.card a₂ + nonEdgeCount D {a₂} (({a₁, b₁, b₂} : Finset V) ∪ Y) at ha₂b
      have hc3 : ({a₁, b₁, b₂} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hX_disj_all.2.2.2.2.2.2.1, hX_disj_all.2.2.2.2.2.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.2.1]), Finset.card_singleton]
      rw [Finset.card_union_of_disjoint hdisj_3Y, hc3, hY5, nonEdgeCount_union_right D {a₂} hdisj_3Y] at ha₂b
      omega
    have hKX₂_ge12 : 12 ≤ KX₂ := by
      have hne_XX : 2 * nonEdgeCount D {w} ({x₀, a₁, a₂} : Finset V) +
          2 * nonEdgeCount D {a₂} ({a₁, b₁, b₂} : Finset V) ≤ nonEdgeCount D X X := by
        have hpart1 : X = {w} ∪ X.erase w := (Finset.insert_erase hwX).symm
        have hdisj1 : Disjoint {w} (X.erase w) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase w _)
        have hp1 := nonEdgeCount_partition D hdisj1; rw [← hpart1] at hp1
        have ha₂_er : a₂ ∈ X.erase w := Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.1, ha₂X⟩
        have hpart2 : X.erase w = {a₂} ∪ (X.erase w).erase a₂ := (Finset.insert_erase ha₂_er).symm
        have hdisj2 : Disjoint {a₂} ((X.erase w).erase a₂) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase a₂ _)
        have hp2 := nonEdgeCount_partition D hdisj2; rw [← hpart2] at hp2
        have hsub1 : ({x₀, a₁, a₂} : Finset V) ⊆ X.erase w := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.1, hx₀X⟩
          · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.1, ha₁X⟩
          · exact ha₂_er
        have hsub2 : ({a₁, b₁, b₂} : Finset V) ⊆ (X.erase w).erase a₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.1, Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.1, ha₁X⟩⟩
          · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.1.symm, Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb₁X⟩⟩
          · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.1.symm, Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hb₂X⟩⟩
        have hl1 : nonEdgeCount D {w} ({x₀, a₁, a₂} : Finset V) ≤ nonEdgeCount D {w} (X.erase w) := by
          rw [nonEdgeCount_symm D {w} _, nonEdgeCount_symm D {w} _]; unfold nonEdgeCount
          exact Finset.sum_le_sum_of_subset hsub1
        have hl2 : nonEdgeCount D {a₂} ({a₁, b₁, b₂} : Finset V) ≤ nonEdgeCount D {a₂} ((X.erase w).erase a₂) := by
          rw [nonEdgeCount_symm D {a₂} _, nonEdgeCount_symm D {a₂} _]; unfold nonEdgeCount
          exact Finset.sum_le_sum_of_subset hsub2
        omega
      have hne_XY : nonEdgeCount D {w} Y + nonEdgeCount D {a₂} Y ≤ nonEdgeCount D X Y := by
        have hsub : ({w, a₂} : Finset V) ⊆ X := Finset.insert_subset hwX (Finset.singleton_subset_iff.mpr ha₂X)
        have hle : nonEdgeCount D ({w, a₂} : Finset V) Y ≤ nonEdgeCount D X Y := by
          unfold nonEdgeCount; exact Finset.sum_le_sum_of_subset hsub
        rw [show ({w, a₂} : Finset V) = {w} ∪ {a₂} from rfl,
          nonEdgeCount_union_left D (Finset.disjoint_singleton.mpr hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.1.symm) Y] at hle
        exact hle
      have hsum4 : slack D X.card x₀ + slack D X.card a₁ + slack D X.card w + slack D X.card a₂ ≤
          ∑ u ∈ X, slack D X.card u := by
        have hsub : ({x₀, a₁, w, a₂} : Finset V) ⊆ X :=
          Finset.insert_subset hx₀X (Finset.insert_subset ha₁X (Finset.insert_subset hwX (Finset.singleton_subset_iff.mpr ha₂X)))
        have hle := Finset.sum_le_sum_of_subset (f := slack D X.card) hsub
        rw [Finset.sum_insert (by simp [hX_disj_all.1, hX_disj_all.2.2.2.2.1, hX_disj_all.2.1]),
          Finset.sum_insert (by simp [hX_disj_all.2.2.2.2.2.2.2.2.1, hX_disj_all.2.2.2.2.2.1]),
          Finset.sum_insert (by simp [hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.1.symm]), Finset.sum_singleton] at hle
        omega
      omega
    -- Check `b₁`: `b₁ → x₀ → {a₁, a₂}`! If `(outN D b₁).card = 6` (`d⁺_Y(b₁) = 4`), `b₁ → x₀ → y'` + `{a₁, a₂}` + `C(4)` ⇒ `d⁺⁺(b₁) ≥ 7`!
    rcases (show (outN D b₁).card = 6 ∨ (outN D b₁).card = 7 by omega) with hb₁6 | hb₁7
    · have hCb₁ : C ⊆ secondOutN D b₁ := h4Y_C hKX₂_ge12 b₁ hb₁X (by omega)
      have ha₁_sec : a₁ ∈ secondOutN D b₁ :=
        mem_secondOutN.mpr ⟨hX_disj_all.2.2.2.2.2.2.1, hD.2 a₁ b₁ ha₁b₁, x₀, hb₁x₀, hx₀a₁⟩
      have ha₂_sec : a₂ ∈ secondOutN D b₁ :=
        mem_secondOutN.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.1,
          hno_QaRa a₂ hr_Ra b₁ (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₁)), x₀, hb₁x₀, hx₀a₂⟩
      have hcard := Finset.card_le_card (Finset.insert_subset ha₁_sec (Finset.insert_subset ha₂_sec hCb₁))
      rw [Finset.card_insert_of_notMem (by
          intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
          · exact hX_disj_all.2.2.2.2.2.1 h1
          · exact Finset.disjoint_left.mp hdisjUC (Finset.mem_union_left _ ha₁X) h2),
        Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hdisjUC (Finset.mem_union_left _ ha₂X) h),
        hC4] at hcard
      have := hCE_nat b₁; omega
    · -- `(outN D b₁).card = 7`: `Y ⊆ outN D b₁`! So `Y` ONLY points to `b₂`!
      have hYb₁ : Y ⊆ outN D b₁ := by
        have heq : outN D b₁ ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        rw [← heq]; exact Finset.inter_subset_left
      rcases Nat.eq_zero_or_pos (arcCount D Y X) with heYX0 | heYX_pos
      · exact delta6_eYX_zero_false hD hCE hmin v hmin_v h6 hY5 hC4 heYX0
      · -- Some `y' ∈ Y` points to `b₂`, and `KX₂ ≥ 14` (since `slack b₁ = 1` adds `+2`!) ⇒ `arcCount D Y C ≥ 18`!
        have hKX₂_ge14 : 14 ≤ KX₂ := by
          -- Same proof as `hKX₂_ge12` plus `slack b₁ = 1`!
          have hsb₁ : slack D X.card b₁ = 1 := by unfold slack; omega
          have hsum5 : slack D X.card x₀ + slack D X.card a₁ + slack D X.card w + slack D X.card a₂ +
              slack D X.card b₁ ≤ ∑ u ∈ X, slack D X.card u := by
            have hsub : ({x₀, a₁, w, a₂, b₁} : Finset V) ⊆ X :=
              Finset.insert_subset hx₀X (Finset.insert_subset ha₁X (Finset.insert_subset hwX
                (Finset.insert_subset ha₂X (Finset.singleton_subset_iff.mpr hb₁X))))
            have hle := Finset.sum_le_sum_of_subset (f := slack D X.card) hsub
            rw [Finset.sum_insert (by simp [hX_disj_all.1, hX_disj_all.2.2.2.2.1, hX_disj_all.2.1, hX_disj_all.2.2.1]),
              Finset.sum_insert (by simp [hX_disj_all.2.2.2.2.2.2.2.2.1, hX_disj_all.2.2.2.2.2.1, hX_disj_all.2.2.2.2.2.2.1]),
              Finset.sum_insert (by simp [hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.1.symm, hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]),
              Finset.sum_insert (by simp [hX_disj_all.2.2.2.2.2.2.2.2.2.1]), Finset.sum_singleton] at hle
            omega
          -- Reuse `hw_bound8`, `ha₂_bound8`, and `hne_XX` / `hne_XY`:
          have hne_XX : 2 * nonEdgeCount D {w} ({x₀, a₁, a₂} : Finset V) +
              2 * nonEdgeCount D {a₂} ({a₁, b₁, b₂} : Finset V) ≤ nonEdgeCount D X X := by
            have hpart1 : X = {w} ∪ X.erase w := (Finset.insert_erase hwX).symm
            have hdisj1 : Disjoint {w} (X.erase w) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase w _)
            have hp1 := nonEdgeCount_partition D hdisj1; rw [← hpart1] at hp1
            have ha₂_er : a₂ ∈ X.erase w := Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.1, ha₂X⟩
            have hpart2 : X.erase w = {a₂} ∪ (X.erase w).erase a₂ := (Finset.insert_erase ha₂_er).symm
            have hdisj2 : Disjoint {a₂} ((X.erase w).erase a₂) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase a₂ _)
            have hp2 := nonEdgeCount_partition D hdisj2; rw [← hpart2] at hp2
            have hsub1 : ({x₀, a₁, a₂} : Finset V) ⊆ X.erase w := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.1, hx₀X⟩
              · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.1, ha₁X⟩
              · exact ha₂_er
            have hsub2 : ({a₁, b₁, b₂} : Finset V) ⊆ (X.erase w).erase a₂ := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.1, Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.1, ha₁X⟩⟩
              · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.1.symm, Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb₁X⟩⟩
              · exact Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.1.symm, Finset.mem_erase.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hb₂X⟩⟩
            have hl1 : nonEdgeCount D {w} ({x₀, a₁, a₂} : Finset V) ≤ nonEdgeCount D {w} (X.erase w) := by
              rw [nonEdgeCount_symm D {w} _, nonEdgeCount_symm D {w} _]; unfold nonEdgeCount
              exact Finset.sum_le_sum_of_subset hsub1
            have hl2 : nonEdgeCount D {a₂} ({a₁, b₁, b₂} : Finset V) ≤ nonEdgeCount D {a₂} ((X.erase w).erase a₂) := by
              rw [nonEdgeCount_symm D {a₂} _, nonEdgeCount_symm D {a₂} _]; unfold nonEdgeCount
              exact Finset.sum_le_sum_of_subset hsub2
            omega
          have hne_XY : nonEdgeCount D {w} Y + nonEdgeCount D {a₂} Y ≤ nonEdgeCount D X Y := by
            have hsub : ({w, a₂} : Finset V) ⊆ X := Finset.insert_subset hwX (Finset.singleton_subset_iff.mpr ha₂X)
            have hle : nonEdgeCount D ({w, a₂} : Finset V) Y ≤ nonEdgeCount D X Y := by
              unfold nonEdgeCount; exact Finset.sum_le_sum_of_subset hsub
            rw [show ({w, a₂} : Finset V) = {w} ∪ {a₂} from rfl,
              nonEdgeCount_union_left D (Finset.disjoint_singleton.mpr hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.1.symm) Y] at hle
            exact hle
          omega
        have hy'b₂_ex : ∃ y' ∈ Y, D.Adj y' b₂ := by
          by_contra hno; push Not at hno
          have h0 : arcCount D Y X = 0 := by
            apply arcCount_zero_of_no_adj; intro y hy z hzX hyz
            rw [hX_eq] at hzX; simp only [Finset.mem_insert, Finset.mem_singleton] at hzX
            rcases hzX with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hD.2 z y (mem_outN.mp (hYx₀ hy)) hyz
            · exact hD.2 z y (mem_outN.mp (hYa₁ hy)) hyz
            · exact hno_QaRa z hr_Ra y (Finset.mem_insert_of_mem (hYa₁ hy)) hyz
            · exact hD.2 z y (mem_outN.mp (hYb₁ hy)) hyz
            · exact hno y hy hyz
            · exact hw_not_Q₀ y (Finset.mem_insert_of_mem (hYx₀ hy)) hyz
          omega
        obtain ⟨y', hy'Y, hy'b₂⟩ := hy'b₂_ex
        have hb₂_outX_sub : outN D b₂ ∩ X ⊆ {x₀, b₁, w} := fun z hz => by
          rw [Finset.mem_inter, mem_outN] at hz
          have hzX := hz.2; rw [hX_eq] at hzX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzX ⊢
          rcases hzX with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hz.1 (hD.2 z b₂ ha₁b₂)
          · exact absurd hz.1 (hno_QaRa z hr_Ra b₂ (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₂)))
          · exact Or.inr (Or.inl rfl)
          · exact absurd hz.1 (hD.1 z)
          · exact Or.inr (Or.inr rfl)
        have hb₂_Y_le4 : (outN D b₂ ∩ Y).card ≤ 4 := by
          have hsub : outN D b₂ ∩ Y ⊆ Y.erase y' := fun z hz =>
            Finset.mem_erase.mpr ⟨by rintro rfl; exact hD.2 z b₂ hy'b₂ (mem_outN.mp (Finset.mem_inter.mp hz).1),
              (Finset.mem_inter.mp hz).2⟩
          have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hy'Y, hY5] at this; exact this
        have hb₂_split : (outN D b₂).card = (outN D b₂ ∩ X).card + (outN D b₂ ∩ Y).card := by
          rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
            ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub b₂ hb₂X)]
        have hb₂_ge6 : 6 ≤ (outN D b₂).card := by have := hmin_v b₂; omega
        by_cases hb₂x₀ : D.Adj b₂ x₀
        · -- `b₂ → x₀` ⇒ `b₂` reaches `a₁`, `a₂`, ALL of `Y \ outN D b₂`, AND `≥ 3` of `C` (or `4` if `d⁺_Y(b₂) = 4`)!
          have hb₂_Y_ge3 : 3 ≤ (outN D b₂ ∩ Y).card := by
            have h3 : (outN D b₂ ∩ X).card ≤ 3 := by
              have := Finset.card_le_card hb₂_outX_sub
              have hc : ({x₀, b₁, w} : Finset V).card ≤ 3 :=
                le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
              omega
            omega
          have ha₁_sec : a₁ ∈ secondOutN D b₂ :=
            mem_secondOutN.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.1, hD.2 a₁ b₂ ha₁b₂, x₀, hb₂x₀, hx₀a₁⟩
          have ha₂_sec : a₂ ∈ secondOutN D b₂ :=
            mem_secondOutN.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.2.1,
              hno_QaRa a₂ hr_Ra b₂ (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₂)), x₀, hb₂x₀, hx₀a₂⟩
          have hYdiff_sec : Y \ (outN D b₂ ∩ Y) ⊆ secondOutN D b₂ := fun z hz => by
            rw [Finset.mem_sdiff] at hz
            refine mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hdisjXY hb₂X (h ▸ hz.1),
              fun h => hz.2 (Finset.mem_inter.mpr ⟨mem_outN.mpr h, hz.1⟩), x₀, hb₂x₀, mem_outN.mp (hYx₀ hz.1)⟩
          have hYdiff_card : (Y \ (outN D b₂ ∩ Y)).card = 5 - (outN D b₂ ∩ Y).card := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := outN D b₂) (s₂ := Y)); omega
          -- Since `arcCount D Y C ≥ 18`, `(outN D b₂ ∩ Y)` has `≥ 18 - 4*(5 - d⁺_Y(b₂))` arcs to `C`,
          -- so `(secondOutN D b₂ ∩ C).card ≥ 3` (and `= 4` if `d⁺_Y(b₂) = 4`)!
          have hCb₂_ge : (outN D b₂ ∩ Y).card ≤ (secondOutN D b₂ ∩ C).card := by
            have h1 : arcCount D (outN D b₂ ∩ Y) C ≤ (outN D b₂ ∩ Y).card * (secondOutN D b₂ ∩ C).card := by
              calc arcCount D (outN D b₂ ∩ Y) C
                  ≤ ∑ _y ∈ outN D b₂ ∩ Y, (secondOutN D b₂ ∩ C).card := Finset.sum_le_sum fun y hy =>
                    Finset.card_le_card fun c hc => by
                      rw [Finset.mem_inter] at hy hc ⊢
                      exact ⟨mem_secondOutN_of_YC hD v hmin_v hb₂X hy.2 hc.2 (mem_outN.mp hy.1) (mem_outN.mp hc.1), hc.2⟩
                _ = (outN D b₂ ∩ Y).card * (secondOutN D b₂ ∩ C).card := by simp [Finset.sum_const]
            have hsp : arcCount D Y C = arcCount D (Y \ (outN D b₂ ∩ Y)) C + arcCount D (outN D b₂ ∩ Y) C := by
              conv_lhs => rw [← Finset.sdiff_union_of_subset (Finset.inter_subset_right (s₁ := outN D b₂) (s₂ := Y))]
              exact arcCount_union_left D Finset.sdiff_disjoint C
            have her : arcCount D (Y \ (outN D b₂ ∩ Y)) C ≤ (5 - (outN D b₂ ∩ Y).card) * 4 := by
              have := arcCount_le_mul D (Y \ (outN D b₂ ∩ Y)) C; rw [hYdiff_card, hC4] at this; exact this
            have he18 : 18 ≤ arcCount D Y C := by omega
            have hd_ge : 18 ≤ (5 - (outN D b₂ ∩ Y).card) * 4 + (outN D b₂ ∩ Y).card * (secondOutN D b₂ ∩ C).card := by
              omega
            rcases (show (outN D b₂ ∩ Y).card = 3 ∨ (outN D b₂ ∩ Y).card = 4 by omega) with h3 | h4
            · rw [h3] at hd_ge ⊢; omega
            · rw [h4] at hd_ge ⊢; omega
          -- Combine `{a₁, a₂} ⊔ (Y \ outN D b₂) ⊔ (secondOutN D b₂ ∩ C) ⊆ secondOutN D b₂`:
          -- total ≥ `2 + (5 - d⁺_Y(b₂)) + d⁺_Y(b₂) = 7`! Meanwhile `d⁺(b₂) ≤ 3 + 4 = 7`, contradiction!
          have hdisj1 : Disjoint ({a₁, a₂} : Finset V) (Y \ (outN D b₂ ∩ Y)) := by
            rw [Finset.disjoint_left]; intro z h1 h2
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl
            · exact Finset.disjoint_left.mp hdisjXY ha₁X (Finset.mem_sdiff.mp h2).1
            · exact Finset.disjoint_left.mp hdisjXY ha₂X (Finset.mem_sdiff.mp h2).1
          have hdisj2 : Disjoint (({a₁, a₂} : Finset V) ∪ (Y \ (outN D b₂ ∩ Y))) (secondOutN D b₂ ∩ C) := by
            refine hdisjUC.mono ?_ Finset.inter_subset_right
            refine Finset.union_subset ?_ (Finset.Subset.trans Finset.sdiff_subset Finset.subset_union_right)
            exact Finset.insert_subset (Finset.mem_union_left _ ha₁X)
              (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ ha₂X))
          have hsub : (({a₁, a₂} : Finset V) ∪ (Y \ (outN D b₂ ∩ Y))) ∪ (secondOutN D b₂ ∩ C) ⊆ secondOutN D b₂ :=
            Finset.union_subset (Finset.union_subset (Finset.insert_subset ha₁_sec (Finset.singleton_subset_iff.mpr ha₂_sec))
              hYdiff_sec) Finset.inter_subset_left
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
            Finset.card_pair hX_disj_all.2.2.2.2.2.1, hYdiff_card] at hcard
          have hb₂_le7 : (outN D b₂).card ≤ 7 := by
            have h3 : (outN D b₂ ∩ X).card ≤ 3 := by
              have := Finset.card_le_card hb₂_outX_sub
              have hc : ({x₀, b₁, w} : Finset V).card ≤ 3 :=
                le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
              omega
            omega
          have := hCE_nat b₂; omega
        · -- `¬ D.Adj b₂ x₀`: `outN D b₂ ∩ X ⊆ {b₁, w}` ⇒ `b₂ → b₁`, `d⁺(b₂) = 6`, `b₂ → b₁ → x₀` and `y'` + `C(4)` ⇒ `d⁺⁺(b₂) ≥ 6`!
          have hb₂_sub2 : outN D b₂ ∩ X ⊆ {b₁, w} := fun z hz => by
            have h3 := hb₂_outX_sub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢
            rcases h3 with rfl | rfl | rfl
            · exact absurd (mem_outN.mp (Finset.mem_inter.mp hz).1) hb₂x₀
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hb₂_X_le2 : (outN D b₂ ∩ X).card ≤ 2 := by
            have := Finset.card_le_card hb₂_sub2; have : ({b₁, w} : Finset V).card ≤ 2 := Finset.card_le_two; omega
          have hb₂6 : (outN D b₂).card = 6 := by omega
          have hb₂_eq : outN D b₂ ∩ X = {b₁, w} :=
            Finset.eq_of_subset_of_card_le hb₂_sub2
              (by rw [Finset.card_pair hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
          have hb₂b₁ : D.Adj b₂ b₁ := mem_outN.mp (Finset.mem_inter.mp (hb₂_eq ▸ Finset.mem_insert_self b₁ {w})).1
          have hCb₂ : C ⊆ secondOutN D b₂ := h4Y_C hKX₂_ge12 b₂ hb₂X (by omega)
          have hx₀_sec : x₀ ∈ secondOutN D b₂ :=
            mem_secondOutN.mpr ⟨hX_disj_all.2.2.2.1, hb₂x₀, b₁, hb₂b₁, hb₁x₀⟩
          have hy'_sec : y' ∈ secondOutN D b₂ :=
            mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hdisjXY hb₂X (h ▸ hy'Y),
              hD.2 y' b₂ hy'b₂, b₁, hb₂b₁, mem_outN.mp (hYb₁ hy'Y)⟩
          have hcard := Finset.card_le_card (Finset.insert_subset hx₀_sec (Finset.insert_subset hy'_sec hCb₂))
          rw [Finset.card_insert_of_notMem (by
              intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
              · exact Finset.disjoint_left.mp hdisjXY hx₀X (h1 ▸ hy'Y)
              · exact Finset.disjoint_left.mp hdisjUC (Finset.mem_union_left _ hx₀X) h2),
            Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hdisjUC (Finset.mem_union_right _ hy'Y) h),
            hC4] at hcard
          have := hCE_nat b₂; omega
  · subst r
    -- CASE `r = w`: `w` has NO in-neighbors in `X.erase w ∪ Y` (size 10!), `b₁ → x₀`, `b₁ → a₂`, `KX₂ ≥ 12`!
    have hb₁x₀ : D.Adj b₁ x₀ := by
      have : x₀ ∈ outN D b₁ ∩ X := by
        rw [hb₁_outX_eq, hr_eq]; simp [hX_disj_all.2.2.2.2.1]
      exact mem_outN.mp (Finset.mem_inter.mp this).1
    have hb₁a₂ : D.Adj b₁ a₂ := by
      have : a₂ ∈ outN D b₁ ∩ X := by
        rw [hb₁_outX_eq, hr_eq]; simp [hX_disj_all.2.2.2.2.2.2.2.2.2.2.2.1]
      exact mem_outN.mp (Finset.mem_inter.mp this).1
    have hw_no_all : ∀ q ∈ X.erase w ∪ Y, ¬ D.Adj q w := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
      · have hqX := (Finset.mem_erase.mp h1).2
        have hq_ne := (Finset.mem_erase.mp h1).1
        rw [hX_eq] at hqX; simp only [Finset.mem_insert, Finset.mem_singleton] at hqX
        rcases hqX with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hw_not_Q₀ q (Finset.mem_insert_self q _)
        · exact hw_not_Q₀ q (Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₁))
        · exact hw_not_Q₀ q (Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₂))
        · exact hno_QaRa w hr_Ra q (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₁))
        · exact hno_QaRa w hr_Ra q (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₂))
        · exact absurd rfl hq_ne
      · exact hw_not_Q₀ q (Finset.mem_insert_of_mem (hYx₀ h2))
    have hwb10 : 8 ≤ 2 * slack D X.card w + 2 * nonEdgeCount D {w} (X.erase w) + 2 * nonEdgeCount D {w} Y := by
      have hdisj : Disjoint (X.erase w) Y := hdisjXY.mono_left (Finset.erase_subset w X)
      have hw_not : w ∉ X.erase w ∪ Y := by
        intro hm; rcases Finset.mem_union.mp hm with h1 | h2
        · exact (Finset.mem_erase.mp h1).1 rfl
        · exact Finset.disjoint_left.mp hdisjXY hwX h2
      have h1 := no_in_bound hD v hmin_v h6 hwX hw_not hw_no_all
      change (X.erase w ∪ Y).card ≤ 6 + slack D X.card w + nonEdgeCount D {w} (X.erase w ∪ Y) at h1
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hwX, hY5,
        nonEdgeCount_union_right D {w} hdisj] at h1
      omega
    have hKX₂_ge12 : 12 ≤ KX₂ := by
      have hne1 := hne_w_XX (X.erase w) (Finset.Subset.refl _)
      have hne2 : nonEdgeCount D {w} Y ≤ nonEdgeCount D X Y := by
        unfold nonEdgeCount; exact Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hwX)
      have hsum3 : slack D X.card x₀ + slack D X.card a₁ + slack D X.card w ≤ ∑ u ∈ X, slack D X.card u := by
        have hsub : ({x₀, a₁, w} : Finset V) ⊆ X :=
          Finset.insert_subset hx₀X (Finset.insert_subset ha₁X (Finset.singleton_subset_iff.mpr hwX))
        have hle := Finset.sum_le_sum_of_subset (f := slack D X.card) hsub
        rw [Finset.sum_insert (by simp [hX_disj_all.1, hX_disj_all.2.2.2.2.1]),
          Finset.sum_insert (by simp [hX_disj_all.2.2.2.2.2.2.2.2.1]), Finset.sum_singleton] at hle
        omega
      omega
    rcases (show (outN D b₁).card = 6 ∨ (outN D b₁).card = 7 by omega) with hb₁6 | hb₁7
    · -- `(outN D b₁).card = 6`, `(outN D b₁ ∩ Y).card = 4`: `b₁ → x₀ → a₁` and `b₁ → x₀ → y'` + `C(4)` ⇒ `d⁺⁺(b₁) ≥ 6`!
      have hCb₁ : C ⊆ secondOutN D b₁ := h4Y_C hKX₂_ge12 b₁ hb₁X (by omega)
      have hYs1 : (Y \ (outN D b₁ ∩ Y)).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := outN D b₁) (s₂ := Y)); omega
      obtain ⟨y', hy'_eq⟩ := Finset.card_eq_one.mp hYs1
      have hy'Y : y' ∈ Y := (Finset.mem_sdiff.mp (hy'_eq ▸ Finset.mem_singleton_self y')).1
      have hy'_not_b₁ : ¬ D.Adj b₁ y' := fun h =>
        (Finset.mem_sdiff.mp (hy'_eq ▸ Finset.mem_singleton_self y')).2 (Finset.mem_inter.mpr ⟨mem_outN.mpr h, hy'Y⟩)
      have hy'_sec : y' ∈ secondOutN D b₁ :=
        mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hdisjXY hb₁X (h ▸ hy'Y), hy'_not_b₁,
          x₀, hb₁x₀, mem_outN.mp (hYx₀ hy'Y)⟩
      have ha₁_sec : a₁ ∈ secondOutN D b₁ :=
        mem_secondOutN.mpr ⟨hX_disj_all.2.2.2.2.2.2.1, hD.2 a₁ b₁ ha₁b₁, x₀, hb₁x₀, hx₀a₁⟩
      have hcard := Finset.card_le_card (Finset.insert_subset ha₁_sec (Finset.insert_subset hy'_sec hCb₁))
      rw [Finset.card_insert_of_notMem (by
          intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
          · exact Finset.disjoint_left.mp hdisjXY ha₁X (h1 ▸ hy'Y)
          · exact Finset.disjoint_left.mp hdisjUC (Finset.mem_union_left _ ha₁X) h2),
        Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hdisjUC (Finset.mem_union_right _ hy'Y) h),
        hC4] at hcard
      have := hCE_nat b₁; omega
    · -- `(outN D b₁).card = 7`: `Y ⊆ outN D b₁`! Same `a₂` and `b₂` finish as `r = x₀`!
      have hYb₁ : Y ⊆ outN D b₁ := by
        have heq : outN D b₁ ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        rw [← heq]; exact Finset.inter_subset_left
      have ha₂_outX_sub : outN D a₂ ∩ X ⊆ {a₁, b₂} := fun z hz => by
        rw [Finset.mem_inter, mem_outN] at hz
        have hzX := hz.2; rw [hX_eq] at hzX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzX ⊢
        rcases hzX with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hz.1 (hD.2 z a₂ hx₀a₂)
        · exact Or.inl rfl
        · exact absurd hz.1 (hD.1 z)
        · exact absurd hz.1 (hD.2 z a₂ hb₁a₂)
        · exact Or.inr rfl
        · exact absurd hz.1 (hw_not_Q₀ a₂ (Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₂)))
      have ha₂_split : (outN D a₂).card = (outN D a₂ ∩ X).card + (outN D a₂ ∩ Y).card := by
        rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
          ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub a₂ ha₂X)]
      have ha₂_ge6 : 6 ≤ (outN D a₂).card := by have := hmin_v a₂; omega
      have ha₂_X_le2 : (outN D a₂ ∩ X).card ≤ 2 := by
        have := Finset.card_le_card ha₂_outX_sub; have : ({a₁, b₂} : Finset V).card ≤ 2 := Finset.card_le_two; omega
      have ha₂_Y_le5 : (outN D a₂ ∩ Y).card ≤ 5 := by
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D a₂) (s₂ := Y)); omega
      by_cases ha₂X1 : (outN D a₂ ∩ X).card ≤ 1
      · have h1 : (outN D a₂ ∩ X).card = 1 := by omega
        have hYa₂ : Y ⊆ outN D a₂ := by
          have heq : outN D a₂ ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          rw [← heq]; exact Finset.inter_subset_left
        exact delta6_z4_deg15_false hD hCE hmin v hmin_v h6 hY5 hC4 ha₂X h1 hYa₂
      · have ha₂_eq : outN D a₂ ∩ X = {a₁, b₂} :=
          Finset.eq_of_subset_of_card_le ha₂_outX_sub
            (by rw [Finset.card_pair hX_disj_all.2.2.2.2.2.2.2.1]; omega)
        have ha₂a₁ : D.Adj a₂ a₁ := mem_outN.mp (Finset.mem_inter.mp (ha₂_eq ▸ Finset.mem_insert_self a₁ {b₂})).1
        have ha₂b₂ : D.Adj a₂ b₂ :=
          mem_outN.mp (Finset.mem_inter.mp (ha₂_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))).1
        rcases (show (outN D a₂).card = 6 ∨ (outN D a₂).card = 7 by omega) with ha₂6 | ha₂7
        · have hCa₂ : C ⊆ secondOutN D a₂ := h4Y_C hKX₂_ge12 a₂ ha₂X (by omega)
          have hYs1 : (Y \ (outN D a₂ ∩ Y)).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := outN D a₂) (s₂ := Y)); omega
          obtain ⟨y', hy'_eq⟩ := Finset.card_eq_one.mp hYs1
          have hy'Y : y' ∈ Y := (Finset.mem_sdiff.mp (hy'_eq ▸ Finset.mem_singleton_self y')).1
          have hy'_not_a₂ : ¬ D.Adj a₂ y' := fun h =>
            (Finset.mem_sdiff.mp (hy'_eq ▸ Finset.mem_singleton_self y')).2 (Finset.mem_inter.mpr ⟨mem_outN.mpr h, hy'Y⟩)
          have hy'_sec : y' ∈ secondOutN D a₂ :=
            mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hdisjXY ha₂X (h ▸ hy'Y), hy'_not_a₂,
              a₁, ha₂a₁, mem_outN.mp (hYa₁ hy'Y)⟩
          have hb₁_sec : b₁ ∈ secondOutN D a₂ :=
            mem_secondOutN.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.2.2.1.symm, hD.2 b₁ a₂ hb₁a₂, a₁, ha₂a₁, ha₁b₁⟩
          have hcard := Finset.card_le_card (Finset.insert_subset hb₁_sec (Finset.insert_subset hy'_sec hCa₂))
          rw [Finset.card_insert_of_notMem (by
              intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
              · exact Finset.disjoint_left.mp hdisjXY hb₁X (h1 ▸ hy'Y)
              · exact Finset.disjoint_left.mp hdisjUC (Finset.mem_union_left _ hb₁X) h2),
            Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hdisjUC (Finset.mem_union_right _ hy'Y) h),
            hC4] at hcard
          have := hCE_nat a₂; omega
        · have hYa₂ : Y ⊆ outN D a₂ := by
            have heq : outN D a₂ ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            rw [← heq]; exact Finset.inter_subset_left
          rcases Nat.eq_zero_or_pos (arcCount D Y X) with heYX0 | heYX_pos
          · exact delta6_eYX_zero_false hD hCE hmin v hmin_v h6 hY5 hC4 heYX0
          · have hy'b₂_ex : ∃ y' ∈ Y, D.Adj y' b₂ := by
              by_contra hno; push Not at hno
              have h0 : arcCount D Y X = 0 := by
                apply arcCount_zero_of_no_adj; intro y hy z hzX hyz
                rw [hX_eq] at hzX; simp only [Finset.mem_insert, Finset.mem_singleton] at hzX
                rcases hzX with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hD.2 z y (mem_outN.mp (hYx₀ hy)) hyz
                · exact hD.2 z y (mem_outN.mp (hYa₁ hy)) hyz
                · exact hD.2 z y (mem_outN.mp (hYa₂ hy)) hyz
                · exact hD.2 z y (mem_outN.mp (hYb₁ hy)) hyz
                · exact hno y hy hyz
                · exact hw_not_Q₀ y (Finset.mem_insert_of_mem (hYx₀ hy)) hyz
              omega
            obtain ⟨y', hy'Y, hy'b₂⟩ := hy'b₂_ex
            have hb₂_outX_sub : outN D b₂ ∩ X ⊆ {x₀, b₁} := fun z hz => by
              rw [Finset.mem_inter, mem_outN] at hz
              have hzX := hz.2; rw [hX_eq] at hzX
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzX ⊢
              rcases hzX with rfl | rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hz.1 (hD.2 z b₂ ha₁b₂)
              · exact absurd hz.1 (hD.2 z b₂ ha₂b₂)
              · exact Or.inr rfl
              · exact absurd hz.1 (hD.1 z)
              · exact absurd hz.1 (hno_QaRa z hr_Ra b₂ (Finset.mem_insert_of_mem (mem_outN.mpr ha₁b₂)))
            have hb₂_Y_le4 : (outN D b₂ ∩ Y).card ≤ 4 := by
              have hsub : outN D b₂ ∩ Y ⊆ Y.erase y' := fun z hz =>
                Finset.mem_erase.mpr ⟨by rintro rfl; exact hD.2 z b₂ hy'b₂ (mem_outN.mp (Finset.mem_inter.mp hz).1),
                  (Finset.mem_inter.mp hz).2⟩
              have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hy'Y, hY5] at this; exact this
            have hb₂_split : (outN D b₂).card = (outN D b₂ ∩ X).card + (outN D b₂ ∩ Y).card := by
              rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
                ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub b₂ hb₂X)]
            have hb₂_ge6 : 6 ≤ (outN D b₂).card := by have := hmin_v b₂; omega
            have hb₂_X_le2 : (outN D b₂ ∩ X).card ≤ 2 := by
              have := Finset.card_le_card hb₂_outX_sub; have : ({x₀, b₁} : Finset V).card ≤ 2 := Finset.card_le_two; omega
            have hb₂6 : (outN D b₂).card = 6 := by omega
            have hb₂_eq : outN D b₂ ∩ X = {x₀, b₁} :=
              Finset.eq_of_subset_of_card_le hb₂_outX_sub (by rw [Finset.card_pair hX_disj_all.2.2.1]; omega)
            have hb₂x₀ : D.Adj b₂ x₀ := mem_outN.mp (Finset.mem_inter.mp (hb₂_eq ▸ Finset.mem_insert_self x₀ {b₁})).1
            have hCb₂ : C ⊆ secondOutN D b₂ := h4Y_C hKX₂_ge12 b₂ hb₂X (by omega)
            have ha₁_sec : a₁ ∈ secondOutN D b₂ :=
              mem_secondOutN.mpr ⟨hX_disj_all.2.2.2.2.2.2.2.1, hD.2 a₁ b₂ ha₁b₂, x₀, hb₂x₀, hx₀a₁⟩
            have hy'_sec : y' ∈ secondOutN D b₂ :=
              mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hdisjXY hb₂X (h ▸ hy'Y),
                hD.2 y' b₂ hy'b₂, x₀, hb₂x₀, mem_outN.mp (hYx₀ hy'Y)⟩
            have hcard := Finset.card_le_card (Finset.insert_subset ha₁_sec (Finset.insert_subset hy'_sec hCb₂))
            rw [Finset.card_insert_of_notMem (by
                intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
                · exact Finset.disjoint_left.mp hdisjXY ha₁X (h1 ▸ hy'Y)
                · exact Finset.disjoint_left.mp hdisjUC (Finset.mem_union_left _ ha₁X) h2),
              Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hdisjUC (Finset.mem_union_right _ hy'Y) h),
              hC4] at hcard
            have := hCE_nat b₂; omega

/-- Complete elimination of `δ = 6, |Y| = 5, |C| = 4` when `Y ⊆ N⁺(x₀)` and `|N⁺(x₀) ∩ X| ≤ 2`. -/
private lemma delta6_z4_false {D : Digraph V} (hD : IsOriented D)
    (hCE : IsMuCE D 1)
    (hmin : ∀ H : Digraph V, IsSubgraph H D → edgeCount H < edgeCount D → ¬ IsMuCE H 1)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC4 : (setOutN D (secondOutN D v) \ outN D v).card = 4)
    {x₀ : V} (hx₀X : x₀ ∈ outN D v)
    (ha1_le2 : (outN D x₀ ∩ outN D v).card ≤ 2)
    (hYx₀ : secondOutN D v ⊆ outN D x₀) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  have hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card := fun u => by
    have h := hCE u; rw [one_mul] at h; exact_mod_cast h
  obtain ⟨hdisjXY, _, hX_sub, _, _, _, _, _⟩ := exact_XY_equations hD v hmin_v
  have hx₀_split : (outN D x₀).card = (outN D x₀ ∩ X).card + (outN D x₀ ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub x₀ hx₀X)]
  have hx₀Y5 : (outN D x₀ ∩ Y).card = 5 := by rw [Finset.inter_eq_right.mpr hYx₀, hY5]
  have hx₀_ge6 : 6 ≤ (outN D x₀).card := by have := hmin_v x₀; omega
  rcases (show (outN D x₀ ∩ X).card = 1 ∨ (outN D x₀ ∩ X).card = 2 by omega) with ha1_1 | ha1_2
  · exact delta6_z4_deg15_false hD hCE hmin v hmin_v h6 hY5 hC4 hx₀X ha1_1 hYx₀
  · have hx₀_deg7 : (outN D x₀).card = 7 := by omega
    have hCx₀ : C ⊆ secondOutN D x₀ := C_subset_secondOutN_of_Y_sub hD v hmin_v hx₀X hYx₀
    set Q₀ := insert x₀ (outN D x₀)
    set S₀ := secondOutN D x₀ ∩ U
    set R₀ := U \ (Q₀ ∪ S₀)
    obtain ⟨_, hQ₀_card, _, hU₀_split, hno_Q₀R₀, _, _⟩ := exact_Rx_identity hD v hmin_v hx₀X
    have hU11 : U.card = 11 := by rw [Finset.card_union_of_disjoint hdisjXY, h6, hY5]
    have hQ₀8 : Q₀.card = 8 := by change Q₀.card = 1 + (outN D x₀).card at hQ₀_card; omega
    have hsplit_x₀ : (secondOutN D x₀).card = S₀.card + (secondOutN D x₀ ∩ C).card :=
      secondOutN_card_split_UC hD v hmin_v hx₀X
    have hCx₀4 : (secondOutN D x₀ ∩ C).card = 4 := by rw [Finset.inter_eq_right.mpr hCx₀, hC4]
    have hS₀_le2 : S₀.card ≤ 2 := by have := hCE_nat x₀; omega
    have hR₀_pos : 0 < R₀.card := by change U.card = Q₀.card + S₀.card + R₀.card at hU₀_split; omega
    obtain ⟨w, hwR₀⟩ := Finset.card_pos.mp hR₀_pos
    have hw_not_Q₀ : ∀ q ∈ Q₀, ¬ D.Adj q w := hno_Q₀R₀ w hwR₀
    have hw_not_Q₀_mem : w ∉ Q₀ := fun h => (Finset.mem_sdiff.mp hwR₀).2 (Finset.mem_union_left _ h)
    have hwX : w ∈ X := by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hwR₀).1 with hX | hY
      · exact hX
      · exact absurd (Finset.mem_insert_of_mem (hYx₀ hY)) hw_not_Q₀_mem
    -- Extract `A₁ = {a₁, a₂}` with `¬ D.Adj a₁ a₂`.
    obtain ⟨p, q, hpq, hA₁_pq⟩ := Finset.card_eq_two.mp ha1_2
    have hpA : p ∈ outN D x₀ ∩ X := hA₁_pq ▸ Finset.mem_insert_self p {q}
    have hqA : q ∈ outN D x₀ ∩ X := hA₁_pq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have ha_pair : ∃ a₁ a₂, a₁ ≠ a₂ ∧ outN D x₀ ∩ X = {a₁, a₂} ∧ ¬ D.Adj a₁ a₂ := by
      by_cases h : D.Adj p q
      · exact ⟨q, p, hpq.symm, by rw [hA₁_pq, Finset.pair_comm], hD.2 p q h⟩
      · exact ⟨p, q, hpq, hA₁_pq, h⟩
    obtain ⟨a₁, a₂, ha₁₂_ne, hA₁_eq, hnot_a₁a₂⟩ := ha_pair
    have ha₁_mem : a₁ ∈ outN D x₀ ∩ X := hA₁_eq ▸ Finset.mem_insert_self a₁ {a₂}
    have ha₂_mem : a₂ ∈ outN D x₀ ∩ X := hA₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
    have ha₁X : a₁ ∈ X := (Finset.mem_inter.mp ha₁_mem).2
    have ha₂X : a₂ ∈ X := (Finset.mem_inter.mp ha₂_mem).2
    have hx₀a₁ : D.Adj x₀ a₁ := mem_outN.mp (Finset.mem_inter.mp ha₁_mem).1
    have hx₀a₂ : D.Adj x₀ a₂ := mem_outN.mp (Finset.mem_inter.mp ha₂_mem).1
    have hx₀a₁_ne : x₀ ≠ a₁ := fun h => hD.1 x₀ (h ▸ hx₀a₁)
    have hx₀a₂_ne : x₀ ≠ a₂ := fun h => hD.1 x₀ (h ▸ hx₀a₂)
    have hw_ne_x₀ : w ≠ x₀ := fun h => hw_not_Q₀_mem (h ▸ Finset.mem_insert_self x₀ _)
    have hw_ne_a₁ : w ≠ a₁ := fun h => hw_not_Q₀_mem (h ▸ Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₁))
    have hw_ne_a₂ : w ≠ a₂ := fun h => hw_not_Q₀_mem (h ▸ Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₂))
    -- Remaining 2 vertices of `X` form `B_X := X \ {x₀, a₁, a₂, w}`.
    set F₄ : Finset V := {x₀, a₁, a₂, w}
    have hF₄_sub : F₄ ⊆ X := by
      intro z hz; simp only [F₄, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hx₀X
      · exact ha₁X
      · exact ha₂X
      · exact hwX
    have hF₄_card : F₄.card = 4 := by
      simp only [F₄]
      rw [Finset.card_insert_of_notMem (by simp [hx₀a₁_ne, hx₀a₂_ne, hw_ne_x₀.symm]),
        Finset.card_insert_of_notMem (by simp [ha₁₂_ne, hw_ne_a₁.symm]),
        Finset.card_insert_of_notMem (by simp [hw_ne_a₂.symm]), Finset.card_singleton]
    set B_X := X \ F₄
    have hBX2 : B_X.card = 2 := by
      have h := Finset.card_sdiff_add_card_eq_card hF₄_sub
      change B_X.card + F₄.card = X.card at h
      omega
    obtain ⟨u₁, u₂, hu₁₂, hBX_u⟩ := Finset.card_eq_two.mp hBX2
    have hb_pair : ∃ b₁ b₂, b₁ ≠ b₂ ∧ B_X = {b₁, b₂} ∧ ¬ D.Adj b₁ b₂ := by
      by_cases h : D.Adj u₁ u₂
      · exact ⟨u₂, u₁, hu₁₂.symm, by rw [hBX_u, Finset.pair_comm], hD.2 u₁ u₂ h⟩
      · exact ⟨u₁, u₂, hu₁₂, hBX_u, h⟩
    obtain ⟨b₁, b₂, hb₁₂_ne, hBX_eq, hnot_b₁b₂⟩ := hb_pair
    have hb₁_BX : b₁ ∈ B_X := hBX_eq ▸ Finset.mem_insert_self b₁ {b₂}
    have hb₂_BX : b₂ ∈ B_X := hBX_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
    have hb₁X : b₁ ∈ X := (Finset.mem_sdiff.mp hb₁_BX).1
    have hb₂X : b₂ ∈ X := (Finset.mem_sdiff.mp hb₂_BX).1
    have hb₁_notF₄ : b₁ ∉ F₄ := (Finset.mem_sdiff.mp hb₁_BX).2
    have hb₂_notF₄ : b₂ ∉ F₄ := (Finset.mem_sdiff.mp hb₂_BX).2
    have ha₁_outX_sub : outN D a₁ ∩ X ⊆ B_X := fun z hz => by
      rw [Finset.mem_inter, mem_outN] at hz
      refine Finset.mem_sdiff.mpr ⟨hz.2, fun hF => ?_⟩
      simp only [F₄, Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl | rfl
      · exact hD.2 z a₁ hx₀a₁ hz.1
      · exact hD.1 z hz.1
      · exact hnot_a₁a₂ hz.1
      · exact hw_not_Q₀ a₁ (Finset.mem_insert_of_mem (mem_outN.mpr hx₀a₁)) hz.1
    have ha₁_split : (outN D a₁).card = (outN D a₁ ∩ X).card + (outN D a₁ ∩ Y).card := by
      rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub a₁ ha₁X)]
    have ha₁_ge6 : 6 ≤ (outN D a₁).card := by have := hmin_v a₁; omega
    have ha₁X_le2 : (outN D a₁ ∩ X).card ≤ 2 := by
      have := Finset.card_le_card ha₁_outX_sub; omega
    have ha₁Y_le5 : (outN D a₁ ∩ Y).card ≤ 5 := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D a₁) (s₂ := Y)); omega
    rcases (show (outN D a₁ ∩ X).card = 1 ∨ (outN D a₁ ∩ X).card = 2 by omega) with ha₁X1 | ha₁X2
    · have hYa₁ : Y ⊆ outN D a₁ := by
        have heq : outN D a₁ ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        rw [← heq]; exact Finset.inter_subset_left
      exact delta6_z4_deg15_false hD hCE hmin v hmin_v h6 hY5 hC4 ha₁X ha₁X1 hYa₁
    · rcases (show (outN D a₁ ∩ Y).card = 4 ∨ (outN D a₁ ∩ Y).card = 5 by omega) with ha₁Y4 | ha₁Y5
      · exact delta6_z4_a1_two_deg6 hD hCE hmin v hmin_v h6 hY5 hC4 hx₀X ha₁X ha₂X hwX
          hx₀_deg7 hYx₀ hx₀a₁ hx₀a₂ hnot_a₁a₂ ha₁₂_ne hw_not_Q₀ hw_ne_x₀ hw_ne_a₁ hw_ne_a₂
          (by omega) ha₁Y4
      · have hYa₁ : Y ⊆ outN D a₁ := by
          have heq : outN D a₁ ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          rw [← heq]; exact Finset.inter_subset_left
        have ha₁_eq_BX : outN D a₁ ∩ X = {b₁, b₂} := by
          rw [← hBX_eq]; exact Finset.eq_of_subset_of_card_le ha₁_outX_sub (by omega)
        have ha₁b₁ : D.Adj a₁ b₁ := mem_outN.mp (Finset.mem_inter.mp (ha₁_eq_BX ▸ Finset.mem_insert_self b₁ {b₂})).1
        have ha₁b₂ : D.Adj a₁ b₂ :=
          mem_outN.mp (Finset.mem_inter.mp (ha₁_eq_BX ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))).1
        have hX_disj_all : x₀ ≠ a₁ ∧ x₀ ≠ a₂ ∧ x₀ ≠ b₁ ∧ x₀ ≠ b₂ ∧ x₀ ≠ w ∧
            a₁ ≠ a₂ ∧ a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₁ ≠ w ∧
            a₂ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₂ ≠ w ∧ b₁ ≠ b₂ ∧ b₁ ≠ w ∧ b₂ ≠ w := by
          refine ⟨hx₀a₁_ne, hx₀a₂_ne, fun h => hb₁_notF₄ (h ▸ Finset.mem_insert_self x₀ _),
            fun h => hb₂_notF₄ (h ▸ Finset.mem_insert_self x₀ _), hw_ne_x₀.symm,
            ha₁₂_ne, fun h => hb₁_notF₄ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ _)),
            fun h => hb₂_notF₄ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ _)), hw_ne_a₁.symm,
            fun h => hb₁_notF₄ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self a₂ _))),
            fun h => hb₂_notF₄ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self a₂ _))),
            hw_ne_a₂.symm, hb₁₂_ne,
            fun h => hb₁_notF₄ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))),
            fun h => hb₂_notF₄ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))))⟩
        have hnot_x₀b₁ : ¬ D.Adj x₀ b₁ := fun h => by
          have hm : b₁ ∈ outN D x₀ ∩ X := Finset.mem_inter.mpr ⟨mem_outN.mpr h, hb₁X⟩
          rw [hA₁_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · exact hX_disj_all.2.2.2.2.2.2.1 h1.symm
          · exact hX_disj_all.2.2.2.2.2.2.2.2.2.1 h2.symm
        have hnot_x₀b₂ : ¬ D.Adj x₀ b₂ := fun h => by
          have hm : b₂ ∈ outN D x₀ ∩ X := Finset.mem_inter.mpr ⟨mem_outN.mpr h, hb₂X⟩
          rw [hA₁_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · exact hX_disj_all.2.2.2.2.2.2.2.1 h1.symm
          · exact hX_disj_all.2.2.2.2.2.2.2.2.2.2.1 h2.symm
        have hX_eq : X = {x₀, a₁, a₂, b₁, b₂, w} := by
          ext z; constructor
          · intro hzX
            by_cases hzF : z ∈ F₄
            · simp only [F₄, Finset.mem_insert, Finset.mem_singleton] at hzF ⊢
              rcases hzF with rfl | rfl | rfl | rfl <;> simp
            · have hzB : z ∈ B_X := Finset.mem_sdiff.mpr ⟨hzX, hzF⟩
              rw [hBX_eq] at hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hzB ⊢
              rcases hzB with rfl | rfl <;> simp
          · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hx₀X
            · exact ha₁X
            · exact ha₂X
            · exact hb₁X
            · exact hb₂X
            · exact hwX
        exact delta6_z4_a1_two_deg7 hD hCE hmin v hmin_v h6 hY5 hC4 hx₀X ha₁X ha₂X hb₁X hb₂X hwX
          hX_eq hX_disj_all hx₀_deg7 hYx₀ hx₀a₁ hx₀a₂ hnot_x₀b₁ hnot_x₀b₂ hw_not_Q₀
          (by omega) hYa₁ ha₁b₁ ha₁b₂ hnot_b₁b₂

/-- Reusable `d⁺(u) = 6` tightness lemma for `δ = 6, |Y| = 5, |C| = 3`:
any `u ∈ X` with `(outN D u).card = 6` and `2 ≤ (outN D u ∩ Y).card` satisfies
`C ⊆ secondOutN D u`, `Ru.card = 2`, `Su.card = 2`, `Ru ⊆ X`, and at most 1 unit of slack/non-edge/arc
outside `Ru`. -/
private lemma delta6_z3_deg6_Rx {D : Digraph V} (hD : IsOriented D)
    (hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC3 : (setOutN D (secondOutN D v) \ outN D v).card = 3)
    {u : V} (huX : u ∈ outN D v) (hu6 : (outN D u).card = 6)
    (huY2 : 2 ≤ (outN D u ∩ secondOutN D v).card) :
    let X := outN D v
    let Y := secondOutN D v
    let C := setOutN D Y \ X
    let U := X ∪ Y
    let Qu := insert u (outN D u)
    let Su := secondOutN D u ∩ U
    let Ru := U \ (Qu ∪ Su)
    C ⊆ secondOutN D u ∧ Ru.card = 2 ∧ Su.card = 2 ∧ Ru ⊆ X ∧
      2 * (∑ w ∈ U \ Ru, slack D X.card w) + 2 * arcCount D Ru Su + 2 * nonEdgeCount D Ru Su +
        nonEdgeCount D (U \ Ru) (U \ Ru) ≤ 2 := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set K₂ := 2 * (∑ w ∈ U, slack D X.card w) + nonEdgeCount D U U
  obtain ⟨hdisjXY, _, _, _, _, heYC, _, _⟩ := exact_XY_equations hD v hmin_v
  have heYC' : 2 * arcCount D Y C + Y.card * Y.card = X.card * X.card + X.card + Y.card + K₂ := heYC
  rw [h6, hY5] at heYC'
  have hK₂_ge6 : 6 ≤ K₂ := delta6_K2_ge_six hD hCE_nat v hmin_v h6 hY5
  have heYC_le15 : arcCount D Y C ≤ 15 := by
    have := arcCount_le_mul D Y C; rw [hY5, hC3] at this; exact this
  have hK₂_le8 : K₂ ≤ 8 := by omega
  have heYC_ge14 : 14 ≤ arcCount D Y C := by omega
  -- Every `y ∈ Y` has `2 ≤ (outN D y ∩ C).card`.
  have hyC_ge2 : ∀ y ∈ Y, 2 ≤ (outN D y ∩ C).card := by
    intro y hyY
    have hsplit : arcCount D Y C = (outN D y ∩ C).card + arcCount D (Y.erase y) C := by
      unfold arcCount; rw [← Finset.add_sum_erase _ _ hyY]
    have her : arcCount D (Y.erase y) C ≤ 12 := by
      have := arcCount_le_mul D (Y.erase y) C; rw [Finset.card_erase_of_mem hyY, hY5, hC3] at this; exact this
    omega
  -- `C ⊆ secondOutN D u` since `2 ≤ (outN D u ∩ Y).card` and `14 ≤ arcCount D Y C`.
  have hCu : C ⊆ secondOutN D u := by
    intro c hcC
    by_contra hc_not
    set Yu := outN D u ∩ Y
    have hYu_sub : Yu ⊆ Y := Finset.inter_subset_right
    have hsplit : arcCount D Y C = arcCount D Yu C + arcCount D (Y \ Yu) C := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hYu_sub]
      exact arcCount_union_left D Finset.disjoint_sdiff C
    have hYu_c : ∀ y ∈ Yu, (outN D y ∩ C).card ≤ 2 := by
      intro y hy
      have hsub : outN D y ∩ C ⊆ C.erase c := fun c' hc' =>
        Finset.mem_erase.mpr ⟨by
          rintro rfl
          exact hc_not (mem_secondOutN_of_YC hD v hmin_v huX (hYu_sub hy) hcC
            (mem_outN.mp (Finset.mem_inter.mp hy).1) (mem_outN.mp (Finset.mem_inter.mp hc').1)),
          (Finset.mem_inter.mp hc').2⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hcC, hC3] at this; exact this
    have h1 : arcCount D Yu C ≤ Yu.card * 2 := by
      calc arcCount D Yu C ≤ ∑ _y ∈ Yu, 2 := Finset.sum_le_sum hYu_c
        _ = Yu.card * 2 := by simp [Finset.sum_const]
    have h2 : arcCount D (Y \ Yu) C ≤ (Y \ Yu).card * 3 := by
      have := arcCount_le_mul D (Y \ Yu) C; rw [hC3] at this; exact this
    have h3 : (Y \ Yu).card + Yu.card = 5 := by
      have := Finset.card_sdiff_add_card_eq_card hYu_sub; omega
    omega
  set Qu := insert u (outN D u)
  set Su := secondOutN D u ∩ U
  set Ru := U \ (Qu ∪ Su)
  obtain ⟨_, hQu_card, _, hU_split, _, hRu_K₂, _⟩ := exact_Rx_identity hD v hmin_v huX
  have hU11 : U.card = 11 := by rw [Finset.card_union_of_disjoint hdisjXY, h6, hY5]
  have hQu7 : Qu.card = 7 := by change Qu.card = 1 + (outN D u).card at hQu_card; omega
  have hsplit_u : (secondOutN D u).card = Su.card + (secondOutN D u ∩ C).card :=
    secondOutN_card_split_UC hD v hmin_v huX
  have hCu3 : (secondOutN D u ∩ C).card = 3 := by rw [Finset.inter_eq_right.mpr hCu, hC3]
  have hSu_le2 : Su.card ≤ 2 := by have := hCE_nat u; omega
  have hRu_ge2 : 2 ≤ Ru.card := by change U.card = Qu.card + Su.card + Ru.card at hU_split; omega
  have hsu0 : slack D X.card u = 0 := by unfold slack; omega
  have hRu_K₂' : K₂ = 2 * ∑ w ∈ U \ Ru, slack D X.card w + 2 * Ru.card * (1 + slack D X.card u) +
      Ru.card * (Ru.card - 1) + 2 * arcCount D Ru Su + 2 * arcCount D Ru C +
      2 * nonEdgeCount D Ru Su + nonEdgeCount D (U \ Ru) (U \ Ru) := hRu_K₂
  rw [hsu0] at hRu_K₂'
  have hRu_le2 : Ru.card ≤ 2 := by
    by_contra hgt; have hge3 : 3 ≤ Ru.card := by omega
    have hmul : 6 ≤ Ru.card * (Ru.card - 1) := Nat.mul_le_mul hge3 (show 2 ≤ Ru.card - 1 by omega)
    omega
  have hRu2 : Ru.card = 2 := by omega
  have hSu2 : Su.card = 2 := by change U.card = Qu.card + Su.card + Ru.card at hU_split; omega
  rw [hRu2] at hRu_K₂'
  have hRu_sub_X : Ru ⊆ X := by
    intro w hwR
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hwR).1 with hwX | hwY
    · exact hwX
    · exfalso
      have hge2 : 2 ≤ (outN D w ∩ C).card := hyC_ge2 w hwY
      have hle : (outN D w ∩ C).card ≤ arcCount D Ru C :=
        Finset.single_le_sum (f := fun z => (outN D z ∩ C).card) (fun _ _ => Nat.zero_le _) hwR
      omega
  refine ⟨hCu, hRu2, hSu2, hRu_sub_X, ?_⟩
  change 2 * (∑ w ∈ U \ Ru, slack D X.card w) + 2 * arcCount D Ru Su + 2 * nonEdgeCount D Ru Su +
    nonEdgeCount D (U \ Ru) (U \ Ru) ≤ 2
  omega

/-- Key `δ = 6, |Y| = 5, |C| = 3` degree-6 contradiction for any `b ∈ X \ ({x₀} ∪ A₁)` with
`D.Adj b x₀`, `(outN D b).card = 6`, and `3 - A₁.card ≤ (outN D b ∩ (X \ ({x₀} ∪ A₁))).card`. -/
private lemma z3_b_deg6_contradiction {D : Digraph V} (hD : IsOriented D)
    (hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC3 : (setOutN D (secondOutN D v) \ outN D v).card = 3)
    {x₀ b : V} (hx₀X : x₀ ∈ outN D v) (hYx₀ : secondOutN D v ⊆ outN D x₀)
    (hbX : b ∈ outN D v) (hb_not_Q₀ : b ∉ insert x₀ (outN D x₀ ∩ outN D v))
    (hbx₀ : D.Adj b x₀) (hb6 : (outN D b).card = 6)
    (hb_rest : 3 - (outN D x₀ ∩ outN D v).card ≤
      (outN D b ∩ (outN D v \ insert x₀ (outN D x₀ ∩ outN D v))).card) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set A₁ := outN D x₀ ∩ X
  set K₂ := 2 * (∑ w ∈ U, slack D X.card w) + nonEdgeCount D U U
  obtain ⟨hdisjXY, hdisjUC, hX_sub, _, _, heYC, _, _⟩ := exact_XY_equations hD v hmin_v
  have heYC' : 2 * arcCount D Y C + Y.card * Y.card = X.card * X.card + X.card + Y.card + K₂ := heYC
  rw [h6, hY5] at heYC'
  have hK₂_ge6 : 6 ≤ K₂ := delta6_K2_ge_six hD hCE_nat v hmin_v h6 hY5
  have heYC_ge14 : 14 ≤ arcCount D Y C := by omega
  have hyC_ge2 : ∀ y ∈ Y, 2 ≤ (outN D y ∩ C).card := by
    intro y hyY
    have hsplit : arcCount D Y C = (outN D y ∩ C).card + arcCount D (Y.erase y) C := by
      unfold arcCount; rw [← Finset.add_sum_erase _ _ hyY]
    have her : arcCount D (Y.erase y) C ≤ 12 := by
      have := arcCount_le_mul D (Y.erase y) C; rw [Finset.card_erase_of_mem hyY, hY5, hC3] at this; exact this
    omega
  have hb_split : (outN D b).card = (outN D b ∩ X).card + (outN D b ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub b hbX)]
  have hbX_le5 : (outN D b ∩ X).card ≤ 5 := by
    have hsub : outN D b ∩ X ⊆ X.erase b := fun z hz =>
      Finset.mem_erase.mpr ⟨by rintro rfl; exact hD.1 z (mem_outN.mp (Finset.mem_inter.mp hz).1),
        (Finset.mem_inter.mp hz).2⟩
    have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hbX, h6] at this; exact this
  -- Partition `outN D b ∩ X` into `{x₀} ⊔ (outN D b ∩ A₁) ⊔ (outN D b ∩ (X \ insert x₀ A₁))`.
  have hx₀_not_A₁ : x₀ ∉ A₁ := fun h => hD.1 x₀ (mem_outN.mp (Finset.mem_inter.mp h).1)
  have hA₁_sub_X : A₁ ⊆ X := Finset.inter_subset_right
  have hx₀A₁_sub_X : insert x₀ A₁ ⊆ X := Finset.insert_subset hx₀X hA₁_sub_X
  have hpartX : (outN D b ∩ X).card =
      1 + (outN D b ∩ A₁).card + (outN D b ∩ (X \ insert x₀ A₁)).card := by
    have h1 : outN D b ∩ X = (outN D b ∩ insert x₀ A₁) ∪ (outN D b ∩ (X \ insert x₀ A₁)) := by
      rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hx₀A₁_sub_X]
    have h2 : outN D b ∩ insert x₀ A₁ = insert x₀ (outN D b ∩ A₁) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hzb, rfl | hzA⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzb, hzA⟩
      · rintro (rfl | ⟨hzb, hzA⟩)
        · exact ⟨mem_outN.mpr hbx₀, Or.inl rfl⟩
        · exact ⟨hzb, Or.inr hzA⟩
    rw [h1, Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right),
      h2, Finset.card_insert_of_notMem (fun h => hx₀_not_A₁ (Finset.mem_inter.mp h).2)]
    omega
  -- `A₁ \ outN D b` and `Y \ outN D b` are both subsets of `secondOutN D b` (via `b → x₀`).
  have hY_sec : Y \ outN D b ⊆ secondOutN D b := fun y hy => by
    rw [Finset.mem_sdiff] at hy
    refine mem_secondOutN.mpr ⟨fun h => Finset.disjoint_left.mp hdisjXY hbX (h ▸ hy.1),
      fun h => hy.2 (mem_outN.mpr h), x₀, hbx₀, mem_outN.mp (hYx₀ hy.1)⟩
  have hA₁_sec : A₁ \ outN D b ⊆ secondOutN D b := fun a ha => by
    rw [Finset.mem_sdiff] at ha
    refine mem_secondOutN.mpr ⟨fun h => hb_not_Q₀ (Finset.mem_insert_of_mem (h ▸ ha.1)),
      fun h => ha.2 (mem_outN.mpr h), x₀, hbx₀, mem_outN.mp (Finset.mem_inter.mp ha.1).1⟩
  have hdisj_AY : Disjoint (A₁ \ outN D b) (Y \ outN D b) :=
    hdisjXY.mono (Finset.Subset.trans Finset.sdiff_subset hA₁_sub_X) Finset.sdiff_subset
  have hdisj_AYC : Disjoint ((A₁ \ outN D b) ∪ (Y \ outN D b)) (secondOutN D b ∩ C) :=
    hdisjUC.mono (Finset.union_subset
      (Finset.Subset.trans (Finset.Subset.trans Finset.sdiff_subset hA₁_sub_X) Finset.subset_union_left)
      (Finset.Subset.trans Finset.sdiff_subset Finset.subset_union_right))
      Finset.inter_subset_right
  have hsec_ge : (A₁ \ outN D b).card + (Y \ outN D b).card + (secondOutN D b ∩ C).card ≤ (secondOutN D b).card := by
    have hsub := Finset.union_subset (Finset.union_subset hA₁_sec hY_sec) (Finset.inter_subset_left (s₂ := C))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_AYC, Finset.card_union_of_disjoint hdisj_AY] at hcard
    exact hcard
  have hY_sdiff_card : (Y \ outN D b).card + (outN D b ∩ Y).card = 5 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := outN D b) (s₂ := Y))
    rw [show Y \ (outN D b ∩ Y) = Y \ outN D b from by ext z; simp] at h; omega
  have hA₁_sdiff_card : (A₁ \ outN D b).card + (outN D b ∩ A₁).card = A₁.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := outN D b) (s₂ := A₁))
    rw [show A₁ \ (outN D b ∩ A₁) = A₁ \ outN D b from by ext z; simp] at h; exact h
  have hsec_lt : (secondOutN D b).card < 6 := by have := hCE_nat b; omega
  by_cases hk5 : (outN D b ∩ X).card = 5
  · have hbY1 : (outN D b ∩ Y).card = 1 := by omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hbY1
    have hy_mem : y ∈ outN D b ∩ Y := hy_eq ▸ Finset.mem_singleton_self y
    have hCsub : outN D y ∩ C ⊆ secondOutN D b ∩ C := fun c hc =>
      Finset.mem_inter.mpr ⟨mem_secondOutN_of_YC hD v hmin_v hbX (Finset.mem_inter.mp hy_mem).2
        (Finset.mem_inter.mp hc).2 (mem_outN.mp (Finset.mem_inter.mp hy_mem).1)
        (mem_outN.mp (Finset.mem_inter.mp hc).1), (Finset.mem_inter.mp hc).2⟩
    have hCge2 : 2 ≤ (secondOutN D b ∩ C).card :=
      le_trans (hyC_ge2 y (Finset.mem_inter.mp hy_mem).2) (Finset.card_le_card hCsub)
    omega
  · have hbY_ge2 : 2 ≤ (outN D b ∩ Y).card := by omega
    have hCb : C ⊆ secondOutN D b :=
      (delta6_z3_deg6_Rx hD hCE_nat v hmin_v h6 hY5 hC3 hbX hb6 hbY_ge2).1
    have hCge3 : (secondOutN D b ∩ C).card = 3 := by rw [Finset.inter_eq_right.mpr hCb, hC3]
    omega

/-- Unified elimination of `δ = 6, |Y| = 5, |C| = 3` whenever `x₀ ∈ X`, `Y ⊆ N⁺(x₀)`,
`|N⁺(x₀) ∩ X| ≤ 2`, AND `|N⁺⁺(x₀) ∩ U| ≤ 2` (covers BOTH `a₁ = 1` and `a₁ = 2, d⁺⁺_X = 2`!). -/
private lemma delta6_z3_R0_nonempty {D : Digraph V} (hD : IsOriented D)
    (hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC3 : (setOutN D (secondOutN D v) \ outN D v).card = 3)
    {x₀ : V} (hx₀X : x₀ ∈ outN D v)
    (ha1_le2 : (outN D x₀ ∩ outN D v).card ≤ 2)
    (hYx₀ : secondOutN D v ⊆ outN D x₀)
    (hS₀_le2 : (secondOutN D x₀ ∩ (outN D v ∪ secondOutN D v)).card ≤ 2) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set A₁ := outN D x₀ ∩ X
  set Q₀ := insert x₀ (outN D x₀)
  set S₀ := secondOutN D x₀ ∩ U
  set R₀ := U \ (Q₀ ∪ S₀)
  set K₂ := 2 * (∑ w ∈ U, slack D X.card w) + nonEdgeCount D U U
  obtain ⟨hdisjXY, _, hX_sub, _, _, heYC, _, _⟩ := exact_XY_equations hD v hmin_v
  have heYC' : 2 * arcCount D Y C + Y.card * Y.card = X.card * X.card + X.card + Y.card + K₂ := heYC
  rw [h6, hY5] at heYC'
  have hK₂_ge6 : 6 ≤ K₂ := delta6_K2_ge_six hD hCE_nat v hmin_v h6 hY5
  have heYC_le15 : arcCount D Y C ≤ 15 := by
    have := arcCount_le_mul D Y C; rw [hY5, hC3] at this; exact this
  have hK₂_le8 : K₂ ≤ 8 := by omega
  have hx₀_split : (outN D x₀).card = A₁.card + (outN D x₀ ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub x₀ hx₀X)]
  have hx₀Y5 : (outN D x₀ ∩ Y).card = 5 := by rw [Finset.inter_eq_right.mpr hYx₀, hY5]
  have hx₀_ge6 : 6 ≤ (outN D x₀).card := by have := hmin_v x₀; omega
  have ha1_ge1 : 1 ≤ A₁.card := by omega
  obtain ⟨_, hQ₀_card, hdisj_Q₀S₀, hU₀_split, _, hR₀_K₂, _⟩ := exact_Rx_identity hD v hmin_v hx₀X
  have hU11 : U.card = 11 := by rw [Finset.card_union_of_disjoint hdisjXY, h6, hY5]
  have hQ₀_eq : Q₀.card = 6 + A₁.card := by change Q₀.card = 1 + (outN D x₀).card at hQ₀_card; omega
  have hR₀_ge : 3 - A₁.card ≤ R₀.card := by
    change U.card = Q₀.card + S₀.card + R₀.card at hU₀_split; omega
  have hsx₀ : slack D X.card x₀ = A₁.card - 1 := by unfold slack; omega
  have hx₀_UR₀ : x₀ ∈ U \ R₀ :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx₀X,
      fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_insert_self x₀ _))⟩
  have hsum_er : ∑ u ∈ U \ R₀, slack D X.card u =
      slack D X.card x₀ + ∑ u ∈ (U \ R₀).erase x₀, slack D X.card u :=
    (Finset.add_sum_erase _ _ hx₀_UR₀).symm
  have hR₀_K₂' : K₂ = 2 * ∑ u ∈ U \ R₀, slack D X.card u + 2 * R₀.card * (1 + slack D X.card x₀) +
      R₀.card * (R₀.card - 1) + 2 * arcCount D R₀ S₀ + 2 * arcCount D R₀ C +
      2 * nonEdgeCount D R₀ S₀ + nonEdgeCount D (U \ R₀) (U \ R₀) := hR₀_K₂
  rw [hsum_er, hsx₀] at hR₀_K₂'
  -- Compute exact `R₀.card = 3 - A₁.card`, `S₀.card = 2`, and the slack budget `≤ 2`!
  have hR₀_card : R₀.card = 3 - A₁.card := by
    rcases (show A₁.card = 1 ∨ A₁.card = 2 by omega) with ha1 | ha2
    · rw [ha1] at hR₀_K₂' hR₀_ge ⊢
      by_contra hne; have hge3 : 3 ≤ R₀.card := by omega
      have hmul : 6 ≤ R₀.card * (R₀.card - 1) := Nat.mul_le_mul hge3 (show 2 ≤ R₀.card - 1 by omega)
      omega
    · rw [ha2] at hR₀_K₂' hR₀_ge ⊢
      by_contra hne; have hge2 : 2 ≤ R₀.card := by omega
      have hmul : 2 ≤ R₀.card * (R₀.card - 1) := Nat.mul_le_mul hge2 (show 1 ≤ R₀.card - 1 by omega)
      omega
  have hS₀2 : S₀.card = 2 := by change U.card = Q₀.card + S₀.card + R₀.card at hU₀_split; omega
  have hbudget : 2 * ∑ u ∈ (U \ R₀).erase x₀, slack D X.card u +
      2 * (arcCount D R₀ S₀ + nonEdgeCount D R₀ S₀) + nonEdgeCount D (U \ R₀) (U \ R₀) ≤ 2 := by
    rcases (show A₁.card = 1 ∨ A₁.card = 2 by omega) with ha1 | ha2
    · rw [ha1] at hR₀_card hR₀_K₂'; rw [hR₀_card] at hR₀_K₂'; omega
    · rw [ha2] at hR₀_card hR₀_K₂'; rw [hR₀_card] at hR₀_K₂'; omega
  -- `R₀ ⊆ X \ insert x₀ A₁` and `S₀ ⊆ X \ insert x₀ A₁`, and `S₀ ⊆ (U \ R₀).erase x₀`!
  have hR₀_sub_rest : R₀ ⊆ X \ insert x₀ A₁ := fun z hz => by
    have hzU := (Finset.mem_sdiff.mp hz).1
    have hz_notQ : z ∉ Q₀ := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h)
    refine Finset.mem_sdiff.mpr ⟨?_, fun hm => ?_⟩
    · rcases Finset.mem_union.mp hzU with hzX | hzY
      · exact hzX
      · exact absurd (Finset.mem_insert_of_mem (hYx₀ hzY)) hz_notQ
    · rcases Finset.mem_insert.mp hm with rfl | hzA
      · exact hz_notQ (Finset.mem_insert_self z _)
      · exact hz_notQ (Finset.mem_insert_of_mem (Finset.mem_inter.mp hzA).1)
  have hS₀_sub_rest : S₀ ⊆ X \ insert x₀ A₁ := fun z hz => by
    have hzU := (Finset.mem_inter.mp hz).2
    have hz_notQ : z ∉ Q₀ := fun h => Finset.disjoint_left.mp hdisj_Q₀S₀ h hz
    refine Finset.mem_sdiff.mpr ⟨?_, fun hm => ?_⟩
    · rcases Finset.mem_union.mp hzU with hzX | hzY
      · exact hzX
      · exact absurd (Finset.mem_insert_of_mem (hYx₀ hzY)) hz_notQ
    · rcases Finset.mem_insert.mp hm with rfl | hzA
      · exact hz_notQ (Finset.mem_insert_self z _)
      · exact hz_notQ (Finset.mem_insert_of_mem (Finset.mem_inter.mp hzA).1)
  have hS₀_sub_er : S₀ ⊆ (U \ R₀).erase x₀ := fun z hz =>
    Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp (hS₀_sub_rest hz)).2 (by rw [heq]; exact Finset.mem_insert_self x₀ _),
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).2, fun hR => (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_right _ hz)⟩⟩
  have hdisj_R₀S₀ : Disjoint R₀ S₀ := Finset.disjoint_left.mpr fun z hzR hzS =>
    (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_right _ hzS)
  have hpair_RS := arcCount_add_arcCount_add_nonEdgeCount_disj hD hdisj_R₀S₀
  -- Split on `arcCount D R₀ S₀ + nonEdgeCount D R₀ S₀ = 1` vs `0`!
  rcases (show arcCount D R₀ S₀ + nonEdgeCount D R₀ S₀ = 0 ∨
      arcCount D R₀ S₀ + nonEdgeCount D R₀ S₀ = 1 by omega) with hRS0 | hRS1
  · -- Case 0: EVERY `b ∈ S₀` beats ALL of `R₀` (size `3 - A₁.card`)!
    have hSR_full : arcCount D S₀ R₀ = S₀.card * R₀.card := by
      rw [mul_comm] at hpair_RS; omega
    have hall_bR : ∀ b ∈ S₀, R₀ ⊆ outN D b := by
      intro b hbS
      have hge : ∀ z ∈ S₀, (outN D z ∩ R₀).card ≤ R₀.card := fun z _ =>
        Finset.card_le_card Finset.inter_subset_right
      have hsum_eq : ∑ z ∈ S₀, (outN D z ∩ R₀).card = ∑ _z ∈ S₀, R₀.card := by
        simpa [arcCount, Finset.sum_const] using hSR_full
      have hcard_eq : (outN D b ∩ R₀).card = R₀.card := by
        by_contra hne
        have hlt : (outN D b ∩ R₀).card < R₀.card := lt_of_le_of_ne (hge b hbS) hne
        have hlt_sum : ∑ z ∈ S₀, (outN D z ∩ R₀).card < ∑ _z ∈ S₀, R₀.card :=
          Finset.sum_lt_sum hge ⟨b, hbS, hlt⟩
        omega
      have heq : outN D b ∩ R₀ = R₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← heq]; exact Finset.inter_subset_left
    -- For every `b ∈ S₀`, `1 ≤ slack b + nonEdgeCount D {x₀} {b}`!
    have hper_b : ∀ b ∈ S₀, 1 ≤ slack D X.card b + nonEdgeCount D {x₀} {b} := by
      intro b hbS
      have hb_rest_mem := hS₀_sub_rest hbS
      have hbX : b ∈ X := (Finset.mem_sdiff.mp hb_rest_mem).1
      have hb_not_Q : b ∉ insert x₀ A₁ := (Finset.mem_sdiff.mp hb_rest_mem).2
      have hnot_x₀b : ¬ D.Adj x₀ b := fun h =>
        hb_not_Q (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨mem_outN.mpr h, hbX⟩))
      by_cases hbx₀ : D.Adj b x₀
      · by_contra hlt
        have hsb0 : slack D X.card b = 0 := by omega
        have hb6 : (outN D b).card = 6 := card_outN_eq_of_slack_zero (by have := hmin_v b; omega) (by rw [← h6]; omega)
        have hsub : R₀ ⊆ outN D b ∩ (X \ insert x₀ A₁) :=
          Finset.subset_inter (hall_bR b hbS) hR₀_sub_rest
        have hb_rest : 3 - A₁.card ≤ (outN D b ∩ (X \ insert x₀ A₁)).card := by
          have := Finset.card_le_card hsub; omega
        exact z3_b_deg6_contradiction hD hCE_nat v hmin_v h6 hY5 hC3 hx₀X hYx₀ hbX hb_not_Q hbx₀ hb6 hb_rest
      · have hne1 : 1 ≤ nonEdgeCount D {x₀} {b} :=
          one_le_nonEdgeCount_of_mem (Finset.mem_singleton_self x₀) (Finset.mem_singleton_self b)
            (fun h => hb_not_Q (by rw [h]; exact Finset.mem_insert_self x₀ _)) hnot_x₀b hbx₀
        omega
    -- Sum over `b ∈ S₀` (`|S₀| = 2`): gives `4 ≤ 2 * ∑ slack + nonEdgeCount D (U \ R₀) (U \ R₀) ≤ 2`!
    have hsum_b : 2 ≤ (∑ b ∈ S₀, slack D X.card b) + nonEdgeCount D {x₀} S₀ := by
      have h1 : S₀.card ≤ ∑ b ∈ S₀, (slack D X.card b + nonEdgeCount D {x₀} {b}) := by
        calc S₀.card = ∑ _b ∈ S₀, 1 := by simp [Finset.sum_const]
          _ ≤ ∑ b ∈ S₀, (slack D X.card b + nonEdgeCount D {x₀} {b}) := Finset.sum_le_sum hper_b
      rw [Finset.sum_add_distrib] at h1
      have h2 : ∑ b ∈ S₀, nonEdgeCount D {x₀} {b} = nonEdgeCount D {x₀} S₀ := by
        rw [nonEdgeCount_symm D {x₀} S₀]
        trans ∑ b ∈ S₀, nonEdgeCount D {b} {x₀}
        · exact Finset.sum_congr rfl fun b _ => nonEdgeCount_symm D {x₀} {b}
        · unfold nonEdgeCount; exact Finset.sum_congr rfl fun b _ => Finset.sum_singleton _ _
      omega
    have hsl_le : ∑ b ∈ S₀, slack D X.card b ≤ ∑ u ∈ (U \ R₀).erase x₀, slack D X.card u :=
      Finset.sum_le_sum_of_subset hS₀_sub_er
    have hne_le : 2 * nonEdgeCount D {x₀} S₀ ≤ nonEdgeCount D (U \ R₀) (U \ R₀) := by
      have hpart : U \ R₀ = {x₀} ∪ (U \ R₀).erase x₀ := (Finset.insert_erase hx₀_UR₀).symm
      have hdisj : Disjoint {x₀} ((U \ R₀).erase x₀) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x₀ _)
      have hp := nonEdgeCount_partition D hdisj; rw [← hpart] at hp
      have hl : nonEdgeCount D {x₀} S₀ ≤ nonEdgeCount D {x₀} ((U \ R₀).erase x₀) := by
        rw [nonEdgeCount_symm D {x₀} S₀, nonEdgeCount_symm D {x₀} ((U \ R₀).erase x₀)]
        unfold nonEdgeCount; exact Finset.sum_le_sum_of_subset hS₀_sub_er
      omega
    omega
  · -- Case 1: `∑ slack = 0` on `(U \ R₀).erase x₀` AND `nonEdgeCount = 0` on `U \ R₀`!
    have hsl0 : ∑ u ∈ (U \ R₀).erase x₀, slack D X.card u = 0 := by omega
    have hne0 : nonEdgeCount D (U \ R₀) (U \ R₀) = 0 := by omega
    have hdeg6_of_S₀ : ∀ b ∈ S₀, (outN D b).card = 6 := fun b hbS => by
      have hsb0 : slack D X.card b = 0 := by
        have := Finset.single_le_sum (f := slack D X.card) (fun _ _ => Nat.zero_le _) (hS₀_sub_er hbS); omega
      exact card_outN_eq_of_slack_zero (by have := hmin_v b; omega) (by rw [← h6]; omega)
    have hadj_x₀_of_S₀ : ∀ b ∈ S₀, D.Adj b x₀ := fun b hbS => by
      have hb_rest_mem := hS₀_sub_rest hbS
      have hbX : b ∈ X := (Finset.mem_sdiff.mp hb_rest_mem).1
      have hb_not_Q : b ∉ insert x₀ A₁ := (Finset.mem_sdiff.mp hb_rest_mem).2
      have hnot_x₀b : ¬ D.Adj x₀ b := fun h =>
        hb_not_Q (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨mem_outN.mpr h, hbX⟩))
      by_contra hbx₀
      have h1 : 1 ≤ nonEdgeCount D (U \ R₀) (U \ R₀) :=
        one_le_nonEdgeCount_of_mem hx₀_UR₀ (Finset.erase_subset _ _ (hS₀_sub_er hbS))
          (fun h => hb_not_Q (by rw [h]; exact Finset.mem_insert_self x₀ _)) hnot_x₀b hbx₀
      omega
    rcases (show A₁.card = 1 ∨ A₁.card = 2 by omega) with ha1 | ha2
    · -- `A₁.card = 1, R₀.card = 2, S₀.card = 2, arcCount D S₀ R₀ = 3`: some `b ∈ S₀` beats BOTH of `R₀`!
      have hSR3 : arcCount D S₀ R₀ = 3 := by rw [hR₀_card, ha1, hS₀2] at hpair_RS; omega
      have hb_ex : ∃ b ∈ S₀, 2 ≤ (outN D b ∩ R₀).card := by
        by_contra hno; push Not at hno
        have hle : arcCount D S₀ R₀ ≤ 2 := by
          calc arcCount D S₀ R₀ ≤ ∑ _b ∈ S₀, 1 := Finset.sum_le_sum fun b hb => by have := hno b hb; omega
            _ = S₀.card * 1 := by simp [Finset.sum_const]
            _ = 2 := by rw [hS₀2]
        omega
      obtain ⟨b, hbS, hbR2⟩ := hb_ex
      have hb_rest_mem := hS₀_sub_rest hbS
      have hsub : outN D b ∩ R₀ ⊆ outN D b ∩ (X \ insert x₀ A₁) :=
        Finset.inter_subset_inter_left hR₀_sub_rest
      exact z3_b_deg6_contradiction hD hCE_nat v hmin_v h6 hY5 hC3 hx₀X hYx₀
        (Finset.mem_sdiff.mp hb_rest_mem).1 (Finset.mem_sdiff.mp hb_rest_mem).2
        (hadj_x₀_of_S₀ b hbS) (hdeg6_of_S₀ b hbS)
        (by change 3 - A₁.card ≤ (outN D b ∩ (X \ insert x₀ A₁)).card; have := Finset.card_le_card hsub; omega)
    · -- `A₁.card = 2, S₀ = {b₁, b₂}`: `nonEdgeCount = 0` on `U \ R₀`, so WLOG `b₁ → b₂`!
      obtain ⟨u₁, u₂, hu₁₂, hS₀_eq⟩ := Finset.card_eq_two.mp hS₀2
      have hu₁S : u₁ ∈ S₀ := hS₀_eq ▸ Finset.mem_insert_self u₁ {u₂}
      have hu₂S : u₂ ∈ S₀ := hS₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
      have hadj_u : D.Adj u₁ u₂ ∨ D.Adj u₂ u₁ := by
        by_contra hno; push Not at hno
        have h1 : 1 ≤ nonEdgeCount D (U \ R₀) (U \ R₀) :=
          one_le_nonEdgeCount_of_mem (Finset.erase_subset _ _ (hS₀_sub_er hu₁S))
            (Finset.erase_subset _ _ (hS₀_sub_er hu₂S)) hu₁₂.symm hno.1 hno.2
        omega
      rcases hadj_u with h12 | h21
      · have hb_rest_mem := hS₀_sub_rest hu₁S
        have h1 : 1 ≤ (outN D u₁ ∩ (X \ insert x₀ A₁)).card :=
          Finset.card_pos.mpr ⟨u₂, Finset.mem_inter.mpr ⟨mem_outN.mpr h12, hS₀_sub_rest hu₂S⟩⟩
        exact z3_b_deg6_contradiction hD hCE_nat v hmin_v h6 hY5 hC3 hx₀X hYx₀
          (Finset.mem_sdiff.mp hb_rest_mem).1 (Finset.mem_sdiff.mp hb_rest_mem).2
          (hadj_x₀_of_S₀ u₁ hu₁S) (hdeg6_of_S₀ u₁ hu₁S)
          (by change 3 - A₁.card ≤ (outN D u₁ ∩ (X \ insert x₀ A₁)).card; omega)
      · have hb_rest_mem := hS₀_sub_rest hu₂S
        have h1 : 1 ≤ (outN D u₂ ∩ (X \ insert x₀ A₁)).card :=
          Finset.card_pos.mpr ⟨u₁, Finset.mem_inter.mpr ⟨mem_outN.mpr h21, hS₀_sub_rest hu₁S⟩⟩
        exact z3_b_deg6_contradiction hD hCE_nat v hmin_v h6 hY5 hC3 hx₀X hYx₀
          (Finset.mem_sdiff.mp hb_rest_mem).1 (Finset.mem_sdiff.mp hb_rest_mem).2
          (hadj_x₀_of_S₀ u₂ hu₂S) (hdeg6_of_S₀ u₂ hu₂S)
          (by change 3 - A₁.card ≤ (outN D u₂ ∩ (X \ insert x₀ A₁)).card; omega)

/-- General `(1, 5)` lemma for `δ = 6, |Y| = 5, |C| = 3`: no `u ∈ X` has `|N⁺(u) ∩ X| = 1`
and `Y ⊆ N⁺(u)` (immediate corollary of `delta6_z3_R0_nonempty`). -/
private lemma delta6_z3_deg15_false {D : Digraph V} (hD : IsOriented D)
    (hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC3 : (setOutN D (secondOutN D v) \ outN D v).card = 3)
    {u : V} (huX : u ∈ outN D v) (huX1 : (outN D u ∩ outN D v).card = 1)
    (hYu : secondOutN D v ⊆ outN D u) : False := by
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  obtain ⟨hdisjXY, _, hX_sub, _, _, _, _, _⟩ := exact_XY_equations hD v hmin_v
  have hu_split : (outN D u).card = (outN D u ∩ X).card + (outN D u ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub u huX)]
  have hu6 : (outN D u).card = 6 := by rw [hu_split, huX1, Finset.inter_eq_right.mpr hYu, hY5]
  have hCu : C ⊆ secondOutN D u := C_subset_secondOutN_of_Y_sub hD v hmin_v huX hYu
  have hsplit := secondOutN_card_split_UC hD v hmin_v huX
  change (secondOutN D u).card = (secondOutN D u ∩ (X ∪ Y)).card + (secondOutN D u ∩ C).card at hsplit
  have hCu3 : (secondOutN D u ∩ C).card = 3 := by rw [Finset.inter_eq_right.mpr hCu, hC3]
  have hsec_lt : (secondOutN D u).card < 6 := by have := hCE_nat u; omega
  exact delta6_z3_R0_nonempty hD hCE_nat v hmin_v h6 hY5 hC3 huX
    (by change (outN D u ∩ X).card ≤ 2; omega) hYu
    (by change (secondOutN D u ∩ (X ∪ Y)).card ≤ 2; omega)

/-- Subcase `(outN D a₁).card = 6` of `δ = 6, |Y| = 5, |C| = 3, A₁ = {a₁, a₂}` (`¬ D.Adj a₁ a₂`). -/
private lemma delta6_z3_a1_two_deg6 {D : Digraph V} (hD : IsOriented D)
    (hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC3 : (setOutN D (secondOutN D v) \ outN D v).card = 3)
    {x₀ a₁ a₂ : V} (hx₀X : x₀ ∈ outN D v) (hYx₀ : secondOutN D v ⊆ outN D x₀)
    (hA₁_eq : outN D x₀ ∩ outN D v = {a₁, a₂}) (ha₁₂_ne : a₁ ≠ a₂) (hnot_a₁a₂ : ¬ D.Adj a₁ a₂)
    (ha₁6 : (outN D a₁).card = 6) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set A₁ := outN D x₀ ∩ X
  set B_X := X \ insert x₀ A₁
  obtain ⟨hdisjXY, _, hX_sub, _, _, _, _, _⟩ := exact_XY_equations hD v hmin_v
  have ha₁_mem : a₁ ∈ A₁ := hA₁_eq ▸ Finset.mem_insert_self a₁ {a₂}
  have ha₂_mem : a₂ ∈ A₁ := hA₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
  have ha₁X : a₁ ∈ X := (Finset.mem_inter.mp ha₁_mem).2
  have ha₂X : a₂ ∈ X := (Finset.mem_inter.mp ha₂_mem).2
  have hx₀a₁ : D.Adj x₀ a₁ := mem_outN.mp (Finset.mem_inter.mp ha₁_mem).1
  have hx₀a₂ : D.Adj x₀ a₂ := mem_outN.mp (Finset.mem_inter.mp ha₂_mem).1
  have hx₀a₁_ne : x₀ ≠ a₁ := fun h => hD.1 x₀ (h ▸ hx₀a₁)
  have hx₀a₂_ne : x₀ ≠ a₂ := fun h => hD.1 x₀ (h ▸ hx₀a₂)
  have hx₀_split : (outN D x₀).card = A₁.card + (outN D x₀ ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub x₀ hx₀X)]
  have hA₁2 : A₁.card = 2 := by rw [hA₁_eq, Finset.card_pair ha₁₂_ne]
  have hx₀7 : (outN D x₀).card = 7 := by rw [hx₀_split, hA₁2, Finset.inter_eq_right.mpr hYx₀, hY5]
  have hsx₀ : slack D X.card x₀ = 1 := by unfold slack; omega
  have hBX3 : B_X.card = 3 := by
    have hsub : insert x₀ A₁ ⊆ X := Finset.insert_subset hx₀X Finset.inter_subset_right
    have hc : (insert x₀ A₁).card = 3 := by
      rw [Finset.card_insert_of_notMem (fun h => hD.1 x₀ (mem_outN.mp (Finset.mem_inter.mp h).1)), hA₁2]
    have h := Finset.card_sdiff_add_card_eq_card hsub
    change B_X.card + (insert x₀ A₁).card = X.card at h
    omega
  have ha₁_outX_sub : outN D a₁ ∩ X ⊆ B_X := fun z hz => by
    rw [Finset.mem_inter, mem_outN] at hz
    refine Finset.mem_sdiff.mpr ⟨hz.2, fun hm => ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | hzA
    · exact hD.2 z a₁ hx₀a₁ hz.1
    · rw [hA₁_eq] at hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
      rcases hzA with rfl | rfl
      · exact hD.1 z hz.1
      · exact hnot_a₁a₂ hz.1
  have ha₁_split : (outN D a₁).card = (outN D a₁ ∩ X).card + (outN D a₁ ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub a₁ ha₁X)]
  have ha₁X_le3 : (outN D a₁ ∩ X).card ≤ 3 := by have := Finset.card_le_card ha₁_outX_sub; omega
  have ha₁Y_le5 : (outN D a₁ ∩ Y).card ≤ 5 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D a₁) (s₂ := Y)); omega
  have ha₁Y_ge3 : 3 ≤ (outN D a₁ ∩ Y).card := by omega
  rcases (show (outN D a₁ ∩ X).card = 1 ∨ (outN D a₁ ∩ X).card = 2 ∨ (outN D a₁ ∩ X).card = 3 by omega) with
    ha₁X1 | ha₁X2 | ha₁X3
  · -- `(outN D a₁ ∩ X).card = 1`, `Y ⊆ outN D a₁`: killed by `delta6_z3_deg15_false`!
    have hYa₁ : Y ⊆ outN D a₁ := by
      have heq : outN D a₁ ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← heq]; exact Finset.inter_subset_left
    exact delta6_z3_deg15_false hD hCE_nat v hmin_v h6 hY5 hC3 ha₁X ha₁X1 hYa₁
  · -- `(outN D a₁ ∩ X).card = 2`, `(outN D a₁ ∩ Y).card = 4`:
    set Qa := insert a₁ (outN D a₁)
    set Sa := secondOutN D a₁ ∩ U
    set Ra := U \ (Qa ∪ Sa)
    obtain ⟨_, hRa2, hSa2, hRa_sub_X, hbudget⟩ :=
      delta6_z3_deg6_Rx hD hCE_nat v hmin_v h6 hY5 hC3 ha₁X ha₁6 (by change 2 ≤ (outN D a₁ ∩ Y).card; omega)
    change Ra.card = 2 at hRa2; change Sa.card = 2 at hSa2; change Ra ⊆ X at hRa_sub_X
    change 2 * (∑ w ∈ U \ Ra, slack D X.card w) + 2 * arcCount D Ra Sa + 2 * nonEdgeCount D Ra Sa +
      nonEdgeCount D (U \ Ra) (U \ Ra) ≤ 2 at hbudget
    obtain ⟨_, _, hdisj_QaSa, _, hno_QaRa, _, _⟩ := exact_Rx_identity hD v hmin_v ha₁X
    -- Unique `y' ∈ Y \ outN D a₁` is in `Sa` (since `Ra ⊆ X`).
    have hYs1 : (Y \ (outN D a₁ ∩ Y)).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := outN D a₁) (s₂ := Y)); omega
    obtain ⟨y', hy'_eq⟩ := Finset.card_eq_one.mp hYs1
    have hy'Y : y' ∈ Y := (Finset.mem_sdiff.mp (hy'_eq ▸ Finset.mem_singleton_self y')).1
    have hy'_not_a₁ : y' ∉ outN D a₁ := fun h =>
      (Finset.mem_sdiff.mp (hy'_eq ▸ Finset.mem_singleton_self y')).2 (Finset.mem_inter.mpr ⟨h, hy'Y⟩)
    have hy'_not_Qa : y' ∉ Qa := by
      intro hm; rcases Finset.mem_insert.mp hm with rfl | h2
      · exact Finset.disjoint_left.mp hdisjXY ha₁X hy'Y
      · exact hy'_not_a₁ h2
    have hy'_not_Ra : y' ∉ Ra := fun h => Finset.disjoint_left.mp hdisjXY (hRa_sub_X h) hy'Y
    have hy'_Sa : y' ∈ Sa := by
      have h1 : y' ∈ Qa ∪ Sa := by
        by_contra hnot; exact hy'_not_Ra (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hy'Y, hnot⟩)
      rcases Finset.mem_union.mp h1 with hQ | hS
      · exact absurd hQ hy'_not_Qa
      · exact hS
    -- Unique `b₃ ∈ B_X \ (outN D a₁ ∩ X)`.
    have hBs1 : (B_X \ (outN D a₁ ∩ X)).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card ha₁_outX_sub; omega
    obtain ⟨b₃, hb₃_eq⟩ := Finset.card_eq_one.mp hBs1
    have hb₃_BX : b₃ ∈ B_X := (Finset.mem_sdiff.mp (hb₃_eq ▸ Finset.mem_singleton_self b₃)).1
    have hb₃X : b₃ ∈ X := (Finset.mem_sdiff.mp hb₃_BX).1
    have hb₃_not_Q₀ : b₃ ∉ insert x₀ A₁ := (Finset.mem_sdiff.mp hb₃_BX).2
    have hb₃_not_a₁ : b₃ ∉ outN D a₁ := fun h =>
      (Finset.mem_sdiff.mp (hb₃_eq ▸ Finset.mem_singleton_self b₃)).2 (Finset.mem_inter.mpr ⟨h, hb₃X⟩)
    -- `Ra ⊆ {x₀, a₂, b₃}` and `Sa ⊆ {x₀, a₂, b₃, y'}` (everything else in `X` is in `Qa`!).
    have hx₀_not_Qa : x₀ ∉ Qa := by
      intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hx₀a₁_ne h1
      · exact hD.2 x₀ a₁ hx₀a₁ (mem_outN.mp h2)
    have hnot_Qa_X : ∀ z ∈ X, z ∉ Qa → z = x₀ ∨ z = a₂ ∨ z = b₃ := by
      intro z hzX hz_notQ
      by_cases hz_in : z ∈ insert x₀ A₁
      · rcases Finset.mem_insert.mp hz_in with rfl | hzA
        · exact Or.inl rfl
        · rw [hA₁_eq] at hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
          rcases hzA with rfl | rfl
          · exact absurd (Finset.mem_insert_self z _) hz_notQ
          · exact Or.inr (Or.inl rfl)
      · right; right
        have hzB : z ∈ B_X := Finset.mem_sdiff.mpr ⟨hzX, hz_in⟩
        have hz_not_inter : z ∉ outN D a₁ ∩ X := fun h => hz_notQ (Finset.mem_insert_of_mem (Finset.mem_inter.mp h).1)
        exact Finset.mem_singleton.mp (hb₃_eq ▸ Finset.mem_sdiff.mpr ⟨hzB, hz_not_inter⟩)
    by_cases hx₀R : x₀ ∈ Ra
    · -- `x₀ ∈ Ra`: `x₀ → y'` uses the ENTIRE budget `2`!
      have harc1 : 1 ≤ arcCount D Ra Sa := one_le_arcCount_of_mem hx₀R hy'_Sa (mem_outN.mp (hYx₀ hy'Y))
      have hsl0 : ∑ w ∈ U \ Ra, slack D X.card w = 0 := by omega
      have harc_eq1 : arcCount D Ra Sa = 1 := by omega
      have hne_RS0 : nonEdgeCount D Ra Sa = 0 := by omega
      have hne_URa0 : nonEdgeCount D (U \ Ra) (U \ Ra) = 0 := by omega
      -- Extract `s₂ ∈ Sa.erase y'`: `¬ D.Adj x₀ s₂` (else `2 ≤ arcCount D Ra Sa`) ⇒ `D.Adj s₂ x₀`!
      have hSa_er1 : (Sa.erase y').card = 1 := by rw [Finset.card_erase_of_mem hy'_Sa, hSa2]
      obtain ⟨s₂, hs₂_eq⟩ := Finset.card_eq_one.mp hSa_er1
      have hs₂_mem : s₂ ∈ Sa.erase y' := hs₂_eq ▸ Finset.mem_singleton_self s₂
      have hs₂_ne_y' : s₂ ≠ y' := (Finset.mem_erase.mp hs₂_mem).1
      have hs₂_Sa : s₂ ∈ Sa := (Finset.mem_erase.mp hs₂_mem).2
      have hnot_x₀s₂ : ¬ D.Adj x₀ s₂ := fun h => by
        have hsub : ({y', s₂} : Finset V) ⊆ outN D x₀ ∩ Sa :=
          Finset.insert_subset (Finset.mem_inter.mpr ⟨hYx₀ hy'Y, hy'_Sa⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_outN.mpr h, hs₂_Sa⟩))
        have hc2 : 2 ≤ (outN D x₀ ∩ Sa).card := by
          have := Finset.card_le_card hsub; rw [Finset.card_pair hs₂_ne_y'.symm] at this; exact this
        have hle : (outN D x₀ ∩ Sa).card ≤ arcCount D Ra Sa :=
          Finset.single_le_sum (f := fun z => (outN D z ∩ Sa).card) (fun _ _ => Nat.zero_le _) hx₀R
        omega
      have hs₂_ne_x₀ : s₂ ≠ x₀ := fun h => (Finset.mem_sdiff.mp hx₀R).2 (Finset.mem_union_right _ (h ▸ hs₂_Sa))
      have hs₂_x₀ : D.Adj s₂ x₀ := adj_of_nonEdgeCount_zero hne_RS0 hx₀R hs₂_Sa hs₂_ne_x₀ hnot_x₀s₂
      -- `s₂ ≠ a₂` (since `x₀ → a₂`), and `s₂ ∉ Y` (since `Y ⊆ outN D x₀`), so `s₂ = b₃` and `Ra = {x₀, a₂}`!
      have hs₂X : s₂ ∈ X := by
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hs₂_Sa).2 with hX | hY
        · exact hX
        · exact absurd (mem_outN.mp (hYx₀ hY)) hnot_x₀s₂
      have hs₂_b₃ : s₂ = b₃ := by
        rcases hnot_Qa_X s₂ hs₂X (fun hQ => Finset.disjoint_left.mp hdisj_QaSa hQ hs₂_Sa) with h1 | h2 | h3
        · exact absurd h1 hs₂_ne_x₀
        · exact absurd (h2 ▸ hx₀a₂) hnot_x₀s₂
        · exact h3
      have hb₃_not_Ra : b₃ ∉ Ra := fun hR =>
        (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_right _ (hs₂_b₃ ▸ hs₂_Sa))
      have ha₂_Ra : a₂ ∈ Ra := by
        have hRa_er1 : (Ra.erase x₀).card = 1 := by rw [Finset.card_erase_of_mem hx₀R, hRa2]
        obtain ⟨r₂, hr₂_eq⟩ := Finset.card_eq_one.mp hRa_er1
        have hr₂_mem : r₂ ∈ Ra.erase x₀ := hr₂_eq ▸ Finset.mem_singleton_self r₂
        have hr₂_ne : r₂ ≠ x₀ := (Finset.mem_erase.mp hr₂_mem).1
        have hr₂_Ra : r₂ ∈ Ra := (Finset.mem_erase.mp hr₂_mem).2
        rcases hnot_Qa_X r₂ (hRa_sub_X hr₂_Ra) (fun hQ => (Finset.mem_sdiff.mp hr₂_Ra).2 (Finset.mem_union_left _ hQ)) with
          h1 | h2 | h3
        · exact absurd h1 hr₂_ne
        · exact h2 ▸ hr₂_Ra
        · exact absurd (h3 ▸ hr₂_Ra) hb₃_not_Ra
      -- Extract `outN D a₁ ∩ X = {b₁, b₂}` with `D.Adj b₁ b₂` (since `nonEdgeCount = 0` on `U \ Ra`)!
      obtain ⟨u₁, u₂, hu₁₂, hB12_eq⟩ := Finset.card_eq_two.mp ha₁X2
      have hu₁_mem : u₁ ∈ outN D a₁ ∩ X := hB12_eq ▸ Finset.mem_insert_self u₁ {u₂}
      have hu₂_mem : u₂ ∈ outN D a₁ ∩ X := hB12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
      have hu₁_URa : u₁ ∈ U \ Ra := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hu₁_mem).2,
        fun hR => (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_inter.mp hu₁_mem).1))⟩
      have hu₂_URa : u₂ ∈ U \ Ra := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hu₂_mem).2,
        fun hR => (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_inter.mp hu₂_mem).1))⟩
      have hadj_u : D.Adj u₁ u₂ ∨ D.Adj u₂ u₁ := by
        by_contra hno; push Not at hno
        have := one_le_nonEdgeCount_of_mem hu₁_URa hu₂_URa hu₁₂.symm hno.1 hno.2; omega
      have hkill_lo : ∀ b_hi b_lo, b_hi ∈ outN D a₁ ∩ X → b_lo ∈ outN D a₁ ∩ X →
          outN D a₁ ∩ X = {b_hi, b_lo} → D.Adj b_hi b_lo → False := by
        intro b_hi b_lo _ hlo_mem hpair hAdj
        have hloX : b_lo ∈ X := (Finset.mem_inter.mp hlo_mem).2
        have hlo_URa : b_lo ∈ U \ Ra := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hloX,
          fun hR => (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_inter.mp hlo_mem).1))⟩
        have hlo_sl0 : slack D X.card b_lo = 0 := by
          have := Finset.single_le_sum (f := slack D X.card) (fun _ _ => Nat.zero_le _) hlo_URa; omega
        have hlo6 : (outN D b_lo).card = 6 :=
          card_outN_eq_of_slack_zero (by have := hmin_v b_lo; omega) (by rw [← h6]; omega)
        have hlo_sub : outN D b_lo ∩ X ⊆ {b₃} := fun z hz => by
          rw [Finset.mem_inter, mem_outN] at hz
          rw [Finset.mem_singleton]
          by_cases hzQ : z ∈ Qa
          · rcases Finset.mem_insert.mp hzQ with rfl | hza₁
            · exact absurd hz.1 (hD.2 z b_lo (mem_outN.mp (Finset.mem_inter.mp hlo_mem).1))
            · have hz_pair : z ∈ outN D a₁ ∩ X := Finset.mem_inter.mpr ⟨hza₁, hz.2⟩
              rw [hpair] at hz_pair; simp only [Finset.mem_insert, Finset.mem_singleton] at hz_pair
              rcases hz_pair with rfl | rfl
              · exact absurd hz.1 (hD.2 z b_lo hAdj)
              · exact absurd hz.1 (hD.1 z)
          · rcases hnot_Qa_X z hz.2 hzQ with rfl | rfl | h3
            · exact absurd hz.1 (hno_QaRa z hx₀R b_lo (Finset.mem_insert_of_mem (Finset.mem_inter.mp hlo_mem).1))
            · exact absurd hz.1 (hno_QaRa z ha₂_Ra b_lo (Finset.mem_insert_of_mem (Finset.mem_inter.mp hlo_mem).1))
            · exact h3
        have hlo_split : (outN D b_lo).card = (outN D b_lo ∩ X).card + (outN D b_lo ∩ Y).card := by
          rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
            ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub b_lo hloX)]
        have hloX_le1 : (outN D b_lo ∩ X).card ≤ 1 := by
          have := Finset.card_le_card hlo_sub; rw [Finset.card_singleton] at this; exact this
        have hloY_le5 : (outN D b_lo ∩ Y).card ≤ 5 := by
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D b_lo) (s₂ := Y)); omega
        have hloX1 : (outN D b_lo ∩ X).card = 1 := by omega
        have hYlo : Y ⊆ outN D b_lo := by
          have heq : outN D b_lo ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          rw [← heq]; exact Finset.inter_subset_left
        exact delta6_z3_deg15_false hD hCE_nat v hmin_v h6 hY5 hC3 hloX hloX1 hYlo
      rcases hadj_u with h12 | h21
      · exact hkill_lo u₁ u₂ hu₁_mem hu₂_mem hB12_eq h12
      · exact hkill_lo u₂ u₁ hu₂_mem hu₁_mem (by rw [hB12_eq, Finset.pair_comm]) h21
    · -- `x₀ ∉ Ra`: `x₀ ∈ Sa` and `slack x₀ = 1` uses full budget `2` ⇒ `Ra = {a₂, b₃}` and `x₀ → b₃`, contradiction!
      have hx₀_URa : x₀ ∈ U \ Ra := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx₀X, hx₀R⟩
      have hx₀_Sa : x₀ ∈ Sa := by
        have h1 : x₀ ∈ Qa ∪ Sa := by
          by_contra hnot; exact hx₀R (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx₀X, hnot⟩)
        rcases Finset.mem_union.mp h1 with hQ | hS
        · exact absurd hQ hx₀_not_Qa
        · exact hS
      have h1_le : 1 ≤ ∑ w ∈ U \ Ra, slack D X.card w := by
        have := Finset.single_le_sum (f := slack D X.card) (fun _ _ => Nat.zero_le _) hx₀_URa; omega
      have harc0 : arcCount D Ra Sa = 0 := by omega
      have hne0 : nonEdgeCount D Ra Sa = 0 := by omega
      have hb₃_Ra : b₃ ∈ Ra := by
        by_contra hb₃_not
        have hsub : Ra ⊆ {a₂} := fun z hz => by
          rw [Finset.mem_singleton]
          rcases hnot_Qa_X z (hRa_sub_X hz) (fun hQ => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ hQ)) with
            h1 | h2 | h3
          · exact absurd (h1 ▸ hz) hx₀R
          · exact h2
          · exact absurd (h3 ▸ hz) hb₃_not
        have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
      have hx₀b₃ : D.Adj x₀ b₃ :=
        adj_of_nonEdgeCount_zero hne0 hb₃_Ra hx₀_Sa
          (fun h => hb₃_not_Q₀ (h ▸ Finset.mem_insert_self x₀ _))
          (fun h => by have := one_le_arcCount_of_mem hb₃_Ra hx₀_Sa h; omega)
      exact hb₃_not_Q₀ (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨mem_outN.mpr hx₀b₃, hb₃X⟩))
  · -- `(outN D a₁ ∩ X).card = 3` (`outN D a₁ ∩ X = B_X`, `(outN D a₁ ∩ Y).card = 3`):
    -- `Ra = {x₀, a₂}` and `Sa = Y \ outN D a₁` (size 2), so `x₀ → Sa` gives `2 ≤ arcCount D Ra Sa`!
    set Qa := insert a₁ (outN D a₁)
    set Sa := secondOutN D a₁ ∩ U
    set Ra := U \ (Qa ∪ Sa)
    obtain ⟨_, hRa2, hSa2, hRa_sub_X, hbudget⟩ :=
      delta6_z3_deg6_Rx hD hCE_nat v hmin_v h6 hY5 hC3 ha₁X ha₁6 (by change 2 ≤ (outN D a₁ ∩ Y).card; omega)
    change Ra.card = 2 at hRa2; change Sa.card = 2 at hSa2; change Ra ⊆ X at hRa_sub_X
    change 2 * (∑ w ∈ U \ Ra, slack D X.card w) + 2 * arcCount D Ra Sa + 2 * nonEdgeCount D Ra Sa +
      nonEdgeCount D (U \ Ra) (U \ Ra) ≤ 2 at hbudget
    have ha₁_eq_BX : outN D a₁ ∩ X = B_X := Finset.eq_of_subset_of_card_le ha₁_outX_sub (by omega)
    have hX_sdiff_Qa : X \ Qa ⊆ {x₀, a₂} := fun z hz => by
      rw [Finset.mem_sdiff] at hz
      by_cases hz_in : z ∈ insert x₀ A₁
      · rcases Finset.mem_insert.mp hz_in with rfl | hzA
        · exact Finset.mem_insert_self z _
        · rw [hA₁_eq] at hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
          rcases hzA with rfl | rfl
          · exact absurd (Finset.mem_insert_self z _) hz.2
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
      · exfalso
        have hzB : z ∈ outN D a₁ ∩ X := ha₁_eq_BX.symm ▸ Finset.mem_sdiff.mpr ⟨hz.1, hz_in⟩
        exact hz.2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hzB).1)
    have hRa_sub2 : Ra ⊆ {x₀, a₂} := fun z hz =>
      hX_sdiff_Qa (Finset.mem_sdiff.mpr ⟨hRa_sub_X hz, fun hQ => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ hQ)⟩)
    have hRa_eq : Ra = {x₀, a₂} :=
      Finset.eq_of_subset_of_card_le hRa_sub2 (by rw [Finset.card_pair hx₀a₂_ne, hRa2])
    have hx₀_Ra : x₀ ∈ Ra := hRa_eq ▸ Finset.mem_insert_self x₀ {a₂}
    have hSa_sub_Y : Sa ⊆ Y := fun z hz => by
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hz).2 with hzX | hzY
      · exfalso
        have hz_notQ : z ∉ Qa := by
          obtain ⟨_, _, hdisj_QaSa, _, _, _, _⟩ := exact_Rx_identity hD v hmin_v ha₁X
          exact fun hQ => Finset.disjoint_left.mp hdisj_QaSa hQ hz
        have hzR : z ∈ Ra := hRa_eq ▸ hX_sdiff_Qa (Finset.mem_sdiff.mpr ⟨hzX, hz_notQ⟩)
        exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_right _ hz)
      · exact hzY
    have hSa_sub_x₀ : Sa ⊆ outN D x₀ ∩ Sa := fun z hz => Finset.mem_inter.mpr ⟨hYx₀ (hSa_sub_Y hz), hz⟩
    have harc_ge2 : 2 ≤ arcCount D Ra Sa := by
      have h1 : Sa.card ≤ (outN D x₀ ∩ Sa).card := Finset.card_le_card hSa_sub_x₀
      have h2 : (outN D x₀ ∩ Sa).card ≤ arcCount D Ra Sa :=
        Finset.single_le_sum (f := fun z => (outN D z ∩ Sa).card) (fun _ _ => Nat.zero_le _) hx₀_Ra
      omega
    omega

/-- Subcase `7 ≤ (outN D a₁).card` of `δ = 6, |Y| = 5, |C| = 3, A₁ = {a₁, a₂}` (`¬ D.Adj a₁ a₂`). -/
private lemma delta6_z3_a1_two_deg78 {D : Digraph V} (hD : IsOriented D)
    (hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC3 : (setOutN D (secondOutN D v) \ outN D v).card = 3)
    {x₀ a₁ a₂ : V} (hx₀X : x₀ ∈ outN D v) (hYx₀ : secondOutN D v ⊆ outN D x₀)
    (hA₁_eq : outN D x₀ ∩ outN D v = {a₁, a₂}) (ha₁₂_ne : a₁ ≠ a₂) (hnot_a₁a₂ : ¬ D.Adj a₁ a₂)
    (ha₁_ge7 : 7 ≤ (outN D a₁).card) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set A₁ := outN D x₀ ∩ X
  set B_X := X \ insert x₀ A₁
  set K₂ := 2 * (∑ w ∈ U, slack D X.card w) + nonEdgeCount D U U
  obtain ⟨hdisjXY, _, hX_sub, _, _, heYC, _, _⟩ := exact_XY_equations hD v hmin_v
  have heYC' : 2 * arcCount D Y C + Y.card * Y.card = X.card * X.card + X.card + Y.card + K₂ := heYC
  rw [h6, hY5] at heYC'
  have heYC_le15 : arcCount D Y C ≤ 15 := by
    have := arcCount_le_mul D Y C; rw [hY5, hC3] at this; exact this
  have hK₂_le8 : K₂ ≤ 8 := by omega
  have ha₁_mem : a₁ ∈ A₁ := hA₁_eq ▸ Finset.mem_insert_self a₁ {a₂}
  have ha₂_mem : a₂ ∈ A₁ := hA₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
  have ha₁X : a₁ ∈ X := (Finset.mem_inter.mp ha₁_mem).2
  have ha₂X : a₂ ∈ X := (Finset.mem_inter.mp ha₂_mem).2
  have hx₀a₁ : D.Adj x₀ a₁ := mem_outN.mp (Finset.mem_inter.mp ha₁_mem).1
  have hx₀a₂ : D.Adj x₀ a₂ := mem_outN.mp (Finset.mem_inter.mp ha₂_mem).1
  have hx₀a₁_ne : x₀ ≠ a₁ := fun h => hD.1 x₀ (h ▸ hx₀a₁)
  have hx₀_split : (outN D x₀).card = A₁.card + (outN D x₀ ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub x₀ hx₀X)]
  have hA₁2 : A₁.card = 2 := by rw [hA₁_eq, Finset.card_pair ha₁₂_ne]
  have hx₀7 : (outN D x₀).card = 7 := by rw [hx₀_split, hA₁2, Finset.inter_eq_right.mpr hYx₀, hY5]
  have hsx₀ : slack D X.card x₀ = 1 := by unfold slack; omega
  have hsa₁_ge1 : 1 ≤ slack D X.card a₁ := by unfold slack; omega
  have hBX3 : B_X.card = 3 := by
    have hsub : insert x₀ A₁ ⊆ X := Finset.insert_subset hx₀X Finset.inter_subset_right
    have hc : (insert x₀ A₁).card = 3 := by
      rw [Finset.card_insert_of_notMem (fun h => hD.1 x₀ (mem_outN.mp (Finset.mem_inter.mp h).1)), hA₁2]
    have h := Finset.card_sdiff_add_card_eq_card hsub
    change B_X.card + (insert x₀ A₁).card = X.card at h
    omega
  -- Since `slack x₀ + slack a₁ ≥ 2` and `∑_{u ∈ U} slack u ≤ 4`, some `b ∈ B_X` has `slack b = 0`!
  have hb_ex : ∃ b ∈ B_X, slack D X.card b = 0 := by
    by_contra hno; push Not at hno
    have hBX_ge3 : 3 ≤ ∑ b ∈ B_X, slack D X.card b := by
      calc 3 = B_X.card * 1 := by rw [hBX3, Nat.mul_one]
        _ = ∑ _b ∈ B_X, 1 := by simp [Finset.sum_const]
        _ ≤ ∑ b ∈ B_X, slack D X.card b := Finset.sum_le_sum fun b hb => by have := hno b hb; omega
    have hdisj : Disjoint ({x₀, a₁} : Finset V) B_X := by
      rw [Finset.disjoint_left]; intro z hz1 hzB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with rfl | rfl
      · exact (Finset.mem_sdiff.mp hzB).2 (Finset.mem_insert_self z _)
      · exact (Finset.mem_sdiff.mp hzB).2 (Finset.mem_insert_of_mem ha₁_mem)
    have hsub : ({x₀, a₁} : Finset V) ∪ B_X ⊆ U := Finset.union_subset
      (Finset.insert_subset (Finset.mem_union_left _ hx₀X) (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ ha₁X)))
      (Finset.Subset.trans Finset.sdiff_subset Finset.subset_union_left)
    have hsum := Finset.sum_le_sum_of_subset (f := slack D X.card) hsub
    rw [Finset.sum_union hdisj, Finset.sum_pair hx₀a₁_ne] at hsum
    omega
  obtain ⟨b, hb_BX, hsb0⟩ := hb_ex
  have hbX : b ∈ X := (Finset.mem_sdiff.mp hb_BX).1
  have hb_not_Q₀ : b ∉ insert x₀ A₁ := (Finset.mem_sdiff.mp hb_BX).2
  have hb6 : (outN D b).card = 6 := card_outN_eq_of_slack_zero (by have := hmin_v b; omega) (by rw [← h6]; omega)
  have hb_split : (outN D b).card = (outN D b ∩ X).card + (outN D b ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub b hbX)]
  have hbX_le5 : (outN D b ∩ X).card ≤ 5 := by
    have hsub : outN D b ∩ X ⊆ X.erase b := fun z hz =>
      Finset.mem_erase.mpr ⟨by rintro rfl; exact hD.1 z (mem_outN.mp (Finset.mem_inter.mp hz).1),
        (Finset.mem_inter.mp hz).2⟩
    have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hbX, h6] at this; exact this
  have hbY_le5 : (outN D b ∩ Y).card ≤ 5 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D b) (s₂ := Y)); omega
  -- `(outN D b ∩ Y).card ≠ 5` (by `delta6_z3_deg15_false`) and `≥ 2` (by `z3_b_deg6_contradiction`)!
  have hbY_le4 : (outN D b ∩ Y).card ≤ 4 := by
    by_contra hgt
    have hbY5 : (outN D b ∩ Y).card = 5 := by omega
    have hYb : Y ⊆ outN D b := by
      have heq : outN D b ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← heq]; exact Finset.inter_subset_left
    exact delta6_z3_deg15_false hD hCE_nat v hmin_v h6 hY5 hC3 hbX (by change (outN D b ∩ X).card = 1; omega) hYb
  have hbY_ge2 : 2 ≤ (outN D b ∩ Y).card := by
    by_contra hlt
    have hbX5 : (outN D b ∩ X).card = 5 := by omega
    have hsub : outN D b ∩ X ⊆ X.erase b := fun z hz =>
      Finset.mem_erase.mpr ⟨by rintro rfl; exact hD.1 z (mem_outN.mp (Finset.mem_inter.mp hz).1),
        (Finset.mem_inter.mp hz).2⟩
    have heq : outN D b ∩ X = X.erase b :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hbX, h6, hbX5])
    have hbx₀ : D.Adj b x₀ := by
      have : x₀ ∈ outN D b ∩ X := heq ▸ Finset.mem_erase.mpr ⟨fun h => hb_not_Q₀ (h ▸ Finset.mem_insert_self x₀ _), hx₀X⟩
      exact mem_outN.mp (Finset.mem_inter.mp this).1
    have hBX_er_pos : 0 < (B_X.erase b).card := by rw [Finset.card_erase_of_mem hb_BX, hBX3]; omega
    obtain ⟨b', hb'⟩ := Finset.card_pos.mp hBX_er_pos
    have hb'_ne : b' ≠ b := (Finset.mem_erase.mp hb').1
    have hb'_BX : b' ∈ B_X := (Finset.mem_erase.mp hb').2
    have hb'_in : b' ∈ outN D b ∩ B_X :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨hb'_ne, (Finset.mem_sdiff.mp hb'_BX).1⟩)).1, hb'_BX⟩
    have hrest : 1 ≤ (outN D b ∩ B_X).card := Finset.card_pos.mpr ⟨b', hb'_in⟩
    exact z3_b_deg6_contradiction hD hCE_nat v hmin_v h6 hY5 hC3 hx₀X hYx₀ hbX hb_not_Q₀ hbx₀ hb6
      (by change 3 - A₁.card ≤ (outN D b ∩ B_X).card; omega)
  -- Apply `delta6_z3_deg6_Rx` to `b`!
  set Qb := insert b (outN D b)
  set Sb := secondOutN D b ∩ U
  set Rb := U \ (Qb ∪ Sb)
  obtain ⟨_, hRb2, hSb2, hRb_sub_X, hbudget⟩ :=
    delta6_z3_deg6_Rx hD hCE_nat v hmin_v h6 hY5 hC3 hbX hb6 hbY_ge2
  change Rb.card = 2 at hRb2; change Sb.card = 2 at hSb2; change Rb ⊆ X at hRb_sub_X
  change 2 * (∑ w ∈ U \ Rb, slack D X.card w) + 2 * arcCount D Rb Sb + 2 * nonEdgeCount D Rb Sb +
    nonEdgeCount D (U \ Rb) (U \ Rb) ≤ 2 at hbudget
  -- Pick `y' ∈ Y \ outN D b`, which lies in `Sb` (since `Rb ⊆ X`).
  have hY_sdiff_pos : 0 < (Y \ (outN D b ∩ Y)).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := outN D b) (s₂ := Y)); omega
  obtain ⟨y', hy'_sdiff⟩ := Finset.card_pos.mp hY_sdiff_pos
  have hy'Y : y' ∈ Y := (Finset.mem_sdiff.mp hy'_sdiff).1
  have hy'_not_b : y' ∉ outN D b := fun h => (Finset.mem_sdiff.mp hy'_sdiff).2 (Finset.mem_inter.mpr ⟨h, hy'Y⟩)
  have hy'_not_Qb : y' ∉ Qb := by
    intro hm; rcases Finset.mem_insert.mp hm with rfl | h2
    · exact Finset.disjoint_left.mp hdisjXY hbX hy'Y
    · exact hy'_not_b h2
  have hy'_not_Rb : y' ∉ Rb := fun h => Finset.disjoint_left.mp hdisjXY (hRb_sub_X h) hy'Y
  have hy'_Sb : y' ∈ Sb := by
    have h1 : y' ∈ Qb ∪ Sb := by
      by_contra hnot; exact hy'_not_Rb (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hy'Y, hnot⟩)
    rcases Finset.mem_union.mp h1 with hQ | hS
    · exact absurd hQ hy'_not_Qb
    · exact hS
  by_cases hx₀R : x₀ ∈ Rb
  · -- `x₀ ∈ Rb`: `x₀ → y'` uses full budget `2` ⇒ `Rb = {x₀, a₁}`, `a₁` beats all `B_X`, `x₀` beats `a₂, Y`!
    have harc1 : 1 ≤ arcCount D Rb Sb := one_le_arcCount_of_mem hx₀R hy'_Sb (mem_outN.mp (hYx₀ hy'Y))
    have hsl0 : ∑ w ∈ U \ Rb, slack D X.card w = 0 := by omega
    have harc_eq1 : arcCount D Rb Sb = 1 := by omega
    have ha₁_Rb : a₁ ∈ Rb := by
      by_contra hnot
      have h1 : 1 ≤ ∑ w ∈ U \ Rb, slack D X.card w := by
        have ha₁_URb : a₁ ∈ U \ Rb := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left Y ha₁X, hnot⟩
        have := Finset.single_le_sum (f := slack D X.card) (fun _ _ => Nat.zero_le _) ha₁_URb
        omega
      omega
    have hnot_a₁y' : ¬ D.Adj a₁ y' := fun h => by
      have h1 : 1 ≤ (outN D x₀ ∩ Sb).card :=
        Finset.card_pos.mpr ⟨y', Finset.mem_inter.mpr ⟨hYx₀ hy'Y, hy'_Sb⟩⟩
      have h2 : 1 ≤ (outN D a₁ ∩ Sb).card :=
        Finset.card_pos.mpr ⟨y', Finset.mem_inter.mpr ⟨mem_outN.mpr h, hy'_Sb⟩⟩
      have hsub : ({x₀, a₁} : Finset V) ⊆ Rb := Finset.insert_subset hx₀R (Finset.singleton_subset_iff.mpr ha₁_Rb)
      have hsum := Finset.sum_le_sum_of_subset (f := fun z => (outN D z ∩ Sb).card) hsub
      rw [Finset.sum_pair hx₀a₁_ne] at hsum
      change _ ≤ arcCount D Rb Sb at hsum
      omega
    have ha₁_outX_sub : outN D a₁ ∩ X ⊆ B_X := fun z hz => by
      rw [Finset.mem_inter, mem_outN] at hz
      refine Finset.mem_sdiff.mpr ⟨hz.2, fun hm => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hzA
      · exact hD.2 z a₁ hx₀a₁ hz.1
      · rw [hA₁_eq] at hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
        rcases hzA with rfl | rfl
        · exact hD.1 z hz.1
        · exact hnot_a₁a₂ hz.1
    have ha₁_split : (outN D a₁).card = (outN D a₁ ∩ X).card + (outN D a₁ ∩ Y).card := by
      rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub a₁ ha₁X)]
    have ha₁Y_le4 : (outN D a₁ ∩ Y).card ≤ 4 := by
      have hsub : outN D a₁ ∩ Y ⊆ Y.erase y' := fun z hz =>
        Finset.mem_erase.mpr ⟨by rintro rfl; exact hnot_a₁y' (mem_outN.mp (Finset.mem_inter.mp hz).1),
          (Finset.mem_inter.mp hz).2⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hy'Y, hY5] at this; exact this
    have ha₁_eq_BX : outN D a₁ ∩ X = B_X := Finset.eq_of_subset_of_card_le ha₁_outX_sub (by omega)
    -- Extract the second element `s₂ ∈ Sb.erase y'`: it MUST be beaten by `x₀` or `a₁`!
    have hSb_er1 : (Sb.erase y').card = 1 := by rw [Finset.card_erase_of_mem hy'_Sb, hSb2]
    obtain ⟨s₂, hs₂_eq⟩ := Finset.card_eq_one.mp hSb_er1
    have hs₂_mem : s₂ ∈ Sb.erase y' := hs₂_eq ▸ Finset.mem_singleton_self s₂
    have hs₂_ne_y' : s₂ ≠ y' := (Finset.mem_erase.mp hs₂_mem).1
    have hs₂_Sb : s₂ ∈ Sb := (Finset.mem_erase.mp hs₂_mem).2
    have hno_x₀_s₂ : ¬ D.Adj x₀ s₂ := fun h => by
      have hsub : ({y', s₂} : Finset V) ⊆ outN D x₀ ∩ Sb :=
        Finset.insert_subset (Finset.mem_inter.mpr ⟨hYx₀ hy'Y, hy'_Sb⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_outN.mpr h, hs₂_Sb⟩))
      have hc2 : 2 ≤ (outN D x₀ ∩ Sb).card := by
        have := Finset.card_le_card hsub; rw [Finset.card_pair hs₂_ne_y'.symm] at this; exact this
      have hle : (outN D x₀ ∩ Sb).card ≤ arcCount D Rb Sb :=
        Finset.single_le_sum (f := fun z => (outN D z ∩ Sb).card) (fun _ _ => Nat.zero_le _) hx₀R
      omega
    have hno_a₁_s₂ : ¬ D.Adj a₁ s₂ := fun h => by
      have h1 : 1 ≤ (outN D x₀ ∩ Sb).card :=
        Finset.card_pos.mpr ⟨y', Finset.mem_inter.mpr ⟨hYx₀ hy'Y, hy'_Sb⟩⟩
      have h2 : 1 ≤ (outN D a₁ ∩ Sb).card :=
        Finset.card_pos.mpr ⟨s₂, Finset.mem_inter.mpr ⟨mem_outN.mpr h, hs₂_Sb⟩⟩
      have hsub : ({x₀, a₁} : Finset V) ⊆ Rb := Finset.insert_subset hx₀R (Finset.singleton_subset_iff.mpr ha₁_Rb)
      have hsum := Finset.sum_le_sum_of_subset (f := fun z => (outN D z ∩ Sb).card) hsub
      rw [Finset.sum_pair hx₀a₁_ne] at hsum
      change _ ≤ arcCount D Rb Sb at hsum
      omega
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hs₂_Sb).2 with hs₂X | hs₂Y
    · by_cases hs₂_in : s₂ ∈ insert x₀ A₁
      · rcases Finset.mem_insert.mp hs₂_in with rfl | hs₂A
        · exact (Finset.mem_sdiff.mp hx₀R).2 (Finset.mem_union_right _ hs₂_Sb)
        · rw [hA₁_eq] at hs₂A; simp only [Finset.mem_insert, Finset.mem_singleton] at hs₂A
          rcases hs₂A with rfl | rfl
          · exact (Finset.mem_sdiff.mp ha₁_Rb).2 (Finset.mem_union_right _ hs₂_Sb)
          · exact hno_x₀_s₂ hx₀a₂
      · have hs₂_BX : s₂ ∈ outN D a₁ ∩ X := ha₁_eq_BX.symm ▸ Finset.mem_sdiff.mpr ⟨hs₂X, hs₂_in⟩
        exact hno_a₁_s₂ (mem_outN.mp (Finset.mem_inter.mp hs₂_BX).1)
    · exact hno_x₀_s₂ (mem_outN.mp (hYx₀ hs₂Y))
  · -- `x₀ ∉ Rb`: `slack x₀ = 1` uses full budget `2` ⇒ `Rb = {a₁, a₂}`, `B_X \ {b}` has size 2, contradiction!
    have hx₀_URb : x₀ ∈ U \ Rb := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx₀X, hx₀R⟩
    have hsum_er : ∑ w ∈ U \ Rb, slack D X.card w =
        slack D X.card x₀ + ∑ w ∈ (U \ Rb).erase x₀, slack D X.card w :=
      (Finset.add_sum_erase _ _ hx₀_URb).symm
    rw [hsum_er, hsx₀] at hbudget
    have hsl0 : ∑ w ∈ (U \ Rb).erase x₀, slack D X.card w = 0 := by omega
    have harc0 : arcCount D Rb Sb = 0 := by omega
    have hne_RS0 : nonEdgeCount D Rb Sb = 0 := by omega
    have hne_URb0 : nonEdgeCount D (U \ Rb) (U \ Rb) = 0 := by omega
    have ha₁_Rb : a₁ ∈ Rb := by
      by_contra hnot
      have h1 : 1 ≤ ∑ w ∈ (U \ Rb).erase x₀, slack D X.card w := by
        have ha₁_er : a₁ ∈ (U \ Rb).erase x₀ :=
          Finset.mem_erase.mpr ⟨hx₀a₁_ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left Y ha₁X, hnot⟩⟩
        have := Finset.single_le_sum (f := slack D X.card) (fun _ _ => Nat.zero_le _) ha₁_er
        omega
      omega
    have hx₀_not_Qb : x₀ ∉ Qb := by
      intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hb_not_Q₀ (by rw [← h1]; exact Finset.mem_insert_self x₀ _)
      · have hbx₀ : D.Adj b x₀ := mem_outN.mp h2
        by_cases hba₁ : D.Adj b a₁
        · exact (Finset.mem_sdiff.mp ha₁_Rb).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem (mem_outN.mpr hba₁)))
        · have ha₁_Sb : a₁ ∈ Sb := Finset.mem_inter.mpr ⟨mem_secondOutN.mpr
            ⟨fun h => hb_not_Q₀ (h ▸ Finset.mem_insert_of_mem ha₁_mem), hba₁, x₀, hbx₀, hx₀a₁⟩,
            Finset.mem_union_left _ ha₁X⟩
          exact (Finset.mem_sdiff.mp ha₁_Rb).2 (Finset.mem_union_right _ ha₁_Sb)
    have hx₀_Sb : x₀ ∈ Sb := by
      have h1 : x₀ ∈ Qb ∪ Sb := by
        by_contra hnot; exact hx₀R (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx₀X, hnot⟩)
      rcases Finset.mem_union.mp h1 with hQ | hS
      · exact absurd hQ hx₀_not_Qb
      · exact hS
    have hRb_sub_A₁ : Rb ⊆ A₁ := fun r hr => by
      have hne_rx₀ : x₀ ≠ r := fun h => hx₀R (h ▸ hr)
      have hx₀r : D.Adj x₀ r := adj_of_nonEdgeCount_zero hne_RS0 hr hx₀_Sb hne_rx₀
        (fun h => by have := one_le_arcCount_of_mem hr hx₀_Sb h; omega)
      exact Finset.mem_inter.mpr ⟨mem_outN.mpr hx₀r, hRb_sub_X hr⟩
    have hRb_eq_A₁ : Rb = A₁ := Finset.eq_of_subset_of_card_le hRb_sub_A₁ (by omega)
    -- `B_X.erase b` has size 2 (`{b₁, b₂}`), both in `(U \ Rb).erase x₀`, both deg 6, both beat `x₀`, one beats the other!
    have hBX_er2 : (B_X.erase b).card = 2 := by rw [Finset.card_erase_of_mem hb_BX, hBX3]
    obtain ⟨b₁, b₂, hb₁₂, hBX_er_eq⟩ := Finset.card_eq_two.mp hBX_er2
    have hb₁_mem : b₁ ∈ B_X.erase b := hBX_er_eq ▸ Finset.mem_insert_self b₁ {b₂}
    have hb₂_mem : b₂ ∈ B_X.erase b := hBX_er_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
    have hb_in_er : ∀ z ∈ B_X.erase b, z ∈ (U \ Rb).erase x₀ := fun z hz => by
      have hzBX : z ∈ B_X := (Finset.mem_erase.mp hz).2
      have hz_not : z ∉ insert x₀ A₁ := (Finset.mem_sdiff.mp hzBX).2
      exact Finset.mem_erase.mpr ⟨fun h => hz_not (by rw [h]; exact Finset.mem_insert_self x₀ _),
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hzBX).1,
          fun hR => hz_not (Finset.mem_insert_of_mem (hRb_eq_A₁ ▸ hR))⟩⟩
    have hdeg6_of_er : ∀ z ∈ B_X.erase b, (outN D z).card = 6 := fun z hz => by
      have hs0 : slack D X.card z = 0 := by
        have := Finset.single_le_sum (f := slack D X.card) (fun _ _ => Nat.zero_le _) (hb_in_er z hz); omega
      exact card_outN_eq_of_slack_zero (by have := hmin_v z; omega) (by rw [← h6]; omega)
    have hadj_x₀_of_er : ∀ z ∈ B_X.erase b, D.Adj z x₀ := fun z hz => by
      have hzBX : z ∈ B_X := (Finset.mem_erase.mp hz).2
      have hzX : z ∈ X := (Finset.mem_sdiff.mp hzBX).1
      have hz_not : z ∉ insert x₀ A₁ := (Finset.mem_sdiff.mp hzBX).2
      exact adj_of_nonEdgeCount_zero hne_URb0 hx₀_URb (Finset.erase_subset _ _ (hb_in_er z hz))
        (fun h => hz_not (by rw [h]; exact Finset.mem_insert_self x₀ _))
        (fun h => hz_not (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨mem_outN.mpr h, hzX⟩)))
    have hadj_b12 : D.Adj b₁ b₂ ∨ D.Adj b₂ b₁ := by
      by_contra hno; push Not at hno
      have := one_le_nonEdgeCount_of_mem (Finset.erase_subset _ _ (hb_in_er b₁ hb₁_mem))
        (Finset.erase_subset _ _ (hb_in_er b₂ hb₂_mem)) hb₁₂.symm hno.1 hno.2
      omega
    rcases hadj_b12 with h12 | h21
    · have hb₁_BX : b₁ ∈ B_X := (Finset.mem_erase.mp hb₁_mem).2
      have h1 : 1 ≤ (outN D b₁ ∩ B_X).card :=
        Finset.card_pos.mpr ⟨b₂, Finset.mem_inter.mpr ⟨mem_outN.mpr h12, (Finset.mem_erase.mp hb₂_mem).2⟩⟩
      exact z3_b_deg6_contradiction hD hCE_nat v hmin_v h6 hY5 hC3 hx₀X hYx₀
        (Finset.mem_sdiff.mp hb₁_BX).1 (Finset.mem_sdiff.mp hb₁_BX).2
        (hadj_x₀_of_er b₁ hb₁_mem) (hdeg6_of_er b₁ hb₁_mem)
        (by change 3 - A₁.card ≤ (outN D b₁ ∩ B_X).card; omega)
    · have hb₂_BX : b₂ ∈ B_X := (Finset.mem_erase.mp hb₂_mem).2
      have h1 : 1 ≤ (outN D b₂ ∩ B_X).card :=
        Finset.card_pos.mpr ⟨b₁, Finset.mem_inter.mpr ⟨mem_outN.mpr h21, (Finset.mem_erase.mp hb₁_mem).2⟩⟩
      exact z3_b_deg6_contradiction hD hCE_nat v hmin_v h6 hY5 hC3 hx₀X hYx₀
        (Finset.mem_sdiff.mp hb₂_BX).1 (Finset.mem_sdiff.mp hb₂_BX).2
        (hadj_x₀_of_er b₂ hb₂_mem) (hdeg6_of_er b₂ hb₂_mem)
        (by change 3 - A₁.card ≤ (outN D b₂ ∩ B_X).card; omega)

/-- Complete elimination of `δ = 6, |Y| = 5, |C| = 3` when `Y ⊆ N⁺(x₀)` and `|N⁺(x₀) ∩ X| ≤ 2`. -/
private lemma delta6_z3_false {D : Digraph V} (hD : IsOriented D)
    (hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) (hY5 : (secondOutN D v).card = 5)
    (hC3 : (setOutN D (secondOutN D v) \ outN D v).card = 3)
    {x₀ : V} (hx₀X : x₀ ∈ outN D v)
    (ha1_le2 : (outN D x₀ ∩ outN D v).card ≤ 2)
    (hYx₀ : secondOutN D v ⊆ outN D x₀) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  by_cases hS₀_le2 : (secondOutN D x₀ ∩ U).card ≤ 2
  · exact delta6_z3_R0_nonempty hD hCE_nat v hmin_v h6 hY5 hC3 hx₀X ha1_le2 hYx₀ hS₀_le2
  · obtain ⟨hdisjXY, _, hX_sub, _, _, _, _, _⟩ := exact_XY_equations hD v hmin_v
    have hx₀_split : (outN D x₀).card = (outN D x₀ ∩ X).card + (outN D x₀ ∩ Y).card := by
      rw [← Finset.card_union_of_disjoint (hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hX_sub x₀ hx₀X)]
    have hx₀Y5 : (outN D x₀ ∩ Y).card = 5 := by rw [Finset.inter_eq_right.mpr hYx₀, hY5]
    have hCx₀ : C ⊆ secondOutN D x₀ := C_subset_secondOutN_of_Y_sub hD v hmin_v hx₀X hYx₀
    have hsplit_x₀ := secondOutN_card_split_UC hD v hmin_v hx₀X
    change (secondOutN D x₀).card = (secondOutN D x₀ ∩ U).card + (secondOutN D x₀ ∩ C).card at hsplit_x₀
    have hCx₀3 : (secondOutN D x₀ ∩ C).card = 3 := by rw [Finset.inter_eq_right.mpr hCx₀, hC3]
    have hsec_lt := hCE_nat x₀
    have ha1_2 : (outN D x₀ ∩ X).card = 2 := by omega
    obtain ⟨a₁, a₂, ha₁₂_ne, hA₁_eq, hnot_a₁a₂⟩ := exists_pair_not_adj hD ha1_2
    have ha₁_ge6 : 6 ≤ (outN D a₁).card := by have := hmin_v a₁; omega
    by_cases ha₁6 : (outN D a₁).card = 6
    · exact delta6_z3_a1_two_deg6 hD hCE_nat v hmin_v h6 hY5 hC3 hx₀X hYx₀ hA₁_eq ha₁₂_ne hnot_a₁a₂ ha₁6
    · exact delta6_z3_a1_two_deg78 hD hCE_nat v hmin_v h6 hY5 hC3 hx₀X hYx₀ hA₁_eq ha₁₂_ne hnot_a₁a₂ (by omega)

/-- **Kaneko–Locke (2001), `δ = 6` case:** no minimum-edge `1`-counterexample has `δ = 6`. -/
private lemma min_outdeg_ne_six {D : Digraph V} (hD : IsOriented D)
    (hCE : IsMuCE D 1)
    (hmin : ∀ H : Digraph V, IsSubgraph H D → edgeCount H < edgeCount D → ¬ IsMuCE H 1)
    (v : V) (hmin_v : ∀ u : V, (outN D v).card ≤ (outN D u).card)
    (h6 : (outN D v).card = 6) : False := by
  classical
  set X := outN D v
  set Y := secondOutN D v
  set C := setOutN D Y \ X
  set U := X ∪ Y
  set K₂ := 2 * (∑ u ∈ U, slack D X.card u) + nonEdgeCount D U U
  have hCE_nat : ∀ u : V, (secondOutN D u).card < (outN D u).card := fun u => by
    have h := hCE u; rw [one_mul] at h; exact_mod_cast h
  have hY_lt : Y.card < 6 := by have h := hCE_nat v; change Y.card < X.card at h; omega
  have hlem4 := csy_lemma4 hCE hmin X
  rw [setOutN_outN_eq_secondOutN hD v] at hlem4
  obtain ⟨_, _, hX_sub, _, _, heYC, _, _⟩ := exact_XY_equations hD v hmin_v
  have heYC' : 2 * arcCount D Y C + Y.card * Y.card = X.card * X.card + X.card + Y.card + K₂ := heYC
  rw [h6] at heYC'
  have hYC_le : arcCount D Y C ≤ Y.card * C.card := arcCount_le_mul D Y C
  have hY5 : Y.card = 5 := by
    rcases Nat.eq_zero_or_pos Y.card with hY0 | hYpos
    · rw [hY0] at heYC' hYC_le; linarith only [heYC', hYC_le]
    · have hC_lt : C.card < Y.card := by
        have h := hlem4.2 (Finset.card_pos.mp hYpos); rw [one_mul] at h; exact_mod_cast h
      have hbound : 42 + Y.card ≤ 2 * (Y.card * C.card) + Y.card * Y.card := by
        linarith only [heYC', hYC_le]
      nlinarith only [hbound, hY_lt, hC_lt]
  have hC_lt5 : C.card < 5 := by
    have h := hlem4.2 (Finset.card_pos.mp (show 0 < Y.card by omega)); rw [one_mul] at h
    have : C.card < Y.card := by exact_mod_cast h
    omega
  have hC_ge3 : 3 ≤ C.card := by
    rw [hY5] at heYC' hYC_le
    nlinarith only [heYC', hYC_le]
  have hX_out_ne : (setOutN D X).Nonempty := by
    rw [setOutN_outN_eq_secondOutN hD v]; exact Finset.card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨x₀, hx₀X, _, hx₀_a1_bound, _, hx₀_out_lt⟩ := induced_seymour_vertex hD hCE hmin X hX_out_ne
  set A₁ := outN D x₀ ∩ X
  set B₁ := outN D x₀ \ X
  have hB₁_sub_Y : B₁ ⊆ Y := by
    intro y hy; rw [Finset.mem_sdiff] at hy
    rcases Finset.mem_union.mp (hX_sub x₀ hx₀X hy.1) with hX | hY
    · exact absurd hX hy.2
    · exact hY
  have hAB_card : A₁.card + B₁.card = (outN D x₀).card := by
    have h := Finset.card_sdiff_add_card_inter (outN D x₀) X
    change B₁.card + A₁.card = (outN D x₀).card at h
    omega
  have ha1_le2 : A₁.card ≤ 2 := by omega
  have hb1_le5 : B₁.card ≤ 5 := by have := Finset.card_le_card hB₁_sub_Y; omega
  have hx₀_ge6 : 6 ≤ (outN D x₀).card := by have := hmin_v x₀; omega
  rcases (show B₁.card = 4 ∨ B₁.card = 5 by omega) with hb1_4 | hb1_5
  · exact delta6_b1_four_false hD hCE_nat v hmin_v h6 hY5 (by change C.card ≤ 4; omega) hx₀X ha1_le2 hb1_4 hx₀_out_lt
  · have hB₁_eq_Y : B₁ = Y := Finset.eq_of_subset_of_card_le hB₁_sub_Y (by omega)
    have hYx₀ : Y ⊆ outN D x₀ := hB₁_eq_Y ▸ Finset.sdiff_subset
    rcases (show C.card = 3 ∨ C.card = 4 by omega) with hC3 | hC4
    · exact delta6_z3_false hD hCE_nat v hmin_v h6 hY5 hC3 hx₀X ha1_le2 hYx₀
    · exact delta6_z4_false hD hCE hmin v hmin_v h6 hY5 hC4 hx₀X ha1_le2 hYx₀

end MinOutdegHelpers

/--
**Kaneko–Locke (2001): minimum out-degree at most `6`.**

The conjecture holds for every oriented graph whose minimum out-degree is at most $6$.

*Reference:* [KL01].
-/
theorem seymour_second_neighborhood_conjecture.variants.min_outdegree_le_six
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : IsOriented D) (hdeg : ∃ v, (outNeighbors D v).card ≤ 6) :
    ∃ v, (outNeighbors D v).card ≤ (secondOutNeighbors D v).card := by
  classical
  by_contra hcontra
  push Not at hcontra
  have hCE : IsMuCE D 1 := by
    intro v
    rw [outN_eq_outNeighbors, secondOutN_eq_secondOutNeighbors, one_mul]
    exact_mod_cast hcontra v
  obtain ⟨D₀, hD₀, hsub, hCE₀, hmin₀⟩ := exists_minEdgeMuCE hD hCE
  obtain ⟨v₀, hv₀⟩ := hdeg
  have hv₀_D₀ : (outN D₀ v₀).card ≤ 6 := by
    have h1 : (outN D₀ v₀).card ≤ (outN D v₀).card :=
      Finset.card_le_card (outN_subset_of_isSubgraph hsub v₀)
    rw [outN_eq_outNeighbors (D := D)] at h1
    omega
  obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image Finset.univ (fun u => (outN D₀ u).card)
    Finset.univ_nonempty
  have hmin_v : ∀ u : V, (outN D₀ v).card ≤ (outN D₀ u).card := fun u => hv_min u (Finset.mem_univ u)
  have hv_le6 : (outN D₀ v).card ≤ 6 := le_trans (hmin_v v₀) hv₀_D₀
  have hv_ge5 : 5 ≤ (outN D₀ v).card := min_outdeg_ge_five hD₀ hCE₀ hmin₀ v hmin_v
  rcases (show (outN D₀ v).card = 5 ∨ (outN D₀ v).card = 6 by omega) with h5 | h6
  · exact min_outdeg_ne_five hD₀ hCE₀ hmin₀ v hmin_v h5
  · exact min_outdeg_ne_six hD₀ hCE₀ hmin₀ v hmin_v h6

end SeymourSecondNeighborhoodConjecture
