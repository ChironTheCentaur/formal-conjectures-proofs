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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Dean's Conjecture for Tournaments (Seymour's Second Neighborhood Conjecture)

Proves `SeymourSecondNeighborhoodConjecture.seymour_second_neighborhood_conjecture.variants.tournament`
following Havet–Thomassé (2000), *Median orders of tournaments: a tool for the second neighborhood
problem and Sumner's conjecture*, J. Graph Theory 35, 244–256: the last vertex of any median order
of a finite nonempty tournament has second out-neighborhood at least as large as its first.
-/

@[expose] public section

namespace Digraph

variable {V : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

namespace SeymourSecondNeighborhoodConjecture

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The (first) out-neighbourhood `N⁺(v)` of `v`: the vertices `w` with an arc `v → w`. -/
def outNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => D.Adj v w

/-- The **second out-neighbourhood** `N⁺⁺(v)` of `v`: the vertices at directed distance exactly
`2` from `v`, i.e. those `w ≠ v` that are not out-neighbours of `v` but are out-neighbours of
some out-neighbour of `v`. -/
def secondOutNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u, D.Adj v u ∧ D.Adj u w

section Proof

private def fwdCount {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {n : ℕ} (σ : Fin n ≃ V) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ D.Adj (σ p.1) (σ p.2)).card

private def cycFun {n : ℕ} (a b : Fin n) (i : Fin n) : Fin n :=
  if i = a then b
  else if h : a < i ∧ i ≤ b then ⟨i.1 - 1, by omega⟩
  else i

private def cycInvFun {n : ℕ} (a b : Fin n) (i : Fin n) : Fin n :=
  if i = b then a
  else if h : a ≤ i ∧ i < b then ⟨i.1 + 1, by omega⟩
  else i

private def cycEquiv {n : ℕ} (a b : Fin n) (hab : a ≤ b) : Fin n ≃ Fin n where
  toFun := cycFun a b
  invFun := cycInvFun a b
  left_inv i := by
    have hab' : a.1 ≤ b.1 := hab
    by_cases h1 : i = a
    · subst h1; simp [cycFun, cycInvFun]
    · have h1' : i.1 ≠ a.1 := fun h => h1 (Fin.ext h)
      by_cases h2 : a < i ∧ i ≤ b
      · have hcf : cycFun a b i = ⟨i.1 - 1, by omega⟩ := by simp [cycFun, h1, h2]
        rw [hcf]
        have h2a : a.1 < i.1 := h2.1
        have h2b : i.1 ≤ b.1 := h2.2
        have hne : (⟨i.1 - 1, by omega⟩ : Fin n) ≠ b := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hin : a ≤ (⟨i.1 - 1, by omega⟩ : Fin n) ∧ (⟨i.1 - 1, by omega⟩ : Fin n) < b :=
          ⟨by show a.1 ≤ i.1 - 1; omega, by show i.1 - 1 < b.1; omega⟩
        simp only [cycInvFun, hne, ↓reduceIte, hin]
        ext; dsimp; omega
      · have hcf : cycFun a b i = i := by simp [cycFun, h1, h2]
        rw [hcf]
        have h2' : ¬ (a.1 < i.1 ∧ i.1 ≤ b.1) := h2
        have hne : i ≠ b := fun h => by subst h; exact h2' ⟨by omega, le_rfl⟩
        have hnot : ¬ (a ≤ i ∧ i < b) := fun h =>
          h2' ⟨by have : a.1 ≤ i.1 := h.1; omega, by have : i.1 < b.1 := h.2; omega⟩
        simp [cycInvFun, hne, hnot]
  right_inv i := by
    have hab' : a.1 ≤ b.1 := hab
    by_cases h1 : i = b
    · subst h1; simp [cycFun, cycInvFun]
    · have h1' : i.1 ≠ b.1 := fun h => h1 (Fin.ext h)
      by_cases h2 : a ≤ i ∧ i < b
      · have hci : cycInvFun a b i = ⟨i.1 + 1, by omega⟩ := by simp [cycInvFun, h1, h2]
        rw [hci]
        have h2a : a.1 ≤ i.1 := h2.1
        have h2b : i.1 < b.1 := h2.2
        have hne : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ a := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hin : a < (⟨i.1 + 1, by omega⟩ : Fin n) ∧ (⟨i.1 + 1, by omega⟩ : Fin n) ≤ b :=
          ⟨by show a.1 < i.1 + 1; omega, by show i.1 + 1 ≤ b.1; omega⟩
        simp only [cycFun, hne, ↓reduceIte, hin]
        ext; dsimp
      · have hci : cycInvFun a b i = i := by simp [cycInvFun, h1, h2]
        rw [hci]
        have h2' : ¬ (a.1 ≤ i.1 ∧ i.1 < b.1) := h2
        have hne : i ≠ a := fun h => by subst h; exact h2' ⟨le_rfl, by omega⟩
        have hnot : ¬ (a < i ∧ i ≤ b) := fun h =>
          h2' ⟨by have : a.1 < i.1 := h.1; omega, by have : i.1 ≤ b.1 := h.2; omega⟩
        simp [cycFun, hne, hnot]

private lemma cycInvFun_lt_iff_of_ne {n : ℕ} (a b : Fin n) (hab : a ≤ b)
    {i j : Fin n} (hi : i ≠ b) (hj : j ≠ b) :
    cycInvFun a b i < cycInvFun a b j ↔ i < j := by
  have hab' : a.1 ≤ b.1 := hab
  have hi' : i.1 ≠ b.1 := fun h => hi (Fin.ext h)
  have hj' : j.1 ≠ b.1 := fun h => hj (Fin.ext h)
  simp only [cycInvFun, hi, hj, ↓reduceIte]
  split_ifs <;> simp only [Fin.lt_def, Fin.le_def, not_and, not_lt] at * <;> omega

private lemma cycInvFun_b_lt_iff {n : ℕ} (a b : Fin n) (hab : a ≤ b)
    {j : Fin n} (hj : j ≠ b) :
    cycInvFun a b b < cycInvFun a b j ↔ a ≤ j := by
  have hab' : a.1 ≤ b.1 := hab
  have hj' : j.1 ≠ b.1 := fun h => hj (Fin.ext h)
  simp only [cycInvFun, ↓reduceIte, hj]
  split_ifs <;> simp only [Fin.lt_def, Fin.le_def, not_and, not_lt] at * <;> omega

private lemma cycInvFun_lt_b_iff {n : ℕ} (a b : Fin n) (hab : a ≤ b)
    {i : Fin n} (hi : i ≠ b) :
    cycInvFun a b i < cycInvFun a b b ↔ i < a := by
  have hab' : a.1 ≤ b.1 := hab
  have hi' : i.1 ≠ b.1 := fun h => hi (Fin.ext h)
  simp only [cycInvFun, ↓reduceIte, hi]
  split_ifs
  · simp only [Fin.lt_def, Fin.le_def] at *; omega
  · simp only [Fin.lt_def, Fin.le_def, not_and, not_lt] at *

/-- Feedback property of a median order: on every interval `[a, b]`, vertex `σ b` loses to
at least as many vertices in `[a, b)` as it beats. -/
private lemma median_feedback {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (hirrefl : ∀ v, ¬ D.Adj v v)
    {n : ℕ} (σ : Fin n ≃ V) (hmax : ∀ τ : Fin n ≃ V, fwdCount D τ ≤ fwdCount D σ)
    (a b : Fin n) (hab : a ≤ b) :
    (Finset.univ.filter fun i : Fin n => a ≤ i ∧ i < b ∧ D.Adj (σ b) (σ i)).card ≤
    (Finset.univ.filter fun i : Fin n => a ≤ i ∧ i < b ∧ D.Adj (σ i) (σ b)).card := by
  let e := cycEquiv a b hab
  let σ' : Fin n ≃ V := e.trans σ
  have hle : fwdCount D σ' ≤ fwdCount D σ := hmax σ'
  let Sold := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ D.Adj (σ p.1) (σ p.2)
  let Snew := Finset.univ.filter fun p : Fin n × Fin n =>
    e.symm p.1 < e.symm p.2 ∧ D.Adj (σ p.1) (σ p.2)
  have hSnew_eq : fwdCount D σ' = Snew.card := by
    unfold fwdCount
    refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Snew, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [σ', Equiv.trans_apply] using hp
    · intro p₁ _ p₂ _ h
      have h1 : e p₁.1 = e p₂.1 := congrArg Prod.fst h
      have h2 : e p₁.2 = e p₂.2 := congrArg Prod.snd h
      exact Prod.ext (e.injective h1) (e.injective h2)
    · intro q hq
      refine ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩
      simp only [Snew, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      simpa [σ', Equiv.trans_apply] using hq
  have hcard_le : Snew.card ≤ Sold.card := by
    rw [← hSnew_eq]
    exact hle
  have hsplit_old : Sold.card = (Sold ∩ Snew).card + (Sold \ Snew).card := by
    rw [Finset.card_inter_add_card_sdiff]
  have hsplit_new : Snew.card = (Sold ∩ Snew).card + (Snew \ Sold).card := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  have hsdiff_le : (Snew \ Sold).card ≤ (Sold \ Snew).card := by
    omega
  let Back := Finset.univ.filter fun i : Fin n => a ≤ i ∧ i < b ∧ D.Adj (σ b) (σ i)
  let Fwd := Finset.univ.filter fun i : Fin n => a ≤ i ∧ i < b ∧ D.Adj (σ i) (σ b)
  have hBack_eq : (Snew \ Sold).card = Back.card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Sold, Snew, not_and] at hp
      rcases hp with ⟨⟨hlt_new, hadj⟩, hnot_old⟩
      have hne : p.1 ≠ p.2 := fun h => hirrefl (σ p.1) (h ▸ hadj)
      have hge : ¬ p.1 < p.2 := fun h => hnot_old h hadj
      have hp1_eq : p.1 = b := by
        by_contra hp1
        by_cases hp2 : p.2 = b
        · rw [hp2] at hlt_new hge
          have h1 : p.1 < a := (cycInvFun_lt_b_iff a b hab hp1).mp hlt_new
          exact hge (lt_of_lt_of_le h1 hab)
        · exact hge ((cycInvFun_lt_iff_of_ne a b hab hp1 hp2).mp hlt_new)
      rw [hp1_eq] at hne hlt_new hge hadj
      have hp2_ne : p.2 ≠ b := hne.symm
      have ha_le : a ≤ p.2 := (cycInvFun_b_lt_iff a b hab hp2_ne).mp hlt_new
      have hp2_lt : p.2 < b := lt_of_le_of_ne (not_lt.mp hge) hp2_ne
      simp only [Back, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha_le, hp2_lt, hadj⟩
    · intro p₁ hp₁ p₂ hp₂ h2
      have hp1_eq : p₁.1 = b := by
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Sold, Snew, not_and] at hp₁
        rcases hp₁ with ⟨⟨hlt_new, hadj⟩, hnot_old⟩
        have hge : ¬ p₁.1 < p₁.2 := fun h => hnot_old h hadj
        by_contra hne1
        by_cases hne2 : p₁.2 = b
        · rw [hne2] at hlt_new hge
          exact hge (lt_of_lt_of_le ((cycInvFun_lt_b_iff a b hab hne1).mp hlt_new) hab)
        · exact hge ((cycInvFun_lt_iff_of_ne a b hab hne1 hne2).mp hlt_new)
      have hp2_eq : p₂.1 = b := by
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Sold, Snew, not_and] at hp₂
        rcases hp₂ with ⟨⟨hlt_new, hadj⟩, hnot_old⟩
        have hge : ¬ p₂.1 < p₂.2 := fun h => hnot_old h hadj
        by_contra hne1
        by_cases hne2 : p₂.2 = b
        · rw [hne2] at hlt_new hge
          exact hge (lt_of_lt_of_le ((cycInvFun_lt_b_iff a b hab hne1).mp hlt_new) hab)
        · exact hge ((cycInvFun_lt_iff_of_ne a b hab hne1 hne2).mp hlt_new)
      exact Prod.ext (hp1_eq.trans hp2_eq.symm) h2
    · intro i hi
      simp only [Back, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨hai, hib, hadj⟩
      refine ⟨(b, i), ?_, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Sold, Snew, not_and]
      refine ⟨⟨?_, hadj⟩, fun hlt _ => absurd hib (not_lt.mpr (le_of_lt hlt))⟩
      exact (cycInvFun_b_lt_iff a b hab (ne_of_lt hib)).mpr hai
  have hFwd_eq : (Sold \ Snew).card = Fwd.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Sold, Snew, not_and] at hp
      rcases hp with ⟨⟨hlt_old, hadj⟩, hnot_new⟩
      have hge_new : ¬ e.symm p.1 < e.symm p.2 := fun h => hnot_new h hadj
      have hp2_eq : p.2 = b := by
        by_contra hp2
        by_cases hp1 : p.1 = b
        · rw [hp1] at hlt_old hge_new
          have ha_le : a ≤ p.2 := le_trans hab (le_of_lt hlt_old)
          exact hge_new ((cycInvFun_b_lt_iff a b hab hp2).mpr ha_le)
        · exact hge_new ((cycInvFun_lt_iff_of_ne a b hab hp1 hp2).mpr hlt_old)
      rw [hp2_eq] at hlt_old hge_new hadj
      have hp1_ne : p.1 ≠ b := ne_of_lt hlt_old
      have ha_le : a ≤ p.1 := not_lt.mp fun hlt =>
        hge_new ((cycInvFun_lt_b_iff a b hab hp1_ne).mpr hlt)
      simp only [Fwd, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha_le, hlt_old, hadj⟩
    · intro p₁ hp₁ p₂ hp₂ h1
      have hp1_eq : p₁.2 = b := by
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Sold, Snew, not_and] at hp₁
        rcases hp₁ with ⟨⟨hlt_old, hadj⟩, hnot_new⟩
        have hge_new : ¬ e.symm p₁.1 < e.symm p₁.2 := fun h => hnot_new h hadj
        by_contra hp2
        by_cases hp1 : p₁.1 = b
        · rw [hp1] at hlt_old hge_new
          exact hge_new ((cycInvFun_b_lt_iff a b hab hp2).mpr (le_trans hab (le_of_lt hlt_old)))
        · exact hge_new ((cycInvFun_lt_iff_of_ne a b hab hp1 hp2).mpr hlt_old)
      have hp2_eq : p₂.2 = b := by
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Sold, Snew, not_and] at hp₂
        rcases hp₂ with ⟨⟨hlt_old, hadj⟩, hnot_new⟩
        have hge_new : ¬ e.symm p₂.1 < e.symm p₂.2 := fun h => hnot_new h hadj
        by_contra hp2
        by_cases hp1 : p₂.1 = b
        · rw [hp1] at hlt_old hge_new
          exact hge_new ((cycInvFun_b_lt_iff a b hab hp2).mpr (le_trans hab (le_of_lt hlt_old)))
        · exact hge_new ((cycInvFun_lt_iff_of_ne a b hab hp1 hp2).mpr hlt_old)
      exact Prod.ext h1 (hp1_eq.trans hp2_eq.symm)
    · intro i hi
      simp only [Fwd, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨hai, hib, hadj⟩
      refine ⟨(i, b), ?_, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Sold, Snew, not_and]
      refine ⟨⟨hib, hadj⟩, fun hlt _ => ?_⟩
      exact absurd ((cycInvFun_lt_b_iff a b hab (ne_of_lt hib)).mp hlt) (not_lt.mpr hai)
  exact hBack_eq ▸ hFwd_eq ▸ hsdiff_le

end Proof

/--
**Tournaments (Dean's conjecture; proved by Fisher 1996, and again by Havet–Thomassé 2000).**

Every tournament has a vertex whose second out-neighbourhood is at least as large as its first.
-/
theorem seymour_second_neighborhood_conjecture.variants.tournament
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : D.IsTournament) :
    ∃ v, (outNeighbors D v).card ≤ (secondOutNeighbors D v).card := by
  let n : ℕ := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  have : Nonempty (Fin n ≃ V) := ⟨(Fintype.equivFin V).symm⟩
  obtain ⟨σ, _, hmax⟩ := Finset.univ.exists_max_image (fwdCount D) (Finset.univ_nonempty (α := Fin n ≃ V))
  have hmax' : ∀ τ : Fin n ≃ V, fwdCount D τ ≤ fwdCount D σ := fun τ => hmax τ (Finset.mem_univ τ)
  let last : Fin n := ⟨n - 1, by omega⟩
  let v : V := σ last
  let A : Finset (Fin n) := Finset.univ.filter fun i => i < last ∧ D.Adj v (σ i)
  let G : Finset (Fin n) := Finset.univ.filter fun j =>
    j < last ∧ D.Adj (σ j) v ∧ ∃ i, i < j ∧ i ∈ A ∧ D.Adj (σ i) (σ j)
  let B : Finset (Fin n) := Finset.univ.filter fun j =>
    j < last ∧ D.Adj (σ j) v ∧ j ∉ G
  have h_part : ∀ i : Fin n, i < last → i ∈ A ∨ i ∈ G ∨ i ∈ B := by
    intro i hilt
    have hne : σ i ≠ v := fun h => ne_of_lt hilt (σ.injective h)
    by_cases hadj : D.Adj v (σ i)
    · exact Or.inl (by simp [A, hilt, hadj])
    · have hji : D.Adj (σ i) v := (hD.2 (σ i) v hne).mpr hadj
      by_cases hiG : i ∈ G
      · exact Or.inr (Or.inl hiG)
      · exact Or.inr (Or.inr (by simp [B, hilt, hji, hiG]))
  have h_beats_A : ∀ b : Fin n, (b = last ∨ b ∈ B) → ∀ i ∈ A, i < b → D.Adj (σ b) (σ i) := by
    intro b hb i hi hib
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hb with rfl | hbB
    · exact hi.2
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hbB
      have hne : σ b ≠ σ i := fun h => ne_of_gt hib (σ.injective h)
      refine (hD.2 (σ b) (σ i) hne).mpr fun h_ib => hbB.2.2 ?_
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hbB.1, hbB.2.1, ⟨i, hib, by simp [A, hi], h_ib⟩⟩
  have h_interval : ∀ a b : Fin n, a ≤ b → (b = last ∨ b ∈ B) →
      (∀ i : Fin n, a ≤ i → i < b → i ∉ B) →
      (A.filter fun i => a ≤ i ∧ i < b).card ≤ (G.filter fun i => a ≤ i ∧ i < b).card := by
    intro a b hab hb hnoB
    have hfb := median_feedback D hD.1 σ hmax' a b hab
    have hsub1 : (A.filter fun i => a ≤ i ∧ i < b) ⊆
        (Finset.univ.filter fun i : Fin n => a ≤ i ∧ i < b ∧ D.Adj (σ b) (σ i)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.2.1, hi.2.2, h_beats_A b hb i hi.1 hi.2.2⟩
    have hsub2 : (Finset.univ.filter fun i : Fin n => a ≤ i ∧ i < b ∧ D.Adj (σ i) (σ b)) ⊆
        (G.filter fun i => a ≤ i ∧ i < b) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hilt : i < last := lt_of_lt_of_le hi.2.1 (by
        rcases hb with rfl | hbB
        · exact le_rfl
        · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hbB
          exact le_of_lt hbB.1)
      refine ⟨?_, hi.1, hi.2.1⟩
      rcases h_part i hilt with hiA | hiG | hiB
      · have hbi := h_beats_A b hb i hiA hi.2.1
        have hne : σ i ≠ σ b := fun h => ne_of_lt hi.2.1 (σ.injective h)
        exact absurd hi.2.2 ((hD.2 (σ b) (σ i) hne.symm).mp hbi)
      · exact hiG
      · exact absurd hiB (hnoB i hi.1 hi.2.1)
    exact (Finset.card_le_card hsub1).trans (hfb.trans (Finset.card_le_card hsub2))
  have h_prefix : ∀ k : ℕ, ∀ hk : k < n,
      let b : Fin n := ⟨k, hk⟩
      (b = last ∨ b ∈ B) → (A.filter (· < b)).card ≤ (G.filter (· < b)).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk b hb
      let Sprev := B.filter (· < b)
      by_cases hne : Sprev.Nonempty
      · let p : Fin n := Sprev.max' hne
        have hp_mem : p ∈ Sprev := Finset.max'_mem Sprev hne
        have hp_B : p ∈ B := (Finset.mem_filter.mp hp_mem).1
        have hp_lt : p < b := (Finset.mem_filter.mp hp_mem).2
        have hp_not_A : p ∉ A := by
          intro hpA
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hpA hp_B
          have hne_v : σ p ≠ v := fun h => ne_of_lt hpA.1 (σ.injective h)
          exact ((hD.2 v (σ p) hne_v.symm).mp hpA.2) hp_B.2.1
        have hp_not_G : p ∉ G := (Finset.mem_filter.mp hp_B).2.2.2
        have h_ih : (A.filter (· < p)).card ≤ (G.filter (· < p)).card :=
          ih p.1 hp_lt p.2 (Or.inr hp_B)
        let a : Fin n := ⟨p.1 + 1, by omega⟩
        have hab : a ≤ b := by
          show p.1 + 1 ≤ b.1
          exact hp_lt
        have hnoB : ∀ i : Fin n, a ≤ i → i < b → i ∉ B := by
          intro i hai hib hiB
          have hi_Sprev : i ∈ Sprev := Finset.mem_filter.mpr ⟨hiB, hib⟩
          have hi_le_p : i ≤ p := Finset.le_max' Sprev i hi_Sprev
          have h1 : p.1 + 1 ≤ i.1 := hai
          have h2 : i.1 ≤ p.1 := hi_le_p
          omega
        have h_seg := h_interval a b hab hb hnoB
        have hA_split : A.filter (· < b) =
            (A.filter (· < p)) ∪ (A.filter fun i => a ≤ i ∧ i < b) := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hiA, hib⟩
            by_cases hip : i < p
            · exact Or.inl ⟨hiA, hip⟩
            · have hi_ne_p : i ≠ p := fun h => hp_not_A (h ▸ hiA)
              have hpi : p < i := lt_of_le_of_ne (not_lt.mp hip) hi_ne_p.symm
              exact Or.inr ⟨hiA, hpi, hib⟩
          · rintro (⟨hiA, hip⟩ | ⟨hiA, _, hib⟩)
            · exact ⟨hiA, lt_trans hip hp_lt⟩
            · exact ⟨hiA, hib⟩
        have hG_split : G.filter (· < b) =
            (G.filter (· < p)) ∪ (G.filter fun i => a ≤ i ∧ i < b) := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hiG, hib⟩
            by_cases hip : i < p
            · exact Or.inl ⟨hiG, hip⟩
            · have hi_ne_p : i ≠ p := fun h => hp_not_G (h ▸ hiG)
              have hpi : p < i := lt_of_le_of_ne (not_lt.mp hip) hi_ne_p.symm
              exact Or.inr ⟨hiG, hpi, hib⟩
          · rintro (⟨hiG, hip⟩ | ⟨hiG, _, hib⟩)
            · exact ⟨hiG, lt_trans hip hp_lt⟩
            · exact ⟨hiG, hib⟩
        have hA_disj : Disjoint (A.filter (· < p)) (A.filter fun i => a ≤ i ∧ i < b) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          have hlt : i.1 < p.1 := (Finset.mem_filter.mp h1).2
          have hge : p.1 + 1 ≤ i.1 := (Finset.mem_filter.mp h2).2.1
          omega
        have hG_disj : Disjoint (G.filter (· < p)) (G.filter fun i => a ≤ i ∧ i < b) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          have hlt : i.1 < p.1 := (Finset.mem_filter.mp h1).2
          have hge : p.1 + 1 ≤ i.1 := (Finset.mem_filter.mp h2).2.1
          omega
        rw [hA_split, Finset.card_union_of_disjoint hA_disj,
            hG_split, Finset.card_union_of_disjoint hG_disj]
        exact Nat.add_le_add h_ih h_seg
      · have hzero : (⟨0, hn⟩ : Fin n) ≤ b := Fin.zero_le b
        have hnoB : ∀ i : Fin n, (⟨0, hn⟩ : Fin n) ≤ i → i < b → i ∉ B := by
          intro i _ hib hiB
          exact hne ⟨i, Finset.mem_filter.mpr ⟨hiB, hib⟩⟩
        have h_seg := h_interval ⟨0, hn⟩ b hzero hb hnoB
        have hA_eq : A.filter (· < b) = A.filter fun i => (⟨0, hn⟩ : Fin n) ≤ i ∧ i < b := by
          ext i; simp
        have hG_eq : G.filter (· < b) = G.filter fun i => (⟨0, hn⟩ : Fin n) ≤ i ∧ i < b := by
          ext i; simp
        rw [hA_eq, hG_eq]
        exact h_seg
  have hmain : (A.filter (· < last)).card ≤ (G.filter (· < last)).card :=
    h_prefix (n - 1) (by omega) (Or.inl rfl)
  have hA_eq : A.filter (· < last) = A := by
    ext i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    exact fun h => h.1
  have hG_eq : G.filter (· < last) = G := by
    ext i
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    exact fun h => h.1
  rw [hA_eq, hG_eq] at hmain
  have hA_card : (outNeighbors D v).card = A.card := by
    refine Finset.card_bij (fun w _ => σ.symm w) ?_ ?_ ?_
    · intro w hw
      simp only [outNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      refine ⟨?_, hw⟩
      have hne : σ.symm w ≠ last := fun h => by
        have : w = v := by simpa [v] using congrArg σ h
        exact hD.1 v (this ▸ hw)
      have hlt_n : (σ.symm w).1 < n := (σ.symm w).2
      have hne_val : (σ.symm w).1 ≠ n - 1 := fun h => hne (Fin.ext h)
      show (σ.symm w).1 < n - 1
      omega
    · intro w₁ _ w₂ _ h
      exact σ.symm.injective h
    · intro i hi
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨σ i, ?_, σ.symm_apply_apply i⟩
      simp only [outNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi.2
  have hG_card : G.card ≤ (secondOutNeighbors D v).card := by
    have hsub : G.image σ ⊆ secondOutNeighbors D v := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨hjlt, hjv, ⟨i, _, hiA, hij⟩⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
      have hne : σ j ≠ v := fun h => ne_of_lt hjlt (σ.injective h)
      have hnot_vj : ¬ D.Adj v (σ j) := fun h => ((hD.2 (σ j) v hne).mp hjv) h
      simp only [secondOutNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hne, hnot_vj, ⟨σ i, hiA.2, hij⟩⟩
    calc G.card = (G.image σ).card := (Finset.card_image_of_injective G σ.injective).symm
      _ ≤ (secondOutNeighbors D v).card := Finset.card_le_card hsub
  exact ⟨v, by omega⟩

end SeymourSecondNeighborhoodConjecture
