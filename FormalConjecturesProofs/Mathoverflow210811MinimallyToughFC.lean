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

open SimpleGraph

namespace Mathoverflow210811

variable {V : Type*}

noncomputable def numComponents (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 1 < numComponents G S → t * numComponents G S ≤ S.ncard

def HasToughness (G : SimpleGraph V) (t : ℝ) : Prop :=
  IsTough G t ∧ ∀ t' > t, ¬ IsTough G t'

def IsMinimallyTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  HasToughness G t ∧ ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t

/-! ### Part 1: Disproof of the generalized Kriesell conjecture -/

private def blowupC5 : SimpleGraph (ZMod 5 × Bool) where
  Adj u v := u.1 - v.1 = 1 ∨ v.1 - u.1 = 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> (simp only [sub_self] at h; exact absurd h (by decide))⟩

private instance : DecidableRel blowupC5.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private lemma zmod5_cases (x : ZMod 5) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x
  decide

private lemma zmod5_five_eq_zero : (5 : ZMod 5) = 0 := by decide

private lemma zmod5_add_ne (a c d : ZMod 5) (h : c ≠ d) : a + c ≠ a + d :=
  fun heq => h (add_left_cancel heq)

private lemma zmod5_add_one_ne_sub_one (a : ZMod 5) : a + 1 ≠ a - 1 := by
  have h14 : (1 : ZMod 5) ≠ 4 := by decide
  have : a - 1 = a + 4 := by linear_combination -zmod5_five_eq_zero
  rw [this]
  exact zmod5_add_ne a 1 4 h14

private lemma blowupC5_degree (v : ZMod 5 × Bool) : blowupC5.degree v = 4 := by
  rw [SimpleGraph.degree]
  have hset : blowupC5.neighborFinset v =
      {(v.1 + 1, false), (v.1 + 1, true), (v.1 - 1, false), (v.1 - 1, true)} := by
    ext ⟨a, b⟩
    rw [SimpleGraph.mem_neighborFinset]
    simp only [blowupC5, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (h | h)
      · have ha : a = v.1 - 1 := by linear_combination -h
        cases b <;> simp [ha]
      · have ha : a = v.1 + 1 := by linear_combination h
        cases b <;> simp [ha]
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)
      · right; ring
      · right; ring
      · left; ring
      · left; ring
  rw [hset]
  have hne := zmod5_add_one_ne_sub_one v.1
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp
  · simp [hne]
  · simp [hne]

private lemma reachable_of_isolated {W : Type*} {H : SimpleGraph W} {x y : W}
    (hiso : ∀ z, ¬ H.Adj x z) (hr : H.Reachable x y) : x = y := by
  rcases hr with ⟨w⟩
  cases w with
  | nil => rfl
  | cons hadj _ => exact False.elim (hiso _ hadj)

private lemma blowupC5_fiber_reach {S : Set (ZMod 5 × Bool)}
    {a b : ZMod 5} (hab : a - b = 1 ∨ b - a = 1)
    {u v : ↑Sᶜ} (hu : u.1.1 = a) (hv : v.1.1 = b) :
    (blowupC5.induce Sᶜ).Reachable u v :=
  SimpleGraph.Adj.reachable (by simpa [SimpleGraph.induce, blowupC5, hu, hv] using hab)

private lemma blowupC5_same_fiber_reach {S : Set (ZMod 5 × Bool)}
    {a b : ZMod 5} (hab : a - b = 1 ∨ b - a = 1)
    (hb : ∃ j : Bool, (b, j) ∉ S)
    {u v : ↑Sᶜ} (hu : u.1.1 = a) (hv : v.1.1 = a) :
    (blowupC5.induce Sᶜ).Reachable u v := by
  rcases hb with ⟨j, hj⟩
  let w : ↑Sᶜ := ⟨(b, j), hj⟩
  exact (blowupC5_fiber_reach hab hu (show w.1.1 = b from rfl)).trans
    (blowupC5_fiber_reach hab.symm (show w.1.1 = b from rfl) hv)

private lemma blowupC5_two_step_reach {S : Set (ZMod 5 × Bool)}
    {a b c : ZMod 5}
    (hab : a - b = 1 ∨ b - a = 1) (hbc : b - c = 1 ∨ c - b = 1)
    (hb : ∃ j : Bool, (b, j) ∉ S)
    {u v : ↑Sᶜ} (hu : u.1.1 = a) (hv : v.1.1 = c) :
    (blowupC5.induce Sᶜ).Reachable u v := by
  rcases hb with ⟨j, hj⟩
  let w : ↑Sᶜ := ⟨(b, j), hj⟩
  exact (blowupC5_fiber_reach hab hu (show w.1.1 = b from rfl)).trans
    (blowupC5_fiber_reach hbc (show w.1.1 = b from rfl) hv)

private lemma blowupC5_three_step_reach {S : Set (ZMod 5 × Bool)}
    {a b c d : ZMod 5}
    (hab : a - b = 1 ∨ b - a = 1) (hbc : b - c = 1 ∨ c - b = 1) (hcd : c - d = 1 ∨ d - c = 1)
    (hb : ∃ j : Bool, (b, j) ∉ S) (hc : ∃ k : Bool, (c, k) ∉ S)
    {u v : ↑Sᶜ} (hu : u.1.1 = a) (hv : v.1.1 = d) :
    (blowupC5.induce Sᶜ).Reachable u v := by
  rcases hb with ⟨j, hj⟩
  rcases hc with ⟨k, hk⟩
  let w1 : ↑Sᶜ := ⟨(b, j), hj⟩
  let w2 : ↑Sᶜ := ⟨(c, k), hk⟩
  exact ((blowupC5_fiber_reach hab hu (show w1.1.1 = b from rfl)).trans
    (blowupC5_fiber_reach hbc (show w1.1.1 = b from rfl) (show w2.1.1 = c from rfl))).trans
    (blowupC5_fiber_reach hcd (show w2.1.1 = c from rfl) hv)

private lemma blowupC5_isTough : IsTough blowupC5 (4 / 3) := by
  classical
  intro S hS
  let A : Finset (ZMod 5) := Finset.univ.filter (fun a => ∃ b : Bool, (a, b) ∉ S)
  have hA_mem : ∀ a : ZMod 5, a ∈ A ↔ ∃ b : Bool, (a, b) ∉ S := by
    intro a; simp [A]
  have hS_lower : 2 * (5 - A.card) ≤ S.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    have hsub : Aᶜ ×ˢ (Finset.univ : Finset Bool) ⊆ S.toFinset := by
      intro ⟨a, b⟩ hab
      simp only [Finset.mem_product, Finset.mem_compl, hA_mem, not_exists, not_not,
        Finset.mem_univ, and_true] at hab
      simp [hab b]
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_product, Finset.card_compl, ZMod.card, Finset.card_univ,
      Fintype.card_bool] at hcard
    omega
  have hA_le5 : A.card ≤ 5 := by
    simpa [ZMod.card] using Finset.card_le_univ A
  by_cases hle2 : A.card ≤ 2
  · have hS6 : 6 ≤ S.ncard := by omega
    have hcomp_le : numComponents blowupC5 S ≤ Sᶜ.ncard := by
      unfold numComponents
      rw [Set.ncard_def]
      exact Nat.card_le_card_of_surjective
        (blowupC5.induce Sᶜ).connectedComponentMk
        (fun c => c.ind (fun v => ⟨v, rfl⟩))
    have hcompl_card : S.ncard + Sᶜ.ncard = 10 := by
      have h1 := Set.ncard_add_ncard_compl S
      have h2 : Nat.card (ZMod 5 × Bool) = 10 := by
        rw [Nat.card_eq_fintype_card]; decide
      omega
    have hnc4 : numComponents blowupC5 S ≤ 4 := by omega
    have h1 : (numComponents blowupC5 S : ℝ) ≤ 4 := by exact_mod_cast hnc4
    have h2 : (6 : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hS6
    linarith
  · by_cases hge4 : 4 ≤ A.card
    · exfalso
      have hAc_le1 : Aᶜ.card ≤ 1 := by
        have := Finset.card_compl A
        simp only [ZMod.card] at this
        omega
      have hsub : Subsingleton (blowupC5.induce Sᶜ).ConnectedComponent := by
        refine ⟨fun c d => ?_⟩
        induction c using ConnectedComponent.ind with | _ u =>
        induction d using ConnectedComponent.ind with | _ v =>
        apply ConnectedComponent.sound
        have hpair : ∀ x y : ZMod 5, x ≠ y → x ∈ A ∨ y ∈ A := by
          intro x y hxy
          by_contra h
          push Not at h
          have h2 : ({x, y} : Finset (ZMod 5)) ⊆ Aᶜ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> simp [h]
          have := Finset.card_le_card h2
          rw [Finset.card_pair hxy] at this
          omega
        rcases zmod5_cases (v.1.1 - u.1.1) with h0 | h1 | h2 | h3 | h4
        · have heq : v.1.1 = u.1.1 := sub_eq_zero.mp h0
          have hor : u.1.1 + 1 ∈ A ∨ u.1.1 - 1 ∈ A := hpair _ _ (zmod5_add_one_ne_sub_one u.1.1)
          rcases hor with hp | hm
          · exact blowupC5_same_fiber_reach (Or.inr (by ring)) ((hA_mem _).mp hp) rfl heq
          · exact blowupC5_same_fiber_reach (Or.inl (by ring)) ((hA_mem _).mp hm) rfl heq
        · exact blowupC5_fiber_reach (Or.inr h1) rfl rfl
        · have hv_eq : v.1.1 = u.1.1 + 2 := by linear_combination h2
          by_cases hm1 : u.1.1 + 1 ∈ A
          · exact blowupC5_two_step_reach (Or.inr (by ring))
              (Or.inr (by linear_combination hv_eq)) ((hA_mem _).mp hm1) rfl rfl
          · have hp1 : u.1.1 - 1 ∈ A :=
              (hpair (u.1.1 + 1) (u.1.1 - 1) (zmod5_add_one_ne_sub_one _)).resolve_left hm1
            have hne2 : u.1.1 + 1 ≠ u.1.1 + 3 := zmod5_add_ne _ 1 3 (by decide)
            have hp2 : u.1.1 + 3 ∈ A :=
              (hpair (u.1.1 + 1) (u.1.1 + 3) hne2).resolve_left hm1
            have hstep2 : (u.1.1 - 1) - (u.1.1 + 3) = 1 := by
              linear_combination -zmod5_five_eq_zero
            have hstep3 : (u.1.1 + 3) - v.1.1 = 1 := by linear_combination -hv_eq
            exact blowupC5_three_step_reach (Or.inl (by ring)) (Or.inl hstep2) (Or.inl hstep3)
              ((hA_mem _).mp hp1) ((hA_mem _).mp hp2) rfl rfl
        · have hv_eq : v.1.1 = u.1.1 + 3 := by linear_combination h3
          by_cases hm1 : u.1.1 + 4 ∈ A
          · have hstep1 : u.1.1 - (u.1.1 + 4) = 1 := by linear_combination -zmod5_five_eq_zero
            have hstep2 : (u.1.1 + 4) - v.1.1 = 1 := by linear_combination -hv_eq
            exact blowupC5_two_step_reach (Or.inl hstep1) (Or.inl hstep2)
              ((hA_mem _).mp hm1) rfl rfl
          · have hne1 : u.1.1 + 4 ≠ u.1.1 + 1 := zmod5_add_ne _ 4 1 (by decide)
            have hp1 : u.1.1 + 1 ∈ A := (hpair _ _ hne1).resolve_left hm1
            have hne2 : u.1.1 + 4 ≠ u.1.1 + 2 := zmod5_add_ne _ 4 2 (by decide)
            have hp2 : u.1.1 + 2 ∈ A := (hpair _ _ hne2).resolve_left hm1
            have hstep3 : v.1.1 - (u.1.1 + 2) = 1 := by linear_combination hv_eq
            exact blowupC5_three_step_reach (Or.inr (by ring)) (Or.inr (by ring)) (Or.inr hstep3)
              ((hA_mem _).mp hp1) ((hA_mem _).mp hp2) rfl rfl
        · have hsub1 : u.1.1 - v.1.1 = 1 := by linear_combination -h4 - zmod5_five_eq_zero
          exact blowupC5_fiber_reach (Or.inl hsub1) rfl rfl
      have hle1 : numComponents blowupC5 S ≤ 1 :=
        Finite.card_le_one_iff_subsingleton.mpr hsub
      omega
    · have hA3 : A.card = 3 := by omega
      have hS4 : 4 ≤ S.ncard := by omega
      have hAc2 : Aᶜ.card = 2 := by
        have := Finset.card_compl A
        simp only [ZMod.card] at this
        omega
      rcases Finset.card_eq_two.mp hAc2 with ⟨y, z, hyz, hAc_eq⟩
      have hmemA : ∀ a : ZMod 5, a ∈ A ↔ a ≠ y ∧ a ≠ z := by
        intro a
        have : a ∉ Aᶜ ↔ a ≠ y ∧ a ≠ z := by simp [hAc_eq]
        simpa using this
      have h_arc : ∀ w : ZMod 5, (∀ a : ZMod 5, a ∈ A ↔ a ≠ w ∧ a ≠ w + 1) → False := by
        intro w hw
        have h2 : w + 2 ∈ A := (hw _).mpr
          ⟨by simpa using zmod5_add_ne w 2 0 (by decide), zmod5_add_ne w 2 1 (by decide)⟩
        have h3 : w + 3 ∈ A := (hw _).mpr
          ⟨by simpa using zmod5_add_ne w 3 0 (by decide), zmod5_add_ne w 3 1 (by decide)⟩
        rcases (hA_mem _).mp h3 with ⟨b3, hb3⟩
        let v3 : ↑Sᶜ := ⟨(w + 3, b3), hb3⟩
        have hreach_v3 : ∀ u : ↑Sᶜ, (blowupC5.induce Sᶜ).Reachable u v3 := by
          intro u
          have huA : u.1.1 ∈ A := (hA_mem _).mpr ⟨u.1.2, u.2⟩
          have ⟨hny, hnz⟩ := (hw u.1.1).mp huA
          rcases zmod5_cases (u.1.1 - w) with c0 | c1 | c2 | c3 | c4
          · exact False.elim (hny (sub_eq_zero.mp c0))
          · exact False.elim (hnz (by linear_combination c1))
          · have hu2 : u.1.1 = w + 2 := by linear_combination c2
            exact blowupC5_fiber_reach (Or.inr (by ring)) hu2 rfl
          · have hu3 : u.1.1 = w + 3 := by linear_combination c3
            exact blowupC5_same_fiber_reach (Or.inl (by ring)) ((hA_mem _).mp h2) hu3 rfl
          · have hu4 : u.1.1 = w + 4 := by linear_combination c4
            exact blowupC5_fiber_reach (Or.inl (by ring)) hu4 rfl
        have hsub : Subsingleton (blowupC5.induce Sᶜ).ConnectedComponent := by
          refine ⟨fun c d => ?_⟩
          induction c using ConnectedComponent.ind with | _ u =>
          induction d using ConnectedComponent.ind with | _ v =>
          exact ConnectedComponent.sound ((hreach_v3 u).trans (hreach_v3 v).symm)
        have hle1 : numComponents blowupC5 S ≤ 1 :=
          Finite.card_le_one_iff_subsingleton.mpr hsub
        omega
      have h_sep : ∀ w : ZMod 5, (∀ a : ZMod 5, a ∈ A ↔ a ≠ w ∧ a ≠ w + 2) →
          numComponents blowupC5 S ≤ 3 := by
        intro w hw
        have h3 : w + 3 ∈ A := (hw _).mpr
          ⟨by simpa using zmod5_add_ne w 3 0 (by decide), zmod5_add_ne w 3 2 (by decide)⟩
        have h4 : w + 4 ∈ A := (hw _).mpr
          ⟨by simpa using zmod5_add_ne w 4 0 (by decide), zmod5_add_ne w 4 2 (by decide)⟩
        rcases (hA_mem _).mp h3 with ⟨b3, hb3⟩
        let v3 : ↑Sᶜ := ⟨(w + 3, b3), hb3⟩
        let c0 := (blowupC5.induce Sᶜ).connectedComponentMk v3
        let f : Fin 3 → (blowupC5.induce Sᶜ).ConnectedComponent := fun i =>
          if i = 0 then c0
          else if i = 1 then
            if h : (w + 1, false) ∉ S then
              (blowupC5.induce Sᶜ).connectedComponentMk ⟨(w + 1, false), h⟩
            else c0
          else
            if h : (w + 1, true) ∉ S then
              (blowupC5.induce Sᶜ).connectedComponentMk ⟨(w + 1, true), h⟩
            else c0
        have hsurj : Function.Surjective f := by
          intro c
          induction c using ConnectedComponent.ind with | _ u =>
          have huA : u.1.1 ∈ A := (hA_mem _).mpr ⟨u.1.2, u.2⟩
          have ⟨hny, hnz⟩ := (hw u.1.1).mp huA
          rcases zmod5_cases (u.1.1 - w) with c0' | c1' | c2' | c3' | c4'
          · exact False.elim (hny (sub_eq_zero.mp c0'))
          · have hu1 : u.1.1 = w + 1 := by linear_combination c1'
            cases hb : u.1.2
            · refine ⟨1, ?_⟩
              have hu_eq : u.1 = (w + 1, false) := Prod.ext hu1 hb
              have hmem : (w + 1, false) ∉ S := hu_eq ▸ u.2
              simp only [f, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
              split_ifs
              congr 1; exact Subtype.ext hu_eq.symm
            · refine ⟨2, ?_⟩
              have hu_eq : u.1 = (w + 1, true) := Prod.ext hu1 hb
              have hmem : (w + 1, true) ∉ S := hu_eq ▸ u.2
              simp only [f, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
                ↓reduceIte]
              split_ifs
              congr 1; exact Subtype.ext hu_eq.symm
          · exact False.elim (hnz (by linear_combination c2'))
          · refine ⟨0, ?_⟩
            simp only [f, ↓reduceIte, c0]
            have hu3 : u.1.1 = w + 3 := by linear_combination c3'
            exact (ConnectedComponent.sound
              (blowupC5_same_fiber_reach (Or.inr (by ring)) ((hA_mem _).mp h4) hu3 rfl)).symm
          · refine ⟨0, ?_⟩
            simp only [f, ↓reduceIte, c0]
            have hu4 : u.1.1 = w + 4 := by linear_combination c4'
            exact (ConnectedComponent.sound
              (blowupC5_fiber_reach (Or.inl (by ring)) hu4 rfl)).symm
        unfold numComponents
        calc Nat.card (blowupC5.induce Sᶜ).ConnectedComponent
            ≤ Nat.card (Fin 3) := Nat.card_le_card_of_surjective f hsurj
          _ = 3 := by simp
      have hnc3 : numComponents blowupC5 S ≤ 3 := by
        rcases zmod5_cases (z - y) with h0 | h1 | h2 | h3 | h4
        · exact False.elim (hyz (sub_eq_zero.mp h0).symm)
        · have hz : z = y + 1 := by linear_combination h1
          exact False.elim (h_arc y (by simpa [hz] using hmemA))
        · have hz : z = y + 2 := by linear_combination h2
          exact h_sep y (by simpa [hz] using hmemA)
        · have hy : y = z + 2 := by linear_combination -h3 - zmod5_five_eq_zero
          exact h_sep z (by intro a; rw [hmemA, hy, and_comm])
        · have hy : y = z + 1 := by linear_combination -h4 - zmod5_five_eq_zero
          exact False.elim (h_arc z (by intro a; rw [hmemA, hy, and_comm]))
      have h1 : (numComponents blowupC5 S : ℝ) ≤ 3 := by exact_mod_cast hnc3
      have h2 : (4 : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hS4
      linarith

private lemma blowupC5_not_isTough_gt {t' : ℝ} (ht' : 4 / 3 < t') :
    ¬ IsTough blowupC5 t' := by
  intro htough
  let S : Set (ZMod 5 × Bool) := {(1, false), (1, true), (4, false), (4, true)}
  have hS_card : S.ncard ≤ 4 := by
    rw [Set.ncard_eq_toFinset_card']
    have : S.toFinset = {(1, false), (1, true), (4, false), (4, true)} := by
      ext x; simp [S]
    rw [this]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  have hv0 : (0, false) ∉ S := by simp [S]; decide
  have hv1 : (0, true) ∉ S := by simp [S]; decide
  have hv2 : (2, false) ∉ S := by simp [S]; decide
  let u0 : ↑Sᶜ := ⟨(0, false), hv0⟩
  let u1 : ↑Sᶜ := ⟨(0, true), hv1⟩
  let u2 : ↑Sᶜ := ⟨(2, false), hv2⟩
  have hiso0 : ∀ z : ↑Sᶜ, ¬ (blowupC5.induce Sᶜ).Adj u0 z := by
    intro ⟨⟨a, b⟩, hmem⟩ hadj
    change (0 - a = 1 ∨ a - 0 = 1) at hadj
    rcases hadj with h | h
    · have ha : a = 4 := by linear_combination -h - zmod5_five_eq_zero
      cases b <;> exact hmem (by simp [S, ha])
    · have ha : a = 1 := by linear_combination h
      cases b <;> exact hmem (by simp [S, ha])
  have hiso1 : ∀ z : ↑Sᶜ, ¬ (blowupC5.induce Sᶜ).Adj u1 z := by
    intro ⟨⟨a, b⟩, hmem⟩ hadj
    change (0 - a = 1 ∨ a - 0 = 1) at hadj
    rcases hadj with h | h
    · have ha : a = 4 := by linear_combination -h - zmod5_five_eq_zero
      cases b <;> exact hmem (by simp [S, ha])
    · have ha : a = 1 := by linear_combination h
      cases b <;> exact hmem (by simp [S, ha])
  let c0 := (blowupC5.induce Sᶜ).connectedComponentMk u0
  let c1 := (blowupC5.induce Sᶜ).connectedComponentMk u1
  let c2 := (blowupC5.induce Sᶜ).connectedComponentMk u2
  have h01 : c0 ≠ c1 := by
    intro h; have := reachable_of_isolated hiso0 (ConnectedComponent.exact h)
    simp [u0, u1] at this
  have h02 : c0 ≠ c2 := by
    intro h; have := congrArg (fun x => x.1.1) (reachable_of_isolated hiso0 (ConnectedComponent.exact h))
    have : (0 : ZMod 5) = 2 := this
    revert this; decide
  have h12 : c1 ≠ c2 := by
    intro h; have := congrArg (fun x => x.1.1) (reachable_of_isolated hiso1 (ConnectedComponent.exact h))
    have : (0 : ZMod 5) = 2 := this
    revert this; decide
  let g : Fin 3 → (blowupC5.induce Sᶜ).ConnectedComponent := ![c0, c1, c2]
  have hinj : Function.Injective g := by
    intro p q hpq
    match p, q with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (h01 hpq)
    | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (h02 hpq)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (h01 hpq.symm)
    | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (h12 hpq)
    | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (h02 hpq.symm)
    | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (h12 hpq.symm)
  have hnc3 : 3 ≤ numComponents blowupC5 S := by
    unfold numComponents
    calc 3 = Nat.card (Fin 3) := by simp
      _ ≤ Nat.card (blowupC5.induce Sᶜ).ConnectedComponent :=
          Nat.card_le_card_of_injective g hinj
  have hineq := htough S (by omega)
  have h1 : (3 : ℝ) ≤ (numComponents blowupC5 S : ℝ) := by exact_mod_cast hnc3
  have h2 : (S.ncard : ℝ) ≤ 4 := by exact_mod_cast hS_card
  nlinarith

private lemma blowupC5_deleteEdge_not_isTough_step (a : ZMod 5) (i j : Bool) :
    ¬ IsTough (blowupC5.deleteEdges {s((a, i), (a + 1, j))}) (4 / 3) := by
  intro htough
  let e : Sym2 (ZMod 5 × Bool) := s((a, i), (a + 1, j))
  let H := blowupC5.deleteEdges {e}
  change IsTough H (4 / 3) at htough
  let S : Set (ZMod 5 × Bool) :=
    {(a + 2, false), (a + 2, true), (a + 4, false), (a + 4, true), (a + 1, !j)}
  have hS_card : S.ncard ≤ 5 := by
    rw [Set.ncard_eq_toFinset_card']
    have : S.toFinset = {(a + 2, false), (a + 2, true), (a + 4, false), (a + 4, true), (a + 1, !j)} := by
      ext x; simp [S]
    rw [this]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))))
  have h01 : a ≠ a + 1 := by simpa using zmod5_add_ne a 0 1 (by decide)
  have h02 : a ≠ a + 2 := by simpa using zmod5_add_ne a 0 2 (by decide)
  have h03 : a ≠ a + 3 := by simpa using zmod5_add_ne a 0 3 (by decide)
  have h04 : a ≠ a + 4 := by simpa using zmod5_add_ne a 0 4 (by decide)
  have h12 : a + 1 ≠ a + 2 := zmod5_add_ne a 1 2 (by decide)
  have h14 : a + 1 ≠ a + 4 := zmod5_add_ne a 1 4 (by decide)
  have h31 : a + 3 ≠ a + 1 := zmod5_add_ne a 3 1 (by decide)
  have h32 : a + 3 ≠ a + 2 := zmod5_add_ne a 3 2 (by decide)
  have h34 : a + 3 ≠ a + 4 := zmod5_add_ne a 3 4 (by decide)
  have hv0 : (a, i) ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
    exact ⟨fun h => h02 h.1, fun h => h02 h.1, fun h => h04 h.1, fun h => h04 h.1,
      fun h => h01 h.1⟩
  have hv1 : (a + 1, j) ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
    exact ⟨fun h => h12 h.1, fun h => h12 h.1, fun h => h14 h.1, fun h => h14 h.1,
      fun h => by cases j <;> simp at h⟩
  have hv2 : (a + 3, false) ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
    exact ⟨fun h => h32 h.1, fun h => h32 h.1, fun h => h34 h.1, fun h => h34 h.1,
      fun h => h31 h.1⟩
  have hv3 : (a + 3, true) ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
    exact ⟨fun h => h32 h.1, fun h => h32 h.1, fun h => h34 h.1, fun h => h34 h.1,
      fun h => h31 h.1⟩
  let u0 : ↑Sᶜ := ⟨(a, i), hv0⟩
  let u1 : ↑Sᶜ := ⟨(a + 1, j), hv1⟩
  let u2 : ↑Sᶜ := ⟨(a + 3, false), hv2⟩
  let u3 : ↑Sᶜ := ⟨(a + 3, true), hv3⟩
  have hiso0 : ∀ z : ↑Sᶜ, ¬ (H.induce Sᶜ).Adj u0 z := by
    intro ⟨⟨c, k⟩, hmem⟩ hadj
    simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
    rcases hadj with ⟨hadj0, hne_e⟩
    rcases hadj0 with h | h
    · have hc : c = a + 4 := by
        change a - c = 1 at h
        linear_combination -h - zmod5_five_eq_zero
      cases k <;> exact hmem (by simp [S, hc])
    · have hc : c = a + 1 := by
        change c - a = 1 at h
        linear_combination h
      by_cases hk : k = j
      · exact hne_e (by simp [u0, e, hc, hk])
      · have hk' : k = !j := by cases k <;> cases j <;> simp_all
        exact hmem (by simp [S, hc, hk'])
  have hiso2 : ∀ z : ↑Sᶜ, ¬ (H.induce Sᶜ).Adj u2 z := by
    intro ⟨⟨c, k⟩, hmem⟩ hadj
    simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj] at hadj
    rcases hadj.1 with h | h
    · have hc : c = a + 2 := by
        change (a + 3) - c = 1 at h
        linear_combination -h
      cases k <;> exact hmem (by simp [S, hc])
    · have hc : c = a + 4 := by
        change c - (a + 3) = 1 at h
        linear_combination h
      cases k <;> exact hmem (by simp [S, hc])
  have hiso3 : ∀ z : ↑Sᶜ, ¬ (H.induce Sᶜ).Adj u3 z := by
    intro ⟨⟨c, k⟩, hmem⟩ hadj
    simp only [SimpleGraph.induce_adj, H, SimpleGraph.deleteEdges_adj] at hadj
    rcases hadj.1 with h | h
    · have hc : c = a + 2 := by
        change (a + 3) - c = 1 at h
        linear_combination -h
      cases k <;> exact hmem (by simp [S, hc])
    · have hc : c = a + 4 := by
        change c - (a + 3) = 1 at h
        linear_combination h
      cases k <;> exact hmem (by simp [S, hc])
  let c0 := (H.induce Sᶜ).connectedComponentMk u0
  let c1 := (H.induce Sᶜ).connectedComponentMk u1
  let c2 := (H.induce Sᶜ).connectedComponentMk u2
  let c3 := (H.induce Sᶜ).connectedComponentMk u3
  have hc01 : c0 ≠ c1 := fun h => h01 (congrArg (fun x => x.1.1) (reachable_of_isolated hiso0 (ConnectedComponent.exact h)))
  have hc02 : c0 ≠ c2 := fun h => h03 (congrArg (fun x => x.1.1) (reachable_of_isolated hiso0 (ConnectedComponent.exact h)))
  have hc03 : c0 ≠ c3 := fun h => h03 (congrArg (fun x => x.1.1) (reachable_of_isolated hiso0 (ConnectedComponent.exact h)))
  have hc21 : c2 ≠ c1 := fun h => h31 (congrArg (fun x => x.1.1) (reachable_of_isolated hiso2 (ConnectedComponent.exact h)))
  have hc23 : c2 ≠ c3 := by
    intro h; have := reachable_of_isolated hiso2 (ConnectedComponent.exact h)
    simp [u2, u3] at this
  have hc31 : c3 ≠ c1 := fun h => h31 (congrArg (fun x => x.1.1) (reachable_of_isolated hiso3 (ConnectedComponent.exact h)))
  let g : Fin 4 → (H.induce Sᶜ).ConnectedComponent := ![c0, c1, c2, c3]
  have hinj : Function.Injective g := by
    intro p q hpq
    match p, q with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (hc01 hpq)
    | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (hc02 hpq)
    | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (hc03 hpq)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (hc01 hpq.symm)
    | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (hc21 hpq.symm)
    | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (hc31 hpq.symm)
    | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (hc02 hpq.symm)
    | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (hc21 hpq)
    | ⟨2, _⟩, ⟨3, _⟩ => exact False.elim (hc23 hpq)
    | ⟨3, _⟩, ⟨0, _⟩ => exact False.elim (hc03 hpq.symm)
    | ⟨3, _⟩, ⟨1, _⟩ => exact False.elim (hc31 hpq)
    | ⟨3, _⟩, ⟨2, _⟩ => exact False.elim (hc23 hpq.symm)
  have hnc4 : 4 ≤ numComponents H S := by
    unfold numComponents
    calc 4 = Nat.card (Fin 4) := by simp
      _ ≤ Nat.card (H.induce Sᶜ).ConnectedComponent :=
          Nat.card_le_card_of_injective g hinj
  have hineq := htough S (by omega)
  have h1 : (4 : ℝ) ≤ (numComponents H S : ℝ) := by exact_mod_cast hnc4
  have h2 : (S.ncard : ℝ) ≤ 5 := by exact_mod_cast hS_card
  nlinarith

private lemma blowupC5_isMinimallyTough : IsMinimallyTough blowupC5 (4 / 3) := by
  refine ⟨⟨blowupC5_isTough, fun t' ht' => blowupC5_not_isTough_gt ht'⟩, ?_⟩
  intro e he
  induction e using Sym2.ind with | _ u v =>
  rcases u with ⟨a, i⟩
  rcases v with ⟨b, j⟩
  rw [SimpleGraph.mem_edgeSet] at he
  rcases he with h | h
  · have ha : a = b + 1 := by
      change a - b = 1 at h
      linear_combination h
    rw [ha, Sym2.eq_swap]
    exact blowupC5_deleteEdge_not_isTough_step b j i
  · have hb : b = a + 1 := by
      change b - a = 1 at h
      linear_combination h
    rw [hb]
    exact blowupC5_deleteEdge_not_isTough_step a i j

theorem generalized_kriesell_conjecture_false :
    ¬ ∀ t : ℝ, 0 < t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsMinimallyTough G t → ∃ v, G.degree v = ⌈2 * t⌉₊ := by
  intro hall
  rcases hall (4 / 3) (by norm_num) (ZMod 5 × Bool) blowupC5 blowupC5_isMinimallyTough with ⟨v, hv⟩
  have hceil : ⌈2 * ((4 : ℝ) / 3)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    constructor <;> norm_num
  rw [blowupC5_degree v, hceil] at hv
  omega

/-! ### Part 2: Katona–Soltész–Varga Theorem 1.7 -/

/-! #### Block A: Connected components under single-edge deletion -/

private lemma numComponents_pos_of_nonempty {W : Type*} [Fintype W]
    (G : SimpleGraph W) (S : Set W) (h : Sᶜ.Nonempty) :
    1 ≤ numComponents G S := by
  classical
  rcases h with ⟨v, hv⟩
  unfold numComponents
  have : Nonempty (G.induce Sᶜ).ConnectedComponent := ⟨(G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_pos

private lemma numComponents_eq_one_of_tough_le_one {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hT : IsTough G 1) {S : Set W}
    (hS : S.ncard ≤ 1) (hne : Sᶜ.Nonempty) :
    numComponents G S = 1 := by
  have hpos := numComponents_pos_of_nonempty G S hne
  by_contra hne1
  have hgt : 1 < numComponents G S := by omega
  have hineq := hT S hgt
  rw [one_mul] at hineq
  have hle : numComponents G S ≤ S.ncard := by exact_mod_cast hineq
  omega

private lemma isTough_top_aux {W : Type*} (t : ℝ) : IsTough (⊤ : SimpleGraph W) t := by
  intro S hS
  exfalso
  have hsub : Subsingleton ((⊤ : SimpleGraph W).induce Sᶜ).ConnectedComponent := by
    refine ⟨fun c d => ?_⟩
    induction c using ConnectedComponent.ind with | _ v =>
    induction d using ConnectedComponent.ind with | _ w =>
    by_cases hvw : v = w
    · rw [hvw]
    · exact ConnectedComponent.sound
        (SimpleGraph.Adj.reachable (by simpa [Subtype.ext_iff] using hvw))
  have hle : numComponents (⊤ : SimpleGraph W) S ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr hsub
  omega

private lemma exists_nonadj_of_hasToughness {W : Type*} {G : SimpleGraph W} {t : ℝ}
    (h : HasToughness G t) : ∃ u v : W, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra hall
  push Not at hall
  have htop : G = ⊤ := by
    ext u v
    simp only [SimpleGraph.top_adj]
    exact ⟨fun hadj => G.ne_of_adj hadj, fun hne => hall u v hne⟩
  exact h.2 (t + 1) (lt_add_one t) (htop ▸ isTough_top_aux (t + 1))

private lemma deleteEdge_reachable_or {W : Type*} {H : SimpleGraph W} {u v x y : W}
    (hr : H.Reachable x y) :
    (H.deleteEdges {s(u, v)}).Reachable x y ∨
    ((H.deleteEdges {s(u, v)}).Reachable x u ∧ (H.deleteEdges {s(u, v)}).Reachable v y) ∨
    ((H.deleteEdges {s(u, v)}).Reachable x v ∧ (H.deleteEdges {s(u, v)}).Reachable u y) := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => exact Or.inl SimpleGraph.Reachable.rfl
  | @cons a b c hadj _ ih =>
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, hbc⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, hvc⟩)
        · exact Or.inl huc
      · rcases ih with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, hbc⟩)
        · exact Or.inl hvc
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, huc⟩)
    · have hadj' : (H.deleteEdges {s(u, v)}).Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hadj, he⟩
      rcases ih with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
      · exact Or.inl (hadj'.reachable.trans hbc)
      · exact Or.inr (Or.inl ⟨hadj'.reachable.trans hbu, hvc⟩)
      · exact Or.inr (Or.inr ⟨hadj'.reachable.trans hbv, huc⟩)

private lemma induce_deleteEdge_eq_of_mem {W : Type*} {G : SimpleGraph W} {u v : W} {S : Set W}
    (h : u ∈ S ∨ v ∈ S) :
    (G.deleteEdges {s(u, v)}).induce Sᶜ = G.induce Sᶜ := by
  ext x y
  simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    and_iff_left_iff_imp]
  intro _ heq
  rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases h with hu | hv
    · exact x.2 (hx.symm ▸ hu)
    · exact y.2 (hy.symm ▸ hv)
  · rcases h with hu | hv
    · exact y.2 (hy.symm ▸ hu)
    · exact x.2 (hx.symm ▸ hv)

private lemma induce_deleteEdge_eq_deleteEdge_induce {W : Type*} {G : SimpleGraph W}
    {u v : W} {S : Set W} (hu : u ∉ S) (hv : v ∉ S) :
    (G.deleteEdges {s(u, v)}).induce Sᶜ =
      (G.induce Sᶜ).deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)} := by
  ext x y
  simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hadj, hne⟩
    refine ⟨hadj, fun heq => hne ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [congrArg Subtype.val hx, congrArg Subtype.val hy]
    · rw [congrArg Subtype.val hx, congrArg Subtype.val hy, Sym2.eq_swap]
  · rintro ⟨hadj, hne⟩
    refine ⟨hadj, fun heq => hne ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hx' : x = ⟨u, hu⟩ := Subtype.ext hx
      have hy' : y = ⟨v, hv⟩ := Subtype.ext hy
      rw [hx', hy']
    · have hx' : x = ⟨v, hv⟩ := Subtype.ext hx
      have hy' : y = ⟨u, hu⟩ := Subtype.ext hy
      rw [hx', hy', Sym2.eq_swap]

private lemma numComponents_deleteEdge_eq_of_reachable {W : Type*}
    {G : SimpleGraph W} {u v : W} {S : Set W} (hu : u ∉ S) (hv : v ∉ S)
    (hr : ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    numComponents (G.deleteEdges {s(u, v)}) S = numComponents G S := by
  unfold numComponents
  have hle : (G.deleteEdges {s(u, v)}).induce Sᶜ ≤ G.induce Sᶜ :=
    fun _ _ h => h.1
  have hr_iff : ∀ x y : ↑Sᶜ,
      ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable x y ↔ (G.induce Sᶜ).Reachable x y := by
    intro x y
    constructor
    · exact fun h => h.mono hle
    · intro hxy
      rw [induce_deleteEdge_eq_deleteEdge_induce hu hv] at hr ⊢
      rcases deleteEdge_reachable_or (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1
      · exact (h1.trans hr).trans h2
      · exact (h1.trans hr.symm).trans h2
  refine Nat.card_congr ?_
  refine
    { toFun := ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
      invFun := ConnectedComponent.lift
        (fun x => ((G.deleteEdges {s(u, v)}).induce Sᶜ).connectedComponentMk x)
        (fun x y p _ => ConnectedComponent.sound ((hr_iff x y).mpr p.reachable))
      left_inv := fun c => by
        induction c using ConnectedComponent.ind with | _ x => rfl
      right_inv := fun c => by
        induction c using ConnectedComponent.ind with | _ x => rfl }

private lemma numComponents_deleteEdge_le_succ {W : Type*} [Fintype W]
    (G : SimpleGraph W) (u v : W) (S : Set W) :
    numComponents (G.deleteEdges {s(u, v)}) S ≤ numComponents G S + 1 := by
  classical
  by_cases huv : u ∈ S ∨ v ∈ S
  · unfold numComponents
    rw [induce_deleteEdge_eq_of_mem huv]
    omega
  · push Not at huv
    rcases huv with ⟨hu, hv⟩
    let H := G.induce Sᶜ
    let H' := (G.deleteEdges {s(u, v)}).induce Sᶜ
    have hle : H' ≤ H := fun _ _ h => h.1
    let u' : ↑Sᶜ := ⟨u, hu⟩
    let v' : ↑Sᶜ := ⟨v, hv⟩
    let cv : H'.ConnectedComponent := H'.connectedComponentMk v'
    let π : H'.ConnectedComponent → H.ConnectedComponent :=
      ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
    have hinj : Set.InjOn π (↑(Finset.univ.erase cv)) := by
      intro c1 hc1 c2 hc2 hpi
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.coe_univ, Set.mem_univ,
        Set.mem_singleton_iff, true_and] at hc1 hc2
      induction c1 using ConnectedComponent.ind with | _ x =>
      induction c2 using ConnectedComponent.ind with | _ y =>
      have hxy : H.Reachable x y := ConnectedComponent.exact hpi
      have hH'_eq : H' = H.deleteEdges {s(u', v')} :=
        induce_deleteEdge_eq_deleteEdge_induce hu hv
      have hor := deleteEdge_reachable_or (u := u') (v := v') hxy
      rw [← hH'_eq] at hor
      rcases hor with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ConnectedComponent.sound h1
      · exact False.elim (hc2 (ConnectedComponent.sound h2.symm))
      · exact False.elim (hc1 (ConnectedComponent.sound h1))
    have hcard_le : (Finset.univ.erase cv).card ≤ Fintype.card H.ConnectedComponent := by
      calc (Finset.univ.erase cv).card
          = ((Finset.univ.erase cv).image π).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card H.ConnectedComponent := Finset.card_le_univ _
    have herase : (Finset.univ.erase cv).card = Fintype.card H'.ConnectedComponent - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ cv), Finset.card_univ]
    unfold numComponents
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    change Fintype.card H'.ConnectedComponent ≤ Fintype.card H.ConnectedComponent + 1
    omega

private lemma no_bridge_of_isTough_one {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hT : IsTough G 1) (hn : 3 ≤ Fintype.card W)
    {u v : W} (huv : G.Adj u v) :
    numComponents (G.deleteEdges {s(u, v)}) ∅ = 1 := by
  classical
  have hne_empty : (∅ : Set W)ᶜ.Nonempty := by
    have hpos : 0 < Fintype.card W := by omega
    rcases Fintype.card_pos_iff.mp hpos with ⟨w⟩
    exact ⟨w, Set.notMem_empty w⟩
  have hG1 : numComponents G ∅ = 1 :=
    numComponents_eq_one_of_tough_le_one hT (by simp) hne_empty
  have hpos := numComponents_pos_of_nonempty (G.deleteEdges {s(u, v)}) ∅ hne_empty
  have hle2 : numComponents (G.deleteEdges {s(u, v)}) ∅ ≤ 2 := by
    have := numComponents_deleteEdge_le_succ G u v ∅
    omega
  by_contra hne1
  have h2 : numComponents (G.deleteEdges {s(u, v)}) ∅ = 2 := by omega
  let H' := (G.deleteEdges {s(u, v)}).induce (∅ : Set W)ᶜ
  let u' : ↑(∅ : Set W)ᶜ := ⟨u, Set.notMem_empty u⟩
  let v' : ↑(∅ : Set W)ᶜ := ⟨v, Set.notMem_empty v⟩
  have hnotreach : ¬ H'.Reachable u' v' := by
    intro hr
    have heq := numComponents_deleteEdge_eq_of_reachable (S := ∅)
      (Set.notMem_empty u) (Set.notMem_empty v) hr
    omega
  have hmem_or : ∀ w : ↑(∅ : Set W)ᶜ, H'.Reachable w u' ∨ H'.Reachable w v' := by
    intro w
    have hsub : Subsingleton (G.induce (∅ : Set W)ᶜ).ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp (by simpa [numComponents] using hG1.le)
    have hwu : (G.induce (∅ : Set W)ᶜ).Reachable w u' :=
      ConnectedComponent.exact (Subsingleton.elim _ _)
    have hH'_eq : H' = (G.induce (∅ : Set W)ᶜ).deleteEdges {s(u', v')} :=
      induce_deleteEdge_eq_deleteEdge_induce (Set.notMem_empty u) (Set.notMem_empty v)
    have hor := deleteEdge_reachable_or (u := u') (v := v') hwu
    rw [← hH'_eq] at hor
    rcases hor with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr h1
  -- Since card W >= 3, there exists w distinct from u and v
  have hex_w : ∃ w : W, w ≠ u ∧ w ≠ v := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset W) ⊆ {u, v} := by
      intro x _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr (h x hxu)
    have := Finset.card_le_card hsub
    have hpair : ({u, v} : Finset W).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  rcases hex_w with ⟨w, hwu, hwv⟩
  let w' : ↑(∅ : Set W)ᶜ := ⟨w, Set.notMem_empty w⟩
  -- Helper: if w reaches a without touching b, deleting a disconnects w from b in G!
  have hcut : ∀ (a b : W), a ≠ b → w ≠ a → w ≠ b →
      H'.Reachable w' ⟨a, Set.notMem_empty a⟩ →
      ¬ H'.Reachable ⟨a, Set.notMem_empty a⟩ ⟨b, Set.notMem_empty b⟩ →
      s(a, b) = s(u, v) → False := by
    intro a b hab hwa hwb hreach_wa hnr_ab hsab
    have hne_a : ({a} : Set W)ᶜ.Nonempty := ⟨b, by simp [hab.symm]⟩
    have hG_a : numComponents G {a} = 1 :=
      numComponents_eq_one_of_tough_le_one hT (by simp) hne_a
    have hsub : Subsingleton (G.induce ({a} : Set W)ᶜ).ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp (by simpa [numComponents] using hG_a.le)
    have hreach_wb_in_Ga : (G.induce ({a} : Set W)ᶜ).Reachable ⟨w, by simp [hwa]⟩ ⟨b, by simp [hab.symm]⟩ :=
      ConnectedComponent.exact (Subsingleton.elim _ _)
    -- Lift walk in G - {a} to a walk in H' = G - {s(u,v)} (since no vertex is a, no edge is s(a,b) = s(u,v)!)
    have hlift_gen : ∀ {x₀ y₀ : ↑({a} : Set W)ᶜ}, (G.induce ({a} : Set W)ᶜ).Reachable x₀ y₀ →
        H'.Reachable ⟨x₀.1, Set.notMem_empty _⟩ ⟨y₀.1, Set.notMem_empty _⟩ := by
      intro x₀ y₀ hr
      rcases hr with ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.rfl
      | @cons x y z hadj _ ih =>
        have hxa : x.1 ≠ a := x.2
        have hya : y.1 ≠ a := y.2
        have hne_e : s(x.1, y.1) ≠ s(u, v) := by
          rw [← hsab]
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨_, hy⟩
          · exact hxa hx
          · exact hya hy
        have hadj' : H'.Adj ⟨x.1, Set.notMem_empty _⟩ ⟨y.1, Set.notMem_empty _⟩ :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne_e⟩
        exact hadj'.reachable.trans ih
    have hlift : H'.Reachable w' ⟨b, Set.notMem_empty b⟩ := hlift_gen hreach_wb_in_Ga
    exact hnr_ab (hreach_wa.symm.trans hlift)
  rcases hmem_or w' with hreach_wu | hreach_wv
  · exact hcut u v (G.ne_of_adj huv) hwu hwv hreach_wu hnotreach rfl
  · exact hcut v u (G.ne_of_adj huv).symm hwv hwu hreach_wv (fun h => hnotreach h.symm) Sym2.eq_swap

private lemma witness_cutset_of_minimally_one_tough {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : IsMinimallyTough G 1) (hn : 3 ≤ Fintype.card W)
    {u v : W} (huv : G.Adj u v) :
    ∃ S : Set W, ∃ (hu : u ∉ S) (hv : v ∉ S),
      ¬ ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ∧
      1 ≤ S.ncard ∧
      numComponents (G.deleteEdges {s(u, v)}) S = S.ncard + 1 ∧
      (2 ≤ S.ncard → numComponents G S = S.ncard) := by
  have hnot := hG.2 s(u, v) (by simpa using huv)
  unfold IsTough at hnot
  push Not at hnot
  rcases hnot with ⟨S, hgt1, hlt⟩
  rw [one_mul] at hlt
  have hlt_nat : S.ncard < numComponents (G.deleteEdges {s(u, v)}) S := by exact_mod_cast hlt
  have hnot_uv : ¬ (u ∈ S ∨ v ∈ S) := by
    intro hmem
    have heq : numComponents (G.deleteEdges {s(u, v)}) S = numComponents G S := by
      unfold numComponents; rw [induce_deleteEdge_eq_of_mem hmem]
    have hT := hG.1.1 S (heq ▸ hgt1)
    rw [one_mul] at hT
    have : numComponents G S ≤ S.ncard := by exact_mod_cast hT
    omega
  push Not at hnot_uv
  rcases hnot_uv with ⟨hu, hv⟩
  have hnr : ¬ ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro hr
    have heq := numComponents_deleteEdge_eq_of_reachable hu hv hr
    have hT := hG.1.1 S (heq ▸ hgt1)
    rw [one_mul] at hT
    have : numComponents G S ≤ S.ncard := by exact_mod_cast hT
    omega
  have hS_pos : 1 ≤ S.ncard := by
    by_contra h0
    have hS0 : S.ncard = 0 := by omega
    have hSe : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hS0
    have hnb := no_bridge_of_isTough_one hG.1.1 hn huv
    rw [hSe] at hgt1
    omega
  have hstep := numComponents_deleteEdge_le_succ G u v S
  have hSc : numComponents (G.deleteEdges {s(u, v)}) S = S.ncard + 1 ∧
      (2 ≤ S.ncard → numComponents G S = S.ncard) := by
    by_cases h2 : 2 ≤ S.ncard
    · have hGgt1 : 1 < numComponents G S := by omega
      have hT := hG.1.1 S hGgt1
      rw [one_mul] at hT
      have hGle : numComponents G S ≤ S.ncard := by exact_mod_cast hT
      exact ⟨by omega, fun _ => by omega⟩
    · have hS1 : S.ncard = 1 := by omega
      have hG1 : numComponents G S = 1 :=
        numComponents_eq_one_of_tough_le_one hG.1.1 (by omega) ⟨u, hu⟩
      exact ⟨by omega, fun h => by omega⟩
  exact ⟨S, hu, hv, hnr, hS_pos, hSc.1, hSc.2⟩

/-! #### Block B: Spanning cycles and Ore's Hamiltonian-connectedness theorem -/

private def HasSpanningCycle {W : Type*} [Fintype W] (G : SimpleGraph W)
    (n : ℕ) [NeZero n] : Prop :=
  ∃ f : ZMod n ≃ W, ∀ i : ZMod n, G.Adj (f i) (f (i + 1))

private lemma walk_along_cycle {W : Type*} [Fintype W] {G : SimpleGraph W}
    {n : ℕ} [NeZero n] {f : ZMod n ≃ W}
    (hf : ∀ i : ZMod n, G.Adj (f i) (f (i + 1))) {S : Set W}
    (i : ZMod n) :
    ∀ (k : ℕ) (hk : ∀ r ≤ k, f (i + (r : ZMod n)) ∉ S),
      (G.induce Sᶜ).Reachable
        ⟨f i, by simpa using hk 0 (Nat.zero_le k)⟩
        ⟨f (i + (k : ZMod n)), hk k le_rfl⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk
    have : (⟨f i, by simpa using hk 0 le_rfl⟩ : ↑Sᶜ) = ⟨f (i + ((0 : ℕ) : ZMod n)), hk 0 le_rfl⟩ := by
      ext; simp
    rw [this]
  | succ k ih =>
    intro hk
    have hk' : ∀ r ≤ k, f (i + (r : ZMod n)) ∉ S := fun r hr => hk r (Nat.le_succ_of_le hr)
    have hprev := ih hk'
    have hadj : (G.induce Sᶜ).Adj
        ⟨f (i + (k : ZMod n)), hk' k le_rfl⟩
        ⟨f (i + ((k + 1 : ℕ) : ZMod n)), hk (k + 1) le_rfl⟩ := by
      change G.Adj (f (i + (k : ZMod n))) (f (i + ((k + 1 : ℕ) : ZMod n)))
      have : i + ((k + 1 : ℕ) : ZMod n) = (i + (k : ZMod n)) + 1 := by push_cast; ring
      rw [this]
      exact hf _
    exact hprev.trans hadj.reachable

private lemma isTough_one_of_hasSpanningCycle {W : Type*} [Fintype W]
    {G : SimpleGraph W} {n : ℕ} [NeZero n] (hc : HasSpanningCycle G n) :
    IsTough G 1 := by
  classical
  rcases hc with ⟨f, hf⟩
  intro S hS
  rw [one_mul]
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Subsingleton (G.induce Sᶜ).ConnectedComponent := by
      refine ⟨fun c d => ?_⟩
      induction c using ConnectedComponent.ind with | _ u =>
      induction d using ConnectedComponent.ind with | _ v =>
      apply ConnectedComponent.sound
      let i := f.symm u.1
      let j := f.symm v.1
      let k := (j - i).val
      have hk : ∀ r ≤ k, f (i + (r : ZMod n)) ∉ S := fun _ _ => by simp [hemp]
      have hreach := walk_along_cycle hf i k hk
      have hi_eq : (⟨f i, by simpa using hk 0 (Nat.zero_le k)⟩ : ↑Sᶜ) = u := by
        ext; simp [i]
      have hj_eq : (⟨f (i + (k : ZMod n)), hk k le_rfl⟩ : ↑Sᶜ) = v := by
        ext
        have hcast : ((j - i).val : ZMod n) = j - i := ZMod.natCast_zmod_val (j - i)
        simp [k, hcast, j]
      rwa [hi_eq, hj_eq] at hreach
    have hle1 : numComponents G S ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  rcases hS_ne with ⟨s₀, hs₀⟩
  let j₀ := f.symm s₀
  have hcomp_exit : ∀ c : (G.induce Sᶜ).ConnectedComponent,
      ∃ i : ZMod n, ∃ hi : f i ∉ S,
        (G.induce Sᶜ).connectedComponentMk ⟨f i, hi⟩ = c ∧ f (i + 1) ∈ S := by
    intro c
    induction c using ConnectedComponent.ind with | _ u =>
    let i₀ := f.symm u.1
    have hex : ∃ k : ℕ, f (i₀ + (k : ZMod n)) ∈ S := by
      refine ⟨(j₀ - i₀).val, ?_⟩
      have hcast : ((j₀ - i₀).val : ZMod n) = j₀ - i₀ := ZMod.natCast_zmod_val (j₀ - i₀)
      simpa [hcast, j₀] using hs₀
    let k := Nat.find hex
    have hk_mem : f (i₀ + (k : ZMod n)) ∈ S := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have : f i₀ ∈ S := by simpa [hk0] using hk_mem
      exact u.2 (by simpa [i₀] using this)
    have hlt : ∀ r < k, f (i₀ + (r : ZMod n)) ∉ S := fun r hr => Nat.find_min hex hr
    have hle_pred : ∀ r ≤ k - 1, f (i₀ + (r : ZMod n)) ∉ S := fun r hr => hlt r (by omega)
    refine ⟨i₀ + ((k - 1 : ℕ) : ZMod n), hle_pred (k - 1) le_rfl, ?_, ?_⟩
    · have hreach := walk_along_cycle hf i₀ (k - 1) hle_pred
      have hu_eq : (⟨f i₀, by simpa using hle_pred 0 (Nat.zero_le _)⟩ : ↑Sᶜ) = u := by
        ext; simp [i₀]
      rw [hu_eq] at hreach
      exact ConnectedComponent.sound hreach.symm
    · have : i₀ + ((k - 1 : ℕ) : ZMod n) + 1 = i₀ + (k : ZMod n) := by
        have hk1 : (k - 1) + 1 = k := by omega
        calc i₀ + ((k - 1 : ℕ) : ZMod n) + 1
            = i₀ + (((k - 1) + 1 : ℕ) : ZMod n) := by push_cast; ring
          _ = i₀ + (k : ZMod n) := by rw [hk1]
      rw [this]
      exact hk_mem
  let φ : (G.induce Sᶜ).ConnectedComponent → ↑S := fun c =>
    ⟨f (Classical.choose (hcomp_exit c) + 1), (Classical.choose_spec (hcomp_exit c)).2.2⟩
  have hinj : Function.Injective φ := by
    intro c₁ c₂ hφ
    have hfeq : f (Classical.choose (hcomp_exit c₁) + 1) =
        f (Classical.choose (hcomp_exit c₂) + 1) := congrArg Subtype.val hφ
    have hieq : Classical.choose (hcomp_exit c₁) = Classical.choose (hcomp_exit c₂) :=
      add_right_cancel (f.injective hfeq)
    have hspec₁ := (Classical.choose_spec (hcomp_exit c₁)).2.1
    have hspec₂ := (Classical.choose_spec (hcomp_exit c₂)).2.1
    rw [← hspec₁, ← hspec₂]
    congr 1
    exact Subtype.ext (congrArg f hieq)
  have hle : numComponents G S ≤ S.ncard := by
    unfold numComponents
    rw [Set.ncard_def]
    exact Nat.card_le_card_of_injective φ hinj
  exact_mod_cast hle

private lemma not_hasSpanningCycle_of_minTough_deg_ge_3 {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hG : IsMinimallyTough G 1) (_hn : 3 ≤ Fintype.card W)
    (hdeg : ∀ v : W, 3 ≤ G.degree v) :
    ∀ [NeZero (Fintype.card W)], ¬ HasSpanningCycle G (Fintype.card W) := by
  classical
  intro hnz hc
  rcases hc with ⟨f, hf⟩
  have h3 : 3 ≤ (G.neighborFinset (f 0)).card := hdeg (f 0)
  have hex : ∃ w ∈ G.neighborFinset (f 0), w ≠ f 1 ∧ w ≠ f (-1) := by
    by_contra hall
    push Not at hall
    have hsub : G.neighborFinset (f 0) ⊆ {f 1, f (-1)} := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : w = f 1
      · exact Or.inl h1
      · exact Or.inr (hall w hw h1)
    have := Finset.card_le_card hsub
    have h2 : ({f 1, f (-1)} : Finset W).card ≤ 2 := Finset.card_le_two
    omega
  rcases hex with ⟨w, hw_mem, hw1, hwm1⟩
  have hadj0w : G.Adj (f 0) w := (SimpleGraph.mem_neighborFinset G (f 0) w).mp hw_mem
  have hcyc' : HasSpanningCycle (G.deleteEdges {s(f 0, w)}) (Fintype.card W) := by
    refine ⟨f, fun i => ?_⟩
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hf i, fun heq => ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi0 : i = 0 := f.injective h1
      rw [hi0, zero_add] at h2
      exact hw1 h2.symm
    · have hi1 : i + 1 = 0 := f.injective h2
      have him1 : i = -1 := eq_neg_of_add_eq_zero_left hi1
      rw [him1] at h1
      exact hwm1 h1.symm
  exact hG.2 s(f 0, w) (by simpa using hadj0w)
    (isTough_one_of_hasSpanningCycle hcyc')

private def HasHamPath {W : Type*} [Fintype W] (H : SimpleGraph W) (s t : W) : Prop :=
  ∃ (p : Fin (Fintype.card W) ≃ W),
    ∃ (h0 : 0 < Fintype.card W) (hl : Fintype.card W - 1 < Fintype.card W),
      p ⟨0, h0⟩ = s ∧ p ⟨Fintype.card W - 1, hl⟩ = t ∧
      ∀ (i : ℕ) (hi : i + 1 < Fintype.card W),
        H.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)

private lemma ore_ham_connected_aux {W : Type*} [Fintype W] [DecidableEq W]
    (hm : 2 ≤ Fintype.card W) (s t : W) (hst : s ≠ t) :
    ∀ (d : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj],
      (Finset.univ.filter (fun q : W × W => q.1 ≠ q.2 ∧ ¬ H.Adj q.1 q.2)).card = d →
      (∀ x y : W, x ≠ y → Fintype.card W + 1 ≤ H.degree x + H.degree y) →
      HasHamPath H s t := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro H _ hd hdeg
    set m := Fintype.card W with hm_def
    by_cases hd0 : d = 0
    · -- Base case: H is complete
      have hall : ∀ x y : W, x ≠ y → H.Adj x y := by
        intro x y hxy
        by_contra hna
        have hmem : (x, y) ∈ Finset.univ.filter (fun q : W × W => q.1 ≠ q.2 ∧ ¬ H.Adj q.1 q.2) := by
          simp [hxy, hna]
        have hpos := Finset.card_pos.mpr ⟨(x, y), hmem⟩
        omega
      let e0 : Fin m ≃ W := (Fintype.equivFin W).symm
      let e1 : Fin m ≃ W := e0.trans (Equiv.swap (e0 ⟨0, by omega⟩) s)
      have he10 : e1 ⟨0, by omega⟩ = s := by simp [e1]
      let p : Fin m ≃ W := e1.trans (Equiv.swap (e1 ⟨m - 1, by omega⟩) t)
      have hp0 : p ⟨0, by omega⟩ = s := by
        simp only [p, Equiv.trans_apply, he10]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro heq
          have h0m : (⟨0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
            e1.injective (he10.trans heq)
          have : (0 : ℕ) = m - 1 := congrArg Fin.val h0m
          omega
        · exact hst
      have hpl : p ⟨m - 1, by omega⟩ = t := by simp [p]
      refine ⟨p, by omega, by omega, hp0, hpl, fun i hi => hall _ _ ?_⟩
      intro heq
      have := congrArg Fin.val (p.injective heq)
      simp at this
    · -- Inductive step: pick a missing edge (u, v)
      have hpos : 0 < (Finset.univ.filter (fun q : W × W => q.1 ≠ q.2 ∧ ¬ H.Adj q.1 q.2)).card := by
        omega
      rcases Finset.card_pos.mp hpos with ⟨⟨u, v⟩, huv_mem⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv_mem
      rcases huv_mem with ⟨huv_ne, huv_nadj⟩
      by_contra hno_ham
      let H1 : SimpleGraph W :=
        { Adj := fun x y => H.Adj x y ∨ s(x, y) = s(u, v)
          symm := ⟨fun x y h => h.elim (fun h1 => Or.inl h1.symm)
            (fun h2 => Or.inr (by rwa [Sym2.eq_swap]))⟩
          loopless := ⟨fun x h => h.elim (H.loopless.irrefl x) (fun h2 => by
            rcases Sym2.eq_iff.mp h2 with ⟨hxu, hxv⟩ | ⟨hxv, hxu⟩
            · exact huv_ne (hxu.symm.trans hxv)
            · exact huv_ne (hxu.symm.trans hxv))⟩ }
      have hH_le : H ≤ H1 := fun _ _ h => Or.inl h
      let missH := Finset.univ.filter (fun q : W × W => q.1 ≠ q.2 ∧ ¬ H.Adj q.1 q.2)
      let missH1 := Finset.univ.filter (fun q : W × W => q.1 ≠ q.2 ∧ ¬ H1.Adj q.1 q.2)
      have hss : missH1 ⊂ missH := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun q hq => ?_, fun heq => ?_⟩
        · simp only [missH1, missH, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨hq.1, fun h => hq.2 (hH_le h)⟩
        · have hmem : (u, v) ∈ missH := by simp [missH, huv_ne, huv_nadj]
          rw [← heq] at hmem
          simp only [missH1, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem.2 (Or.inr rfl)
      have hd1_lt : missH1.card < d := hd ▸ Finset.card_lt_card hss
      have hdeg1 : ∀ x y : W, x ≠ y → m + 1 ≤ H1.degree x + H1.degree y := by
        intro x y hxy
        have hx : H.degree x ≤ H1.degree x := by
          rw [SimpleGraph.degree, SimpleGraph.degree]
          exact Finset.card_le_card (fun z hz => by
            rw [SimpleGraph.mem_neighborFinset] at hz ⊢
            exact hH_le hz)
        have hy : H.degree y ≤ H1.degree y := by
          rw [SimpleGraph.degree, SimpleGraph.degree]
          exact Finset.card_le_card (fun z hz => by
            rw [SimpleGraph.mem_neighborFinset] at hz ⊢
            exact hH_le hz)
        have := hdeg x y hxy
        omega
      rcases ih missH1.card hd1_lt H1 rfl hdeg1 with ⟨p, h0, hl, hp0, hpl, hpadj⟩
      -- Since H has no HamPath, p must fail H.Adj at some index k
      have hex_k : ∃ k : ℕ, ∃ hk : k + 1 < m, ¬ H.Adj (p ⟨k, by omega⟩) (p ⟨k + 1, hk⟩) := by
        by_contra hall
        push Not at hall
        exact hno_ham ⟨p, h0, hl, hp0, hpl, hall⟩
      rcases hex_k with ⟨k, hk, hknadj⟩
      have hkeq : s(p ⟨k, by omega⟩, p ⟨k + 1, hk⟩) = s(u, v) :=
        (hpadj k hk).resolve_left hknadj
      -- Every other step j ≠ k IS an edge of H
      have hother_adj : ∀ (j : ℕ) (hj : j + 1 < m), j ≠ k →
          H.Adj (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩) := by
        intro j hj hjk
        rcases hpadj j hj with hadj | heq
        · exact hadj
        · exfalso
          have hsame : s(p ⟨j, by omega⟩, p ⟨j + 1, hj⟩) = s(p ⟨k, by omega⟩, p ⟨k + 1, hk⟩) :=
            heq.trans hkeq.symm
          rcases Sym2.eq_iff.mp hsame with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hjk (congrArg Fin.val (p.injective h1))
          · have e1 : j = k + 1 := congrArg Fin.val (p.injective h1)
            have e2 : j + 1 = k := congrArg Fin.val (p.injective h2)
            omega
      let a := p ⟨k, by omega⟩
      let b := p ⟨k + 1, hk⟩
      have hab_ne : a ≠ b := fun heq => by
        have : k = k + 1 := congrArg Fin.val (p.injective heq)
        omega
      -- Pigeonhole on U = (univ : Finset (Fin (m - 1))).erase ⟨k, _⟩
      let kfin : Fin (m - 1) := ⟨k, by omega⟩
      let U : Finset (Fin (m - 1)) := Finset.univ.erase kfin
      have hU_card : U.card = m - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ kfin), Finset.card_univ, Fintype.card_fin]
        omega
      let X : Finset (Fin (m - 1)) := U.filter (fun i => H.Adj a (p ⟨i.1, by omega⟩))
      let Y : Finset (Fin (m - 1)) := U.filter (fun i => H.Adj b (p ⟨i.1 + 1, by omega⟩))
      have hX_lb : H.degree a ≤ X.card + 1 := by
        rw [SimpleGraph.degree]
        have hsub : H.neighborFinset a ⊆
            (X.image (fun i : Fin (m - 1) => p ⟨i.1, by omega⟩)) ∪ {p ⟨m - 1, hl⟩} := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          let j := p.symm w
          have hpj : p j = w := p.apply_symm_apply w
          by_cases hjm : j.1 = m - 1
          · rw [Finset.mem_union, Finset.mem_singleton]
            right
            rw [← hpj]; congr 1; exact Fin.ext hjm
          · rw [Finset.mem_union, Finset.mem_image]
            left
            have hjk : j.1 ≠ k := fun h => by
              have hwa : w = a := by rw [← hpj]; congr 1; exact Fin.ext h
              exact H.loopless.irrefl a (hwa ▸ hw)
            refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
            · simp only [X, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                and_true, kfin]
              exact ⟨fun h => hjk (congrArg Fin.val h), by simpa [hpj] using hw⟩
            · simpa using hpj
        calc (H.neighborFinset a).card
            ≤ ((X.image (fun i : Fin (m - 1) => p ⟨i.1, by omega⟩)) ∪ {p ⟨m - 1, hl⟩}).card :=
              Finset.card_le_card hsub
          _ ≤ (X.image (fun i : Fin (m - 1) => p ⟨i.1, by omega⟩)).card + ({p ⟨m - 1, hl⟩} : Finset W).card :=
              Finset.card_union_le _ _
          _ ≤ X.card + 1 := by
              have := Finset.card_image_le (s := X) (f := fun i : Fin (m - 1) => p ⟨i.1, by omega⟩)
              simp only [Finset.card_singleton]
              omega
      have hY_lb : H.degree b ≤ Y.card + 1 := by
        rw [SimpleGraph.degree]
        have hsub : H.neighborFinset b ⊆
            (Y.image (fun i : Fin (m - 1) => p ⟨i.1 + 1, by omega⟩)) ∪ {p ⟨0, h0⟩} := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          let j := p.symm w
          have hpj : p j = w := p.apply_symm_apply w
          by_cases hj0 : j.1 = 0
          · rw [Finset.mem_union, Finset.mem_singleton]
            right
            rw [← hpj]; congr 1; exact Fin.ext hj0
          · rw [Finset.mem_union, Finset.mem_image]
            left
            have hjk1 : j.1 ≠ k + 1 := fun h => by
              have hwb : w = b := by rw [← hpj]; congr 1; exact Fin.ext h
              exact H.loopless.irrefl b (hwb ▸ hw)
            refine ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
            · simp only [Y, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                and_true, kfin]
              have hsucc : j.1 - 1 + 1 = j.1 := by omega
              refine ⟨fun h => hjk1 (by have := congrArg Fin.val h; dsimp at this; omega), ?_⟩
              have heq : (⟨j.1 - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext hsucc
              rw [heq, hpj]
              exact hw
            · have heq : (⟨j.1 - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
              rw [heq, hpj]
        calc (H.neighborFinset b).card
            ≤ ((Y.image (fun i : Fin (m - 1) => p ⟨i.1 + 1, by omega⟩)) ∪ {p ⟨0, h0⟩}).card :=
              Finset.card_le_card hsub
          _ ≤ (Y.image (fun i : Fin (m - 1) => p ⟨i.1 + 1, by omega⟩)).card + ({p ⟨0, h0⟩} : Finset W).card :=
              Finset.card_union_le _ _
          _ ≤ Y.card + 1 := by
              have := Finset.card_image_le (s := Y) (f := fun i : Fin (m - 1) => p ⟨i.1 + 1, by omega⟩)
              simp only [Finset.card_singleton]
              omega
      have hinter_ne : (X ∩ Y).Nonempty := by
        have hcup : (X ∪ Y).card ≤ U.card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hinc := Finset.card_union_add_card_inter X Y
        have hab_deg := hdeg a b hab_ne
        have hpos_inter : 0 < (X ∩ Y).card := by omega
        exact Finset.card_pos.mp hpos_inter
      rcases hinter_ne with ⟨idx, hidx⟩
      simp only [Finset.mem_inter, X, Y, U, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true, kfin] at hidx
      rcases hidx with ⟨⟨hik_ne, hadj_a⟩, ⟨_, hadj_b⟩⟩
      have hik_val : idx.1 ≠ k := fun h => hik_ne (Fin.ext h)
      have hidx_lt : idx.1 < m - 1 := idx.2
      -- Case split: idx.1 < k (left reversal) vs k < idx.1 (right reversal)
      rcases lt_or_gt_of_ne hik_val with hlt_k | hgt_k
      · -- Left reversal on [idx.1 + 1, k]
        let σfun : Fin m → Fin m := fun j =>
          if h : idx.1 + 1 ≤ j.1 ∧ j.1 ≤ k then ⟨k + idx.1 + 1 - j.1, by have := j.2; omega⟩ else j
        have hσ_inv : Function.Involutive σfun := by
          intro j
          have hj2 := j.2
          ext
          dsimp only [σfun]
          split_ifs with h1 h2
          · dsimp; omega
          · exfalso; apply h2; dsimp; omega
          · rfl
        let p' : Fin m ≃ W := hσ_inv.toPerm.trans p
        apply hno_ham
        refine ⟨p', h0, hl, ?_, ?_, ?_⟩
        · have s0 : σfun ⟨0, h0⟩ = ⟨0, h0⟩ := by
            ext; dsimp only [σfun]; split_ifs with h
            · exfalso; omega
            · rfl
          show p (σfun ⟨0, h0⟩) = s
          rw [s0]; exact hp0
        · have sl : σfun ⟨m - 1, hl⟩ = ⟨m - 1, hl⟩ := by
            ext; dsimp only [σfun]; split_ifs <;> (try dsimp; try omega)
          show p (σfun ⟨m - 1, hl⟩) = t
          rw [sl]; exact hpl
        · intro j hj
          change H.Adj (p (σfun ⟨j, by omega⟩)) (p (σfun ⟨j + 1, hj⟩))
          by_cases h1 : j < idx.1
          · have s1 : σfun ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
              ext; dsimp only [σfun]; split_ifs <;> (try dsimp; try omega)
            have s2 : σfun ⟨j + 1, hj⟩ = ⟨j + 1, hj⟩ := by
              ext; dsimp only [σfun]; split_ifs <;> (try dsimp; try omega)
            rw [s1, s2]; exact hother_adj j hj (by omega)
          · by_cases h2 : j = idx.1
            · have s1 : σfun ⟨j, by omega⟩ = ⟨idx.1, by omega⟩ := by
                ext; dsimp only [σfun]; split_ifs <;> (try dsimp; try omega)
              have s2 : σfun ⟨j + 1, hj⟩ = ⟨k, by omega⟩ := by
                ext; dsimp only [σfun]; split_ifs <;> (try dsimp; try omega)
              rw [s1, s2]; exact hadj_a.symm
            · by_cases h3 : j < k
              · have s1 : σfun ⟨j, by omega⟩ = ⟨k + idx.1 + 1 - j, by omega⟩ := by
                  ext; dsimp only [σfun]; split_ifs <;> (try dsimp; try omega)
                have s2 : σfun ⟨j + 1, hj⟩ = ⟨k + idx.1 - j, by omega⟩ := by
                  ext; dsimp only [σfun]; split_ifs <;> (try dsimp; try omega)
                rw [s1, s2]
                have hstep := hother_adj (k + idx.1 - j) (by omega) (by omega)
                have heq1 : (⟨k + idx.1 - j + 1, by omega⟩ : Fin m) = ⟨k + idx.1 + 1 - j, by omega⟩ := by
                  ext; dsimp; omega
                rw [heq1] at hstep
                exact hstep.symm
              · by_cases h4 : j = k
                · have s1 : σfun ⟨j, by omega⟩ = ⟨idx.1 + 1, by omega⟩ := by
                    ext; dsimp only [σfun]; split_ifs <;> (try dsimp; try omega)
                  have s2 : σfun ⟨j + 1, hj⟩ = ⟨k + 1, hk⟩ := by
                    ext; dsimp only [σfun]; split_ifs <;> (try dsimp; try omega)
                  rw [s1, s2]; exact hadj_b.symm
                · have s1 : σfun ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
                    ext; dsimp only [σfun]; split_ifs <;> (try dsimp; try omega)
                  have s2 : σfun ⟨j + 1, hj⟩ = ⟨j + 1, hj⟩ := by
                    ext; dsimp only [σfun]; split_ifs <;> (try dsimp; try omega)
                  rw [s1, s2]; exact hother_adj j hj (by omega)
      · -- Right reversal on [k + 1, idx.1]
        let τfun : Fin m → Fin m := fun j =>
          if h : k + 1 ≤ j.1 ∧ j.1 ≤ idx.1 then ⟨idx.1 + k + 1 - j.1, by have := j.2; omega⟩ else j
        have hτ_inv : Function.Involutive τfun := by
          intro j
          have hj2 := j.2
          ext
          dsimp only [τfun]
          split_ifs with h1 h2
          · dsimp; omega
          · exfalso; apply h2; dsimp; omega
          · rfl
        let p' : Fin m ≃ W := hτ_inv.toPerm.trans p
        apply hno_ham
        refine ⟨p', h0, hl, ?_, ?_, ?_⟩
        · have s0 : τfun ⟨0, h0⟩ = ⟨0, h0⟩ := by
            ext; dsimp only [τfun]; split_ifs with h
            · exfalso; omega
            · rfl
          show p (τfun ⟨0, h0⟩) = s
          rw [s0]; exact hp0
        · have sl : τfun ⟨m - 1, hl⟩ = ⟨m - 1, hl⟩ := by
            ext; dsimp only [τfun]; split_ifs <;> (try dsimp; try omega)
          show p (τfun ⟨m - 1, hl⟩) = t
          rw [sl]; exact hpl
        · intro j hj
          change H.Adj (p (τfun ⟨j, by omega⟩)) (p (τfun ⟨j + 1, hj⟩))
          by_cases h1 : j < k
          · have s1 : τfun ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
              ext; dsimp only [τfun]; split_ifs <;> (try dsimp; try omega)
            have s2 : τfun ⟨j + 1, hj⟩ = ⟨j + 1, hj⟩ := by
              ext; dsimp only [τfun]; split_ifs <;> (try dsimp; try omega)
            rw [s1, s2]; exact hother_adj j hj (by omega)
          · by_cases h2 : j = k
            · have s1 : τfun ⟨j, by omega⟩ = ⟨k, by omega⟩ := by
                ext; dsimp only [τfun]; split_ifs <;> (try dsimp; try omega)
              have s2 : τfun ⟨j + 1, hj⟩ = ⟨idx.1, by omega⟩ := by
                ext; dsimp only [τfun]; split_ifs <;> (try dsimp; try omega)
              rw [s1, s2]; exact hadj_a
            · by_cases h3 : j < idx.1
              · have s1 : τfun ⟨j, by omega⟩ = ⟨idx.1 + k + 1 - j, by omega⟩ := by
                  ext; dsimp only [τfun]; split_ifs <;> (try dsimp; try omega)
                have s2 : τfun ⟨j + 1, hj⟩ = ⟨idx.1 + k - j, by omega⟩ := by
                  ext; dsimp only [τfun]; split_ifs <;> (try dsimp; try omega)
                rw [s1, s2]
                have hstep := hother_adj (idx.1 + k - j) (by omega) (by omega)
                have heq1 : (⟨idx.1 + k - j + 1, by omega⟩ : Fin m) = ⟨idx.1 + k + 1 - j, by omega⟩ := by
                  ext; dsimp; omega
                rw [heq1] at hstep
                exact hstep.symm
              · by_cases h4 : j = idx.1
                · have s1 : τfun ⟨j, by omega⟩ = ⟨k + 1, hk⟩ := by
                    ext; dsimp only [τfun]; split_ifs <;> (try dsimp; try omega)
                  have s2 : τfun ⟨j + 1, hj⟩ = ⟨idx.1 + 1, by omega⟩ := by
                    ext; dsimp only [τfun]; split_ifs <;> (try dsimp; try omega)
                  rw [s1, s2]; exact hadj_b
                · have s1 : τfun ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
                    ext; dsimp only [τfun]; split_ifs <;> (try dsimp; try omega)
                  have s2 : τfun ⟨j + 1, hj⟩ = ⟨j + 1, hj⟩ := by
                    ext; dsimp only [τfun]; split_ifs <;> (try dsimp; try omega)
                  rw [s1, s2]; exact hother_adj j hj (by omega)

private lemma ore_ham_connected {W : Type*} [Fintype W] (hm : 2 ≤ Fintype.card W)
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : ∀ x y : W, x ≠ y → Fintype.card W + 1 ≤ H.degree x + H.degree y)
    {s t : W} (hst : s ≠ t) : HasHamPath H s t := by
  classical
  exact ore_ham_connected_aux hm s t hst _ H rfl hdeg

/-! #### Block C: Bounding the size of every witness cutset -/

private lemma witness_card_ge_two {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hG : IsMinimallyTough G 1) (hn : 5 ≤ Fintype.card W)
    (hdeg : ∀ v : W, Fintype.card W + 4 ≤ 3 * G.degree v)
    {u v : W} (huv : G.Adj u v)
    {S : Set W} (hu : u ∉ S) (hv : v ∉ S)
    (hnr : ¬ ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
    (hS_pos : 1 ≤ S.ncard) :
    2 ≤ S.ncard := by
  classical
  set n := Fintype.card W with hn_def
  by_contra hlt2
  have hS1 : S.ncard = 1 := by omega
  have hS_toFin : S.toFinset.card = 1 := by rwa [← Set.ncard_eq_toFinset_card']
  rcases Finset.card_eq_one.mp hS_toFin with ⟨x, hx_eq⟩
  have hS_eq : S = {x} := by
    ext w; constructor
    · intro hw
      have : w ∈ S.toFinset := Set.mem_toFinset.mpr hw
      rw [hx_eq, Finset.mem_singleton] at this
      exact this
    · intro hw
      rw [Set.mem_singleton_iff] at hw
      have : w ∈ S.toFinset := by rw [hx_eq, Finset.mem_singleton]; exact hw
      exact Set.mem_toFinset.mp this
  have hux : u ≠ x := fun h => hu (hS_eq ▸ h)
  have hvx : v ≠ x := fun h => hv (hS_eq ▸ h)
  let H' := (G.deleteEdges {s(u, v)}).induce Sᶜ
  let u' : ↑Sᶜ := ⟨u, hu⟩
  let v' : ↑Sᶜ := ⟨v, hv⟩
  -- Every vertex in Sᶜ reaches either u' or v' in H'
  have hreach_or : ∀ w : ↑Sᶜ, H'.Reachable w u' ∨ H'.Reachable w v' := by
    intro w
    have hG1 : numComponents G S = 1 :=
      numComponents_eq_one_of_tough_le_one hG.1.1 (by omega) ⟨u, hu⟩
    have hsub : Subsingleton (G.induce Sᶜ).ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp (by simpa [numComponents] using hG1.le)
    have hwu : (G.induce Sᶜ).Reachable w u' :=
      ConnectedComponent.exact (Subsingleton.elim _ _)
    have hH'_eq : H' = (G.induce Sᶜ).deleteEdges {s(u', v')} :=
      induce_deleteEdge_eq_deleteEdge_induce hu hv
    have hor := deleteEdge_reachable_or (u := u') (v := v') hwu
    rw [← hH'_eq] at hor
    rcases hor with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr h1
  let Cu : Finset W := Finset.univ.filter (fun w => ∃ hw : w ∉ S, H'.Reachable ⟨w, hw⟩ u')
  let Cv : Finset W := Finset.univ.filter (fun w => ∃ hw : w ∉ S, H'.Reachable ⟨w, hw⟩ v')
  have hu_Cu : u ∈ Cu := by simp [Cu, hu]; exact SimpleGraph.Reachable.rfl
  have hv_Cv : v ∈ Cv := by simp [Cv, hv]; exact SimpleGraph.Reachable.rfl
  have hCu_disj_Cv : Disjoint Cu Cv := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Cu, Cv, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    rcases hw1 with ⟨hwS, hru⟩
    rcases hw2 with ⟨_, hrv⟩
    exact hnr (hru.symm.trans hrv)
  have hx_not_Cu : x ∉ Cu := by
    simp only [Cu, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro hxS; exact False.elim (hxS (hS_eq ▸ rfl))
  have hx_not_Cv : x ∉ Cv := by
    simp only [Cv, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro hxS; exact False.elim (hxS (hS_eq ▸ rfl))
  have hpart : Cu ∪ Cv ∪ {x} = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases hwx : w = x
    · exact Or.inr hwx
    · left
      have hwS : w ∉ S := by rw [hS_eq]; exact hwx
      rcases hreach_or ⟨w, hwS⟩ with hru | hrv
      · exact Or.inl (by simp [Cu]; exact ⟨hwS, hru⟩)
      · exact Or.inr (by simp [Cv]; exact ⟨hwS, hrv⟩)
  have hcard_sum : Cu.card + Cv.card + 1 = n := by
    have h1 : (Cu ∪ Cv ∪ {x}).card = n := by rw [hpart, Finset.card_univ]
    have hdisj_x : Disjoint (Cu ∪ Cv) {x} := by
      simp [Finset.disjoint_singleton_right, hx_not_Cu, hx_not_Cv]
    rw [Finset.card_union_of_disjoint hdisj_x, Finset.card_union_of_disjoint hCu_disj_Cv,
        Finset.card_singleton] at h1
    exact h1
  -- Neighbors of any vertex in Cu stay inside Cu ∪ {x} (or {x, v} for u)
  have hCu_nbr : ∀ w ∈ Cu, ∀ z : W, G.Adj w z → z ∈ Cu ∨ z = x ∨ (w = u ∧ z = v) := by
    intro w hw z hadj
    by_cases hzx : z = x
    · exact Or.inr (Or.inl hzx)
    · by_cases he : s(w, z) = s(u, v)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exfalso; exact Finset.disjoint_left.mp hCu_disj_Cv hw hv_Cv
      · left
        have hzS : z ∉ S := by rw [hS_eq]; exact hzx
        simp only [Cu, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rcases hw with ⟨hwS, hru⟩
        have hadj' : H'.Adj ⟨w, hwS⟩ ⟨z, hzS⟩ :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hadj, he⟩
        exact ⟨hzS, hadj'.symm.reachable.trans hru⟩
  have hCv_nbr : ∀ w ∈ Cv, ∀ z : W, G.Adj w z → z ∈ Cv ∨ z = x ∨ (w = v ∧ z = u) := by
    intro w hw z hadj
    by_cases hzx : z = x
    · exact Or.inr (Or.inl hzx)
    · by_cases he : s(w, z) = s(u, v)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso; exact Finset.disjoint_left.mp hCu_disj_Cv hu_Cu hw
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · left
        have hzS : z ∉ S := by rw [hS_eq]; exact hzx
        simp only [Cv, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rcases hw with ⟨hwS, hrv⟩
        have hadj' : H'.Adj ⟨w, hwS⟩ ⟨z, hzS⟩ :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hadj, he⟩
        exact ⟨hzS, hadj'.symm.reachable.trans hrv⟩
  -- Size lower bounds on Cu and Cv
  have hCu_ge2 : 2 ≤ Cu.card := by
    have hsub : G.neighborFinset u ⊆ Cu.erase u ∪ {x, v} := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      rcases hCu_nbr u hu_Cu z hz with h1 | h2 | ⟨_, h3⟩
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj hz).symm, h1⟩)
      · exact Finset.mem_union_right _ (by simp [h2])
      · exact Finset.mem_union_right _ (by simp [h3])
    have hc := Finset.card_le_card hsub
    have hu_card := Finset.card_union_le (Cu.erase u) {x, v}
    have h2 : ({x, v} : Finset W).card ≤ 2 := Finset.card_le_two
    have her : (Cu.erase u).card = Cu.card - 1 := Finset.card_erase_of_mem hu_Cu
    have hdu := hdeg u
    rw [SimpleGraph.degree] at hdu
    omega
  have hCv_ge2 : 2 ≤ Cv.card := by
    have hsub : G.neighborFinset v ⊆ Cv.erase v ∪ {x, u} := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      rcases hCv_nbr v hv_Cv z hz with h1 | h2 | ⟨_, h3⟩
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj hz).symm, h1⟩)
      · exact Finset.mem_union_right _ (by simp [h2])
      · exact Finset.mem_union_right _ (by simp [h3])
    have hc := Finset.card_le_card hsub
    have hv_card := Finset.card_union_le (Cv.erase v) {x, u}
    have h2 : ({x, u} : Finset W).card ≤ 2 := Finset.card_le_two
    have her : (Cv.erase v).card = Cv.card - 1 := Finset.card_erase_of_mem hv_Cv
    have hdv := hdeg v
    rw [SimpleGraph.degree] at hdv
    omega
  have hCu_deg_lb : n + 4 ≤ 3 * Cu.card := by
    have hne : (Cu.erase u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu_Cu]; omega)
    rcases hne with ⟨w, hw⟩
    have ⟨hwu, hwCu⟩ := Finset.mem_erase.mp hw
    have hsub : G.neighborFinset w ⊆ Cu.erase w ∪ {x} := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      rcases hCu_nbr w hwCu z hz with h1 | h2 | ⟨h3, _⟩
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj hz).symm, h1⟩)
      · exact Finset.mem_union_right _ (by simp [h2])
      · exact False.elim (hwu h3)
    have hc := Finset.card_le_card hsub
    have hcu := Finset.card_union_le (Cu.erase w) {x}
    have her : (Cu.erase w).card = Cu.card - 1 := Finset.card_erase_of_mem hwCu
    simp only [Finset.card_singleton] at hcu
    have hdw := hdeg w
    rw [SimpleGraph.degree] at hdw
    omega
  have hCv_deg_lb : n + 4 ≤ 3 * Cv.card := by
    have hne : (Cv.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv_Cv]; omega)
    rcases hne with ⟨w, hw⟩
    have ⟨hwv, hwCv⟩ := Finset.mem_erase.mp hw
    have hsub : G.neighborFinset w ⊆ Cv.erase w ∪ {x} := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      rcases hCv_nbr w hwCv z hz with h1 | h2 | ⟨h3, _⟩
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj hz).symm, h1⟩)
      · exact Finset.mem_union_right _ (by simp [h2])
      · exact False.elim (hwv h3)
    have hc := Finset.card_le_card hsub
    have hcv := Finset.card_union_le (Cv.erase w) {x}
    have her : (Cv.erase w).card = Cv.card - 1 := Finset.card_erase_of_mem hwCv
    simp only [Finset.card_singleton] at hcv
    have hdw := hdeg w
    rw [SimpleGraph.degree] at hdw
    omega
  -- x has a neighbor y in Cu \ {u} and a neighbor z in Cv \ {v}
  have hex_y : ∃ y ∈ Cu, y ≠ u ∧ G.Adj x y := by
    by_contra hall
    push Not at hall
    have hne_u : (Cu.erase u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu_Cu]; omega)
    rcases hne_u with ⟨w₀, hw₀⟩
    have ⟨hw₀u, hw₀Cu⟩ := Finset.mem_erase.mp hw₀
    have hGu1 : numComponents G {u} = 1 :=
      numComponents_eq_one_of_tough_le_one hG.1.1 (by simp) ⟨v, by simp [(G.ne_of_adj huv).symm]⟩
    have hsub : Subsingleton (G.induce ({u} : Set W)ᶜ).ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp (by simpa [numComponents] using hGu1.le)
    have hr : (G.induce ({u} : Set W)ᶜ).Reachable ⟨w₀, hw₀u⟩ ⟨v, (G.ne_of_adj huv).symm⟩ :=
      ConnectedComponent.exact (Subsingleton.elim _ _)
    -- Any vertex reachable from w₀ in G - {u} must stay in Cu \ {u}
    have hstay : ∀ {a b : ↑({u} : Set W)ᶜ}, (G.induce ({u} : Set W)ᶜ).Reachable a b →
        a.1 ∈ Cu → b.1 ∈ Cu := by
      intro a b hab
      rcases hab with ⟨p⟩
      induction p with
      | nil => exact id
      | @cons a₁ a₂ b hadj _ ih =>
        intro ha₁
        apply ih
        have ha₁u : a₁.1 ≠ u := a₁.2
        rcases hCu_nbr a₁.1 ha₁ a₂.1 hadj with h1 | h2 | ⟨h3, _⟩
        · exact h1
        · exact False.elim (hall a₁.1 ha₁ ha₁u (h2 ▸ hadj.symm))
        · exact False.elim (ha₁u h3)
    have hvCu : v ∈ Cu := hstay hr hw₀Cu
    exact Finset.disjoint_left.mp hCu_disj_Cv hvCu hv_Cv
  have hex_z : ∃ z ∈ Cv, z ≠ v ∧ G.Adj x z := by
    by_contra hall
    push Not at hall
    have hne_v : (Cv.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv_Cv]; omega)
    rcases hne_v with ⟨w₀, hw₀⟩
    have ⟨hw₀v, hw₀Cv⟩ := Finset.mem_erase.mp hw₀
    have hGv1 : numComponents G {v} = 1 :=
      numComponents_eq_one_of_tough_le_one hG.1.1 (by simp) ⟨u, by simp [G.ne_of_adj huv]⟩
    have hsub : Subsingleton (G.induce ({v} : Set W)ᶜ).ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp (by simpa [numComponents] using hGv1.le)
    have hr : (G.induce ({v} : Set W)ᶜ).Reachable ⟨w₀, hw₀v⟩ ⟨u, G.ne_of_adj huv⟩ :=
      ConnectedComponent.exact (Subsingleton.elim _ _)
    have hstay : ∀ {a b : ↑({v} : Set W)ᶜ}, (G.induce ({v} : Set W)ᶜ).Reachable a b →
        a.1 ∈ Cv → b.1 ∈ Cv := by
      intro a b hab
      rcases hab with ⟨p⟩
      induction p with
      | nil => exact id
      | @cons a₁ a₂ b hadj _ ih =>
        intro ha₁
        apply ih
        have ha₁v : a₁.1 ≠ v := a₁.2
        rcases hCv_nbr a₁.1 ha₁ a₂.1 hadj with h1 | h2 | ⟨h3, _⟩
        · exact h1
        · exact False.elim (hall a₁.1 ha₁ ha₁v (h2 ▸ hadj.symm))
        · exact False.elim (ha₁v h3)
    have huCv : u ∈ Cv := hstay hr hw₀Cv
    exact Finset.disjoint_left.mp hCu_disj_Cv hu_Cu huCv
  rcases hex_y with ⟨y, hy_Cu, hyu, hxy⟩
  rcases hex_z with ⟨z, hz_Cv, hzv, hxz⟩
  -- Induced subgraphs on Cu and Cv satisfy Ore's Hamiltonian-connectedness condition
  let Hu := G.induce (Cu : Set W)
  let Hv := G.induce (Cv : Set W)
  have hcard_Cu : Fintype.card ↑(Cu : Set W) = Cu.card := Fintype.card_coe Cu
  have hcard_Cv : Fintype.card ↑(Cv : Set W) = Cv.card := Fintype.card_coe Cv
  have hHu_deg : ∀ a b : ↑(Cu : Set W), a ≠ b →
      Fintype.card ↑(Cu : Set W) + 1 ≤ Hu.degree a + Hu.degree b := by
    have hdeg_in : ∀ a : ↑(Cu : Set W),
        (a.1 = u → G.degree a.1 ≤ Hu.degree a + 2) ∧
        (a.1 ≠ u → G.degree a.1 ≤ Hu.degree a + 1) := by
      intro a
      constructor
      · intro hau
        have hsub : G.neighborFinset a.1 ⊆ (Hu.neighborFinset a).image Subtype.val ∪ {x, v} := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          rcases hCu_nbr a.1 a.2 w hw with h1 | h2 | ⟨_, h3⟩
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨w, h1⟩,
              (SimpleGraph.mem_neighborFinset Hu a ⟨w, h1⟩).mpr hw, rfl⟩)
          · exact Finset.mem_union_right _ (by simp [h2])
          · exact Finset.mem_union_right _ (by simp [h3])
        have hc := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le ((Hu.neighborFinset a).image Subtype.val) {x, v}
        have him := Finset.card_image_le (s := Hu.neighborFinset a) (f := Subtype.val)
        have h2 : ({x, v} : Finset W).card ≤ 2 := Finset.card_le_two
        rw [SimpleGraph.degree, SimpleGraph.degree]
        omega
      · intro hau
        have hsub : G.neighborFinset a.1 ⊆ (Hu.neighborFinset a).image Subtype.val ∪ {x} := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          rcases hCu_nbr a.1 a.2 w hw with h1 | h2 | ⟨h3, _⟩
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨w, h1⟩,
              (SimpleGraph.mem_neighborFinset Hu a ⟨w, h1⟩).mpr hw, rfl⟩)
          · exact Finset.mem_union_right _ (by simp [h2])
          · exact False.elim (hau h3)
        have hc := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le ((Hu.neighborFinset a).image Subtype.val) {x}
        have him := Finset.card_image_le (s := Hu.neighborFinset a) (f := Subtype.val)
        simp only [Finset.card_singleton] at hu1
        rw [SimpleGraph.degree, SimpleGraph.degree]
        omega
    intro a b hab
    have hda := hdeg a.1
    have hdb := hdeg b.1
    by_cases hau : a.1 = u
    · have hbu : b.1 ≠ u := fun h => hab (Subtype.ext (hau.trans h.symm))
      have ha1 := (hdeg_in a).1 hau
      have hb1 := (hdeg_in b).2 hbu
      omega
    · by_cases hbu : b.1 = u
      · have ha1 := (hdeg_in a).2 hau
        have hb1 := (hdeg_in b).1 hbu
        omega
      · have ha1 := (hdeg_in a).2 hau
        have hb1 := (hdeg_in b).2 hbu
        omega
  have hHv_deg : ∀ a b : ↑(Cv : Set W), a ≠ b →
      Fintype.card ↑(Cv : Set W) + 1 ≤ Hv.degree a + Hv.degree b := by
    have hdeg_in : ∀ a : ↑(Cv : Set W),
        (a.1 = v → G.degree a.1 ≤ Hv.degree a + 2) ∧
        (a.1 ≠ v → G.degree a.1 ≤ Hv.degree a + 1) := by
      intro a
      constructor
      · intro hav
        have hsub : G.neighborFinset a.1 ⊆ (Hv.neighborFinset a).image Subtype.val ∪ {x, u} := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          rcases hCv_nbr a.1 a.2 w hw with h1 | h2 | ⟨_, h3⟩
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨w, h1⟩,
              (SimpleGraph.mem_neighborFinset Hv a ⟨w, h1⟩).mpr hw, rfl⟩)
          · exact Finset.mem_union_right _ (by simp [h2])
          · exact Finset.mem_union_right _ (by simp [h3])
        have hc := Finset.card_le_card hsub
        have hv1 := Finset.card_union_le ((Hv.neighborFinset a).image Subtype.val) {x, u}
        have him := Finset.card_image_le (s := Hv.neighborFinset a) (f := Subtype.val)
        have h2 : ({x, u} : Finset W).card ≤ 2 := Finset.card_le_two
        rw [SimpleGraph.degree, SimpleGraph.degree]
        omega
      · intro hav
        have hsub : G.neighborFinset a.1 ⊆ (Hv.neighborFinset a).image Subtype.val ∪ {x} := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          rcases hCv_nbr a.1 a.2 w hw with h1 | h2 | ⟨h3, _⟩
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨w, h1⟩,
              (SimpleGraph.mem_neighborFinset Hv a ⟨w, h1⟩).mpr hw, rfl⟩)
          · exact Finset.mem_union_right _ (by simp [h2])
          · exact False.elim (hav h3)
        have hc := Finset.card_le_card hsub
        have hv1 := Finset.card_union_le ((Hv.neighborFinset a).image Subtype.val) {x}
        have him := Finset.card_image_le (s := Hv.neighborFinset a) (f := Subtype.val)
        simp only [Finset.card_singleton] at hv1
        rw [SimpleGraph.degree, SimpleGraph.degree]
        omega
    intro a b hab
    have hda := hdeg a.1
    have hdb := hdeg b.1
    by_cases hav : a.1 = v
    · have hbv : b.1 ≠ v := fun h => hab (Subtype.ext (hav.trans h.symm))
      have ha1 := (hdeg_in a).1 hav
      have hb1 := (hdeg_in b).2 hbv
      omega
    · by_cases hbv : b.1 = v
      · have ha1 := (hdeg_in a).2 hav
        have hb1 := (hdeg_in b).1 hbv
        omega
      · have ha1 := (hdeg_in a).2 hav
        have hb1 := (hdeg_in b).2 hbv
        omega
  -- Obtain Hamiltonian paths in Hu (from u to y) and Hv (from z to v)
  have : NeZero n := ⟨by omega⟩
  set mu := Fintype.card ↑(Cu : Set W)
  set mv := Fintype.card ↑(Cv : Set W)
  have hmuv : mu + mv + 1 = n := by omega
  rcases ore_ham_connected (by omega) Hu hHu_deg
      (s := ⟨u, hu_Cu⟩) (t := ⟨y, hy_Cu⟩) (fun h => hyu (congrArg Subtype.val h).symm) with
    ⟨pu, hpu0, hpul, hpu_start, hpu_end, hpu_adj⟩
  rcases ore_ham_connected (by omega) Hv hHv_deg
      (s := ⟨z, hz_Cv⟩) (t := ⟨v, hv_Cv⟩) (fun h => hzv (congrArg Subtype.val h)) with
    ⟨pv, hpv0, hpvl, hpv_start, hpv_end, hpv_adj⟩
  -- Glue into a spanning cycle of G on ZMod n
  let g : Fin n → W := fun i =>
    if h1 : i.1 < mu then (pu ⟨i.1, h1⟩).1
    else if i.1 = mu then x
    else (pv ⟨i.1 - mu - 1, by have := i.2; omega⟩).1
  have hg_inj : Function.Injective g := by
    intro i j hij
    ext
    dsimp only [g] at hij
    split_ifs at hij with hi1 hj1 hj2 hi2 hj3 hj4 hi3 hj5
    · have := congrArg Fin.val (pu.injective (Subtype.ext hij))
      simpa using this
    · exact False.elim (hx_not_Cu (hij ▸ (pu ⟨i.1, hi1⟩).2))
    · exact False.elim (Finset.disjoint_left.mp hCu_disj_Cv (pu ⟨i.1, hi1⟩).2 (hij ▸ (pv _).2))
    · exact False.elim (hx_not_Cu (hij.symm ▸ (pu ⟨j.1, hj3⟩).2))
    · omega
    · exact False.elim (hx_not_Cv (hij ▸ (pv _).2))
    · exact False.elim (Finset.disjoint_left.mp hCu_disj_Cv (hij.symm ▸ (pu ⟨j.1, hi3⟩).2) (pv _).2)
    · exact False.elim (hx_not_Cv (hij.symm ▸ (pv _).2))
    · have := congrArg Fin.val (pv.injective (Subtype.ext hij))
      dsimp at this; omega
  let f0 : ZMod n → W := fun a => g ⟨a.val, a.val_lt⟩
  have hf0_inj : Function.Injective f0 := fun a b hab =>
    ZMod.val_injective n (congrArg Fin.val (hg_inj hab))
  have hf0_bij : Function.Bijective f0 :=
    (Fintype.bijective_iff_injective_and_card f0).mpr ⟨hf0_inj, by simp [ZMod.card, n]⟩
  let f : ZMod n ≃ W := Equiv.ofBijective f0 hf0_bij
  have hf_apply : ∀ a : ZMod n, f a = g ⟨a.val, a.val_lt⟩ := fun _ => rfl
  have hval_one : (1 : ZMod n).val = 1 := by
    have h1n : 1 < n := by omega
    simpa using ZMod.val_natCast_of_lt h1n
  have hcyc : HasSpanningCycle G n := by
    refine ⟨f, fun a => ?_⟩
    rw [hf_apply a, hf_apply (a + 1)]
    have ha_lt := a.val_lt
    by_cases hlast : a.val + 1 = n
    · have hval0 : (a + 1).val = 0 := by
        rw [ZMod.val_add, hval_one, hlast, Nat.mod_self]
      have h1 : g ⟨a.val, ha_lt⟩ = v := by
        dsimp only [g]
        split_ifs with c1 c2
        · omega
        · omega
        · have heq : (⟨a.val - mu - 1, by omega⟩ : Fin mv) = ⟨mv - 1, hpvl⟩ := by
            ext; dsimp; omega
          rw [heq, hpv_end]
      have h2 : g ⟨(a + 1).val, (a + 1).val_lt⟩ = u := by
        dsimp only [g]
        split_ifs with c1 c2
        · have heq : (⟨(a + 1).val, c1⟩ : Fin mu) = ⟨0, hpu0⟩ := by
            ext; dsimp; exact hval0
          rw [heq, hpu_start]
        · omega
        · omega
      rw [h1, h2]; exact huv.symm
    · have hval_succ : (a + 1).val = a.val + 1 := by
        rw [ZMod.val_add, hval_one, Nat.mod_eq_of_lt (by omega)]
      by_cases h1 : a.val + 1 < mu
      · have ga : g ⟨a.val, ha_lt⟩ = (pu ⟨a.val, by omega⟩).1 := by
          dsimp only [g]; split_ifs <;> first | rfl | omega
        have ga1 : g ⟨(a + 1).val, (a + 1).val_lt⟩ = (pu ⟨a.val + 1, h1⟩).1 := by
          dsimp only [g]; split_ifs with c1 c2
          · congr 2; ext; dsimp; exact hval_succ
          · omega
          · omega
        rw [ga, ga1]; exact hpu_adj a.val h1
      · by_cases h2 : a.val + 1 = mu
        · have ga : g ⟨a.val, ha_lt⟩ = y := by
            dsimp only [g]; split_ifs with c1 c2
            · have heq : (⟨a.val, c1⟩ : Fin mu) = ⟨mu - 1, hpul⟩ := by ext; dsimp; omega
              rw [heq, hpu_end]
            · omega
            · omega
          have ga1 : g ⟨(a + 1).val, (a + 1).val_lt⟩ = x := by
            dsimp only [g]; split_ifs <;> first | rfl | omega
          rw [ga, ga1]; exact hxy.symm
        · by_cases h3 : a.val = mu
          · have ga : g ⟨a.val, ha_lt⟩ = x := by
              dsimp only [g]; split_ifs <;> first | rfl | omega
            have ga1 : g ⟨(a + 1).val, (a + 1).val_lt⟩ = z := by
              dsimp only [g]; split_ifs with c1 c2
              · omega
              · omega
              · have heq : (⟨(a + 1).val - mu - 1, by omega⟩ : Fin mv) = ⟨0, hpv0⟩ := by
                  ext; dsimp; omega
                rw [heq, hpv_start]
            rw [ga, ga1]; exact hxz
          · have hmu_lt : mu < a.val := by omega
            have hstep_lt : (a.val - mu - 1) + 1 < mv := by omega
            have ga : g ⟨a.val, ha_lt⟩ = (pv ⟨a.val - mu - 1, by omega⟩).1 := by
              dsimp only [g]; split_ifs <;> first | rfl | omega
            have ga1 : g ⟨(a + 1).val, (a + 1).val_lt⟩ = (pv ⟨a.val - mu - 1 + 1, hstep_lt⟩).1 := by
              dsimp only [g]; split_ifs with c1 c2
              · omega
              · omega
              · congr 2; ext; dsimp; omega
            rw [ga, ga1]; exact hpv_adj (a.val - mu - 1) hstep_lt
  have hdeg3 : ∀ w : W, 3 ≤ G.degree w := fun w => by have := hdeg w; omega
  exact not_hasSpanningCycle_of_minTough_deg_ge_3 hG (by omega) hdeg3 hcyc

private lemma card_eq_sum_comp_card {W : Type*} [Fintype W] (H : SimpleGraph W)
    [Fintype H.ConnectedComponent] [DecidableEq H.ConnectedComponent] :
    ∑ c : H.ConnectedComponent,
      (Finset.univ.filter (fun w : W => H.connectedComponentMk w = c)).card =
      Fintype.card W := by
  have := Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk)
    (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset H.ConnectedComponent))
    (fun w _ => Finset.mem_univ _)
  rw [Finset.card_univ] at this
  exact this.symm

private lemma card_compl_subtype {W : Type*} [Fintype W] (S : Set W) [Fintype ↑Sᶜ] :
    Fintype.card ↑Sᶜ = Fintype.card W - S.ncard := by
  have h1 := Set.ncard_add_ncard_compl S
  have h2 : Sᶜ.ncard = Fintype.card ↑Sᶜ := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h3 : Nat.card W = Fintype.card W := Nat.card_eq_fintype_card
  omega

private lemma card_filter_add_card_filter_not_univ {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter (fun x => ¬ p x)).card =
      Fintype.card α := by
  have := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α)) (p := p) (f := fun _ => 1)
  simpa using this

private lemma witness_card_ge_minDeg {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (_hG : IsMinimallyTough G 1) (_hn : 5 ≤ Fintype.card W)
    {δ : ℕ} (hδ_lb : Fintype.card W + 4 ≤ 3 * δ) (hδ : ∀ v : W, δ ≤ G.degree v)
    {u v : W} (huv : G.Adj u v)
    {S : Set W} (hu : u ∉ S) (hv : v ∉ S)
    (hnr : ¬ ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
    (hS2 : 2 ≤ S.ncard)
    (hnc : numComponents (G.deleteEdges {s(u, v)}) S = S.ncard + 1)
    (hGnc : numComponents G S = S.ncard) :
    δ ≤ S.ncard ∧ 2 * S.ncard + 1 ≤ Fintype.card W := by
  classical
  set n := Fintype.card W with hn_def
  set k := S.ncard with hk_def
  let H' := (G.deleteEdges {s(u, v)}).induce Sᶜ
  have hcard_Sc : Fintype.card ↑Sᶜ = n - k := card_compl_subtype S
  have hcard_H' : Fintype.card H'.ConnectedComponent = k + 1 := by
    have := hnc
    unfold numComponents at this
    rw [Nat.card_eq_fintype_card] at this
    exact this
  -- First: 2 * k + 1 ≤ n
  have h2k1 : 2 * k + 1 ≤ n := by
    have hle : Nat.card H'.ConnectedComponent ≤ Nat.card ↑Sᶜ :=
      Nat.card_le_card_of_surjective H'.connectedComponentMk
        (fun c => c.ind (fun w => ⟨w, rfl⟩))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
    omega
  -- Second: n < 3 * k (no medium cutset 2 ≤ k ≤ n / 3)
  have h3k_gt : n < 3 * k := by
    by_contra hle3k
    push Not at hle3k
    let compV : H'.ConnectedComponent → Finset ↑Sᶜ := fun c =>
      Finset.univ.filter (fun w : ↑Sᶜ => H'.connectedComponentMk w = c)
    let cu : H'.ConnectedComponent := H'.connectedComponentMk ⟨u, hu⟩
    let cv : H'.ConnectedComponent := H'.connectedComponentMk ⟨v, hv⟩
    have hcuv : cu ≠ cv := fun h => hnr (ConnectedComponent.exact h)
    have hcu_lb : δ ≤ (compV cu).card + k := by
      have hu_mem : ⟨u, hu⟩ ∈ compV cu := by simp [compV, cu]
      have hsub : G.neighborFinset u ⊆
          ((compV cu).erase ⟨u, hu⟩).image Subtype.val ∪ S.toFinset ∪ {v} := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        by_cases hzv : z = v
        · exact Finset.mem_union_right _ (by simp [hzv])
        · by_cases hzS : z ∈ S
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Set.mem_toFinset.mpr hzS))
          · apply Finset.mem_union_left; apply Finset.mem_union_left
            have hne_e : s(u, z) ≠ s(u, v) := fun heq => by
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hzv h2
              · exact G.ne_of_adj huv h1
            have hadj' : H'.Adj ⟨u, hu⟩ ⟨z, hzS⟩ :=
              SimpleGraph.deleteEdges_adj.mpr ⟨hz, hne_e⟩
            refine Finset.mem_image.mpr ⟨⟨z, hzS⟩, ?_, rfl⟩
            refine Finset.mem_erase.mpr ⟨fun h => G.ne_of_adj hz (congrArg Subtype.val h).symm, ?_⟩
            simp only [compV, cu, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ConnectedComponent.sound hadj'.symm.reachable
      have hc := Finset.card_le_card hsub
      have h1 := Finset.card_union_le (((compV cu).erase ⟨u, hu⟩).image Subtype.val ∪ S.toFinset) {v}
      have h2 := Finset.card_union_le (((compV cu).erase ⟨u, hu⟩).image Subtype.val) S.toFinset
      have him := Finset.card_image_le (s := (compV cu).erase ⟨u, hu⟩) (f := Subtype.val)
      have her : ((compV cu).erase ⟨u, hu⟩).card = (compV cu).card - 1 :=
        Finset.card_erase_of_mem hu_mem
      have hpos : 1 ≤ (compV cu).card := Finset.card_pos.mpr ⟨_, hu_mem⟩
      have hScard : S.toFinset.card = k := (Set.ncard_eq_toFinset_card' S).symm
      have hdu := hδ u
      rw [SimpleGraph.degree] at hdu
      simp only [Finset.card_singleton] at h1
      omega
    have hcv_lb : δ ≤ (compV cv).card + k := by
      have hv_mem : ⟨v, hv⟩ ∈ compV cv := by simp [compV, cv]
      have hsub : G.neighborFinset v ⊆
          ((compV cv).erase ⟨v, hv⟩).image Subtype.val ∪ S.toFinset ∪ {u} := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        by_cases hzu : z = u
        · exact Finset.mem_union_right _ (by simp [hzu])
        · by_cases hzS : z ∈ S
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Set.mem_toFinset.mpr hzS))
          · apply Finset.mem_union_left; apply Finset.mem_union_left
            have hne_e : s(v, z) ≠ s(u, v) := fun heq => by
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (G.ne_of_adj huv).symm h1
              · exact hzu h2
            have hadj' : H'.Adj ⟨v, hv⟩ ⟨z, hzS⟩ :=
              SimpleGraph.deleteEdges_adj.mpr ⟨hz, hne_e⟩
            refine Finset.mem_image.mpr ⟨⟨z, hzS⟩, ?_, rfl⟩
            refine Finset.mem_erase.mpr ⟨fun h => G.ne_of_adj hz (congrArg Subtype.val h).symm, ?_⟩
            simp only [compV, cv, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ConnectedComponent.sound hadj'.symm.reachable
      have hc := Finset.card_le_card hsub
      have h1 := Finset.card_union_le (((compV cv).erase ⟨v, hv⟩).image Subtype.val ∪ S.toFinset) {u}
      have h2 := Finset.card_union_le (((compV cv).erase ⟨v, hv⟩).image Subtype.val) S.toFinset
      have him := Finset.card_image_le (s := (compV cv).erase ⟨v, hv⟩) (f := Subtype.val)
      have her : ((compV cv).erase ⟨v, hv⟩).card = (compV cv).card - 1 :=
        Finset.card_erase_of_mem hv_mem
      have hpos : 1 ≤ (compV cv).card := Finset.card_pos.mpr ⟨_, hv_mem⟩
      have hScard : S.toFinset.card = k := (Set.ncard_eq_toFinset_card' S).symm
      have hdv := hδ v
      rw [SimpleGraph.degree] at hdv
      simp only [Finset.card_singleton] at h1
      omega
    have hother_lb : ∀ c : H'.ConnectedComponent, c ≠ cu → c ≠ cv →
        δ + 1 ≤ (compV c).card + k := by
      intro c hcu hcv
      induction c using ConnectedComponent.ind with | _ w =>
      have hw_mem : w ∈ compV (H'.connectedComponentMk w) := by simp [compV]
      have hwu : w.1 ≠ u := fun h => hcu (by congr 1; exact Subtype.ext h)
      have hwv : w.1 ≠ v := fun h => hcv (by congr 1; exact Subtype.ext h)
      have hsub : G.neighborFinset w.1 ⊆
          ((compV (H'.connectedComponentMk w)).erase w).image Subtype.val ∪ S.toFinset := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        by_cases hzS : z ∈ S
        · exact Finset.mem_union_right _ (Set.mem_toFinset.mpr hzS)
        · apply Finset.mem_union_left
          have hne_e : s(w.1, z) ≠ s(u, v) := fun heq => by
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hwu h1
            · exact hwv h1
          have hadj' : H'.Adj w ⟨z, hzS⟩ := SimpleGraph.deleteEdges_adj.mpr ⟨hz, hne_e⟩
          refine Finset.mem_image.mpr ⟨⟨z, hzS⟩, ?_, rfl⟩
          refine Finset.mem_erase.mpr ⟨fun h => G.ne_of_adj hz (congrArg Subtype.val h).symm, ?_⟩
          simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ConnectedComponent.sound hadj'.symm.reachable
      have hc := Finset.card_le_card hsub
      have h2 := Finset.card_union_le
        (((compV (H'.connectedComponentMk w)).erase w).image Subtype.val) S.toFinset
      have him := Finset.card_image_le
        (s := (compV (H'.connectedComponentMk w)).erase w) (f := Subtype.val)
      have her : ((compV (H'.connectedComponentMk w)).erase w).card =
          (compV (H'.connectedComponentMk w)).card - 1 := Finset.card_erase_of_mem hw_mem
      have hpos : 1 ≤ (compV (H'.connectedComponentMk w)).card := Finset.card_pos.mpr ⟨_, hw_mem⟩
      have hScard : S.toFinset.card = k := (Set.ncard_eq_toFinset_card' S).symm
      have hdw := hδ w.1
      rw [SimpleGraph.degree] at hdw
      omega
    have hsum_eq : ∑ c : H'.ConnectedComponent, ((compV c).card + k) = (n - k) + (k + 1) * k := by
      rw [Finset.sum_add_distrib, card_eq_sum_comp_card H', hcard_Sc, Finset.sum_const,
          Finset.card_univ, hcard_H', smul_eq_mul]
    have hsum_lb : 2 * δ + (k - 1) * (δ + 1) ≤ ∑ c : H'.ConnectedComponent, ((compV c).card + k) := by
      let rest : Finset H'.ConnectedComponent := (Finset.univ.erase cu).erase cv
      have hrest_card : rest.card = k - 1 := by
        have h1 : cv ∈ (Finset.univ : Finset H'.ConnectedComponent).erase cu :=
          Finset.mem_erase.mpr ⟨hcuv.symm, Finset.mem_univ cv⟩
        rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ cu),
            Finset.card_univ, hcard_H']
        omega
      have hsplit : ∑ c : H'.ConnectedComponent, ((compV c).card + k) =
          ((compV cu).card + k) + ((compV cv).card + k) +
          ∑ c ∈ rest, ((compV c).card + k) := by
        have h1 : cv ∈ (Finset.univ : Finset H'.ConnectedComponent).erase cu :=
          Finset.mem_erase.mpr ⟨hcuv.symm, Finset.mem_univ cv⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cu),
            ← Finset.add_sum_erase _ _ h1]
        ring
      have hrest_lb : (k - 1) * (δ + 1) ≤ ∑ c ∈ rest, ((compV c).card + k) := by
        calc (k - 1) * (δ + 1)
            = ∑ _c ∈ rest, (δ + 1) := by rw [Finset.sum_const, smul_eq_mul, hrest_card]
          _ ≤ ∑ c ∈ rest, ((compV c).card + k) := by
              refine Finset.sum_le_sum (fun c hc => ?_)
              have hc1 := Finset.mem_erase.mp hc
              have hc2 := Finset.mem_erase.mp hc1.2
              exact hother_lb c hc2.1 hc1.1
      omega
    have hz : (n : ℤ) + (k : ℤ) * (k : ℤ) ≥ 2 * (δ : ℤ) + ((k : ℤ) - 1) * ((δ : ℤ) + 1) := by
      have : 2 * δ + (k - 1) * (δ + 1) ≤ (n - k) + (k + 1) * k := hsum_eq ▸ hsum_lb
      have hkn : k ≤ n := by omega
      have h1k : 1 ≤ k := by omega
      zify [hkn, h1k] at this
      linarith
    have hδz : (n : ℤ) + 4 ≤ 3 * (δ : ℤ) := by exact_mod_cast hδ_lb
    have hkz : 2 ≤ (k : ℤ) := by exact_mod_cast hS2
    have h3kz : 3 * (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle3k
    have hprod : 0 ≤ ((k : ℤ) - 2) * ((n : ℤ) - 3 * (k : ℤ)) := by nlinarith
    nlinarith
  -- Third: δ ≤ k via singleton components of G - S
  have hδ_le_k : δ ≤ k := by
    let H := G.induce Sᶜ
    have hcard_H : Fintype.card H.ConnectedComponent = k := by
      have := hGnc
      unfold numComponents at this
      rw [Nat.card_eq_fintype_card] at this
      exact this
    let compG : H.ConnectedComponent → Finset ↑Sᶜ := fun c =>
      Finset.univ.filter (fun w : ↑Sᶜ => H.connectedComponentMk w = c)
    let C1 : Finset H.ConnectedComponent := Finset.univ.filter (fun c => (compG c).card = 1)
    have hC1_pos : 0 < C1.card := by
      have hsum_eq : ∑ c : H.ConnectedComponent, (compG c).card = n - k := by
        rw [card_eq_sum_comp_card H, hcard_Sc]
      have hsum_lb : C1.card + 2 * (k - C1.card) ≤ ∑ c : H.ConnectedComponent, (compG c).card := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => (compG c).card = 1)]
        have h1 : ∑ c ∈ Finset.univ.filter (fun c => (compG c).card = 1), (compG c).card = C1.card := by
          calc ∑ c ∈ C1, (compG c).card = ∑ _c ∈ C1, 1 :=
                Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2)
            _ = C1.card := by simp
        have h2 : 2 * (k - C1.card) ≤
            ∑ c ∈ Finset.univ.filter (fun c => ¬ (compG c).card = 1), (compG c).card := by
          have hcard2 : (Finset.univ.filter (fun c => ¬ (compG c).card = 1)).card = k - C1.card := by
            have := card_filter_add_card_filter_not_univ (fun c : H.ConnectedComponent => (compG c).card = 1)
            change C1.card + (Finset.univ.filter (fun c => ¬ (compG c).card = 1)).card = Fintype.card H.ConnectedComponent at this
            omega
          calc 2 * (k - C1.card)
              = ∑ _c ∈ Finset.univ.filter (fun c => ¬ (compG c).card = 1), 2 := by
                  rw [Finset.sum_const, smul_eq_mul, hcard2]; ring
            _ ≤ ∑ c ∈ Finset.univ.filter (fun c => ¬ (compG c).card = 1), (compG c).card := by
                  refine Finset.sum_le_sum (fun c hc => ?_)
                  have hne1 : (compG c).card ≠ 1 := (Finset.mem_filter.mp hc).2
                  have hpos : 1 ≤ (compG c).card := by
                    induction c using ConnectedComponent.ind with | _ w =>
                    exact Finset.card_pos.mpr ⟨w, by simp [compG]⟩
                  omega
        omega
      have hC1_le : C1.card ≤ k := by
        calc C1.card ≤ (Finset.univ : Finset H.ConnectedComponent).card := Finset.card_filter_le _ _
          _ = k := by rw [Finset.card_univ, hcard_H]
      omega
    rcases Finset.card_pos.mp hC1_pos with ⟨c, hc⟩
    have hc1 : (compG c).card = 1 := (Finset.mem_filter.mp hc).2
    rcases Finset.card_eq_one.mp hc1 with ⟨y, hy_eq⟩
    have hsub : G.neighborFinset y.1 ⊆ S.toFinset := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      by_contra hzS
      rw [Set.mem_toFinset] at hzS
      have hy_mem : y ∈ compG c := by rw [hy_eq]; exact Finset.mem_singleton_self y
      have hcy : H.connectedComponentMk y = c := (Finset.mem_filter.mp hy_mem).2
      have hz_mem : ⟨z, hzS⟩ ∈ compG c := by
        simp only [compG, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hcy]
        exact ConnectedComponent.sound (SimpleGraph.Adj.reachable (show H.Adj ⟨z, hzS⟩ y from hz.symm))
      rw [hy_eq, Finset.mem_singleton] at hz_mem
      exact G.ne_of_adj hz (congrArg Subtype.val hz_mem).symm
    have hcard := Finset.card_le_card hsub
    have hScard : S.toFinset.card = k := (Set.ncard_eq_toFinset_card' S).symm
    have hdy := hδ y.1
    rw [SimpleGraph.degree] at hdy
    omega
  exact ⟨hδ_le_k, h2k1⟩

/-! #### Block D: Algebraic contradiction and proof of Katona–Soltész–Varga Theorem 1.7 -/

private lemma algebraic_contradiction {n δ k m a s₀ p cw cx : ℤ}
    (hδ : n + 4 ≤ 3 * δ) (hk : δ ≤ k) (h2k : 2 * k + 1 ≤ n)
    (ha : 1 ≤ a) (hs₀ : 0 ≤ s₀) (hp0 : 0 ≤ p)
    (hI1 : (3 * k - n) * δ ≤ k * m)
    (hI2 : 2 * δ - 1 + cw + cx ≤ n)
    (hcw1 : 1 ≤ cw) (hcw2 : a + δ - k ≤ cw)
    (hcx : m - s₀ ≤ cx)
    (hI3a : δ + s₀ ≤ p + a + 1) (hI3b : p + m ≤ k)
    (hI4 : k ≤ a + δ → 2 * k + p * (a + δ - k) ≤ n) : False := by
  by_cases hA : a + δ ≤ k
  · have h1 : 2 * δ + m ≤ 2 * k + 1 := by omega
    have h3kn : 4 ≤ 3 * k - n := by omega
    have hn2k : 1 ≤ n - 2 * k := by omega
    have hkpos : 1 ≤ k := by omega
    have hprod : 0 ≤ (3 * k - n) * (n - 2 * k) := by nlinarith
    have hmul : 3 * k * (2 * δ + m) ≤ 3 * k * (2 * k + 1) := by nlinarith
    have h5kn : 0 ≤ 5 * k - n := by omega
    have h5δ : (5 * k - n) * (n + 4) ≤ 3 * (5 * k - n) * δ := by nlinarith
    nlinarith
  · set b := a + δ - k
    have hb1 : 1 ≤ b := by omega
    have hI4b : 2 * k + p * b ≤ n := hI4 (by omega)
    by_cases hB1 : b ≤ 2 * δ - k - 2
    · have hp_lb : 2 * δ - k - b - 1 ≤ p := by omega
      have hprod : 0 ≤ (b - 1) * (2 * δ - k - 2 - b) := by nlinarith
      have hpb : b * (2 * δ - k - b - 1) ≤ p * b := by nlinarith
      nlinarith
    · have hb_lb : 2 * δ - k - 1 ≤ b := by omega
      have hP0 : 4 * δ - k - n + m - 2 ≤ p := by omega
      have hkpos : 1 ≤ k := by omega
      have h3kn : 4 ≤ 3 * k - n := by omega
      have hnk : 1 ≤ n - k := by omega
      have hprod : 0 ≤ (3 * k - n) * (n - k) := by nlinarith
      have h7kn : 0 ≤ 7 * k - n := by omega
      have h7δ : (7 * k - n) * (n + 4) ≤ 3 * (7 * k - n) * δ := by nlinarith
      have hp_ge2 : 2 ≤ p := by
        have hpos : 0 < 3 * k * (p - 2) := by nlinarith
        nlinarith
      have hbd_pos : 1 ≤ 2 * δ - k - 1 := by omega
      have hpb : 2 * (2 * δ - k - 1) ≤ p * b := by nlinarith
      nlinarith

theorem kriesell_conjecture.variants.katona_soltesz_varga (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsMinimallyTough G 1) :
    ∃ v, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) / 3 + 1 := by
  classical
  by_contra h
  push Not at h
  set n := Fintype.card V with hn_def
  -- From HasToughness G 1, G is not complete, so V has two nonadjacent vertices
  rcases exists_nonadj_of_hasToughness hG.1 with ⟨u₀, v₀, hu₀v₀, hna₀⟩
  have hdeg_nat : ∀ v : V, n + 4 ≤ 3 * G.degree v := by
    intro v
    have hv := h v
    have hlt : (n : ℝ) + 3 < 3 * (G.degree v : ℝ) := by linarith
    have hlt_nat : n + 3 < 3 * G.degree v := by exact_mod_cast hlt
    omega
  have hdeg_le : G.degree u₀ ≤ n - 2 := by
    rw [SimpleGraph.degree]
    have hsub : G.neighborFinset u₀ ⊆ (Finset.univ.erase u₀).erase v₀ := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine Finset.mem_erase.mpr ⟨fun h => hna₀ (h ▸ hw), ?_⟩
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, Finset.mem_univ w⟩
    have hc := Finset.card_le_card hsub
    have hv_in : v₀ ∈ (Finset.univ : Finset V).erase u₀ :=
      Finset.mem_erase.mpr ⟨hu₀v₀.symm, Finset.mem_univ v₀⟩
    rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u₀),
        Finset.card_univ] at hc
    omega
  have hn5 : 5 ≤ n := by have := hdeg_nat u₀; omega
  -- Let δ be the minimum degree of G
  have hneV : (Finset.univ : Finset V).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  rcases Finset.exists_min_image Finset.univ (fun v => G.degree v) hneV with ⟨vmin, _, hvmin⟩
  set δ := G.degree vmin with hδ_def
  have hδ : ∀ v : V, δ ≤ G.degree v := fun v => hvmin v (Finset.mem_univ v)
  have hδ_lb : n + 4 ≤ 3 * δ := hdeg_nat vmin
  have hδ3 : 3 ≤ δ := by omega
  -- Pick any edge e₀ = s(u₀, w₀) of G (since G.degree u₀ ≥ δ ≥ 3 > 0)
  have hu₀_pos : 0 < (G.neighborFinset u₀).card := by
    have := hδ u₀; rw [SimpleGraph.degree] at this; omega
  rcases Finset.card_pos.mp hu₀_pos with ⟨w₀, hw₀⟩
  have hadj₀ : G.Adj u₀ w₀ := (SimpleGraph.mem_neighborFinset G u₀ w₀).mp hw₀
  -- Get witness cutset S for e₀
  rcases witness_cutset_of_minimally_one_tough hG (by omega) hadj₀ with
    ⟨S, hu₀S, hw₀S, hnr₀, hS_pos, hnc₀, hGnc₀⟩
  have hS2 : 2 ≤ S.ncard := witness_card_ge_two hG hn5 hdeg_nat hadj₀ hu₀S hw₀S hnr₀ hS_pos
  have hGnc : numComponents G S = S.ncard := hGnc₀ hS2
  have ⟨hδ_le_k, h2k1⟩ := witness_card_ge_minDeg hG hn5 hδ_lb hδ hadj₀ hu₀S hw₀S hnr₀ hS2 hnc₀ hGnc
  set k := S.ncard with hk_def
  -- Singleton components I of G - S
  let H := G.induce Sᶜ
  have hcard_H : Fintype.card H.ConnectedComponent = k := by
    have := hGnc; unfold numComponents at this; rwa [Nat.card_eq_fintype_card] at this
  have hcard_Sc : Fintype.card ↑Sᶜ = n - k := card_compl_subtype S
  let compG : H.ConnectedComponent → Finset ↑Sᶜ := fun c =>
    Finset.univ.filter (fun z : ↑Sᶜ => H.connectedComponentMk z = c)
  have hcompG_ne : ∀ c : H.ConnectedComponent, (compG c).Nonempty := fun c => by
    induction c using ConnectedComponent.ind with | _ z => exact ⟨z, by simp [compG]⟩
  let repH : H.ConnectedComponent → ↑Sᶜ := fun c => Classical.choose (hcompG_ne c)
  have hrepH_mk : ∀ c : H.ConnectedComponent, H.connectedComponentMk (repH c) = c := fun c =>
    (Finset.mem_filter.mp (Classical.choose_spec (hcompG_ne c))).2
  let I : Finset V := Finset.univ.filter (fun z => z ∉ S ∧ ∀ y, G.Adj z y → y ∈ S)
  have hI_lb : 3 * k ≤ n + I.card := by
    let C1 : Finset H.ConnectedComponent := Finset.univ.filter (fun c => (compG c).card = 1)
    have hC1_le_I : C1.card ≤ I.card := by
      let f1 : H.ConnectedComponent → V := fun c => (repH c).1
      have hf1_mem : ∀ c ∈ C1, f1 c ∈ I := by
        intro c hc
        have hc1 : (compG c).card = 1 := (Finset.mem_filter.mp hc).2
        have hy_mem : repH c ∈ compG c := Classical.choose_spec (hcompG_ne c)
        have hcy : H.connectedComponentMk (repH c) = c := hrepH_mk c
        rcases Finset.card_eq_one.mp hc1 with ⟨y1, hy1⟩
        have hy_eq : repH c = y1 := Finset.mem_singleton.mp (hy1 ▸ hy_mem)
        simp only [I, f1, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(repH c).2, fun z hadj => ?_⟩
        by_contra hzS
        have hz_mem : ⟨z, hzS⟩ ∈ compG c := by
          simp only [compG, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hcy]
          exact ConnectedComponent.sound
            (SimpleGraph.Adj.reachable (show H.Adj ⟨z, hzS⟩ (repH c) from hadj.symm))
        have hzy : (⟨z, hzS⟩ : ↑Sᶜ) = repH c := by
          rw [hy_eq]; exact Finset.mem_singleton.mp (hy1 ▸ hz_mem)
        exact G.ne_of_adj hadj (congrArg Subtype.val hzy).symm
      have hf1_inj : Set.InjOn f1 ↑C1 := by
        intro c1 _ c2 _ heq
        rw [← hrepH_mk c1, ← hrepH_mk c2]
        congr 1; exact Subtype.ext heq
      calc C1.card = (C1.image f1).card := (Finset.card_image_of_injOn hf1_inj).symm
        _ ≤ I.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf1_mem)
    have hsum_eq : ∑ c : H.ConnectedComponent, (compG c).card = n - k := by
      rw [card_eq_sum_comp_card H, hcard_Sc]
    have hsum_lb : C1.card + 2 * (k - C1.card) ≤ ∑ c : H.ConnectedComponent, (compG c).card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => (compG c).card = 1)]
      have h1 : ∑ c ∈ Finset.univ.filter (fun c => (compG c).card = 1), (compG c).card = C1.card := by
        calc ∑ c ∈ C1, (compG c).card = ∑ _c ∈ C1, 1 :=
              Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2)
          _ = C1.card := by simp
      have h2 : 2 * (k - C1.card) ≤
          ∑ c ∈ Finset.univ.filter (fun c => ¬ (compG c).card = 1), (compG c).card := by
        have hcard2 : (Finset.univ.filter (fun c => ¬ (compG c).card = 1)).card = k - C1.card := by
          have := card_filter_add_card_filter_not_univ (fun c : H.ConnectedComponent => (compG c).card = 1)
          change C1.card + (Finset.univ.filter (fun c => ¬ (compG c).card = 1)).card = Fintype.card H.ConnectedComponent at this
          omega
        calc 2 * (k - C1.card)
            = ∑ _c ∈ Finset.univ.filter (fun c => ¬ (compG c).card = 1), 2 := by
                rw [Finset.sum_const, smul_eq_mul, hcard2]; ring
          _ ≤ ∑ c ∈ Finset.univ.filter (fun c => ¬ (compG c).card = 1), (compG c).card := by
                refine Finset.sum_le_sum (fun c hc => ?_)
                have hne1 : (compG c).card ≠ 1 := (Finset.mem_filter.mp hc).2
                have hpos : 1 ≤ (compG c).card := Finset.card_pos.mpr (hcompG_ne c)
                omega
      omega
    have hC1_le : C1.card ≤ k := by
      calc C1.card ≤ (Finset.univ : Finset H.ConnectedComponent).card := Finset.card_filter_le _ _
        _ = k := by rw [Finset.card_univ, hcard_H]
    omega
  -- Double-count edges between S and I to find x ∈ S maximizing m = |N(x) ∩ I|
  have hS_ne : S.toFinset.Nonempty := Finset.card_pos.mp (by rw [← Set.ncard_eq_toFinset_card']; omega)
  rcases Finset.exists_max_image S.toFinset (fun z => (I.filter (G.Adj z)).card) hS_ne with
    ⟨x, hx_fin, hx_max⟩
  have hxS : x ∈ S := Set.mem_toFinset.mp hx_fin
  let M : Finset V := I.filter (G.Adj x)
  set m := M.card with hm_def
  have hkm : (3 * k - n) * δ ≤ k * m := by
    have hdouble : ∑ z ∈ S.toFinset, (I.filter (G.Adj z)).card =
        ∑ y ∈ I, (S.toFinset.filter (G.Adj y)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
      by_cases hzy : G.Adj z y
      · simp [hzy, hzy.symm]
      · have hyz : ¬ G.Adj y z := fun h => hzy h.symm
        simp [hzy, hyz]
    have hupper : ∑ z ∈ S.toFinset, (I.filter (G.Adj z)).card ≤ k * m := by
      calc ∑ z ∈ S.toFinset, (I.filter (G.Adj z)).card
          ≤ ∑ _z ∈ S.toFinset, m := Finset.sum_le_sum (fun z hz => hx_max z hz)
        _ = k * m := by rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card']
    have hlower : I.card * δ ≤ ∑ y ∈ I, (S.toFinset.filter (G.Adj y)).card := by
      calc I.card * δ = ∑ _y ∈ I, δ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ I, (S.toFinset.filter (G.Adj y)).card := by
            refine Finset.sum_le_sum (fun y hy => ?_)
            have hy_prop := (Finset.mem_filter.mp hy).2
            have hsub : G.neighborFinset y ⊆ S.toFinset.filter (G.Adj y) := by
              intro z hz
              rw [SimpleGraph.mem_neighborFinset] at hz
              exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (hy_prop.2 z hz), hz⟩
            have hc := Finset.card_le_card hsub
            have hdy := hδ y
            rw [SimpleGraph.degree] at hdy
            omega
    have h1 : (3 * k - n) * δ ≤ I.card * δ := Nat.mul_le_mul_right δ (by omega)
    omega
  have hm_ge3 : 3 ≤ m := by
    have h3kn : 4 ≤ 3 * k - n := by omega
    have : 4 * δ ≤ (3 * k - n) * δ := Nat.mul_le_mul_right δ h3kn
    have : 2 * k < 4 * δ := by omega
    by_contra hlt3
    have : k * m ≤ 2 * k := by
      have hm2 : m ≤ 2 := by omega
      calc k * m ≤ k * 2 := Nat.mul_le_mul_left k hm2
        _ = 2 * k := by ring
    omega
  -- Pick w ∈ M = N(x) ∩ I
  rcases Finset.card_pos.mp (by omega : 0 < M.card) with ⟨w, hwM⟩
  have ⟨hwI, hxw⟩ := Finset.mem_filter.mp hwM
  have ⟨hwS, hw_nbr_S⟩ := (Finset.mem_filter.mp hwI).2
  have hwx : G.Adj w x := hxw.symm
  -- Get witness cutset S' for edge e' = s(w, x)
  rcases witness_cutset_of_minimally_one_tough hG (by omega) hwx with
    ⟨S', hwS', hxS', hnr', hS'_pos, hnc', hGnc'⟩
  have hS'2 : 2 ≤ S'.ncard := witness_card_ge_two hG hn5 hdeg_nat hwx hwS' hxS' hnr' hS'_pos
  have hGnc'_eq : numComponents G S' = S'.ncard := hGnc' hS'2
  have ⟨hδ_le_k', h2k'1⟩ :=
    witness_card_ge_minDeg hG hn5 hδ_lb hδ hwx hwS' hxS' hnr' hS'2 hnc' hGnc'_eq
  set k' := S'.ncard with hk'_def
  -- Define A = S \ S', G' = (G - wx) - S', good components, D_good, S₁, S₀
  let G' := (G.deleteEdges {s(w, x)}).induce S'ᶜ
  have hcard_G' : Fintype.card G'.ConnectedComponent = k' + 1 := by
    have := hnc'; unfold numComponents at this; rwa [Nat.card_eq_fintype_card] at this
  have hcard_S'c : Fintype.card ↑S'ᶜ = n - k' := card_compl_subtype S'
  let compG' : G'.ConnectedComponent → Finset ↑S'ᶜ := fun c =>
    Finset.univ.filter (fun z : ↑S'ᶜ => G'.connectedComponentMk z = c)
  have hcompG'_ne : ∀ c : G'.ConnectedComponent, (compG' c).Nonempty := fun c => by
    induction c using ConnectedComponent.ind with | _ z => exact ⟨z, by simp [compG']⟩
  let repG' : G'.ConnectedComponent → ↑S'ᶜ := fun c => Classical.choose (hcompG'_ne c)
  have hrepG'_mk : ∀ c : G'.ConnectedComponent, G'.connectedComponentMk (repG' c) = c := fun c =>
    (Finset.mem_filter.mp (Classical.choose_spec (hcompG'_ne c))).2
  let cw_comp : G'.ConnectedComponent := G'.connectedComponentMk ⟨w, hwS'⟩
  let cx_comp : G'.ConnectedComponent := G'.connectedComponentMk ⟨x, hxS'⟩
  have hcwx_ne : cw_comp ≠ cx_comp := fun h => hnr' (ConnectedComponent.exact h)
  let A : Finset V := S.toFinset \ S'.toFinset
  set a := A.card with ha_def
  have hxA : x ∈ A := Finset.mem_sdiff.mpr ⟨hx_fin, fun h => hxS' (Set.mem_toFinset.mp h)⟩
  have ha1 : 1 ≤ a := Finset.card_pos.mpr ⟨x, hxA⟩
  have hS_inter_card : (S.toFinset ∩ S'.toFinset).card = k - a := by
    have h1 := Finset.card_sdiff_add_card_inter S.toFinset S'.toFinset
    change a + (S.toFinset ∩ S'.toFinset).card = S.toFinset.card at h1
    have hScard : S.toFinset.card = k := (Set.ncard_eq_toFinset_card' S).symm
    omega
  -- A component C of G' is "bad" if it intersects A ∪ {w}, else "good"
  let isBad : G'.ConnectedComponent → Prop := fun c =>
    ∃ z : ↑S'ᶜ, G'.connectedComponentMk z = c ∧ (z.1 ∈ A ∨ z.1 = w)
  let BadC : Finset G'.ConnectedComponent := Finset.univ.filter isBad
  let GoodC : Finset G'.ConnectedComponent := Finset.univ.filter (fun c => ¬ isBad c)
  have hBad_add_Good : BadC.card + GoodC.card = k' + 1 := by
    have := card_filter_add_card_filter_not_univ isBad
    change BadC.card + GoodC.card = Fintype.card G'.ConnectedComponent at this
    omega
  -- Every good component C is disjoint from S (hence lies in a unique component D of H = G - S)
  have hgood_disj_S : ∀ c ∈ GoodC, ∀ z : ↑S'ᶜ, G'.connectedComponentMk z = c → z.1 ∉ S := by
    intro c hc z hzc hzS
    have hnb : ¬ isBad c := (Finset.mem_filter.mp hc).2
    apply hnb
    refine ⟨z, hzc, Or.inl ?_⟩
    exact Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hzS, fun h => z.2 (Set.mem_toFinset.mp h)⟩
  have hgood_ne_w : ∀ c ∈ GoodC, ∀ z : ↑S'ᶜ, G'.connectedComponentMk z = c → z.1 ≠ w := by
    intro c hc z hzc hzw
    exact (Finset.mem_filter.mp hc).2 ⟨z, hzc, Or.inr hzw⟩
  -- Map each good component C of G' to the component D of H = G - S containing it
  have hgood_same_D : ∀ c ∈ GoodC, ∀ z₁ z₂ : ↑S'ᶜ,
      G'.connectedComponentMk z₁ = c → G'.connectedComponentMk z₂ = c →
      ∀ (h1 : z₁.1 ∉ S) (h2 : z₂.1 ∉ S),
      H.connectedComponentMk ⟨z₁.1, h1⟩ = H.connectedComponentMk ⟨z₂.1, h2⟩ := by
    intro c hc z₁ z₂ hz₁ hz₂ h1 h2
    have hr : G'.Reachable z₁ z₂ := ConnectedComponent.exact (hz₁.trans hz₂.symm)
    have hwalk : ∀ {a₁ a₂ : ↑S'ᶜ}, G'.Reachable a₁ a₂ →
        G'.connectedComponentMk a₁ = c →
        ∀ (ha₁ : a₁.1 ∉ S) (ha₂ : a₂.1 ∉ S),
        H.Reachable ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ := by
      intro a₁ a₂ hr'
      rcases hr' with ⟨pw⟩
      induction pw with
      | nil => intro _ _ _; exact SimpleGraph.Reachable.rfl
      | @cons y₁ y₂ y₃ hadj pw' ih =>
        intro hy₁c hy₁S hy₃S
        have hy₂c : G'.connectedComponentMk y₂ = c := by
          rw [← hy₁c]; exact ConnectedComponent.sound hadj.symm.reachable
        have hy₂S : y₂.1 ∉ S := hgood_disj_S c hc y₂ hy₂c
        have hadjH : H.Adj ⟨y₁.1, hy₁S⟩ ⟨y₂.1, hy₂S⟩ := hadj.1
        exact hadjH.reachable.trans (ih hy₂c hy₂S hy₃S)
    exact ConnectedComponent.sound (hwalk hr hz₁ h1 h2)
  let toD : G'.ConnectedComponent → H.ConnectedComponent := fun c =>
    if hc : c ∈ GoodC then
      H.connectedComponentMk ⟨(repG' c).1, hgood_disj_S c hc (repG' c) (hrepG'_mk c)⟩
    else H.connectedComponentMk ⟨w, hwS⟩
  have htoD_eq : ∀ c (hc : c ∈ GoodC) (z : ↑S'ᶜ) (hzc : G'.connectedComponentMk z = c)
      (hzS : z.1 ∉ S), toD c = H.connectedComponentMk ⟨z.1, hzS⟩ := by
    intro c hc z hzc hzS
    dsimp only [toD]
    split_ifs
    exact hgood_same_D c hc (repG' c) z (hrepG'_mk c) hzc _ hzS
  let Dgood : Finset H.ConnectedComponent := GoodC.image toD
  set p := Dgood.card with hp_def
  -- Partition S' \ S into S₁ (inside components D ∈ Dgood) and S₀ (the rest)
  let S₁ : Finset V := (S'.toFinset \ S.toFinset).filter
    (fun z => ∃ hzS : z ∉ S, H.connectedComponentMk ⟨z, hzS⟩ ∈ Dgood)
  let S₀ : Finset V := (S'.toFinset \ S.toFinset) \ S₁
  set s₁ := S₁.card with hs₁_def
  set s₀ := S₀.card with hs₀_def
  have hS'_part : k' = (k - a) + s₀ + s₁ := by
    have h1 : (S'.toFinset \ S.toFinset).card + (S'.toFinset ∩ S.toFinset).card = k' := by
      have := Finset.card_sdiff_add_card_inter S'.toFinset S.toFinset
      rwa [← Set.ncard_eq_toFinset_card'] at this
    have h2 : s₀ + s₁ = (S'.toFinset \ S.toFinset).card := by
      have hsub : S₁ ⊆ S'.toFinset \ S.toFinset := Finset.filter_subset _ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    have h3 : (S'.toFinset ∩ S.toFinset).card = k - a := by
      rw [Finset.inter_comm]; exact hS_inter_card
    omega
  -- Verify (I3b): p + m ≤ k (none of the m singletons in M lie in Dgood)
  have hI3b : p + m ≤ k := by
    let Mcomp : Finset H.ConnectedComponent := M.image (fun b =>
      if hb : b ∉ S then H.connectedComponentMk ⟨b, hb⟩ else H.connectedComponentMk ⟨w, hwS⟩)
    have hM_notS : ∀ b ∈ M, b ∉ S := fun b hb =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1
    have hM_nbrS : ∀ b ∈ M, ∀ y, G.Adj b y → y ∈ S := fun b hb =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.2
    have hMcomp_card : Mcomp.card = m := by
      apply Finset.card_image_of_injOn
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 := hM_notS b₁ hb₁
      have h2 := hM_notS b₂ hb₂
      dsimp only at heq
      split_ifs at heq
      have hiso : ∀ z : ↑Sᶜ, ¬ H.Adj ⟨b₁, h1⟩ z := fun z hadj =>
        z.2 (hM_nbrS b₁ hb₁ z.1 hadj)
      have := reachable_of_isolated hiso (ConnectedComponent.exact heq)
      exact congrArg Subtype.val this
    have hdisj : Disjoint Dgood Mcomp := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rcases Finset.mem_image.mp hd1 with ⟨c, hcGood, rfl⟩
      rcases Finset.mem_image.mp hd2 with ⟨b, hbM, hdb⟩
      have hbS : b ∉ S := hM_notS b hbM
      have hb_adj_x : G.Adj x b := (Finset.mem_filter.mp hbM).2
      split_ifs at hdb
      let z := repG' c
      have hzc : G'.connectedComponentMk z = c := hrepG'_mk c
      have hzS : z.1 ∉ S := hgood_disj_S c hcGood z hzc
      have hD_eq : H.connectedComponentMk ⟨b, hbS⟩ = H.connectedComponentMk ⟨z.1, hzS⟩ := by
        rw [hdb, htoD_eq c hcGood z hzc hzS]
      have hiso : ∀ y : ↑Sᶜ, ¬ H.Adj ⟨b, hbS⟩ y := fun y hadj =>
        y.2 (hM_nbrS b hbM y.1 hadj)
      have hbz : b = z.1 := congrArg Subtype.val (reachable_of_isolated hiso (ConnectedComponent.exact hD_eq))
      by_cases hbw : b = w
      · exact hgood_ne_w c hcGood z hzc (hbz.symm.trans hbw)
      · apply (Finset.mem_filter.mp hcGood).2
        have hne_e : s(z.1, x) ≠ s(w, x) := fun heq => by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hbw (hbz.trans h1)
          · exact hzS (h1.symm ▸ hxS)
        have hadj_zx : G.Adj z.1 x := hbz ▸ hb_adj_x.symm
        have hadj' : G'.Adj z ⟨x, hxS'⟩ :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hadj_zx, hne_e⟩
        refine ⟨⟨x, hxS'⟩, ?_, Or.inl hxA⟩
        rw [← hzc]
        exact ConnectedComponent.sound hadj'.symm.reachable
    have hunion : (Dgood ∪ Mcomp).card ≤ Fintype.card H.ConnectedComponent := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hMcomp_card, hcard_H] at hunion
    exact hunion
  -- Verify (I3a): δ + s₀ ≤ p + a + 1
  -- Step 1: BadC.card + δ ≤ k + 2
  have hBad_ub : BadC.card + δ ≤ k + 2 := by
    let extr : Finset V := S.toFinset \ G.neighborFinset w
    have hextr_card : extr.card + δ ≤ k := by
      have hsub : G.neighborFinset w ⊆ S.toFinset := fun z hz =>
        Set.mem_toFinset.mpr (hw_nbr_S z ((SimpleGraph.mem_neighborFinset G w z).mp hz))
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      change extr.card + (G.neighborFinset w).card = S.toFinset.card at h1
      have hScard : S.toFinset.card = k := (Set.ncard_eq_toFinset_card' S).symm
      have hdw := hδ w
      rw [SimpleGraph.degree] at hdw
      omega
    let g_bad : V → G'.ConnectedComponent := fun z =>
      if hz : z ∉ S' then G'.connectedComponentMk ⟨z, hz⟩ else cw_comp
    have hBad_sub : BadC ⊆ {cw_comp, cx_comp} ∪ extr.image g_bad := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨z, hzc, hzA | hzw⟩
      · by_cases hzx : z.1 = x
        · exact Finset.mem_union_left _ (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            right; rw [← hzc]; congr 1; exact Subtype.ext hzx)
        · by_cases hzw_adj : G.Adj w z.1
          · exact Finset.mem_union_left _ (by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              left
              have hne_e : s(w, z.1) ≠ s(w, x) := fun heq => by
                rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hzx h2
                · exact hwS (h1.symm ▸ hxS)
              have hadj' : G'.Adj ⟨w, hwS'⟩ z :=
                SimpleGraph.deleteEdges_adj.mpr ⟨hzw_adj, hne_e⟩
              rw [← hzc]; exact ConnectedComponent.sound hadj'.symm.reachable)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z.1,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzA).1,
                fun h => hzw_adj ((SimpleGraph.mem_neighborFinset G w z.1).mp h)⟩,
              by
                have hz' : z.1 ∉ S' := z.2
                simp only [g_bad, hz']
                exact hzc⟩)
      · exact Finset.mem_union_left _ (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          left; rw [← hzc]; congr 1; exact Subtype.ext hzw)
    have h1 := Finset.card_le_card hBad_sub
    have h2 := Finset.card_union_le {cw_comp, cx_comp} (extr.image g_bad)
    have h3 : ({cw_comp, cx_comp} : Finset G'.ConnectedComponent).card ≤ 2 := Finset.card_le_two
    have h4 := Finset.card_image_le (s := extr) (f := g_bad)
    omega
  -- Step 2: GoodC.card ≤ p + s₁ via 1-toughness of G on U := S ∪ S₁
  have hGood_ub : GoodC.card ≤ p + s₁ := by
    let U : Set V := S ∪ (S₁ : Set V)
    have hS_disj_S1 : Disjoint S.toFinset S₁ := by
      rw [Finset.disjoint_left]
      intro z hzS hz1
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).2 hzS
    have hU_card : U.ncard = k + s₁ := by
      rw [Set.ncard_eq_toFinset_card']
      have hU_eq : U.toFinset = S.toFinset ∪ S₁ := by
        ext z; simp [U]
      rw [hU_eq, Finset.card_union_of_disjoint hS_disj_S1, ← Set.ncard_eq_toFinset_card']
    let HU := G.induce Uᶜ
    -- Build an injection from (Finset.univ \ Dgood) ⊕ GoodC into HU.ConnectedComponent
    let Drest : Finset H.ConnectedComponent := Finset.univ \ Dgood
    have hDrest_card : Drest.card = k - p := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Dgood)
      change Drest.card + p = (Finset.univ : Finset H.ConnectedComponent).card at this
      rw [Finset.card_univ, hcard_H] at this
      omega
    -- Every vertex in a component D ∈ Drest is outside U
    have hDrest_notU : ∀ d ∈ Drest, ∀ z : ↑Sᶜ, H.connectedComponentMk z = d → z.1 ∉ U := by
      intro d hd z hzd hzU
      rcases hzU with hzS | hzS1
      · exact z.2 hzS
      · have hz1 : z.1 ∈ S₁ := hzS1
        rcases (Finset.mem_filter.mp hz1).2 with ⟨hzS, hd_in⟩
        have hdeq : H.connectedComponentMk ⟨z.1, hzS⟩ = d := by convert hzd
        rw [hdeq] at hd_in
        exact (Finset.mem_sdiff.mp hd).2 hd_in
    -- Every vertex in a good component C ∈ GoodC is outside U
    have hGood_notU : ∀ c ∈ GoodC, ∀ z : ↑S'ᶜ, G'.connectedComponentMk z = c → z.1 ∉ U := by
      intro c hc z hzc hzU
      rcases hzU with hzS | hzS1
      · exact hgood_disj_S c hc z hzc hzS
      · have hzS' : z.1 ∈ S' := Set.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzS1).1).1
        exact z.2 hzS'
    -- Define the injection ψ : ↑Drest ⊕ ↑GoodC → HU.ConnectedComponent
    let ψ : ↑Drest ⊕ ↑GoodC → HU.ConnectedComponent := fun s =>
      match s with
      | Sum.inl ⟨d, hd⟩ =>
        HU.connectedComponentMk ⟨(repH d).1, hDrest_notU d hd (repH d) (hrepH_mk d)⟩
      | Sum.inr ⟨c, hc⟩ =>
        HU.connectedComponentMk ⟨(repG' c).1, hGood_notU c hc (repG' c) (hrepG'_mk c)⟩
    -- Helper: any walk in HU lifts to a walk in H (since S ⊆ U)
    have hHU_to_H : ∀ {y₁ y₂ : ↑Uᶜ}, HU.Reachable y₁ y₂ →
        H.Reachable ⟨y₁.1, fun h => y₁.2 (Or.inl h)⟩ ⟨y₂.1, fun h => y₂.2 (Or.inl h)⟩ := by
      intro y₁ y₂ hr
      rcases hr with ⟨pw⟩
      induction pw with
      | nil => exact SimpleGraph.Reachable.rfl
      | @cons a₁ a₂ a₃ hadj _ ih =>
        exact (show H.Adj ⟨a₁.1, _⟩ ⟨a₂.1, _⟩ from hadj).reachable.trans ih
    -- Helper: any walk in HU starting inside a D ∈ Dgood stays in D and avoids S' and wx, hence lifts to G'!
    have hHU_to_G' : ∀ {y₁ y₂ : ↑Uᶜ}, HU.Reachable y₁ y₂ →
        H.connectedComponentMk ⟨y₁.1, fun h => y₁.2 (Or.inl h)⟩ ∈ Dgood →
        ∀ (hy₁' : y₁.1 ∉ S') (hy₂' : y₂.1 ∉ S'), G'.Reachable ⟨y₁.1, hy₁'⟩ ⟨y₂.1, hy₂'⟩ := by
      intro y₁ y₂ hr
      rcases hr with ⟨pw⟩
      induction pw with
      | nil => intro _ _ _; exact SimpleGraph.Reachable.rfl
      | @cons a₁ a₂ a₃ hadj _ ih =>
        intro ha₁D ha₁' ha₃'
        have ha₁S : a₁.1 ∉ S := fun h => a₁.2 (Or.inl h)
        have ha₂S : a₂.1 ∉ S := fun h => a₂.2 (Or.inl h)
        have ha₂D : H.connectedComponentMk ⟨a₂.1, ha₂S⟩ ∈ Dgood := by
          have : H.connectedComponentMk ⟨a₂.1, ha₂S⟩ = H.connectedComponentMk ⟨a₁.1, ha₁S⟩ :=
            ConnectedComponent.sound (show H.Adj ⟨a₂.1, ha₂S⟩ ⟨a₁.1, ha₁S⟩ from hadj.symm).reachable
          rwa [this]
        have ha₂' : a₂.1 ∉ S' := by
          intro hmem
          apply a₂.2
          right
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Set.mem_toFinset.mpr hmem, fun h => ha₂S (Set.mem_toFinset.mp h)⟩, ⟨ha₂S, ha₂D⟩⟩
        have hne_e : s(a₁.1, a₂.1) ≠ s(w, x) := fun heq => by
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ha₂S (h2.symm ▸ hxS)
          · exact ha₁S (h1.symm ▸ hxS)
        have hadj' : G'.Adj ⟨a₁.1, ha₁'⟩ ⟨a₂.1, ha₂'⟩ :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne_e⟩
        exact hadj'.reachable.trans (ih ha₂D ha₂' ha₃')
    have hψ_inj : Function.Injective ψ := by
      intro s₁' s₂' hψ
      rcases s₁' with ⟨d₁, hd₁⟩ | ⟨c₁, hc₁⟩ <;> rcases s₂' with ⟨d₂, hd₂⟩ | ⟨c₂, hc₂⟩
      · dsimp only [ψ] at hψ
        have hrH := hHU_to_H (ConnectedComponent.exact hψ)
        have : d₁ = d₂ := by
          rw [← hrepH_mk d₁, ← hrepH_mk d₂]
          exact ConnectedComponent.sound hrH
        exact congrArg Sum.inl (Subtype.ext this)
      · exfalso
        dsimp only [ψ] at hψ
        have hrH := hHU_to_H (ConnectedComponent.exact hψ)
        have hto2 := htoD_eq c₂ hc₂ (repG' c₂) (hrepG'_mk c₂)
          (hgood_disj_S c₂ hc₂ (repG' c₂) (hrepG'_mk c₂))
        have hd₁_eq : d₁ = toD c₂ := by
          rw [← hrepH_mk d₁, hto2]
          exact ConnectedComponent.sound hrH
        exact (Finset.mem_sdiff.mp hd₁).2 (hd₁_eq ▸ Finset.mem_image_of_mem toD hc₂)
      · exfalso
        dsimp only [ψ] at hψ
        have hrH := hHU_to_H (ConnectedComponent.exact hψ)
        have hto1 := htoD_eq c₁ hc₁ (repG' c₁) (hrepG'_mk c₁)
          (hgood_disj_S c₁ hc₁ (repG' c₁) (hrepG'_mk c₁))
        have hd₂_eq : d₂ = toD c₁ := by
          rw [← hrepH_mk d₂, hto1]
          exact ConnectedComponent.sound hrH.symm
        exact (Finset.mem_sdiff.mp hd₂).2 (hd₂_eq ▸ Finset.mem_image_of_mem toD hc₁)
      · dsimp only [ψ] at hψ
        have hto1 := htoD_eq c₁ hc₁ (repG' c₁) (hrepG'_mk c₁)
          (hgood_disj_S c₁ hc₁ (repG' c₁) (hrepG'_mk c₁))
        have hD1 : H.connectedComponentMk ⟨(repG' c₁).1,
            fun h => hGood_notU c₁ hc₁ (repG' c₁) (hrepG'_mk c₁) (Or.inl h)⟩ ∈ Dgood := by
          rw [← hto1]; exact Finset.mem_image_of_mem toD hc₁
        have hrG' := hHU_to_G' (ConnectedComponent.exact hψ) hD1 (repG' c₁).2 (repG' c₂).2
        have : c₁ = c₂ := by
          rw [← hrepG'_mk c₁, ← hrepG'_mk c₂]
          exact ConnectedComponent.sound hrG'
        exact congrArg Sum.inr (Subtype.ext this)
    have hncU_lb : (k - p) + GoodC.card ≤ numComponents G U := by
      unfold numComponents
      have hcard_le := Nat.card_le_card_of_injective ψ hψ_inj
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
          hDrest_card] at hcard_le
      exact hcard_le
    have hgt1 : 1 < numComponents G U := by omega
    have hT := hG.1.1 U hgt1
    rw [one_mul, hU_card] at hT
    have hT_nat : numComponents G U ≤ k + s₁ := by exact_mod_cast hT
    omega
  have hI3a : δ + s₀ ≤ p + a + 1 := by omega
  -- Verify (I2): 2 * δ - 1 + cw + cx ≤ n with cw ≥ 1, cw + k ≥ a + δ, cx + s₀ ≥ m
  set cw := (compG' cw_comp).card with hcw_def
  set cx := (compG' cx_comp).card with hcx_def
  have hcw1 : 1 ≤ cw := Finset.card_pos.mpr ⟨⟨w, hwS'⟩, by simp [compG', cw_comp]⟩
  have hcw2 : a + δ ≤ cw + k := by
    let inter : Finset V := (A.erase x) ∩ (G.neighborFinset w).erase x
    have hinter_lb : (a - 1) + (δ - 1) ≤ inter.card + (k - 1) := by
      have hsub : (A.erase x) ∪ ((G.neighborFinset w).erase x) ⊆ S.toFinset.erase x := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · have ⟨hzx, hzA⟩ := Finset.mem_erase.mp h1
          exact Finset.mem_erase.mpr ⟨hzx, (Finset.mem_sdiff.mp hzA).1⟩
        · have ⟨hzx, hzw⟩ := Finset.mem_erase.mp h2
          exact Finset.mem_erase.mpr ⟨hzx, Set.mem_toFinset.mpr
            (hw_nbr_S z ((SimpleGraph.mem_neighborFinset G w z).mp hzw))⟩
      have hc := Finset.card_le_card hsub
      have hinc := Finset.card_union_add_card_inter (A.erase x) ((G.neighborFinset w).erase x)
      change ((A.erase x) ∪ ((G.neighborFinset w).erase x)).card + inter.card =
        (A.erase x).card + ((G.neighborFinset w).erase x).card at hinc
      have hA_er : (A.erase x).card = a - 1 := Finset.card_erase_of_mem hxA
      have hN_er : ((G.neighborFinset w).erase x).card = G.degree w - 1 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w x).mpr hwx), SimpleGraph.degree]
      have hS_er : (S.toFinset.erase x).card = k - 1 := by
        rw [Finset.card_erase_of_mem hx_fin, ← Set.ncard_eq_toFinset_card']
      have hdw := hδ w
      omega
    have hinter_sub : inter ⊆ ((compG' cw_comp).erase ⟨w, hwS'⟩).image Subtype.val := by
      intro z hz
      have ⟨hzA_er, hzN_er⟩ := Finset.mem_inter.mp hz
      have ⟨hzx, hzA⟩ := Finset.mem_erase.mp hzA_er
      have hzS' : z ∉ S' := fun h => (Finset.mem_sdiff.mp hzA).2 (Set.mem_toFinset.mpr h)
      have hzw : G.Adj w z := (SimpleGraph.mem_neighborFinset G w z).mp (Finset.mem_erase.mp hzN_er).2
      have hne_e : s(w, z) ≠ s(w, x) := fun heq => by
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hzx h2
        · exact hwS (h1.symm ▸ hxS)
      have hadj' : G'.Adj ⟨w, hwS'⟩ ⟨z, hzS'⟩ := SimpleGraph.deleteEdges_adj.mpr ⟨hzw, hne_e⟩
      refine Finset.mem_image.mpr ⟨⟨z, hzS'⟩, ?_, rfl⟩
      refine Finset.mem_erase.mpr ⟨fun h => G.ne_of_adj hzw (congrArg Subtype.val h).symm, ?_⟩
      simp only [compG', cw_comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ConnectedComponent.sound hadj'.symm.reachable
    have hc := Finset.card_le_card hinter_sub
    have him := Finset.card_image_le (s := (compG' cw_comp).erase ⟨w, hwS'⟩) (f := Subtype.val)
    have her : ((compG' cw_comp).erase ⟨w, hwS'⟩).card = cw - 1 :=
      Finset.card_erase_of_mem (by simp [compG', cw_comp])
    omega
  have hcx_lb : m ≤ cx + s₀ := by
    have hM_sub : M ⊆ S₀ ∪ {w} ∪ ((compG' cx_comp).erase ⟨x, hxS'⟩).image Subtype.val := by
      intro b hbM
      have hbI : b ∈ I := (Finset.mem_filter.mp hbM).1
      have hb_adj_x : G.Adj x b := (Finset.mem_filter.mp hbM).2
      have hbS : b ∉ S := (Finset.mem_filter.mp hbI).2.1
      have hb_nbrS : ∀ y, G.Adj b y → y ∈ S := (Finset.mem_filter.mp hbI).2.2
      by_cases hbw : b = w
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hbw]))
      · by_cases hbS' : b ∈ S'
        · apply Finset.mem_union_left; apply Finset.mem_union_left
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Set.mem_toFinset.mpr hbS', fun h => hbS (Set.mem_toFinset.mp h)⟩, ?_⟩
          intro hbS1
          rcases (Finset.mem_filter.mp hbS1).2 with ⟨_, hd_in⟩
          rcases Finset.mem_image.mp hd_in with ⟨c, hcGood, hdc⟩
          let z := repG' c
          have hzc : G'.connectedComponentMk z = c := hrepG'_mk c
          have hzS : z.1 ∉ S := hgood_disj_S c hcGood z hzc
          have hDeq : H.connectedComponentMk ⟨b, hbS⟩ = H.connectedComponentMk ⟨z.1, hzS⟩ := by
            rw [← htoD_eq c hcGood z hzc hzS, hdc]
          have hiso : ∀ y : ↑Sᶜ, ¬ H.Adj ⟨b, hbS⟩ y := fun y hadj => y.2 (hb_nbrS y.1 hadj)
          have hbz : b = z.1 := congrArg Subtype.val (reachable_of_isolated hiso (ConnectedComponent.exact hDeq))
          exact z.2 (hbz ▸ hbS')
        · apply Finset.mem_union_right
          have hne_e : s(x, b) ≠ s(w, x) := fun heq => by
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hwS (h1 ▸ hxS)
            · exact hbw h2
          have hadj' : G'.Adj ⟨x, hxS'⟩ ⟨b, hbS'⟩ :=
            SimpleGraph.deleteEdges_adj.mpr ⟨hb_adj_x, hne_e⟩
          refine Finset.mem_image.mpr ⟨⟨b, hbS'⟩, ?_, rfl⟩
          refine Finset.mem_erase.mpr ⟨fun h => G.ne_of_adj hb_adj_x (congrArg Subtype.val h).symm, ?_⟩
          simp only [compG', cx_comp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ConnectedComponent.sound hadj'.symm.reachable
    have hc := Finset.card_le_card hM_sub
    have h1 := Finset.card_union_le (S₀ ∪ {w}) (((compG' cx_comp).erase ⟨x, hxS'⟩).image Subtype.val)
    have h2 := Finset.card_union_le S₀ {w}
    have him := Finset.card_image_le (s := (compG' cx_comp).erase ⟨x, hxS'⟩) (f := Subtype.val)
    have her : ((compG' cx_comp).erase ⟨x, hxS'⟩).card = cx - 1 :=
      Finset.card_erase_of_mem (by simp [compG', cx_comp])
    have hcx1 : 1 ≤ cx := Finset.card_pos.mpr ⟨⟨x, hxS'⟩, by simp [compG', cx_comp]⟩
    simp only [Finset.card_singleton] at h2
    omega
  have hI2 : 2 * δ - 1 + cw + cx ≤ n := by
    have hsum_eq : ∑ c : G'.ConnectedComponent, (compG' c).card = n - k' := by
      rw [card_eq_sum_comp_card G', hcard_S'c]
    let rest' : Finset G'.ConnectedComponent := (Finset.univ.erase cw_comp).erase cx_comp
    have hcx_in : cx_comp ∈ (Finset.univ : Finset G'.ConnectedComponent).erase cw_comp :=
      Finset.mem_erase.mpr ⟨hcwx_ne.symm, Finset.mem_univ cx_comp⟩
    have hrest'_card : rest'.card = k' - 1 := by
      rw [Finset.card_erase_of_mem hcx_in, Finset.card_erase_of_mem (Finset.mem_univ cw_comp),
          Finset.card_univ, hcard_G']
      omega
    have hsplit : ∑ c : G'.ConnectedComponent, (compG' c).card =
        cw + cx + ∑ c ∈ rest', (compG' c).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cw_comp),
          ← Finset.add_sum_erase _ _ hcx_in]
      ring
    have hrest'_lb : k' - 1 ≤ ∑ c ∈ rest', (compG' c).card := by
      calc k' - 1 = ∑ _c ∈ rest', 1 := by rw [Finset.sum_const, smul_eq_mul, hrest'_card, mul_one]
        _ ≤ ∑ c ∈ rest', (compG' c).card := Finset.sum_le_sum (fun c _ => by
            induction c using ConnectedComponent.ind with | _ z =>
            exact Finset.card_pos.mpr ⟨z, by simp [compG']⟩)
    omega
  -- Verify (I4): if k ≤ a + δ, then 2 * k + p * (a + δ - k) ≤ n
  have hI4 : k ≤ a + δ → 2 * k + p * (a + δ - k) ≤ n := by
    intro hkaδ
    have hD_lb : ∀ d ∈ Dgood, (a + δ - k) + 1 ≤ (compG d).card := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨c, hcGood, rfl⟩
      have hne_c : (compG' c).Nonempty := by
        induction c using ConnectedComponent.ind with | _ z => exact ⟨z, by simp [compG']⟩
      rcases hne_c with ⟨z, hz⟩
      have hzc : G'.connectedComponentMk z = c := (Finset.mem_filter.mp hz).2
      have hzS : z.1 ∉ S := hgood_disj_S c hcGood z hzc
      have hzw : z.1 ≠ w := hgood_ne_w c hcGood z hzc
      have hzx : z.1 ≠ x := fun h => hzS (h.symm ▸ hxS)
      let Dset : Finset V := (compG (toD c)).image Subtype.val
      let Cset : Finset V := (compG' c).image Subtype.val
      have hC_sub_D : Cset ⊆ Dset \ S'.toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
        have hy'c : G'.connectedComponentMk y' = c := (Finset.mem_filter.mp hy').2
        have hy'S : y'.1 ∉ S := hgood_disj_S c hcGood y' hy'c
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨⟨y'.1, hy'S⟩, ?_, rfl⟩,
          fun h => y'.2 (Set.mem_toFinset.mp h)⟩
        simp only [compG, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (htoD_eq c hcGood y' hy'c hy'S).symm
      have hnbr_sub : G.neighborFinset z.1 ⊆
          (Cset.erase z.1) ∪ (S.toFinset ∩ S'.toFinset) ∪ (Dset ∩ S'.toFinset) := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        by_cases hyS : y ∈ S
        · by_cases hyS' : y ∈ S'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨Set.mem_toFinset.mpr hyS, Set.mem_toFinset.mpr hyS'⟩))
          · exfalso
            have hne_e : s(z.1, y) ≠ s(w, x) := fun heq => by
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hzw h1
              · exact hzx h1
            have hadj' : G'.Adj z ⟨y, hyS'⟩ := SimpleGraph.deleteEdges_adj.mpr ⟨hy, hne_e⟩
            have hy_c : G'.connectedComponentMk ⟨y, hyS'⟩ = c := by
              rw [← hzc]; exact ConnectedComponent.sound hadj'.symm.reachable
            exact hgood_disj_S c hcGood ⟨y, hyS'⟩ hy_c hyS
        · by_cases hyS' : y ∈ S'
          · apply Finset.mem_union_right
            refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨⟨y, hyS⟩, ?_, rfl⟩,
              Set.mem_toFinset.mpr hyS'⟩
            simp only [compG, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [htoD_eq c hcGood z hzc hzS]
            exact ConnectedComponent.sound (show H.Adj ⟨y, hyS⟩ ⟨z.1, hzS⟩ from hy.symm).reachable
          · apply Finset.mem_union_left; apply Finset.mem_union_left
            have hne_e : s(z.1, y) ≠ s(w, x) := fun heq => by
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hzw h1
              · exact hzx h1
            have hadj' : G'.Adj z ⟨y, hyS'⟩ := SimpleGraph.deleteEdges_adj.mpr ⟨hy, hne_e⟩
            refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hy).symm,
              Finset.mem_image.mpr ⟨⟨y, hyS'⟩, ?_, rfl⟩⟩
            simp only [compG', Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hzc]; exact ConnectedComponent.sound hadj'.symm.reachable
      have hz_Cset : z.1 ∈ Cset := Finset.mem_image.mpr ⟨z, hz, rfl⟩
      have h1 := Finset.card_le_card hnbr_sub
      have h2 := Finset.card_union_le ((Cset.erase z.1) ∪ (S.toFinset ∩ S'.toFinset)) (Dset ∩ S'.toFinset)
      have h3 := Finset.card_union_le (Cset.erase z.1) (S.toFinset ∩ S'.toFinset)
      have her : (Cset.erase z.1).card = Cset.card - 1 := Finset.card_erase_of_mem hz_Cset
      have hC_pos : 1 ≤ Cset.card := Finset.card_pos.mpr ⟨_, hz_Cset⟩
      have hD_card : Dset.card = (compG (toD c)).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hCD : Cset.card + (Dset ∩ S'.toFinset).card ≤ Dset.card := by
        have hcd1 := Finset.card_le_card hC_sub_D
        have hcd2 := Finset.card_sdiff_add_card_inter Dset S'.toFinset
        omega
      have hdz := hδ z.1
      rw [SimpleGraph.degree] at hdz
      omega
    have hsum_eq : ∑ d : H.ConnectedComponent, (compG d).card = n - k := by
      rw [card_eq_sum_comp_card H, hcard_Sc]
    have hsum_lb : p * ((a + δ - k) + 1) + (k - p) ≤ ∑ d : H.ConnectedComponent, (compG d).card := by
      have hsplit : ∑ d : H.ConnectedComponent, (compG d).card =
          ∑ d ∈ Dgood, (compG d).card + ∑ d ∈ Finset.univ \ Dgood, (compG d).card := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; ext d; simp [or_comm]
      have h1 : p * ((a + δ - k) + 1) ≤ ∑ d ∈ Dgood, (compG d).card := by
        calc p * ((a + δ - k) + 1) = ∑ _d ∈ Dgood, ((a + δ - k) + 1) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ d ∈ Dgood, (compG d).card := Finset.sum_le_sum hD_lb
      have h2 : k - p ≤ ∑ d ∈ Finset.univ \ Dgood, (compG d).card := by
        have hrc : (Finset.univ \ Dgood).card = k - p := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Dgood)
          rw [Finset.card_univ, hcard_H] at this
          omega
        calc k - p = ∑ _d ∈ Finset.univ \ Dgood, 1 := by
              rw [Finset.sum_const, smul_eq_mul, hrc, mul_one]
          _ ≤ ∑ d ∈ Finset.univ \ Dgood, (compG d).card := Finset.sum_le_sum (fun d _ => by
              induction d using ConnectedComponent.ind with | _ z =>
              exact Finset.card_pos.mpr ⟨z, by simp [compG]⟩)
      omega
    have hp_le_k : p ≤ k := by omega
    have : p * ((a + δ - k) + 1) = p * (a + δ - k) + p := by ring
    omega
  -- Invoke the pure algebraic contradiction in ℤ
  exact algebraic_contradiction (n := n) (δ := δ) (k := k) (m := m) (a := a)
    (s₀ := s₀) (p := p) (cw := cw) (cx := cx)
    (by exact_mod_cast hδ_lb)
    (by exact_mod_cast hδ_le_k)
    (by exact_mod_cast h2k1)
    (by exact_mod_cast ha1)
    (Int.natCast_nonneg s₀)
    (Int.natCast_nonneg p)
    (by
      have h1 : n ≤ 3 * k := by omega
      have := hkm
      zify [h1] at this
      exact this)
    (by
      have h1 : 1 ≤ 2 * δ := by omega
      have := hI2
      zify [h1] at this
      exact this)
    (by exact_mod_cast hcw1)
    (by
      have := hcw2
      omega)
    (by
      have := hcx_lb
      omega)
    (by exact_mod_cast hI3a)
    (by exact_mod_cast hI3b)
    (fun hka => by
      have hka_nat : k ≤ a + δ := by exact_mod_cast hka
      have h4 := hI4 hka_nat
      zify [hka_nat] at h4
      exact h4)

end Mathoverflow210811
