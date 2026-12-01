module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat

@[expose] public section

set_option autoImplicit false

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

@[mk_iff]
structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

end SimpleGraph

open SimpleGraph

namespace VizingConjecture

private lemma exists_min_dominating {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) :
    ∃ D : Finset α, G.IsDominating (D : Set α) ∧ D.card = G.dominationNumber := by
  have hne : {n | ∃ D : Finset α, G.IsNDominatingSet n D}.Nonempty :=
    ⟨Fintype.card α, Finset.univ, ⟨fun v => Or.inl (Finset.mem_univ v), Finset.card_univ⟩⟩
  obtain ⟨D, hD⟩ := Nat.sInf_mem hne
  exact ⟨D, hD.isDominating, hD.card_eq⟩

private lemma dominationNumber_le_card {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) {D : Finset α} (hD : G.IsDominating (D : Set α)) :
    G.dominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, ⟨hD, rfl⟩⟩

theorem vizing_conjecture.variants.clark_suen
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.dominationNumber * H.dominationNumber ≤ 2 * (G □ H).dominationNumber := by
  classical
  obtain ⟨U, hU_dom, hU_card⟩ := exists_min_dominating G
  obtain ⟨D, hD_dom, hD_card⟩ := exists_min_dominating (G □ H)
  -- Assign every vertex x : α to an element π x ∈ U that equals or is adjacent to x
  have hassign : ∀ x : α, ∃ u : U, x = u.1 ∨ G.Adj x u.1 := fun x => by
    rcases hU_dom x with hx | ⟨u, hu, hadj⟩
    · exact ⟨⟨x, hx⟩, Or.inl rfl⟩
    · exact ⟨⟨u, hu⟩, Or.inr hadj⟩
  choose π hπ using hassign
  -- Partition D by the U-cell of the first coordinate
  let Du : U → Finset (α × β) := fun u => D.filter (fun p => π p.1 = u)
  let Pu : U → Finset β := fun u => (Du u).image Prod.snd
  let Mu : U → Finset β := fun u =>
    Finset.univ.filter (fun y => y ∉ Pu u ∧ ∀ z ∈ Pu u, ¬ H.Adj y z)
  -- Key Fact 1: Pu u ∪ Mu u dominates H
  have h1 : ∀ u : U, H.dominationNumber ≤ (Pu u).card + (Mu u).card := fun u => by
    have hdom : H.IsDominating ((Pu u ∪ Mu u : Finset β) : Set β) := fun y => by
      by_cases hyP : y ∈ Pu u
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hyP))
      · by_cases hyN : ∃ z ∈ Pu u, H.Adj y z
        · obtain ⟨z, hz, hadj⟩ := hyN
          exact Or.inr ⟨z, Finset.mem_coe.mpr (Finset.mem_union_left _ hz), hadj⟩
        · push Not at hyN
          have hyM : y ∈ Mu u := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyP, hyN⟩
          exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ hyM))
    exact (dominationNumber_le_card H hdom).trans (Finset.card_union_le _ _)
  -- Key Fact 2: For every y : β, the number of u with y ∈ Mu u is ≤ |S_y|
  let Sy : β → Finset α := fun y => (D.filter (fun p => p.2 = y)).image Prod.fst
  have h2 : ∀ y : β, (Finset.univ.filter (fun u : U => y ∈ Mu u)).card ≤ (Sy y).card := fun y => by
    let Cy : Finset U := Finset.univ.filter (fun u : U => y ∉ Mu u)
    let By : Finset α := Sy y ∪ Cy.image Subtype.val
    have hBy_dom : G.IsDominating (By : Set α) := fun x => by
      by_cases huC : π x ∈ Cy
      · rcases hπ x with hxeq | hadj
        · left
          exact Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨π x, huC, hxeq.symm⟩))
        · right
          exact ⟨(π x).1, Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨π x, huC, rfl⟩)), hadj⟩
      · have hyM : y ∈ Mu (π x) := by
          by_contra hnot
          exact huC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        have hyM_spec := (Finset.mem_filter.mp hyM).2
        rcases hD_dom (x, y) with hxyD | ⟨⟨x', y'⟩, hxy'D, hadj⟩
        · left
          have hxS : x ∈ Sy y := Finset.mem_image.mpr
            ⟨(x, y), Finset.mem_filter.mpr ⟨hxyD, rfl⟩, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_union_left _ hxS)
        · rw [SimpleGraph.boxProd_adj] at hadj
          rcases hadj with ⟨hGx, hyy'⟩ | ⟨hHy, hxx'⟩
          · dsimp only at hGx hyy'
            subst hyy'
            right
            have hx'S : x' ∈ Sy y := Finset.mem_image.mpr
              ⟨(x', y), Finset.mem_filter.mpr ⟨hxy'D, rfl⟩, rfl⟩
            exact ⟨x', Finset.mem_coe.mpr (Finset.mem_union_left _ hx'S), hGx⟩
          · dsimp only at hHy hxx'
            subst hxx'
            exfalso
            have hy'P : y' ∈ Pu (π x) := Finset.mem_image.mpr
              ⟨(x, y'), Finset.mem_filter.mpr ⟨hxy'D, rfl⟩, rfl⟩
            exact hyM_spec.2 y' hy'P hHy
    have hle : G.dominationNumber ≤ (Sy y).card + Cy.card :=
      (dominationNumber_le_card G hBy_dom).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
    have hsplit : (Finset.univ.filter (fun u : U => y ∈ Mu u)).card + Cy.card =
        G.dominationNumber := by
      have hdisj : Disjoint (Finset.univ.filter (fun u : U => y ∈ Mu u)) Cy :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : Finset.univ.filter (fun u : U => y ∈ Mu u) ∪ Cy = Finset.univ := by
        ext u
        simp only [Cy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe,
        hU_card]
    omega
  -- Sum bounds
  have hsum_P : ∑ u : U, (Pu u).card ≤ D.card := by
    calc ∑ u : U, (Pu u).card
        ≤ ∑ u : U, (Du u).card := Finset.sum_le_sum fun u _ => Finset.card_image_le
      _ = D.card := by
        simpa [Du] using (Finset.card_eq_sum_card_fiberwise
          (f := fun p : α × β => π p.1) (s := D) (t := (Finset.univ : Finset U))
          (fun _ _ => Finset.mem_univ _)).symm
  have hsum_S : ∑ y : β, (Sy y).card ≤ D.card := by
    calc ∑ y : β, (Sy y).card
        ≤ ∑ y : β, (D.filter (fun p => p.2 = y)).card :=
          Finset.sum_le_sum fun y _ => Finset.card_image_le
      _ = D.card := by
        simpa using (Finset.card_eq_sum_card_fiberwise
          (f := fun p : α × β => p.2) (s := D) (t := (Finset.univ : Finset β))
          (fun _ _ => Finset.mem_univ _)).symm
  have hsum_M : ∑ u : U, (Mu u).card =
      ∑ y : β, (Finset.univ.filter (fun u : U => y ∈ Mu u)).card := by
    calc ∑ u : U, (Mu u).card
        = ∑ u : U, ∑ y : β, if y ∈ Mu u then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext y; simp
      _ = ∑ y : β, ∑ u : U, if y ∈ Mu u then 1 else 0 := Finset.sum_comm
      _ = ∑ y : β, (Finset.univ.filter (fun u : U => y ∈ Mu u)).card := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  -- Combine
  have hmain : G.dominationNumber * H.dominationNumber ≤
      (∑ u : U, (Pu u).card) + (∑ u : U, (Mu u).card) := by
    calc G.dominationNumber * H.dominationNumber
        = ∑ _u : U, H.dominationNumber := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hU_card, smul_eq_mul]
      _ ≤ ∑ u : U, ((Pu u).card + (Mu u).card) := Finset.sum_le_sum fun u _ => h1 u
      _ = (∑ u : U, (Pu u).card) + (∑ u : U, (Mu u).card) := Finset.sum_add_distrib
  have hM_le : ∑ u : U, (Mu u).card ≤ D.card := by
    rw [hsum_M]
    exact (Finset.sum_le_sum fun y _ => h2 y).trans hsum_S
  rw [← hD_card]
  omega

end VizingConjecture

