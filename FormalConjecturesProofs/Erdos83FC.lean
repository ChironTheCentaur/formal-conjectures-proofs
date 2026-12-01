module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Erdos83

theorem erdos_83.variants.extremal (n : ℕ) :
    ∃ F : Finset (Finset (Fin (4 * n))), (∀ A ∈ F, A.card = 2 * n) ∧
      (∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A ∩ B).card) ∧
      F.card = ((4 * n).choose (2 * n) - (2 * n).choose n ^ 2) / 2 := by
  classical
  -- `H` is the first half of `Fin (4 * n)`.
  set H : Finset (Fin (4 * n)) :=
    (Finset.univ : Finset (Fin (2 * n))).map (Fin.castLEEmb (by omega)) with hHdef
  have hH : H.card = 2 * n := by simp [H]
  have hHc : Hᶜ.card = 2 * n := by
    rw [Finset.card_compl, hH, Fintype.card_fin]; omega
  set U := Finset.powersetCard (2 * n) (Finset.univ : Finset (Fin (4 * n))) with hU
  have memU : ∀ A, A ∈ U ↔ A.card = 2 * n := by
    intro A; simp [U, Finset.mem_powersetCard]
  have hUcard : U.card = (4 * n).choose (2 * n) := by
    simp [U, Finset.card_powersetCard]
  have hcompl : ∀ A : Finset (Fin (4 * n)), A.card = 2 * n → Aᶜ.card = 2 * n := by
    intro A hA; rw [Finset.card_compl, hA, Fintype.card_fin]; omega
  -- Splitting any `A` along any `S` and `Sᶜ`.
  have recomb : ∀ A S : Finset (Fin (4 * n)), (A ∩ S) ∪ (A ∩ Sᶜ) = A := by
    intro A S; ext x
    by_cases hx : x ∈ S <;> simp [hx]
  have splitA : ∀ A S : Finset (Fin (4 * n)), (A ∩ S).card + (A ∩ Sᶜ).card = A.card := by
    intro A S
    conv_rhs => rw [← recomb A S]
    rw [Finset.card_union_of_disjoint]
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right disjoint_compl_right)
  have splitH : ∀ A : Finset (Fin (4 * n)), (A ∩ H).card + (Aᶜ ∩ H).card = 2 * n := by
    intro A
    have h2 := splitA H A
    rw [Finset.inter_comm H A, Finset.inter_comm H Aᶜ, hH] at h2
    exact h2
  -- The family.
  set F := U.filter (fun A => n + 1 ≤ (A ∩ H).card) with hF
  set Feq := U.filter (fun A => (A ∩ H).card = n) with hFeq
  set Flt := U.filter (fun A => (A ∩ H).card < n) with hFlt
  refine ⟨F, ?_, ?_, ?_⟩
  · intro A hA
    exact (memU A).1 (Finset.mem_filter.1 hA).1
  · intro A hA B hB
    have hA' := (Finset.mem_filter.1 hA).2
    have hB' := (Finset.mem_filter.1 hB).2
    have hsub : (A ∩ H) ∪ (B ∩ H) ⊆ H :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hle : ((A ∩ H) ∪ (B ∩ H)).card ≤ 2 * n := hH ▸ Finset.card_le_card hsub
    have hui := Finset.card_union_add_card_inter (A ∩ H) (B ∩ H)
    have hsub2 : (A ∩ H) ∩ (B ∩ H) ⊆ A ∩ B := by
      intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hx.1.1, hx.2.1⟩
    have := Finset.card_le_card hsub2
    omega
  · -- Partition of `U`.
    have hpart1 : F.card + (U.filter (fun A => ¬ n + 1 ≤ (A ∩ H).card)).card = U.card :=
      Finset.card_filter_add_card_filter_not _
    have hpart2 : ((U.filter (fun A => ¬ n + 1 ≤ (A ∩ H).card)).filter
        (fun A => (A ∩ H).card = n)).card +
        ((U.filter (fun A => ¬ n + 1 ≤ (A ∩ H).card)).filter
        (fun A => ¬ (A ∩ H).card = n)).card =
        (U.filter (fun A => ¬ n + 1 ≤ (A ∩ H).card)).card :=
      Finset.card_filter_add_card_filter_not _
    have e1 : (U.filter (fun A => ¬ n + 1 ≤ (A ∩ H).card)).filter
        (fun A => (A ∩ H).card = n) = Feq := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro A _
      omega
    have e2 : (U.filter (fun A => ¬ n + 1 ≤ (A ∩ H).card)).filter
        (fun A => ¬ (A ∩ H).card = n) = Flt := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro A _
      omega
    rw [e1, e2] at hpart2
    -- `F` and `Flt` are in bijection via complement.
    have hFlt : F.card = Flt.card := by
      refine Finset.card_bij' (fun A _ => Aᶜ) (fun A _ => Aᶜ) ?_ ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_filter, memU] at hA ⊢
        have := splitH A
        exact ⟨hcompl A hA.1, by omega⟩
      · intro A hA
        rw [Finset.mem_filter, memU] at hA ⊢
        have := splitH A
        exact ⟨hcompl A hA.1, by omega⟩
      · intro A _; exact compl_compl A
      · intro A _; exact compl_compl A
    -- `Feq` is in bijection with pairs of `n`-subsets of `H` and `Hᶜ`.
    have hpiece : ∀ X Y : Finset (Fin (4 * n)), X ⊆ H → Y ⊆ Hᶜ →
        (X ∪ Y) ∩ H = X ∧ (X ∪ Y) ∩ Hᶜ = Y := by
      intro X Y hX hY
      constructor
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxH⟩
          · exact hx
          · exact absurd hxH (Finset.mem_compl.1 (hY hx))
        · intro hx; exact ⟨Or.inl hx, hX hx⟩
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxH⟩
          · exact absurd (hX hx) (Finset.mem_compl.1 hxH)
          · exact hx
        · intro hx; exact ⟨Or.inr hx, hY hx⟩
    have hFeq : Feq.card = (2 * n).choose n ^ 2 := by
      have hP : ((Finset.powersetCard n H) ×ˢ (Finset.powersetCard n Hᶜ)).card =
          (2 * n).choose n ^ 2 := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hH, hHc]
        ring
      rw [← hP]
      symm
      refine Finset.card_bij' (fun p _ => p.1 ∪ p.2) (fun A _ => (A ∩ H, A ∩ Hᶜ)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
        obtain ⟨⟨hX, hXc⟩, ⟨hY, hYc⟩⟩ := hp
        obtain ⟨h1, h2⟩ := hpiece p.1 p.2 hX hY
        rw [Finset.mem_filter, memU]
        refine ⟨?_, by rw [h1, hXc]⟩
        rw [Finset.card_union_of_disjoint, hXc, hYc]
        · ring
        · exact Finset.disjoint_of_subset_left hX
            (Finset.disjoint_of_subset_right hY disjoint_compl_right)
      · intro A hA
        rw [Finset.mem_filter, memU] at hA
        have := splitA A H
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        exact ⟨⟨Finset.inter_subset_right, hA.2⟩, ⟨Finset.inter_subset_right, by show (A ∩ Hᶜ).card = n; omega⟩⟩
      · intro p hp
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
        obtain ⟨h1, h2⟩ := hpiece p.1 p.2 hp.1.1 hp.2.1
        simp only [h1, h2]
      · intro A _
        exact recomb A H
    rw [hFeq] at hpart2
    rw [hUcard] at hpart1
    omega

end Erdos83
