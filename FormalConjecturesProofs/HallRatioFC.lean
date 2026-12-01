module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

structure IsFractionalColoring (w : Finset V → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ w S
  indep : ∀ S, w S ≠ 0 → G.IsIndepSet (S : Set V)
  cover : ∀ v, 1 ≤ ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∈ S), w S

def fractionalColoringWeights : Set ℝ :=
  {t | ∃ w : Finset V → ℝ, G.IsFractionalColoring w ∧ ∑ S, w S = t}

noncomputable def fractionalChromaticNumber : ℝ :=
  sInf (fractionalColoringWeights G)

end SimpleGraph

open SimpleGraph

namespace HallRatioConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def hallRatio (G : SimpleGraph V) : ℝ :=
  sSup {r | ∃ S : Finset V, S.Nonempty ∧
    r = (S.card : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ)}

private def singletonWeights {V : Type*} (S : Finset V) : ℝ :=
  if S.card = 1 then 1 else 0

private lemma isFractionalColoring_singletonWeights {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : G.IsFractionalColoring (singletonWeights (V := V)) where
  nonneg S := by unfold singletonWeights; split_ifs <;> norm_num
  indep S hS := by
    unfold singletonWeights at hS
    split_ifs at hS with h
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
      intro x hx y hy hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · exact absurd rfl hS
  cover v := by
    have hmem : ({v} : Finset V) ∈
        (Finset.univ : Finset (Finset V)).filter (fun S => v ∈ S) := by simp
    calc (1 : ℝ) = singletonWeights {v} := by simp [singletonWeights]
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∈ S),
            singletonWeights S :=
          Finset.single_le_sum (fun S _ => by unfold singletonWeights; split_ifs <;> norm_num) hmem

private lemma one_le_indepNum_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} (hS : S.Nonempty) :
    1 ≤ (G.induce (S : Set V)).indepNum := by
  classical
  obtain ⟨v, hv⟩ := hS
  have h1 : (G.induce (S : Set V)).IsIndepSet (({⟨v, hv⟩} : Finset (S : Set V)) : Set (S : Set V)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  simpa using h1.card_le_indepNum

private lemma card_inter_le_indepNum_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {I S : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (I ∩ S).card ≤ (G.induce (S : Set V)).indepNum := by
  classical
  let T : Finset (S : Set V) := S.attach.filter (fun x => x.1 ∈ I)
  have hcard : T.card = (I ∩ S).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      exact Finset.mem_inter.mpr ⟨hx', x.2⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvI, hvS⟩
      exact ⟨⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvI⟩, rfl⟩
  have hTind : (G.induce (S : Set V)).IsIndepSet (T : Set (S : Set V)) := by
    intro x hx y hy hxy
    have hx' : x.1 ∈ (I : Set V) := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' : y.1 ∈ (I : Set V) := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    exact hI hx' hy' hne
  rw [← hcard]
  exact hTind.card_le_indepNum

theorem hall_ratio_conjecture.variants.hallRatio_le_fractionalChromaticNumber
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    hallRatio G ≤ G.fractionalChromaticNumber := by
  classical
  unfold SimpleGraph.fractionalChromaticNumber
  refine le_csInf ⟨_, singletonWeights, isFractionalColoring_singletonWeights G, rfl⟩ ?_
  rintro t ⟨w, hw, rfl⟩
  unfold hallRatio
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    have hne : {r | ∃ S : Finset V, S.Nonempty ∧
        r = (S.card : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ)}.Nonempty :=
      ⟨_, {v₀}, Finset.singleton_nonempty v₀, rfl⟩
    refine csSup_le hne ?_
    rintro r ⟨S, hS, rfl⟩
    have hα_pos_nat : 1 ≤ (G.induce (S : Set V)).indepNum := one_le_indepNum_induce G hS
    have hα_pos : (0 : ℝ) < ((G.induce (S : Set V)).indepNum : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hα_pos_nat
    rw [div_le_iff₀ hα_pos]
    have h1 : (S.card : ℝ) ≤ ∑ v ∈ S,
        ∑ I ∈ (Finset.univ : Finset (Finset V)).filter (fun I => v ∈ I), w I := by
      calc (S.card : ℝ) = ∑ _v ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ v ∈ S, ∑ I ∈ (Finset.univ : Finset (Finset V)).filter (fun I => v ∈ I), w I :=
            Finset.sum_le_sum fun v _ => hw.cover v
    have h2 : ∑ v ∈ S, ∑ I ∈ (Finset.univ : Finset (Finset V)).filter (fun I => v ∈ I), w I =
        ∑ I : Finset V, w I * ((I ∩ S).card : ℝ) := by
      calc ∑ v ∈ S, ∑ I ∈ (Finset.univ : Finset (Finset V)).filter (fun I => v ∈ I), w I
          = ∑ v ∈ S, ∑ I : Finset V, if v ∈ I then w I else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_filter]
        _ = ∑ I : Finset V, ∑ v ∈ S, if v ∈ I then w I else 0 := Finset.sum_comm
        _ = ∑ I : Finset V, w I * ((I ∩ S).card : ℝ) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hfilt : S.filter (fun v => v ∈ I) = I ∩ S := by
              ext v
              simp [Finset.mem_inter, and_comm]
            rw [hfilt]
    have h3 : ∑ I : Finset V, w I * ((I ∩ S).card : ℝ) ≤
        (∑ I : Finset V, w I) * ((G.induce (S : Set V)).indepNum : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun I _ => ?_
      by_cases hwI : w I = 0
      · simp [hwI]
      · refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg I)
        exact_mod_cast card_inter_le_indepNum_induce G (hw.indep I hwI)
    linarith
  · have hemp : {r | ∃ S : Finset V, S.Nonempty ∧
        r = (S.card : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro S hS _
      obtain ⟨v, _⟩ := hS
      exact hV ⟨v⟩
    rw [hemp, Real.sSup_empty]
    exact Finset.sum_nonneg fun I _ => hw.nonneg I

end HallRatioConjecture

