/-
Copyright 2026 Google DeepMind (formal-papers / PaperLib). Licensed under the Apache License,
Version 2.0. Modified for formal-conjectures-proofs (subset extracted).
-/
module

/- Ported for FC-P55 from google-deepmind/formal-papers (PaperLib/Combinatorics/Additive/SumFree.lean,
   rev 73c76b4b, Apache-2.0). Only the definitions and basic API used by the Green #3 proof are kept
   (sections Magma, HomPullback, MulOneClass); everything else in the source file is dropped. -/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Finset.Basic

@[expose] public section

open scoped Finset Pointwise

/-! ### 1. Product-free and sum-free sets, and recursive Schur--Ramsey bounds -/

namespace Set

section Magma

variable {M : Type*} [Mul M]

/-- A subset `S` of a multiplicative magma `M` is *product-free* (`Set.IsMulFree`) if `a * b ∉ S`
for all `a, b ∈ S`. -/
@[to_additive IsSumFree
/-- A subset `S` of an additive magma `M` is *sum-free* (`Set.IsSumFree`) if `a + b ∉ S` for all
`a, b ∈ S`. -/]
def IsMulFree (S : Set M) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a * b ∉ S

/-- Definitional equality for `Set.IsMulFree`. -/
@[to_additive isSumFree_def /-- Definitional equality for `Set.IsSumFree`. -/]
theorem isMulFree_def (S : Set M) :
    IsMulFree S = ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a * b ∉ S := rfl

/-- Logical characterization of `Set.IsMulFree`. -/
@[to_additive (attr := grind =) isSumFree_iff /-- Logical characterization of `Set.IsSumFree`. -/]
theorem isMulFree_iff {S : Set M} :
    IsMulFree S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a * b ∉ S := Iff.rfl

/-- A subset fails to be product-free if and only if it contains two elements whose product also
belongs to the subset. -/
@[to_additive not_isSumFree_iff
/-- A subset fails to be sum-free if and only if it contains two elements whose sum also belongs to
the subset. -/]
theorem not_isMulFree_iff {S : Set M} :
    ¬ IsMulFree S ↔ ∃ a ∈ S, ∃ b ∈ S, a * b ∈ S := by
  simp only [isMulFree_iff]; push Not; rfl

/-- A subset `S` of a multiplicative magma is product-free if and only if its pointwise product set
`S * S` is disjoint from `S`. -/
@[to_additive isSumFree_iff_disjoint_add
/-- A subset `S` of an additive magma is sum-free if and only if its pointwise sumset `S + S` is
disjoint from `S`. -/]
theorem isMulFree_iff_disjoint_mul {S : Set M} :
    IsMulFree S ↔ Disjoint (S * S) S := by
  rw [Set.disjoint_left]
  refine ⟨fun h x hx hxS ↦ ?_, fun h a ha b hb hab ↦ h (Set.mul_mem_mul ha hb) hab⟩
  rcases Set.mem_mul.mp hx with ⟨a, ha, b, hb, rfl⟩
  exact h ha hb hxS

/-- The empty subset of a multiplicative magma is product-free. -/
@[to_additive (attr := simp) isSumFree_empty
/-- The empty subset of an additive magma is sum-free. -/]
theorem isMulFree_empty : IsMulFree (∅ : Set M) :=
  fun _ ha ↦ False.elim ha

/-- A singleton `{a}` in a multiplicative magma is product-free if and only if `a * a ≠ a`. -/
@[to_additive (attr := simp) isSumFree_singleton_iff
/-- A singleton `{a}` in an additive magma is sum-free if and only if `a + a ≠ a`. -/]
theorem isMulFree_singleton_iff {a : M} : IsMulFree ({a} : Set M) ↔ a * a ≠ a := by
  simp [isMulFree_iff]

/-- Finite decidability of `Set.IsMulFree` on the coercion of a `Finset` in a magma with decidable
equality. -/
@[to_additive instDecidableCoeFinsetIsSumFree
/-- Finite decidability of `Set.IsSumFree` on the coercion of a `Finset` in an additive magma with
decidable equality. -/]
instance instDecidableCoeFinsetIsMulFree [DecidableEq M] (A : Finset M) :
    Decidable (IsMulFree (A : Set M)) :=
  decidable_of_iff (∀ a ∈ A, ∀ b ∈ A, a * b ∉ A) (by simp [isMulFree_iff])

/-- Product-freeness is hereditary under taking subsets. -/
@[to_additive /-- Sum-freeness is hereditary under taking subsets. -/]
theorem IsMulFree.mono {S T : Set M} (hTS : T ⊆ S) (hS : IsMulFree S) : IsMulFree T :=
  fun _ ha _ hb hab ↦ hS (hTS ha) (hTS hb) (hTS hab)

end Magma

section HomPullback

variable {M N F : Type*} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N]

/-- Pulling back a product-free subset along a multiplicative magma homomorphism yields a
product-free subset. -/
@[to_additive
/-- Pulling back a sum-free subset along an additive magma homomorphism yields a sum-free
subset. -/]
theorem IsMulFree.preimage (f : F) {S : Set N} (hS : IsMulFree S) : IsMulFree (f ⁻¹' S) :=
  fun _ ha _ hb hab ↦ hS ha hb (by simpa only [Set.mem_preimage, map_mul] using hab)

end HomPullback

section MulOneClass

variable {M : Type*} [MulOneClass M]

/-- Every nonempty product-free subset of a unital magma avoids the multiplicative identity `1`. -/
@[to_additive
/-- Every nonempty sum-free subset of an additive magma with zero avoids `0`. -/]
theorem IsMulFree.one_notMem {S : Set M} (hS : S.Nonempty) (h : IsMulFree S) : (1 : M) ∉ S := by
  rintro h1
  obtain ⟨a, ha⟩ := hS
  exact h h1 ha (by simpa using ha)

end MulOneClass

end Set
