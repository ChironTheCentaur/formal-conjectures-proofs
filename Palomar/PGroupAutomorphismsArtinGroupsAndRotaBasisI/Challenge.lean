/-
Copyright 2025-2026 The Formal Conjectures Authors.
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

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Logic.Pairwise

/-!
# Challenge: Finite p-Group Outer Automorphisms, Right-Angled Artin–Tits Groups, and Rota's Basis

Statement-only module reproducing verbatim 5 classic group theory and matroid theorems and their
supporting definitions from `google-deepmind/formal-conjectures` @ `81d5b5b`:
- `NonInnerAutomorphism.gaschutz_non_inner_p_power_automorphism` (Gaschütz 1966)
- `NonInnerAutomorphism.gaschutz_hasNonInnerAut_of_card_gt_prime` (Gaschütz Corollary 1966)
- `NonInnerAutomorphism.abdollahi_class_two_non_inner_order_p` (Abdollahi 2007)
- `ArtinTitsGroup.right_angled_torsion_free` (Charney 2007)
- `RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three` (Chan 1995)
-/

@[expose] public section

/-- A predicate on a monoid saying that only `1` has finite order. -/
def Monoid.IsTorsionFree (G : Type*) [Monoid G] : Prop :=
  ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g

namespace NonInnerAutomorphism

/-- Predicate that a group `G` admits an automorphism outside `Inn(G)`. -/
def HasNonInnerAut (G : Type*) [Group G] : Prop :=
  ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range

/-- **Gaschütz (1966):** Every non-abelian finite `p`-group admits a non-inner automorphism of
`p`-power order. -/
theorem gaschutz_non_inner_p_power_automorphism
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hnonab : ¬ ∀ a b : G, a * b = b * a) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ ∃ k : ℕ, orderOf φ = p ^ k := by
  sorry

/-- **Gaschütz Corollary (1966):** Every finite `p`-group of cardinality `> p` admits a non-inner
automorphism. -/
theorem gaschutz_hasNonInnerAut_of_card_gt_prime
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hcard : p < Nat.card G) :
    HasNonInnerAut G := by
  sorry

/-- **Abdollahi (2007):** Every non-abelian finite `p`-group of nilpotency class `2` admits a
non-inner automorphism of exact order `p`. -/
theorem abdollahi_class_two_non_inner_order_p
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hnonab : ¬ ∀ a b : G, a * b = b * a)
    (hclass2 : commutator G ≤ Subgroup.center G) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ orderOf φ = p := by
  sorry

end NonInnerAutomorphism

namespace ArtinTitsGroup

/-- Alternating word `a b a b …` of length `m` inside `FreeGroup B`. -/
def alternatingBraidWord {B : Type*} (a b : B) : ℕ → FreeGroup B
  | 0 => 1
  | m + 1 => FreeGroup.of a * alternatingBraidWord b a m

/-- Defining relators of the Artin–Tits group attached to `M : CoxeterMatrix B`. -/
def relators {B : Type*} (M : CoxeterMatrix B) : Set (FreeGroup B) :=
  {r | ∃ i j : B, 2 ≤ M i j ∧
    r = alternatingBraidWord i j (M i j) * (alternatingBraidWord j i (M i j))⁻¹}

/-- The Artin–Tits group `A(M)` presented by the braid relations of `M`. -/
abbrev ofMatrix {B : Type*} (M : CoxeterMatrix B) : Type _ :=
  PresentedGroup (relators M)

/-- **Charney (2007):** Every finite-rank right-angled Artin–Tits group is torsion-free. -/
theorem right_angled_torsion_free {B : Type} [Finite B] (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) :
    Monoid.IsTorsionFree (ofMatrix M) := by
  sorry

end ArtinTitsGroup

namespace RotaBasisConjecture

open Function

/-- **Chan (1995):** Rota's basis conjecture holds for all matroids of rank `n ≤ 3`. -/
theorem rota_basis_conjecture.variants.rank_le_three
    {α : Type*} (M : Matroid α) (n : ℕ) (hn : n ≤ 3) (hr : M.eRank = n)
    (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin n → Set α,
      (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  sorry

end RotaBasisConjecture
