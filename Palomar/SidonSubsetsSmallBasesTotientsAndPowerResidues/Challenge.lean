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

public import Mathlib

/-!
# Challenge: Sidon Subsets, Small Additive Bases, Euler Totient Inequalities, and Consecutive Power Residues

Statement-only module reproducing verbatim eleven `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos772.erdos_772.variants.{alon_erdos, upper_bound}`
- `Erdos806.erdos_806.variants.{alon_bukh_sudakov, erdos_newman}`
- `Erdos1064.erdos_1064`, `Erdos1064.erdos_1064.variants.general_function`
- `Erdos436.erdos_436.parts.i`, `Erdos436.erdos_436.variants.{two_two, three_two, even_three, ge_four}`

All definitions use only standard Mathlib primitives.
-/

@[expose] public section

section SharedDefs

section DensityDefs

namespace Set

open Filter
open scoped Topology

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

end DensityDefs

section AdditiveDefs

namespace Set

variable {α R : Type*} [One R] [Zero R] (A : Set α)

noncomputable def indicatorOne : α → R := indicator A (fun _ ↦ 1)

end Set

namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ := sumConv (indicatorOne A) (indicatorOne A)

end AdditiveCombinatorics

end AdditiveDefs

def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

end SharedDefs

namespace Erdos772

open Filter Real AdditiveCombinatorics

noncomputable def H (k n : ℕ) : ℕ :=
  sSup {r | r ≤ n ∧ ∀ A : Finset ℕ, A.card = n → (∀ m, sumRep A m ≤ k) →
    ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ r ≤ S.card}

theorem erdos_772.variants.alon_erdos (k : ℕ) (hk : 1 ≤ k) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ H k n := by
  sorry

theorem erdos_772.variants.upper_bound :
    ∃ C : ℝ, ∀ k ≥ 4, ∀ᶠ n : ℕ in atTop,
      (H k n : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) := by
  sorry

end Erdos772

namespace Erdos806

open Filter
open scoped Pointwise

theorem erdos_806.variants.alon_bukh_sudakov : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A.card : ℝ) ≤ √n →
      ∃ B : Finset ℤ, A.map Nat.castEmbedding ⊆ B + B ∧
        (B.card : ℝ) ≤ C * Real.log (Real.log n) / Real.log n * √n := by
  sorry

theorem erdos_806.variants.erdos_newman : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ c * √n ≤ A.card ∧ (A.card : ℝ) ≤ √n ∧
      ∀ B : Finset ℤ, A.map Nat.castEmbedding ⊆ B + B →
        c * Real.log (Real.log n) / Real.log n * √n ≤ B.card := by
  sorry

end Erdos806

namespace Erdos1064

open Nat Filter Topology

theorem erdos_1064 : {n | φ n > φ (n - φ n)}.HasDensity 1 := by
  sorry

open Asymptotics Filter

theorem erdos_1064.variants.general_function (f : ℕ → ℕ)
    (hf : (fun n ↦ (f n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ))) :
    {n : ℕ | φ (n - φ n) + f n < φ n}.HasDensity 1 := by
  sorry

end Erdos1064

namespace Erdos436

open Filter

def IsPowerResidue (k p a : ℕ) : Prop :=
  (a : ZMod p) ≠ 0 ∧ ∃ x : ZMod p, x ^ k = a

noncomputable def r (k m p : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ∀ i < m, IsPowerResidue k p (n + i)), (n : ℕ∞)

noncomputable def runLimsup (k m : ℕ) : ℕ∞ :=
  limsup (r k m) (atTop ⊓ 𝓟 {p | p.Prime})

theorem erdos_436.parts.i : ∀ k ≥ 2, runLimsup k 2 < ⊤ := by
  sorry

theorem erdos_436.variants.two_two : runLimsup 2 2 = 9 := by
  sorry

theorem erdos_436.variants.three_two : runLimsup 3 2 = 77 := by
  sorry

theorem erdos_436.variants.even_three : ∀ k ≥ 2, Even k → runLimsup k 3 = ⊤ := by
  sorry

theorem erdos_436.variants.ge_four : ∀ k ≥ 2, ∀ l ≥ 4, runLimsup k l = ⊤ := by
  sorry

end Erdos436
