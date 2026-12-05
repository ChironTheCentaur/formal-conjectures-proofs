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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Challenge: Additive Combinatorics (Erdős #186, #477, #792, #817, #882; Green #31)

Statement-only module reproducing verbatim eight `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `c6192bc255fb052e82491bcd884b5a4018d0002a`.
All definitions use only standard Mathlib primitives.
-/

@[expose] public section

section AdditiveDefs

open scoped Pointwise

/-- A set `A` is sum-free if `A + A` is disjoint from `A`. -/
def IsSumFree {M : Type*} [Add M] (A : Set M) : Prop := Disjoint (A + A) A

end AdditiveDefs

section APDefs

variable {α : Type*} [AddCommMonoid α]

/-- `s` is an arithmetic progression of length `l` with first term `a` and difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is an arithmetic progression of length `l`. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- `s` contains no non-trivial arithmetic progression of length `l`. -/
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

end APDefs

/-- A set `A` is a Sidon set if all pairwise sums `i₁ + i₂` are distinct up to order. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Finset

instance {α : Type*} [AddCommMonoid α] (A : Finset α) [DecidableEq α] :
    Decidable (IsSidon (A : Set α)) := by
  refine decidable_of_iff (∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ?_
  rfl

/-- Maximal cardinality of a Sidon subset of `A`. -/
def maxSidonSubsetCard {α : Type*} [AddCommMonoid α] (A : Finset α) [DecidableEq α] : ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

end Finset

namespace Erdos186

open Filter Topology

/-- A finite set `A` of natural numbers is non-averaging. -/
def NonAveraging (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ S ⊆ A.erase a, 2 ≤ S.card → (∑ x ∈ S, x) ≠ S.card * a

instance (A : Finset ℕ) : Decidable (NonAveraging A) := by
  unfold NonAveraging; infer_instance

/-- Maximal size of a non-averaging subset of `{1, ..., N}`. -/
def F (N : ℕ) : ℕ :=
  (((Finset.Icc 1 N).powerset).filter NonAveraging).sup Finset.card

/-- Bosznay (1989): `F(N) ≥ c N^(1/4)` eventually. -/
theorem erdos_186.variants.bosznay :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ F N := by
  sorry

end Erdos186

namespace Erdos792

/-- Alon–Kleitman (1990): every set `A` of `n ≥ 3` positive integers has a sum-free subset `B`
with `3 |B| ≥ |A| + 1`. -/
theorem erdos_792.variants.alon_kleitman (A : Finset ℤ)
    (h_positive : ∀ a ∈ A, 0 < a) (h_card : 3 ≤ A.card) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 1 ≤ 3 * B.card := by
  sorry

end Erdos792

namespace Erdos817

open Filter

/-- Minimal `N` admitting an `n`-element subset of `{1, ..., N}` whose subset sums are `k`-AP-free. -/
noncomputable def g (k : ℕ) (n : ℕ) : ℕ := sInf { N | ∃ A ⊆ Finset.Icc 1 N, A.card = n ∧
    ∀ s, s ⊆ { ∑ a ∈ B, a | B ∈ A.powerset } → s.IsAPOfLengthFree k}

/-- `g 3 n ≫ 3^n / n^O` for some `O > 0`. -/
theorem erdos_817.variants.bdd_power : ∃ O > (0 : ℝ),
    (fun (n : ℕ) => (3 ^ n : ℝ) / n ^ O) =O[atTop] fun n => (g 3 n : ℝ) := by
  sorry

end Erdos817

namespace Erdos882

open Finset

/-- `A` is a subset-sum antichain if no nonempty subset sum divides another. -/
def IsSubsetSumAntichain (A : Finset ℕ) : Prop :=
  ∀ S₁ ⊆ A, ∀ S₂ ⊆ A, S₁.Nonempty → S₂.Nonempty → S₁ ≠ S₂ →
    ¬ (∑ a ∈ S₁, a) ∣ (∑ a ∈ S₂, a)

/-- Maximum cardinality among all subset-sum antichains in `{1, ..., n}`. -/
noncomputable def maxAntichainCard (n : ℕ) : ℕ :=
  sSup {k | ∃ A ⊆ Finset.Icc 1 n, IsSubsetSumAntichain A ∧ A.card = k}

/-- Asymptotic `maxAntichainCard n / log_2 n → 1` for the maximum cardinality among all subset-sum antichains in `{1, ..., n}`. -/
theorem erdos_882 :
    Filter.Tendsto (fun n : ℕ => (maxAntichainCard n : ℝ) / Real.logb 2 n)
      Filter.atTop (nhds 1) := by
  sorry

/-- Greedy lower bound `log_3 n - 1 ≤ maxAntichainCard n` eventually. -/
theorem erdos_882.variants.greedy :
    ∀ᶠ n : ℕ in Filter.atTop, (Real.logb 3 n - 1 : ℝ) ≤ (maxAntichainCard n : ℝ) := by
  sorry

end Erdos882

namespace Green31

open Filter

/-- Largest Sidon subset size in `{1, ..., N}`. -/
noncomputable def F (N : ℕ) : ℝ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/-- Lindström (1969) upper bound `F(N) ≤ N^(1/2) + N^(1/4) + C`. -/
theorem green_31.variants.upper_li69 :
    ∃ C : ℝ, ∀ᶠ N in atTop, F N ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  sorry

end Green31

namespace Erdos477

open Polynomial Set

/-- The squares have no exact additive complement in `ℤ` (exactness requires each integer to have a unique representation `a + b` with `a ∈ A` and `b` a square). -/
theorem erdos_477.variants.S_sq :
    letI f := X ^ 2
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  sorry

/-- Quadratic polynomials `a x^2 + b x + c` with `a ∣ b` and `a, b ≠ 0` have no exact additive complement in `ℤ` (exactness requires each integer to have a unique representation `a + f(x)`). -/
theorem erdos_477.variants.degree_two_dvd_condition_b_ne_zero {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ∣ b) :
    let f := a • X ^ 2 + b • X + C c
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  sorry

end Erdos477

end
