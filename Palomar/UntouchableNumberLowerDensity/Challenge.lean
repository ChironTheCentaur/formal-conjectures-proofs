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

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Order.Filter.IsBounded
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.NormNum.Prime

/-!
# Challenge: Lower Asymptotic Density of Untouchable Numbers (Chen–Zhao 2011)

Statement-only module reproducing verbatim `UntouchableNumber.chen_zhao_untouchable_lower_density`,
`Nat.IsUntouchable`, `Set.partialDensity`, and `Set.lowerDensity` from
`google-deepmind/formal-conjectures` @ `5df6107b116f`.
-/

@[expose] public section

open scoped ArithmeticFunction.sigma Nat

namespace Nat

/-- A natural number $m$ is untouchable when no $n : \mathbb{N}$ satisfies
$\sum_{d \in \mathrm{properDivisors}(n)} d = m$. Both $n = 0$ and $n = 1$ have proper-divisor sum
$0$, so $0$ is automatically excluded from `IsUntouchable`. -/
def IsUntouchable (m : ℕ) : Prop :=
  ¬ ∃ n : ℕ, ∑ d ∈ n.properDivisors, d = m

end Nat

namespace Set

open Filter

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace UntouchableNumber

/-- **Erdős (1973); Chen–Zhao (2011):** Untouchable integers have lower asymptotic density at least
$0.06$. -/
theorem chen_zhao_untouchable_lower_density :
    (6 / 100 : ℝ) ≤ Set.lowerDensity {m : ℕ | m.IsUntouchable} := by
  sorry

end UntouchableNumber
