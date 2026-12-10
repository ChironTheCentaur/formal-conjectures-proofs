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

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Challenge: Relative Class Number Formula, Forward Kummer's Criterion, and Infinitude of Irregular Primes

Statement-only module reproducing verbatim:
- `RegularPrimes.IsRegularPrime`, `RegularPrimes.regularPrimes`, `RegularPrimes.irregularPrimes`,
  and `RegularPrimes.infinitude_of_irregularprimes` from `google-deepmind/formal-conjectures`
  (`FormalConjectures/Wikipedia/RegularPrimes.lean` @ `6fbb54f24ccc2e64dcfaffc28c58950e377110d2`),
- `RegularPrimes.KummerCriterionMp` (forward half of Kummer's criterion), and
- `KummerPadicFC.HMinusFormula` (the analytic relative class number formula for `ℚ(ζ_p)`).
-/

set_option autoImplicit false

@[expose] public section

open scoped NumberField
open Finset

variable (p : ℕ)

namespace RegularPrimes

/-- A natural prime number `p` is regular if `p` is coprime with the order of the class group
of the `p`-th cyclotomic field. -/
noncomputable def IsRegularPrime [Fact p.Prime] : Prop :=
  p.Coprime <| Fintype.card <| ClassGroup (𝓞 <| CyclotomicField p ℚ)

/-- The set of regular primes. -/
def regularPrimes : Set ℕ := { p | ∃ (hp : Nat.Prime p), @IsRegularPrime p ⟨hp⟩ }

/-- The set of irregular primes. -/
def irregularPrimes : Set ℕ := { p | ∃ (hp : Nat.Prime p), ¬ @IsRegularPrime p ⟨hp⟩ }

/-- **Kummer's criterion, forward half**: a regular prime divides no numerator of `B_k`
for even `k ∈ [2, p - 3]`. -/
def KummerCriterionMp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], IsRegularPrime p →
    ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num

/-- **Jensen's theorem (1915)**: the set of irregular primes is infinite. -/
theorem infinitude_of_irregularprimes : irregularPrimes.Infinite := by
  sorry

end RegularPrimes

namespace KummerPadicFC

/-- The first generalised Bernoulli number `B_{1,χ} = (1/p) ∑_{a=1}^{p-1} a χ(a)`. -/
noncomputable def B1 {p : ℕ} (χ : DirichletCharacter ℂ p) : ℂ :=
  (1 / (p : ℂ)) * ∑ a ∈ Finset.Ico 1 p, (a : ℂ) * χ (a : ZMod p)

open scoped Classical in
/-- **The relative class number formula** for `ℚ(ζ_p)` (Kummer 1850; Washington, Thm 4.17):
`h(ℚ(ζ_p)) / h(ℚ(ζ_p)⁺) = 2p ∏_{χ odd} ‖B_{1,χ} / 2‖`. -/
def HMinusFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ((NumberField.classNumber (CyclotomicField p ℚ) : ℝ) /
      (NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) : ℝ)) =
    2 * p * ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd), ‖B1 χ / 2‖

end KummerPadicFC

namespace KummerHMinusFC

/-- **Analytic relative class number formula** for `ℚ(ζ_p)` (unconditional). -/
theorem hMinusFormula : KummerPadicFC.HMinusFormula := by
  sorry

/-- **Kummer's criterion (forward half)** (unconditional). -/
theorem kummerCriterionMp : RegularPrimes.KummerCriterionMp := by
  sorry

end KummerHMinusFC
