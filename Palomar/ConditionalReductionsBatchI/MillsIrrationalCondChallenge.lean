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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

open Filter

namespace Mills

abbrev IsMills (A : ℝ) : Prop := ∀ (n : ℕ+), Prime ⌊A ^ (3 ^ (n : ℕ))⌋₊

abbrev IsMinMills (A : ℝ) : Prop := IsLeast {x | x > 1 ∧ IsMills x} A

/-- Named unproved short-interval prime hypothesis with exponent `θ`. -/
def ShortIntervalPrimes (θ : ℝ) : Prop :=
  ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∃ p : ℕ, p.Prime ∧ x - x ^ θ ≤ p ∧ (p : ℝ) ≤ x

/-- Named unproved Mahler (1957) rational-powers hypothesis. -/
def MahlerRationalPowers : Prop :=
  ∀ r : ℚ, 1 < r → (∀ m : ℤ, (m : ℚ) ≠ r) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, Real.exp (-ε * n) < |(r : ℝ) ^ n - round ((r : ℝ) ^ n)|

/-- Conditional reduction of Saito's irrationality of Mills' constant from `ShortIntervalPrimes θ`
(`θ < 2/3`) and `MahlerRationalPowers`. -/
theorem irrational_of_shortIntervalPrimes_mahler {θ : ℝ} (hθ : θ < 2 / 3)
    (hS : ShortIntervalPrimes θ) (hM : MahlerRationalPowers) {A} (hA : IsMinMills A) :
    Irrational A := by
  sorry

end Mills
