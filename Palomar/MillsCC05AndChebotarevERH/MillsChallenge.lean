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

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace Mills

/-- Given any real `A`, `IsMills A` encodes that `⌊A^(3^n)⌋` is prime for all `n : ℕ+`. -/
abbrev IsMills (A : ℝ) : Prop := ∀ (n : ℕ+), Prime ⌊A ^ (3 ^ (n : ℕ))⌋₊

/-- For a real `A`, `IsMinMills A` is the smallest `A > 1` satisfying `IsMills A`. -/
abbrev IsMinMills (A : ℝ) : Prop := IsLeast {x | x > 1 ∧ IsMills x} A

/-- **Mills' constant lower bound (Caldwell–Cheng 2005)** under `RiemannHypothesis`. -/
theorem lower_bound_of_RH (hRH : RiemannHypothesis) {A} (hA : IsMinMills A) :
    A ∈ Set.Ioo (1.3063778838 : ℝ) 1.3063778839 := by
  sorry

end Mills
