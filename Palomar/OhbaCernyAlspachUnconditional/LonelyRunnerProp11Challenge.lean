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

@[expose] public section

namespace LonelyRunnerConjecture

/-- For an `n`-tuple of integer velocities `v`, `deltaTuple v` is the maximal value of
`min_i ‖t v_i‖_{ℝ/ℤ}` over time `t ∈ ℝ/ℤ`. -/
noncomputable def deltaTuple {n : ℕ} (v : Fin n → ℤ) : ℝ :=
  sSup { δ : ℝ | ∃ t : AddCircle (1 : ℝ), ∀ i : Fin n, δ ≤ dist (v i • t : AddCircle (1 : ℝ)) 0 }

/-- The `n`th gap of loneliness `δ_n`: the infimum of `deltaTuple` over all `n`-tuples of
distinct nonzero integer velocities. -/
noncomputable def deltaGap (n : ℕ) : ℝ :=
  sInf { d : ℝ | ∃ v : Fin n ↪ ℤ, (∀ i : Fin n, v i ≠ 0) ∧ d = deltaTuple v }

namespace Tao2017

/-- **Tao (2017), Proposition 1.1**: unconditionally, `1 / (2n) ≤ δ_n` for all `n > 0`. -/
theorem deltaGap_ge_half {n : ℕ} (hn : 0 < n) : 1 / (2 * (n : ℝ)) ≤ deltaGap n := by
  sorry

end Tao2017

end LonelyRunnerConjecture
