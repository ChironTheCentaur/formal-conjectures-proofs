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

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Challenge: Cramér (1936) Prime Gap and Mean-Square Gap Bounds under RH

Statement-only module reproducing verbatim:
- `primeGap` (`FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean`),
- `CramerConjecture.cramer_conjecture.variants.conditional_rh`
  (`FormalConjectures/Wikipedia/CramerConjecture.lean`), and
- `Erdos233.erdos_233.variants.upper_bound`
  (`FormalConjectures/ErdosProblems/233.lean`)
from `google-deepmind/formal-conjectures`.
-/

set_option autoImplicit false

@[expose] public section

/--
The prime gap: the difference between the $n+1$-th and $n$-th prime.
-/
noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

open scoped Asymptotics

namespace CramerConjecture

/-- **Cramér's Conditional Prime Gap Bound** [Cr36]: under `RiemannHypothesis`,
$p_{n+1} - p_n = O(\sqrt{p_n} \log p_n)$. -/
theorem cramer_conjecture.variants.conditional_rh (hRH : RiemannHypothesis) :
    (fun n : ℕ => (primeGap n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.sqrt (Nat.nth Nat.Prime n) * Real.log (Nat.nth Nat.Prime n)) := by
  sorry

end CramerConjecture

namespace Erdos233

open Filter Real

/--
Cramér proved an upper bound of $O(N(\log N)^4)$ conditional on the Riemann hypothesis.
-/
theorem erdos_233.variants.upper_bound (h : RiemannHypothesis) :
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) =O[atTop]
      fun N => N * (log N) ^ 4 := by
  sorry

end Erdos233
