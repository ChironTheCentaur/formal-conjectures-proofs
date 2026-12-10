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

public import FormalConjecturesProofs.Kummer.HMinusFC

/-!
# Solution: Relative Class Number Formula, Forward Kummer's Criterion, and Infinitude of Irregular Primes

Re-exports complete, unconditional, sorry-free Lean 4.35.0 proofs of
`RegularPrimes.infinitude_of_irregularprimes`, `KummerHMinusFC.kummerCriterionMp`,
and `KummerHMinusFC.hMinusFormula`.
-/

@[expose] public section

namespace RegularPrimes

/-- **Jensen's theorem (1915)**: the set of irregular primes is infinite (unconditional). -/
theorem infinitude_of_irregularprimes : irregularPrimes.Infinite :=
  KummerHMinusFC.irregularPrimes_infinite

end RegularPrimes
