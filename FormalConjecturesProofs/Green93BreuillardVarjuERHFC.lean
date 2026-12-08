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

public import Mathlib
public import FormalConjecturesProofs.Green93.Green93ERH

/-!
# Verbatim Wrapper: Breuillard–Varjú Theorem (Green's Open Problem 93) under ERH

Exposes `Green93.green_93.variants.breuillard_varju` verbatim from
`FormalConjectures/GreensOpenProblems/93.lean` (`google-deepmind/formal-conjectures` @
`18f6ef9d92b92f79bfa97afddfd781152d51db89`) using `FormalConjecturesProofs.Green93.Green93ERH`.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial Filter
open scoped Topology

namespace Green93

/-- **Breuillard and Varjú [BrVa19, Theorem 1]**: assuming `ZeroOneRootFieldsRH`, the probability
`irreducibleProb 1 n` that a random monic degree-`n` `{0, 1}`-polynomial with constant term `1`
is irreducible tends to `1` as `n → ∞`. -/
theorem green_93.variants.breuillard_varju :
    ZeroOneRootFieldsRH → Tendsto (fun n : ℕ ↦ irreducibleProb 1 n) atTop (𝓝 1) :=
  green_93_breuillard_varju

end Green93
