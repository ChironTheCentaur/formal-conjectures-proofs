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

public import FormalConjecturesProofs.BurningNumberFC
public import FormalConjecturesProofs.Erdos556FC
public import FormalConjecturesProofs.Erdos767FC
public import FormalConjecturesProofs.Erdos1028FC
public import FormalConjecturesProofs.Green38FC
public import FormalConjecturesProofs.Erdos1186FC

/-!
# Proved Solution: GraphInvariantsAndCycles

Re-exports the complete, sorry-free Lean 4 proofs of the 10 theorems stated in
`Palomar.GraphInvariantsAndCycles.Challenge`:

- `FormalConjecturesProofs.BurningNumberFC` (`BurningNumberConjecture.burning_number_conjecture.variants.path`)
- `FormalConjecturesProofs.Erdos556FC` (`Erdos556.erdos_556.variants.odd_lower_bound`)
- `FormalConjecturesProofs.Erdos767FC` (`Erdos767.erdos_767.variants.czipszer`, `Erdos767.erdos_767.variants.posa`)
- `FormalConjecturesProofs.Erdos1028FC` (`Erdos1028.erdos_1028.variants.lower_bound`, `Erdos1028.erdos_1028.variants.upper_bound`, `Erdos1028.erdos_1028.variants.erdos_spencer`)
- `FormalConjecturesProofs.Green38FC` (`Green38.green_38.variants.best_upper`)
- `FormalConjecturesProofs.Erdos1186FC` (`Erdos1186.erdos_1186.variants.probabilistic`, `Erdos1186.erdos_1186.variants.van_der_waerden`)
-/
