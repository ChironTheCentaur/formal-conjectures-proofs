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

public import FormalConjecturesProofs.Erdos627FC
public import FormalConjecturesProofs.Erdos739FC
public import FormalConjecturesProofs.Erdos761FC
public import FormalConjecturesProofs.Erdos762FC
public import FormalConjecturesProofs.GyarfasPathFC
public import FormalConjecturesProofs.HallRatioFC

/-!
# Proved Solution: GraphColoringAndChromatic

Re-exports the complete, sorry-free Lean 4 proofs of the 9 theorems stated in
`Palomar.GraphColoringAndChromatic.Challenge`:

- `FormalConjecturesProofs.Erdos627FC` (`Erdos627.erdos_627.variants.lower`, `Erdos627.erdos_627.variants.upper`, `Erdos627.erdos_627.variants.theta`, `Erdos627.erdos_627.variants.limit_bounds`)
- `FormalConjecturesProofs.Erdos739FC` (`Erdos739.erdos_739.variants.aleph_zero`)
- `FormalConjecturesProofs.Erdos761FC` (`Erdos761.erdos_761.variants.parts_ii_imp_i`)
- `FormalConjecturesProofs.Erdos762FC` (`Erdos762.erdos_762.variants.bounded_clique_number`)
- `FormalConjecturesProofs.GyarfasPathFC` (`GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.path`)
- `FormalConjecturesProofs.HallRatioFC` (`HallRatioConjecture.hall_ratio_conjecture.variants.hallRatio_le_fractionalChromaticNumber`)
-/
