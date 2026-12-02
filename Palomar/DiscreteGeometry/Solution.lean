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

public import FormalConjecturesProofs.Erdos97FC
public import FormalConjecturesProofs.Erdos189FC
public import FormalConjecturesProofs.Erdos507FC
public import FormalConjecturesProofs.Erdos651FC
public import FormalConjecturesProofs.Erdos668FC

/-!
# Proved Solution: DiscreteGeometry

Re-exports the complete, sorry-free Lean 4 proofs of the 8 theorems stated in
`Palomar.DiscreteGeometry.Challenge`:

- `FormalConjecturesProofs.Erdos97FC` (`Erdos97.erdos_97.variants.three_equidistant`)
- `FormalConjecturesProofs.Erdos189FC` (`Erdos189.erdos_189.variants.square`)
- `FormalConjecturesProofs.Erdos507FC` (`Erdos507.erdos_507.variants.upper_trivial`, `Erdos507.erdos_507.variants.lower_erdos`)
- `FormalConjecturesProofs.Erdos651FC` (`Erdos651.nonempty_cardSet`, `Erdos651.erdos_651.variants.antitone`)
- `FormalConjecturesProofs.Erdos668FC` (`Erdos668.erdos_668.variants.four_points`, `Erdos668.erdos_668.parts.ii`)
-/
