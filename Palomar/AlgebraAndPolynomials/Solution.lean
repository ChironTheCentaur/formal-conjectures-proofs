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

public import FormalConjecturesProofs.CasasAlveroFC
public import FormalConjecturesProofs.FirstProof4FC
public import FormalConjecturesProofs.Green24FC
public import FormalConjecturesProofs.Green87FC
public import FormalConjecturesProofs.MicroscopicWeightingFC
public import FormalConjecturesProofs.PierceBirkhoffDimOneFC

/-!
# Proved Solution: AlgebraAndPolynomials

Re-exports the complete, sorry-free Lean 4 proofs of the 10 theorems stated in
`Palomar.AlgebraAndPolynomials.Challenge`:

- `FormalConjecturesProofs.CasasAlveroFC` (`CasasAlvero.casas_alvero.prime_power`, `CasasAlvero.casas_alvero.double_prime_power`)
- `FormalConjecturesProofs.FirstProof4FC` (`Arxiv.«2602.05192».four_2`, `Arxiv.«2602.05192».four_3`)
- `FormalConjecturesProofs.Green24FC` (`Green24.variants.upper_HL`, `Green24.variants.lower_HL`)
- `FormalConjecturesProofs.Green87FC` (`Green87.green_87.variants.exists_tendsto`)
- `FormalConjecturesProofs.MicroscopicWeightingFC` (`Arxiv.«2607.05349».hasFiniteConcentration_of_hasMicroscopicWeighting`, `Arxiv.«2607.05349».hasMicroscopicWeighting_iff_of_isUnit`)
- `FormalConjecturesProofs.PierceBirkhoffDimOneFC` (`PierceBirkhoff.pierce_birkhoff_conjecture_dim_one`)
-/
