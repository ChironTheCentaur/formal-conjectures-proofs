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

public import FormalConjecturesProofs.ButsonHadamardFC
public import FormalConjecturesProofs.PompeiuProblemFC
public import FormalConjecturesProofs.TensorRankFC
public import FormalConjecturesProofs.UnitaryOrbitAmplificationFC

/-!
# Proved Solution: MatricesTensorsAndAnalysis

Re-exports the complete, sorry-free Lean 4 proofs of the 4 theorems stated in
`Palomar.MatricesTensorsAndAnalysis.Challenge`:

- `FormalConjecturesProofs.ButsonHadamardFC` (`ButsonHadamardMatrix.butson_prime_divisibility`)
- `FormalConjecturesProofs.PompeiuProblemFC` (`PompeiuProblem.ball_not_hasPompeiuProperty`)
- `FormalConjecturesProofs.TensorRankFC` (`Arxiv.«0805.3777».isMaxRank_le_two_mul_isGenericRank`)
- `FormalConjecturesProofs.UnitaryOrbitAmplificationFC` (`UnitaryOrbitAmplification.unitary_orbit_amplification.variants.selfAdjoint`)
-/

@[expose] public section

namespace Arxiv0805_3777

open Arxiv.«0805.3777»

theorem isMaxRank_le_two_mul_isGenericRank {ds : List ℕ} {r R : ℕ} (hr : IsGenericRank ds r)
    (hR : IsMaxRank ds R) : R ≤ 2 * r :=
  Arxiv.«0805.3777».isMaxRank_le_two_mul_isGenericRank hr hR

end Arxiv0805_3777
