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

public import FormalConjecturesProofs.Erdos1098FC
public import FormalConjecturesProofs.FernandesRankFC
public import FormalConjecturesProofs.Green100FC
public import FormalConjecturesProofs.LeinsterGroupFC
public import FormalConjecturesProofs.NoetherProblemFC

/-!
# Proved Solution: GroupTheory

Re-exports the complete, sorry-free Lean 4 proofs of the 11 theorems stated in
`Palomar.GroupTheory.Challenge`:

- `FormalConjecturesProofs.Erdos1098FC` (`Erdos1098.erdos_1098.variants.center_finiteIndex`)
- `FormalConjecturesProofs.FernandesRankFC` (`Arxiv.«2605.12342».conjecture_1.variants.rank_3_3`, `Arxiv.«2605.12342».conjecture_1.variants.rank_4_3`, `Arxiv.«2605.12342».conjecture_1.variants.rank_4_4`)
- `FormalConjecturesProofs.Green100FC` (`Green100.green_100.variants.residuallyFinite_isSofic`, `Green100.green_100.variants.sofic_isHyperlinear`)
- `FormalConjecturesProofs.LeinsterGroupFC` (`LeinsterGroup.abelian_is_leinster_iff_cyclic_perfect`, `LeinsterGroup.exists_nonabelian_leinster_group`, `LeinsterGroup.dihedral_is_leinster_iff_odd_perfect`)
- `FormalConjecturesProofs.NoetherProblemFC` (`NoetherProblem.noether_problem.variants.two`, `NoetherProblem.noether_problem.variants.three`)
-/

@[expose] public section

namespace Arxiv2605_12342

open Arxiv.«2605.12342»

theorem conjecture_1.variants.rank_3_3 :
    ∀ h₁ h₂ : gammaSubgroup 3 3, Subgroup.closure {h₁, h₂} ≠ ⊤ :=
  Arxiv.«2605.12342».conjecture_1.variants.rank_3_3

theorem conjecture_1.variants.rank_4_3 :
    ∀ h₁ h₂ : gammaSubgroup 4 3, Subgroup.closure {h₁, h₂} ≠ ⊤ :=
  Arxiv.«2605.12342».conjecture_1.variants.rank_4_3

theorem conjecture_1.variants.rank_4_4 :
    ∀ h₁ h₂ : gammaSubgroup 4 4, Subgroup.closure {h₁, h₂} ≠ ⊤ :=
  Arxiv.«2605.12342».conjecture_1.variants.rank_4_4

end Arxiv2605_12342
