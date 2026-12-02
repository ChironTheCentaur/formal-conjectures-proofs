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

public import FormalConjecturesProofs.PetersenColoringFC
public import FormalConjecturesProofs.BergeFulkersonPetersenFC
public import FormalConjecturesProofs.TotalColoringFC
public import FormalConjecturesProofs.LinearArboricityCubicFC
public import FormalConjecturesProofs.GrahamPollakFC
public import FormalConjecturesProofs.Erdos743FC

/-!
# Proved Solution: EdgeColoringAndDecompositions

Re-exports the complete, sorry-free Lean 4 proofs of the 6 theorems stated in
`Palomar.EdgeColoringAndDecompositions.Challenge`:

- `FormalConjecturesProofs.PetersenColoringFC` (`PetersenColoringConjecture.petersen_coloring_conjecture.variants.normal_five_edge_coloring`)
- `FormalConjecturesProofs.BergeFulkersonPetersenFC` (`BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.petersen`)
- `FormalConjecturesProofs.TotalColoringFC` (`TotalColoringConjecture.total_coloring_conjecture.variants.complete_graph`)
- `FormalConjecturesProofs.LinearArboricityCubicFC` (`LinearArboricityConjecture.linear_arboricity_conjecture.variants.cubic`)
- `FormalConjecturesProofs.GrahamPollakFC` (`AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.graham_pollak`)
- `FormalConjecturesProofs.Erdos743FC` (`Erdos743.erdos_743.variants.bollobas`)
-/
