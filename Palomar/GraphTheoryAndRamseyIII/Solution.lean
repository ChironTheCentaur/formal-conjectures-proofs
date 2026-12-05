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

public import FormalConjecturesProofs.LovaszBabaiFC
public import FormalConjecturesProofs.BondyLongestCyclesFC
public import FormalConjecturesProofs.Erdos78RamseyFC
public import FormalConjecturesProofs.Erdos1013GraverYackelFC
public import FormalConjecturesProofs.Erdos1034FC

/-!
# Proved Solution: Extremal Graph Theory, Longest Cycles, and Ramsey Bounds III

Re-exports the complete, unconditional Lean 4 proofs of the eight theorems stated in
`Palomar.GraphTheoryAndRamseyIII.Challenge`. The Bondy longest-cycle theorems are re-exported
under the canonical ASCII namespace `Arxiv2606_03696` forwarding verbatim to
`Arxiv.«2606.03696»`.
-/

@[expose] public section

namespace Arxiv2606_03696
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

def offWalk {a b : V} {G : SimpleGraph V} (w : G.Walk a b) : Set V :=
  {v | v ∉ w.support}

theorem bondy_conjecture.variants.one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 1) (hd : ((Fintype.card V : ℝ)) / 2 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length + 1 ≤ 1 :=
  Arxiv.«2606.03696».bondy_conjecture.variants.one hG hd C hC hlong u v P hP

theorem bondy_conjecture.variants.two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 2) (hd : ((Fintype.card V : ℝ) + 2) / 3 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length + 1 ≤ 2 :=
  Arxiv.«2606.03696».bondy_conjecture.variants.two hG hd C hC hlong u v P hP

end Arxiv2606_03696
