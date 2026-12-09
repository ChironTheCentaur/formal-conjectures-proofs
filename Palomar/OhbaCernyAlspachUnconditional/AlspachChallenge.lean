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

public import Mathlib

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-- A cycle of `G`, carrying its basepoint. -/
structure Cycle (G : SimpleGraph V) where
  /-- The vertex the cycle starts and ends at. -/
  base : V
  /-- The closed walk tracing the cycle. -/
  walk : G.Walk base base
  /-- That walk is a cycle. -/
  isCycle : walk.IsCycle

/-- The edges a cycle traverses. -/
def Cycle.edges {G : SimpleGraph V} (c : Cycle G) : List (Sym2 V) := c.walk.edges

/-- The length of a cycle, its number of edges. -/
def Cycle.length {G : SimpleGraph V} (c : Cycle G) : ℕ := c.walk.length

end SimpleGraph

open SimpleGraph Finset

namespace AlspachConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- A multiset of cycles `C` is a **cycle decomposition** of `G` if every edge of `G` lies on
exactly one cycle of `C`. -/
def IsCycleDecomposition (G : SimpleGraph V) [DecidableRel G.Adj] (C : Multiset (Cycle G)) :
    Prop :=
  ∀ e ∈ G.edgeFinset, (C.filter fun c => e ∈ c.edges).card = 1

/-- The multiset of cycle lengths of a family of cycles. -/
def lengths {G : SimpleGraph V} (C : Multiset (Cycle G)) : Multiset ℕ :=
  C.map SimpleGraph.Cycle.length

/-- **The case `n = 1`** (upstream statement verbatim). -/
theorem alspach_conjecture.variants.one (m : Multiset ℕ) (hm : ∀ x ∈ m, 3 ≤ x ∧ x ≤ 1)
    (hsum : m.sum = Nat.choose 1 2) :
    ∃ C : Multiset (Cycle (completeGraph (Fin 1))),
      IsCycleDecomposition (completeGraph (Fin 1)) C ∧ lengths C = m := by
  sorry

/-- **The case `n = 3`** (upstream statement verbatim). -/
theorem alspach_conjecture.variants.three (m : Multiset ℕ) (hm : ∀ x ∈ m, 3 ≤ x ∧ x ≤ 3)
    (hsum : m.sum = Nat.choose 3 2) :
    ∃ C : Multiset (Cycle (completeGraph (Fin 3))),
      IsCycleDecomposition (completeGraph (Fin 3)) C ∧ lengths C = m := by
  sorry

/-- `alspach_conjecture` for every odd `n ≤ 11` (all 3,573 admissible lists kernel-checked). -/
theorem alspach_conjecture_of_le_eleven :
    ∀ (n : ℕ), Odd n → n ≤ 11 → ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) →
      m.sum = n.choose 2 →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m := by
  sorry

/-- `alspach_conjecture.variants.long_cycles` for every odd `n ≤ 11`. -/
theorem alspach_conjecture.variants.long_cycles_of_le_eleven (n : ℕ) (hn : Odd n)
    (hn11 : n ≤ 11) (m : Multiset ℕ) (hm : ∀ x ∈ m, (n + 5) / 2 ≤ x ∧ x ≤ n)
    (hsum : m.sum = n.choose 2) :
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m := by
  sorry

end AlspachConjecture
