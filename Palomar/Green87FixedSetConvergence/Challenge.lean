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

/-!
# Challenge: Convergence of the Proportion of Permutations Fixing a k-Set (Green's Open Problem 87)

Statement-only module reproducing verbatim `Green87.green_87.variants.exists_tendsto` from
`google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/87.lean`) at commit
`28503fd490f4419ab2301b0503d9223ed764ef8a`.

All definitions use only standard Mathlib primitives.
-/

@[expose] public section

namespace Green87

open Filter Asymptotics Topology

def FixesSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ s : Finset (Fin n), s.card = k ∧ s.image σ = s

noncomputable def i (n k : ℕ) : ℝ :=
  (Nat.card {σ : Equiv.Perm (Fin n) // FixesSet σ k} : ℝ) / (Nat.card (Equiv.Perm (Fin n)) : ℝ)

theorem green_87.variants.exists_tendsto (k : ℕ) :
    ∃ L : ℝ, Tendsto (fun n ↦ i n k) atTop (𝓝 L) := by
  sorry

end Green87
