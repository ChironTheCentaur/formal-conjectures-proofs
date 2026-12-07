/-
Copyright 2026 The Formal Conjectures Authors.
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
# Challenge: Non-Dividing Sets — ELRSS Bound and Disproof of $N^{1/2 - o(1)}$ (Erdős #131)

Statement-only module reproducing verbatim two `category research solved` theorems from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/131.lean`) at commit
`3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos131.erdos_131.variants.elrss` (Erdős–Lev–Rauzy–Sándor–Sárközy 1999: $F(N) < 3\sqrt{N} + 1$)
- `Erdos131.erdos_131` (main Erdős Problem 131: $F(N)$ does not grow as $N^{1/2 - o(1)}$)

All definitions use only standard Mathlib primitives.
-/

@[expose] public section

open Filter Topology

namespace Erdos131

def NonDividing (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ S ⊆ A.erase a, S.Nonempty → ¬ a ∣ ∑ x ∈ S, x

instance (A : Finset ℕ) : Decidable (NonDividing A) := by
  unfold NonDividing; infer_instance

def F (N : ℕ) : ℕ :=
  (((Finset.Icc 1 N).powerset).filter NonDividing).sup Finset.card

theorem erdos_131.variants.elrss (N : ℕ) : (F N : ℝ) < 3 * Real.sqrt N + 1 := by
  sorry

theorem erdos_131 :
    ¬ ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / 2 - f N) < (F N : ℝ) := by
  sorry

end Erdos131
