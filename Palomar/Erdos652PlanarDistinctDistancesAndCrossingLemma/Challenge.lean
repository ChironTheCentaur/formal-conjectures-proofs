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
# Challenge: Erdős Problem 652 — Bipartite Planar Distinct Distances and the Crossing Lemma

Statement-only module reproducing verbatim all seven `category research solved` theorems from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/652.lean`) at commit
`3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos652.erdos_652.variants.first`
- `Erdos652.erdos_652.variants.product`
- `Erdos652.erdos_652.variants.elekes`
- `Erdos652.erdos_652.variants.mathialagan`
- `Erdos652.erdos_652.variants.kth_lower_bound`
- `Erdos652.erdos_652.variants.order_sqrt`
- `Erdos652.erdos_652`

All definitions use only standard Mathlib primitives (`EuclideanSpace ℝ (Fin 2)` expanded directly).
-/

@[expose] public section

open scoped Finset

section MetricDefs

variable {X : Type*} [MetricSpace X]

open Classical in
noncomputable def distinctDistancesFrom (points : Finset X) (pt : X) : ℕ :=
  #((points.erase pt).image fun x => dist x pt)

end MetricDefs

namespace Erdos652

open Filter

open scoped Classical in
def AdmissibleConstant (k : ℕ) (a : ℝ) : Prop :=
  0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ points : Finset (EuclideanSpace ℝ (Fin 2)),
    points.card = n ∧
      k ≤ (points.filter fun point => (distinctDistancesFrom points point : ℝ) <
        a * Real.sqrt n).card

noncomputable def alpha (k : ℕ) : ℝ :=
  sInf {a | AdmissibleConstant k a}

theorem erdos_652.variants.first (n : ℕ) (hn : 2 ≤ n) :
    ∃ points : Finset (EuclideanSpace ℝ (Fin 2)), points.card = n ∧
      ∃ point ∈ points, distinctDistancesFrom points point = 1 := by
  sorry

theorem erdos_652.variants.product :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset (EuclideanSpace ℝ (Fin 2)),
      ∀ p ∈ points, ∀ q ∈ points, p ≠ q →
        c * points.card ≤
          (distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q := by
  sorry

theorem erdos_652.variants.elekes :
    ∀ k : ℕ, ∃ a : ℝ, AdmissibleConstant k a := by
  sorry

open scoped Classical in
theorem erdos_652.variants.mathialagan :
    ∃ c : ℝ, 0 < c ∧ ∀ P Q : Finset (EuclideanSpace ℝ (Fin 2)),
      2 ≤ P.card → P.card ^ 3 ≤ Q.card →
        ∃ p ∈ P, c * Real.sqrt ((P.card : ℝ) * Q.card) ≤
          (Q.image fun q => dist p q).card := by
  sorry

open scoped Classical in
theorem erdos_652.variants.kth_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset (EuclideanSpace ℝ (Fin 2)), ∀ k : ℕ,
      2 ≤ k → k ^ 3 ≤ points.card →
        (points.filter fun point => (distinctDistancesFrom points point : ℝ) <
          c * Real.sqrt ((k : ℝ) * points.card)).card < k := by
  sorry

theorem erdos_652.variants.order_sqrt :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      c * Real.sqrt k ≤ alpha k ∧ alpha k ≤ C * Real.sqrt k := by
  sorry

theorem erdos_652 : Tendsto alpha atTop atTop := by
  sorry

end Erdos652
