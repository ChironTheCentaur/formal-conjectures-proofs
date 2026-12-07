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
# Challenge: Permutations, Hall Ratio, Planar Incidence, Unit Distances, and Extremal Graphs

Statement-only module reproducing verbatim nine `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `28503fd490f4419ab2301b0503d9223ed764ef8a`:
- `Green87.green_87.variants.exists_tendsto` (`GreensOpenProblems/87.lean`)
- `HallRatioConjecture.hall_ratio_conjecture.variants.hallRatio_le_fractionalChromaticNumber`
  (`Paper/HallRatioConjecture.lean`)
- `Erdos669.erdos_669.variants.upper_bound`, `k_two`, `limit_le` (`ErdosProblems/669.lean`)
- `Erdos668.erdos_668.variants.four_points`, `parts.ii` (`ErdosProblems/668.lean`)
- `Erdos133.erdos_133.variants.lower_bound` (`ErdosProblems/133.lean`)
- `Erdos533.erdos_533.variants.delta_four_eq_zero` (`ErdosProblems/533.lean`)

All definitions use only standard Mathlib primitives.
-/

@[expose] public section

open scoped Finset

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

namespace EuclideanGeometry

noncomputable def linesWithPointsFor (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

end EuclideanGeometry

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

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

structure IsFractionalColoring (w : Finset V → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ w S
  indep : ∀ S, w S ≠ 0 → G.IsIndepSet (S : Set V)
  cover : ∀ v, 1 ≤ ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∈ S), w S

def fractionalColoringWeights : Set ℝ :=
  {t | ∃ w : Finset V → ℝ, G.IsFractionalColoring w ∧ ∑ S, w S = t}

noncomputable def fractionalChromaticNumber : ℝ :=
  sInf (fractionalColoringWeights G)

end SimpleGraph

namespace HallRatioConjecture

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def hallRatio (G : SimpleGraph V) : ℝ :=
  sSup {r | ∃ S : Finset V, S.Nonempty ∧
    r = (S.card : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ)}

theorem hall_ratio_conjecture.variants.hallRatio_le_fractionalChromaticNumber
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    hallRatio G ≤ G.fractionalChromaticNumber := by
  sorry

end HallRatioConjecture

namespace Erdos669

open Filter
open scoped Topology

noncomputable def linesWithAtLeastPointsFor (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | k ≤ (↑L ∩ S).ncard }

noncomputable def lineCountsAtLeast (k n : ℕ) : Set ℕ :=
  {m | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧
    (linesWithAtLeastPointsFor k (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard = m}

noncomputable def lineCountsExactly (k n : ℕ) : Set ℕ :=
  {m | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧
    (EuclideanGeometry.linesWithPointsFor k (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard = m}

noncomputable def maxLinesAtLeast (k n : ℕ) : ℕ :=
  sSup (lineCountsAtLeast k n)

noncomputable def maxLinesExactly (k n : ℕ) : ℕ :=
  sSup (lineCountsExactly k n)

theorem erdos_669.variants.upper_bound (k n : ℕ) (hk : 2 ≤ k) :
    (maxLinesAtLeast k n : ℝ) ≤ (n.choose 2 : ℝ) / (k.choose 2 : ℝ) := by
  sorry

theorem erdos_669.variants.k_two (n : ℕ) :
    maxLinesExactly 2 n = n.choose 2 ∧ maxLinesAtLeast 2 n = n.choose 2 := by
  sorry

theorem erdos_669.variants.limit_le (k : ℕ) (hk : 2 ≤ k) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => (maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    L ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  sorry

end Erdos669

namespace Erdos90

noncomputable def unitDistanceCounts (n : ℕ) : Set ℕ :=
  {unitDistNum points | (points : Finset (EuclideanSpace ℝ (Fin 2))) (_ : points.card = n)}

noncomputable def maxUnitDistances (n : ℕ) : ℕ :=
  sSup (unitDistanceCounts n)

end Erdos90

namespace Erdos668

open Filter Erdos90

theorem erdos_668.variants.four_points :
    ∃ a b c d : EuclideanSpace ℝ (Fin 2),
      dist a b = 1 ∧ dist a c = 1 ∧ dist b c = 1 ∧ dist b d = 1 ∧ dist c d = 1 ∧
      ({a, b, c, d} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4 ∧
      ∀ B : Finset (EuclideanSpace ℝ (Fin 2)), B.card = 4 →
        (unitDistNum B = maxUnitDistances 4 ↔
          ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2), f '' {a, b, c, d} = B) := by
  sorry

theorem erdos_668.parts.ii :
    ¬ ∀ n : ℕ, 3 < n → ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n ∧ B.card = n ∧
      unitDistNum A = maxUnitDistances n ∧ unitDistNum B = maxUnitDistances n ∧
      ¬ ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2), f '' A = B := by
  sorry

end Erdos668

namespace Erdos133

open Filter Asymptotics SimpleGraph

open scoped Classical in
noncomputable def f (n : ℕ) : ℕ :=
  sInf {d | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ d}

theorem erdos_133.variants.lower_bound : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (1 - ε) * √n ≤ f n := by
  sorry

end Erdos133

namespace Erdos533

open Filter SimpleGraph

open scoped Classical in
theorem erdos_533.variants.delta_four_eq_zero :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
          ∃ S : Finset (Fin n), c * n ≤ (S.card : ℝ) ∧
            G.CliqueFreeOn (S : Set (Fin n)) 3 := by
  sorry

end Erdos533
