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
# Challenge: Short Egyptian Fractions, Separated Distances, Equidistribution of `(3/2)^n`, and Planar `L_p` Rogers–Shephard

Statement-only module reproducing verbatim eight `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos304.erdos_304.variants.{upper_1950, upper_1985}`
- `Erdos670.erdos_670.variants.{dim_one, uniform_in_dim}`
- `Equidistribution.{isEquidistributedModuloOne_transcendental_three_halves_pow, isAccumulationPoint_three_halves_pow_infinite}`
- `Arxiv2607_03582.{volume_lpSum_le, volume_lpSum_eq_of_isParallelogramAtOrigin}` (canonical ASCII alias for `Arxiv.«2607.03582»`)

All definitions use only standard Mathlib primitives.
-/

@[expose] public section

section SharedDefs

open scoped Topology

def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
  Filter.atTop.Tendsto (fun n => ((Finset.range n).filter
    fun m => s m ∈ Set.Icc c d).card / (n : ℝ)) (𝓝 <| (d - c) / (b - a))

def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  IsEquidistributed 0 1 (fun n => Int.fract (s n))

end SharedDefs

namespace Erdos304

open Asymptotics Filter

def unitFractionExpressible (a b : ℕ) : Set ℕ :=
  {k | ∃ s : Finset ℕ, s.card = k ∧ (∀ n ∈ s, n > 1) ∧ (a / b : ℚ) = ∑ n ∈ s, (n : ℚ)⁻¹}

noncomputable def smallestCollection (a b : ℕ) : ℕ := sInf (unitFractionExpressible a b)

noncomputable def smallestCollectionTo (b : ℕ) : ℕ :=
  sSup {smallestCollection a b | a ∈ Finset.Ico 1 b}

theorem erdos_304.variants.upper_1950 :
    (fun b => (smallestCollectionTo b : ℝ)) =O[atTop]
      (fun b => Real.log b / Real.log (Real.log b)) := by
  sorry

theorem erdos_304.variants.upper_1985 :
    (fun b => (smallestCollectionTo b : ℝ)) =O[atTop]
      (fun b => Real.sqrt (Real.log b)) := by
  sorry

end Erdos304

namespace Erdos670

open Filter

def HasSeparatedDistances {X : Type*} [MetricSpace X] (A : Finset X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A, a ≠ b → c ≠ e → s(a, b) ≠ s(c, e) →
    1 ≤ |dist a b - dist c e|

theorem erdos_670.variants.dim_one :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = n → HasSeparatedDistances A →
        (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) := by
  sorry

theorem erdos_670.variants.uniform_in_dim :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
      ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n → HasSeparatedDistances A →
        (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) := by
  sorry

end Erdos670

namespace Equidistribution

def IsAccumulationPoint (x : ℝ) (s : ℕ → ℝ) : Prop :=
  x ∈ closure (Set.range s \ {x})

theorem isEquidistributedModuloOne_transcendental_three_halves_pow :
    ¬ ∀ x : ℝ, Transcendental ℚ x →
      IsEquidistributedModuloOne (fun n ↦ x * (3 / 2 : ℝ) ^ n) := by
  sorry

theorem isAccumulationPoint_three_halves_pow_infinite :
    {x | IsAccumulationPoint x (fun n => Int.fract <| (3 / 2 : ℝ)^n)}.Infinite := by
  sorry

end Equidistribution

namespace Arxiv.«2607.03582»

open MeasureTheory Real

noncomputable def supportFunction (K : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⨆ x : K, inner ℝ (x : EuclideanSpace ℝ (Fin 2)) u

noncomputable def lpSum (p : ℝ) (K L : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ u : EuclideanSpace ℝ (Fin 2), inner ℝ x u ≤ (supportFunction K u ^ p + supportFunction L u ^ p) ^ (1 / p)}

def HasCentreOfSymmetry (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin 2), ∀ x, x ∈ K ↔ (2 • c - x) ∈ K

noncomputable def rsConstant (q : ℝ) : ℝ :=
  2 * Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q) + 2

def IsParallelogramAtOrigin (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ a b : EuclideanSpace ℝ (Fin 2), LinearIndependent ℝ ![a, b] ∧ K = convexHull ℝ {0, a, b, a + b}

end Arxiv.«2607.03582»

namespace Arxiv2607_03582

open MeasureTheory Real Arxiv.«2607.03582»

theorem volume_lpSum_le (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) (hsym : HasCentreOfSymmetry K) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K)
    (p q : ℝ) (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p K (-K)) ≤ ENNReal.ofReal (rsConstant q) * volume K := by
  sorry

theorem volume_lpSum_eq_of_isParallelogramAtOrigin (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hpar : IsParallelogramAtOrigin K) (p q : ℝ) (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p K (-K)) = ENNReal.ofReal (rsConstant q) * volume K := by
  sorry

end Arxiv2607_03582
