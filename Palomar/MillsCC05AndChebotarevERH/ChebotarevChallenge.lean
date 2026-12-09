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

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public section

set_option autoImplicit false

namespace ERH

def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

end ERH

open NumberField
open scoped BigOperators Classical

namespace ChebotarevSplitERH

noncomputable section

section SplitPrimes

variable (K : Type*) [Field K] [NumberField K]

/-- A rational prime `p` **splits completely** in `K` if every prime `P` of `𝓞 K` above `p` has
ramification index `e(P | p) = 1` and inertia degree `f(P | p) = 1`. -/
def splitsCompletely (p : ℕ) : Prop :=
  p.Prime ∧ ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
    P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1

end SplitPrimes

section Counting

variable (K : Type*) [Field K] [NumberField K]

/-- `π_split(K, x)`: the number of rational primes `p ≤ x` splitting completely in `K`. -/
def splitPrimeCounting (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (splitsCompletely K)).card

/-- `θ_split(K, x) = ∑_{p ≤ x, p splits completely in K} log p`. -/
def splitTheta (x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (x + 1)).filter (splitsCompletely K), Real.log (p : ℝ)

variable {K}

theorem abs_splitTheta_sub_le [IsGalois ℚ K] (hERH : ERH.ExtendedRiemannHypothesis K)
    {x : ℕ} (hx : 2 ≤ x) :
    |splitTheta K x - (x : ℝ) / (Module.finrank ℚ K : ℝ)| ≤
      20000000 * Real.sqrt (x : ℝ) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 +
          (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) := by
  sorry

theorem abs_splitPrimeCounting_sub_integral_le [IsGalois ℚ K]
    (hERH : ERH.ExtendedRiemannHypothesis K) {x : ℕ} (hx : 2 ≤ x) :
    |(splitPrimeCounting K x : ℝ) -
        ∫ t in (2 : ℝ)..(x : ℝ), 1 / ((Module.finrank ℚ K : ℝ) * Real.log t)| ≤
      50000000 * Real.sqrt (x : ℝ) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 +
          (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) := by
  sorry

theorem abs_splitPrimeCounting_sub_primeCounting_div_le [IsGalois ℚ K]
    (hERH : ERH.ExtendedRiemannHypothesis K) (hERH_Q : ERH.ExtendedRiemannHypothesis ℚ)
    {x : ℕ} (hx : 2 ≤ x) :
    |(splitPrimeCounting K x : ℝ) - (Nat.primeCounting x : ℝ) / (Module.finrank ℚ K : ℝ)| ≤
      100000000 * Real.sqrt (x : ℝ) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 +
          (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) := by
  sorry

end Counting

section LeastPrime

variable {K : Type*} [Field K] [NumberField K]

theorem exists_splitsCompletely_le [IsGalois ℚ K] (hERH : ERH.ExtendedRiemannHypothesis K) :
    ∃ p : ℕ, p.Prime ∧ splitsCompletely K p ∧
      (p : ℝ) ≤ 2 ^ 100 * ((Module.finrank ℚ K : ℝ) + Real.log |(discr K : ℝ)|) ^ 2 *
        (Real.log (|(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) + 2)) ^ 8 := by
  sorry

end LeastPrime

end

end ChebotarevSplitERH
