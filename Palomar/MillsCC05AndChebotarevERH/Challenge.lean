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
# Challenge: Caldwell–Cheng Mills' Constant Bound under RH and Effective Completely-Split Chebotarev under ERH

Statement-only umbrella module combining `Mills.lower_bound_of_RH` (verbatim from
`google-deepmind/formal-conjectures`) and four effective completely-split prime theorems under
`ERH.ExtendedRiemannHypothesis`.
-/

@[expose] public section

/-! ### Inlined from `Palomar.MillsCC05AndChebotarevERH.MillsChallenge` -/
section Sub_Palomar_MillsCC05AndChebotarevERH_MillsChallenge

namespace Mills

/-- Given any real `A`, `IsMills A` encodes that `⌊A^(3^n)⌋` is prime for all `n : ℕ+`. -/
abbrev IsMills (A : ℝ) : Prop := ∀ (n : ℕ+), Prime ⌊A ^ (3 ^ (n : ℕ))⌋₊

/-- For a real `A`, `IsMinMills A` is the smallest `A > 1` satisfying `IsMills A`. -/
abbrev IsMinMills (A : ℝ) : Prop := IsLeast {x | x > 1 ∧ IsMills x} A

/-- **Mills' constant lower bound (Caldwell–Cheng 2005)** under `RiemannHypothesis`. -/
theorem lower_bound_of_RH (hRH : RiemannHypothesis) {A} (hA : IsMinMills A) :
    A ∈ Set.Ioo (1.3063778838 : ℝ) 1.3063778839 := by
  sorry

end Mills
end Sub_Palomar_MillsCC05AndChebotarevERH_MillsChallenge

/-! ### Inlined from `Palomar.MillsCC05AndChebotarevERH.ChebotarevChallenge` -/
section Sub_Palomar_MillsCC05AndChebotarevERH_ChebotarevChallenge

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
end Sub_Palomar_MillsCC05AndChebotarevERH_ChebotarevChallenge
