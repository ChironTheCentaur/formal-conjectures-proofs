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

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Shared Verbatim Definitions for ERH Palomar Bundles

Centralizes `Nat.squarefreePart`, `ERH.IsDedekindZeta`, `ERH.ExtendedRiemannHypothesis`, and the
`ArtinPrimitiveRootsConjecture` definitions in a single module with `CommCStarAlgebra ℂ` in scope
so every elaborated constant matches `Palomar/*/Challenge.lean` (`import Mathlib`) identically.
-/

@[expose] public section

set_option autoImplicit false

namespace Nat

/-- `n.squarefreePart` is the unique `a₀ : ℕ` such that `a₀` is squarefree and `n = a₀ * b ^ 2`,
for some `b : ℕ`. -/
def squarefreePart (n : ℕ) : ℕ := n.factorization.prod fun (p e : ℕ) ↦ p ^ (e % 2)

end Nat

namespace ERH

/-- `Z` is a Dedekind zeta function of the number field `K`: it is holomorphic away from `s = 1`
and agrees with the Dedekind zeta series of `K` on `Re s > 1`, where that series converges.
Copied verbatim from `FormalConjectures/Millennium/RiemannHypothesis.lean`. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- The **Extended Riemann Hypothesis** for a number field `K`: every zero of (the analytic
continuation of) the Dedekind zeta function `ζ_K` in the critical strip `0 < Re s < 1` has
real part `1 / 2`.
Copied verbatim from `FormalConjectures/Millennium/RiemannHypothesis.lean`. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

end ERH

open ERH
open scoped Topology Nat

namespace ArtinPrimitiveRootsConjecture

open Polynomial in
/-- **Hooley's hypothesis** for `a`: the Riemann hypothesis holds for the Dedekind zeta function
of the Kummer field `ℚ(ζ_k, a^{1/k})`, the splitting field of `X^k - a` over `ℚ`, for every
squarefree `k`. -/
def HooleyHypothesis (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    letI := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
    ExtendedRiemannHypothesis (X ^ k - C (a : ℚ)).SplittingField

/-- Let `S(a)` be the set of primes such that `a` is a primitive root modulo `p`. -/
abbrev S (a : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = (p-1 : ℕ)}

/-- **Artin's Constant**: `∏_{p prime} (1 - 1 / (p * (p - 1)))`. -/
noncomputable def ArtinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1)) : ℝ)

/-- Odd-power correction factor `∏_{p ∣ m} p * (p - 2) / (p^2 - p - 1)`. -/
noncomputable def powCorrectionFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, p * (p - 2 : ℝ) / (p ^ 2 - p - 1)

/-- Entanglement correction factor for `a = b^m` when `b.squarefreePart ≡ 1 [MOD 4]`. -/
noncomputable def entanglementFactor (b : ℕ) (m : ℕ) : ℝ :=
  (1 - (∏ p ∈ (b.squarefreePart.gcd m).primeFactors, 1 / (2 - p : ℝ)) *
    (∏ p ∈ b.squarefreePart.primeFactors \ m.primeFactors, 1 / (1 + p - p ^ 2 : ℝ)))

end ArtinPrimitiveRootsConjecture
