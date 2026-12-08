/-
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

public import FormalConjecturesProofs.Artin.DedekindContinuation
public import FormalConjecturesProofs.Artin.ERHReduction

/-!
# Complete ERH-Conditional Proofs of Artin's Primitive Root Conjecture & Erdős 985 (`a = 2`)

Combines the unconditional analytic continuation and functional equation of Dedekind zeta
functions (`DedekindContinuation.exists_hasCompletedDedekindZeta`) with the zero-Hadamard
Borel–Carathéodory explicit formula (`DedekindExplicitFormula`) and four-range Hooley sieve
(`ERHReduction`) to prove all four Artin primitive-root density statements (Target 1) and
Erdős Problem 985 for `a = 2` (Target 3) purely from verbatim `ERH.ExtendedRiemannHypothesis`,
with zero unproved seams and only the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open ArtinLayerA ArtinLayerB

namespace ArtinERH

/-- **Hooley (1967) — General Artin density purely from verbatim ERH** (zero unproved seams). -/
theorem artin_hasDensity_of_ERH {a : ℤ} (hnsq : ¬IsSquare a) (hne : a ≠ -1)
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField a k)) :
    (S a).HasDensity (hooleyDensity a) {p : ℕ | p.Prime} :=
  artin_hasDensity_of_ERH_completed hnsq hne hERH
    fun k _ => exists_hasCompletedDedekindZeta (KummerField a k)

/-- **Target 1 (`ArtinPrimitiveRootsConjecture.parts.i`) purely from verbatim ERH**. -/
theorem artin_parts_i_of_ERH {a : ℤ} (hnsq : ¬IsSquare a) (hne : a ≠ -1)
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField a k)) :
    ∃ d > 0, (S a).HasDensity d {p : ℕ | p.Prime} :=
  artin_parts_i_of_ERH_completed hnsq hne hERH
    fun k _ => exists_hasCompletedDedekindZeta (KummerField a k)

/-- **Target 1 (`ArtinPrimitiveRootsConjecture.parts.ii`) purely from verbatim ERH**. -/
theorem artin_parts_ii_of_ERH {a a₀ b : ℤ} (ha : a = a₀ * b ^ 2)
    (ha' : ∀ n : ℤ, ∀ m : ℕ, m ≠ 1 → a ≠ n ^ m) (ha₀ : Squarefree a₀)
    (ha₀' : ¬a₀ ≡ 1 [ZMOD 4])
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField a k)) :
    (S a).HasDensity ArtinConstant {p : ℕ | p.Prime} :=
  artin_parts_ii_of_ERH_completed ha ha' ha₀ ha₀' hERH
    fun k _ => exists_hasCompletedDedekindZeta (KummerField a k)

/-- **Target 1 (`variants.part_ii_power_squarefreePart_not_modeq_one`) from verbatim ERH**. -/
theorem artin_pow_not_modeq_one_of_ERH {a m b : ℕ} (ha : a = b ^ m)
    (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m) (hm₂ : Odd m)
    (hb' : ¬squarefreePart b ≡ 1 [MOD 4])
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField (a : ℤ) k)) :
    (S (a : ℤ)).HasDensity (ArtinConstant * powCorrectionFactor m) {p : ℕ | p.Prime} :=
  artin_pow_not_modeq_one_of_ERH_completed ha hb hm₁ hm₂ hb' hERH
    fun k _ => exists_hasCompletedDedekindZeta (KummerField (a : ℤ) k)

/-- **Target 1 (`variants.part_ii_power_squarefreePart_modeq_one`) purely from verbatim ERH**. -/
theorem artin_pow_modeq_one_of_ERH {a m b : ℕ} (ha : a = b ^ m)
    (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m) (hm₂ : Odd m)
    (hb' : squarefreePart b ≡ 1 [MOD 4])
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField (a : ℤ) k)) :
    (S (a : ℤ)).HasDensity (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p : ℕ | p.Prime} :=
  artin_pow_modeq_one_of_ERH_completed ha hb hm₁ hm₂ hb' hERH
    fun k _ => exists_hasCompletedDedekindZeta (KummerField (a : ℤ) k)

/-- **Target 3 (Erdős Problem 985 `a = 2`) purely from verbatim ERH**. -/
theorem erdos_985_two_of_ERH
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField 2 k)) :
    {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1}.Infinite :=
  erdos_985_two_of_ERH_completed hERH
    fun k _ => exists_hasCompletedDedekindZeta (KummerField 2 k)

end ArtinERH

