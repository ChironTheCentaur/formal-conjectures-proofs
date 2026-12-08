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
public import FormalConjecturesProofs.Artin.ArtinERH

/-!
# Verbatim Wrapper: Hooley's ERH-Conditional Artin Primitive Root Theorems

Exposes the four conditional theorems of
`FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean`
(`google-deepmind/formal-conjectures` @ `18f6ef9d92b92f79bfa97afddfd781152d51db89`)
verbatim from `FormalConjecturesProofs.Artin.ArtinERH`.
-/

@[expose] public section

set_option autoImplicit false

open ERH
open scoped Topology Nat

namespace ArtinPrimitiveRootsConjecture

private lemma hooley_bridge {a : ℤ} (h : HooleyHypothesis a) :
    ∀ k : ℕ, Squarefree k →
      ERH.ExtendedRiemannHypothesis (ArtinLayerA.KummerField a k) := fun k hk => by
  simpa [HooleyHypothesis, ArtinLayerA.KummerField] using h k hk

private lemma artinConstant_eq : ArtinConstant = ArtinLayerA.ArtinConstant := rfl

private lemma powCorrectionFactor_eq (m : ℕ) :
    powCorrectionFactor m = ArtinLayerA.powCorrectionFactor m := rfl

private lemma entanglementFactor_eq (b m : ℕ) :
    entanglementFactor b m = ArtinLayerA.entanglementFactor b m := rfl

private lemma S_eq (a : ℤ) : S a = ArtinLayerA.S a := rfl

/-- **Artin's Conjecture on Primitive Roots**, first half, conditional on `HooleyHypothesis a`
[Ho67]. -/
theorem conditional_artin_primitive_roots.parts.i (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1)
    (h : HooleyHypothesis a) :
    ∃ x > 0, (S a).HasDensity x {p | p.Prime} :=
  ArtinERH.artin_parts_i_of_ERH ha ha' (hooley_bridge h)

/-- **Artin's Conjecture on Primitive Roots**, second half, conditional on `HooleyHypothesis a`
[Ho67]. -/
theorem conditional_artin_primitive_roots.parts.ii
    (a a_0 b : ℤ) (ha : a = a_0 * b ^ 2)
    (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0 : Squarefree a_0)
    (ha_0' : ¬a_0 ≡ 1 [ZMOD 4])
    (h : HooleyHypothesis a) :
    (S a).HasDensity ArtinConstant {p | p.Prime} := by
  rw [artinConstant_eq]
  exact ArtinERH.artin_parts_ii_of_ERH ha ha' ha_0 ha_0' (hooley_bridge h)

/-- **Artin's Conjecture on Primitive Roots**, second half, odd-power variant
(`b₀ ≢ 1 mod 4`), conditional on `HooleyHypothesis a` [Ho67]. -/
theorem conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : ¬ b.squarefreePart ≡ 1 [MOD 4])
    (h : HooleyHypothesis a) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime} := by
  rw [artinConstant_eq, powCorrectionFactor_eq]
  exact ArtinERH.artin_pow_not_modeq_one_of_ERH ha hb hm₁ hm₂ hb' (hooley_bridge h)

/-- **Artin's Conjecture on Primitive Roots**, second half, odd-power variant
(`b₀ ≡ 1 mod 4`), conditional on `HooleyHypothesis a` [Ho67]. -/
theorem conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : b.squarefreePart ≡ 1 [MOD 4])
    (h : HooleyHypothesis a) :
    (S a).HasDensity
      (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p | p.Prime} := by
  rw [artinConstant_eq, powCorrectionFactor_eq, entanglementFactor_eq]
  exact ArtinERH.artin_pow_modeq_one_of_ERH ha hb hm₁ hm₂ hb' (hooley_bridge h)

end ArtinPrimitiveRootsConjecture
