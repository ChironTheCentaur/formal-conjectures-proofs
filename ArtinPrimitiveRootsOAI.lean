/-
Copyright (c) 2026 Skyler Niedzielski.
Upstream ERH formalization: Copyright (c) 2026 OpenAI (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0).

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
-/
import Palomar.ArtinPrimitiveRootsERH.Solution
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Unconditional Artin's Conjecture on Primitive Roots via `openai/math` ERH

Discharges `HooleyHypothesis a` across all four Artin primitive-root density theorems
using `OAI.NumberTheory.ERH.extended_riemann_hypothesis` (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`).
-/

namespace ArtinPrimitiveRootsConjecture

open Polynomial

private theorem oai_erh (K : Type*) [Field K] [NumberField K] :
    ERH.ExtendedRiemannHypothesis K := fun Z hZ s h0 h1 hs =>
  OAI.NumberTheory.ERH.extended_riemann_hypothesis K Z ⟨hZ.1, hZ.2⟩ s h0 h1 hs

/-- Discharges `HooleyHypothesis a` for every `a : ℤ` from `openai/math`'s ERH. -/
theorem hooleyHypothesis_via_oai_erh (a : ℤ) : HooleyHypothesis a := by
  unfold HooleyHypothesis
  intro k _
  exact @oai_erh _ _ _

/-- **Artin's Conjecture on Primitive Roots**, part (i), discharged via `openai/math` ERH. -/
theorem artin_primitive_roots_parts_i_via_oai_erh (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1) :
    ∃ x > 0, (S a).HasDensity x {p | p.Prime} :=
  conditional_artin_primitive_roots.parts.i a ha ha' (hooleyHypothesis_via_oai_erh a)

/-- **Artin's Conjecture on Primitive Roots**, part (ii), discharged via `openai/math` ERH. -/
theorem artin_primitive_roots_parts_ii_via_oai_erh
    (a a_0 b : ℤ) (ha : a = a_0 * b ^ 2)
    (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0 : Squarefree a_0)
    (ha_0' : ¬a_0 ≡ 1 [ZMOD 4]) :
    (S a).HasDensity ArtinConstant {p | p.Prime} :=
  conditional_artin_primitive_roots.parts.ii a a_0 b ha ha' ha_0 ha_0'
    (hooleyHypothesis_via_oai_erh a)

/-- **Artin's Conjecture on Primitive Roots**, odd power (`b.squarefreePart ≢ 1 [MOD 4]`),
discharged via `openai/math` ERH. -/
theorem artin_primitive_roots_power_not_modeq_one_via_oai_erh
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : ¬ b.squarefreePart ≡ 1 [MOD 4]) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime} :=
  conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one
    a m b ha hb hm₁ hm₂ hb' (hooleyHypothesis_via_oai_erh a)

/-- **Artin's Conjecture on Primitive Roots**, odd power (`b.squarefreePart ≡ 1 [MOD 4]`),
discharged via `openai/math` ERH. -/
theorem artin_primitive_roots_power_modeq_one_via_oai_erh
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : b.squarefreePart ≡ 1 [MOD 4]) :
    (S a).HasDensity
      (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p | p.Prime} :=
  conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
    a m b ha hb hm₁ hm₂ hb' (hooleyHypothesis_via_oai_erh a)

end ArtinPrimitiveRootsConjecture
