/-
Copyright (c) 2026 Skyler Niedzielski.
Upstream RH formalization: Copyright (c) 2026 OpenAI (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0).

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
-/
import FormalConjecturesProofs.DensityHypothesisRHFC
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Unconditional Density Hypothesis via `openai/math` RH

Discharges `RiemannHypothesis` in `DensityHypothesis.density_hypothesis_zeta_zeros_of_riemannHypothesis`
using `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` from `openai/math`
(`0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache 2.0, un-peer-reviewed).
-/

namespace DensityHypothesis

/-- **The Density Hypothesis** (verbatim conclusion of `formal-conjectures`'
`DensityHypothesis.density_hypothesis_zeta_zeros`), discharged via `openai/math`'s
`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`. -/
theorem density_hypothesis_zeta_zeros_via_oai_rh (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε) :=
  density_hypothesis_zeta_zeros_of_riemannHypothesis
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis ε hε

end DensityHypothesis
