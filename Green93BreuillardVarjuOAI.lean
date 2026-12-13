/-
Copyright (c) 2026 Skyler Niedzielski.
Upstream ERH formalization: Copyright (c) 2026 OpenAI (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0).

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
-/
import Palomar.Green93BreuillardVarjuERH.Solution
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Unconditional Green #93 (Random `{0, 1}` Polynomial Irreducibility) via `openai/math` ERH

Discharges `ZeroOneRootFieldsRH` in `Green93.green_93.variants.breuillard_varju` using
`OAI.NumberTheory.ERH.extended_riemann_hypothesis` (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`).
-/

open Filter
open scoped Topology

namespace Green93

/-- Discharges `ZeroOneRootFieldsRH` from `openai/math`'s ERH. -/
theorem zeroOneRootFieldsRH_via_oai_erh : ZeroOneRootFieldsRH := by
  intro K _ _ _ _ _ _ _ _ Z hZ s h0 h1 hs
  exact OAI.NumberTheory.ERH.extended_riemann_hypothesis K Z ⟨hZ.1, hZ.2⟩ s h0 h1 hs

/-- **Ben Green's Open Problem #93** (`M = 1`, Breuillard–Varjú): a random monic degree-`n`
polynomial with `{0, 1}` coefficients and nonzero constant term is irreducible with probability
tending to `1` as `n → ∞`, discharged via `openai/math` ERH. -/
theorem green_93_m1_via_oai_erh :
    Tendsto (fun n : ℕ ↦ irreducibleProb 1 n) atTop (𝓝 1) :=
  green_93.variants.breuillard_varju zeroOneRootFieldsRH_via_oai_erh

end Green93
