/-
Copyright (c) 2026 Skyler Niedzielski.
Upstream RH formalization: Copyright (c) 2026 OpenAI (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0).

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
-/
import Palomar.Cramer1936PrimeGapsRH.Solution
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Unconditional Cramér (1936) Prime Gap & Erdős #233 Bounds via `openai/math` RH

Discharges `RiemannHypothesis` in `Cramer1936` using
`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`).
-/

open scoped Asymptotics

namespace Cramer1936

/-- Selberg short-interval variance bound discharged via `openai/math` RH. -/
theorem cramerShortIntervalVariance_via_oai_rh : CramerShortIntervalVariance :=
  cramerShortIntervalVariance_of_RH
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

end Cramer1936

namespace CramerConjecture

/-- **Cramér (1936) prime gap bound** `$p_{n+1} - p_n = O(\sqrt{p_n} \log p_n)$`,
discharged via `openai/math` RH. -/
theorem cramer_1936_via_oai_rh :
    (fun n : ℕ => (primeGap n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.sqrt (Nat.nth Nat.Prime n) * Real.log (Nat.nth Nat.Prime n)) :=
  cramer_conjecture.variants.conditional_rh
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

end CramerConjecture

namespace Erdos233

open Filter Real

/-- **Cramér (1936) / Erdős #233 mean-square prime gap bound**
`$\sum_{n < N} g_n^2 = O(N (\log N)^4)$`, discharged via `openai/math` RH. -/
theorem erdos_233_upper_bound_via_oai_rh :
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) =O[atTop]
      fun N => N * (log N) ^ 4 :=
  erdos_233.variants.upper_bound
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

end Erdos233
