# Cramér (1936) Prime Gaps & Erdős #233 Mean-Square Bound (via `openai/math` ERH/GRH/RH)

Author: Skyler Niedzielski ([@ChironTheCentaur](https://github.com/ChironTheCentaur)).

> **Attribution & Status Notice**
> - All conditional reductions / equivalences in this repository are unchanged and proved independently.
> - This branch composes them with the Lean 4 `ExtendedRiemannHypothesis` / `GRH` / `RiemannHypothesis` formalization released by OpenAI in [`openai/math`](https://github.com/openai/math) @ `0a7d702ba75db81ba09de7600adeefcd637588c1` (Apache License 2.0), consumed via the Mathlib-only mirror [`ChironTheCentaur/oai-erh-lean`](https://github.com/ChironTheCentaur/oai-erh-lean) @ `3bc03393f7a3b12b6102ea2c1b7fb3ce3ac43204` (full upstream fork: [`ChironTheCentaur/math`](https://github.com/ChironTheCentaur/math)).
> - **Peer-review status:** OpenAI's Dec 11–12, 2026 release has **not yet undergone formal peer review** (independent Lean kernel / comparator verification was reported by Andrew Sutherland, MIT). Every discharged corollary on this branch inherits the exact trust status of the upstream `openai/math` formalization.
> - Standalone conditional branches (`main` / `palomar/*`) remain completely untouched.

## Summary

Discharges `RiemannHypothesis` to obtain:
- `CramerConjecture.cramer_1936_via_oai_rh` (`p_{n+1} - p_n = O(√p_n log p_n)`)
- `Erdos233.erdos_233_upper_bound_via_oai_rh` (`∑_{n < N} g_n² = O(N (log N)⁴)`)
- `Cramer1936.cramerShortIntervalVariance_via_oai_rh`

## Toolchain & Dependencies

- Toolchain: `leanprover/lean4:v4.34.1`
- Mathlib: `leanprover-community/mathlib4` @ `d13f23b723b8a846827a245b89c10fc7d3f11612` (exact pin matching `openai/math`)
- External ERH/GRH/RH provider: `ChironTheCentaur/oai-erh-lean` @ `3bc03393f7a3b12b6102ea2c1b7fb3ce3ac43204` (1,081 unmodified `.lean` files from `openai/math`, Mathlib-only)
