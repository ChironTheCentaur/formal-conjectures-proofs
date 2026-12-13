# Caldwell–Cheng Mills' Constant Bound & Effective Completely-Split Chebotarev (via `openai/math` ERH/GRH/RH)

Author: Skyler Niedzielski ([@ChironTheCentaur](https://github.com/ChironTheCentaur)).

> **Attribution & Status Notice**
> - All conditional reductions / equivalences in this repository are unchanged and proved independently.
> - This branch composes them with the Lean 4 `ExtendedRiemannHypothesis` / `GRH` / `RiemannHypothesis` formalization released by OpenAI in [`openai/math`](https://github.com/openai/math) @ `0a7d702ba75db81ba09de7600adeefcd637588c1` (Apache License 2.0), consumed via the Mathlib-only mirror [`ChironTheCentaur/oai-erh-lean`](https://github.com/ChironTheCentaur/oai-erh-lean) @ `3bc03393f7a3b12b6102ea2c1b7fb3ce3ac43204` (full upstream fork: [`ChironTheCentaur/math`](https://github.com/ChironTheCentaur/math)).
> - **Peer-review status:** OpenAI's Dec 11–12, 2026 release has **not yet undergone formal peer review** (independent Lean kernel / comparator verification was reported by Andrew Sutherland, MIT). Every discharged corollary on this branch inherits the exact trust status of the upstream `openai/math` formalization.
> - Standalone conditional branches (`main` / `palomar/*`) remain completely untouched.

## Summary

Discharges `RiemannHypothesis` and `ERH.ExtendedRiemannHypothesis` to obtain:
- `Mills.lower_bound_via_oai_rh`: `A ∈ (1.3063778838, 1.3063778839)` for the least Mills constant `A`
- Four effective completely-split Chebotarev theorems (`abs_splitTheta_sub_le`, `abs_splitPrimeCounting_sub_integral_le`, `abs_splitPrimeCounting_sub_primeCounting_div_le`, `exists_splitsCompletely_le`)

## Toolchain & Dependencies

- Toolchain: `leanprover/lean4:v4.34.1`
- Mathlib: `leanprover-community/mathlib4` @ `d13f23b723b8a846827a245b89c10fc7d3f11612` (exact pin matching `openai/math`)
- External ERH/GRH/RH provider: `ChironTheCentaur/oai-erh-lean` @ `3bc03393f7a3b12b6102ea2c1b7fb3ce3ac43204` (1,081 unmodified `.lean` files from `openai/math`, Mathlib-only)
