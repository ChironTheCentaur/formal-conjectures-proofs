# Lonely Runner Conjecture: Tao (2017) Logarithmic Improvement (Unconditional)

Complete, unconditional, sorry-free Lean 4.35.0 / Mathlib formalization of
`LonelyRunnerConjecture.lonely_runner_conjecture.variants.tao_2017`, matching
`google-deepmind/formal-conjectures`
(`FormalConjectures/Wikipedia/LonelyRunnerConjecture.lean`) verbatim.

## Proof Modules

- `FormalConjecturesProofs/LonelyRunnerTao2017FC.lean` — coverage, Bohr volumes, Prop. 1.1,
  moment step, Fourier/Dirichlet Bohr upper bounds (Lemma 2.2), dyadic pigeonhole,
  Propositions 3.3 and 3.4, and union-excess / overlap bounds.
- `FormalConjecturesProofs/LonelyRunnerMertens.lean` — self-contained elementary Mertens
  estimates for medium primes.
- `FormalConjecturesProofs/LonelyRunnerSieve.lean` — medium-prime upper sieve.
- `FormalConjecturesProofs/LonelyRunnerTaoCore.lean` — discharges `TaoCore (1 / 10^30)` and
  proves `LonelyRunnerConjecture.lonely_runner_conjecture.variants.tao_2017` unconditionally.
