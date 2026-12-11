# Conditional Reductions for Erdős–Ulam and Mills Irrationality

This Palomar bundle collects **2 explicitly conditional reduction theorems** (each taking its unproved classical input(s) as explicit named `Prop` hypotheses — neither unconditional parent theorem is claimed here), matching the upstream conclusions of `google-deepmind/formal-conjectures` at commit `5df6107b116f0228108cccd7ef0a8158c8aa7234` verbatim:

1. **`ErdosUlamProblem.erdos_ulam_problem.variants.solymosi_de_zeeuw_of_faltingsThreeSquares`** (`FormalConjecturesProofs.ErdosUlamSdZFC`):
   - **Result:** Reduces the finite-exception line/circle theorem of Solymosi–de Zeeuw (2010) — if a planar set $S \subseteq \mathbb{R}^2$ with pairwise rational distances (`PairwiseRationalDistances S`) has infinitely many points on a line or circle of positive radius, then all but finitely many points of $S$ lie on a line or circle of positive radius — to the single named unproved genus-5 Faltings hypothesis **`FaltingsThreeSquares`** (for rationals $a_1, a_2, a_3$ and $c_1, c_2, c_3 > 0$ with distinct pairs $(a_i, c_i)$, only finitely many $x \in \mathbb{Q}$ make all three $(x - a_i)^2 + c_i$ rational squares; mathematically supplied by Faltings 1983).
   - **Proved unconditionally:** Rational coordinates along a unit line, rationality of the projection and squared distance $(\alpha, \kappa)$ for off-line points, the two-point-per-pair fiber bound giving three distinct off-line pairs, and the circle-to-line reduction via radius-1 Euclidean inversion preserving rational distances.

2. **`Mills.irrational_of_shortIntervalPrimes_mahler`** (`FormalConjecturesProofs.MillsIrrationalFC`):
   - **Result:** Reduces Saito's (2025) theorem that the least Mills constant $A$ (`IsMinMills A`) is irrational to two named unproved hypotheses: **`ShortIntervalPrimes θ`** for some $\theta < 2/3$ (every large $[x - x^\theta, x]$ contains a prime; Baker–Harman–Pintz 2001 gives $\theta = 0.525$) and **`MahlerRationalPowers`** (Mahler 1957: for non-integer rational $r > 1$ and $\varepsilon > 0$, $|r^n - \operatorname{round}(r^n)| > e^{-\varepsilon n}$ eventually).
   - **Proved unconditionally:** Cube-step prime inequalities, nested-interval construction of a Mills number from any valid prime chain (`exists_of_chain`), minimality forcing $p_{k+1} \le p_k^3 + (3 p_k^3)^\theta$ via greedy-chain comparison (`minMills_small_step`), exponential decay of $|A^{3^{k+1}} - \operatorname{round}(A^{3^{k+1}})|$, and the contradiction with `MahlerRationalPowers`.

## Verification

Both theorems compile without `sorry` or `native_decide` under Lean 4.35.0 / Mathlib using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with standalone `Challenge.lean` compilation and exact recursive kernel `ConstantInfo` equality verified between `Challenge` and `Solution`.

## Related Formalizations

- Upstream statements: `FormalConjectures/Wikipedia/ErdosUlamProblem.lean` and `FormalConjectures/Wikipedia/Mills.lean` at `google-deepmind/formal-conjectures@5df6107b116f0228108cccd7ef0a8158c8aa7234`.
- Independent Mills formalizations: [`unaoya/Mills`](https://github.com/unaoya/Mills) (public Lean 4 blueprint whose high-level outline of Saito's route was referenced; zero code copied) and [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents) (independent collaborative formalization of the Mills irrationality hypotheses).
