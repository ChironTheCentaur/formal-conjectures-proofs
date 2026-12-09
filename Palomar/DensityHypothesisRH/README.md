# Unconditional Zero-Counting Bound `N(1/2, T) ≪ T^{1+ε}` and the Density Hypothesis under RH

This Palomar bundle formalizes two theorems on the multiplicity-weighted zero count
$$N(\sigma, T) = \texttt{DensityHypothesis.zetaZeroCount}\ \sigma\ T
  = \sum_{\substack{\sigma \le \operatorname{Re}(s) \le 1 \\ 0 < \operatorname{Im}(s) \le T}}
    \operatorname{ord}_s(\zeta)$$
for Mathlib's `riemannZeta`, reproducing `Complex.zeroCountOn` and `DensityHypothesis.zetaZeroCount`
verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`.

## Compared Theorems

1. **`DensityHypothesisRH.zetaZeroCount_half_le_rpow` (Unconditional):** For every real $\varepsilon > 0$,
   there exists $C > 0$ such that for all $T \ge 2$,
   $$N(1/2, T) \le C\,T^{1 + \varepsilon}.$$
2. **`DensityHypothesis.density_hypothesis_zeta_zeros_of_riemannHypothesis` (Conditional on `RiemannHypothesis`):**
   Assuming Mathlib's `RiemannHypothesis`, for every real $\varepsilon > 0$, there exists $C > 0$
   such that for all $\frac{1}{2} \le \sigma \le 1$ and $T \ge 2$,
   $$N(\sigma, T) \le C\,T^{2(1 - \sigma) + \varepsilon}.$$
   *(The unconditional Density Hypothesis `DensityHypothesis.density_hypothesis_zeta_zeros` remains
   open and is not claimed unconditionally.)*

## Proof Overview

1. **Polynomial growth on $\operatorname{Re}(s) > 0$:** Telescopes
   $\zeta(s) - \frac{1}{s-1} = \sum_{m \ge 1} \bigl(m^{-s} - \int_m^{m+1} x^{-s}\,dx\bigr)$ and
   identifies it with Mathlib's `riemannZeta₀` by the identity theorem, bounding
   $\|(s-1)\zeta(s)\|$ polynomially on $\operatorname{Re}(s) \ge \delta$.
2. **Center lower bound & Jensen on unit strips:** Combines $\|\zeta(2+it)\| \ge 2 - \pi^2/6$ with
   Mathlib's `AnalyticOnNhd.sum_divisor_le` on discs of radii $8/5 < 19/10$ centered at
   $2 + (k + 1/2)i$ across $\lceil T \rceil$ unit strips to obtain
   $N(1/2, T) \le (T + 1) \log(M(T)/L) / \log(19/16) \le C_\varepsilon T^{1+\varepsilon}$.
3. **Deduction under RH:** For $\sigma > 1/2$, `RiemannHypothesis` forces $N(\sigma, T) = 0$; for
   $\sigma = 1/2$, $2(1 - \sigma) + \varepsilon = 1 + \varepsilon$.
