# Cramér (1936) Prime Gap and Mean-Square Prime Gap Bounds under RH

This Palomar bundle formalizes both classical RH-conditional prime-gap theorems of Cramér (1936)
from `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/CramerConjecture.lean` and
`FormalConjectures/ErdosProblems/233.lean`), purely from Mathlib's `RiemannHypothesis`.

## Definitions and Common Hypothesis

- **$n$-th prime and prime gap:** `Nat.nth Nat.Prime n` is the 0-indexed $n$-th prime ($p_0 = 2,
  p_1 = 3, \dots$) and `primeGap n = (n + 1).nth Nat.Prime - n.nth Nat.Prime` ($g_n = p_{n+1} - p_n$).
- **Common hypothesis (`RiemannHypothesis`):** Mathlib's `RiemannHypothesis`, asserting that every
  nontrivial zero $s$ of `riemannZeta` (excluding $s = 1$ and the trivial zeros $s = -2(n+1)$) has
  $\operatorname{Re}(s) = 1/2$.

## Compared Theorems

1. **`CramerConjecture.cramer_conjecture.variants.conditional_rh`:** Assuming `RiemannHypothesis`,
   $$p_{n+1} - p_n = O\bigl(\sqrt{p_n}\log p_n\bigr) \qquad (n \to \infty).$$
2. **`Erdos233.erdos_233.variants.upper_bound`:** Assuming `RiemannHypothesis`,
   $$\sum_{n < N} (p_{n+1} - p_n)^2 = O\bigl(N (\log N)^4\bigr) \qquad (N \to \infty).$$

## Proof Overview

- **Layer B (`FormalConjecturesProofs/Cramer1936Variance.lean` + 8 helper modules):** Proves
  Selberg's (1943) short-interval $L^2$ variance bound from `RiemannHypothesis`:
  $$\int_X^{2X} \bigl(\psi(x + hx) - \psi(x) - hx\bigr)^2\,dx \le C\,h\,X^2 (\log X)^2
    \qquad (X \ge 4,\ 1/X \le h \le 1/2),$$
  via Cesàro $\psi_2$ Perron smoothing, Jensen local zero counts, Landau's $\zeta'/\zeta$ lemma,
  unit-tile contour shifts to $\operatorname{Re}(s) = 1/4$ under RH, and Selberg's triangle-kernel
  mean-square bound.
- **Layer A (`FormalConjecturesProofs/Cramer1936GapsLayerA.lean`):** Deduces both
  $g_n = O(\sqrt{p_n}\log p_n)$ and $\sum_{n < N} g_n^2 = O(N (\log N)^4)$ from the variance
  bound using prime-power remainder control, dyadic layer-cake summation, and Chebyshev's bound
  $p_N \le 24 N \log N$.
