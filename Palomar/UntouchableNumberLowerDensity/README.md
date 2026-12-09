# Lower Asymptotic Density of Untouchable Numbers (≥ 0.06)

This Palomar bundle proves the unconditional Chen–Zhao (2011) lower bound on the lower asymptotic
density of untouchable numbers from `google-deepmind/formal-conjectures`
(`FormalConjectures/Wikipedia/UntouchableNumber.lean` @ `5df6107b116f`).

## Definitions and Statement

- **Untouchable number (`Nat.IsUntouchable m`):** A natural number $m \in \mathbb{N}$ such that no
  $n \in \mathbb{N}$ has proper-divisor sum $s(n) = \sum_{d \mid n,\, d < n} d = m$. Since
  $s(0) = s(1) = 0$, $0$ is not untouchable.
- **Lower natural density (`Set.lowerDensity S`):** For $S \subseteq \mathbb{N}$,
  $$\underline{d}(S) = \liminf_{b \to \infty} \frac{\#(S \cap \{0, \dots, b-1\})}{b}.$$
- **Compared theorem (`UntouchableNumber.chen_zhao_untouchable_lower_density`):** Unconditionally
  (zero hypotheses),
  $$\frac{6}{100} \le \underline{d}\bigl(\{m \in \mathbb{N} : m \text{ is untouchable}\}\bigr).$$

## Proof Overview

1. **Almost-all divisibility of $\sigma(n)$ (`sigmaDvdAlmostAll`):** For every $q \ge 1$,
   Mathlib's `LSeries_residueClass_lower_bound` implies $\sum_{p \equiv -1 \pmod q} 1/p = \infty$.
   Any $n$ with a prime $p \equiv -1 \pmod q$ dividing $n$ exactly satisfies $q \mid (p+1) \mid \sigma(n)$,
   and a CRT sieve bounds the exceptional set by $o(X)$.
2. **Modulus-$4620$ preimage classification:** For even targets $m < x$ in residue classes
   $r \pmod{4620}$, all non-rare preimages $n$ with $s(n) = m$ satisfy $4620 \mid \sigma(n)$ and
   hence $n \equiv -r \pmod{4620}$ with $n < x \cdot \rho / (1 - \rho)$, where
   $\rho = D / \sigma(D)$, $D = \gcd(n, L')$, and
   $L' = 2^8 3^4 5^3 7^2 11^2 13^2 \prod_{17 \le p \le 199} p$.
3. **CRT local-average certificate:** Moment averages factor into 46 local prime-power averages
   verified by pure kernel reduction (`decide +kernel`, no `native_decide`), certifying at least
   $0.06025 x - o(x)$ untouchable integers below $x$.
