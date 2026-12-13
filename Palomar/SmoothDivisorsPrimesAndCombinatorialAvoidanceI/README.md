# Smooth Divisor Gaps (Tenenbaum), Turán Power Sums (Tijdeman), Rowland Primes, and Suffix-Prefix Avoidance

This Palomar bundle formalizes 6 unconditional number theory and combinatorics theorems from
`google-deepmind/formal-conjectures` @ `81d5b5b` under Lean 4.35.0 / Mathlib using only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`.

## Compared Theorems

1. **`Erdos1099.erdos_1099.variants.factorial`** (Tenenbaum 1987): $h_\alpha(n!) \ll_\alpha 1$ for
   all $\alpha > 1$.
2. **`Erdos1099.erdos_1099.variants.lcm`** (Tenenbaum 1987):
   $h_\alpha(\operatorname{lcm}(1,\dots,n)) \ll_\alpha 1$ for all $\alpha > 1$.
3. **`Erdos1099.erdos_1099.variants.ratio_sum`**:
   $\liminf (\sum d_{i+1}/d_i - \tau(n) - \log n) < \infty$.
4. **`Erdos974.erdos_974.variants.two_tuples`** (Tijdeman 1966): Two distinct $(n-1)$-tuples of
   vanishing power sums force a Turán configuration.
5. **`RowlandSequence.rowland_diff_eq_one_or_prime`** (Rowland 2008): Every step $d(n)$ ($n \ge 2$)
   of Rowland's GCD recurrence is $1$ or prime.
6. **`SuffixPrefixAvoidance.suffix_prefix_avoidance_bound`** (Zakharov 2026):
   $|A| \cdot |B| \le q^{2n} / (e n)$ for suffix-prefix avoiding word sets.
