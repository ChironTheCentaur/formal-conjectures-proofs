# Analytic Relative Class Number Formula, Forward Kummer's Criterion, and Infinitude of Irregular Primes

This Palomar bundle provides complete, **unconditional** (zero custom hypotheses), sorry-free Lean 4.35.0 / Mathlib proofs of three foundational theorems on cyclotomic fields:

1. **`RegularPrimes.infinitude_of_irregularprimes`** (Jensen 1915 + Kummer, verbatim upstream `FormalConjectures/Wikipedia/RegularPrimes.lean` @ `6fbb54f24ccc2e64dcfaffc28c58950e377110d2`): the set of irregular primes is infinite.
2. **`KummerHMinusFC.kummerCriterionMp`** (Kummer 1850, forward half): every regular prime $p$ divides no numerator of $B_k$ for even $k \in [2, p-3]$.
3. **`KummerHMinusFC.hMinusFormula`** (Kummer 1850; Washington Thm 4.17): for every odd prime $p$,
   $$\frac{h(\mathbb{Q}(\zeta_p))}{h(\mathbb{Q}(\zeta_p)^+)} = 2p \prod_{\chi \text{ odd}} \left\|\frac{B_{1,\chi}}{2}\right\|.$$
