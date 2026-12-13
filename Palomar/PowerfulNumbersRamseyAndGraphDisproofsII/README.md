# Powerful Numbers, Greatest Prime Factors, Ramsey Partitioning, and WOWII Graph Disproofs II

This Palomar bundle formalizes 10 unconditional solved theorems from
`google-deepmind/formal-conjectures` @ `81d5b5b` under Lean 4.35.0 / Mathlib using only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`.

## Compared Theorems

1. **`Erdos977.erdos_977.variants.schinzel`** (Schinzel 1962): $P(2^n - 1) > 2n$ for all $n > 12$.
2. **`Erdos940.erdos_940.variants.two`** (Baker–Brüdern 1994): Sums of at most two $2$-powerful
   numbers have natural density $0$.
3. **`Erdos983.erdos_983.parts.i`** (Pomerance 1979): $2\pi(\sqrt{n}) - f(\pi(n)+1, n)$ does not
   tend to $+\infty$.
4. **`Erdos1015.erdos_1015.variants.upper`**: $\exists C,\, \forall t \ge 1,\, \forall^\infty n,\, f(t, n) \le C \cdot 4^t$.
5. **`Erdos1015.erdos_1015.variants.linear`**: $f(t, n)$ is not uniformly $O(t)$.
6. **`Erdos1015.erdos_1015.variants.root`**: $f(t, n)^{1/t}$ does not converge to $1$.
7. **`Erdos1208.erdos_1208.upper_bound`**: $F_d(n) = O(n^{1/d})$ for every $d \ge 2$ (paired with #8).
8. **`Erdos1208.erdos_1208.upper_bound_plane`**: $F_2(n) = O(n^{1/2}/(\log n)^{1/4})$ via Landau's sum-of-two-squares bound.
9. **`WrittenOnTheWallII.GraphConjecture269.conjecture269`** (Zhu–Wang 2026): 170-vertex $C_4$-free
   counterexample to WOWII Conjecture 269.
10. **`WrittenOnTheWallII.GraphConjecture422c.conjecture422c`** (Zixuan He 2026): 162-vertex
   counterexample to WOWII Conjecture 422c.
