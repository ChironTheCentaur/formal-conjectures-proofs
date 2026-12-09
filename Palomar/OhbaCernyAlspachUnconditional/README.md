# Ohba's Conjecture, Shitov's Černý Bound, Alspach (n ≤ 11), Lonely Runner Prop 1.1, and Ringel–Kotzig Decompositions

This Palomar bundle collects 10 **unconditional** (zero custom hypotheses) Lean 4.35.0 / Mathlib theorems from `google-deepmind/formal-conjectures` @ `5df6107b116f`:

1. **`OhbaConjecture.ohba_conjecture`** (Noel–Reed–Wu 2015, verbatim upstream): every finite graph $G$ with $|V| \le 2\chi(G) + 1$ is $\chi(G)$-choosable.
2. **`CernyConjecture.shitov_upper_bound`** (Shitov 2019, verbatim upstream): every synchronizing $n$-state DFA has a synchronizing word of length $\le (\frac{7}{48} + \frac{2 \cdot 15625}{1597536}) n^3 + o(n^3)$ (with explicit error term $f(n) = 3n^2$).
3. **`AlspachConjecture.alspach_conjecture.variants.one`** & **`variants.three`** (verbatim upstream) plus **`alspach_conjecture_of_le_eleven`** & **`variants.long_cycles_of_le_eleven`**: all 3,573 admissible cycle-length multisets for odd $n \le 11$ ($n \in \{1, 3, 5, 7, 9, 11\}$), verified by a proved-sound bitmask checker using pure kernel `decide +kernel`. *(General all-$n$ Alspach and even $n$ are not claimed.)*
4. **`LonelyRunnerConjecture.Tao2017.deltaGap_ge_half`** (Tao 2017, Proposition 1.1): $\delta_n \ge \frac{1}{2n}$ for all $n > 0$.
5. **`Arxiv2001_02665.{kotzig_of_rainbow, kotzig_of_graceful, ringel_large_of_kotzig_large}`** (ASCII re-exports of `Arxiv.«2001.02665».*`): unconditional Kotzig rotation from rainbow or graceful labellings, and the implication from large-$n$ Kotzig to large-$n$ Ringel.
