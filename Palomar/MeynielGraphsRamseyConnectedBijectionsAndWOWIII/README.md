# Meyniel's Cop Number (Scott–Sudakov), Erdős 639 Exact Threshold (Keevash–Sudakov), WOWII 23, and Connected Bijections

This Palomar bundle formalizes 4 unconditional graph theory and topology theorems from
`google-deepmind/formal-conjectures` @ `81d5b5b` under Lean 4.35.0 / Mathlib using only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`.

## Compared Theorems

1. **`MeynielConjecture.meyniel_conjecture.variants.scott_sudakov`** (Scott–Sudakov 2011):
   $c(G) \le n / 2^{(1 - o(1)) \sqrt{\log_2 n}}$ for connected $n$-vertex graphs.
2. **`Erdos639.erdos_639.variants.exact`** (Keevash–Sudakov 2004): Exact maximum number of edges
   of a $2$-colored $K_n$ avoiding monochromatic triangles for every $n \in \mathbb{N}$.
3. **`WrittenOnTheWallII.GraphConjecture23.conjecture23`**: Refutation of WOWII Conjecture 23 via
   a $19$-vertex connected counterexample.
4. **`Mathoverflow235893.mathoverflow_260589`** (Gro-Tsen): Existence of a connected bijection
   $f : \mathbb{R} \simeq \mathbb{R}^2$ whose inverse is not connected.
