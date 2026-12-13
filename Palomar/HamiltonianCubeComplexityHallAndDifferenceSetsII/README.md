# Hamiltonian Cube Decomposition ($m = 2$), Integer Complexity, Hall's Conjecture, WOWII 91, and Erdős 1194

This Palomar bundle formalizes 5 unconditional solved theorems from
`google-deepmind/formal-conjectures` @ `81d5b5b` under Lean 4.35.0 / Mathlib using only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`.

## Compared Theorems

1. **`ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2`** (Aubert–Schneider 1982):
   The directed $2 \times 2 \times 2$ torus has no Hamiltonian arc decomposition.
2. **`Mathoverflow75792.complexity_three_pow`** (Selfridge): $\|3^n\| = 3n$ for all $n > 0$.
3. **`Hall.danilov`** (Danilov 1982): Hall's conjecture fails for every exponent $1/2 + \delta$
   ($\delta > 0$).
4. **`WrittenOnTheWallII.GraphConjecture91.conjecture91`** (Max Talwar 2026): 11-vertex
   counterexample (`JBza_CB?wF_`) to WOWII Conjecture 91.
5. **`Erdos1194.erdos_1194.variants.limsup_eq_top`**: $\limsup a_n / n = \infty$ for every
   perfect difference set over $\mathbb{Z}$.
