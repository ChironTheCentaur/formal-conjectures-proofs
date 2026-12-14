# Palomar Bundle: `HamiltonianCubeComplexityHallAndDifferenceSetsIII` (Metadata Revision IV)

Complete, unconditional, sorry-free Lean 4.35.0 formalization of six theorem declarations covering
five distinct problems from `google-deepmind/formal-conjectures` @ `81d5b5b`, using only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`:

1. `ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2` (Aubert–Schneider 1982) —
   implemented in `FormalConjecturesProofs/ClaudesCyclesM2V4FC.lean` as an independent
   targeted-import reimplementation replacing the earlier umbrella-`Mathlib` module
   `FormalConjecturesProofs/ClaudesCyclesM2FC.lean` on `main`.
2. `Mathoverflow75792.selfridge_lower_bound` & `Mathoverflow75792.complexity_three_pow` (Selfridge; Guy 1986; Altman–Zelinsky 2012, Section 1
   and Theorem 1.1)
3. `Hall.danilov` (Danilov 1982)
4. `WrittenOnTheWallII.GraphConjecture91.conjecture91` (DeLaViña WOWII Conjecture 91; refuted by
   Max Talwar 2026)
5. `Erdos1194.erdos_1194.variants.limsup_eq_top` (Erdős 1980, p. 100; Sidon density estimate in
   Halberstam–Roth 1966, Ch. II; Lev 2004)
