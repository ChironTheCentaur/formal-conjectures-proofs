# Palomar Bundle: `ClementsLindstromAlonSaksSeymourSnakeAndSidorenkoI`

Complete, unconditional, sorry-free Lean 4.35.0 formalization of five theorem declarations
covering four problems from `google-deepmind/formal-conjectures` @ `81d5b5b`, using only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`:

1. **`EisenbudGreenHarris.eisenbud_green_harris.variants.clements_lindstrom`**
   (Clements–Lindström 1969): Every homogeneous ideal containing pure powers `(x_1^{d_1}, ..., x_c^{d_c})`
   shares its Hilbert function with `L + (x_1^{d_1}, ..., x_c^{d_c})` for a lex ideal `L`.
2. **`AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.huang_sudakov`**
   (Huang–Sudakov 2012): Explicit family of graphs with `bp(G) ≤ k` and `χ(G) ≥ c k^{6/5}`.
3. **`AlonSaksSeymourConjecture.alon_saks_seymour_conjecture`** (Huang–Sudakov 2012):
   Disproof of the Alon–Saks–Seymour conjecture `χ(G) ≤ bp(G) + 1`.
4. **`SnakeInBox.snake_upper_bound`** (Danzer–Klee 1967, Theorem B):
   For every `n ≥ 1`, the longest induced path in the `n`-cube `Q_n` has length at most `2^{n-1}`.
5. **`SidorenkoConjecture.tournament_anti_sidorenko_single_even_degree_tree`**
   (Fox–Himwich–Mani–Zhou 2024, Prop. 1.13): Every finite tree with exactly one even-degree
   vertex admits a tournament anti-Sidorenko orientation (`t_D(G) ≤ 2^{-|E(T)|}`).
