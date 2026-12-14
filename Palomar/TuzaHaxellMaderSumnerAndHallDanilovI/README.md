# Palomar Bundle: `TuzaHaxellMaderSumnerAndHallDanilovI`

Complete, unconditional, sorry-free Lean 4.35.0 formalization of four theorem declarations
covering four classical problems from `google-deepmind/formal-conjectures` @ `81d5b5b`, using
only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`:

1. **`TuzaConjecture.tuza_conjecture.variants.haxell`** (Haxell 1999):
   `τ(G) ≤ (66 / 23) ν(G)` for every finite simple graph `G` (proving `265 τ(G) ≤ 759 ν(G)`).
2. **`Erdos915.erdos_915.variants.edge_disjoint`** (Mader 1973; Bollobás–Erdős 1962):
   Every graph on `1 + n(m - 1)` vertices and `1 + n C(m, 2)` edges has two distinct vertices
   joined by `m` edge-disjoint simple paths.
3. **`SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp`** (Sumner 1971):
   Sharpness of the `2n - 2` vertex threshold via the `n`-vertex out-star and regular circulant
   tournaments on `2n - 3` vertices.
4. **`Hall.danilov`** (Danilov 1982):
   Optimality of the exponent `1/2` in Hall's conjecture (`¬ HallConjectureExp (1/2 + δ)` for all
   `δ > 0`) via Pell solutions to `z^2 + 1 = 5 w^2`.
