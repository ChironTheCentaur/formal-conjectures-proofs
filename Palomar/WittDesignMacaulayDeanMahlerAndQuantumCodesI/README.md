# Palomar Bundle: `WittDesignMacaulayDeanMahlerAndQuantumCodesI`

Complete, unconditional, sorry-free Lean 4.35.0 formalization of six theorem declarations covering
five problems from `google-deepmind/formal-conjectures` @ `81d5b5b`, using only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`:

1. **`SteinerSystems.steiner_system_5_8_24`** (Witt 1938): Existence of the large Witt design
   $S(5, 8, 24)$ constructed from the octads of the extended binary Golay code $\mathcal{G}_{24}$.
2. **`EisenbudGreenHarris.eisenbud_green_harris.variants.macaulay`** (Macaulay 1927): Every
   homogeneous ideal of $k[x_1, \dots, x_n]$ shares its Hilbert function with a lex ideal.
3. **`SeymourSecondNeighborhoodConjecture.seymour_second_neighborhood_conjecture.variants.tournament`**
   (Fisher 1996; Havet–Thomassé 2000): Dean's conjecture for tournaments via median orders.
4. **`OpenQuantumProblem14.tough_error_models.variants.upper_bound`** (Krüger–Werner 2005, OQP 14):
   Guaranteed code dimension upper bound $c(e, n) \le \lceil n / e \rceil$ for $1 \le e \le n^2$.
5. **`Bugeaud09.problem_10_9.variants.measure_zero`** (Mahler 1968): Mahler's $Z$-numbers have
   Lebesgue measure zero.
6. **`Bugeaud09.problem_10_9.variants.dimH_lt_one`** (Flatto–Lagarias–Pollington 1995): Mahler's
   $Z$-numbers have Hausdorff dimension strictly less than $1$ (in fact $0$ via countability).
