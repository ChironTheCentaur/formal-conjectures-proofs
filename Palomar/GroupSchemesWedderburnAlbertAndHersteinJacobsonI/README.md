# Palomar Bundle: `GroupSchemesWedderburnAlbertAndHersteinJacobsonI`

Complete, unconditional, sorry-free Lean 4.35.0 formalization of five theorem declarations
covering three classical problems in algebra and algebraic geometry from
`google-deepmind/formal-conjectures` @ `81d5b5b`, using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`:

1. **`FiniteLocallyFreeGroupSchemeExponent.killed_by_rank.variants.field`** (SGA 3, Exp. VIIA,
   Prop. 8.5): Every finite group scheme of rank `n` over an arbitrary field `k` is killed by `n`.
2. **`FiniteLocallyFreeGroupSchemeExponent.killed_by_rank.variants.reduced_base`** (SGA 3,
   Exp. VIIA, Cor. 8.5.2): Every finite locally free group scheme of rank `n` over a reduced
   commutative ring `R` is killed by `n`.
3. **`AlbertCyclicityProblem.degree_two_isCyclicDivisionAlgebra`** (Albert 1939): Every central
   division `K`-algebra of degree `2` (`dim_K D = 4`) is cyclic in all characteristics.
4. **`AlbertCyclicityProblem.wedderburn_albert_degree_three_cyclic`** (Wedderburn 1921;
   Albert 1939, Ch. XI): Every central division `K`-algebra of degree `3` (`dim_K D = 9`) is
   cyclic in all characteristics (including `char K = 2` and `char K = 3`).
5. **`Jacobson.jacobson_conjecture_of_right_noetherian`** (Herstein 1965): Right-Noetherian
   counterexample `[[Z_(2), Q], [0, Q]]` with `⨅ n, jacobson R ^ n ≠ 0`.
