# Green3FGY: ported proof of Franchi–Gowers–Yip Theorem 1.1 (for FC-P55, `Green3.green_3`)

Sources (all Apache-2.0; their notices are kept in each file):

| Files here | Source | Rev |
|---|---|---|
| Defs, Discrepancy, BalancedIntervals, EndpointBoost, PeriodicApproximation, ProductFreeReduction, SumsetDiscrepancy, MaximizingInterval, RangeReduction, TripleSumBound | google-deepmind/formal-papers-2026, `arxiv/2607.06073/Papers/arxiv_2607_06073/` | ef14dbec02b3 |
| SumFree (sections Magma, HomPullback, MulOneClass only) | google-deepmind/formal-papers, `PaperLib/Combinatorics/Additive/SumFree.lean` | 73c76b4ba558 |
| BrunnMinkowskiReal, TauCetiPointwise | TauCetiProject/TauCeti, `MeasureTheory/Measure/Lebesgue/BrunnMinkowski/Real.lean`, `Topology/Algebra/Group/Pointwise.lean` | d91980bdc255 |

Paper: L. Franchi, W. T. Gowers, F. Yip, *Product-free subsets of (0,1)*, arXiv:2607.06073 (CC BY 4.0).

Changes for Lean/Mathlib v4.35.0 (sources target v4.36.0): import paths renamed to
`FormalConjecturesProofs.Green3FGY.*`; the case tag of `Nat.strong_induction_on` is `h` (was `ind`) in
three places; SumFree reduced to the definitions and basic lemmas. No proof was otherwise changed.
SharpnessExamples.lean (not needed for Theorem 1.1) is not ported.
