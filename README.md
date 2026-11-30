# Formal Conjectures Proofs (Lean 4)

Standalone Lean 4 (`v4.35.0`, Mathlib only) formal proofs of 17 `category research solved` theorems from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

Every proof reproduces the exact `FormalConjectures` namespace, auxiliary definitions, and theorem signature verbatim, builds with zero `sorry` / `admit` / `axiom` / `native_decide`, and depends strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Proved Theorems

| Module | `formal-conjectures` File | Theorem(s) |
|---|---|---|
| `FernandesRankFC.lean` | `Arxiv/2605.12342/Conjecture1.lean` | `conjecture_1.variants.rank_3_3`, `rank_4_3`, `rank_4_4` |
| `PetersenColoringFC.lean` | `Wikipedia/PetersenColoringConjecture.lean` | `petersen_coloring_conjecture.variants.normal_five_edge_coloring` |
| `Erdos264FC.lean` | `ErdosProblems/264.lean` | `erdos_264.variants.ko_tao_neg`, `erdos_264.parts.i` |
| `MicroscopicWeightingFC.lean` | `Arxiv/2607.05349/MicroscopicWeighting.lean` | `hasFiniteConcentration_of_hasMicroscopicWeighting`, `hasMicroscopicWeighting_iff_of_isUnit` |
| `SmithNumberFC.lean` | `Wikipedia/SmithNumber.lean` | `mcdaniel_infinitely_many_smith_numbers` |
| `MinimalPrimeFC.lean` | `Wikipedia/MinimalPrime.lean` | `base_ten_minimal_primes_eq`, `base_ten_minimal_primes_card` |
| `GraphConjecture24_25FC.lean` | `WrittenOnTheWallII/GraphConjecture24.lean`, `25.lean` | `conjecture24`, `conjecture25` |
| `GraphConjecture33FC.lean` | `WrittenOnTheWallII/GraphConjecture33.lean` | `conjecture33` |
| `GraphConjecture13_4FC.lean` | `WrittenOnTheWallII/GraphConjecture13.lean`, `4.lean` | `conjecture13`, `conjecture4` |
| `OeisA241898FC.lean` | `OEIS/241898.lean` | `conjecture_2` |

## Verification

```bash
lake exe cache get
lake build
```

`AxiomAudit.lean` imports every proof module and prints `#print axioms` for all 17 theorems.
