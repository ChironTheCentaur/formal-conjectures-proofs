# Formal Conjectures Proofs (Lean 4)

Standalone Lean 4 (`v4.35.0`, Mathlib only) formal proofs of 33 `category research solved` theorems from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

Every proof reproduces the exact `FormalConjectures` namespace, auxiliary definitions, and theorem signature verbatim, builds with zero `sorry` / `admit` / `axiom` / `native_decide`, and depends strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Proved Theorems

### Batch 1 (17 theorems)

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

### Batch 2 (16 theorems)

| Module | `formal-conjectures` File | Theorem(s) |
|---|---|---|
| `Green100FC.lean` | `GreensOpenProblems/100.lean` | `green_100.variants.residuallyFinite_isSofic`, `sofic_isHyperlinear` |
| `TensorRankFC.lean` | `Arxiv/0805.3777/TensorRank.lean` | `isMaxRank_le_two_mul_isGenericRank` |
| `PompeiuProblemFC.lean` | `Wikipedia/PompeiuProblem.lean` | `ball_not_hasPompeiuProperty` |
| `Erdos507FC.lean` | `ErdosProblems/507.lean` | `erdos_507.variants.upper_trivial`, `lower_erdos` |
| `Erdos650FC.lean` | `ErdosProblems/650.lean` | `erdos_650.variants.erdos_suranyi` |
| `Erdos767FC.lean` | `ErdosProblems/767.lean` | `erdos_767.variants.czipszer`, `posa` |
| `Green87FC.lean` | `GreensOpenProblems/87.lean` | `green_87.variants.exists_tendsto` |
| `NoetherProblemFC.lean` | `Wikipedia/NoetherProblem.lean` | `noether_problem.variants.two`, `three` |
| `CasasAlveroFC.lean` | `Paper/CasasAlvero.lean` | `casas_alvero.prime_power`, `double_prime_power` |
| `Green24FC.lean` | `GreensOpenProblems/24.lean` | `variants.upper_HL`, `variants.lower_HL` |

## Verification

```bash
lake exe cache get
lake build
```

`AxiomAudit.lean` imports every proof module and prints `#print axioms` for all 33 theorems.
