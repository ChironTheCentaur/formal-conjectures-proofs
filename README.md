# Formal Conjectures Proofs (Lean 4)

Standalone Lean 4 (`v4.35.0`, Mathlib only) formal proofs of 139 `category research solved` theorems from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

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

### Batch 3 (16 theorems)

| Module | `formal-conjectures` File | Theorem(s) |
|---|---|---|
| `LeinsterGroupFC.lean` | `Wikipedia/LeinsterGroup.lean` | `abelian_is_leinster_iff_cyclic_perfect`, `exists_nonabelian_leinster_group`, `dihedral_is_leinster_iff_odd_perfect` |
| `GrahamPollakFC.lean` | `Wikipedia/AlonSaksSeymourConjecture.lean` | `alon_saks_seymour_conjecture.variants.graham_pollak` |
| `ButsonHadamardFC.lean` | `Wikipedia/ButsonHadamardMatrix.lean` | `butson_prime_divisibility` |
| `TotalColoringFC.lean` | `Wikipedia/TotalColoringConjecture.lean` | `total_coloring_conjecture.variants.complete_graph` |
| `BurningNumberFC.lean` | `Paper/BurningNumberConjecture.lean` | `burning_number_conjecture.variants.path` |
| `GyarfasPathFC.lean` | `Wikipedia/GyarfasSumnerConjecture.lean` | `gyarfas_sumner_conjecture.variants.path` |
| `FirstProof4FC.lean` | `Arxiv/2602.05192/FirstProof4.lean` | `four_2`, `four_3` |
| `HallRatioFC.lean` | `Paper/HallRatioConjecture.lean` | `hall_ratio_conjecture.variants.hallRatio_le_fractionalChromaticNumber` |
| `VizingClarkSuenFC.lean` | `Wikipedia/VizingConjecture.lean` | `vizing_conjecture.variants.clark_suen` |
| `GraphConjecture5_17FC.lean` | `WrittenOnTheWallII/GraphConjecture5.lean`, `17.lean` | `conjecture5`, `conjecture17` |
| `Erdos1186FC.lean` | `ErdosProblems/1186.lean` | `erdos_1186.variants.probabilistic`, `van_der_waerden` |


### Batch 4 (19 theorems)

| Module | `formal-conjectures` File | Theorem(s) |
|---|---|---|
| `PierceBirkhoffDimOneFC.lean` | `Wikipedia/PierceBirkhoff.lean` | `pierce_birkhoff_conjecture_dim_one` |
| `Erdos292FC.lean` | `ErdosProblems/292.lean` | `erdos_292.variants.mul`, `prime_pow`, `two_mul` |
| `Erdos1084FC.lean` | `ErdosProblems/1084.lean` | `erdos_1084.variants.easy_upper_d2` |
| `BergeFulkersonPetersenFC.lean` | `Wikipedia/BergeFulkersonConjecture.lean` | `berge_fulkerson_conjecture.variants.petersen` |
| `GerstenhaberFC.lean` | `Other/GerstenhaberThreeMatrices.lean` | `finrank_adjoin_pair_le` |
| `RamseyNumbersFC.lean` | `Wikipedia/RamseyNumbers.lean` | `ramsey_number_three_three`, `three_four`, `three_five`, `four_four` |
| `Erdos902FC.lean` | `ErdosProblems/902.lean` | `erdos_902.variants.f_two`, `erdos_lower`, `erdos_upper` |
| `Erdos669FC.lean` | `ErdosProblems/669.lean` | `erdos_669.variants.k_two`, `upper_bound`, `limit_le` |
| `ClaudesCyclesM2FC.lean` | `Paper/ClaudesCycles.lean` | `cube_hamiltonian_arc_decomposition_impossible_m2` |
| `KaplanskyDirectFinitenessFC.lean` | `Wikipedia/Kaplansky.lean` | `direct_finiteness_conjecture.variants.char_zero` |

### Batch 5 (14 theorems)

| Module | `formal-conjectures` File | Theorem(s) |
|---|---|---|
| `Erdos1098FC.lean` | `ErdosProblems/1098.lean` | `erdos_1098.variants.center_finiteIndex` |
| `Erdos1010FC.lean` | `ErdosProblems/1010.lean` | `erdos_1010.variants.rademacher` |
| `Erdos477FC.lean` | `ErdosProblems/477.lean` | `erdos_477.variants.S_sq`, `degree_two_dvd_condition_b_ne_zero` |
| `GraphConjecture18FC.lean` | `WrittenOnTheWallII/GraphConjecture18.lean` | `conjecture18` |
| `Erdos761FC.lean` | `ErdosProblems/761.lean` | `erdos_761.variants.parts_ii_imp_i` |
| `Erdos185FC.lean` | `ErdosProblems/185.lean` | `erdos_185.variants.moser` |
| `Erdos668FC.lean` | `ErdosProblems/668.lean` | `erdos_668.variants.four_points`, `erdos_668.parts.ii` |
| `Erdos1028FC.lean` | `ErdosProblems/1028.lean` | `erdos_1028.variants.lower_bound`, `upper_bound`, `erdos_spencer` |
| `Erdos1022FC.lean` | `ErdosProblems/1022.lean` | `erdos_1022.variants.lovasz` |
| `Erdos775FC.lean` | `ErdosProblems/775.lean` | `erdos_775.variants.moon_moser` |

### Batch 6 (6 theorems)

| Module | `formal-conjectures` File | Theorem(s) |
|---|---|---|
| `Erdos189FC.lean` | `ErdosProblems/189.lean` | `erdos_189.variants.square` |
| `Erdos120FC.lean` | `ErdosProblems/120.lean` | `erdos_120.variants.finite_set` |
| `Erdos651FC.lean` | `ErdosProblems/651.lean` | `nonempty_cardSet`, `erdos_651.variants.antitone` |
| `Erdos454FC.lean` | `ErdosProblems/454.lean` | `erdos_454.variants.two_le_limsup` |
| `LinearArboricityCubicFC.lean` | `Wikipedia/LinearArboricityConjecture.lean` | `linear_arboricity_conjecture.variants.cubic` |

### Batch 7 (12 theorems)

| Module | `formal-conjectures` File | Theorem(s) |
|---|---|---|
| `Erdos823FC.lean` | `ErdosProblems/823.lean` | `erdos_823.variants.totient` |
| `Erdos683FC.lean` | `ErdosProblems/683.lean` | `erdos_683.variant.sylvester_schur` |
| `Erdos743FC.lean` | `ErdosProblems/743.lean` | `erdos_743.variants.bollobas` |
| `Erdos798FC.lean` | `ErdosProblems/798.lean` | `erdos_798.variants.lower_bound` |
| `Erdos83FC.lean` | `ErdosProblems/83.lean` | `erdos_83.variants.extremal` |
| `Erdos556FC.lean` | `ErdosProblems/556.lean` | `erdos_556.variants.odd_lower_bound` |
| `Erdos882FC.lean` | `ErdosProblems/882.lean` | `erdos_882`, `erdos_882.variants.greedy` |
| `Erdos821FC.lean` | `ErdosProblems/821.lean` | `erdos_821.variants.pillai` |
| `Erdos742FC.lean` | `ErdosProblems/742.lean` | `Erdos742.variants.plesnik_bound` |
| `Erdos611FC.lean` | `ErdosProblems/611.lean` | `erdos_611.variants.bollobas_erdos`, `erdos_611.variants.bollobas_erdos_sharp` |

### Batch 8 (10 theorems)

| Module | `formal-conjectures` File | Theorem(s) |
|---|---|---|
| `Erdos133FC.lean` | `ErdosProblems/133.lean` | `erdos_133.variants.lower_bound` |
| `Erdos305FC.lean` | `ErdosProblems/305.lean` | `erdos_305.variants.prime_lower_bound` |
| `Erdos408FC.lean` | `ErdosProblems/408.lean` | `erdos_408.variants.pillai` |
| `Erdos792FC.lean` | `ErdosProblems/792.lean` | `erdos_792.variants.alon_kleitman` |
| `Erdos817FC.lean` | `ErdosProblems/817.lean` | `erdos_817.variants.bdd_power` |
| `Erdos878FC.lean` | `ErdosProblems/878.lean` | `erdos_878.parts.iii_all` |
| `Erdos1100FC.lean` | `ErdosProblems/1100.lean` | `erdos_1100.variants.eq_omega` |
| `Erdos384FC.lean` | `ErdosProblems/384.lean` | `erdos_384` |
| `Erdos285FC.lean` | `ErdosProblems/285.lean` | `erdos_285.variants.lb` |
| `Erdos97FC.lean` | `ErdosProblems/97.lean` | `erdos_97.variants.three_equidistant` |

### Batch 9 (14 theorems)

| Module | `formal-conjectures` File | Theorem(s) |
|---|---|---|
| `Erdos533FC.lean` | `ErdosProblems/533.lean` | `erdos_533.variants.delta_four_eq_zero` |
| `Erdos887FC.lean` | `ErdosProblems/887.lean` | `erdos_887.variants.rosenfeld_infinite` |
| `Erdos186FC.lean` | `ErdosProblems/186.lean` | `erdos_186.variants.bosznay` |
| `Erdos762FC.lean` | `ErdosProblems/762.lean` | `erdos_762.variants.bounded_clique_number` |
| `Erdos1189FC.lean` | `ErdosProblems/1189.lean` | `erdos_1189.variants.sun`, `erdos_1189.parts.iv` |
| `Erdos500FC.lean` | `ErdosProblems/500.lean` | `erdos_500.variants.lower_bound` |
| `Erdos205FC.lean` | `ErdosProblems/205.lean` | `erdos_205.parts.i`, `erdos_205.parts.ii`, `erdos_205.parts.iii` |
| `Erdos368FC.lean` | `ErdosProblems/368.lean` | `erdos_368.variants.subpower` |
| `Erdos560FC.lean` | `ErdosProblems/560.lean` | `erdos_560.variants.lower_bound`, `erdos_560.variants.upper_bound` |
| `Erdos297FC.lean` | `ErdosProblems/297.lean` | `erdos_297.variants.steinerberger` |

### Batch 10 (15 theorems)

| Module | `formal-conjectures` File | Theorem(s) |
|---|---|---|
| `Erdos1079FC.lean` | `ErdosProblems/1079.lean` | `erdos_1079` |
| `Green38FC.lean` | `GreensOpenProblems/38.lean` | `green_38.variants.best_upper` |
| `Green31FC.lean` | `GreensOpenProblems/31.lean` | `green_31.variants.upper_li69` |
| `Erdos588FC.lean` | `ErdosProblems/588.lean` | `erdos_588.variants.sylvester`, `erdos_588.variants.three_lower`, `erdos_588.variants.three_not_isLittleO` |
| `Erdos211FC.lean` | `ErdosProblems/211.lean` | `erdos_211.variants.sharpness` |
| `Erdos627FC.lean` | `ErdosProblems/627.lean` | `erdos_627.variants.lower`, `erdos_627.variants.upper`, `erdos_627.variants.theta`, `erdos_627.variants.limit_bounds` |
| `Erdos210FC.lean` | `ErdosProblems/210.lean` | `erdos_210.variants.even_upper_bound` |
| `Erdos739FC.lean` | `ErdosProblems/739.lean` | `erdos_739.variants.aleph_zero` |
| `UnitaryOrbitAmplificationFC.lean` | `Paper/UnitaryOrbitAmplification.lean` | `unitary_orbit_amplification.variants.selfAdjoint` |
| `Erdos794FC.lean` | `ErdosProblems/794.lean` | `erdos_794.variants.frankl_furedi` |

## Verification

```bash
lake exe cache get
lake build
```

`AxiomAudit.lean` imports every proof module and prints `#print axioms` for all 139 theorems.
