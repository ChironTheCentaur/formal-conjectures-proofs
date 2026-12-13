# Unitary Orbit Amplification, Quantum Error Correction (KLV), Independent Domination, and Giuga's 9-Prime Bound

This Palomar bundle formalizes 6 unconditional theorems from `google-deepmind/formal-conjectures` @
`81d5b5b` under Lean 4.35.0 / Mathlib using only standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero `native_decide`.

## Compared Theorems

1. **`UnitaryOrbitAmplification.unitary_orbit_amplification.variants.order_two`** (Marcoux–Zhang
   Theorem 5.3): Finite amplification preserves unitary orbit distance for normal $2 \times 2$
   complex matrices.
2. **`UnitaryOrbitAmplification.unitary_orbit_amplification.variants.strict_decrease`**
   (Marcoux–Zhang Theorem 5.1): Existence of complex matrices whose unitary orbit distance strictly
   decreases under finite amplification.
3. **`OpenQuantumProblem14.tough_error_models.variants.lower_bound_of_one_mem`**
   (Knill–Laflamme–Viola 2000, Theorem 4): Every $e$-dimensional error model containing $I$ admits
   a Knill–Laflamme quantum code of dimension $\ge n / (e^2(e^2 + 1))$.
4. **`Arxiv.«2107.00295».independentDominationEven`** (Cho–Kim–Kim–Oum 2023 JCTB):
   $(D + 2)^2 i(G) \le (D^2 + 4) n$ for isolate-free graphs of even max degree $D$.
5. **`Arxiv.«2107.00295».independentDominationOdd`** (Cho–Kim–Kim–Oum 2023 JCTB):
   $(D + 1)(D + 3) i(G) \le (D^2 + 3) n$ for isolate-free graphs of odd max degree $D$.
6. **`AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga`** (Giuga 1950): Every
   strong Giuga number has at least $9$ distinct prime factors.
