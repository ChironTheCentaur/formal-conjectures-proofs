# Deligne's Group Scheme Theorem, Zariski Cancellation (Dim 1), and Kourovka Finite Group Theorems

This Palomar bundle formalizes 4 unconditional algebra and group theory theorems from
`google-deepmind/formal-conjectures` @ `81d5b5b` under Lean 4.35.0 / Mathlib using only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`.

## Compared Theorems

1. **`FiniteLocallyFreeGroupSchemeExponent.killed_by_rank.variants.commutative`** (Deligne /
   Tate–Oort 1970): Every finite locally free commutative group scheme of rank $n$ over any
   commutative ring is killed by $n$.
2. **`Arxiv.«2208.14736».zariski_cancellation_problem.variants.dim_one`** (Abhyankar–Eakin–Heinzer
   1972): The polynomial ring $k[X]$ is cancellative over any field $k$ in arbitrary characteristic.
3. **`Kourovka.«19.25».kourovka_19_25`** (van Doorn–Judin–Monticone–Morrison 2026): Refutes
   Kourovka Problem 19.25 via $G = \operatorname{PSU}(3,3)$ and
   $H = C_6 \times S_4 \times (C_7 \rtimes C_6)$ (both of order $6048$ and totient sum $23984$).
4. **`Kourovka.«20.49».kourovka_20_49.variants.solvable`**: Every finite solvable group contains a
   $2$-generated subgroup of the same exponent.
