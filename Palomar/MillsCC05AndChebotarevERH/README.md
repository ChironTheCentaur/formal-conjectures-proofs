# Caldwell–Cheng Mills' Constant Bound under RH and Effective Completely-Split Chebotarev under ERH

This Palomar bundle formalizes 5 zero-seam RH/ERH-conditional theorems in Lean 4.35.0:

1. **`Mills.lower_bound_of_RH`** (Caldwell–Cheng 2005, verbatim upstream `Wikipedia/Mills.lean`): assuming Mathlib's `RiemannHypothesis`, the minimal Mills constant $A$ satisfies $1.3063778838 < A < 1.3063778839$.
2. **`ChebotarevSplitERH.abs_splitTheta_sub_le`**, **`abs_splitPrimeCounting_sub_integral_le`**, **`abs_splitPrimeCounting_sub_primeCounting_div_le`**, and **`exists_splitsCompletely_le`**: effective counting and Lagarias–Odlyzko-type least-prime bounds for completely split primes ($e = f = 1$) in any Galois number field $K/\mathbb{Q}$ under `ERH.ExtendedRiemannHypothesis K` (plus `ERH ℚ` for the comparison against $\pi(x)/[K:\mathbb{Q}]$). *(Covers the completely-split class only, not arbitrary conjugacy classes.)*
