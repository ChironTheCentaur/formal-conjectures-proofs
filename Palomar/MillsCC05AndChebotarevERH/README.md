# Caldwell–Cheng Mills' Constant Bound under RH and Effective Completely-Split Chebotarev under ERH

This Palomar bundle formalizes 5 zero-seam RH/ERH-conditional theorems in Lean 4.35.0:

1. **`Mills.lower_bound_of_RH`** (Caldwell–Cheng 2005; statement verbatim from upstream `FormalConjectures/Wikipedia/Mills.lean`, proof supplied in `FormalConjecturesProofs.MillsCC05RH`): assuming Mathlib's `RiemannHypothesis`, the minimal Mills constant $A$ satisfies $1.3063778838 < A < 1.3063778839$.
2. **`ChebotarevSplitERH.abs_splitTheta_sub_le`**, **`abs_splitPrimeCounting_sub_integral_le`**, **`abs_splitPrimeCounting_sub_primeCounting_div_le`**, and **`exists_splitsCompletely_le`** (`FormalConjecturesProofs.ChebotarevSplitERH`): explicit, looser variants of Lagarias–Odlyzko (1977, Theorem 1.1 and Corollary 1.2) restricted to base field $\mathbb{Q}$, the completely-split (identity) conjugacy class ($e = f = 1$), and natural-number cutoffs $x \in \mathbb{N}$ with $x \ge 2$ in any Galois number field $K/\mathbb{Q}$ under `ERH.ExtendedRiemannHypothesis K` (plus `ERH.ExtendedRiemannHypothesis ℚ` in the comparison against $\pi(x)/[K:\mathbb{Q}]$).
