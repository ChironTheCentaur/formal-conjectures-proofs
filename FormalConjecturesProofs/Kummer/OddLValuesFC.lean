module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries

/-!
# Odd Dirichlet L-values at `0` and `1` (FC-P42, Kummer rung K3)

For a prime `p` and an odd Dirichlet character `χ` mod `p` (`χ (-1) = -1`), with the generalised
Bernoulli number `B₁χ = (1/p) ∑_{a=1}^{p-1} a χ(a)`:

* `KummerOddLValues.LFunction_zero_eq_neg_B1`: `L(0, χ) = -B₁χ`;
* `KummerOddLValues.norm_LFunction_one`: `‖L(1, χ)‖ = π ‖B₁χ‖ / √p`.

(No oddness hypothesis on `p` is needed: there is no odd character mod `2`.)

## Route (own)

1. **Hurwitz zeta at `0`** (`hurwitzZeta_zero_of_mem_Ioo`): `ζ(0, x) = 1/2 - x` for `0 < x < 1`.
   On `re s > 1`, `ζ(s, x) = ζ(s) + (1 - x) s ζ(s + 1) + R(s)` with
   `R(s) = ∑ₙ [(n+x)^{-s} - (n+1)^{-s} - (1-x) s (n+1)^{-s-1}]`, a sum of second-order Taylor
   remainders of `t ↦ t^{-s}` at `n + 1`; two mean-value steps bound its terms by
   `C (n + x)^{-7/4}` uniformly on a bounded box around `0`, so `R` is holomorphic there and
   `R(0) = 0`. The identity theorem on a convex open set avoiding `0` and `1` (with `0` on its
   boundary) carries the equation down to `0`, where `s ζ(s+1) → 1` (residue of `ζ`) and
   `ζ(0) = -1/2`.
2. `L(0, χ) = ∑_{j} χ(j) ζ(0, j/p)` (Mathlib's definition of `LFunction`), so
   `L(0,χ) = (1/2)∑χ - (1/p)∑ j χ(j) = -B₁χ` since `χ ≠ 1`.
3. **Value at `1`**: `χ⁻¹` is primitive (prime modulus, nontrivial), so Mathlib's functional
   equation `IsPrimitive.completedLFunction_one_sub` at `s = 1` reads
   `L(0, χ⁻¹) Γℝ(1) = p^{1/2} w(χ⁻¹) L(1, χ) Γℝ(2)`; `Γℝ(1) = 1`, `Γℝ(2) = 1/π`, and
   `‖w‖ = ‖τ(χ⁻¹)‖/√p = 1` from `τ(χ) τ(χ⁻¹) = p` (Mathlib `gaussSum_mul_gaussSum_eq_card`,
   `star_gaussSum_eq`). Finally `B₁(χ⁻¹) = conj B₁χ`.
-/

set_option autoImplicit false

@[expose] public section

open Complex Filter Topology Set HurwitzZeta

namespace KummerOddLValues

/-- The first generalised Bernoulli number `B₁χ = (1/p) ∑_{a=1}^{p-1} a χ(a)`. -/
noncomputable def B1 {p : ℕ} (χ : DirichletCharacter ℂ p) : ℂ :=
  (1 / (p : ℂ)) * ∑ a ∈ Finset.Ico 1 p, (a : ℂ) * χ (a : ZMod p)

/-- `ζ(0, x) = 1/2 - x` for `0 < x < 1`. -/
theorem hurwitzZeta_zero_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hurwitzZeta (x : UnitAddCircle) 0 = 1 / 2 - x := by
  sorry

/-- **K3 (i)**: `L(0, χ) = -B₁χ` for an odd character `χ` mod a prime `p`. -/
theorem LFunction_zero_eq_neg_B1 {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ.Odd) : χ.LFunction 0 = -B1 χ := by
  sorry

/-- **K3 (ii)**: `‖L(1, χ)‖ = π ‖B₁χ‖ / √p` for an odd character `χ` mod a prime `p`. -/
theorem norm_LFunction_one {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ.Odd) : ‖χ.LFunction 1‖ = Real.pi * ‖B1 χ‖ / Real.sqrt p := by
  sorry

end KummerOddLValues
