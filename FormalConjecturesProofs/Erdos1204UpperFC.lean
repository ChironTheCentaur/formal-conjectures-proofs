module

public import Mathlib
public import FormalConjecturesProofs.Erdos1204CoveringFC
public import FormalConjecturesProofs.Erdos1204PNT.MediumPNT

/-!
# Erdős Problem 1204: `A_upper` and `B_upper`, unconditionally

`FormalConjecturesProofs.Erdos1204CoveringFC` proves the upstream `A_upper` and `B_upper` from one
named hypothesis, `PNTLowerHalf` (`π(x) ≥ (1 - δ) x / log x` for large `x`), because Mathlib
v4.35.0 has no prime number theorem. This module discharges that hypothesis and states both
upstream theorems with no hypothesis.

Statements copied verbatim from `google-deepmind/formal-conjectures` @ `e45e0484418a`
(unchanged since `5df6107b116f`), `FormalConjectures/ErdosProblems/1204.lean`
(category/AMS attributes dropped):

* `Erdos1204.erdos_1204.variants.A_upper`,
* `Erdos1204.erdos_1204.variants.B_upper`.

## Route

* `ψ(x) - x = O(x · exp(-c (log x)^{1/10}))`: the medium-strength prime number theorem
  `MediumPNT`, vendored under `FormalConjecturesProofs/Erdos1204PNT/` from the
  PrimeNumberTheoremAnd project (Apache-2.0; see the header of each file there for the upstream
  commit and the local changes). Only Mathlib is imported.
* `ψ - θ = O(√x)` (Mathlib `Chebyshev.isBigO_psi_sub_theta_sqrt`), so `θ(x) = x + o(x)`.
* `θ(x) ≤ π(x) log x` (Mathlib `Chebyshev.theta_le_pi_mul_log'`), so
  `π(x) ≥ (1 - δ/2) x / log x ≥ (1 - δ) x / log x` for large `x`: that is `PNTLowerHalf`.
-/

@[expose] public section

open Filter Asymptotics Real

namespace Erdos1204

namespace PNTFC

/-- `exp(-c (log x)^{1/10}) → 0`. -/
lemma tendsto_exp_neg_log_rpow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) atTop (nhds 0) := by
  have h : Tendsto (fun x : ℝ => c * Real.log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop).const_mul_atTop hc
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).congr fun x => ?_
  simp only [Function.comp, neg_mul]

/-- `ψ(x) - x = o(x)`. -/
lemma psi_sub_isLittleO : (fun x : ℝ => Chebyshev.psi x - x) =o[atTop] fun x => x := by
  obtain ⟨c, hc, h⟩ := MediumPNT
  have hO : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop]
      fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)) :=
    h.congr_left fun x => by simp
  refine hO.trans_isLittleO ?_
  have h1 : (fun x : ℝ => Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) =o[atTop]
      fun _ : ℝ => (1 : ℝ) := (isLittleO_one_iff ℝ).mpr (tendsto_exp_neg_log_rpow hc)
  have := (isBigO_refl (fun x : ℝ => x) atTop).mul_isLittleO h1
  simpa [mul_comm] using this

/-- `√x = o(x)`. -/
lemma sqrt_isLittleO : (fun x : ℝ => √x) =o[atTop] fun x => x := by
  refine isLittleO_iff.mpr fun η hη => ?_
  filter_upwards [eventually_ge_atTop (1 / η ^ 2), eventually_gt_atTop 0] with x hx hx0
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg x), Real.norm_of_nonneg hx0.le]
  have hs : 0 < √x := Real.sqrt_pos.mpr hx0
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have h1 : 1 ≤ η * √x := by
    have : 1 / η ≤ √x := by
      rw [Real.le_sqrt (by positivity) hx0.le]
      calc (1 / η) ^ 2 = 1 / η ^ 2 := by ring
        _ ≤ x := hx
    rw [div_le_iff₀ hη] at this
    linarith
  nlinarith

/-- `θ(x) - x = o(x)`. -/
lemma theta_sub_isLittleO : (fun x : ℝ => Chebyshev.theta x - x) =o[atTop] fun x => x := by
  have h2 : (fun x : ℝ => Chebyshev.psi x - Chebyshev.theta x) =o[atTop] fun x => x :=
    (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO sqrt_isLittleO).congr_left
      fun x => by simp
  exact (psi_sub_isLittleO.sub h2).congr_left fun x => by ring

end PNTFC

open PNTFC in
/-- **The lower half of the prime number theorem**, discharged: `PNTLowerHalf` holds. -/
theorem pntLowerHalf : PNTLowerHalf := by
  intro δ hδ
  have hθ := isLittleO_iff.mp theta_sub_isLittleO (show 0 < δ / 2 by positivity)
  filter_upwards [hθ, eventually_gt_atTop 1] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  rw [Real.norm_of_nonneg hx0.le] at hx
  have hlow : (1 - δ / 2) * x ≤ Chebyshev.theta x := by
    have := neg_abs_le (Chebyshev.theta x - x)
    rw [Real.norm_eq_abs] at hx
    nlinarith
  have hpi := Chebyshev.theta_le_pi_mul_log' x
  rw [div_le_iff₀ hlog]
  nlinarith

/--
It is known that $A(k)\leq (1+o(1))k\log k$, by taking the $k$ smallest primes $>k$.
-/
theorem erdos_1204.variants.A_upper :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (A k : ℝ) ≤ (1 + ε) * k * Real.log k :=
  erdos_1204.variants.A_upper_of_PNTLowerHalf pntLowerHalf

/--
Taking the first $k$ primes which are $>k$ implies $B(k)\leq (1/2+o(1))k\log k$.
-/
theorem erdos_1204.variants.B_upper :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, B k ≤ (1 / 2 + ε) * k * Real.log k :=
  erdos_1204.variants.B_upper_of_PNTLowerHalf pntLowerHalf

end Erdos1204
