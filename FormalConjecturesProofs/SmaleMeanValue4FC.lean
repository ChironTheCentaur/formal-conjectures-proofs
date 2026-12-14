/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Smale's Mean Value Theorem ($K = 4$)

Proves `MeanValueProblem.mean_value_problem_leq_4` (Smale 1981, *Bull. AMS* 4, 1–36):
for every complex polynomial $p$ of degree $d \ge 2$ and every $z \in \mathbb{C}$, there exists
a critical point $c$ of $p$ ($p'(c) = 0$) such that
$$\frac{\|p(z) - p(c)\|}{\|z - c\|} \le 4 \|p'(z)\|.$$

## Proof outline

1. **Normalization**: If $p'(z) = 0$, take $c = z$. Otherwise normalize to
   $q(w) = (p(w + z) - p(z)) / p'(z)$ with $q(0) = 0$, $q'(0) = 1$, $\deg q \ge 2$.
2. **Polynomial inverse branch**: Let $c_0$ be a critical point of $q$ minimizing
   $r = \|q(c_0)\|$. If $r = 0$, we are done. Otherwise $B(0, r)$ is disjoint from the critical
   values of $q$, so by `Polynomial.isCoveringMapOn_eval` and simply connectedness of $B(0, r)$,
   $q$ possesses a holomorphic injective inverse branch $g : B(0, r) \to \mathbb{C}$ with
   $g(0) = 0$, $g'(0) = 1$, omitting $c_0$. Rescaling gives a univalent map
   $f(\zeta) = g(r \zeta) / r$ on $\mathbb{D} = B(0, 1)$ with $f(0) = 0$, $f'(0) = 1$, omitting
   $w_0 = c_0 / r$.
3. **Gronwall's first-coefficient bound ($\|b_1\| \le 1$) without Jordan Curve Theorem**:
   For $F(w) = w + h(w^{-1})$ injective on $\{|w| > 1\}$ with $h$ holomorphic on $\mathbb{D}$
   and $h(0) = 0$, $b_1 = h'(0)$:
   - For large $R > \rho > 1$, the curve $\gamma_R(\theta) = F(R e^{i\theta})$ has strictly
     increasing argument, partitioning $\mathbb{C}$ into a star-shaped interior $U_R$,
     $\Gamma_R = F(\{|w|=R\})$, and connected exterior $E_R$. Connectedness + properness yield
     $E_R \subseteq F(\{|w| > R\})$, hence by injectivity $F(A(\rho, R)) \subseteq U_R$.
   - Change of variables and a 2-term Bessel inequality (using only `DiffContOnCl.circleAverage`)
     give $\operatorname{Area}(F(A(\rho, R))) \ge \pi(R^2 - \rho^2) + \pi \|b_1\|^2 (\rho^{-2} - R^{-2})$.
   - Parameterizing $U_R \setminus \{0\}$ via $(t, \theta) \mapsto t \gamma_R(\theta)$ and noting
     pointwise cancellation of the $O(1)$ cross-term in $\operatorname{Im}(\overline{\gamma_R}\gamma_R')$
     gives $\operatorname{Area}(U_R) \le \pi R^2 + \pi C_1 / R$.
   - Letting $R \to \infty$ and $\rho \to 1^+$ yields $\|b_1\| \le 1$.
4. **Bieberbach ($\|f''(0)\| \le 4$) and Koebe $1/4$ ($\|w_0\| \ge 1/4$)**:
   Taking a holomorphic square root of $\operatorname{dslope}(f, 0)$ via `BranchLogRoot` produces
   an odd univalent map $\psi$ and $F(w) = 1 / \psi(1/w)$ with $b_1 = -f''(0)/4$, hence
   $\|f''(0)\| \le 4$. Applying this to $f$ and $w_0 f / (w_0 - f)$ yields
   $2 / \|w_0\| \le 8$, i.e., $\|c_0\| / r \ge 1/4$, i.e., $\|q(c_0)\| / \|c_0\| \le 4$.
-/

@[expose] public section

namespace MeanValueProblem

section SmaleProof

open Complex Metric Set Filter Topology MeasureTheory Polynomial
open scoped Real ENNReal

/-! ### Part 0: Periodicity / integer-shift helpers -/

private lemma periodic_add_int_mul {α : Type*} {f : ℝ → α} {T : ℝ}
    (hf : ∀ x : ℝ, f (x + T) = f x) (x : ℝ) (k : ℤ) :
    f (x + (k : ℝ) * T) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [show x + ((n : ℝ) + 1) * T = (x + (n : ℝ) * T) + T by ring, hf]
    simpa only [Int.cast_natCast] using ih
  | pred n ih =>
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    have h := hf (x + (-(n : ℝ) - 1) * T)
    rw [show x + (-(n : ℝ) - 1) * T + T = x + (-(n : ℝ)) * T by ring] at h
    rw [← h]
    simpa only [Int.cast_neg, Int.cast_natCast] using ih

private lemma shift_add_int_mul {f : ℝ → ℝ} {T : ℝ}
    (hf : ∀ x : ℝ, f (x + T) = f x + T) (x : ℝ) (k : ℤ) :
    f (x + (k : ℝ) * T) = f x + (k : ℝ) * T := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [show x + ((n : ℝ) + 1) * T = (x + (n : ℝ) * T) + T by ring, hf]
    have ih' : f (x + (n : ℝ) * T) = f x + (n : ℝ) * T := by
      simpa only [Int.cast_natCast] using ih
    linarith
  | pred n ih =>
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    have h := hf (x + (-(n : ℝ) - 1) * T)
    rw [show x + (-(n : ℝ) - 1) * T + T = x + (-(n : ℝ)) * T by ring] at h
    have ih' : f (x + (-(n : ℝ)) * T) = f x + (-(n : ℝ)) * T := by
      simpa only [Int.cast_neg, Int.cast_natCast] using ih
    linarith

/-! ### Part 1: Real Jacobian determinants for complex maps and star-shaped parameterizations -/

/-- The real Jacobian determinant of multiplication by `c : ℂ` on `ℂ` is `‖c‖ ^ 2`. -/
private lemma det_complex_smulRight (c : ℂ) :
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  have h1 : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c : ℂ →ₗ[ℂ] ℂ) =
      c • LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp [mul_comm]
  have h2 : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det =
      ((c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ).det := by
    change ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ).det = _
    rw [h1]
  rw [h2, LinearMap.det_restrictScalars]
  simp [Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

/-- Star-shaped parameterization `(t, θ) ↦ (t * Re(γ θ), t * Im(γ θ))` in `ℝ × ℝ`. -/
private noncomputable def starMap (γ : ℝ → ℂ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (γ p.2).re, p.1 * (γ p.2).im)

/-- Fréchet derivative of `starMap γ` at `p = (t, θ)`. -/
private noncomputable def fderivStarMap (γ γ' : ℝ → ℂ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![(γ p.2).re, p.1 * (γ' p.2).re; (γ p.2).im, p.1 * (γ' p.2).im]).toContinuousLinearMap

private lemma hasFDerivAt_starMap {γ γ' : ℝ → ℂ} {p : ℝ × ℝ} (hγ : HasDerivAt γ (γ' p.2) p.2) :
    HasFDerivAt (starMap γ) (fderivStarMap γ γ' p) p := by
  have hre : HasDerivAt (fun θ => (γ θ).re) (γ' p.2).re p.2 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2 hγ
  have him : HasDerivAt (fun θ => (γ θ).im) (γ' p.2).im p.2 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 hγ
  unfold fderivStarMap starMap
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert
    HasFDerivAt.prodMk (𝕜 := ℝ)
      (hasFDerivAt_fst.mul (hre.comp_hasFDerivAt p hasFDerivAt_snd))
      (hasFDerivAt_fst.mul (him.comp_hasFDerivAt p hasFDerivAt_snd)) using 2 <;>
  · simp [smul_smul, add_comm]

private lemma det_fderivStarMap (γ γ' : ℝ → ℂ) (p : ℝ × ℝ) :
    (fderivStarMap γ γ' p).det = p.1 * (star (γ p.2) * γ' p.2).im := by
  unfold fderivStarMap
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of,
    Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-! ### Part 2: Circle averages and the 2-term Bessel lower bound on annuli -/

/-- Integral of `exp (2 * θ * I)` over `(-π, π)` is `0`. -/
private lemma integral_exp_two_mul_I :
    ∫ θ in (-π)..π, Complex.exp ((2 : ℂ) * (θ : ℂ) * I) = 0 := by
  have hderiv : ∀ θ ∈ Set.uIcc (-π) π,
      HasDerivAt (fun t : ℝ => Complex.exp ((2 : ℂ) * (t : ℂ) * I) / (2 * I))
        (Complex.exp ((2 : ℂ) * (θ : ℂ) * I)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => (2 : ℂ) * (t : ℂ) * I) (2 * I) θ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (2 : ℂ)).mul_const I
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((2 : ℂ) * (t : ℂ) * I))
        (Complex.exp ((2 : ℂ) * (θ : ℂ) * I) * (2 * I)) θ := h1.cexp
    have hne : (2 : ℂ) * I ≠ 0 := by simp
    simpa [mul_div_cancel_right₀ _ hne] using h2.div_const ((2 : ℂ) * I)
  have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((2 : ℂ) * (θ : ℂ) * I)) volume (-π) π :=
    (by fun_prop : Continuous fun θ : ℝ => Complex.exp ((2 : ℂ) * (θ : ℂ) * I)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : Complex.exp ((2 : ℂ) * (π : ℂ) * I) = 1 := by
    rw [show (2 : ℂ) * (π : ℂ) * I = 2 * π * I by ring, Complex.exp_two_pi_mul_I]
  have h2 : Complex.exp ((2 : ℂ) * ((-π : ℝ) : ℂ) * I) = 1 := by
    rw [Complex.ofReal_neg, show (2 : ℂ) * -(π : ℂ) * I = -(2 * π * I) by ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [h1, h2, sub_self]

/-- Integral of `exp (-2 * θ * I)` over `(-π, π)` is `0`. -/
private lemma integral_exp_neg_two_mul_I :
    ∫ θ in (-π)..π, Complex.exp (-(2 : ℂ) * (θ : ℂ) * I) = 0 := by
  have h := intervalIntegral.integral_comp_neg
    (f := fun θ : ℝ => Complex.exp ((2 : ℂ) * (θ : ℂ) * I)) (a := -π) (b := π)
  simp only [neg_neg] at h
  have heq : (fun θ : ℝ => Complex.exp ((2 : ℂ) * ((-θ : ℝ) : ℂ) * I)) =
      fun θ : ℝ => Complex.exp (-(2 : ℂ) * (θ : ℂ) * I) := by
    funext θ; congr 1; push_cast; ring
  rw [heq] at h
  exact h.trans integral_exp_two_mul_I

/-- For `f` holomorphic on `ball 0 1` and `0 < s < 1`,
`∫ θ in (-π)..π, f (s * exp (-θ * I)) = 2 * π * f 0`. -/
private lemma intervalIntegral_circle_neg_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ θ in (-π)..π, f ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) = (2 * π : ℂ) * f 0 := by
  have hsub : closedBall (0 : ℂ) |s| ⊆ ball 0 1 := by
    rw [abs_of_pos hs0]
    exact closedBall_subset_ball hs1
  have hdc : DiffContOnCl ℂ f (ball 0 |s|) := by
    have hdiff_cl : DifferentiableOn ℂ f (closedBall 0 |s|) := hf.mono hsub
    refine ⟨hdiff_cl.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball (0 : ℂ) (abs_ne_zero.mpr (ne_of_gt hs0))]
    exact hdiff_cl.continuousOn
  have havg : Real.circleAverage f 0 s = f 0 := hdc.circleAverage
  rw [Real.circleAverage_def] at havg
  have hper : Function.Periodic (fun θ : ℝ => f (circleMap 0 s θ)) (2 * π) := by
    intro θ
    simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
  have hint_per : ∫ θ in (-π)..π, f (circleMap 0 s θ) =
      ∫ θ in (0 : ℝ)..(2 * π), f (circleMap 0 s θ) := by
    have h1 := hper.intervalIntegral_add_eq (-π) 0
    have h2 : -π + 2 * π = π := by ring
    have h3 : (0 : ℝ) + 2 * π = 2 * π := by ring
    rw [h2, h3] at h1
    exact h1
  have hpos_int : ∫ θ in (-π)..π, f (circleMap 0 s θ) = (2 * π : ℂ) * f 0 := by
    rw [hint_per]
    have hne : (2 * π : ℝ) ≠ 0 := by positivity
    have hsmul := congrArg (fun z : ℂ => (2 * π : ℝ) • z) havg
    simp only [smul_smul, mul_inv_cancel₀ hne, one_smul] at hsmul
    simpa [Complex.real_smul] using hsmul
  have hflip := intervalIntegral.integral_comp_neg
    (f := fun θ : ℝ => f (circleMap 0 s θ)) (a := -π) (b := π)
  simp only [neg_neg] at hflip
  have heq : (fun θ : ℝ => f (circleMap 0 s (-θ))) =
      fun θ : ℝ => f ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) := by
    funext θ
    simp [circleMap]
  rw [heq] at hflip
  exact hflip.trans hpos_int

/-- 2-term Bessel lower bound on a circle of radius `r > 1` for `F(w) = w + h(w⁻¹)`:
`2 * π * (1 + ‖deriv h 0‖ ^ 2 * r⁻¹ ^ 4) ≤ ∫ θ in (-π)..π, ‖1 - (r * e^{iθ})⁻¹^2 * h'((r * e^{iθ})⁻¹)‖^2`. -/
private lemma bessel_circle_lower_bound {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {r : ℝ} (hr : 1 < r) :
    2 * π * (1 + ‖deriv h 0‖ ^ 2 * r⁻¹ ^ 4) ≤
      ∫ θ in (-π)..π,
        ‖(1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ ^ 2 *
          deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹‖ ^ 2 := by
  have hr0 : 0 < r := by linarith
  set s : ℝ := r⁻¹
  have hs0 : 0 < s := inv_pos.mpr hr0
  have hs1 : s < 1 := inv_lt_one_of_one_lt₀ hr
  set b₁ : ℂ := deriv h 0
  have hh' : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.deriv isOpen_ball
  let g : ℝ → ℂ := fun θ =>
    1 - ((r : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ ^ 2 *
      deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹
  let v : ℝ → ℂ := fun θ => 1 - b₁ * (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I)
  have hg_eq : ∀ θ : ℝ, g θ =
      1 - (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I) *
        deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) := by
    intro θ
    dsimp only [g]
    have hexp_inv : ((r : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ =
        (s : ℂ) * Complex.exp (-(θ : ℂ) * I) := by
      rw [mul_inv, ← Complex.exp_neg, ← Complex.ofReal_inv]
      simp [s]
    have hsq : ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) ^ 2 =
        (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I) := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 2
      push_cast; ring
    rw [hexp_inv, hsq]
  have hmaps : ∀ θ : ℝ, (s : ℂ) * Complex.exp (-(θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
    intro θ
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs0)]
    have hnorm_e : ‖Complex.exp (-(θ : ℂ) * I)‖ = 1 := by
      rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm_e, mul_one]
    exact hs1
  have hdh_cont : Continuous fun θ : ℝ => deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) :=
    hh'.continuousOn.comp_continuous (by fun_prop) hmaps
  have hg_cont : Continuous g := by
    have heq : g = fun θ : ℝ => 1 - (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I) *
        deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) := funext hg_eq
    rw [heq]
    fun_prop
  have hv_cont : Continuous v := by dsimp only [v]; fun_prop
  -- Two Cauchy circle integrals via `intervalIntegral_circle_neg_eq`.
  have hint_dh : ∫ θ in (-π)..π, deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) =
      (2 * π : ℂ) * b₁ :=
    intervalIntegral_circle_neg_eq hh' hs0 hs1
  have hint_z2dh : ∫ θ in (-π)..π,
      Complex.exp (-(2 : ℂ) * (θ : ℂ) * I) * deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) = 0 := by
    have hf2 : DifferentiableOn ℂ (fun z : ℂ => z ^ 2 * deriv h z) (ball 0 1) :=
      (differentiableOn_id.pow 2).mul hh'
    have h0 := intervalIntegral_circle_neg_eq hf2 hs0 hs1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero] at h0
    have hfac : (fun θ : ℝ =>
        ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) ^ 2 *
          deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I))) =
        fun θ : ℝ => (s : ℂ) ^ 2 *
          (Complex.exp (-(2 : ℂ) * (θ : ℂ) * I) *
            deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I))) := by
      funext θ
      rw [mul_pow, ← Complex.exp_nat_mul]
      have : (2 : ℕ) * (-(θ : ℂ) * I) = -(2 : ℂ) * (θ : ℂ) * I := by push_cast; ring
      rw [this]
      ring
    rw [hfac, intervalIntegral.integral_const_mul] at h0
    have hne : (s : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hs0))
    exact (mul_eq_zero.mp h0).resolve_left hne
  -- Compute `∫ g` and `∫ g * e^{2iθ}`.
  have hint_g : ∫ θ in (-π)..π, g θ = (2 * π : ℂ) := by
    have heq : g = fun θ : ℝ => (1 : ℂ) - (s : ℂ) ^ 2 *
        (Complex.exp (-(2 : ℂ) * (θ : ℂ) * I) *
          deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I))) := by
      funext θ; rw [hg_eq]; ring
    rw [heq]
    have hcont2 : Continuous fun θ : ℝ => (s : ℂ) ^ 2 *
        (Complex.exp (-(2 : ℂ) * (θ : ℂ) * I) *
          deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I))) := by fun_prop
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hint_z2dh, mul_zero, sub_zero,
      intervalIntegral.integral_const]
    simp only [Complex.real_smul, mul_one]
    push_cast
    ring
  have hint_ge : ∫ θ in (-π)..π, g θ * Complex.exp ((2 : ℂ) * (θ : ℂ) * I) =
      -((2 * π : ℂ) * b₁ * (s : ℂ) ^ 2) := by
    have heq : (fun θ : ℝ => g θ * Complex.exp ((2 : ℂ) * (θ : ℂ) * I)) =
        fun θ : ℝ => Complex.exp ((2 : ℂ) * (θ : ℂ) * I) -
          (s : ℂ) ^ 2 * deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) := by
      funext θ
      rw [hg_eq, sub_mul, one_mul]
      congr 1
      have hexp1 : Complex.exp (-(2 : ℂ) * (θ : ℂ) * I) *
          Complex.exp ((2 : ℂ) * (θ : ℂ) * I) = 1 := by
        rw [← Complex.exp_add]
        have : -(2 : ℂ) * (θ : ℂ) * I + (2 : ℂ) * (θ : ℂ) * I = 0 := by ring
        rw [this, Complex.exp_zero]
      calc (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I) *
              deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) *
              Complex.exp ((2 : ℂ) * (θ : ℂ) * I)
          = (s : ℂ) ^ 2 *
              (Complex.exp (-(2 : ℂ) * (θ : ℂ) * I) * Complex.exp ((2 : ℂ) * (θ : ℂ) * I)) *
              deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) := by ring
        _ = (s : ℂ) ^ 2 * deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) := by
              rw [hexp1, mul_one]
    rw [heq]
    have hc1 : Continuous fun θ : ℝ => Complex.exp ((2 : ℂ) * (θ : ℂ) * I) := by fun_prop
    have hc2 : Continuous fun θ : ℝ => (s : ℂ) ^ 2 *
        deriv h ((s : ℂ) * Complex.exp (-(θ : ℂ) * I)) := continuous_const.mul hdh_cont
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      integral_exp_two_mul_I, intervalIntegral.integral_const_mul, hint_dh]
    ring
  -- Compute `∫ g * star v`.
  have hstar_v : ∀ θ : ℝ, star (v θ) =
      1 - star b₁ * (s : ℂ) ^ 2 * Complex.exp ((2 : ℂ) * (θ : ℂ) * I) := by
    intro θ
    dsimp only [v]
    simp only [Complex.star_def, map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal,
      ← Complex.exp_conj, map_neg, map_ofNat, Complex.conj_I]
    congr 3
    ring
  have hint_gv : ∫ θ in (-π)..π, g θ * star (v θ) =
      (2 * π : ℂ) * (1 + ((‖b₁‖ ^ 2 * s ^ 4 : ℝ) : ℂ)) := by
    have heq : (fun θ : ℝ => g θ * star (v θ)) =
        fun θ : ℝ => g θ - (star b₁ * (s : ℂ) ^ 2) *
          (g θ * Complex.exp ((2 : ℂ) * (θ : ℂ) * I)) := by
      funext θ; rw [hstar_v]; ring
    have hc2 : Continuous fun θ : ℝ => (star b₁ * (s : ℂ) ^ 2) *
        (g θ * Complex.exp ((2 : ℂ) * (θ : ℂ) * I)) := by fun_prop
    rw [heq, intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hint_g, hint_ge]
    have hbb : star b₁ * b₁ = ((‖b₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    calc (2 * π : ℂ) - star b₁ * (s : ℂ) ^ 2 * -((2 * π : ℂ) * b₁ * (s : ℂ) ^ 2)
        = (2 * π : ℂ) * (1 + (star b₁ * b₁) * (s : ℂ) ^ 4) := by ring
      _ = (2 * π : ℂ) * (1 + ((‖b₁‖ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 4) := by rw [hbb]
      _ = (2 * π : ℂ) * (1 + (‖b₁‖ : ℂ) ^ 2 * (s : ℂ) ^ 4) := by push_cast; rfl
  -- Compute `∫ ‖v θ‖^2`.
  have hint_v2 : ∫ θ in (-π)..π, ‖v θ‖ ^ 2 = 2 * π * (1 + ‖b₁‖ ^ 2 * s ^ 4) := by
    have hv_norm : ∀ θ : ℝ, ‖v θ‖ ^ 2 =
        (1 + ‖b₁‖ ^ 2 * s ^ 4) -
          2 * (b₁ * (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I)).re := by
      intro θ
      set z : ℂ := b₁ * (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I)
      have hvz : v θ = 1 - z := rfl
      rw [hvz, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
      have hz2 : Complex.normSq z = ‖b₁‖ ^ 2 * s ^ 4 := by
        rw [Complex.normSq_eq_norm_sq]
        dsimp only [z]
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs0)]
        have he : ‖Complex.exp (-(2 : ℂ) * (θ : ℂ) * I)‖ = 1 := by
          rw [show -(2 : ℂ) * (θ : ℂ) * I = ((-2 * θ : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [he, mul_one]
        ring
      simp only [map_one, one_mul, Complex.conj_re, hz2]
    simp_rw [hv_norm]
    have hre_zero : ∫ θ in (-π)..π,
        (b₁ * (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I)).re = 0 := by
      have hcomm : ∫ θ in (-π)..π,
          Complex.reCLM (b₁ * (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I)) =
          Complex.reCLM (∫ θ in (-π)..π,
            b₁ * (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I)) :=
        ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
          ((by fun_prop : Continuous fun θ : ℝ =>
            b₁ * (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I)).intervalIntegrable _ _)
      change ∫ θ in (-π)..π,
          Complex.reCLM (b₁ * (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I)) = 0
      rw [hcomm, intervalIntegral.integral_const_mul, integral_exp_neg_two_mul_I, mul_zero,
        map_zero]
    have hc2 : Continuous fun θ : ℝ =>
        2 * (b₁ * (s : ℂ) ^ 2 * Complex.exp (-(2 : ℂ) * (θ : ℂ) * I)).re := by fun_prop
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hre_zero, mul_zero,
      sub_zero, intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- Bessel expansion: `0 ≤ ∫ ‖g - v‖^2 = ∫ ‖g‖^2 + ∫ ‖v‖^2 - 2 Re (∫ g * star v)`.
  have hnonneg : 0 ≤ ∫ θ in (-π)..π, ‖g θ - v θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => sq_nonneg _
  have hexp_pt : ∀ θ : ℝ, ‖g θ - v θ‖ ^ 2 =
      (‖g θ‖ ^ 2 + ‖v θ‖ ^ 2) - 2 * (g θ * star (v θ)).re := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub, Complex.star_def]
  have hre_gv : ∫ θ in (-π)..π, (g θ * star (v θ)).re = 2 * π * (1 + ‖b₁‖ ^ 2 * s ^ 4) := by
    have hcomm : ∫ θ in (-π)..π, Complex.reCLM (g θ * star (v θ)) =
        Complex.reCLM (∫ θ in (-π)..π, g θ * star (v θ)) :=
      ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
        ((hg_cont.mul (continuous_star.comp hv_cont)).intervalIntegrable _ _)
    change ∫ θ in (-π)..π, Complex.reCLM (g θ * star (v θ)) = _
    rw [hcomm, hint_gv]
    have hre_rhs : ((2 * π : ℂ) * (1 + ((‖b₁‖ ^ 2 * s ^ 4 : ℝ) : ℂ))).re =
        2 * π * (1 + ‖b₁‖ ^ 2 * s ^ 4) := by
      have : (2 * π : ℂ) * (1 + ((‖b₁‖ ^ 2 * s ^ 4 : ℝ) : ℂ)) =
          ((2 * π * (1 + ‖b₁‖ ^ 2 * s ^ 4) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    simpa [Complex.reCLM_apply] using hre_rhs
  have hcont_g2 : Continuous fun θ => ‖g θ‖ ^ 2 := by fun_prop
  have hcont_v2 : Continuous fun θ => ‖v θ‖ ^ 2 := by fun_prop
  have hcont_gv2 : Continuous fun θ => ‖g θ‖ ^ 2 + ‖v θ‖ ^ 2 := hcont_g2.add hcont_v2
  have hcont_re : Continuous fun θ => 2 * (g θ * star (v θ)).re :=
    continuous_const.mul (Complex.continuous_re.comp (hg_cont.mul (continuous_star.comp hv_cont)))
  simp_rw [hexp_pt] at hnonneg
  rw [intervalIntegral.integral_sub (hcont_gv2.intervalIntegrable _ _)
      (hcont_re.intervalIntegrable _ _),
    intervalIntegral.integral_add (hcont_g2.intervalIntegrable _ _) (hcont_v2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hint_v2, hre_gv] at hnonneg
  change 2 * π * (1 + ‖b₁‖ ^ 2 * s ^ 4) ≤ ∫ θ in (-π)..π, ‖g θ‖ ^ 2
  linarith

/-- Lower bound on `volume (F '' A(ρ, R))` for `F(w) = w + h(w⁻¹)` injective on `{w | 1 < ‖w‖}`. -/
private lemma volume_image_annulus_ge {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun w : ℂ => w + h w⁻¹) {w : ℂ | 1 < ‖w‖})
    {ρ R : ℝ} (hρ : 1 < ρ) (hρR : ρ < R) :
    ENNReal.ofReal (π * (R ^ 2 - ρ ^ 2) + π * ‖deriv h 0‖ ^ 2 * (ρ⁻¹ ^ 2 - R⁻¹ ^ 2)) ≤
      volume ((fun w : ℂ => w + h w⁻¹) '' {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < R}) := by
  let F : ℂ → ℂ := fun w => w + h w⁻¹
  let F' : ℂ → ℂ := fun w => 1 - w⁻¹ ^ 2 * deriv h w⁻¹
  let A : Set ℂ := {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < R}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub : A ⊆ {w : ℂ | 1 < ‖w‖} := fun w hw => lt_trans hρ hw.1
  have hF_deriv : ∀ w ∈ A, HasDerivAt F (F' w) w := by
    intro w hw
    have hw_gt1 : 1 < ‖w‖ := hA_sub hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hwinv_mem : w⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_one_of_one_lt₀ hw_gt1
    have hh_at : HasDerivAt h (deriv h w⁻¹) w⁻¹ :=
      (hh.differentiableAt (isOpen_ball.mem_nhds hwinv_mem)).hasDerivAt
    have hcomp : HasDerivAt (fun z => h z⁻¹) (deriv h w⁻¹ * (-(w ^ 2)⁻¹)) w :=
      hh_at.comp w (hasDerivAt_inv hw_ne)
    exact ((hasDerivAt_id w).fun_add hcomp).congr_deriv (by dsimp only [F']; rw [inv_pow]; ring)
  have hF_fderiv : ∀ w ∈ A, HasFDerivWithinAt F
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (F' w)).restrictScalars ℝ) A w := fun w hw =>
    ((hF_deriv w hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hmeas_step :
      ∫⁻ w in A, ENNReal.ofReal (‖F' w‖ ^ 2) ≤ volume (F '' A) := by
    have hjac := MeasureTheory.lintegral_abs_det_fderiv_le_addHaar_image volume hA_open.measurableSet
      hF_fderiv (hinj.mono hA_sub)
    refine le_trans (le_of_eq ?_) hjac
    refine setLIntegral_congr_fun hA_open.measurableSet fun w _ => ?_
    rw [det_complex_smulRight, abs_of_nonneg (sq_nonneg _)]
  refine le_trans ?_ hmeas_step
  -- Rewrite the LHS via `Complex.lintegral_comp_polarCoord_symm`.
  rw [← lintegral_indicator hA_open.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
  have hpolar_eq :
      ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • A.indicator (fun w => ENNReal.ofReal (‖F' w‖ ^ 2))
          (Complex.polarCoord.symm p) =
      ∫⁻ p in Ioo ρ R ×ˢ Ioo (-π) π,
        ENNReal.ofReal (p.1 * ‖F' ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))‖ ^ 2) := by
    have hsub_t : Ioo ρ R ×ˢ Ioo (-π) π ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-π) π :=
      Set.prod_mono (fun r hr => lt_trans (by linarith) hr.1) Subset.rfl
    rw [polarCoord_target, ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    congr 1
    funext ⟨r, θ⟩
    by_cases hmem : (r, θ) ∈ Ioo ρ R ×ˢ Ioo (-π) π
    · have hmem_t : (r, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π := hsub_t hmem
      have hr0 : 0 < r := hmem_t.1
      have hpc : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * I) := by
        simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
      have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
      have hmemA : Complex.polarCoord.symm (r, θ) ∈ A := by
        show ρ < ‖Complex.polarCoord.symm (r, θ)‖ ∧ ‖Complex.polarCoord.symm (r, θ)‖ < R
        rw [hnorm]; exact hmem.1
      rw [indicator_of_mem hmem_t, indicator_of_mem hmem, indicator_of_mem hmemA, hpc,
        smul_eq_mul, ENNReal.ofReal_mul (le_of_lt hr0)]
    · rw [indicator_of_notMem hmem]
      by_cases hmem_t : (r, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π
      · have hr0 : 0 < r := hmem_t.1
        have hnotA : Complex.polarCoord.symm (r, θ) ∉ A := by
          intro hA
          apply hmem
          have hA' : ρ < ‖Complex.polarCoord.symm (r, θ)‖ ∧ ‖Complex.polarCoord.symm (r, θ)‖ < R := hA
          rw [Complex.norm_polarCoord_symm, abs_of_pos hr0] at hA'
          exact ⟨hA', hmem_t.2⟩
        rw [indicator_of_mem hmem_t, indicator_of_notMem hnotA, smul_zero]
      · rw [indicator_of_notMem hmem_t]
  rw [hpolar_eq]
  -- Apply Tonelli (`setLIntegral_prod`) to integrate over `θ` first, then `r`.
  have hF'_cont_on : ContinuousOn (fun p : ℝ × ℝ =>
      p.1 * ‖F' ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))‖ ^ 2) (Ioo ρ R ×ˢ Ioo (-π) π) := by
    have hh' : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.deriv isOpen_ball
    have hmaps : MapsTo (fun p : ℝ × ℝ => ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))⁻¹)
        (Ioo ρ R ×ˢ Ioo (-π) π) (ball 0 1) := by
      rintro ⟨r, θ⟩ ⟨⟨hrρ, _⟩, _⟩
      have hr1 : 1 < r := lt_trans hρ hrρ
      rw [mem_ball_zero_iff, norm_inv, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact inv_lt_one_of_one_lt₀ hr1
    have hne : ∀ p ∈ Ioo ρ R ×ˢ Ioo (-π) π, (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I) ≠ 0 := by
      rintro ⟨r, θ⟩ ⟨⟨hrρ, _⟩, _⟩
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) (Complex.exp_ne_zero _)
    have hbase : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hinv : ContinuousOn (fun p : ℝ × ℝ =>
        ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))⁻¹) (Ioo ρ R ×ˢ Ioo (-π) π) :=
      hbase.continuousOn.inv₀ hne
    have hdh : ContinuousOn (fun p : ℝ × ℝ =>
        deriv h ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))⁻¹) (Ioo ρ R ×ˢ Ioo (-π) π) :=
      hh'.continuousOn.comp hinv hmaps
    have hF'c : ContinuousOn (fun p : ℝ × ℝ => F' ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)))
        (Ioo ρ R ×ˢ Ioo (-π) π) :=
      continuousOn_const.sub ((hinv.pow 2).mul hdh)
    exact continuousOn_fst.mul (hF'c.norm.pow 2)
  have hmeas_int : AEMeasurable
      (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * ‖F' ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))‖ ^ 2))
      ((volume.prod volume).restrict (Ioo ρ R ×ˢ Ioo (-π) π)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hF'_cont_on).aemeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hmeas_int]
  -- Pointwise lower bound in `r ∈ Ioo ρ R` using `bessel_circle_lower_bound`.
  have hinner : ∀ r ∈ Ioo ρ R,
      ENNReal.ofReal (r * (2 * π * (1 + ‖deriv h 0‖ ^ 2 * r⁻¹ ^ 4))) ≤
      ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal (r * ‖F' ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2) := by
    intro r ⟨hrρ, _⟩
    have hr1 : 1 < r := lt_trans hρ hrρ
    have hr0 : 0 < r := by linarith
    have hbess := bessel_circle_lower_bound hh hr1
    have hcont_θ : Continuous fun θ : ℝ => r * ‖F' ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2 := by
      have hh' : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.deriv isOpen_ball
      have hmaps : ∀ θ : ℝ, ((r : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ ∈ ball (0 : ℂ) 1 := by
        intro θ
        rw [mem_ball_zero_iff, norm_inv, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hr0), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact inv_lt_one_of_one_lt₀ hr1
      have hinv_c : Continuous fun θ : ℝ => ((r : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ :=
        ((continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.mul continuous_const)))).inv₀ fun θ =>
            mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)) (Complex.exp_ne_zero _))
      have hdh_c : Continuous fun θ : ℝ => deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ :=
        hh'.continuousOn.comp_continuous hinv_c hmaps
      have hF'_c : Continuous fun θ : ℝ => F' ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) :=
        continuous_const.sub ((hinv_c.pow 2).mul hdh_c)
      exact continuous_const.mul (hF'_c.norm.pow 2)
    have hint_eq :
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (r * ‖F' ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2) =
        ENNReal.ofReal (∫ θ in (-π)..π, r * ‖F' ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2) := by
      have hpi : -π ≤ π := by linarith [Real.pi_pos]
      rw [intervalIntegral.integral_of_le hpi, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
      · exact hcont_θ.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
      · exact ae_of_all _ fun θ => mul_nonneg (le_of_lt hr0) (sq_nonneg _)
    rw [hint_eq, intervalIntegral.integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbess (le_of_lt hr0))
  refine le_trans ?_ (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hinner))
  -- Evaluate the radial integral explicitly via FTC.
  have hcont_r : ContinuousOn (fun r : ℝ => r * (2 * π * (1 + ‖deriv h 0‖ ^ 2 * r⁻¹ ^ 4)))
      (Icc ρ R) := by
    refine continuousOn_id.mul (continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.mul
        ((continuousOn_id.inv₀ fun r hr => ne_of_gt (by show 0 < r; linarith [hr.1])).pow 4))))
  have hrad_eq :
      ∫⁻ r in Ioo ρ R, ENNReal.ofReal (r * (2 * π * (1 + ‖deriv h 0‖ ^ 2 * r⁻¹ ^ 4))) =
      ENNReal.ofReal (∫ r in ρ..R, r * (2 * π * (1 + ‖deriv h 0‖ ^ 2 * r⁻¹ ^ 4))) := by
    rw [intervalIntegral.integral_of_le (le_of_lt hρR), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · exact (hcont_r.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
        have hr0 : 0 < r := by linarith [hr.1]
        positivity
  rw [hrad_eq]
  have hftc : ∫ r in ρ..R, r * (2 * π * (1 + ‖deriv h 0‖ ^ 2 * r⁻¹ ^ 4)) =
      π * (R ^ 2 - ρ ^ 2) + π * ‖deriv h 0‖ ^ 2 * (ρ⁻¹ ^ 2 - R⁻¹ ^ 2) := by
    let G : ℝ → ℝ := fun r => π * r ^ 2 - π * ‖deriv h 0‖ ^ 2 * r⁻¹ ^ 2
    have hG_deriv : ∀ r ∈ Set.uIcc ρ R,
        HasDerivAt G (r * (2 * π * (1 + ‖deriv h 0‖ ^ 2 * r⁻¹ ^ 4))) r := by
      intro r hr
      rw [Set.uIcc_of_le (le_of_lt hρR)] at hr
      have hr0 : r ≠ 0 := by linarith [hr.1]
      have hd1 : HasDerivAt (fun x : ℝ => π * x ^ 2) (π * (2 * r ^ 1)) r :=
        (hasDerivAt_pow 2 r).const_mul π
      have hd2 : HasDerivAt (fun x : ℝ => π * ‖deriv h 0‖ ^ 2 * x⁻¹ ^ 2)
          (π * ‖deriv h 0‖ ^ 2 * (2 * r⁻¹ ^ 1 * (-(r ^ 2)⁻¹))) r :=
        ((hasDerivAt_pow 2 r⁻¹).comp r (hasDerivAt_inv hr0)).const_mul _
      convert hd1.sub hd2 using 1
      field_simp [hr0]
      ring
    have hint_r : IntervalIntegrable
        (fun r : ℝ => r * (2 * π * (1 + ‖deriv h 0‖ ^ 2 * r⁻¹ ^ 4))) volume ρ R :=
      (hcont_r.mono (by rw [Set.uIcc_of_le (le_of_lt hρR)])).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_r]
    dsimp only [G]
    ring
  rw [hftc]

/-! ### Part 3: Star-shaped domain `U_R`, inclusion `F '' A(ρ, R) ⊆ U_R`, and area upper bound -/

/-- Local Taylor bounds for a holomorphic function `h` on `ball 0 1` with `h 0 = 0`. -/
private lemma holomorphic_taylor_bounds {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh0 : h 0 = 0) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      ‖h z‖ ≤ M * ‖z‖ ∧
      ‖deriv h z‖ ≤ M ∧
      ‖h z - deriv h 0 * z‖ ≤ M * ‖z‖ ^ 2 ∧
      ‖deriv h z - deriv h 0‖ ≤ M * ‖z‖ := by
  have hh' : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.deriv isOpen_ball
  have hh'' : DifferentiableOn ℂ (deriv (deriv h)) (ball 0 1) := hh'.deriv isOpen_ball
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hcomp : IsCompact (closedBall (0 : ℂ) (1 / 2)) := isCompact_closedBall 0 (1 / 2)
  have hne : (closedBall (0 : ℂ) (1 / 2)).Nonempty := ⟨0, mem_closedBall_self (by norm_num)⟩
  obtain ⟨z₂, _, hz₂⟩ := hcomp.exists_isMaxOn hne ((hh''.mono hsub).continuousOn.norm)
  set M₂ : ℝ := max ‖deriv (deriv h) z₂‖ 1
  have hM₂_nn : 0 ≤ M₂ := le_trans zero_le_one (le_max_right _ _)
  have hdh2 : ∀ w ∈ closedBall (0 : ℂ) (1 / 2), ‖deriv (deriv h) w‖ ≤ M₂ := fun w hw =>
    le_trans (hz₂ hw) (le_max_left _ _)
  -- Mean value bound on `deriv h`: `‖deriv h z - deriv h 0‖ ≤ M₂ * ‖z‖`.
  have hbd_dh : ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ‖deriv h z - deriv h 0‖ ≤ M₂ * ‖z‖ := by
    intro z hz
    have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) := mem_closedBall_self (by norm_num)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (f := deriv h) (s := closedBall (0 : ℂ) (1 / 2))
      (fun w hw => hh'.differentiableAt (isOpen_ball.mem_nhds (hsub hw)))
      hdh2 (convex_closedBall 0 (1 / 2)) h0mem hz
    simpa using hmvt
  -- Mean value bound on `g w := h w - deriv h 0 * w` on `closedBall 0 ‖z‖`.
  have hbd_rem : ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ‖h z - deriv h 0 * z‖ ≤ M₂ * ‖z‖ ^ 2 := by
    intro z hz
    have hz_le : ‖z‖ ≤ 1 / 2 := by simpa using hz
    let g : ℂ → ℂ := fun w => h w - deriv h 0 * w
    have hg_sub : closedBall (0 : ℂ) ‖z‖ ⊆ closedBall (0 : ℂ) (1 / 2) :=
      closedBall_subset_closedBall hz_le
    have hg_diff : ∀ w ∈ closedBall (0 : ℂ) ‖z‖, DifferentiableAt ℂ g w := fun w hw =>
      (hh.differentiableAt (isOpen_ball.mem_nhds (hsub (hg_sub hw)))).sub
        (differentiableAt_id.const_mul _)
    have hg_deriv : ∀ w ∈ closedBall (0 : ℂ) ‖z‖, ‖deriv g w‖ ≤ M₂ * ‖z‖ := by
      intro w hw
      have hw_norm : ‖w‖ ≤ ‖z‖ := by simpa using hw
      have hd : HasDerivAt g (deriv h w - deriv h 0) w := by
        have h1 := (hh.differentiableAt (isOpen_ball.mem_nhds (hsub (hg_sub hw)))).hasDerivAt
        have h2 : HasDerivAt (fun u => deriv h 0 * u) (deriv h 0) w := by
          simpa using (hasDerivAt_id w).const_mul (deriv h 0)
        exact h1.sub h2
      rw [hd.deriv]
      exact le_trans (hbd_dh w (hg_sub hw)) (mul_le_mul_of_nonneg_left hw_norm hM₂_nn)
    have hz_mem : z ∈ closedBall (0 : ℂ) ‖z‖ := by simp
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (f := g) (s := closedBall (0 : ℂ) ‖z‖)
      hg_diff hg_deriv (convex_closedBall 0 ‖z‖) (mem_closedBall_self (norm_nonneg z)) hz_mem
    have hg0 : g 0 = 0 := by simp [g, hh0]
    rw [hg0, sub_zero, sub_zero] at hmvt
    simpa [sq, mul_assoc] using hmvt
  refine ⟨M₂ + ‖deriv h 0‖, by linarith [le_max_right ‖deriv (deriv h) z₂‖ 1, norm_nonneg (deriv h 0)], ?_⟩
  intro z hz
  have hz_le : ‖z‖ ≤ 1 / 2 := by simpa using hz
  have hz_sq_le : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith only [hz_le, norm_nonneg z]
  have h1 := hbd_dh z hz
  have h2 := hbd_rem z hz
  have hdh_le : ‖deriv h z‖ ≤ M₂ + ‖deriv h 0‖ := by
    have ht := norm_sub_le (deriv h z - deriv h 0) (-deriv h 0)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht
    nlinarith only [ht, h1, hz_le, hM₂_nn]
  have hh_le : ‖h z‖ ≤ (M₂ + ‖deriv h 0‖) * ‖z‖ := by
    have ht : ‖h z‖ ≤ ‖h z - deriv h 0 * z‖ + ‖deriv h 0 * z‖ := by
      simpa using norm_add_le (h z - deriv h 0 * z) (deriv h 0 * z)
    rw [norm_mul] at ht
    nlinarith only [ht, h2, hz_sq_le, hM₂_nn]
  refine ⟨hh_le, hdh_le, ?_, ?_⟩
  · nlinarith only [h2, norm_nonneg (deriv h 0), sq_nonneg ‖z‖]
  · nlinarith only [h1, norm_nonneg (deriv h 0), norm_nonneg z]

/-- For `h` holomorphic on `ball 0 1` with `h 0 = 0` and `F(w) = w + h(w⁻¹)` injective on
`{w | 1 < ‖w‖}`, for all sufficiently large `R > ρ > 1` we have
`volume (F '' A(ρ, R)) ≤ ENNReal.ofReal (π * R^2 + π * C / R)`. -/
private lemma volume_image_annulus_le {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh0 : h 0 = 0) (hinj : InjOn (fun w : ℂ => w + h w⁻¹) {w : ℂ | 1 < ‖w‖}) :
    ∃ R₀ C : ℝ, 2 ≤ R₀ ∧ 0 ≤ C ∧ ∀ ρ R : ℝ, 1 < ρ → R₀ ≤ R → ρ < R →
      volume ((fun w : ℂ => w + h w⁻¹) '' {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < R}) ≤
        ENNReal.ofReal (π * R ^ 2 + π * C / R) := by
  obtain ⟨M, hM1, hM⟩ := holomorphic_taylor_bounds hh hh0
  set b₁ : ℂ := deriv h 0
  set R₀ : ℝ := max 4 (16 * M + 1)
  have hR₀_ge4 : 4 ≤ R₀ := le_max_left _ _
  have hR₀_geM : 16 * M + 1 ≤ R₀ := le_max_right _ _
  set C₁ : ℝ := 4 * M + 4 * M * ‖b₁‖ + 4 * M ^ 2 + ‖b₁‖ ^ 2
  have hC₁_nn : 0 ≤ C₁ := by positivity
  refine ⟨R₀, C₁, by linarith, hC₁_nn, ?_⟩
  intro ρ R hρ hRR₀ hρR
  have hR4 : 4 ≤ R := le_trans hR₀_ge4 hRR₀
  have hR0 : 0 < R := by linarith
  have hRM : 16 * M + 1 ≤ R := le_trans hR₀_geM hRR₀
  let F : ℂ → ℂ := fun w => w + h w⁻¹
  let F' : ℂ → ℂ := fun w => 1 - w⁻¹ ^ 2 * deriv h w⁻¹
  have hF_deriv : ∀ w : ℂ, 2 ≤ ‖w‖ → HasDerivAt F (F' w) w := by
    intro w hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hwinv : w⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have hh_at := (hh.differentiableAt (isOpen_ball.mem_nhds hwinv)).hasDerivAt
    have hcomp : HasDerivAt (fun z => h z⁻¹) (deriv h w⁻¹ * (-(w ^ 2)⁻¹)) w :=
      hh_at.comp w (hasDerivAt_inv hw_ne)
    exact ((hasDerivAt_id w).fun_add hcomp).congr_deriv (by dsimp only [F']; rw [inv_pow]; ring)
  have hF_inv_mem : ∀ w : ℂ, R ≤ ‖w‖ → w⁻¹ ∈ closedBall (0 : ℂ) (1 / 2) := by
    intro w hw
    rw [mem_closedBall_zero_iff, norm_inv]
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  -- Derivative `F' w` is close to `1` for `‖w‖ ≥ R`.
  have hF'_ne : ∀ w : ℂ, R ≤ ‖w‖ → F' w ≠ 0 := by
    intro w hw
    have hbd := (hM w⁻¹ (hF_inv_mem w hw)).2.1
    have hnorm : ‖w⁻¹ ^ 2 * deriv h w⁻¹‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_pow, norm_inv]
      have h1 : ‖w‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR0 hw
      have h2 : ‖w‖⁻¹ ^ 2 ≤ R⁻¹ ^ 2 := by
        nlinarith only [h1, inv_nonneg.mpr (norm_nonneg w), inv_nonneg.mpr (le_of_lt hR0)]
      have h3 : R⁻¹ ^ 2 * M ≤ 1 / 4 := by
        rw [inv_pow, inv_mul_le_iff₀ (pow_pos hR0 2)]
        nlinarith only [hM1, hR4, hRM]
      exact le_trans (mul_le_mul h2 hbd (norm_nonneg _) (sq_nonneg _)) h3
    intro hzero
    have heq : w⁻¹ ^ 2 * deriv h w⁻¹ = 1 := by
      dsimp only [F'] at hzero
      exact (sub_eq_zero.mp hzero).symm
    rw [heq, norm_one] at hnorm
    linarith
  -- Boundary curve `γ θ = F (R * exp (θ * I))` and its derivative `γ' θ`.
  let γ : ℝ → ℂ := fun θ => F ((R : ℂ) * Complex.exp ((θ : ℂ) * I))
  let γ' : ℝ → ℂ := fun θ => F' ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
    ((R : ℂ) * Complex.exp ((θ : ℂ) * I) * I)
  have hγ_norm_in : ∀ θ : ℝ, ‖(R : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = R := by
    intro θ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR0),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (γ' θ) θ := by
    intro θ
    have he : HasDerivAt (fun t : ℝ => (R : ℂ) * Complex.exp ((t : ℂ) * I))
        ((R : ℂ) * Complex.exp ((θ : ℂ) * I) * I) θ := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
      simpa [mul_assoc] using (h1.cexp).const_mul (R : ℂ)
    have hw : 2 ≤ ‖(R : ℂ) * Complex.exp ((θ : ℂ) * I)‖ := by rw [hγ_norm_in]; linarith
    exact (hF_deriv _ hw).comp θ he
  have hγ_per : ∀ θ : ℝ, γ (θ + 2 * π) = γ θ := by
    intro θ
    dsimp only [γ]
    congr 1
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- Smooth strictly increasing argument `α θ` for `γ θ`.
  let η : ℝ → ℂ := fun θ =>
    h ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ / ((R : ℂ) * Complex.exp ((θ : ℂ) * I))
  have hη_bound : ∀ θ : ℝ, ‖η θ‖ ≤ 1 / 4 := by
    intro θ
    dsimp only [η]
    have hwinv := hF_inv_mem ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) (by rw [hγ_norm_in])
    have h1 := (hM _ hwinv).1
    rw [norm_inv, hγ_norm_in] at h1
    rw [norm_div, hγ_norm_in, div_le_iff₀ hR0]
    have : M * R⁻¹ ≤ R / 4 := by
      rw [mul_inv_le_iff₀ hR0]
      nlinarith only [hM1, hR4, hRM]
    linarith
  have hη_slit : ∀ θ : ℝ, 1 + η θ ∈ Complex.slitPlane := by
    intro θ
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : |(η θ).re| ≤ 1 / 4 := le_trans (Complex.abs_re_le_norm _) (hη_bound θ)
    have hlo : -(1 / 4 : ℝ) ≤ (η θ).re := (abs_le.mp hre).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hη_deriv : ∀ θ : ℝ,
      HasDerivAt η (-I * η θ - I * ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ ^ 2 *
        deriv h ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹) θ := by
    intro θ
    set w : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp ((t : ℂ) * I)
    have hw_ne : w θ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hR0)) (Complex.exp_ne_zero _)
    have hw_d : HasDerivAt w (w θ * I) θ := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
      simpa [w, mul_assoc] using (h1.cexp).const_mul (R : ℂ)
    have hwinv_mem : (w θ)⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv, hγ_norm_in]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have hh_d : HasDerivAt (fun t => h (w t)⁻¹)
        (deriv h (w θ)⁻¹ * (-(w θ ^ 2)⁻¹ * (w θ * I))) θ := by
      have hinv_d : HasDerivAt (fun t => (w t)⁻¹) (-(w θ ^ 2)⁻¹ * (w θ * I)) θ :=
        (hasDerivAt_inv hw_ne).comp θ hw_d
      exact (hh.differentiableAt (isOpen_ball.mem_nhds hwinv_mem)).hasDerivAt.comp θ hinv_d
    have hdiv := hh_d.div hw_d hw_ne
    convert hdiv using 1
    dsimp only [η, w]
    field_simp [hw_ne]
    ring
  have hη'_bound : ∀ θ : ℝ,
      ‖-I * η θ - I * ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ ^ 2 *
        deriv h ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹‖ ≤ 1 / 2 := by
    intro θ
    have hwinv := hF_inv_mem ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) (by rw [hγ_norm_in])
    have hdh := (hM _ hwinv).2.1
    have ht1 : ‖-I * η θ‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact hη_bound θ
    have ht2 : ‖I * ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ ^ 2 *
        deriv h ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow, norm_inv, hγ_norm_in]
      have h1 : R⁻¹ ^ 2 * M ≤ 1 / 4 := by
        rw [inv_pow, inv_mul_le_iff₀ (pow_pos hR0 2)]
        nlinarith only [hM1, hR4, hRM]
      exact le_trans (mul_le_mul_of_nonneg_left hdh (sq_nonneg _)) h1
    calc ‖-I * η θ - I * ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ ^ 2 *
            deriv h ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹‖
        ≤ ‖-I * η θ‖ + ‖I * ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ ^ 2 *
            deriv h ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹‖ := norm_sub_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add ht1 ht2
      _ = 1 / 2 := by norm_num
  let α : ℝ → ℝ := fun θ => θ + (Complex.log (1 + η θ)).im
  have hα_deriv_pos : ∀ θ : ℝ, ∃ d : ℝ, HasDerivAt α d θ ∧ 0 < d := by
    intro θ
    set η' := -I * η θ - I * ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ ^ 2 *
      deriv h ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹
    have h1η : HasDerivAt (fun t => 1 + η t) η' θ := (hη_deriv θ).const_add 1
    have hlog : HasDerivAt (fun t => Complex.log (1 + η t)) (η' / (1 + η θ)) θ := by
      have h := ((Complex.hasDerivAt_log (hη_slit θ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        θ h1η
      exact h.congr_deriv (by simp [div_eq_mul_inv, mul_comm])
    have him : HasDerivAt (fun t => (Complex.log (1 + η t)).im) (η' / (1 + η θ)).im θ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hlog
    refine ⟨1 + (η' / (1 + η θ)).im, (hasDerivAt_id θ).add him, ?_⟩
    have h1η_norm : 3 / 4 ≤ ‖1 + η θ‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 + η θ‖ + ‖η θ‖ := by
        simpa [add_sub_cancel_right] using norm_add_le (1 + η θ) (-η θ)
      rw [norm_one] at htri
      linarith [hη_bound θ]
    have hdiv_norm : ‖η' / (1 + η θ)‖ ≤ 2 / 3 := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      linarith [hη'_bound θ]
    have him_bd : |(η' / (1 + η θ)).im| ≤ 2 / 3 :=
      le_trans (Complex.abs_im_le_norm _) hdiv_norm
    linarith [(abs_le.mp him_bd).1]
  have hα_strictMono : StrictMono α := by
    refine strictMono_of_deriv_pos ?_
    intro θ
    obtain ⟨d, hd, hpos⟩ := hα_deriv_pos θ
    rwa [hd.deriv]
  have hα_cont : Continuous α :=
    continuous_iff_continuousAt.mpr fun θ => (hα_deriv_pos θ).choose_spec.1.continuousAt
  have hα_per : ∀ θ : ℝ, α (θ + 2 * π) = α θ + 2 * π := by
    intro θ
    have hη_per : η (θ + 2 * π) = η θ := by
      dsimp only [η]
      have : (R : ℂ) * Complex.exp (((θ + 2 * π : ℝ) : ℂ) * I) =
          (R : ℂ) * Complex.exp ((θ : ℂ) * I) := by
        push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [this]
    dsimp only [α]
    rw [hη_per]
    ring
  have hα_surj : Function.Surjective α := by
    intro y
    obtain ⟨k, hk⟩ := exists_int_gt (|y - α 0| / (2 * π))
    have h2pi : 0 < 2 * π := by positivity
    have hlo : α (0 + ((-k : ℤ) : ℝ) * (2 * π)) ≤ y := by
      rw [shift_add_int_mul hα_per 0 (-k)]
      push_cast
      have : |y - α 0| < k * (2 * π) := (div_lt_iff₀ h2pi).mp hk
      linarith [(abs_lt.mp this).1]
    have hhi : y ≤ α (0 + (k : ℝ) * (2 * π)) := by
      rw [shift_add_int_mul hα_per 0 k]
      have : |y - α 0| < k * (2 * π) := (div_lt_iff₀ h2pi).mp hk
      linarith [(abs_lt.mp this).2]
    have hk_le : 0 + ((-k : ℤ) : ℝ) * (2 * π) ≤ 0 + (k : ℝ) * (2 * π) := by
      have : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (abs_nonneg _) (le_of_lt h2pi)) hk
      push_cast; nlinarith only [this, h2pi]
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hk_le hα_cont.continuousOn ⟨hlo, hhi⟩
    exact ⟨θ, hθ⟩
  -- Polar decomposition of `γ θ` in terms of `α θ`.
  have hγ_polar : ∀ θ : ℝ,
      γ θ = ((R * Real.exp (Complex.log (1 + η θ)).re : ℝ) : ℂ) * Complex.exp ((α θ : ℂ) * I) := by
    intro θ
    have h1η_ne : 1 + η θ ≠ 0 := Complex.slitPlane_ne_zero (hη_slit θ)
    have hγ_fac : γ θ = (R : ℂ) * Complex.exp ((θ : ℂ) * I) * (1 + η θ) := by
      set w : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * I)
      have hwne : w ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hR0)) (Complex.exp_ne_zero _)
      change w + h w⁻¹ = w * (1 + h w⁻¹ / w)
      rw [mul_add, mul_one, mul_div_cancel₀ _ hwne]
    have hexp_split : 1 + η θ =
        ((Real.exp (Complex.log (1 + η θ)).re : ℝ) : ℂ) *
          Complex.exp (((Complex.log (1 + η θ)).im : ℂ) * I) := by
      calc 1 + η θ = Complex.exp (Complex.log (1 + η θ)) := (Complex.exp_log h1η_ne).symm
        _ = Complex.exp (((Complex.log (1 + η θ)).re : ℂ) +
              ((Complex.log (1 + η θ)).im : ℂ) * I) := by rw [Complex.re_add_im]
        _ = ((Real.exp (Complex.log (1 + η θ)).re : ℝ) : ℂ) *
              Complex.exp (((Complex.log (1 + η θ)).im : ℂ) * I) := by
            rw [Complex.exp_add, Complex.ofReal_exp]
    conv_lhs => rw [hγ_fac, hexp_split]
    rw [Complex.ofReal_mul]
    dsimp only [α]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  have hγ_norm_eq : ∀ θ : ℝ, ‖γ θ‖ = R * Real.exp (Complex.log (1 + η θ)).re := by
    intro θ
    rw [hγ_polar θ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (le_of_lt hR0) (Real.exp_nonneg _)),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hγ_norm_pos : ∀ θ : ℝ, 0 < ‖γ θ‖ := by
    intro θ
    rw [hγ_norm_eq θ]
    exact mul_pos hR0 (Real.exp_pos _)
  -- Every `z ≠ 0` has a representation `z = t • γ θ` with unique `t > 0`.
  have hrep_exists : ∀ z : ℂ, z ≠ 0 → ∃ t : ℝ, 0 < t ∧ ∃ θ : ℝ, z = t • γ θ := by
    intro z hz
    obtain ⟨θ, hθ⟩ := hα_surj (Complex.arg z)
    set c : ℝ := ‖γ θ‖
    have hc_pos : 0 < c := hγ_norm_pos θ
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
    have hγ_c : γ θ = (c : ℂ) * Complex.exp ((α θ : ℂ) * I) := by
      rw [hγ_polar θ, ← hγ_norm_eq θ]
    refine ⟨‖z‖ / c, div_pos (norm_pos_iff.mpr hz) hc_pos, θ, ?_⟩
    calc z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * I) :=
          (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = ((‖z‖ / c : ℝ) : ℂ) * ((c : ℂ) * Complex.exp ((α θ : ℂ) * I)) := by
          rw [hθ]; push_cast; field_simp [hc_ne]
      _ = (‖z‖ / c) • γ θ := by
          rw [Complex.real_smul, hγ_c]
  have hrep_unique : ∀ {t₁ t₂ : ℝ} {θ₁ θ₂ : ℝ}, 0 < t₁ → 0 < t₂ →
      t₁ • γ θ₁ = t₂ • γ θ₂ → t₁ = t₂ := by
    intro t₁ t₂ θ₁ θ₂ ht₁ ht₂ heq
    have hnorm := congrArg norm heq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt ht₁),
      Real.norm_of_nonneg (le_of_lt ht₂)] at hnorm
    have hdir : Complex.exp ((α θ₁ : ℂ) * I) = Complex.exp ((α θ₂ : ℂ) * I) := by
      have heq' := heq
      rw [Complex.real_smul, Complex.real_smul, hγ_polar θ₁, hγ_polar θ₂,
        ← hγ_norm_eq θ₁, ← hγ_norm_eq θ₂] at heq'
      have hpos : ((t₁ * ‖γ θ₁‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos ht₁ (hγ_norm_pos θ₁)))
      have hcoef : (t₁ : ℂ) * (‖γ θ₁‖ : ℂ) = (t₂ : ℂ) * (‖γ θ₂‖ : ℂ) := by
        exact_mod_cast hnorm
      have heq'' : ((t₁ * ‖γ θ₁‖ : ℝ) : ℂ) * Complex.exp ((α θ₁ : ℂ) * I) =
          ((t₁ * ‖γ θ₁‖ : ℝ) : ℂ) * Complex.exp ((α θ₂ : ℂ) * I) := by
        push_cast
        rw [mul_assoc, heq', ← mul_assoc, ← hcoef, mul_assoc]
      exact mul_left_cancel₀ hpos heq''
    rw [Complex.exp_eq_exp_iff_exists_int] at hdir
    obtain ⟨k, hk⟩ := hdir
    have hα_eq : α θ₁ = α (θ₂ + (k : ℝ) * (2 * π)) := by
      have hk_im := congrArg Complex.im hk
      have h1 : (((α θ₁ : ℂ) * I).im) = α θ₁ := by simp
      have h2 : (((α θ₂ : ℂ) * I + (k : ℂ) * (2 * (π : ℂ) * I)).im) =
          α θ₂ + (k : ℝ) * (2 * π) := by
        have : (k : ℂ) * (2 * (π : ℂ) * I) = (((k : ℝ) * (2 * π) : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [Complex.add_im, this]
        simp
      rw [h1, h2] at hk_im
      rw [shift_add_int_mul hα_per θ₂ k]
      exact hk_im
    have hθ_eq : θ₁ = θ₂ + (k : ℝ) * (2 * π) := hα_strictMono.injective hα_eq
    have hγ_eq : γ θ₁ = γ θ₂ := by
      rw [hθ_eq]
      exact periodic_add_int_mul hγ_per θ₂ k
    rw [hγ_eq] at hnorm
    exact mul_right_cancel₀ (ne_of_gt (hγ_norm_pos θ₂)) hnorm
  -- Partition `ℂ` into `U_R`, `Γ_R`, and `E_R`.
  let U_R : Set ℂ := {0} ∪ {z : ℂ | ∃ t ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ, z = t • γ θ}
  let E_R : Set ℂ := {z : ℂ | ∃ t ∈ Ioi (1 : ℝ), ∃ θ : ℝ, z = t • γ θ}
  have hE_conn : IsConnected E_R := by
    have hEq : E_R = (fun p : ℝ × ℝ => p.1 • γ p.2) '' (Ioi (1 : ℝ) ×ˢ Set.univ) := by
      ext z
      simp only [E_R, mem_ofPred_eq, mem_image, mem_prod, mem_univ, and_true, Prod.exists]
      exact ⟨fun ⟨t, ht, θ, hz⟩ => ⟨t, θ, ht, hz.symm⟩, fun ⟨t, θ, ht, hz⟩ => ⟨t, ht, θ, hz.symm⟩⟩
    rw [hEq]
    have hcont_γ : Continuous γ :=
      continuous_iff_continuousAt.mpr fun θ => (hγ_deriv θ).continuousAt
    exact (isConnected_Ioi.prod isConnected_univ).image _
      (continuous_fst.smul (hcont_γ.comp continuous_snd)).continuousOn
  have hF_ext_open : IsOpen (F '' {w : ℂ | R < ‖w‖}) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨w, hw, rfl⟩
    have hw_gtR : R < ‖w‖ := hw
    have hstrict : HasStrictDerivAt F (F' w) w := by
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
      have hwinv : w⁻¹ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_inv]
        exact inv_lt_one_of_one_lt₀ (by linarith)
      have hh_s : HasStrictDerivAt h (deriv h w⁻¹) w⁻¹ :=
        (hh.analyticOnNhd isOpen_ball w⁻¹ hwinv).hasStrictDerivAt
      have hcomp : HasStrictDerivAt (fun z => h z⁻¹) (deriv h w⁻¹ * (-(w ^ 2)⁻¹)) w :=
        hh_s.comp w (hasStrictDerivAt_inv hw_ne)
      exact ((hasStrictDerivAt_id w).fun_add hcomp).congr_deriv
        (by dsimp only [F']; rw [inv_pow]; ring)
    have hnhds : F '' {w' : ℂ | R < ‖w'‖} ∈ 𝓝 (F w) := by
      rw [← hstrict.map_nhds_eq (hF'_ne w (le_of_lt hw_gtR))]
      exact Filter.image_mem_map ((isOpen_lt continuous_const continuous_norm).mem_nhds hw)
    exact hnhds
  have hE_nonempty_inter : (E_R ∩ (F '' {w : ℂ | R < ‖w‖})).Nonempty := by
    have h2R_norm : ‖((2 * R : ℝ) : ℂ)‖ = 2 * R := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine ⟨F ((2 * R : ℝ) : ℂ), ?_, ⟨((2 * R : ℝ) : ℂ), ?_, rfl⟩⟩
    · have hF2R_norm : (7 / 4 : ℝ) * R ≤ ‖F ((2 * R : ℝ) : ℂ)‖ := by
        have hwinv := hF_inv_mem ((2 * R : ℝ) : ℂ) (by rw [h2R_norm]; linarith)
        have h1 := (hM _ hwinv).1
        rw [norm_inv, h2R_norm] at h1
        have h2 : M * (2 * R)⁻¹ ≤ R / 4 := by
          rw [mul_inv_le_iff₀ (by linarith)]
          nlinarith only [hM1, hR4, hRM]
        have htri : ‖((2 * R : ℝ) : ℂ)‖ ≤ ‖F ((2 * R : ℝ) : ℂ)‖ + ‖h ((2 * R : ℝ) : ℂ)⁻¹‖ := by
          have := norm_add_le (F ((2 * R : ℝ) : ℂ)) (-h ((2 * R : ℝ) : ℂ)⁻¹)
          simpa [F] using this
        rw [h2R_norm] at htri
        linarith
      have hne0 : F ((2 * R : ℝ) : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
      obtain ⟨t, ht0, θ, hrep⟩ := hrep_exists (F ((2 * R : ℝ) : ℂ)) hne0
      have hγ_le : ‖γ θ‖ ≤ (5 / 4 : ℝ) * R := by
        have hwinv := hF_inv_mem ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) (by rw [hγ_norm_in])
        have h1 := (hM _ hwinv).1
        rw [norm_inv, hγ_norm_in] at h1
        have h2 : M * R⁻¹ ≤ R / 4 := by
          rw [mul_inv_le_iff₀ hR0]; nlinarith only [hM1, hR4, hRM]
        have htri : ‖γ θ‖ ≤ ‖(R : ℂ) * Complex.exp ((θ : ℂ) * I)‖ +
            ‖h ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹‖ := by
          dsimp only [γ, F]
          exact norm_add_le _ _
        rw [hγ_norm_in] at htri
        linarith
      have ht1 : 1 < t := by
        have hnorm := congrArg norm hrep
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht0)] at hnorm
        nlinarith only [hF2R_norm, hγ_le, hnorm, hR0, ht0]
      exact ⟨t, ht1, θ, hrep⟩
    · show R < ‖((2 * R : ℝ) : ℂ)‖
      rw [h2R_norm]; linarith
  -- Show `E_R ⊆ F '' {w | R < ‖w‖}` via connectedness of `E_R`.
  have hE_sub : E_R ⊆ F '' {w : ℂ | R < ‖w‖} := by
    let U₁ : Set ℂ := F '' {w : ℂ | R < ‖w‖}
    have hclosed_in_E : closure U₁ ∩ E_R ⊆ U₁ := by
      rintro z ⟨hz_cl, hz_E⟩
      rw [mem_closure_iff_seq_limit] at hz_cl
      obtain ⟨y, hy_mem, hy_lim⟩ := hz_cl
      choose w hw_gt hw_eq using hy_mem
      have hynorm_lim : Tendsto (fun n => ‖y n‖) atTop (𝓝 ‖z‖) :=
        (continuous_norm.tendsto z).comp hy_lim
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        (hynorm_lim.eventually_lt tendsto_const_nhds (by linarith : ‖z‖ < ‖z‖ + 1))
      let w' : ℕ → ℂ := fun k => w (k + N₀)
      have hw'_mem : ∀ k : ℕ, w' k ∈ closedBall (0 : ℂ) (‖z‖ + 1 + M / R) := by
        intro k
        rw [mem_closedBall_zero_iff]
        have hgt : R < ‖w' k‖ := hw_gt (k + N₀)
        have hwinv := hF_inv_mem (w' k) (le_of_lt hgt)
        have hh_bd : ‖h (w' k)⁻¹‖ ≤ M / R := by
          have h1 := (hM _ hwinv).1
          rw [norm_inv] at h1
          have h2 : ‖w' k‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR0 (le_of_lt hgt)
          have h3 : M * ‖w' k‖⁻¹ ≤ M * R⁻¹ := mul_le_mul_of_nonneg_left h2 (by linarith)
          rw [div_eq_mul_inv]
          linarith
        have htri : ‖w' k‖ ≤ ‖y (k + N₀)‖ + ‖h (w' k)⁻¹‖ := by
          have hsub : w' k = y (k + N₀) - h (w' k)⁻¹ := by
            rw [← hw_eq (k + N₀)]; dsimp only [F, w']; ring
          calc ‖w' k‖ = ‖y (k + N₀) - h (w' k)⁻¹‖ := congrArg norm hsub
            _ ≤ ‖y (k + N₀)‖ + ‖h (w' k)⁻¹‖ := norm_sub_le _ _
        have hy_le : ‖y (k + N₀)‖ ≤ ‖z‖ + 1 := le_of_lt (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
        linarith
      obtain ⟨w₀, _, φ, hφ_mono, hw₀_lim⟩ :=
        (isCompact_closedBall (0 : ℂ) (‖z‖ + 1 + M / R)).tendsto_subseq hw'_mem
      have hw₀_ge : R ≤ ‖w₀‖ :=
        ge_of_tendsto ((continuous_norm.tendsto w₀).comp hw₀_lim)
          (Eventually.of_forall fun k => le_of_lt (hw_gt (φ k + N₀)))
      have hFw₀ : F w₀ = z := by
        have hF_lim : Tendsto (fun k => F (w' (φ k))) atTop (𝓝 (F w₀)) :=
          ((hF_deriv w₀ (by linarith)).continuousAt.tendsto).comp hw₀_lim
        have hshift_top : Tendsto (fun k : ℕ => φ k + N₀) atTop atTop :=
          Filter.tendsto_atTop.mpr fun b =>
            (Filter.tendsto_atTop.mp hφ_mono.tendsto_atTop b).mono fun k hk => by omega
        have hy_sub : Tendsto (fun k => y (φ k + N₀)) atTop (𝓝 z) :=
          hy_lim.comp hshift_top
        have heq_seq : (fun k => F (w' (φ k))) = fun k => y (φ k + N₀) :=
          funext fun k => hw_eq (φ k + N₀)
        rw [heq_seq] at hF_lim
        exact tendsto_nhds_unique hF_lim hy_sub
      have hw₀_gt : R < ‖w₀‖ := by
        rcases eq_or_lt_of_le hw₀_ge with hR_eq | hR_lt
        · exfalso
          have hw₀_pol : w₀ = (R : ℂ) * Complex.exp ((Complex.arg w₀ : ℂ) * I) := by
            conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w₀, ← hR_eq]
          have hz_γ : z = (1 : ℝ) • γ (Complex.arg w₀) := by
            rw [one_smul, ← hFw₀]; dsimp only [γ]; rw [← hw₀_pol]
          rcases hz_E with ⟨t, ht1, θ, hzt⟩
          have ht_gt : (1 : ℝ) < t := ht1
          have : (1 : ℝ) = t := hrep_unique zero_lt_one (by linarith) (hz_γ.symm.trans hzt)
          linarith
        · exact hR_lt
      exact ⟨w₀, hw₀_gt, hFw₀⟩
    intro z hzE
    by_contra hz_not
    have hcover : E_R ⊆ U₁ ∪ (closure U₁)ᶜ := by
      intro x hx
      by_cases hcl : x ∈ closure U₁
      · exact Or.inl (hclosed_in_E ⟨hcl, hx⟩)
      · exact Or.inr hcl
    have hne2 : (E_R ∩ (closure U₁)ᶜ).Nonempty := by
      refine ⟨z, hzE, ?_⟩
      intro hcl
      exact hz_not (hclosed_in_E ⟨hcl, hzE⟩)
    obtain ⟨x, _, hx1, hx2⟩ := hE_conn.isPreconnected U₁ (closure U₁)ᶜ
      hF_ext_open isClosed_closure.isOpen_compl hcover hE_nonempty_inter hne2
    exact hx2 (subset_closure hx1)
  -- Deduce `F '' A(ρ, R) ⊆ U_R`.
  have hinc : F '' {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < R} ⊆ U_R := by
    rintro z ⟨w, ⟨hwρ, hwR⟩, rfl⟩
    by_cases hz0 : F w = 0
    · exact Or.inl hz0
    · obtain ⟨t, ht0, θ, hrep⟩ := hrep_exists (F w) hz0
      have ht_lt1 : t < 1 := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · simp only [one_smul] at hrep
          have hmem_gt1 : (R : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ {w : ℂ | 1 < ‖w‖} := by
            show 1 < ‖(R : ℂ) * Complex.exp ((θ : ℂ) * I)‖
            rw [hγ_norm_in]; linarith
          have hw_eq := hinj (lt_trans hρ hwρ) hmem_gt1 hrep
          have := congrArg norm hw_eq
          rw [hγ_norm_in] at this
          linarith
        · have hmemE : F w ∈ E_R := ⟨t, hgt, θ, hrep⟩
          obtain ⟨w', hw'_gt, hw'_eq⟩ := hE_sub hmemE
          have hw'_gtR : R < ‖w'‖ := hw'_gt
          have hw_eq := hinj (lt_trans hρ hwρ) (by show 1 < ‖w'‖; linarith) hw'_eq.symm
          linarith [congrArg norm hw_eq]
      exact Or.inr ⟨t, ⟨ht0, ht_lt1⟩, θ, hrep⟩
  -- Bound `volume U_R` via `starMap γ` on `Ioo 0 1 ×ˢ Ico (-π) π`.
  have hU_sub : U_R ⊆ {0} ∪
      Complex.measurableEquivRealProd.symm '' (starMap γ '' (Ioo (0 : ℝ) 1 ×ˢ Ico (-π) π)) := by
    intro z hz
    rcases hz with rfl | ⟨t, ht, θ, rfl⟩
    · exact Or.inl rfl
    · right
      let k : ℤ := ⌊(θ + π) / (2 * π)⌋
      let θ' : ℝ := θ - (k : ℝ) * (2 * π)
      have h2pi : 0 < 2 * π := by positivity
      have hθ'_mem : θ' ∈ Ico (-π) π := by
        have hlo : (k : ℝ) ≤ (θ + π) / (2 * π) := Int.floor_le _
        have hhi : (θ + π) / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have h1 : (k : ℝ) * (2 * π) ≤ θ + π := (le_div_iff₀ h2pi).mp hlo
        have h2 : θ + π < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp hhi
        have h2' : θ + π < (k : ℝ) * (2 * π) + 2 * π := by linarith
        constructor <;> dsimp only [θ'] <;> linarith
      have hγ_eq : γ θ' = γ θ := by
        have h := periodic_add_int_mul hγ_per θ' k
        rw [show θ' + (k : ℝ) * (2 * π) = θ by dsimp only [θ']; ring] at h
        exact h.symm
      refine ⟨starMap γ (t, θ'), ⟨(t, θ'), ⟨ht, hθ'_mem⟩, rfl⟩, ?_⟩
      apply Complex.ext
      · simp [starMap, hγ_eq, Complex.real_smul]
      · simp [starMap, hγ_eq, Complex.real_smul]
  -- Pointwise Jacobian bound: `|(star (γ θ) * γ' θ).im| ≤ R^2 + C₁ / R`.
  have hjac_pt : ∀ θ : ℝ, |(star (γ θ) * γ' θ).im| ≤ R ^ 2 + C₁ / R := by
    intro θ
    set w : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * I)
    have hw_norm : ‖w‖ = R := hγ_norm_in θ
    have hwinv := hF_inv_mem w (by rw [hw_norm])
    have ⟨_, _, hrem_h, hrem_dh⟩ := hM w⁻¹ hwinv
    set r₁ : ℂ := h w⁻¹ - b₁ * w⁻¹
    set r₂ : ℂ := deriv h w⁻¹ - b₁
    have hr₁ : ‖r₁‖ ≤ M / R ^ 2 := by
      rw [norm_inv, hw_norm] at hrem_h
      simpa [div_eq_mul_inv, inv_pow] using hrem_h
    have hr₂ : ‖r₂‖ ≤ M / R := by
      rw [norm_inv, hw_norm] at hrem_dh
      simpa [div_eq_mul_inv] using hrem_dh
    set u : ℂ := w
    set v : ℂ := b₁ * w⁻¹
    have hγ_dec : γ θ = u + v + r₁ := by
      dsimp only [γ, F, u, v, r₁]; ring
    have hγ'_dec : γ' θ = I * u - I * v - I * (w⁻¹ * r₂) := by
      have hγ'w : γ' θ = F' w * (w * I) := rfl
      rw [hγ'w]
      dsimp only [F', u, v, r₂]
      have hwne : w ≠ 0 := norm_pos_iff.mp (by rw [hw_norm]; linarith)
      field_simp [hwne]
      ring
    -- Key cancellation: `(star (u + v) * (I * u - I * v)).im = ‖u‖^2 - ‖v‖^2`.
    have hmain_im : (star (u + v) * (I * u - I * v)).im = R ^ 2 - ‖b₁‖ ^ 2 / R ^ 2 := by
      have hexp : star (u + v) * (I * u - I * v) =
          I * (star u * u) - I * (star v * v) + I * (star v * u - star u * v) := by
        rw [star_add]; ring
      rw [hexp]
      have huu : star u * u = ((R ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]
      have hvv : star v * v = ((‖b₁‖ ^ 2 / R ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        dsimp only [v]
        rw [norm_mul, norm_inv, hw_norm]
        push_cast; rw [div_eq_mul_inv]; ring
      have hcross : (I * (star v * u - star u * v)).im = 0 := by
        have hconj : star (star v * u) = star u * v := by
          simp [mul_comm]
        rw [← hconj]
        simp
      rw [Complex.add_im, Complex.sub_im, hcross, add_zero, huu, hvv]
      simp only [Complex.I_mul_im, Complex.ofReal_re]
    set E : ℂ := star (γ θ) * γ' θ - star (u + v) * (I * u - I * v)
    have hE_eq : E = star r₁ * (I * u - I * v) - star (u + v + r₁) * (I * (w⁻¹ * r₂)) := by
      dsimp only [E]; rw [hγ_dec, hγ'_dec, star_add, star_add]; ring
    have hu_n : ‖u‖ = R := hw_norm
    have hv_n : ‖v‖ = ‖b₁‖ / R := by
      dsimp only [v]; rw [norm_mul, norm_inv, hw_norm, div_eq_mul_inv]
    have hR2 : R ≤ R ^ 2 := by nlinarith only [hR4]
    have hR3 : R ≤ R ^ 3 := by nlinarith only [hR4, hR2]
    have hR4' : R ≤ R ^ 4 := by nlinarith only [hR4, hR3]
    have hE_bd : ‖E‖ ≤ (4 * M + 4 * M * ‖b₁‖ + 4 * M ^ 2) / R := by
      have ht1 : ‖star r₁ * (I * u - I * v)‖ ≤ (M + M * ‖b₁‖) / R := by
        rw [norm_mul, norm_star]
        have h1 : ‖I * u - I * v‖ ≤ R + ‖b₁‖ / R := by
          calc ‖I * u - I * v‖ ≤ ‖I * u‖ + ‖I * v‖ := norm_sub_le _ _
            _ = R + ‖b₁‖ / R := by simp [hu_n, hv_n]
        have h2 : M / R ^ 2 * (R + ‖b₁‖ / R) ≤ (M + M * ‖b₁‖) / R := by
          have : M / R ^ 2 * (R + ‖b₁‖ / R) = M / R + M * ‖b₁‖ / R ^ 3 := by
            field_simp [ne_of_gt hR0]
          rw [this, add_div]
          have : M * ‖b₁‖ / R ^ 3 ≤ M * ‖b₁‖ / R :=
            div_le_div_of_nonneg_left (by positivity) hR0 hR3
          linarith
        exact le_trans (mul_le_mul hr₁ h1 (norm_nonneg _) (by positivity)) h2
      have ht2 : ‖star (u + v + r₁) * (I * (w⁻¹ * r₂))‖ ≤ (M + M * ‖b₁‖ + M ^ 2) / R := by
        rw [norm_mul, norm_star, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_inv, hw_norm]
        have h1 : ‖u + v + r₁‖ ≤ R + ‖b₁‖ / R + M / R ^ 2 := by
          have ha := norm_add_le (u + v) r₁
          have hb := norm_add_le u v
          rw [hu_n, hv_n] at hb
          linarith
        have h2 : R⁻¹ * ‖r₂‖ ≤ M / R ^ 2 := by
          have := mul_le_mul_of_nonneg_left hr₂ (inv_nonneg.mpr (le_of_lt hR0))
          simpa [div_eq_mul_inv, inv_pow, mul_assoc, mul_left_comm, sq] using this
        have h3 : (R + ‖b₁‖ / R + M / R ^ 2) * (M / R ^ 2) ≤ (M + M * ‖b₁‖ + M ^ 2) / R := by
          have hexp : (R + ‖b₁‖ / R + M / R ^ 2) * (M / R ^ 2) =
              M / R + M * ‖b₁‖ / R ^ 3 + M ^ 2 / R ^ 4 := by
            field_simp [ne_of_gt hR0]
          rw [hexp, add_div, add_div]
          have ha : M * ‖b₁‖ / R ^ 3 ≤ M * ‖b₁‖ / R :=
            div_le_div_of_nonneg_left (by positivity) hR0 hR3
          have hb : M ^ 2 / R ^ 4 ≤ M ^ 2 / R :=
            div_le_div_of_nonneg_left (by positivity) hR0 hR4'
          linarith
        exact le_trans (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
      rw [hE_eq]
      calc ‖star r₁ * (I * u - I * v) - star (u + v + r₁) * (I * (w⁻¹ * r₂))‖
          ≤ ‖star r₁ * (I * u - I * v)‖ + ‖star (u + v + r₁) * (I * (w⁻¹ * r₂))‖ := norm_sub_le _ _
        _ ≤ (M + M * ‖b₁‖) / R + (M + M * ‖b₁‖ + M ^ 2) / R := add_le_add ht1 ht2
        _ ≤ (4 * M + 4 * M * ‖b₁‖ + 4 * M ^ 2) / R := by
            rw [← add_div]
            exact div_le_div_of_nonneg_right (by nlinarith only [hM1, norm_nonneg b₁]) (le_of_lt hR0)
    have hsplit : (star (γ θ) * γ' θ).im = (R ^ 2 - ‖b₁‖ ^ 2 / R ^ 2) + E.im := by
      have : star (γ θ) * γ' θ = star (u + v) * (I * u - I * v) + E := by dsimp only [E]; ring
      rw [this, Complex.add_im, hmain_im]
    rw [hsplit]
    have hEim : |E.im| ≤ (4 * M + 4 * M * ‖b₁‖ + 4 * M ^ 2) / R :=
      le_trans (Complex.abs_im_le_norm E) hE_bd
    have hbR : ‖b₁‖ ^ 2 / R ^ 2 ≤ ‖b₁‖ ^ 2 / R :=
      div_le_div_of_nonneg_left (sq_nonneg _) hR0 hR2
    have hnn_b : 0 ≤ ‖b₁‖ ^ 2 / R ^ 2 := by positivity
    rw [abs_le]
    dsimp only [C₁]
    have hloE : -((4 * M + 4 * M * ‖b₁‖ + 4 * M ^ 2) / R) ≤ E.im := (abs_le.mp hEim).1
    have hhiE : E.im ≤ (4 * M + 4 * M * ‖b₁‖ + 4 * M ^ 2) / R := (abs_le.mp hEim).2
    constructor
    · rw [add_div]
      nlinarith only [hloE, hbR, sq_nonneg R]
    · rw [add_div]
      linarith
  -- Compute the measure bound on `U_R`.
  calc volume (F '' {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < R})
      ≤ volume U_R := measure_mono hinc
    _ ≤ volume ({0} ∪ Complex.measurableEquivRealProd.symm ''
          (starMap γ '' (Ioo (0 : ℝ) 1 ×ˢ Ico (-π) π))) := measure_mono hU_sub
    _ ≤ volume ({0} : Set ℂ) +
          volume (Complex.measurableEquivRealProd.symm ''
            (starMap γ '' (Ioo (0 : ℝ) 1 ×ˢ Ico (-π) π))) := measure_union_le _ _
    _ = volume (starMap γ '' (Ioo (0 : ℝ) 1 ×ˢ Ico (-π) π)) := by
          rw [measure_singleton, zero_add]
          have himg : Complex.measurableEquivRealProd.symm ''
              (starMap γ '' (Ioo (0 : ℝ) 1 ×ˢ Ico (-π) π)) =
              Complex.measurableEquivRealProd ⁻¹' (starMap γ '' (Ioo (0 : ℝ) 1 ×ˢ Ico (-π) π)) :=
            Complex.measurableEquivRealProd.toEquiv.image_symm_eq_preimage _
          rw [himg]
          exact Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
            Complex.measurableEquivRealProd.measurableEmbedding _
    _ ≤ ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ico (-π) π,
          ENNReal.ofReal |(fderivStarMap γ γ' p).det| :=
          MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv volume
            (measurableSet_Ioo.prod measurableSet_Ico)
            fun p _ => (hasFDerivAt_starMap (hγ_deriv p.2)).hasFDerivWithinAt
    _ ≤ ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ico (-π) π,
          ENNReal.ofReal (p.1 * (R ^ 2 + C₁ / R)) := by
          refine setLIntegral_mono_ae' (measurableSet_Ioo.prod measurableSet_Ico) (ae_of_all _ ?_)
          rintro ⟨t, θ⟩ ⟨ht, _⟩
          rw [det_fderivStarMap, abs_mul, abs_of_pos ht.1]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hjac_pt θ) (le_of_lt ht.1))
    _ = ENNReal.ofReal (π * R ^ 2 + π * C₁ / R) := by
          have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * (R ^ 2 + C₁ / R)))
              ((volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ico (-π) π)) :=
            (ENNReal.continuous_ofReal.comp (continuous_fst.mul continuous_const)).aemeasurable
          rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hmeas]
          have hinner_c : ∀ t : ℝ,
              ∫⁻ _θ in Ico (-π) π, ENNReal.ofReal (t * (R ^ 2 + C₁ / R)) =
              ENNReal.ofReal (t * (R ^ 2 + C₁ / R)) * ENNReal.ofReal (2 * π) := by
            intro t
            rw [setLIntegral_const, Real.volume_Ico]
            congr 2; ring
          simp_rw [hinner_c]
          rw [MeasureTheory.lintegral_mul_const _
            (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t * (R ^ 2 + C₁ / R)))]
          have ht_int : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t * (R ^ 2 + C₁ / R)) =
              ENNReal.ofReal ((1 / 2 : ℝ) * (R ^ 2 + C₁ / R)) := by
            have h1 : ∫ t in (0 : ℝ)..1, t * (R ^ 2 + C₁ / R) = (1 / 2 : ℝ) * (R ^ 2 + C₁ / R) := by
              rw [intervalIntegral.integral_mul_const, integral_id]
              norm_num
            rw [← h1, intervalIntegral.integral_of_le (by norm_num),
              MeasureTheory.integral_Ioc_eq_integral_Ioo,
              MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
            · exact ((continuous_id.mul continuous_const).continuousOn.integrableOn_compact
                isCompact_Icc).mono_set Ioo_subset_Icc_self
            · exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
                mul_nonneg (le_of_lt ht.1) (by positivity)
          rw [ht_int, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring

/-! ### Part 4: Gronwall (`‖b₁‖ ≤ 1`), Bieberbach (`‖f''(0)‖ ≤ 4`), and Koebe `1/4` -/

/-- Gronwall's first-coefficient area bound: if `h` is holomorphic on `ball 0 1` with `h 0 = 0`
and `w ↦ w + h w⁻¹` is injective on `{w | 1 < ‖w‖}`, then `‖deriv h 0‖ ≤ 1`. -/
private lemma gronwall_first_coeff {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh0 : h 0 = 0) (hinj : InjOn (fun w : ℂ => w + h w⁻¹) {w : ℂ | 1 < ‖w‖}) :
    ‖deriv h 0‖ ≤ 1 := by
  obtain ⟨R₀, C, hR₀, hC, hvol_le⟩ := volume_image_annulus_le hh hh0 hinj
  have hρ_bd : ∀ ρ : ℝ, 1 < ρ → ‖deriv h 0‖ ^ 2 * ρ⁻¹ ^ 2 ≤ ρ ^ 2 := by
    intro ρ hρ
    by_contra hgt
    push Not at hgt
    let δ : ℝ := ‖deriv h 0‖ ^ 2 * ρ⁻¹ ^ 2 - ρ ^ 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    let R : ℝ := max (max R₀ (ρ + 1)) ((‖deriv h 0‖ ^ 2 + C + 1) / δ + 1)
    have hRR₀ : R₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    have hρR : ρ < R := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hR1 : 1 < R := lt_trans hρ hρR
    have hR0 : 0 < R := by linarith
    have hlo := volume_image_annulus_ge hh hinj hρ hρR
    have hhi := hvol_le ρ R hρ hRR₀ hρR
    have hle_enn := le_trans hlo hhi
    have hrhs_nn : 0 ≤ π * R ^ 2 + π * C / R := by positivity
    have hle : π * (R ^ 2 - ρ ^ 2) + π * ‖deriv h 0‖ ^ 2 * (ρ⁻¹ ^ 2 - R⁻¹ ^ 2) ≤
        π * R ^ 2 + π * C / R :=
      (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle_enn
    have hpi : 0 < π := Real.pi_pos
    have hdiv : δ ≤ ‖deriv h 0‖ ^ 2 * R⁻¹ ^ 2 + C / R := by
      have : π * δ ≤ π * (‖deriv h 0‖ ^ 2 * R⁻¹ ^ 2 + C / R) := by
        dsimp only [δ]
        rw [mul_add, mul_div_assoc']
        linarith
      exact le_of_mul_le_mul_left this hpi
    have hRinv2 : R⁻¹ ^ 2 ≤ R⁻¹ := by
      have h1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hR1)
      nlinarith only [h1, inv_nonneg.mpr (le_of_lt hR0)]
    have hsmall : ‖deriv h 0‖ ^ 2 * R⁻¹ ^ 2 + C / R ≤ (‖deriv h 0‖ ^ 2 + C) / R := by
      rw [add_div, div_eq_mul_inv (‖deriv h 0‖ ^ 2)]
      nlinarith only [hRinv2, sq_nonneg ‖deriv h 0‖]
    have hRbig : (‖deriv h 0‖ ^ 2 + C + 1) / δ < R :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hlt : (‖deriv h 0‖ ^ 2 + C) / R < δ := by
      rw [div_lt_iff₀ hR0]
      have := (div_lt_iff₀ hδ).mp hRbig
      linarith
    linarith
  have hsq : ‖deriv h 0‖ ^ 2 ≤ 1 := by
    by_contra hgt
    push Not at hgt
    let ε : ℝ := (‖deriv h 0‖ ^ 2 - 1) / 32
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let ρ : ℝ := 1 + min ε (1 / 2)
    have hρ1 : 1 < ρ := by dsimp only [ρ]; linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)]
    have hρ_hi : ρ ≤ 3 / 2 := by dsimp only [ρ]; linarith [min_le_right ε (1 / 2)]
    have hρ_le : ρ - 1 ≤ ε := by dsimp only [ρ]; linarith [min_le_left ε (1 / 2)]
    have hbd := hρ_bd ρ hρ1
    have hmul : ‖deriv h 0‖ ^ 2 ≤ ρ ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_right hbd (sq_nonneg ρ)
      have hne : ρ ≠ 0 := by linarith
      have hl : ‖deriv h 0‖ ^ 2 * ρ⁻¹ ^ 2 * ρ ^ 2 = ‖deriv h 0‖ ^ 2 := by
        field_simp [hne]
      rw [hl] at h1
      linarith [show ρ ^ 2 * ρ ^ 2 = ρ ^ 4 by ring]
    have hρ4 : ρ ^ 4 ≤ 1 + 16 * (ρ - 1) := by
      have hsq_le : ρ ^ 2 ≤ 1 + 5 / 2 * (ρ - 1) := by nlinarith only [hρ1, hρ_hi]
      have hcub_le : ρ ^ 3 ≤ 1 + 6 * (ρ - 1) := by nlinarith only [hρ1, hρ_hi, hsq_le]
      nlinarith only [hρ1, hρ_hi, hcub_le]
    dsimp only [ε] at hρ_le
    linarith
  nlinarith only [hsq, norm_nonneg (deriv h 0)]

/-- Second derivative of `f` at `0` equals `2 * deriv (dslope f 0) 0`. -/
private lemma deriv_deriv_eq_two_mul_deriv_dslope {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    deriv (deriv f) 0 = 2 * deriv (dslope f 0) 0 := by
  have hg : DifferentiableOn ℂ (dslope f 0) (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hf
  have hg' : DifferentiableOn ℂ (deriv (dslope f 0)) (ball 0 1) := hg.deriv isOpen_ball
  have heq_f : ∀ z : ℂ, f z = f 0 + z * dslope f 0 z := by
    intro z
    have := sub_smul_dslope f 0 z
    simp only [sub_zero, smul_eq_mul] at this
    linear_combination -this
  have heq_df : ∀ z ∈ ball (0 : ℂ) 1,
      deriv f z = dslope f 0 z + z * deriv (dslope f 0) z := by
    intro z hz
    have h1 : HasDerivAt (fun w => f 0 + w * dslope f 0 w)
        (1 * dslope f 0 z + z * deriv (dslope f 0) z) z :=
      ((hasDerivAt_id z).mul (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_add (f 0)
    have h2 : (fun w => f 0 + w * dslope f 0 w) = f := funext fun w => (heq_f w).symm
    rw [h2] at h1
    simpa using h1.deriv
  have heq_nhds : deriv f =ᶠ[𝓝 (0 : ℂ)] fun z => dslope f 0 z + z * deriv (dslope f 0) z :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) heq_df
  have hd_rhs : HasDerivAt (fun z => dslope f 0 z + z * deriv (dslope f 0) z)
      (deriv (dslope f 0) 0 + (1 * deriv (dslope f 0) 0 + 0 * deriv (deriv (dslope f 0)) 0)) 0 := by
    have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    exact (hg.differentiableAt (isOpen_ball.mem_nhds h0mem)).hasDerivAt.add
      ((hasDerivAt_id (0 : ℂ)).mul (hg'.differentiableAt (isOpen_ball.mem_nhds h0mem)).hasDerivAt)
  rw [heq_nhds.deriv_eq, hd_rhs.deriv]
  ring

/-- Bieberbach's second-coefficient theorem: if `f` is holomorphic and injective on `ball 0 1`
with `f 0 = 0` and `deriv f 0 = 1`, then `‖deriv (deriv f) 0‖ ≤ 4`. -/
private lemma bieberbach_second_coeff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) :
    ‖deriv (deriv f) 0‖ ≤ 4 := by
  let g : ℂ → ℂ := dslope f 0
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hf
  have hg0 : g 0 = 1 := by simp [g, dslope_same, hf'0]
  have hg_ne0 : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hg0]; exact one_ne_zero
    · dsimp only [g]
      rw [dslope_of_ne _ hz0, slope_def_field, hf0, sub_zero, sub_zero]
      refine div_ne_zero ?_ hz0
      intro hfz
      exact hz0 (hinj hz (mem_ball_self zero_lt_one) (hfz.trans hf0.symm))
  have h0not : (0 : ℂ) ∉ g '' ball 0 1 := by
    rintro ⟨z, hz, hgz⟩
    exact hg_ne0 z hz hgz
  -- Holomorphic square root `φ` of `g` on `ball 0 1` with `φ 0 = 1`.
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨φ₀, hφ₀_cont, hφ₀_sq⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball
    hg_diff.continuousOn h0not two_ne_zero
  have hφ₀_0 : φ₀ 0 = 1 ∨ φ₀ 0 = -1 := by
    have h := hφ₀_sq 0
    rw [hg0, sq_eq_one_iff] at h
    exact h
  let sgn : ℂ := if φ₀ 0 = 1 then 1 else -1
  let φ : ℂ → ℂ := fun z => sgn * φ₀ z
  have hφ_cont : ContinuousOn φ (ball 0 1) := continuousOn_const.mul hφ₀_cont
  have hφ_sq : ∀ z : ℂ, φ z ^ 2 = g z := by
    intro z
    dsimp only [φ, sgn]
    split_ifs <;> simp [hφ₀_sq]
  have hφ0 : φ 0 = 1 := by
    dsimp only [φ, sgn]
    rcases hφ₀_0 with h1 | h2
    · simp [h1]
    · have hne : (-1 : ℂ) ≠ 1 := by norm_num
      simp [h2, hne]
  have hφ_ne0 : ∀ z ∈ ball (0 : ℂ) 1, φ z ≠ 0 := by
    intro z hz hzero
    have := hφ_sq z
    rw [hzero, zero_pow two_ne_zero] at this
    exact hg_ne0 z hz this.symm
  -- Differentiability of `φ` on `ball 0 1`.
  have hφ_deriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt φ ((2 * φ z)⁻¹ * deriv g z) z := by
    intro z hz
    have hsq_s : HasStrictDerivAt (fun w : ℂ => w ^ 2) (2 * φ z) (φ z) := by
      simpa using hasStrictDerivAt_pow 2 (φ z)
    have h2ne : 2 * φ z ≠ 0 := mul_ne_zero two_ne_zero (hφ_ne0 z hz)
    let invSq := hsq_s.localInverse (fun w : ℂ => w ^ 2) (2 * φ z) (φ z) h2ne
    have hinv_d : HasStrictDerivAt invSq (2 * φ z)⁻¹ (φ z ^ 2) :=
      hsq_s.to_localInverse h2ne
    have hev : φ =ᶠ[𝓝 z] invSq ∘ g := by
      have hmem_src : φ z ∈ (hsq_s.hasStrictFDerivAt_equiv h2ne).toOpenPartialHomeomorph.source :=
        (hsq_s.hasStrictFDerivAt_equiv h2ne).mem_toOpenPartialHomeomorph_source
      have hopen_src := (hsq_s.hasStrictFDerivAt_equiv h2ne).toOpenPartialHomeomorph.open_source
      have hφ_at : ContinuousAt φ z := hφ_cont.continuousAt (isOpen_ball.mem_nhds hz)
      filter_upwards [hφ_at.preimage_mem_nhds (hopen_src.mem_nhds hmem_src)] with w hw
      have hleft := (hsq_s.hasStrictFDerivAt_equiv h2ne).toOpenPartialHomeomorph.left_inv hw
      change invSq (φ w ^ 2) = φ w at hleft
      rw [hφ_sq w] at hleft
      exact hleft.symm
    have hg_at : HasDerivAt g (deriv g z) z :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [hφ_sq z] at hinv_d
    exact (hinv_d.hasDerivAt.comp z hg_at).congr_of_eventuallyEq hev
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := fun z hz =>
    (hφ_deriv z hz).differentiableAt.differentiableWithinAt
  -- Construct `h(z) = -(z * dslope φ 0 (z^2)) / φ(z^2)` so `w + h(w⁻¹) = 1 / (w⁻¹ * φ(w⁻²))`.
  let h : ℂ → ℂ := fun z => -(z * dslope φ 0 (z ^ 2)) / φ (z ^ 2)
  have hsq_maps : MapsTo (fun z : ℂ => z ^ 2) (ball 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    nlinarith only [hz, norm_nonneg z]
  have hdφ_diff : DifferentiableOn ℂ (dslope φ 0) (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hφ_diff
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) := by
    refine (DifferentiableOn.neg (differentiableOn_id.mul
      (hdφ_diff.comp (differentiableOn_id.pow 2) hsq_maps))).div
      (hφ_diff.comp (differentiableOn_id.pow 2) hsq_maps)
      fun z hz => hφ_ne0 (z ^ 2) (hsq_maps hz)
  have hh0 : h 0 = 0 := by simp [h]
  -- Derivative `deriv h 0 = -deriv φ 0 = -deriv (deriv f) 0 / 4`.
  have hdh0 : deriv h 0 = -deriv (deriv f) 0 / 4 := by
    have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have h0sq : (0 : ℂ) ^ 2 = 0 := by norm_num
    have hsq_d : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℂ)
    have hnum_d : HasDerivAt (fun z : ℂ => -(z * dslope φ 0 (z ^ 2))) (-dslope φ 0 0) 0 := by
      have hd0 : HasDerivAt (dslope φ 0) (deriv (dslope φ 0) 0) 0 :=
        (hdφ_diff.differentiableAt (isOpen_ball.mem_nhds h0mem)).hasDerivAt
      have h1 : HasDerivAt (fun z : ℂ => dslope φ 0 (z ^ 2)) 0 0 := by
        have hcomp : HasDerivAt (fun z : ℂ => dslope φ 0 (z ^ 2)) (deriv (dslope φ 0) 0 * 0) 0 :=
          hd0.comp_of_eq (0 : ℂ) hsq_d (by norm_num)
        simpa using hcomp
      have h2 : HasDerivAt (fun z : ℂ => z * dslope φ 0 (z ^ 2)) (dslope φ 0 0) 0 := by
        have hm := (hasDerivAt_id (0 : ℂ)).fun_mul h1
        simpa [h0sq] using hm
      exact h2.neg
    have hden_d : HasDerivAt (fun z : ℂ => φ (z ^ 2)) 0 0 := by
      have hd0 : HasDerivAt φ (deriv φ 0) 0 :=
        (hφ_diff.differentiableAt (isOpen_ball.mem_nhds h0mem)).hasDerivAt
      have hcomp : HasDerivAt (fun z : ℂ => φ (z ^ 2)) (deriv φ 0 * 0) 0 :=
        hd0.comp_of_eq (0 : ℂ) hsq_d (by norm_num)
      simpa using hcomp
    have hq : HasDerivAt h ((-dslope φ 0 0 * φ ((0 : ℂ) ^ 2) -
        -((0 : ℂ) * dslope φ 0 ((0 : ℂ) ^ 2)) * 0) / φ ((0 : ℂ) ^ 2) ^ 2) 0 :=
      hnum_d.fun_div hden_d (by simp [hφ0])
    have hdφ0 : deriv φ 0 = deriv g 0 / 2 := by
      have h := (hφ_deriv 0 h0mem).deriv
      rw [hφ0, mul_one] at h
      rw [h, div_eq_inv_mul]
    have hdg0 : deriv g 0 = deriv (deriv f) 0 / 2 := by
      have := deriv_deriv_eq_two_mul_deriv_dslope hf
      change deriv (deriv f) 0 = 2 * deriv g 0 at this
      linear_combination -this / 2
    rw [hq.deriv]
    simp only [h0sq, hφ0, dslope_same, hdφ0, hdg0]
    ring
  -- Check injectivity of `w ↦ w + h w⁻¹` on `{w | 1 < ‖w‖}`.
  have hinj_F : InjOn (fun w : ℂ => w + h w⁻¹) {w : ℂ | 1 < ‖w‖} := by
    have hformula : ∀ w : ℂ, 1 < ‖w‖ → w + h w⁻¹ = (w⁻¹ * φ (w⁻¹ ^ 2))⁻¹ := by
      intro w hw
      have hwne : w ≠ 0 := norm_pos_iff.mp (by linarith)
      have hwinv_ne : w⁻¹ ≠ 0 := inv_ne_zero hwne
      have hwinv2_mem : w⁻¹ ^ 2 ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_pow, norm_inv]
        have h1 : ‖w‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw
        nlinarith only [h1, inv_nonneg.mpr (norm_nonneg w)]
      have hφ_ne : φ (w⁻¹ ^ 2) ≠ 0 := hφ_ne0 _ hwinv2_mem
      have hdslope_eq : dslope φ 0 (w⁻¹ ^ 2) = (φ (w⁻¹ ^ 2) - 1) / (w⁻¹ ^ 2) := by
        rw [dslope_of_ne _ (pow_ne_zero 2 hwinv_ne), slope_def_field, hφ0, sub_zero]
      dsimp only [h]
      rw [hdslope_eq]
      set q := φ (w⁻¹ ^ 2)
      have hqne : q ≠ 0 := hφ_ne
      field_simp [hwne, hwinv_ne, hqne]
      ring
    intro w₁ hw₁ w₂ hw₂ heq
    dsimp only at heq
    rw [hformula w₁ hw₁, hformula w₂ hw₂, inv_inj] at heq
    set z₁ := w₁⁻¹
    set z₂ := w₂⁻¹
    have hz₁_mem : z₁ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw₁
    have hz₂_mem : z₂ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw₂
    have hz₂_ne : z₂ ≠ 0 := inv_ne_zero (norm_pos_iff.mp (by linarith [mem_ofPred_eq.mp hw₂]))
    have hsq_eq : f (z₁ ^ 2) = f (z₂ ^ 2) := by
      have h1 : (z₁ * φ (z₁ ^ 2)) ^ 2 = f (z₁ ^ 2) := by
        rw [mul_pow, hφ_sq (z₁ ^ 2)]
        have := sub_smul_dslope f 0 (z₁ ^ 2)
        simp only [sub_zero, smul_eq_mul, hf0] at this
        exact this
      have h2 : (z₂ * φ (z₂ ^ 2)) ^ 2 = f (z₂ ^ 2) := by
        rw [mul_pow, hφ_sq (z₂ ^ 2)]
        have := sub_smul_dslope f 0 (z₂ ^ 2)
        simp only [sub_zero, smul_eq_mul, hf0] at this
        exact this
      rw [← h1, ← h2, heq]
    have hz_sq : z₁ ^ 2 = z₂ ^ 2 :=
      hinj (hsq_maps hz₁_mem) (hsq_maps hz₂_mem) hsq_eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq with hpos | hneg
    · exact inv_injective hpos
    · exfalso
      rw [hz_sq, hneg] at heq
      have hφ_ne : φ (z₂ ^ 2) ≠ 0 := hφ_ne0 _ (hsq_maps hz₂_mem)
      have h2z : 2 * z₂ * φ (z₂ ^ 2) = 0 := by linear_combination -heq
      have : z₂ = 0 := by
        rcases mul_eq_zero.mp h2z with h2 | hφ0'
        · exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
        · exact absurd hφ0' hφ_ne
      exact hz₂_ne this
  have hgron := gronwall_first_coeff hh_diff hh0 hinj_F
  rw [hdh0, norm_div, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num, div_le_one (by norm_num)] at hgron
  exact hgron

/-- Koebe's 1/4 theorem: if `f` is holomorphic and injective on `ball 0 1` with `f 0 = 0` and
`deriv f 0 = 1`, and `w₀ ∉ f '' ball 0 1`, then `1 / 4 ≤ ‖w₀‖`. -/
private lemma koebe_quarter {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    {w₀ : ℂ} (hw₀ : w₀ ∉ f '' ball 0 1) :
    (1 / 4 : ℝ) ≤ ‖w₀‖ := by
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0; subst h0
    exact hw₀ ⟨0, mem_ball_self zero_lt_one, hf0⟩
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, w₀ - f z ≠ 0 := by
    intro z hz heq
    exact hw₀ ⟨z, hz, (sub_eq_zero.mp heq).symm⟩
  let f₂ : ℂ → ℂ := fun z => w₀ * f z / (w₀ - f z)
  have hf₂_diff : DifferentiableOn ℂ f₂ (ball 0 1) :=
    (hf.const_mul w₀).div (differentiableOn_const w₀ |>.sub hf) hden_ne
  have hf₂_inj : InjOn f₂ (ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := hden_ne z₁ hz₁
    have h2 := hden_ne z₂ hz₂
    dsimp only [f₂] at heq
    rw [div_eq_div_iff h1 h2] at heq
    have hfeq : w₀ ^ 2 * (f z₁ - f z₂) = 0 := by linear_combination heq
    have hsub : f z₁ - f z₂ = 0 := (mul_eq_zero.mp hfeq).resolve_left (pow_ne_zero 2 hw₀_ne)
    exact hinj hz₁ hz₂ (sub_eq_zero.mp hsub)
  have hf₂0 : f₂ 0 = 0 := by simp [f₂, hf0]
  -- Product identity `f₂ z * (w₀ - f z) = w₀ * f z` on `ball 0 1`.
  have hprod : ∀ z ∈ ball (0 : ℂ) 1, f₂ z * (w₀ - f z) = w₀ * f z := fun z hz =>
    div_mul_cancel₀ (w₀ * f z) (hden_ne z hz)
  have hprod_d1 : ∀ z ∈ ball (0 : ℂ) 1,
      deriv f₂ z * (w₀ - f z) - f₂ z * deriv f z = w₀ * deriv f z := by
    intro z hz
    have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have hev : (fun w => f₂ w * (w₀ - f w)) =ᶠ[𝓝 z] fun w => w₀ * f w :=
      Filter.eventuallyEq_of_mem hnhds hprod
    have hL : HasDerivAt (fun w => f₂ w * (w₀ - f w))
        (deriv f₂ z * (w₀ - f z) + f₂ z * (0 - deriv f z)) z :=
      (hf₂_diff.differentiableAt hnhds).hasDerivAt.mul
        ((hasDerivAt_const z w₀).sub (hf.differentiableAt hnhds).hasDerivAt)
    have hR : HasDerivAt (fun w => w₀ * f w) (w₀ * deriv f z) z :=
      (hf.differentiableAt hnhds).hasDerivAt.const_mul w₀
    have h := hL.deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
    linear_combination h
  have hf₂'0 : deriv f₂ 0 = 1 := by
    have h := hprod_d1 0 (mem_ball_self zero_lt_one)
    rw [hf0, hf₂0, hf'0] at h
    have : w₀ * (deriv f₂ 0 - 1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw₀_ne)
  have hf₂''0 : deriv (deriv f₂) 0 = deriv (deriv f) 0 + 2 / w₀ := by
    have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0mem
    have hev : (fun w => deriv f₂ w * (w₀ - f w) - f₂ w * deriv f w) =ᶠ[𝓝 (0 : ℂ)]
        fun w => w₀ * deriv f w := Filter.eventuallyEq_of_mem hnhds hprod_d1
    have hf' : DifferentiableOn ℂ (deriv f) (ball 0 1) := hf.deriv isOpen_ball
    have hf₂' : DifferentiableOn ℂ (deriv f₂) (ball 0 1) := hf₂_diff.deriv isOpen_ball
    have hL1 : HasDerivAt (fun w => deriv f₂ w * (w₀ - f w))
        (deriv (deriv f₂) 0 * (w₀ - f 0) + deriv f₂ 0 * (0 - deriv f 0)) 0 :=
      (hf₂'.differentiableAt hnhds).hasDerivAt.mul
        ((hasDerivAt_const (0 : ℂ) w₀).sub (hf.differentiableAt hnhds).hasDerivAt)
    have hL2 : HasDerivAt (fun w => f₂ w * deriv f w)
        (deriv f₂ 0 * deriv f 0 + f₂ 0 * deriv (deriv f) 0) 0 :=
      (hf₂_diff.differentiableAt hnhds).hasDerivAt.mul (hf'.differentiableAt hnhds).hasDerivAt
    have hR : HasDerivAt (fun w => w₀ * deriv f w) (w₀ * deriv (deriv f) 0) 0 :=
      (hf'.differentiableAt hnhds).hasDerivAt.const_mul w₀
    have h := (hL1.sub hL2).deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
    rw [hf0, hf₂0, hf'0, hf₂'0] at h
    field_simp [hw₀_ne]
    linear_combination h
  have hb1 : ‖deriv (deriv f) 0‖ ≤ 4 := bieberbach_second_coeff hf hinj hf0 hf'0
  have hb2 : ‖deriv (deriv f) 0 + 2 / w₀‖ ≤ 4 := by
    rw [← hf₂''0]
    exact bieberbach_second_coeff hf₂_diff hf₂_inj hf₂0 hf₂'0
  have htri : ‖(2 : ℂ) / w₀‖ ≤ 8 := by
    have : (2 : ℂ) / w₀ = (deriv (deriv f) 0 + 2 / w₀) - deriv (deriv f) 0 := by ring
    rw [this]
    exact le_trans (norm_sub_le _ _) (by linarith)
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (norm_pos_iff.mpr hw₀_ne)] at htri
  linarith

/-! ### Part 5: Polynomial inverse branch via `Polynomial.isCoveringMapOn_eval` -/

/-- Normalized Smale mean value theorem: for `q : Polynomial ℂ` with `2 ≤ q.degree`,
`q.eval 0 = 0`, and `q.derivative.eval 0 = 1`, there is a critical point `c` with
`‖q.eval c‖ / ‖c‖ ≤ 4`. -/
private lemma smale_normalized (q : Polynomial ℂ) (hq : 2 ≤ q.degree)
    (hq0 : q.eval 0 = 0) (hq'0 : q.derivative.eval 0 = 1) :
    ∃ c : ℂ, q.derivative.eval c = 0 ∧ ‖q.eval c‖ / ‖c‖ ≤ 4 := by
  classical
  have hnat : 2 ≤ q.natDegree := by
    rcases eq_or_ne q 0 with rfl | hne
    · simp at hq
    · rw [Polynomial.degree_eq_natDegree hne] at hq
      exact_mod_cast hq
  have hq'_ne : q.derivative ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hq'0; exact zero_ne_one hq'0
  have hq'_deg : 0 < q.derivative.degree := by
    have hnat' : q.derivative.natDegree = q.natDegree - 1 := Polynomial.natDegree_derivative q
    rw [Polynomial.degree_eq_natDegree hq'_ne, hnat']
    exact_mod_cast (by omega : 0 < q.natDegree - 1)
  obtain ⟨c_any, hc_any⟩ := Complex.exists_root hq'_deg
  let critSet : Finset ℂ := q.derivative.roots.toFinset
  have hcrit_ne : critSet.Nonempty :=
    ⟨c_any, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq'_ne).mpr hc_any)⟩
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := critSet.exists_min_image (fun c => ‖q.eval c‖) hcrit_ne
  have hc₀_crit : q.derivative.eval c₀ = 0 :=
    (Polynomial.mem_roots hq'_ne).mp (Multiset.mem_toFinset.mp hc₀_mem)
  set r : ℝ := ‖q.eval c₀‖
  by_cases hr0 : r = 0
  · refine ⟨c₀, hc₀_crit, ?_⟩
    change r / ‖c₀‖ ≤ 4
    rw [hr0, zero_div]
    norm_num
  · have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
    -- `ball 0 r` is disjoint from the critical values of `q`.
    have hball_sub : ball (0 : ℂ) r ⊆ (q.eval '' {k | q.derivative.eval k = 0})ᶜ := by
      rintro w hw ⟨k, hk, rfl⟩
      have hk_mem : k ∈ critSet :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq'_ne).mpr hk)
      have hmin : r ≤ ‖q.eval k‖ := hc₀_min k hk_mem
      rw [mem_ball_zero_iff] at hw
      linarith
    have hcov : IsCoveringMapOn q.eval (ball (0 : ℂ) r) :=
      (Polynomial.isCoveringMapOn_eval q).mono hball_sub
    have : ContractibleSpace (ball (0 : ℂ) r) :=
      (convex_ball (0 : ℂ) r).contractibleSpace ⟨0, mem_ball_self hr⟩
    have : SimplyConnectedSpace (ball (0 : ℂ) r) := SimplyConnectedSpace.ofContractible _
    have : LocallyPathConnectedSpace (ball (0 : ℂ) r) := isOpen_ball.locallyPathConnectedSpace
    let incl : C(ball (0 : ℂ) r, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨G, ⟨hG0, hGq⟩, _⟩ := hcov.existsUnique_continuousMap_lifts incl
      (a₀ := ⟨0, mem_ball_self hr⟩) (e₀ := (0 : ℂ)) (by simpa [incl] using hq0)
      (fun a => a.2)
    let g : ℂ → ℂ := fun w => if hw : w ∈ ball (0 : ℂ) r then G ⟨w, hw⟩ else 0
    have hg_cont : ContinuousOn g (ball 0 r) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (ball (0 : ℂ) r).domRestrict g = G := by
        ext ⟨w, hw⟩
        dsimp only [Set.domRestrict, g]
        simp only [hw, ↓reduceDIte]
      rw [this]
      exact G.continuous
    have hg_right : ∀ w ∈ ball (0 : ℂ) r, q.eval (g w) = w := by
      intro w hw
      simp only [g, hw, ↓reduceDIte]
      have := congrFun hGq ⟨w, hw⟩
      simpa [incl] using this
    have hg0 : g 0 = 0 := by
      simp only [g, mem_ball_self hr, ↓reduceDIte]
      exact hG0
    have hg_inj : InjOn g (ball 0 r) := by
      intro w₁ hw₁ w₂ hw₂ heq
      rw [← hg_right w₁ hw₁, ← hg_right w₂ hw₂, heq]
    have hg_deriv : ∀ w ∈ ball (0 : ℂ) r, HasStrictDerivAt g (q.derivative.eval (g w))⁻¹ w := by
      intro w hw
      have hne : q.derivative.eval (g w) ≠ 0 := by
        intro h0
        exact hball_sub hw ⟨g w, h0, hg_right w hw⟩
      refine HasStrictDerivAt.of_local_left_inverse
        (hg_cont.continuousAt (isOpen_ball.mem_nhds hw)) (q.hasStrictDerivAt (g w)) hne ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      exact hg_right u hu
    have hg_diff : DifferentiableOn ℂ g (ball 0 r) := fun w hw =>
      (hg_deriv w hw).hasDerivAt.differentiableAt.differentiableWithinAt
    -- Rescale `f ζ = g (r * ζ) / r` to `ball 0 1`.
    let f : ℂ → ℂ := fun ζ => g ((r : ℂ) * ζ) / (r : ℂ)
    have hscale_maps : MapsTo (fun ζ : ℂ => (r : ℂ) * ζ) (ball 0 1) (ball 0 r) := by
      intro ζ hζ
      rw [mem_ball_zero_iff] at hζ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)]
      nlinarith only [hr, hζ]
    have hf_diff : DifferentiableOn ℂ f (ball 0 1) :=
      (hg_diff.comp (differentiableOn_id.const_mul (r : ℂ)) hscale_maps).div_const (r : ℂ)
    have hf_inj : InjOn f (ball 0 1) := by
      intro ζ₁ hζ₁ ζ₂ hζ₂ heq
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
      have hg_eq : g ((r : ℂ) * ζ₁) = g ((r : ℂ) * ζ₂) := by
        dsimp only [f] at heq
        exact (div_left_inj' hrne).mp heq
      exact mul_left_cancel₀ hrne (hg_inj (hscale_maps hζ₁) (hscale_maps hζ₂) hg_eq)
    have hf0 : f 0 = 0 := by simp [f, hg0]
    have hf'0 : deriv f 0 = 1 := by
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
      have h1 : HasDerivAt (fun ζ : ℂ => g ((r : ℂ) * ζ)) (1 * (r : ℂ)) 0 := by
        have hg0_d : HasDerivAt g 1 ((r : ℂ) * 0) := by
          rw [mul_zero]
          have h := (hg_deriv 0 (mem_ball_self hr)).hasDerivAt
          rwa [hg0, hq'0, inv_one] at h
        have hlin : HasDerivAt (fun ζ : ℂ => (r : ℂ) * ζ) (r : ℂ) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
        exact hg0_d.comp (0 : ℂ) hlin
      have h2 := h1.div_const (r : ℂ)
      rw [h2.deriv, one_mul, div_self hrne]
    have hw₀_omit : c₀ / (r : ℂ) ∉ f '' ball 0 1 := by
      rintro ⟨ζ, hζ, hfζ⟩
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
      have hg_eq : g ((r : ℂ) * ζ) = c₀ := (div_left_inj' hrne).mp hfζ
      have hq_eq : q.eval c₀ = (r : ℂ) * ζ := by
        rw [← hg_eq]
        exact hg_right ((r : ℂ) * ζ) (hscale_maps hζ)
      have hnorm := congrArg norm hq_eq
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)] at hnorm
      rw [mem_ball_zero_iff] at hζ
      change r = r * ‖ζ‖ at hnorm
      nlinarith only [hr, hζ, hnorm]
    have hkoebe := koebe_quarter hf_diff hf_inj hf0 hf'0 hw₀_omit
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)] at hkoebe
    have hc₀_pos : 0 < ‖c₀‖ := by
      have : 0 < ‖c₀‖ / r := lt_of_lt_of_le (by norm_num) hkoebe
      exact (div_pos_iff_of_pos_right hr).mp this
    refine ⟨c₀, hc₀_crit, ?_⟩
    change r / ‖c₀‖ ≤ 4
    rw [div_le_iff₀ hc₀_pos]
    have := (le_div_iff₀ hr).mp hkoebe
    linarith

end SmaleProof

/-! ### Part 6: Reduction from general `(p, z)` to `smale_normalized` -/

/--
The following weaker version of the mean value problem has been proven.
Given a complex polynomial $p$ of degree $d ≥ 2$ and a complex number $z$
there a critical point $c$ of $p$, such that $|p(z)-p(c)|/|z-c| ≤ 4|p'(z)|$.
-/
lemma mean_value_problem_leq_4 (p : Polynomial ℂ) (hp : 2 ≤ p.degree) (z : ℂ) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ 4 *‖p.derivative.eval z‖ := by
  by_cases hp'z : p.derivative.eval z = 0
  · refine ⟨z, hp'z, ?_⟩
    simp [hp'z]
  · set a : ℂ := p.derivative.eval z
    let q : Polynomial ℂ :=
      Polynomial.C a⁻¹ * (p.comp (Polynomial.X + Polynomial.C z) - Polynomial.C (p.eval z))
    have hq_eval : ∀ w : ℂ, q.eval w = a⁻¹ * (p.eval (w + z) - p.eval z) := by
      intro w
      simp [q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hq_deriv_eval : ∀ w : ℂ, q.derivative.eval w = a⁻¹ * p.derivative.eval (w + z) := by
      intro w
      have h1 : q.derivative =
          Polynomial.C a⁻¹ * (p.comp (Polynomial.X + Polynomial.C z)).derivative := by
        simp [q]
      rw [h1, Polynomial.derivative_comp]
      simp [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
    have hq_deg : 2 ≤ q.degree := by
      have hshift_deg : (p.comp (Polynomial.X + Polynomial.C z)).degree = p.degree := by
        rw [Polynomial.degree_comp, Polynomial.degree_X_add_C, mul_one]
        rw [Polynomial.degree_X_add_C]
        decide
      have hsub_deg :
          (p.comp (Polynomial.X + Polynomial.C z) - Polynomial.C (p.eval z)).degree = p.degree := by
        have hlt : (Polynomial.C (p.eval z)).degree < (p.comp (Polynomial.X + Polynomial.C z)).degree := by
          rw [hshift_deg]
          exact lt_of_le_of_lt Polynomial.degree_C_le (lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < 2) hp)
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, hshift_deg]
      have ha_inv : a⁻¹ ≠ 0 := inv_ne_zero hp'z
      have : q.degree = (Polynomial.C a⁻¹).degree +
          (p.comp (Polynomial.X + Polynomial.C z) - Polynomial.C (p.eval z)).degree :=
        Polynomial.degree_mul
      rw [this, Polynomial.degree_C ha_inv, zero_add, hsub_deg]
      exact hp
    have hq0 : q.eval 0 = 0 := by rw [hq_eval]; simp
    have hq'0 : q.derivative.eval 0 = 1 := by
      rw [hq_deriv_eval, zero_add, inv_mul_cancel₀ hp'z]
    obtain ⟨c, hc_crit, hc_bd⟩ := smale_normalized q hq_deg hq0 hq'0
    refine ⟨c + z, ?_, ?_⟩
    · rw [hq_deriv_eval] at hc_crit
      exact (mul_eq_zero.mp hc_crit).resolve_left (inv_ne_zero hp'z)
    · have hnum : ‖p.eval z - p.eval (c + z)‖ = ‖a‖ * ‖q.eval c‖ := by
        rw [hq_eval c, norm_mul, norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp'z),
          one_mul, norm_sub_rev]
      have hden : ‖z - (c + z)‖ = ‖c‖ := by
        rw [show z - (c + z) = -c by ring, norm_neg]
      rw [hnum, hden, mul_div_assoc]
      calc ‖a‖ * (‖q.eval c‖ / ‖c‖)
          ≤ ‖a‖ * 4 := mul_le_mul_of_nonneg_left hc_bd (norm_nonneg a)
        _ = 4 * ‖p.derivative.eval z‖ := mul_comm _ _

end MeanValueProblem
