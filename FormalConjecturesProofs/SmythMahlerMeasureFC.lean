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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Smyth's Three-Variable Linear Mahler Measure Formula

Proves `MultivariableMahlerMeasure.smyth_three_variable_linear_mahler_measure`
(C. J. Smyth, *Bull. Austral. Math. Soc.* **23** (1981), no. 1, 49–63):
$$m(1 + X_0 + X_1 + X_2) = \frac{7}{2\pi^2} \zeta(3).$$

The proof proceeds via:
1. Writing $1 + e^{2\pi i \theta_0} + e^{2\pi i \theta_1} + e^{2\pi i \theta_2}
   = (1 + e^{2\pi i \theta_0}) + e^{2\pi i \theta_1}(1 + e^{2\pi i (\theta_2 - \theta_1)})$.
2. Applying Tonelli to the nonnegative function $\log 4 - \log\|1 + e^{2\pi i \theta_0} +
   e^{2\pi i \theta_1} + e^{2\pi i \theta_2}\|$, shifting $\theta_2$ by $\theta_1$ via
   $1$-periodicity, swapping $\theta_1$ and $\phi = \theta_2 - \theta_1$, and applying Jensen's
   formula (`Polynomial.logMahlerMeasure_C_mul_X_add_C`) in $\theta_1$ to reduce to
   $\int_{[0, 1]^2} \log\max(|2\cos(\pi u)|, |2\cos(\pi v)|)\,du\,dv
   = 8 \int_0^{1/2} (\tfrac{1}{2} - t) \log(2\cos(\pi t))\,dt$.
3. Expanding $\log\|1 + r e^{2\pi i t}\| = \operatorname{Re}\log(1 + r e^{2\pi i t})
   = \sum_{n=1}^\infty \frac{(-1)^{n+1} r^n}{n} \cos(2\pi n t)$ for $r \in (0, 1)$, integrating
   term-by-term to obtain $\frac{4}{\pi^2}\sum_{n\text{ odd}} r^n / n^3$, and letting $r \to 1^-$
   via dominated convergence using $\|1 + r e^{2\pi i t}\| \ge \sqrt{2}\cos(\pi t) \ge
   2\sqrt{2}(\tfrac{1}{2} - t)$ to obtain $\frac{4}{\pi^2}\cdot\frac{7}{8}\zeta(3)
   = \frac{7}{2\pi^2}\zeta(3)$.
-/

@[expose] public section

namespace MvPolynomial

open MeasureTheory

/-- Torus map $\theta \mapsto (e^{2\pi i \theta_0}, \dots, e^{2\pi i \theta_{n-1}})$ sending
$[0, 1]^n$ onto $\mathbb{T}^n \subseteq \mathbb{C}^n$. -/
noncomputable def torusPoint {n : ℕ} (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun j ↦ Complex.exp (2 * Real.pi * θ j * Complex.I)

/-- Multivariable logarithmic Mahler integral
$m(P) = \int_{[0, 1]^n} \log \|P(e^{2\pi i \theta})\| \, d\theta$ for
$P \in \mathbb{C}[X_0, \dots, X_{n-1}]$. -/
noncomputable def logMahlerMeasure {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : ℝ :=
  ∫ θ in Set.Icc (0 : Fin n → ℝ) 1, Real.log ‖eval (torusPoint θ) P‖

end MvPolynomial

namespace MultivariableMahlerMeasure

open MeasureTheory MvPolynomial Set Filter Topology Real

private noncomputable abbrev μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsFiniteMeasure μ₀ := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  simp

private lemma integral_μ₀_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x, f x ∂μ₀ = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-! ### Part 1: Norm identities and Jensen's linear formula on `[0, 1]` -/

private lemma norm_one_add_exp_two_pi_mul_I (t : ℝ) :
    ‖(1 : ℂ) + Complex.exp (2 * Real.pi * t * Complex.I)‖ = |2 * Real.cos (Real.pi * t)| := by
  have hexp : (1 : ℂ) + Complex.exp (2 * Real.pi * t * Complex.I) =
      Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) *
        ((2 * Real.cos (Real.pi * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [h2, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), mul_add, ← Complex.exp_add,
      ← Complex.exp_add]
    have h1 : (Real.pi : ℂ) * (t : ℂ) * Complex.I + ((Real.pi * t : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * t * Complex.I := by push_cast; ring
    have h2' : (Real.pi : ℂ) * (t : ℂ) * Complex.I + -((Real.pi * t : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h1, h2', Complex.exp_zero, add_comm]
  rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_one_add_r_exp_ge {r t : ℝ} (hr : 1 / 2 ≤ r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.sqrt 2 * Real.cos (Real.pi * t) ≤
      ‖(1 : ℂ) + (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ := by
  have hcos_nn : 0 ≤ Real.cos (Real.pi * t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsq : (Real.sqrt 2 * Real.cos (Real.pi * t)) ^ 2 ≤
      ‖(1 : ℂ) + (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : ((1 : ℂ) + (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)).re =
        1 + r * Real.cos (2 * Real.pi * t) := by
      have harg : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) + (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)).im =
        r * Real.sin (2 * Real.pi * t) := by
      have harg : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    rw [Complex.normSq_apply, hre, him]
    have htrig : Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hcos2 : Real.cos (2 * Real.pi * t) = 2 * Real.cos (Real.pi * t) ^ 2 - 1 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hid : (1 + r * Real.cos (2 * Real.pi * t)) * (1 + r * Real.cos (2 * Real.pi * t)) +
        r * Real.sin (2 * Real.pi * t) * (r * Real.sin (2 * Real.pi * t)) =
        (1 - r) ^ 2 + 4 * r * Real.cos (Real.pi * t) ^ 2 := by
      nlinarith [htrig, hcos2]
    rw [hid, mul_pow, h2]
    nlinarith [sq_nonneg (1 - r), sq_nonneg (Real.cos (Real.pi * t))]
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hcos_nn), Real.sqrt_sq (norm_nonneg _)] at h1
  exact h1

private lemma cos_pi_ge_two_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * (1 / 2 - t) ≤ Real.cos (Real.pi * t) := by
  have h1 : Real.cos (Real.pi * t) = Real.sin (Real.pi * (1 / 2 - t)) := by
    rw [show Real.pi * (1 / 2 - t) = Real.pi / 2 - Real.pi * t by ring, Real.sin_pi_div_two_sub]
  rw [h1]
  have hx0 : 0 ≤ Real.pi * (1 / 2 - t) := mul_nonneg (le_of_lt Real.pi_pos) (by linarith)
  have hx1 : Real.pi * (1 / 2 - t) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin hx0 hx1
  have hsimp : 2 / Real.pi * (Real.pi * (1 / 2 - t)) = 2 * (1 / 2 - t) := by
    field_simp [ne_of_gt Real.pi_pos]
  linarith

private lemma log_plus_posLog_eq_log_max {a b : ℂ} (ha : a ≠ 0) :
    Real.log ‖a‖ + ‖a⁻¹ * b‖.posLog = Real.log (max ‖a‖ ‖b‖) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [norm_mul, norm_inv, Real.posLog_def]
  change Real.log ‖a‖ + max 0 (Real.log (‖a‖⁻¹ * ‖b‖)) = Real.log (max ‖a‖ ‖b‖)
  by_cases hba : ‖b‖ ≤ ‖a‖
  · have hle1 : ‖a‖⁻¹ * ‖b‖ ≤ 1 := by
      rw [inv_mul_eq_div, div_le_one ha_pos]; exact hba
    have hlog_le : Real.log (‖a‖⁻¹ * ‖b‖) ≤ 0 := by
      by_cases hb0 : ‖b‖ = 0
      · simp [hb0]
      · exact Real.log_nonpos (by positivity) hle1
    rw [max_eq_left hlog_le, add_zero, max_eq_left hba]
  · push Not at hba
    have hb_pos : 0 < ‖b‖ := lt_trans ha_pos hba
    have hgt1 : 1 < ‖a‖⁻¹ * ‖b‖ := by
      rw [inv_mul_eq_div, one_lt_div ha_pos]; exact hba
    have hlog_pos : 0 ≤ Real.log (‖a‖⁻¹ * ‖b‖) := le_of_lt (Real.log_pos hgt1)
    rw [max_eq_right hlog_pos, max_eq_right (le_of_lt hba),
      Real.log_mul (inv_ne_zero (ne_of_gt ha_pos)) (ne_of_gt hb_pos), Real.log_inv]
    ring

private lemma intervalIntegrable_log_norm_linear_unit (a b : ℂ) :
    IntervalIntegrable (fun t : ℝ =>
      Real.log ‖a * Complex.exp (2 * Real.pi * t * Complex.I) + b‖) volume 0 1 := by
  set p : Polynomial ℂ := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hint := Polynomial.intervalIntegrable_mahlerMeasure p
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcomp : IntervalIntegrable
      (fun t : ℝ => Real.log ‖Polynomial.eval (circleMap 0 1 (2 * Real.pi * t)) p‖)
      volume (0 / (2 * Real.pi)) ((2 * Real.pi) / (2 * Real.pi)) :=
    hint.comp_mul_left (c := 2 * Real.pi)
  rw [zero_div, div_self h2pi] at hcomp
  refine hcomp.congr fun t _ => ?_
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    circleMap, zero_add, Complex.ofReal_one, one_mul]
  congr 3
  push_cast
  ring

private lemma integral_log_norm_linear_unit {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    ∫ t in (0 : ℝ)..1, Real.log ‖a * Complex.exp (2 * Real.pi * t * Complex.I) + b‖ =
      Real.log (max ‖a‖ ‖b‖) := by
  set p : Polynomial ℂ := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hM := Polynomial.logMahlerMeasure_C_mul_X_add_C ha b
  rw [log_plus_posLog_eq_log_max ha] at hM
  rw [← hM, Polynomial.logMahlerMeasure_def, Real.circleAverage_def]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => Real.log ‖Polynomial.eval (circleMap 0 1 x) p‖) h2pi (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have heq : (fun t : ℝ => Real.log ‖a * Complex.exp (2 * Real.pi * t * Complex.I) + b‖) =
      fun t : ℝ => Real.log ‖Polynomial.eval (circleMap 0 1 (2 * Real.pi * t)) p‖ := by
    funext t
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      circleMap, zero_add, Complex.ofReal_one, one_mul]
    congr 3
    push_cast
    ring
  rw [heq, hsub, smul_eq_mul]

/-! ### Part 2: 1-periodic `lintegral` translation and reflection on `(0, 1)` -/

private lemma periodic_add_int {α : Type*} {f : ℝ → α} (hf : ∀ t, f (t + 1) = f t)
    (t : ℝ) (k : ℤ) : f (t + k) = f t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hf, ih]
  | pred n ih =>
    have h := hf (t + (-n : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, ← h, ih]

private lemma Ioo_ae_eq_union_Ioo {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (Ioo a c : Set ℝ) =ᵐ[volume] Ioo a b ∪ Ioo b c := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · have hsub : Ioo a c \ (Ioo a b ∪ Ioo b c) ⊆ {b} := by
      intro x hx
      simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_singleton_iff] at hx ⊢
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx.2 (Or.inl ⟨hx.1.1, hlt⟩)
      · exact hx.2 (Or.inr ⟨hgt, hx.1.2⟩)
    exact measure_mono_null hsub (measure_singleton b)
  · have hemp : (Ioo a b ∪ Ioo b c) \ Ioo a c = ∅ := by
      ext x
      simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hnot⟩
      · exact hnot ⟨h1, lt_of_lt_of_le h2 hbc⟩
      · exact hnot ⟨lt_of_le_of_lt hab h1, h2⟩
    rw [hemp, measure_empty]

private lemma lintegral_periodic_shift {f : ℝ → ENNReal}
    (hf_per : ∀ t, f (t + 1) = f t) (c : ℝ) :
    ∫⁻ t, f (t + c) ∂μ₀ = ∫⁻ t, f t ∂μ₀ := by
  set c' : ℝ := Int.fract c
  have hc0 : 0 ≤ c' := Int.fract_nonneg c
  have hc1 : c' < 1 := Int.fract_lt_one c
  have hshift : ∀ t, f (t + c) = f (t + c') := by
    intro t
    have : t + c = (t + c') + (⌊c⌋ : ℤ) := by
      dsimp only [c']; rw [Int.fract]; ring
    rw [this, periodic_add_int hf_per]
  simp_rw [hshift]
  have hsplit1 := Ioo_ae_eq_union_Ioo (a := (0 : ℝ)) (b := 1 - c') (c := 1)
    (by linarith) (by linarith)
  have hsplit2 := Ioo_ae_eq_union_Ioo (a := (0 : ℝ)) (b := c') (c := 1)
    hc0 (le_of_lt hc1)
  have hdisj1 : Disjoint (Ioo (0 : ℝ) (1 - c')) (Ioo (1 - c') 1) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_gt h1.2 h2.1
  have hdisj2 : Disjoint (Ioo (0 : ℝ) c') (Ioo c' 1) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_gt h1.2 h2.1
  rw [setLIntegral_congr hsplit1, lintegral_union measurableSet_Ioo hdisj1,
    setLIntegral_congr hsplit2, lintegral_union measurableSet_Ioo hdisj2]
  have hpart1 : ∫⁻ t in Ioo (0 : ℝ) (1 - c'), f (t + c') = ∫⁻ u in Ioo c' 1, f u := by
    have hpre : (fun t : ℝ => t + c') ⁻¹' Ioo c' 1 = Ioo 0 (1 - c') := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hpre]
    exact (measurePreserving_add_right volume c').setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight c') f (Ioo c' 1)
  have hpart2 : ∫⁻ t in Ioo (1 - c') 1, f (t + c') = ∫⁻ u in Ioo 0 c', f u := by
    have hper : ∀ t, f (t + c') = f (t + (c' - 1)) := by
      intro t
      have := hf_per (t + (c' - 1))
      rwa [show t + (c' - 1) + 1 = t + c' by ring] at this
    simp_rw [hper]
    have hpre : (fun t : ℝ => t + (c' - 1)) ⁻¹' Ioo 0 c' = Ioo (1 - c') 1 := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hpre]
    exact (measurePreserving_add_right volume (c' - 1)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight (c' - 1)) f (Ioo 0 c')
  rw [hpart1, hpart2, add_comm]

private lemma lintegral_reflect_symm {f : ℝ → ENNReal} (hf_sym : ∀ t, f (1 - t) = f t) :
    ∫⁻ t, f t ∂μ₀ = 2 * ∫⁻ t in Ioo (0 : ℝ) (1 / 2), f t := by
  have hsplit := Ioo_ae_eq_union_Ioo (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
    (by norm_num) (by norm_num)
  have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2) 1) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_gt h1.2 h2.1
  rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo hdisj]
  have href : ∫⁻ t in Ioo (1 / 2 : ℝ) 1, f t = ∫⁻ t in Ioo (0 : ℝ) (1 / 2), f t := by
    have hmp : MeasurePreserving (fun t : ℝ => 1 - t) volume volume :=
      Measure.measurePreserving_sub_left volume 1
    have hemb : MeasurableEmbedding (fun t : ℝ => 1 - t) :=
      (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
    have hpre : (fun t : ℝ => 1 - t) ⁻¹' Ioo (0 : ℝ) (1 / 2) = Ioo (1 / 2) 1 := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h := hmp.setLIntegral_comp_preimage_emb hemb f (Ioo 0 (1 / 2))
    rw [hpre] at h
    simpa [hf_sym] using h
  rw [href, two_mul]

/-! ### Part 3: Reduction of `m(1 + X_0 + X_1 + X_2)` to `8 ∫_0^{1/2} (1/2 - t) log(2 cos(π t)) dt` -/

private lemma neg_log_le_two_div_sqrt {a : ℝ} (ha : 0 < a) :
    -Real.log a ≤ 2 * a ^ (-(1 / 2 : ℝ)) := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, Real.log_sqrt (le_of_lt ha)] at hlog
  have hpow : a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt ha), ← Real.sqrt_eq_rpow]
  rw [hpow]
  linarith

private lemma integrable_dom_half :
    IntegrableOn (fun u : ℝ => (1 / 2 - u) ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) (1 / 2)) volume := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hsub : IntervalIntegrable (fun u : ℝ => (1 / 2 - u) ^ (-(1 / 2 : ℝ))) volume 0 (1 / 2) := by
    have h := hint.comp_sub_left (1 / 2 : ℝ)
    simpa using h.symm
  have hIoc : IntegrableOn (fun u : ℝ => (1 / 2 - u) ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) (1 / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hsub
  exact hIoc.mono_set Ioo_subset_Ioc_self

private lemma integrable_log_two_cos :
    IntegrableOn (fun u : ℝ => Real.log (2 * Real.cos (Real.pi * u)))
      (Ioo (0 : ℝ) (1 / 2)) volume := by
  have hdom : IntegrableOn
      (fun u : ℝ => Real.log 4 + 2 * (1 / 2 - u) ^ (-(1 / 2 : ℝ)))
      (Ioo (0 : ℝ) (1 / 2)) volume :=
    (integrableOn_const (by simp)).add (integrable_dom_half.const_mul 2)
  refine Integrable.mono' hdom ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact Real.measurable_log.comp
      (measurable_const.mul (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hcos_ge : 2 * (1 / 2 - u) ≤ Real.cos (Real.pi * u) :=
      cos_pi_ge_two_sub (le_of_lt hu.1) (le_of_lt hu.2)
    have h2cos_ge : 4 * (1 / 2 - u) ≤ 2 * Real.cos (Real.pi * u) := by linarith
    have h2cos_pos : 0 < 2 * Real.cos (Real.pi * u) := by linarith [hu.2]
    have h2cos_le4 : 2 * Real.cos (Real.pi * u) ≤ 4 := by linarith [Real.cos_le_one (Real.pi * u)]
    have hlog_le : Real.log (2 * Real.cos (Real.pi * u)) ≤ Real.log 4 :=
      Real.log_le_log h2cos_pos h2cos_le4
    have hlog_ge : Real.log (4 * (1 / 2 - u)) ≤ Real.log (2 * Real.cos (Real.pi * u)) :=
      Real.log_le_log (by linarith [hu.2]) h2cos_ge
    rw [Real.log_mul (by norm_num) (by linarith [hu.2])] at hlog_ge
    have hneg : -Real.log (1 / 2 - u) ≤ 2 * (1 / 2 - u) ^ (-(1 / 2 : ℝ)) :=
      neg_log_le_two_div_sqrt (by linarith [hu.2])
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hrpow_nn : 0 ≤ (1 / 2 - u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hu.2]) _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith

private noncomputable def F3 (t₀ t₁ t₂ : ℝ) : ℝ :=
  Real.log ‖(1 : ℂ) + Complex.exp (2 * Real.pi * t₀ * Complex.I) +
    Complex.exp (2 * Real.pi * t₁ * Complex.I) + Complex.exp (2 * Real.pi * t₂ * Complex.I)‖

private noncomputable def H3 (t₀ t₁ t₂ : ℝ) : ℝ := Real.log 4 - F3 t₀ t₁ t₂

private noncomputable def M2 (u v : ℝ) : ℝ :=
  Real.log 4 - Real.log (max |2 * Real.cos (Real.pi * u)| |2 * Real.cos (Real.pi * v)|)

private lemma H3_nonneg (t₀ t₁ t₂ : ℝ) : 0 ≤ H3 t₀ t₁ t₂ := by
  dsimp only [H3, F3]
  set z : ℂ := (1 : ℂ) + Complex.exp (2 * Real.pi * t₀ * Complex.I) +
    Complex.exp (2 * Real.pi * t₁ * Complex.I) + Complex.exp (2 * Real.pi * t₂ * Complex.I)
  have hz_le : ‖z‖ ≤ 4 := by
    have hn : ∀ t : ℝ, ‖Complex.exp (2 * Real.pi * t * Complex.I)‖ = 1 := fun t => by
      have h := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)
      push_cast at h; exact h
    calc ‖z‖ ≤ ‖(1 : ℂ) + Complex.exp (2 * Real.pi * t₀ * Complex.I) +
          Complex.exp (2 * Real.pi * t₁ * Complex.I)‖ +
          ‖Complex.exp (2 * Real.pi * t₂ * Complex.I)‖ := norm_add_le _ _
      _ ≤ ‖(1 : ℂ) + Complex.exp (2 * Real.pi * t₀ * Complex.I)‖ +
          ‖Complex.exp (2 * Real.pi * t₁ * Complex.I)‖ + 1 := by
            rw [hn t₂]; gcongr; exact norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (2 * Real.pi * t₀ * Complex.I)‖ + 1 + 1 := by
            rw [hn t₁]; gcongr; exact norm_add_le _ _
      _ = 4 := by rw [norm_one, hn t₀]; norm_num
  by_cases hz0 : ‖z‖ = 0
  · rw [hz0, Real.log_zero, sub_zero]; exact Real.log_nonneg (by norm_num)
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
    linarith [Real.log_le_log hz_pos hz_le]

private lemma measurable_F3 : Measurable (fun p : ℝ × ℝ × ℝ => F3 p.1 p.2.1 p.2.2) := by
  have hexp_m : ∀ (g : ℝ × ℝ × ℝ → ℝ), Measurable g →
      Measurable fun p : ℝ × ℝ × ℝ => Complex.exp (2 * Real.pi * (g p : ℂ) * Complex.I) := by
    intro g hg
    exact Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hg)).mul measurable_const)
  exact Real.measurable_log.comp
    (continuous_norm.measurable.comp
      (((measurable_const.add (hexp_m (fun p => p.1) measurable_fst)).add
        (hexp_m (fun p => p.2.1) (measurable_fst.comp measurable_snd))).add
        (hexp_m (fun p => p.2.2) (measurable_snd.comp measurable_snd))))

private lemma measurable_H3 : Measurable (fun p : ℝ × ℝ × ℝ => H3 p.1 p.2.1 p.2.2) :=
  measurable_const.sub measurable_F3

private lemma lintegral_H3_inner (t₀ : ℝ) {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1) (hφ_ne : φ ≠ 1 / 2) :
    ∫⁻ t₁, ENNReal.ofReal (H3 t₀ t₁ (φ + t₁)) ∂μ₀ = ENNReal.ofReal (M2 t₀ φ) := by
  set a : ℂ := 1 + Complex.exp (2 * Real.pi * φ * Complex.I)
  set b : ℂ := 1 + Complex.exp (2 * Real.pi * t₀ * Complex.I)
  have ha_norm : ‖a‖ = |2 * Real.cos (Real.pi * φ)| := norm_one_add_exp_two_pi_mul_I φ
  have hb_norm : ‖b‖ = |2 * Real.cos (Real.pi * t₀)| := norm_one_add_exp_two_pi_mul_I t₀
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hcos0 : Real.cos (Real.pi * φ) = 0 := by
      have : |2 * Real.cos (Real.pi * φ)| = 0 := by rw [← ha_norm, ha0, norm_zero]
      have : 2 * Real.cos (Real.pi * φ) = 0 := abs_eq_zero.mp this
      linarith
    rcases lt_or_gt_of_ne hφ_ne with hlt | hgt
    · have hpos : 0 < Real.cos (Real.pi * φ) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hφ.1], by nlinarith [Real.pi_pos]⟩
      linarith
    · have hneg : Real.cos (Real.pi * φ) < 0 := by
        have : Real.cos (Real.pi * φ) = -Real.cos (Real.pi * (1 - φ)) := by
          rw [show Real.pi * (1 - φ) = Real.pi - Real.pi * φ by ring, Real.cos_pi_sub]; ring
        rw [this]
        have hpos : 0 < Real.cos (Real.pi * (1 - φ)) :=
          Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hφ.2], by nlinarith [Real.pi_pos]⟩
        linarith
      linarith
  have hfun_eq : (fun t₁ : ℝ => H3 t₀ t₁ (φ + t₁)) =
      fun t₁ : ℝ => Real.log 4 - Real.log ‖a * Complex.exp (2 * Real.pi * t₁ * Complex.I) + b‖ := by
    funext t₁
    dsimp only [H3, F3, a, b]
    have hsum : (1 : ℂ) + Complex.exp (2 * Real.pi * t₀ * Complex.I) +
        Complex.exp (2 * Real.pi * t₁ * Complex.I) +
        Complex.exp (2 * Real.pi * ((φ + t₁ : ℝ) : ℂ) * Complex.I) =
        (1 + Complex.exp (2 * Real.pi * φ * Complex.I)) *
          Complex.exp (2 * Real.pi * t₁ * Complex.I) +
        (1 + Complex.exp (2 * Real.pi * t₀ * Complex.I)) := by
      rw [show (2 : ℂ) * Real.pi * ((φ + t₁ : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * φ * Complex.I + 2 * Real.pi * t₁ * Complex.I by push_cast; ring,
        Complex.exp_add]
      ring
    rw [hsum]
  have hint_t1 : Integrable (fun t₁ => H3 t₀ t₁ (φ + t₁)) μ₀ := by
    rw [hfun_eq]
    have hi1 : Integrable (fun _ : ℝ => Real.log 4) μ₀ := integrable_const _
    have hi2 : Integrable
        (fun t₁ : ℝ => Real.log ‖a * Complex.exp (2 * Real.pi * t₁ * Complex.I) + b‖) μ₀ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_log_norm_linear_unit a b)).mono_set Ioo_subset_Ioc_self
    exact hi1.sub hi2
  have hnn_t1 : 0 ≤ᵐ[μ₀] fun t₁ => H3 t₀ t₁ (φ + t₁) :=
    ae_of_all _ fun t₁ => H3_nonneg t₀ t₁ (φ + t₁)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_t1 hnn_t1,
    integral_μ₀_eq_intervalIntegral, hfun_eq,
    intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_log_norm_linear_unit a b),
    intervalIntegral.integral_const, sub_zero, one_smul, integral_log_norm_linear_unit ha_ne b,
    ha_norm, hb_norm, max_comm]
  rfl

private lemma measurable_H3_comp {α : Type*} [MeasurableSpace α] {f₀ f₁ f₂ : α → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun a => ENNReal.ofReal (H3 (f₀ a) (f₁ a) (f₂ a))) := by
  have hexp : ∀ {g : α → ℝ}, Measurable g →
      Measurable fun a => Complex.exp (2 * Real.pi * (g a : ℂ) * Complex.I) := fun hg =>
    Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hg)).mul measurable_const)
  have hF : Measurable fun a => F3 (f₀ a) (f₁ a) (f₂ a) :=
    Real.measurable_log.comp (continuous_norm.measurable.comp
      (((measurable_const.add (hexp hf₀)).add (hexp hf₁)).add (hexp hf₂)))
  exact ENNReal.measurable_ofReal.comp (measurable_const.sub hF)

private lemma lintegral_H3_t0 (t₀ : ℝ) :
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (H3 t₀ q.1 q.2) ∂(μ₀.prod μ₀) =
      ∫⁻ φ, ENNReal.ofReal (M2 t₀ φ) ∂μ₀ := by
  have hmeas_t0 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (H3 t₀ q.1 q.2)) :=
    measurable_H3_comp measurable_const measurable_fst measurable_snd
  rw [lintegral_prod (f := fun q : ℝ × ℝ => ENNReal.ofReal (H3 t₀ q.1 q.2)) hmeas_t0.aemeasurable]
  have hshift_t1 : ∀ t₁ : ℝ, ∫⁻ t₂, ENNReal.ofReal (H3 t₀ t₁ t₂) ∂μ₀ =
      ∫⁻ φ, ENNReal.ofReal (H3 t₀ t₁ (φ + t₁)) ∂μ₀ := by
    intro t₁
    symm
    refine lintegral_periodic_shift (f := fun t => ENNReal.ofReal (H3 t₀ t₁ t)) (fun t => ?_) t₁
    dsimp only [H3, F3]
    have hexp1 : Complex.exp (2 * Real.pi * ((t + 1 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * Real.pi * (t : ℂ) * Complex.I) := by
      rw [show (2 : ℂ) * Real.pi * ((t + 1 : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp1]
  simp_rw [hshift_t1]
  have hmeas_swap : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (H3 t₀ q.1 (q.2 + q.1))) :=
    measurable_H3_comp measurable_const measurable_fst (measurable_snd.add measurable_fst)
  rw [lintegral_lintegral_swap (f := fun t₁ φ : ℝ => ENNReal.ofReal (H3 t₀ t₁ (φ + t₁)))
    hmeas_swap.aemeasurable]
  refine lintegral_congr_ae ?_
  have hne_half : ∀ᵐ φ : ℝ ∂μ₀, φ ∈ Ioo (0 : ℝ) 1 ∧ φ ≠ 1 / 2 := by
    have h1 : ∀ᵐ φ : ℝ ∂μ₀, φ ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    have h2 : ∀ᵐ φ : ℝ ∂μ₀, φ ≠ 1 / 2 := by
      rw [ae_iff]
      have hset : {a : ℝ | ¬ a ≠ 1 / 2} = {1 / 2} := by ext x; simp
      rw [hset]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton _)) bot_le
    exact h1.and h2
  filter_upwards [hne_half] with φ ⟨hφ, hφ_ne⟩
  exact lintegral_H3_inner t₀ hφ hφ_ne

private lemma lintegral_H3_eq_M2 :
    ∫⁻ p : ℝ × ℝ × ℝ, ENNReal.ofReal (H3 p.1 p.2.1 p.2.2) ∂(μ₀.prod (μ₀.prod μ₀)) =
      ∫⁻ t₀, ∫⁻ φ, ENNReal.ofReal (M2 t₀ φ) ∂μ₀ ∂μ₀ := by
  have hmeas3 : Measurable (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (H3 p.1 p.2.1 p.2.2)) :=
    measurable_H3_comp measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)
  rw [lintegral_prod (f := fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (H3 p.1 p.2.1 p.2.2))
    hmeas3.aemeasurable]
  exact lintegral_congr lintegral_H3_t0

private lemma lintegral_M2_eq_1d :
    ∫⁻ t₀, ∫⁻ φ, ENNReal.ofReal (M2 t₀ φ) ∂μ₀ ∂μ₀ =
      8 * ∫⁻ u in Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal ((1 / 2 - u) * (Real.log 4 - Real.log (2 * Real.cos (Real.pi * u)))) := by
  have hM2_sym1 : ∀ u v, M2 (1 - u) v = M2 u v := by
    intro u v; dsimp only [M2]
    rw [show Real.pi * (1 - u) = Real.pi - Real.pi * u by ring, Real.cos_pi_sub, mul_neg, abs_neg]
  have hM2_sym2 : ∀ u v, M2 u (1 - v) = M2 u v := by
    intro u v; dsimp only [M2]
    rw [show Real.pi * (1 - v) = Real.pi - Real.pi * v by ring, Real.cos_pi_sub, mul_neg, abs_neg]
  have h1 : ∀ t₀, ∫⁻ φ, ENNReal.ofReal (M2 t₀ φ) ∂μ₀ =
      2 * ∫⁻ v in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (M2 t₀ v) := fun t₀ =>
    lintegral_reflect_symm (fun v => by rw [hM2_sym2])
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  have h2 : ∫⁻ t₀, (∫⁻ v in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (M2 t₀ v)) ∂μ₀ =
      2 * ∫⁻ u in Ioo (0 : ℝ) (1 / 2),
        (∫⁻ v in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (M2 u v)) :=
    lintegral_reflect_symm (f := fun u => ∫⁻ v in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (M2 u v))
      (fun u => by simp_rw [hM2_sym1])
  rw [h2, ← mul_assoc]
  have htri : ∫⁻ u in Ioo (0 : ℝ) (1 / 2),
      (∫⁻ v in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (M2 u v)) =
      2 * ∫⁻ u in Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal ((1 / 2 - u) * (Real.log 4 - Real.log (2 * Real.cos (Real.pi * u)))) := by
    let μh : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (1 / 2))
    have hM2_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (M2 p.1 p.2)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.measurable_log.comp
        ((continuous_abs.measurable.comp (measurable_const.mul (Real.continuous_cos.measurable.comp
          (measurable_const.mul measurable_fst)))).max
        (continuous_abs.measurable.comp (measurable_const.mul (Real.continuous_cos.measurable.comp
          (measurable_const.mul measurable_snd)))))))
    have hsplit_v : ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
        ∫⁻ v in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (M2 u v) =
          (∫⁻ v in Ioo (0 : ℝ) u, ENNReal.ofReal (M2 u v)) +
          (∫⁻ v in Ioo u (1 / 2), ENNReal.ofReal (M2 u v)) := by
      intro u hu
      have hset := Ioo_ae_eq_union_Ioo (le_of_lt hu.1) (le_of_lt hu.2)
      have hdisj : Disjoint (Ioo (0 : ℝ) u) (Ioo u (1 / 2)) :=
        Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_gt h1.2 h2.1
      rw [setLIntegral_congr hset, lintegral_union measurableSet_Ioo hdisj]
    have hM2_le : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), ∀ v ∈ Ioo u (1 / 2),
        M2 u v = Real.log 4 - Real.log (2 * Real.cos (Real.pi * u)) := by
      intro u hu v hv
      dsimp only [M2]
      have hcu : 0 < Real.cos (Real.pi * u) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
      have hcv : 0 < Real.cos (Real.pi * v) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hu.1, hv.1], by nlinarith [Real.pi_pos, hv.2]⟩
      have hcos_le : Real.cos (Real.pi * v) ≤ Real.cos (Real.pi * u) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
          ⟨by nlinarith [Real.pi_pos, hu.1, hv.1], by nlinarith [Real.pi_pos, hv.2]⟩
          (mul_le_mul_of_nonneg_left (le_of_lt hv.1) (le_of_lt Real.pi_pos))
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith), max_eq_left (by linarith)]
    have hupper : ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
        ∫⁻ v in Ioo u (1 / 2), ENNReal.ofReal (M2 u v) =
          ENNReal.ofReal ((1 / 2 - u) * (Real.log 4 - Real.log (2 * Real.cos (Real.pi * u)))) := by
      intro u hu
      have hae : (fun v => ENNReal.ofReal (M2 u v)) =ᵐ[volume.restrict (Ioo u (1 / 2))]
          fun _ => ENNReal.ofReal (Real.log 4 - Real.log (2 * Real.cos (Real.pi * u))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        rw [hM2_le u hu v hv]
      rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [mul_comm, ← ENNReal.ofReal_mul (by linarith [hu.2])]
    have hlo_ind : ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
        ∫⁻ v in Ioo (0 : ℝ) u, ENNReal.ofReal (M2 u v) =
        ∫⁻ v, (Set.indicator {p : ℝ × ℝ | p.2 < p.1}
          (fun p => ENNReal.ofReal (M2 p.1 p.2)) (u, v)) ∂μh := by
      intro u hu
      have hpre : {v : ℝ | v < u} ∩ Ioo (0 : ℝ) (1 / 2) = Ioo 0 u := by
        ext v; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, lt_trans h2 hu.2⟩⟩
      have heq : ∀ v : ℝ, Set.indicator {p : ℝ × ℝ | p.2 < p.1}
          (fun p => ENNReal.ofReal (M2 p.1 p.2)) (u, v) =
          Set.indicator {v : ℝ | v < u} (fun v => ENNReal.ofReal (M2 u v)) v := by
        intro v; simp [Set.indicator]
      simp_rw [heq]
      have hms : MeasurableSet {v : ℝ | v < u} := measurableSet_Iio
      rw [lintegral_indicator hms, Measure.restrict_restrict hms, hpre]
    have hlower_eq_upper :
        ∫⁻ u in Ioo (0 : ℝ) (1 / 2), ∫⁻ v in Ioo (0 : ℝ) u, ENNReal.ofReal (M2 u v) =
        ∫⁻ u in Ioo (0 : ℝ) (1 / 2), ∫⁻ v in Ioo u (1 / 2), ENNReal.ofReal (M2 u v) := by
      have hae1 : (fun u => ∫⁻ v in Ioo (0 : ℝ) u, ENNReal.ofReal (M2 u v)) =ᵐ[μh]
          fun u => ∫⁻ v, Set.indicator {p : ℝ × ℝ | p.2 < p.1}
            (fun p => ENNReal.ofReal (M2 p.1 p.2)) (u, v) ∂μh := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact hlo_ind u hu
      have hae2 : (fun v => ∫⁻ u in Ioo v (1 / 2), ENNReal.ofReal (M2 v u)) =ᵐ[μh]
          fun v => ∫⁻ u, Set.indicator {p : ℝ × ℝ | p.2 < p.1}
            (fun p => ENNReal.ofReal (M2 p.1 p.2)) (u, v) ∂μh := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        have hsym : ∀ u, M2 v u = M2 u v := fun u => by dsimp only [M2]; rw [max_comm]
        simp_rw [hsym]
        have hpre : {u : ℝ | v < u} ∩ Ioo (0 : ℝ) (1 / 2) = Ioo v (1 / 2) := by
          ext u; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo]
          exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, lt_trans hv.1 h1, h2⟩⟩
        have heq : ∀ u : ℝ, Set.indicator {p : ℝ × ℝ | p.2 < p.1}
            (fun p => ENNReal.ofReal (M2 p.1 p.2)) (u, v) =
            Set.indicator {u : ℝ | v < u} (fun u => ENNReal.ofReal (M2 u v)) u := by
          intro u; simp [Set.indicator]
        simp_rw [heq]
        have hms : MeasurableSet {u : ℝ | v < u} := measurableSet_Ioi
        rw [lintegral_indicator hms, Measure.restrict_restrict hms, hpre]
      have hswap_meas : AEMeasurable
          (Function.uncurry fun u v : ℝ => Set.indicator {p : ℝ × ℝ | p.2 < p.1}
            (fun p => ENNReal.ofReal (M2 p.1 p.2)) (u, v)) (μh.prod μh) :=
        (hM2_meas.indicator (measurableSet_lt measurable_snd measurable_fst)).aemeasurable
      rw [lintegral_congr_ae hae1, lintegral_lintegral_swap hswap_meas, ← lintegral_congr_ae hae2]
    have hmeas_lo : AEMeasurable
        (fun u => ∫⁻ v in Ioo (0 : ℝ) u, ENNReal.ofReal (M2 u v)) μh := by
      have hae1 : (fun u => ∫⁻ v in Ioo (0 : ℝ) u, ENNReal.ofReal (M2 u v)) =ᵐ[μh]
          fun u => ∫⁻ v, Set.indicator {p : ℝ × ℝ | p.2 < p.1}
            (fun p => ENNReal.ofReal (M2 p.1 p.2)) (u, v) ∂μh := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact hlo_ind u hu
      exact (Measurable.lintegral_prod_right'
        (hM2_meas.indicator (measurableSet_lt measurable_snd measurable_fst))).aemeasurable.congr
        hae1.symm
    have hcongr : (fun u => ∫⁻ v in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (M2 u v)) =ᵐ[μh]
        fun u => (∫⁻ v in Ioo (0 : ℝ) u, ENNReal.ofReal (M2 u v)) +
          (∫⁻ v in Ioo u (1 / 2), ENNReal.ofReal (M2 u v)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact hsplit_v u hu
    change ∫⁻ u, (∫⁻ v in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (M2 u v)) ∂μh = _
    rw [lintegral_congr_ae hcongr, lintegral_add_left' hmeas_lo, hlower_eq_upper, ← two_mul]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hupper u hu
  rw [htri, ← mul_assoc]
  norm_num

private lemma logMahlerMeasure_linear3_eq_1d :
    logMahlerMeasure
        (1 + MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) =
      8 * ∫ u in (0 : ℝ)..(1 / 2), (1 / 2 - u) * Real.log (2 * Real.cos (Real.pi * u)) := by
  let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))
  have he3_apply : ∀ θ : Fin 3 → ℝ, e3 θ = (θ 0, (θ 1, θ 2)) := by
    intro θ; rfl
  have he3_mp : MeasurePreserving e3 volume volume :=
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have he3_eval : ∀ θ : Fin 3 → ℝ,
      Real.log ‖eval (torusPoint θ)
        (1 + MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ)‖ =
      F3 (e3 θ).1 (e3 θ).2.1 (e3 θ).2.2 := by
    intro θ
    rw [he3_apply]
    simp only [map_add, map_one, eval_X, torusPoint, F3]
  have he3_pre : e3 ⁻¹' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) =
      Set.Icc (0 : Fin 3 → ℝ) 1 := by
    ext θ
    simp only [mem_preimage, he3_apply, mem_prod, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    constructor
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      exact ⟨fun i => by fin_cases i <;> assumption, fun i => by fin_cases i <;> assumption⟩
    · rintro ⟨ha, hb⟩
      exact ⟨⟨ha 0, hb 0⟩, ⟨ha 1, hb 1⟩, ⟨ha 2, hb 2⟩⟩
  have hμ₀_Icc : volume.restrict (Icc (0 : ℝ) 1) = μ₀ :=
    (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
  have hint_1d : IntegrableOn
      (fun u : ℝ => (1 / 2 - u) * (Real.log 4 - Real.log (2 * Real.cos (Real.pi * u))))
      (Ioo (0 : ℝ) (1 / 2)) volume := by
    have hlog_int := (integrableOn_const (C := Real.log 4) (by simp)).sub integrable_log_two_cos
    refine Integrable.mono' hlog_int.norm ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (measurable_const.sub measurable_id).mul (measurable_const.sub
        (Real.measurable_log.comp (measurable_const.mul
          (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)))))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h1 : |1 / 2 - u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) h1
  have h1d_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))]
      fun u : ℝ => (1 / 2 - u) * (Real.log 4 - Real.log (2 * Real.cos (Real.pi * u))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hcu : 0 < 2 * Real.cos (Real.pi * u) := by
      have hpos : 0 < Real.cos (Real.pi * u) := Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
      linarith
    have hle : Real.log (2 * Real.cos (Real.pi * u)) ≤ Real.log 4 :=
      Real.log_le_log hcu (by linarith [Real.cos_le_one (Real.pi * u)])
    exact mul_nonneg (by linarith [hu.2]) (by linarith)
  have hlin_val : ∫⁻ p : ℝ × ℝ × ℝ, ENNReal.ofReal (H3 p.1 p.2.1 p.2.2) ∂(μ₀.prod (μ₀.prod μ₀)) =
      ENNReal.ofReal (8 * ∫ u in (0 : ℝ)..(1 / 2),
        (1 / 2 - u) * (Real.log 4 - Real.log (2 * Real.cos (Real.pi * u)))) := by
    rw [lintegral_H3_eq_M2, lintegral_M2_eq_1d,
      ← ofReal_integral_eq_lintegral_ofReal hint_1d h1d_nn,
      ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hH_nn3 : 0 ≤ᵐ[μ₀.prod (μ₀.prod μ₀)] fun p : ℝ × ℝ × ℝ => H3 p.1 p.2.1 p.2.2 :=
    ae_of_all _ fun p => H3_nonneg p.1 p.2.1 p.2.2
  have hH_int3 : Integrable (fun p : ℝ × ℝ × ℝ => H3 p.1 p.2.1 p.2.2) (μ₀.prod (μ₀.prod μ₀)) := by
    refine ⟨measurable_H3.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hH_nn3, hlin_val]
    exact ENNReal.ofReal_lt_top
  have hH_bochner : ∫ p : ℝ × ℝ × ℝ, H3 p.1 p.2.1 p.2.2 ∂(μ₀.prod (μ₀.prod μ₀)) =
      8 * ∫ u in (0 : ℝ)..(1 / 2),
        (1 / 2 - u) * (Real.log 4 - Real.log (2 * Real.cos (Real.pi * u))) := by
    have hof := ofReal_integral_eq_lintegral_ofReal hH_int3 hH_nn3
    rw [hlin_val] at hof
    have h1 : 0 ≤ ∫ p : ℝ × ℝ × ℝ, H3 p.1 p.2.1 p.2.2 ∂(μ₀.prod (μ₀.prod μ₀)) :=
      integral_nonneg fun p => H3_nonneg p.1 p.2.1 p.2.2
    have h2 : 0 ≤ 8 * ∫ u in (0 : ℝ)..(1 / 2),
        (1 / 2 - u) * (Real.log 4 - Real.log (2 * Real.cos (Real.pi * u))) := by
      rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact mul_nonneg (by norm_num) (integral_nonneg_of_ae h1d_nn)
    exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).mp hof
  have hF_int3 : Integrable (fun p : ℝ × ℝ × ℝ => F3 p.1 p.2.1 p.2.2) (μ₀.prod (μ₀.prod μ₀)) := by
    have hconst : Integrable (fun _ : ℝ × ℝ × ℝ => Real.log 4) (μ₀.prod (μ₀.prod μ₀)) :=
      integrable_const _
    exact (hconst.sub hH_int3).congr (ae_of_all _ fun p => by simp only [Pi.sub_apply, H3]; ring)
  have hF_bochner : ∫ p : ℝ × ℝ × ℝ, F3 p.1 p.2.1 p.2.2 ∂(μ₀.prod (μ₀.prod μ₀)) =
      8 * ∫ u in (0 : ℝ)..(1 / 2), (1 / 2 - u) * Real.log (2 * Real.cos (Real.pi * u)) := by
    have hconst_int : ∫ _ : ℝ × ℝ × ℝ, Real.log 4 ∂(μ₀.prod (μ₀.prod μ₀)) = Real.log 4 := by
      rw [integral_const, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
        ← Set.univ_prod_univ, Measure.prod_prod]
      simp [μ₀, Real.volume_Ioo]
    have hdiff : ∫ p : ℝ × ℝ × ℝ, H3 p.1 p.2.1 p.2.2 ∂(μ₀.prod (μ₀.prod μ₀)) =
        Real.log 4 - ∫ p : ℝ × ℝ × ℝ, F3 p.1 p.2.1 p.2.2 ∂(μ₀.prod (μ₀.prod μ₀)) := by
      dsimp only [H3]
      rw [integral_sub (integrable_const _) hF_int3, hconst_int]
    have hsplit_1d : ∫ u in (0 : ℝ)..(1 / 2),
        (1 / 2 - u) * (Real.log 4 - Real.log (2 * Real.cos (Real.pi * u))) =
        Real.log 4 / 8 -
          ∫ u in (0 : ℝ)..(1 / 2), (1 / 2 - u) * Real.log (2 * Real.cos (Real.pi * u)) := by
      have hi_a : IntervalIntegrable (fun u : ℝ => (1 / 2 - u) * Real.log 4) volume 0 (1 / 2) :=
        ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _
      have hi_b : IntervalIntegrable
          (fun u : ℝ => (1 / 2 - u) * Real.log (2 * Real.cos (Real.pi * u))) volume 0 (1 / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
        refine Integrable.mono' integrable_log_two_cos.norm ?_ ?_
        · refine Measurable.aestronglyMeasurable ?_
          exact (measurable_const.sub measurable_id).mul (Real.measurable_log.comp
            (measurable_const.mul (Real.continuous_cos.measurable.comp
              (measurable_const.mul measurable_id))))
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have h1 : |1 / 2 - u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) h1
      have heq : (fun u : ℝ => (1 / 2 - u) * (Real.log 4 - Real.log (2 * Real.cos (Real.pi * u)))) =
          fun u => (1 / 2 - u) * Real.log 4 - (1 / 2 - u) * Real.log (2 * Real.cos (Real.pi * u)) := by
        funext u; ring
      rw [heq, intervalIntegral.integral_sub hi_a hi_b, intervalIntegral.integral_mul_const]
      have hlin : ∫ u in (0 : ℝ)..(1 / 2), (1 / 2 - u) = 1 / 8 := by
        have h1 : IntervalIntegrable (fun u : ℝ => u) volume (0 : ℝ) (1 / 2) :=
          continuous_id.intervalIntegrable _ _
        rw [intervalIntegral.integral_sub intervalIntegrable_const h1,
          intervalIntegral.integral_const, integral_id]
        norm_num
      rw [hlin]
      ring
    linarith [hdiff, hH_bochner, hsplit_1d]
  unfold logMahlerMeasure
  simp_rw [he3_eval, ← he3_pre]
  rw [he3_mp.setIntegral_preimage_emb e3.measurableEmbedding
    (fun p : ℝ × ℝ × ℝ => F3 p.1 p.2.1 p.2.2)
    (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))]
  have hmeas_eq : (volume : Measure (ℝ × ℝ × ℝ)).restrict
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) = μ₀.prod (μ₀.prod μ₀) := by
    rw [← hμ₀_Icc, Measure.prod_restrict, Measure.prod_restrict]
    rfl
  change ∫ p, F3 p.1 p.2.1 p.2.2 ∂((volume : Measure (ℝ × ℝ × ℝ)).restrict _) = _
  rw [hmeas_eq, hF_bochner]

/-! ### Part 4: Power series evaluation and limit `r → 1⁻` -/

private lemma integral_half_sub_mul_cos (n : ℕ) (hn : 1 ≤ n) :
    ∫ u in (0 : ℝ)..(1 / 2), (1 / 2 - u) * Real.cos (2 * Real.pi * (n : ℝ) * u) =
      (1 - (-1 : ℝ) ^ n) / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by
  set ω : ℝ := 2 * Real.pi * (n : ℝ)
  have hω_pos : 0 < ω := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [ω]; positivity
  have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
  let G : ℝ → ℝ := fun u =>
    (1 / 2 - u) * Real.sin (ω * u) / ω - Real.cos (ω * u) / ω ^ 2
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt G ((1 / 2 - u) * Real.cos (ω * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ => 1 / 2 - t) (-1) u :=
      ((hasDerivAt_const u (1 / 2 : ℝ)).fun_sub (hasDerivAt_id u)).congr_deriv (by ring)
    have harg : HasDerivAt (fun t : ℝ => ω * t) ω u := by
      simpa using (hasDerivAt_id u).const_mul ω
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * u) * ω) u :=
      harg.sin
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (ω * t)) (-Real.sin (ω * u) * ω) u :=
      harg.cos
    have h1 := (hlin.mul hsin).div_const ω
    have h2 := hcos.div_const (ω ^ 2)
    refine (h1.fun_sub h2).congr_deriv ?_
    field_simp [hω_ne]
    ring
  have hcont : Continuous (fun u : ℝ => (1 / 2 - u) * Real.cos (ω * u)) :=
    (continuous_const.sub continuous_id).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  change ∫ u in (0 : ℝ)..(1 / 2), (1 / 2 - u) * Real.cos (ω * u) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hω_half : ω * (1 / 2) = (n : ℝ) * Real.pi := by dsimp only [ω]; ring
  simp only [G, hω_half, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, zero_div, sub_zero,
    Real.sin_zero, Real.cos_zero]
  dsimp only [ω]
  field_simp [ne_of_gt Real.pi_pos, (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  ring

private lemma hasSum_log_norm_one_add_r_exp {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (u : ℝ) :
    HasSum (fun n : ℕ =>
      (-1 : ℝ) ^ (n + 1) * r ^ n * Real.cos (2 * Real.pi * (n : ℝ) * u) / (n : ℝ))
      (Real.log ‖(1 : ℂ) + (r : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)‖) := by
  set z : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0)]
    have he : ‖Complex.exp (2 * Real.pi * u * Complex.I)‖ = 1 := by
      have h := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * u)
      push_cast at h; exact h
    rw [he, mul_one]
    exact hr1
  have hC := Complex.hasSum_taylorSeries_log hz_norm
  have hRe := Complex.reCLM.hasSum hC
  rw [Complex.reCLM_apply, Complex.log_re] at hRe
  refine hRe.congr_fun fun n => ?_
  rw [Complex.reCLM_apply]
  dsimp only [z]
  have hpow : ((r : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)) ^ n =
      ((r ^ n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (n : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
    congr 2
    push_cast
    ring
  rw [hpow, show (-1 : ℂ) ^ (n + 1) = (((-1 : ℝ) ^ (n + 1) : ℝ) : ℂ) by push_cast; rfl]
  rw [show (((-1 : ℝ) ^ (n + 1) : ℝ) : ℂ) *
      (((r ^ n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (n : ℝ) * u : ℝ) : ℂ) * Complex.I)) / (n : ℂ) =
      (((((-1 : ℝ) ^ (n + 1) * r ^ n / (n : ℝ) : ℝ) : ℂ)) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * u : ℝ) : ℂ) * Complex.I)) by push_cast; ring]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  ring

private lemma integral_r_eq_tsum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    8 * ∫ u in (0 : ℝ)..(1 / 2),
        (1 / 2 - u) * Real.log ‖(1 : ℂ) + (r : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)‖ =
      ∑' n : ℕ, if n % 2 = 1 then (4 / Real.pi ^ 2) * (r ^ n / (n : ℝ) ^ 3) else 0 := by
  let F : ℕ → ℝ → ℝ := fun n u =>
    8 * (1 / 2 - u) * ((-1 : ℝ) ^ (n + 1) * r ^ n * Real.cos (2 * Real.pi * (n : ℝ) * u) / (n : ℝ))
  let f : ℝ → ℝ := fun u =>
    8 * (1 / 2 - u) * Real.log ‖(1 : ℂ) + (r : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)‖
  let bound : ℕ → ℝ → ℝ := fun n _ => 4 * r ^ n
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioo (0 : ℝ) (1 / 2))) := fun n => by
    refine Continuous.aestronglyMeasurable ?_
    exact (continuous_const.mul (continuous_const.sub continuous_id)).mul
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const _)
  have hF_bd : ∀ n, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) (1 / 2))), ‖F n u‖ ≤ bound n u := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (pow_pos hr0 n), abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (by linarith [hu.2] : 0 < 1 / 2 - u), Nat.abs_cast]
    have h1 : 8 * (1 / 2 - u) ≤ 4 := by linarith [hu.1]
    have h2 : r ^ n * |Real.cos (2 * Real.pi * (n : ℝ) * u)| / (n : ℝ) ≤ r ^ n := by
      rcases n with _ | m
      · simp [pow_zero]
      · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hcos : |Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u)| ≤ 1 := abs_cos_le_one _
        calc r ^ (m + 1) * |Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u)| / ((m + 1 : ℕ) : ℝ)
            ≤ r ^ (m + 1) * 1 / 1 :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hcos (pow_nonneg (le_of_lt hr0) _)) zero_lt_one hm1
          _ = r ^ (m + 1) := by ring
    exact mul_le_mul h1 h2 (by positivity) (by norm_num)
  have hbd_sum : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) (1 / 2))), Summable fun n => bound n u :=
    ae_of_all _ fun _ => (summable_geometric_of_lt_one (le_of_lt hr0) hr1).mul_left 4
  have hbd_int : Integrable (fun u => ∑' n, bound n u) (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
    integrableOn_const (C := ∑' n : ℕ, 4 * r ^ n) (by simp)
  have hhasSum : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) (1 / 2))), HasSum (fun n => F n u) (f u) :=
    ae_of_all _ fun u => (hasSum_log_norm_one_add_r_exp hr0 hr1 u).mul_left (8 * (1 / 2 - u))
  have hsum_int := hasSum_integral_of_dominated_convergence bound hF_meas hF_bd hbd_sum hbd_int hhasSum
  have hlhs : ∫ u in Ioo (0 : ℝ) (1 / 2), f u = 8 * ∫ u in (0 : ℝ)..(1 / 2),
      (1 / 2 - u) * Real.log ‖(1 : ℂ) + (r : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)‖ := by
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hmul : f = fun u : ℝ => 8 * ((1 / 2 - u) *
        Real.log ‖(1 : ℂ) + (r : ℂ) * Complex.exp (2 * Real.pi * (u : ℂ) * Complex.I)‖) := by
      funext u; dsimp only [f]; ring
    rw [hmul, integral_const_mul]
  rw [← hlhs, ← hsum_int.tsum_eq]
  refine tsum_congr fun n => ?_
  dsimp only [F]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rcases n with _ | m
  · simp
  · have hn1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hrew : (fun u : ℝ =>
        8 * (1 / 2 - u) *
          ((-1 : ℝ) ^ (m + 1 + 1) * r ^ (m + 1) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) /
            ((m + 1 : ℕ) : ℝ))) =
        fun u => (8 * (-1 : ℝ) ^ (m + 1 + 1) * r ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          ((1 / 2 - u) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u)) := by
      funext u; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_half_sub_mul_cos (m + 1) hn1]
    by_cases hodd : (m + 1) % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hpow1 : (-1 : ℝ) ^ (m + 1) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
      have hpow2 : (-1 : ℝ) ^ (m + 1 + 1) = 1 := by rw [pow_succ, hpow1]; norm_num
      rw [hpow1, hpow2]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpi, hm_ne]
      ring
    · simp only [hodd, ↓reduceIte]
      have heven : Even (m + 1) := Nat.even_iff.mpr (by omega)
      have hpow1 : (-1 : ℝ) ^ (m + 1) = 1 := Even.neg_one_pow heven
      rw [hpow1]
      ring

private lemma odd_tsum_zeta3 :
    (∑' n : ℕ, if n % 2 = 1 then (4 / Real.pi ^ 2) * (1 / (n : ℝ) ^ 3) else 0) =
      7 / (2 * Real.pi ^ 2) * (riemannZeta 3).re := by
  have hsum3 : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hzeta : (riemannZeta 3).re = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 := by
    have hre : (1 : ℝ) < (3 : ℂ).re := by norm_num
    rw [zeta_eq_tsum_one_div_nat_cpow hre]
    have hsumC : Summable fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (3 : ℂ) := by
      have h := Complex.ofRealCLM.summable hsum3
      refine h.congr fun n => ?_
      rw [Complex.ofRealCLM_apply, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast; rfl
    have hre_tsum := Complex.reCLM.map_tsum hsumC
    rw [Complex.reCLM_apply] at hre_tsum
    rw [hre_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.reCLM_apply, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have : (1 : ℂ) / (n : ℂ) ^ (3 : ℕ) = (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hsum_odd : Summable fun n : ℕ => if n % 2 = 1 then (1 : ℝ) / (n : ℝ) ^ 3 else 0 :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; positivity]) hsum3
  have hsum_even : Summable fun n : ℕ => if n % 2 = 0 then (1 : ℝ) / (n : ℝ) ^ 3 else 0 :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; positivity]) hsum3
  have hsplit : (∑' n : ℕ, if n % 2 = 0 then (1 : ℝ) / (n : ℝ) ^ 3 else 0) +
      (∑' n : ℕ, if n % 2 = 1 then (1 : ℝ) / (n : ℝ) ^ 3 else 0) =
      ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 := by
    rw [← hsum_even.tsum_add hsum_odd]
    refine tsum_congr fun n => ?_
    by_cases he : n % 2 = 0
    · simp [he]
    · have ho : n % 2 = 1 := by omega
      simp [ho]
  have heven_val : (∑' n : ℕ, if n % 2 = 0 then (1 : ℝ) / (n : ℝ) ^ 3 else 0) =
      (1 / 8 : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
    have hsupp : Function.support (fun n : ℕ => if n % 2 = 0 then (1 : ℝ) / (n : ℝ) ^ 3 else 0) ⊆
        Set.range (fun k : ℕ => 2 * k) := by
      intro n hn
      simp only [Function.mem_support] at hn
      by_cases he : n % 2 = 0
      · exact ⟨n / 2, by dsimp only; omega⟩
      · simp [he] at hn
    rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have he : (2 * k) % 2 = 0 := by omega
    simp only [he, ↓reduceIte]
    push_cast
    ring
  have hodd_val : (∑' n : ℕ, if n % 2 = 1 then (1 : ℝ) / (n : ℝ) ^ 3 else 0) =
      (7 / 8 : ℝ) * (riemannZeta 3).re := by
    rw [hzeta]; linarith [hsplit, heven_val]
  have hfactor : (fun n : ℕ => if n % 2 = 1 then (4 / Real.pi ^ 2) * (1 / (n : ℝ) ^ 3) else 0) =
      fun n : ℕ => (4 / Real.pi ^ 2) * (if n % 2 = 1 then (1 : ℝ) / (n : ℝ) ^ 3 else 0) := by
    funext n; split_ifs <;> ring
  rw [hfactor, tsum_mul_left, hodd_val]
  ring

private lemma integral_1d_eq_smyth :
    8 * ∫ u in (0 : ℝ)..(1 / 2), (1 / 2 - u) * Real.log (2 * Real.cos (Real.pi * u)) =
      7 / (2 * Real.pi ^ 2) * (riemannZeta 3).re := by
  let r : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
  have hr_ge : ∀ m, 1 / 2 ≤ r m := fun m => by
    dsimp only [r]
    have : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  have hr_lt : ∀ m, r m < 1 := fun m => by
    dsimp only [r]
    have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    linarith
  have hr_tend : Tendsto r atTop (nhds 1) := by
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (nhds 0) := by
      have h : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun m => ?_
      push_cast; ring_nf
    simpa [r] using tendsto_const_nhds.sub h0
  let F : ℕ → ℝ → ℝ := fun m u =>
    8 * (1 / 2 - u) * Real.log ‖(1 : ℂ) + (r m : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)‖
  let f : ℝ → ℝ := fun u => 8 * (1 / 2 - u) * Real.log (2 * Real.cos (Real.pi * u))
  let bound : ℝ → ℝ := fun u => 4 * (Real.log 2 + 2 * (1 / 2 - u) ^ (-(1 / 2 : ℝ)))
  have hbd_int : IntegrableOn bound (Ioo (0 : ℝ) (1 / 2)) volume :=
    ((integrableOn_const (by simp)).add (integrable_dom_half.const_mul 2)).const_mul 4
  have hF_meas : ∀ m, AEStronglyMeasurable (F m) (volume.restrict (Ioo (0 : ℝ) (1 / 2))) := fun m => by
    refine Continuous.aestronglyMeasurable ?_
    refine (continuous_const.mul (continuous_const.sub continuous_id)).mul ?_
    refine Continuous.log ?_ ?_
    · exact continuous_norm.comp
        (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))))
    · intro u
      have hne : (1 : ℂ) + (r m : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I) ≠ 0 := by
        intro h0
        have h1 : ‖(r m : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)‖ = 1 := by
          have : (r m : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I) = -1 :=
            eq_neg_of_add_eq_zero_right h0
          rw [this, norm_neg, norm_one]
        have h2 : ‖(r m : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)‖ = r m := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr_ge m])]
          have he : ‖Complex.exp (2 * Real.pi * u * Complex.I)‖ = 1 := by
            have h := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * u)
            push_cast at h; exact h
          rw [he, mul_one]
        linarith [hr_lt m]
      exact norm_ne_zero_iff.mpr hne
  have hF_bd : ∀ m, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) (1 / 2))), ‖F m u‖ ≤ bound u := by
    intro m
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp only [F, bound]
    set z : ℂ := (1 : ℂ) + (r m : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)
    have hz_le : ‖z‖ ≤ 2 := by
      have he : ‖Complex.exp (2 * Real.pi * u * Complex.I)‖ = 1 := by
        have h := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * u)
        push_cast at h; exact h
      calc ‖z‖ ≤ ‖(1 : ℂ)‖ + ‖(r m : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)‖ :=
            norm_add_le _ _
        _ = 1 + r m := by
            rw [norm_one, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [hr_ge m]), he, mul_one]
        _ ≤ 2 := by linarith [hr_lt m]
    have hcos_ge : 2 * (1 / 2 - u) ≤ Real.cos (Real.pi * u) :=
      cos_pi_ge_two_sub (le_of_lt hu.1) (le_of_lt hu.2)
    have hz_ge_s : Real.sqrt 2 * Real.cos (Real.pi * u) ≤ ‖z‖ :=
      norm_one_add_r_exp_ge (hr_ge m) (le_of_lt hu.1) (le_of_lt hu.2)
    have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hz_ge : 2 * (1 / 2 - u) ≤ ‖z‖ := by
      have : 1 * (2 * (1 / 2 - u)) ≤ Real.sqrt 2 * Real.cos (Real.pi * u) :=
        mul_le_mul hsqrt2_ge1 hcos_ge (by linarith [hu.2]) (Real.sqrt_nonneg 2)
      linarith
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by linarith [hu.2]) hz_ge
    have hlog_le : Real.log ‖z‖ ≤ Real.log 2 := Real.log_le_log hz_pos hz_le
    have hlog_ge : Real.log (2 * (1 / 2 - u)) ≤ Real.log ‖z‖ :=
      Real.log_le_log (by linarith [hu.2]) hz_ge
    rw [Real.log_mul (by norm_num) (by linarith [hu.2])] at hlog_ge
    have hneg : -Real.log (1 / 2 - u) ≤ 2 * (1 / 2 - u) ^ (-(1 / 2 : ℝ)) :=
      neg_log_le_two_div_sqrt (by linarith [hu.2])
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hrpow_nn : 0 ≤ (1 / 2 - u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hu.2]) _
    have habs_log : |Real.log ‖z‖| ≤ Real.log 2 + 2 * (1 / 2 - u) ^ (-(1 / 2 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith
    have h8u : |8 * (1 / 2 - u)| ≤ 4 := by
      rw [abs_of_pos (by linarith [hu.2])]; linarith [hu.1]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h8u habs_log (abs_nonneg _) (by norm_num)
  have hF_tend : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) (1 / 2))),
      Tendsto (fun m => F m u) atTop (nhds (f u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp only [F, f]
    have hcu : 0 < 2 * Real.cos (Real.pi * u) := by
      have hpos : 0 < Real.cos (Real.pi * u) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
      linarith
    have hnorm_lim : ‖(1 : ℂ) + (1 : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)‖ =
        2 * Real.cos (Real.pi * u) := by
      rw [one_mul, norm_one_add_exp_two_pi_mul_I, abs_of_pos hcu]
    have hz_tend : Tendsto
        (fun m => (1 : ℂ) + (r m : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I))
        atTop (nhds ((1 : ℂ) + (1 : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I))) :=
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 1 |>.comp hr_tend).mul tendsto_const_nhds)
    have hlog_tend : Tendsto
        (fun m => Real.log ‖(1 : ℂ) + (r m : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)‖)
        atTop (nhds (Real.log (2 * Real.cos (Real.pi * u)))) := by
      rw [← hnorm_lim]
      exact (Real.continuousAt_log (by rw [hnorm_lim]; exact ne_of_gt hcu)).tendsto.comp
        hz_tend.norm
    exact hlog_tend.const_mul (8 * (1 / 2 - u))
  have hlhs_tend : Tendsto (fun m => ∫ u in Ioo (0 : ℝ) (1 / 2), F m u) atTop
      (nhds (∫ u in Ioo (0 : ℝ) (1 / 2), f u)) :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbd_int hF_bd hF_tend
  have hsum_bd : Summable fun n : ℕ => (4 / Real.pi ^ 2) * (1 / (n : ℝ) ^ 3) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left (4 / Real.pi ^ 2)
  have hrhs_tend : Tendsto
      (fun m => ∑' n : ℕ, if n % 2 = 1 then (4 / Real.pi ^ 2) * ((r m) ^ n / (n : ℝ) ^ 3) else 0)
      atTop
      (nhds (∑' n : ℕ, if n % 2 = 1 then (4 / Real.pi ^ 2) * (1 / (n : ℝ) ^ 3) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bd (fun n => ?_) ?_
    · by_cases ho : n % 2 = 1
      · simp only [ho, ↓reduceIte]
        have hp : Tendsto (fun m => (r m) ^ n) atTop (nhds ((1 : ℝ) ^ n)) := hr_tend.pow n
        rw [one_pow] at hp
        exact (hp.div_const ((n : ℝ) ^ 3)).const_mul (4 / Real.pi ^ 2)
      · simp only [ho, ↓reduceIte]; exact tendsto_const_nhds
    · refine Eventually.of_forall fun m n => ?_
      by_cases ho : n % 2 = 1
      · simp only [ho, ↓reduceIte]
        have hr0 : 0 ≤ r m := by linarith [hr_ge m]
        have hr1 : r m ≤ 1 := le_of_lt (hr_lt m)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hpow : (r m) ^ n ≤ 1 := pow_le_one₀ hr0 hr1
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hpow (by positivity)) (by positivity)
      · simp only [ho, ↓reduceIte, norm_zero]; positivity
  have hseq_eq : (fun m => ∫ u in Ioo (0 : ℝ) (1 / 2), F m u) =
      fun m => ∑' n : ℕ, if n % 2 = 1 then (4 / Real.pi ^ 2) * ((r m) ^ n / (n : ℝ) ^ 3) else 0 := by
    funext m
    have h := integral_r_eq_tsum (by linarith [hr_ge m]) (hr_lt m)
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo] at h
    rw [← h]
    have hmul : F m = fun u : ℝ => 8 * ((1 / 2 - u) *
        Real.log ‖(1 : ℂ) + (r m : ℂ) * Complex.exp (2 * Real.pi * (u : ℂ) * Complex.I)‖) := by
      funext u; dsimp only [F]; ring
    rw [hmul, integral_const_mul]
  rw [hseq_eq] at hlhs_tend
  have heq := tendsto_nhds_unique hlhs_tend hrhs_tend
  rw [odd_tsum_zeta3] at heq
  rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo, ← heq]
  have hmul : f = fun u => 8 * ((1 / 2 - u) * Real.log (2 * Real.cos (Real.pi * u))) := by
    funext u; dsimp only [f]; ring
  rw [hmul, integral_const_mul]

/-- **Smyth's Linear Mahler Formula** (1981): $1 + X_0 + X_1 + X_2$ has logarithmic measure
$\frac{7}{2\pi^2} \zeta(3)$. -/
theorem smyth_three_variable_linear_mahler_measure :
    logMahlerMeasure
        (1 + MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) =
      7 / (2 * Real.pi ^ 2) * (riemannZeta 3).re := by
  rw [logMahlerMeasure_linear3_eq_1d, integral_1d_eq_smyth]

end MultivariableMahlerMeasure
