/-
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

public import FormalConjecturesProofs.Artin.DedekindZetaEuler
public import FormalConjecturesProofs.Artin.HeckeTheta
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Analytic Continuation & Functional Equation of Dedekind Zeta (`ARTIN-B3` Part 2B)

Proves `exists_hasCompletedDedekindZeta (K : Type*) [Field K] [NumberField K] :
∃ Z ξ, HasCompletedDedekindZeta K Z ξ` unconditionally for every number field `K`:
1. Zero-Stirling entire reciprocal Gamma `(Complex.Gamma ·)⁻¹` (via Euler's reflection formula
   `Complex.Gamma_mul_Gamma_one_sub`) and entire `invSGammaFactor K` (resolving the `s = 0` pole
   directly without removable-singularity machinery), with explicit exponential strip bound
   `‖invSGammaFactor K s‖ ≤ C_K * exp (n * π * |s.im|)`.
2. Ideal-class & Dirichlet unit orbit decomposition of `I \ {0}` for each fractional ideal `I`.
3. `ENNReal` Tonelli (`∫⁻`) Mellin unfolding on real `σ > 1` using Mathlib's
   `CanonicalEmbedding.setLIntegral_expMapBasis_image`, `integral_fintype_prod_volume_eq_prod`,
   and `integral_rpow_mul_exp_neg_mul_rpow`.
4. Identity principle on `{1 < Re s}` and `ℂ`, yielding `ξ (1 - s) = ξ s` for entire `ξ` and
   `HasCompletedDedekindZeta K Z ξ` with `c = 1 < π / 2` (no Stirling's formula needed).
-/

@[expose] public section

set_option autoImplicit false

open Complex Filter MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.Units NumberField.Units.dirichletUnitTheorem Set
open scoped BigOperators Classical ENNReal nonZeroDivisors Topology

namespace ArtinLayerB

noncomputable section

/-! ### Part 1: Entire `(Complex.Gamma ·)⁻¹`, `invSGammaFactor K`, and Zero-Stirling Strip Bound -/

lemma inv_gamma_eq_sin_mul_gamma_one_sub {z : ℂ} (hz : z.re < 1) :
    (Complex.Gamma z)⁻¹ = Complex.sin (Real.pi * z) * Complex.Gamma (1 - z) / Real.pi := by
  by_cases hneg : ∃ m : ℕ, z = -(m : ℂ)
  · rcases hneg with ⟨m, rfl⟩
    rw [Complex.Gamma_neg_nat_eq_zero, inv_zero]
    have hsin : Complex.sin (Real.pi * (-(m : ℂ))) = 0 := by
      rw [mul_neg, Complex.sin_neg, mul_comm, Complex.sin_nat_mul_pi, neg_zero]
    rw [hsin, zero_mul, zero_div]
  · push Not at hneg
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hsin_ne : Complex.sin (Real.pi * z) ≠ 0 := by
      intro h0
      rw [Complex.sin_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      have hzk : z = (k : ℂ) := by
        have h1 : (Real.pi : ℂ) * z = (Real.pi : ℂ) * (k : ℂ) := by
          rw [mul_comm (k : ℂ) (Real.pi : ℂ)] at hk; exact hk
        exact mul_left_cancel₀ hpi h1
      have hre : (k : ℝ) < 1 := by
        have := congr_arg Complex.re hzk
        simp only [Complex.intCast_re] at this
        linarith
      have hk_le : k ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
        linarith
      exact hneg (-k).toNat (by
        rw [hzk]
        have : (k : ℤ) = -((-k).toNat : ℤ) := by omega
        exact_mod_cast this)
    have href := Complex.Gamma_mul_Gamma_one_sub z
    have hG_ne : Complex.Gamma z ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at href
      exact (div_ne_zero hpi hsin_ne) href.symm
    have hG1_ne : Complex.Gamma (1 - z) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have href' : Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) =
        Real.pi := by rw [href, div_mul_cancel₀ _ hsin_ne]
    field_simp [hpi, hsin_ne, hG_ne, hG1_ne]
    linear_combination href'.symm

theorem differentiable_inv_gamma : Differentiable ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) := by
  intro z
  by_cases hpos : 0 < z.re
  · have hnp : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m h => by
      have hre := congr_arg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Complex.differentiableAt_Gamma z hnp).inv (Complex.Gamma_ne_zero_of_re_pos hpos)
  · have hz1 : z.re < 1 := by linarith
    have hev : (fun w : ℂ => (Complex.Gamma w)⁻¹) =ᶠ[𝓝 z]
        (fun w : ℂ => Complex.sin (Real.pi * w) * Complex.Gamma (1 - w) / Real.pi) := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz1] with w hw
      exact inv_gamma_eq_sin_mul_gamma_one_sub hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hnp : ∀ m : ℕ, 1 - z ≠ -(m : ℂ) := fun m h => by
      have hre := congr_arg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hG1 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (1 - w)) z :=
      (Complex.differentiableAt_Gamma (1 - z) hnp).comp z
        (differentiableAt_const _ |>.sub differentiableAt_id)
    have hsin : DifferentiableAt ℂ (fun w : ℂ => Complex.sin (Real.pi * w)) z :=
      (Complex.differentiable_sin _).comp z (differentiableAt_const _ |>.mul differentiableAt_id)
    exact (hsin.mul hG1).div_const _

lemma norm_gamma_le_seven {w : ℂ} (hw1 : 1 ≤ w.re) (hw4 : w.re ≤ 4) :
    ‖Complex.Gamma w‖ ≤ 7 := by
  have hw0 : 0 < w.re := by linarith
  rw [Complex.Gamma_eq_integral hw0, Complex.GammaIntegral]
  have hint_dom : IntegrableOn (fun t : ℝ => Real.exp (-t) * (1 + t ^ (3 : ℕ))) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((1 : ℝ) - 1)) (Set.Ioi 0) := by
      simpa using Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1)
    have h4 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((4 : ℝ) - 1)) (Set.Ioi 0) := by
      simpa using Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 4)
    refine (h1.add h4).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, sub_self, Real.rpow_zero,
      show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  have hle : ‖∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (w - 1)‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (1 + t ^ (3 : ℕ)) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hint_norm : IntegrableOn (fun t : ℝ => ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (w - 1)‖)
        (Set.Ioi 0) := by
      refine (Real.GammaIntegral_convergent hw0).congr_fun (fun t ht => ?_) measurableSet_Ioi
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
    refine MeasureTheory.setIntegral_mono_on hint_norm hint_dom measurableSet_Ioi fun t ht => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    by_cases ht1 : t ≤ 1
    · have h1 : t ^ (w.re - 1) ≤ 1 := Real.rpow_le_one ht.le ht1 (by linarith)
      linarith [pow_nonneg ht.le 3]
    · push Not at ht1
      have h2 : t ^ (w.re - 1) ≤ t ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      linarith
  have heval : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (1 + t ^ (3 : ℕ))) = 7 := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((1 : ℝ) - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1)
    have h4 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((4 : ℝ) - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 4)
    have hcongr : Set.EqOn (fun t : ℝ => Real.exp (-t) * (1 + t ^ (3 : ℕ)))
        (fun t : ℝ => Real.exp (-t) * t ^ ((1 : ℝ) - 1) + Real.exp (-t) * t ^ ((4 : ℝ) - 1))
        (Set.Ioi 0) := by
      intro t ht
      simp only [sub_self, Real.rpow_zero,
        show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_add h1 h4]
    have hg1 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((1 : ℝ) - 1)) = Real.Gamma 1 :=
      (Real.Gamma_eq_integral (by norm_num)).symm
    have hg4 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((4 : ℝ) - 1)) = Real.Gamma 4 :=
      (Real.Gamma_eq_integral (by norm_num)).symm
    rw [hg1, hg4, Real.Gamma_one, show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  exact hle.trans (le_of_eq heval)

lemma norm_inv_gamma_le_of_strip {z : ℂ} (hz1 : -1 ≤ z.re) (hz2 : z.re ≤ 2) (him : 1 ≤ |z.im|) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ (7 / Real.pi) * Real.exp (Real.pi * |z.im|) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hz_im_ne : z.im ≠ 0 := fun h => by rw [h, abs_zero] at him; linarith
  have hsin_ne : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h0
    rw [Complex.sin_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    have hzk : z = (k : ℂ) :=
      mul_left_cancel₀ hpi (by rw [mul_comm (k : ℂ) (Real.pi : ℂ)] at hk; exact hk)
    have := congr_arg Complex.im hzk
    simp only [Complex.intCast_im] at this
    exact hz_im_ne this
  have h1mz_ne : 1 - z ≠ 0 := fun h => hz_im_ne (by
    have := congr_arg Complex.im h; simp at this; linarith)
  have h2mz_ne : 2 - z ≠ 0 := fun h => hz_im_ne (by
    have := congr_arg Complex.im h; simp at this; linarith)
  have hG3 : Complex.Gamma (3 - z) = (2 - z) * ((1 - z) * Complex.Gamma (1 - z)) := by
    have h1 := Complex.Gamma_add_one (2 - z) h2mz_ne
    have h2 := Complex.Gamma_add_one (1 - z) h1mz_ne
    rw [show (2 - z) + 1 = 3 - z by ring] at h1
    rw [show (1 - z) + 1 = 2 - z by ring] at h2
    rw [h1, h2]
  have href := Complex.Gamma_mul_Gamma_one_sub z
  have hG_ne : Complex.Gamma z ≠ 0 := by
    intro h0; rw [h0, zero_mul] at href; exact (div_ne_zero hpi hsin_ne) href.symm
  have hinv_eq : (Complex.Gamma z)⁻¹ =
      Complex.sin (Real.pi * z) * Complex.Gamma (3 - z) / ((Real.pi : ℂ) * (2 - z) * (1 - z)) := by
    have href' : Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) =
        Real.pi := by rw [href, div_mul_cancel₀ _ hsin_ne]
    field_simp [hpi, hsin_ne, hG_ne, h1mz_ne, h2mz_ne]
    rw [hG3]
    linear_combination href'.symm * ((2 - z) * (1 - z))
  rw [hinv_eq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hsin_le : ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    rw [Complex.sin, neg_mul]
    have h1 : ‖Complex.exp (Real.pi * z * I)‖ = Real.exp (-(Real.pi * z.im)) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
    have h2 : ‖Complex.exp (-(Real.pi * z * I))‖ = Real.exp (Real.pi * z.im) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
    have htri : ‖(Complex.exp (-(Real.pi * z * I)) - Complex.exp (Real.pi * z * I)) * I / 2‖ ≤
        (Real.exp (Real.pi * z.im) + Real.exp (-(Real.pi * z.im))) / 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact (norm_sub_le _ _).trans (by rw [h1, h2])
    have hle1 : Real.exp (Real.pi * z.im) ≤ Real.exp (Real.pi * |z.im|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le)
    have hle2 : Real.exp (-(Real.pi * z.im)) ≤ Real.exp (Real.pi * |z.im|) :=
      Real.exp_le_exp.mpr
        (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le)
    exact htri.trans (by linarith)
  have hG3_le : ‖Complex.Gamma (3 - z)‖ ≤ 7 :=
    norm_gamma_le_seven (by simp; linarith) (by simp; linarith)
  have h1mz_ge : 1 ≤ ‖1 - z‖ := by
    have h1 : |(1 - z).im| ≤ ‖1 - z‖ := Complex.abs_im_le_norm (1 - z)
    simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at h1
    linarith
  have h2mz_ge : 1 ≤ ‖2 - z‖ := by
    have h1 : |(2 - z).im| ≤ ‖2 - z‖ := Complex.abs_im_le_norm (2 - z)
    simp only [Complex.sub_im, Complex.im_ofNat, zero_sub, abs_neg] at h1
    linarith
  have hden_ge : Real.pi ≤ Real.pi * ‖2 - z‖ * ‖1 - z‖ := by
    have hprod : 1 ≤ ‖2 - z‖ * ‖1 - z‖ := by nlinarith
    nlinarith [Real.pi_pos]
  calc ‖Complex.sin (Real.pi * z)‖ * ‖Complex.Gamma (3 - z)‖ / (Real.pi * ‖2 - z‖ * ‖1 - z‖)
      ≤ (Real.exp (Real.pi * |z.im|) * 7) / Real.pi := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul hsin_le hG3_le (norm_nonneg _) (Real.exp_nonneg _)) Real.pi_pos hden_ge
    _ = (7 / Real.pi) * Real.exp (Real.pi * |z.im|) := by ring

/-- Entire reciprocal of `s * gammaFactor K s`: resolves the pole of `gammaFactor K s` at `s = 0`
explicitly via `s * Γ(s/2) = 2 Γ(s/2 + 1)` (`r₁ > 0`) or `s * Γ(s) = Γ(s + 1)` (`r₂ > 0`). -/
def invSGammaFactor (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  if 0 < nrRealPlaces K then
    (2 : ℂ)⁻¹ * (archimedeanScale K : ℂ) ^ (-s) *
      (Complex.Gamma (s / 2 + 1))⁻¹ *
      (Complex.Gamma (s / 2))⁻¹ ^ (nrRealPlaces K - 1) *
      (Complex.Gamma s)⁻¹ ^ (nrComplexPlaces K)
  else
    (archimedeanScale K : ℂ) ^ (-s) *
      (Complex.Gamma (s / 2))⁻¹ ^ (nrRealPlaces K) *
      (Complex.Gamma (s + 1))⁻¹ *
      (Complex.Gamma s)⁻¹ ^ (nrComplexPlaces K - 1)

theorem differentiable_invSGammaFactor (K : Type*) [Field K] [NumberField K] :
    Differentiable ℂ (invSGammaFactor K) := by
  have hA : (archimedeanScale K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (archimedeanScale_pos K).ne'
  have hcpow : Differentiable ℂ fun s : ℂ => (archimedeanScale K : ℂ) ^ (-s) := fun s =>
    (differentiableAt_id.neg.const_cpow (Or.inl hA))
  have hG1 : Differentiable ℂ fun s : ℂ => (Complex.Gamma (s / 2 + 1))⁻¹ :=
    differentiable_inv_gamma.comp ((differentiable_id.div_const 2).add (differentiable_const 1))
  have hG2 : Differentiable ℂ fun s : ℂ => (Complex.Gamma (s / 2))⁻¹ :=
    differentiable_inv_gamma.comp (differentiable_id.div_const 2)
  have hG3 : Differentiable ℂ fun s : ℂ => (Complex.Gamma (s + 1))⁻¹ :=
    differentiable_inv_gamma.comp (differentiable_id.add (differentiable_const 1))
  have hG4 : Differentiable ℂ fun s : ℂ => (Complex.Gamma s)⁻¹ := differentiable_inv_gamma
  unfold invSGammaFactor
  split_ifs
  · exact ((((differentiable_const _).mul hcpow).mul hG1).mul (hG2.pow _)).mul (hG4.pow _)
  · exact (((hcpow.mul (hG2.pow _)).mul hG3).mul (hG4.pow _))

theorem invSGammaFactor_mul_s_gammaFactor (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    invSGammaFactor K s * (s * gammaFactor K s) = 1 := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hA : (archimedeanScale K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (archimedeanScale_pos K).ne'
  have hA_mul : (archimedeanScale K : ℂ) ^ (-s) * (archimedeanScale K : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ hA, neg_add_cancel, Complex.cpow_zero]
  have hs2_np : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m h => by
    apply hs (2 * m)
    have := congr_arg (· * 2) h
    rw [div_mul_cancel₀ _ two_ne_zero] at this
    push_cast; linear_combination this
  have hGs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  have hGs2_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hs2_np
  unfold invSGammaFactor gammaFactor
  split_ifs with hr1
  · have hr1_eq : nrRealPlaces K - 1 + 1 = nrRealPlaces K := Nat.sub_add_cancel hr1
    have hGs2_add : Complex.Gamma (s / 2 + 1) = (s / 2) * Complex.Gamma (s / 2) :=
      Complex.Gamma_add_one (s / 2) (div_ne_zero hs0 two_ne_zero)
    have hGs2_add_ne : Complex.Gamma (s / 2 + 1) ≠ 0 := by
      rw [hGs2_add]; exact mul_ne_zero (div_ne_zero hs0 two_ne_zero) hGs2_ne
    calc (2 : ℂ)⁻¹ * (archimedeanScale K : ℂ) ^ (-s) * (Complex.Gamma (s / 2 + 1))⁻¹ *
            (Complex.Gamma (s / 2))⁻¹ ^ (nrRealPlaces K - 1) *
            (Complex.Gamma s)⁻¹ ^ (nrComplexPlaces K) *
            (s * ((archimedeanScale K : ℂ) ^ s * Complex.Gamma (s / 2) ^ nrRealPlaces K *
              Complex.Gamma s ^ nrComplexPlaces K))
        = ((archimedeanScale K : ℂ) ^ (-s) * (archimedeanScale K : ℂ) ^ s) *
            ((2 : ℂ)⁻¹ * s * Complex.Gamma (s / 2) * (Complex.Gamma (s / 2 + 1))⁻¹) *
            (((Complex.Gamma (s / 2))⁻¹ * Complex.Gamma (s / 2)) ^ (nrRealPlaces K - 1)) *
            (((Complex.Gamma s)⁻¹ * Complex.Gamma s) ^ nrComplexPlaces K) := by
          have hpow : Complex.Gamma (s / 2) ^ nrRealPlaces K =
              Complex.Gamma (s / 2) ^ (nrRealPlaces K - 1) * Complex.Gamma (s / 2) := by
            rw [← pow_succ, hr1_eq]
          rw [hpow, mul_pow, mul_pow]; ring
      _ = 1 * 1 * 1 * 1 := by
          rw [hA_mul, inv_mul_cancel₀ hGs2_ne, inv_mul_cancel₀ hGs_ne, one_pow, one_pow]
          congr 2
          rw [hGs2_add]
          field_simp [hGs2_ne, hs0]
      _ = 1 := by ring
  · have hr2 : 0 < nrComplexPlaces K := by
      have hsum := card_add_two_mul_card_eq_rank K
      have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      have hr1_zero : nrRealPlaces K = 0 := by omega
      omega
    have hr2_eq : nrComplexPlaces K - 1 + 1 = nrComplexPlaces K := Nat.sub_add_cancel hr2
    have hGs_add : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs0
    calc (archimedeanScale K : ℂ) ^ (-s) * (Complex.Gamma (s / 2))⁻¹ ^ nrRealPlaces K *
            (Complex.Gamma (s + 1))⁻¹ * (Complex.Gamma s)⁻¹ ^ (nrComplexPlaces K - 1) *
            (s * ((archimedeanScale K : ℂ) ^ s * Complex.Gamma (s / 2) ^ nrRealPlaces K *
              Complex.Gamma s ^ nrComplexPlaces K))
        = ((archimedeanScale K : ℂ) ^ (-s) * (archimedeanScale K : ℂ) ^ s) *
            (s * Complex.Gamma s * (Complex.Gamma (s + 1))⁻¹) *
            (((Complex.Gamma (s / 2))⁻¹ * Complex.Gamma (s / 2)) ^ nrRealPlaces K) *
            (((Complex.Gamma s)⁻¹ * Complex.Gamma s) ^ (nrComplexPlaces K - 1)) := by
          have hpow : Complex.Gamma s ^ nrComplexPlaces K =
              Complex.Gamma s ^ (nrComplexPlaces K - 1) * Complex.Gamma s := by
            rw [← pow_succ, hr2_eq]
          rw [hpow, mul_pow, mul_pow]; ring
      _ = 1 * 1 * 1 * 1 := by
          rw [hA_mul, inv_mul_cancel₀ hGs2_ne, inv_mul_cancel₀ hGs_ne, one_pow, one_pow,
            hGs_add, mul_inv_cancel₀ (mul_ne_zero hs0 hGs_ne)]
      _ = 1 := by ring

set_option maxHeartbeats 600000 in
theorem norm_invSGammaFactor_le_of_strip (K : Type*) [Field K] [NumberField K] :
    ∃ C > 0, ∀ s : ℂ, -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 → 2 ≤ |s.im| →
      ‖invSGammaFactor K s‖ ≤ C * Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |s.im|) := by
  set n := Module.finrank ℚ K
  set M_A : ℝ := max ((archimedeanScale K) ^ (1 / 2 : ℝ)) ((archimedeanScale K) ^ (-(3 / 2 : ℝ)))
  have hMA_pos : 0 < M_A := lt_max_of_lt_left (Real.rpow_pos_of_pos (archimedeanScale_pos K) _)
  set C : ℝ := M_A * (7 / Real.pi) ^ n + 1
  refine ⟨C, by positivity, fun s hs1 hs2 him => ?_⟩
  have hA_norm : ‖(archimedeanScale K : ℂ) ^ (-s)‖ ≤ M_A := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (archimedeanScale_pos K), Complex.neg_re]
    by_cases hA1 : 1 ≤ archimedeanScale K
    · exact (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)).trans (le_max_left _ _)
    · push Not at hA1
      exact (Real.rpow_le_rpow_of_exponent_ge (archimedeanScale_pos K) hA1.le (by linarith)).trans
        (le_max_right _ _)
  have hGs2 : ‖(Complex.Gamma (s / 2))⁻¹‖ ≤ (7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2)) := by
    have hre : (s / 2).re = s.re / 2 := by simp
    have him2 : |(s / 2).im| = |s.im| / 2 := by simp [abs_div]
    rw [← him2]
    exact norm_inv_gamma_le_of_strip (by linarith) (by linarith) (by linarith)
  have hGs2_add : ‖(Complex.Gamma (s / 2 + 1))⁻¹‖ ≤
      (7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2)) := by
    have hre : (s / 2 + 1).re = s.re / 2 + 1 := by simp
    have him2 : |(s / 2 + 1).im| = |s.im| / 2 := by simp [abs_div]
    rw [← him2]
    exact norm_inv_gamma_le_of_strip (by linarith) (by linarith) (by linarith)
  have hGs : ‖(Complex.Gamma s)⁻¹‖ ≤ (7 / Real.pi) * Real.exp (Real.pi * |s.im|) :=
    norm_inv_gamma_le_of_strip (by linarith) (by linarith) (by linarith)
  have hGs_add : ‖(Complex.Gamma (s + 1))⁻¹‖ ≤ (7 / Real.pi) * Real.exp (Real.pi * |s.im|) := by
    have hre : (s + 1).re = s.re + 1 := by simp
    have him1 : |(s + 1).im| = |s.im| := by simp
    -- Note `(s + 1).re ≤ 5/2`: shift once via `Γ(s + 1) = s * Γ(s)` (`‖s‖ ≥ 2 ≥ 1`)!
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_im, abs_zero] at him; linarith
    have hs_ge1 : 1 ≤ ‖s‖ := by linarith [Complex.abs_im_le_norm s]
    rw [Complex.Gamma_add_one s hs0, mul_inv, norm_mul, norm_inv]
    calc ‖s‖⁻¹ * ‖(Complex.Gamma s)⁻¹‖ ≤ 1 * ‖(Complex.Gamma s)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs_ge1) (norm_nonneg _)
      _ = ‖(Complex.Gamma s)⁻¹‖ := one_mul _
      _ ≤ (7 / Real.pi) * Real.exp (Real.pi * |s.im|) := hGs
  have h7pi : 0 ≤ 7 / Real.pi := by positivity
  have h7pi_ge1 : 1 ≤ 7 / Real.pi := by
    rw [one_le_div Real.pi_pos]; linarith [Real.pi_lt_four]
  have hsum_r : nrRealPlaces K + 2 * nrComplexPlaces K = n := card_add_two_mul_card_eq_rank K
  have hpow_le : ∀ k : ℕ, k ≤ n → (7 / Real.pi) ^ k ≤ (7 / Real.pi) ^ n := fun k hk =>
    pow_le_pow_right₀ h7pi_ge1 hk
  have hexp_le : ∀ a : ℝ, a ≤ (n : ℝ) * Real.pi * |s.im| →
      Real.exp a ≤ Real.exp ((n : ℝ) * Real.pi * |s.im|) := fun _ ha => Real.exp_le_exp.mpr ha
  unfold invSGammaFactor
  split_ifs with hr1
  · have hr1_eq : nrRealPlaces K - 1 + 1 = nrRealPlaces K := Nat.sub_add_cancel hr1
    have hnorm : ‖(2 : ℂ)⁻¹ * (archimedeanScale K : ℂ) ^ (-s) *
          (Complex.Gamma (s / 2 + 1))⁻¹ * (Complex.Gamma (s / 2))⁻¹ ^ (nrRealPlaces K - 1) *
          (Complex.Gamma s)⁻¹ ^ nrComplexPlaces K‖ ≤
        M_A * ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ nrRealPlaces K *
          ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ nrComplexPlaces K := by
      simp only [norm_mul, norm_pow]
      rw [norm_inv, Complex.norm_ofNat]
      have h1 : (2 : ℝ)⁻¹ * ‖(archimedeanScale K : ℂ) ^ (-s)‖ ≤ M_A := by
        nlinarith [norm_nonneg ((archimedeanScale K : ℂ) ^ (-s))]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hGs2 (nrRealPlaces K - 1)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hGs (nrComplexPlaces K)
      have hpow_rhs : ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ nrRealPlaces K =
          ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ (nrRealPlaces K - 1) *
            ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) := by
        rw [← pow_succ, hr1_eq]
      rw [hpow_rhs]
      have ha :
          ‖(Complex.Gamma (s / 2 + 1))⁻¹‖ * ‖(Complex.Gamma (s / 2))⁻¹‖ ^ (nrRealPlaces K - 1) ≤
          ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ (nrRealPlaces K - 1) *
            ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) := by
        rw [mul_comm]
        exact mul_le_mul h2 hGs2_add (norm_nonneg _) (by positivity)
      calc (2 : ℝ)⁻¹ * ‖(archimedeanScale K : ℂ) ^ (-s)‖ * ‖(Complex.Gamma (s / 2 + 1))⁻¹‖ *
              ‖(Complex.Gamma (s / 2))⁻¹‖ ^ (nrRealPlaces K - 1) *
              ‖(Complex.Gamma s)⁻¹‖ ^ nrComplexPlaces K
          = ((2 : ℝ)⁻¹ * ‖(archimedeanScale K : ℂ) ^ (-s)‖) *
              (‖(Complex.Gamma (s / 2 + 1))⁻¹‖ *
                ‖(Complex.Gamma (s / 2))⁻¹‖ ^ (nrRealPlaces K - 1)) *
              ‖(Complex.Gamma s)⁻¹‖ ^ nrComplexPlaces K := by ring
        _ ≤ M_A * (((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ (nrRealPlaces K - 1) *
              ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2)))) *
              ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ nrComplexPlaces K := by gcongr
    refine hnorm.trans ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hcombine : M_A * ((7 / Real.pi) ^ nrRealPlaces K *
          Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * (|s.im| / 2)))) *
          ((7 / Real.pi) ^ nrComplexPlaces K *
            Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * |s.im|))) =
        M_A * (7 / Real.pi) ^ (nrRealPlaces K + nrComplexPlaces K) *
          Real.exp (((nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ)) * Real.pi * |s.im|) := by
      calc M_A * ((7 / Real.pi) ^ nrRealPlaces K *
              Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * (|s.im| / 2)))) *
            ((7 / Real.pi) ^ nrComplexPlaces K *
              Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * |s.im|)))
          = M_A * ((7 / Real.pi) ^ nrRealPlaces K * (7 / Real.pi) ^ nrComplexPlaces K) *
              (Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * (|s.im| / 2))) *
                Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * |s.im|))) := by ring
        _ = _ := by rw [← pow_add, ← Real.exp_add]; congr 2; ring
    rw [hcombine]
    have hcoeff : M_A * (7 / Real.pi) ^ (nrRealPlaces K + nrComplexPlaces K) ≤ C := by
      have hle := hpow_le (nrRealPlaces K + nrComplexPlaces K) (by omega)
      dsimp only [C]
      nlinarith [mul_le_mul_of_nonneg_left hle hMA_pos.le]
    have hexp : Real.exp (((nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ)) * Real.pi * |s.im|) ≤
        Real.exp ((n : ℝ) * Real.pi * |s.im|) := by
      refine hexp_le _ ?_
      have hnR : (nrRealPlaces K : ℝ) + 2 * (nrComplexPlaces K : ℝ) = (n : ℝ) := by
        exact_mod_cast hsum_r
      have hhalf : (nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ) ≤ (n : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hhalf Real.pi_pos.le) (abs_nonneg _)
    exact mul_le_mul hcoeff hexp (Real.exp_nonneg _) (by positivity)
  · have hr2 : 0 < nrComplexPlaces K := by
      have hpos : 0 < n := Module.finrank_pos; omega
    have hr2_eq : nrComplexPlaces K - 1 + 1 = nrComplexPlaces K := Nat.sub_add_cancel hr2
    have hnorm : ‖(archimedeanScale K : ℂ) ^ (-s) *
          (Complex.Gamma (s / 2))⁻¹ ^ nrRealPlaces K * (Complex.Gamma (s + 1))⁻¹ *
          (Complex.Gamma s)⁻¹ ^ (nrComplexPlaces K - 1)‖ ≤
        M_A * ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ nrRealPlaces K *
          ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ nrComplexPlaces K := by
      simp only [norm_mul, norm_pow]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hGs2 (nrRealPlaces K)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hGs (nrComplexPlaces K - 1)
      have hpow_rhs : ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ nrComplexPlaces K =
          ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ (nrComplexPlaces K - 1) *
            ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) := by
        rw [← pow_succ, hr2_eq]
      rw [hpow_rhs]
      have hb : ‖(Complex.Gamma (s + 1))⁻¹‖ * ‖(Complex.Gamma s)⁻¹‖ ^ (nrComplexPlaces K - 1) ≤
          ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ (nrComplexPlaces K - 1) *
            ((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) := by
        rw [mul_comm]
        exact mul_le_mul h3 hGs_add (norm_nonneg _) (by positivity)
      calc ‖(archimedeanScale K : ℂ) ^ (-s)‖ * ‖(Complex.Gamma (s / 2))⁻¹‖ ^ nrRealPlaces K *
              ‖(Complex.Gamma (s + 1))⁻¹‖ * ‖(Complex.Gamma s)⁻¹‖ ^ (nrComplexPlaces K - 1)
          = ‖(archimedeanScale K : ℂ) ^ (-s)‖ * ‖(Complex.Gamma (s / 2))⁻¹‖ ^ nrRealPlaces K *
              (‖(Complex.Gamma (s + 1))⁻¹‖ * ‖(Complex.Gamma s)⁻¹‖ ^ (nrComplexPlaces K - 1)) := by
            ring
        _ ≤ M_A * ((7 / Real.pi) * Real.exp (Real.pi * (|s.im| / 2))) ^ nrRealPlaces K *
              (((7 / Real.pi) * Real.exp (Real.pi * |s.im|)) ^ (nrComplexPlaces K - 1) *
                ((7 / Real.pi) * Real.exp (Real.pi * |s.im|))) :=
            mul_le_mul (mul_le_mul hA_norm h2 (by positivity) hMA_pos.le) hb (by positivity) (by positivity)
    refine hnorm.trans ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hcombine : M_A * ((7 / Real.pi) ^ nrRealPlaces K *
          Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * (|s.im| / 2)))) *
          ((7 / Real.pi) ^ nrComplexPlaces K *
            Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * |s.im|))) =
        M_A * (7 / Real.pi) ^ (nrRealPlaces K + nrComplexPlaces K) *
          Real.exp (((nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ)) * Real.pi * |s.im|) := by
      calc M_A * ((7 / Real.pi) ^ nrRealPlaces K *
              Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * (|s.im| / 2)))) *
            ((7 / Real.pi) ^ nrComplexPlaces K *
              Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * |s.im|)))
          = M_A * ((7 / Real.pi) ^ nrRealPlaces K * (7 / Real.pi) ^ nrComplexPlaces K) *
              (Real.exp ((nrRealPlaces K : ℝ) * (Real.pi * (|s.im| / 2))) *
                Real.exp ((nrComplexPlaces K : ℝ) * (Real.pi * |s.im|))) := by ring
        _ = _ := by rw [← pow_add, ← Real.exp_add]; congr 2; ring
    rw [hcombine]
    have hcoeff : M_A * (7 / Real.pi) ^ (nrRealPlaces K + nrComplexPlaces K) ≤ C := by
      have hle := hpow_le (nrRealPlaces K + nrComplexPlaces K) (by omega)
      dsimp only [C]
      nlinarith [mul_le_mul_of_nonneg_left hle hMA_pos.le]
    have hexp : Real.exp (((nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ)) * Real.pi * |s.im|) ≤
        Real.exp ((n : ℝ) * Real.pi * |s.im|) := by
      refine hexp_le _ ?_
      have hnR : (nrRealPlaces K : ℝ) + 2 * (nrComplexPlaces K : ℝ) = (n : ℝ) := by
        exact_mod_cast hsum_r
      have hhalf : (nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ) ≤ (n : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hhalf Real.pi_pos.le) (abs_nonneg _)
    exact mul_le_mul hcoeff hexp (Real.exp_nonneg _) (by positivity)

/-! ### Part 2: Ideal-Class & Dirichlet Unit Orbit Decomposition of `I \ {0}` -/

/-- Nonzero integral ideals of `𝓞 K` in ideal class `c : ClassGroup (𝓞 K)`. -/
abbrev IdealInClass (K : Type*) [Field K] [NumberField K] (c : ClassGroup (𝓞 K)) : Type _ :=
  {J : (Ideal (𝓞 K))⁰ // ClassGroup.mk K (FractionalIdeal.mk0 K J) = c}

lemma absNorm_coeIdeal {K : Type*} [Field K] [NumberField K] (J : Ideal (𝓞 K)) :
    FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) = (Ideal.absNorm J : ℚ) := by
  rw [FractionalIdeal.absNorm_eq' (1 : (𝓞 K)⁰) J
    (by simp only [Submonoid.smul_def, OneMemClass.coe_one, one_smul]; rfl)]
  simp

/-- Dirichlet unit bijection `torsion K × ({w // w ≠ w₀} → ℤ) ≃ (𝓞 K)ˣ`. -/
def dirichletUnitEquiv (K : Type*) [Field K] [NumberField K] :
    torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) ≃ (𝓞 K)ˣ :=
  Equiv.ofBijective
    (fun p => (p.1 : (𝓞 K)ˣ) *
      ∏ i : {w : InfinitePlace K // w ≠ w₀}, fundSystem K (equivFinRank.symm i) ^ p.2 i)
    ⟨fun ⟨ζ₁, f₁⟩ ⟨ζ₂, f₂⟩ h => by
      dsimp only at h
      have hprod : ∀ f : {w : InfinitePlace K // w ≠ w₀} → ℤ,
          (∏ i : {w : InfinitePlace K // w ≠ w₀}, fundSystem K (equivFinRank.symm i) ^ f i) =
          ∏ j : Fin (rank K), fundSystem K j ^ f (equivFinRank j) := fun f =>
        Fintype.prod_equiv equivFinRank.symm
          (fun i => fundSystem K (equivFinRank.symm i) ^ f i)
          (fun j => fundSystem K j ^ f (equivFinRank j)) fun i => by simp
      rw [hprod f₁, hprod f₂] at h
      have hu := exist_unique_eq_mul_prod K ((ζ₁ : (𝓞 K)ˣ) *
        ∏ j : Fin (rank K), fundSystem K j ^ f₁ (equivFinRank j))
      have heq := hu.unique (y₁ := (ζ₁, fun j => f₁ (equivFinRank j)))
        (y₂ := (ζ₂, fun j => f₂ (equivFinRank j))) rfl h
      rcases Prod.mk.inj heq with ⟨hζ, hf⟩
      refine Prod.ext hζ ?_
      ext i
      have := congr_fun hf (equivFinRank.symm i)
      simpa using this,
    fun u => by
      obtain ⟨⟨ζ, f⟩, hu, _⟩ := exist_unique_eq_mul_prod K u
      refine ⟨⟨ζ, fun i => f (equivFinRank.symm i)⟩, ?_⟩
      dsimp only
      rw [Fintype.prod_equiv equivFinRank.symm
        (fun i => fundSystem K (equivFinRank.symm i) ^ f (equivFinRank.symm i))
        (fun j => fundSystem K j ^ f j) fun _ => rfl]
      exact hu.symm⟩

/-- Every nonzero ideal `J` in class `(ClassGroup.mk K I)⁻¹` admits a nonzero generator `x ∈ I`
with `spanSingleton (𝓞 K)⁰ x = J * I`. -/
lemma exists_gen_of_idealInClass {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (J : IdealInClass K (ClassGroup.mk K I)⁻¹) :
    ∃ x : {x : I.1 // (x : K) ≠ 0},
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) = (J.1.1 : FractionalIdeal (𝓞 K)⁰ K) * I.1 := by
  have hcls : ClassGroup.mk K (FractionalIdeal.mk0 K J.1 * I) = 1 := by
    rw [map_mul, J.2, inv_mul_cancel]
  have hprinc := (FractionalIdeal.isPrincipal_iff _).mp (ClassGroup.mk_eq_one_iff.mp hcls)
  rcases hprinc with ⟨a, ha⟩
  have hJI : (J.1.1 : FractionalIdeal (𝓞 K)⁰ K) * I.1 = FractionalIdeal.spanSingleton (𝓞 K)⁰ a := by
    simpa [FractionalIdeal.mk0] using ha
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, FractionalIdeal.spanSingleton_zero] at hJI
    have hne : ((FractionalIdeal.mk0 K J.1 * I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := Units.ne_zero _
    exact hne (by simpa [FractionalIdeal.mk0] using hJI)
  have ha_mem : a ∈ I.1 := by
    have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ a ≤ I.1 := by
      rw [← hJI]
      calc (J.1.1 : FractionalIdeal (𝓞 K)⁰ K) * I.1 ≤ 1 * I.1 :=
            mul_le_mul_of_nonneg_right FractionalIdeal.coeIdeal_le_one (bot_le)
        _ = I.1 := one_mul _
    exact hle (FractionalIdeal.mem_spanSingleton_self _ a)
  exact ⟨⟨⟨a, ha_mem⟩, ha_ne⟩, hJI.symm⟩

/-- Chosen generator `idealClassRep I J ∈ I \ {0}` for each `J` in class `(ClassGroup.mk K I)⁻¹`. -/
def idealClassRep {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (J : IdealInClass K (ClassGroup.mk K I)⁻¹) :
    {x : I.1 // (x : K) ≠ 0} :=
  (exists_gen_of_idealInClass I J).choose

lemma spanSingleton_idealClassRep {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (J : IdealInClass K (ClassGroup.mk K I)⁻¹) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J : I.1) : K) =
      (J.1.1 : FractionalIdeal (𝓞 K)⁰ K) * I.1 :=
  (exists_gen_of_idealInClass I J).choose_spec

lemma norm_idealClassRep {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (J : IdealInClass K (ClassGroup.mk K I)⁻¹) :
    |(Algebra.norm ℚ ((idealClassRep I J : I.1) : K) : ℝ)| =
      (Ideal.absNorm J.1.1 : ℝ) * (FractionalIdeal.absNorm I.1 : ℝ) := by
  have h1 := congr_arg FractionalIdeal.absNorm (spanSingleton_idealClassRep I J)
  rw [FractionalIdeal.absNorm_span_singleton, map_mul, absNorm_coeIdeal] at h1
  exact_mod_cast h1

/-- Exact bijection `(𝓞 K)ˣ × IdealInClass K (ClassGroup.mk K I)⁻¹ ≃ {x : I.1 // (x : K) ≠ 0}`. -/
def unitIdealEquiv {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (𝓞 K)ˣ × IdealInClass K (ClassGroup.mk K I)⁻¹ ≃ {x : ↥I.1 // (x : K) ≠ 0} :=
  Equiv.ofBijective
    (fun p => ⟨⟨(p.1 : K) * ((idealClassRep I p.2 : I.1) : K), by
      have := (I.1 : Submodule (𝓞 K) K).smul_mem (p.1 : 𝓞 K) (idealClassRep I p.2).1.2
      simpa [Algebra.smul_def] using this⟩,
      mul_ne_zero ((RingOfIntegers.coe_ne_zero_iff).mpr (Units.ne_zero p.1))
        (idealClassRep I p.2).2⟩)
    ⟨fun p₁ p₂ h => by
      rcases p₁ with ⟨u₁, J₁⟩; rcases p₂ with ⟨u₂, J₂⟩
      have hK : (u₁ : K) * ((idealClassRep I J₁ : I.1) : K) =
          (u₂ : K) * ((idealClassRep I J₂ : I.1) : K) := congr_arg (fun z => (z.1 : K)) h
      have hspan_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J₁ : I.1) : K) =
          FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J₂ : I.1) : K) := by
        have hsp : ∀ (u : (𝓞 K)ˣ) (x : K),
            FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : K) * x) =
              FractionalIdeal.spanSingleton (𝓞 K)⁰ x := fun u x => by
          rw [← FractionalIdeal.spanSingleton_mul_spanSingleton]
          have hu1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (u : K) = 1 := by
            rw [← FractionalIdeal.coeIdeal_span_singleton (u : 𝓞 K),
              Ideal.span_singleton_eq_top.mpr u.isUnit, FractionalIdeal.coeIdeal_top]
          rw [hu1, one_mul]
        rw [← hsp u₁ _, hK, hsp u₂ _]
      rw [spanSingleton_idealClassRep I J₁, spanSingleton_idealClassRep I J₂] at hspan_eq
      have hJcoe : (J₁.1.1 : FractionalIdeal (𝓞 K)⁰ K) = (J₂.1.1 : FractionalIdeal (𝓞 K)⁰ K) := by
        have := congr_arg (· * (I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1) hspan_eq
        simpa [mul_assoc] using this
      have hJeq : J₁ = J₂ := Subtype.ext (Subtype.ext (FractionalIdeal.coeIdeal_injective hJcoe))
      subst hJeq
      have huK : (u₁ : K) = (u₂ : K) := mul_right_cancel₀ (idealClassRep I J₁).2 hK
      have huO : (u₁ : 𝓞 K) = (u₂ : 𝓞 K) := IsFractionRing.injective (𝓞 K) K huK
      exact Prod.ext (Units.ext huO) rfl,
    fun ⟨⟨x, hxI⟩, hx0⟩ => by
      have hle :
          FractionalIdeal.spanSingleton (𝓞 K)⁰ x * (I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 ≤ 1 := by
        have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x ≤ I.1 :=
          FractionalIdeal.spanSingleton_le_iff_mem.mpr hxI
        calc FractionalIdeal.spanSingleton (𝓞 K)⁰ x * (I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1
            ≤ I.1 * (I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 := mul_le_mul_of_nonneg_right h1 bot_le
          _ = 1 := Units.mul_inv I
      obtain ⟨J0, hJ0⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
      have hJ0_ne : J0 ≠ ⊥ := by
        intro hb
        rw [hb, FractionalIdeal.coeIdeal_bot] at hJ0
        have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x = 0 := by
          have := congr_arg (· * I.1) hJ0.symm
          simpa [mul_assoc] using this
        exact hx0 (FractionalIdeal.spanSingleton_eq_zero_iff.mp h1)
      let Jsub : (Ideal (𝓞 K))⁰ := ⟨J0, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0_ne⟩
      have hIinvI : (I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 * I.1 = 1 := Units.inv_mul I
      have hJ_cls : ClassGroup.mk K (FractionalIdeal.mk0 K Jsub) = (ClassGroup.mk K I)⁻¹ := by
        have hmul_eq : FractionalIdeal.mk0 K Jsub * I =
            Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)
              (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0) := by
          ext1
          simp only [Units.val_mul, Units.val_mk0]
          change (J0 : FractionalIdeal (𝓞 K)⁰ K) * I.1 = _
          rw [hJ0, mul_assoc, hIinvI, mul_one]
        have h1 : ClassGroup.mk K (FractionalIdeal.mk0 K Jsub * I) = 1 := by
          rw [hmul_eq, ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff]
          exact ⟨x, rfl⟩
        rw [map_mul] at h1
        exact eq_inv_of_mul_eq_one_left h1
      let J : IdealInClass K (ClassGroup.mk K I)⁻¹ := ⟨Jsub, hJ_cls⟩
      have hsp_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ x =
          FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J : I.1) : K) := by
        rw [spanSingleton_idealClassRep I J]
        change _ = (J0 : FractionalIdeal (𝓞 K)⁰ K) * I.1
        rw [hJ0, mul_assoc, hIinvI, mul_one]
      -- `x / idealClassRep I J` is a unit of `𝓞 K` since both span the same fractional ideal!
      set q : K := x / ((idealClassRep I J : I.1) : K)
      have hq_span : FractionalIdeal.spanSingleton (𝓞 K)⁰ q = 1 := by
        have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ q *
            FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J : I.1) : K) =
            FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J : I.1) : K) := by
          rw [FractionalIdeal.spanSingleton_mul_spanSingleton, div_mul_cancel₀ _ (idealClassRep I J).2, hsp_eq]
        have hne :=
          FractionalIdeal.spanSingleton_ne_zero_iff (S := (𝓞 K)⁰).mpr (idealClassRep I J).2
        let hu := Units.mk0 _ hne
        have hmul := congr_arg (· * (hu⁻¹).1) h1
        have hcancel : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((idealClassRep I J : I.1) : K) *
            (hu⁻¹).1 = 1 := Units.mul_inv hu
        rw [mul_assoc, hcancel, mul_one] at hmul
        exact hmul
      have hq_mem : q ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [← hq_span]; exact FractionalIdeal.mem_spanSingleton_self _ q
      have hqinv_mem : q⁻¹ ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ q⁻¹ = 1 := by
          have := congr_arg (· * FractionalIdeal.spanSingleton (𝓞 K)⁰ q⁻¹) hq_span
          rw [FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ (div_ne_zero hx0 (idealClassRep I J).2),
            FractionalIdeal.spanSingleton_one, one_mul] at this
          exact this.symm
        rw [← h1]; exact FractionalIdeal.mem_spanSingleton_self _ q⁻¹
      obtain ⟨aO, haO⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hq_mem
      obtain ⟨bO, hbO⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hqinv_mem
      have hab : aO * bO = 1 := IsFractionRing.injective (𝓞 K) K (by
        rw [map_mul, map_one, haO, hbO, mul_inv_cancel₀ (div_ne_zero hx0 (idealClassRep I J).2)])
      let u : (𝓞 K)ˣ := ⟨aO, bO, hab, by rw [mul_comm, hab]⟩
      refine ⟨⟨u, J⟩, Subtype.ext (Subtype.ext ?_)⟩
      change (algebraMap (𝓞 K) K aO) * ((idealClassRep I J : I.1) : K) = x
      rw [haO, div_mul_cancel₀ _ (idealClassRep I J).2]⟩

/-! ### Part 3: `ENNReal` Tonelli Mellin Unfolding on Real `σ > 1` -/

/-- Exact positive constant `C_J = torsionOrder K / (2^{r₁} * regulator K)` relating
`(heckeWeakFEPair K).Λ` to `gammaFactor K * dedekindZeta K`. -/
def constJ (K : Type*) [Field K] [NumberField K] : ℝ :=
  (torsionOrder K : ℝ) / ((2 : ℝ) ^ nrRealPlaces K * regulator K)

lemma constJ_pos (K : Type*) [Field K] [NumberField K] : 0 < constJ K := by
  have hw : 0 < torsionOrder K := torsionOrder_pos K
  have hR : 0 < regulator K := regulator_pos K
  unfold constJ; positivity

lemma expMapBasis_image_univ (K : Type*) [Field K] [NumberField K] :
    (expMapBasis : realSpace K → realSpace K) '' Set.univ =
      Set.univ.pi fun (_ : InfinitePlace K) => Set.Ioi (0 : ℝ) := by
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩ w _
    exact expMapBasis_pos x w
  · intro hy
    have hy' : y ∈ expMap.target := by rwa [expMap_target]
    refine ⟨(completeBasis K).equivFun (expMap.symm y), Set.mem_univ _, ?_⟩
    rw [expMapBasis_apply, Basis.equivFun_symm_apply]
    have hinv : (completeBasis K).equivFun.symm ((completeBasis K).equivFun (expMap.symm y)) =
        expMap.symm y := (completeBasis K).equivFun.symm_apply_apply _
    rw [← Basis.equivFun_symm_apply, hinv, expMap.right_inv hy']

/-- Exact `ENNReal` integral of the product Gaussian over `y ∈ (0, ∞)^{InfinitePlace K}`. -/
lemma lintegral_product_gaussian {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    (∫⁻ y in Set.univ.pi fun (_ : InfinitePlace K) => Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((∏ w : InfinitePlace K, (y w) ^ ((w.mult : ℝ) * σ - 1)) *
        Real.exp (-Real.pi * ∑ w : InfinitePlace K, (w.mult : ℝ) * (y w) ^ 2 * (w x) ^ 2))) =
    ENNReal.ofReal ((2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) *
      ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ Module.finrank ℚ K) ^ (-σ) *
      |(Algebra.norm ℚ x : ℝ)| ^ (-σ) *
      (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) := by
  let g : InfinitePlace K → ℝ → ℝ := fun w t =>
    (Set.Ioi (0 : ℝ)).indicator
      (fun t => t ^ ((w.mult : ℝ) * σ - 1) *
        Real.exp (-(Real.pi * (w.mult : ℝ) * (w x) ^ 2) * t ^ (2 : ℝ))) t
  have hg_nn : ∀ w t, 0 ≤ g w t := fun w t => by
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp only [g, Set.indicator_of_mem ht]
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
    · simp [g, Set.indicator_of_notMem ht]
  have hg_eval : ∀ w : InfinitePlace K,
      ∫ t : ℝ, g w t =
        (Real.pi * (w.mult : ℝ) * (w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2) *
          (1 / 2) * Real.Gamma ((w.mult : ℝ) * σ / 2) := by
    intro w
    rw [MeasureTheory.integral_indicator measurableSet_Ioi]
    have hq : (-1 : ℝ) < (w.mult : ℝ) * σ - 1 := by
      have hm : (0 : ℝ) < (w.mult : ℝ) := by exact_mod_cast mult_pos (w := w)
      nlinarith
    have hb : 0 < Real.pi * (w.mult : ℝ) * (w x) ^ 2 := by
      have hm : (0 : ℝ) < (w.mult : ℝ) := by exact_mod_cast mult_pos (w := w)
      have hwx : 0 < w x := pos_iff.mpr hx
      positivity
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (w.mult : ℝ) * σ - 1)
      (b := Real.pi * (w.mult : ℝ) * (w x) ^ 2) zero_lt_two hq hb
    simpa [sub_add_cancel] using h
  have hg_int : ∀ w : InfinitePlace K, Integrable (g w) volume := by
    intro w
    rw [integrable_indicator_iff measurableSet_Ioi]
    have hq : (-1 : ℝ) < (w.mult : ℝ) * σ - 1 := by
      have hm : (0 : ℝ) < (w.mult : ℝ) := by exact_mod_cast mult_pos (w := w)
      nlinarith
    have hb : 0 < Real.pi * (w.mult : ℝ) * (w x) ^ 2 := by
      have hm : (0 : ℝ) < (w.mult : ℝ) := by exact_mod_cast mult_pos (w := w)
      have hwx : 0 < w x := pos_iff.mpr hx
      positivity
    have hcont : ContinuousOn (fun t : ℝ => t ^ ((w.mult : ℝ) * σ - 1) *
        Real.exp (-(Real.pi * (w.mult : ℝ) * (w x) ^ 2) * t ^ (2 : ℝ))) (Set.Ioi 0) :=
      (ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl ht.ne')).mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            (fun t ht => Or.inl ht.ne'))))
    have hne : (∫ t in Set.Ioi (0 : ℝ), t ^ ((w.mult : ℝ) * σ - 1) *
        Real.exp (-(Real.pi * (w.mult : ℝ) * (w x) ^ 2) * t ^ (2 : ℝ))) ≠ 0 := by
      have hev := hg_eval w
      rw [MeasureTheory.integral_indicator measurableSet_Ioi] at hev
      rw [hev]
      have hm : (0 : ℝ) < (w.mult : ℝ) := by exact_mod_cast mult_pos (w := w)
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hb _).ne' (by norm_num))
        (Real.Gamma_pos_of_pos (by positivity)).ne'
    by_contra hni; exact hne (MeasureTheory.integral_undef hni)
  have hprod_int : Integrable (fun y : InfinitePlace K → ℝ => ∏ w, g w (y w)) volume :=
    Integrable.fintype_prod_dep hg_int
  have hprod_eq := MeasureTheory.integral_fintype_prod_volume_eq_prod g
  have hprod_nn : ∀ y : InfinitePlace K → ℝ, 0 ≤ ∏ w, g w (y w) :=
    fun y => Finset.prod_nonneg fun w _ => hg_nn w (y w)
  have hlhs_eq : (∫⁻ y in Set.univ.pi fun (_ : InfinitePlace K) => Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((∏ w : InfinitePlace K, (y w) ^ ((w.mult : ℝ) * σ - 1)) *
          Real.exp (-Real.pi * ∑ w : InfinitePlace K, (w.mult : ℝ) * (y w) ^ 2 * (w x) ^ 2))) =
      ∫⁻ y : InfinitePlace K → ℝ, ENNReal.ofReal (∏ w, g w (y w)) := by
    rw [← MeasureTheory.lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Set.univ.pi fun (_ : InfinitePlace K) => Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy]
      congr 1
      have hexp :
          Real.exp (-Real.pi * ∑ w : InfinitePlace K, (w.mult : ℝ) * (y w) ^ 2 * (w x) ^ 2) =
          ∏ w : InfinitePlace K,
            Real.exp (-(Real.pi * (w.mult : ℝ) * (w x) ^ 2) * (y w) ^ (2 : ℝ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [hexp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      simp [g, Set.indicator_of_mem (hy w (Set.mem_univ w))]
    · rw [Set.indicator_of_notMem hy]
      have h0 : (∏ w, g w (y w)) = 0 := by
        simp only [Set.mem_univ_pi, not_forall] at hy
        rcases hy with ⟨w, hw⟩
        exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [g, Set.indicator_of_notMem hw])
      rw [h0, ENNReal.ofReal_zero]
  rw [hlhs_eq, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hprod_int
    (Filter.Eventually.of_forall hprod_nn), hprod_eq]
  congr 1
  simp_rw [hg_eval]
  -- Simplify the finite product over `w : InfinitePlace K`.
  have h1 : (∏ w : InfinitePlace K,
      (Real.pi * (w.mult : ℝ) * (w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2) *
        (1 / 2) * Real.Gamma ((w.mult : ℝ) * σ / 2)) =
      (∏ w : InfinitePlace K, (1 / 2 : ℝ)) *
      (∏ w : InfinitePlace K, Real.pi ^ (-((w.mult : ℝ) * σ) / 2)) *
      (∏ w : InfinitePlace K, (w.mult : ℝ) ^ (-((w.mult : ℝ) * σ) / 2)) *
      (∏ w : InfinitePlace K, ((w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2)) *
      (∏ w : InfinitePlace K, Real.Gamma ((w.mult : ℝ) * σ / 2)) := by
    simp_rw [Finset.prod_mul_distrib]
    have hsplit : ∀ w : InfinitePlace K,
        (Real.pi * (w.mult : ℝ) * (w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2) =
        Real.pi ^ (-((w.mult : ℝ) * σ) / 2) * (w.mult : ℝ) ^ (-((w.mult : ℝ) * σ) / 2) *
          ((w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2) := fun w => by
      have hm : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg _
      rw [Real.mul_rpow (mul_nonneg Real.pi_pos.le hm) (sq_nonneg _),
        Real.mul_rpow Real.pi_pos.le hm]
    simp_rw [hsplit, Finset.prod_mul_distrib]; ring
  rw [h1]
  have hp_half : (∏ _w : InfinitePlace K, (1 / 2 : ℝ)) =
      (2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, one_div, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2
    have hcard : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K := by
      have h := NumberField.InfinitePlace.sum_eq_sum_add_sum (K := K) (fun _ => (1 : ℕ))
      simpa [nrRealPlaces, nrComplexPlaces] using h
    exact_mod_cast hcard
  have hp_pi : (∏ w : InfinitePlace K, Real.pi ^ (-((w.mult : ℝ) * σ) / 2)) =
      ((Real.sqrt Real.pi) ^ Module.finrank ℚ K) ^ (-σ) := by
    rw [← Real.rpow_sum_of_pos Real.pi_pos]
    have hsum : (∑ w : InfinitePlace K, -((w.mult : ℝ) * σ) / 2) =
        -(Module.finrank ℚ K : ℝ) * σ / 2 := by
      have hm : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast sum_mult_eq (K := K)
      rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.sum_mul, hm]; ring
    rw [hsum, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hp_mult : (∏ w : InfinitePlace K, (w.mult : ℝ) ^ (-((w.mult : ℝ) * σ) / 2)) =
      ((2 : ℝ) ^ nrComplexPlaces K) ^ (-σ) := by
    rw [NumberField.InfinitePlace.prod_eq_prod_mul_prod]
    have hreal : (∏ w : {w : InfinitePlace K // IsReal w},
        (w.1.mult : ℝ) ^ (-((w.1.mult : ℝ) * σ) / 2)) = 1 :=
      Finset.prod_eq_one fun w _ => by rw [mult_isReal w]; simp
    have hcomp : (∏ w : {w : InfinitePlace K // IsComplex w},
        (w.1.mult : ℝ) ^ (-((w.1.mult : ℝ) * σ) / 2)) = ((2 : ℝ) ^ nrComplexPlaces K) ^ (-σ) := by
      have hterm : ∀ w : {w : InfinitePlace K // IsComplex w},
          (w.1.mult : ℝ) ^ (-((w.1.mult : ℝ) * σ) / 2) = (2 : ℝ) ^ (-σ) := fun w => by
        rw [mult_isComplex w]; congr 1; push_cast; ring
      simp_rw [hterm, Finset.prod_const, Finset.card_univ]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-σ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [hreal, one_mul, hcomp]
  have hp_norm : (∏ w : InfinitePlace K, ((w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2)) =
      |(Algebra.norm ℚ x : ℝ)| ^ (-σ) := by
    have hterm : ∀ w : InfinitePlace K,
        ((w x) ^ 2) ^ (-((w.mult : ℝ) * σ) / 2) = ((w x) ^ w.mult) ^ (-σ) := fun w => by
      have hw_nn : 0 ≤ w x := apply_nonneg w x
      rw [← Real.rpow_natCast (w x) 2, ← Real.rpow_mul hw_nn,
        ← Real.rpow_natCast (w x) w.mult, ← Real.rpow_mul hw_nn]
      congr 1; push_cast; ring
    simp_rw [hterm, Real.finsetProd_rpow _ _ (fun w _ => pow_nonneg (apply_nonneg w x) _)]
    rw [NumberField.InfinitePlace.prod_eq_abs_norm]
    norm_cast
  have hp_gamma : (∏ w : InfinitePlace K, Real.Gamma ((w.mult : ℝ) * σ / 2)) =
      (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K := by
    rw [NumberField.InfinitePlace.prod_eq_prod_mul_prod]
    congr 1
    · have ht : ∀ w : {w : InfinitePlace K // IsReal w},
          Real.Gamma ((w.1.mult : ℝ) * σ / 2) = Real.Gamma (σ / 2) := fun w => by
        rw [mult_isReal w]; simp
      simp_rw [ht, Finset.prod_const, Finset.card_univ]
    · have ht : ∀ w : {w : InfinitePlace K // IsComplex w},
          Real.Gamma ((w.1.mult : ℝ) * σ / 2) = Real.Gamma σ := fun w => by
        rw [mult_isComplex w]; congr 1; push_cast; ring
      simp_rw [ht, Finset.prod_const, Finset.card_univ]
  rw [hp_half, hp_pi, hp_mult, hp_norm, hp_gamma,
    Real.mul_rpow (by positivity) (by positivity)]
  ring

/-- Pullback of the product Gaussian along `expMapBasis` on `realSpace K`. -/
lemma lintegral_expMapBasis_gaussian {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    (∫⁻ z : realSpace K,
      ENNReal.ofReal (Real.exp ((Module.finrank ℚ K : ℝ) * σ * z w₀) *
        Real.exp (-Real.pi *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis z w) ^ 2 * (w x) ^ 2))) =
    ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / ((Module.finrank ℚ K : ℝ) * regulator K) *
      (2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) *
      ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ Module.finrank ℚ K) ^ (-σ) *
      |(Algebra.norm ℚ x : ℝ)| ^ (-σ) *
      (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) := by
  let f : (InfinitePlace K → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((∏ w : InfinitePlace K, (y w) ^ ((w.mult : ℝ) * σ - 1)) *
      Real.exp (-Real.pi * ∑ w : InfinitePlace K, (w.mult : ℝ) * (y w) ^ 2 * (w x) ^ 2))
  have hf_meas : Measurable f := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · refine Finset.measurable_prod _ fun w _ => ?_
      exact (measurable_pi_apply w).pow_const _
    · refine Real.measurable_exp.comp (measurable_const.mul ?_)
      refine Finset.measurable_sum _ fun w _ => ?_
      exact (measurable_const.mul ((measurable_pi_apply w).pow_const 2)).mul measurable_const
  have hchg := setLIntegral_expMapBasis_image (K := K) (s := Set.univ) MeasurableSet.univ hf_meas
  rw [expMapBasis_image_univ K, Measure.restrict_univ] at hchg
  -- Identify the integrand on the RHS of `setLIntegral_expMapBasis_image`!
  have hint_eq : (∫⁻ z : realSpace K,
        ENNReal.ofReal (Real.exp (z w₀ * Module.finrank ℚ K)) *
          (∏ i : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal (expMapBasis z i.1))⁻¹ *
          f (expMapBasis z)) =
      ∫⁻ z : realSpace K,
        ENNReal.ofReal (Real.exp ((Module.finrank ℚ K : ℝ) * σ * z w₀) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis z w) ^ 2 * (w x) ^ 2)) := by
    refine lintegral_congr fun z => ?_
    have hy_pos : ∀ w : InfinitePlace K, 0 < expMapBasis z w := expMapBasis_pos z
    have hprod_y : Real.exp (z w₀ * Module.finrank ℚ K) *
        (∏ i : {w : InfinitePlace K // IsComplex w}, expMapBasis z i.1)⁻¹ =
        ∏ w : InfinitePlace K, expMapBasis z w := by
      have hp := prod_expMapBasis_pow z
      rw [← Real.exp_nat_mul, mul_comm (Module.finrank ℚ K : ℝ) (z w₀)] at hp
      rw [← hp,
        NumberField.InfinitePlace.prod_eq_prod_mul_prod (fun w => (expMapBasis z w) ^ w.mult),
        NumberField.InfinitePlace.prod_eq_prod_mul_prod (fun w => expMapBasis z w)]
      have hreal : (∏ w : {w : InfinitePlace K // IsReal w}, (expMapBasis z w.1) ^ w.1.mult) =
          ∏ w : {w : InfinitePlace K // IsReal w}, expMapBasis z w.1 :=
        Finset.prod_congr rfl fun w _ => by rw [mult_isReal w, pow_one]
      have hcomp : (∏ w : {w : InfinitePlace K // IsComplex w}, (expMapBasis z w.1) ^ w.1.mult) =
          (∏ w : {w : InfinitePlace K // IsComplex w}, expMapBasis z w.1) ^ 2 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun w _ => by rw [mult_isComplex w]
      rw [hreal, hcomp, sq, mul_assoc, mul_assoc,
        mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun w _ => (hy_pos w.1).ne'), mul_one]
    have hpow_combine : (∏ w : InfinitePlace K, expMapBasis z w) *
        (∏ w : InfinitePlace K, (expMapBasis z w) ^ ((w.mult : ℝ) * σ - 1)) =
        Real.exp ((Module.finrank ℚ K : ℝ) * σ * z w₀) := by
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ w : InfinitePlace K,
          expMapBasis z w * (expMapBasis z w) ^ ((w.mult : ℝ) * σ - 1) =
            ((expMapBasis z w) ^ w.mult) ^ σ := fun w => by
        rw [← Real.rpow_one_add' (hy_pos w).le (by
          have : 0 < (w.mult : ℝ) * σ := mul_pos (by exact_mod_cast mult_pos (w := w)) hσ
          linarith), show 1 + ((w.mult : ℝ) * σ - 1) = (w.mult : ℝ) * σ by ring,
          ← Real.rpow_natCast (expMapBasis z w) w.mult, ← Real.rpow_mul (hy_pos w).le]
      simp_rw [hterm, Real.finsetProd_rpow _ _ (fun w _ => pow_nonneg (hy_pos w).le _),
        prod_expMapBasis_pow, ← Real.exp_nat_mul, ← Real.exp_mul]
      congr 1; ring
    have hcomp_prod_pos : 0 < ∏ i : {w : InfinitePlace K // IsComplex w}, expMapBasis z i.1 :=
      Finset.prod_pos fun i _ => hy_pos i.1
    have hprod_ofReal : (∏ i : {w : InfinitePlace K // IsComplex w},
        ENNReal.ofReal (expMapBasis z i.1))⁻¹ =
        ENNReal.ofReal (∏ i : {w : InfinitePlace K // IsComplex w}, expMapBasis z i.1)⁻¹ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hy_pos i.1).le),
        ENNReal.ofReal_inv_of_pos hcomp_prod_pos]
    dsimp only [f]
    rw [hprod_ofReal, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr hcomp_prod_pos.le)),
      hprod_y, ← mul_assoc, hpow_combine]
  rw [hint_eq, lintegral_product_gaussian hx hσ] at hchg
  -- Cancel the constant factor `(2⁻¹)^r₂ * R_K * n` on the RHS of `hchg`.
  set cK : ℝ := (2 : ℝ)⁻¹ ^ nrComplexPlaces K * regulator K * (Module.finrank ℚ K : ℝ)
  have hcK_pos : 0 < cK := by
    have hR := regulator_pos K
    have hn : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    unfold cK; positivity
  have hcK_enn : (2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K * ENNReal.ofReal (regulator K) *
      (Module.finrank ℚ K : ℝ≥0∞) = ENNReal.ofReal cK := by
    have hR := regulator_pos K
    dsimp only [cK]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [hcK_enn] at hchg
  have hcK_ne0 : ENNReal.ofReal cK ≠ 0 := (ENNReal.ofReal_pos.mpr hcK_pos).ne'
  have hcK_neT : ENNReal.ofReal cK ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsol : (∫⁻ z : realSpace K,
        ENNReal.ofReal (Real.exp ((Module.finrank ℚ K : ℝ) * σ * z w₀) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis z w) ^ 2 * (w x) ^ 2))) =
      (ENNReal.ofReal cK)⁻¹ *
        ENNReal.ofReal ((2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) *
          ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ Module.finrank ℚ K) ^ (-σ) *
          |(Algebra.norm ℚ x : ℝ)| ^ (-σ) *
          (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) := by
    rw [hchg, ← mul_assoc, ENNReal.inv_mul_cancel hcK_ne0 hcK_neT, one_mul]
  rw [hsol, ← ENNReal.ofReal_inv_of_pos hcK_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcK_pos.le)]
  congr 1
  dsimp only [cK]
  rw [inv_pow]
  field_simp [(regulator_pos K).ne', (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))).ne']

/-- Folding `ℝ × ({w // w ≠ w₀} → ℝ)` into `realSpace K` preserves Lebesgue measure. -/
lemma lintegral_realSpace_eq_prod (K : Type*) [Field K] [NumberField K]
    (F : realSpace K → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : realSpace K, F z) =
      ∫⁻ v : ℝ, ∫⁻ u : {w : InfinitePlace K // w ≠ w₀} → ℝ, F (unitCoord v u) := by
  let e : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ≃ᵐ realSpace K :=
    { toFun := fun p => unitCoord p.1 p.2
      invFun := fun z => (z w₀, fun w => z w.1)
      left_inv := fun ⟨v, u⟩ =>
        Prod.ext (by simp [unitCoord]) (funext fun w => by simp [unitCoord, w.2])
      right_inv := fun z => by
        ext w; by_cases h : w = w₀ <;> simp [unitCoord, h]
      measurable_toFun := measurable_pi_iff.mpr fun w => by
        by_cases h : w = w₀
        · simp [unitCoord, h]; exact measurable_fst
        · simp [unitCoord, h]
          exact (measurable_pi_apply (⟨w, h⟩ : {w : InfinitePlace K // w ≠ w₀})).comp
            measurable_snd
      measurable_invFun := (measurable_pi_apply w₀).prodMk
        (measurable_pi_iff.mpr fun w => measurable_pi_apply w.1) }
  have hmp : MeasurePreserving e (volume.prod volume) volume := by
    -- Express `e` via `MeasureTheory.measurePreserving_piEquivPiSubtypeProd` on `w = w₀`!
    have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : InfinitePlace K => (volume : Measure ℝ)) (fun w => w = w₀)
    have h2 : MeasurePreserving
        (MeasurableEquiv.piUnique (fun _ : {w : InfinitePlace K // w = w₀} => ℝ))
        (Measure.pi fun _ => (volume : Measure ℝ)) volume := by
      let eq1 : ({w : InfinitePlace K // w = w₀} → ℝ) ≃ᵐ ℝ :=
        MeasurableEquiv.piUnique (fun _ => ℝ)
      have hvol : Measure.map eq1 (Measure.pi fun _ => (volume : Measure ℝ)) = volume := by
        refine Measure.ext fun s hs => ?_
        rw [Measure.map_apply eq1.measurable hs]
        have hpre : eq1 ⁻¹' s = Set.univ.pi (fun _ : {w : InfinitePlace K // w = w₀} => s) := by
          ext f
          simp only [eq1, Set.mem_preimage, MeasurableEquiv.piUnique_apply, Set.mem_univ_pi]
          exact ⟨fun hf ⟨a, ha⟩ => by subst ha; exact hf, fun h => h default⟩
        rw [hpre, Measure.pi_pi]
        simp
      exact ⟨eq1.measurable, hvol⟩
    have hprod : MeasurePreserving
        (Prod.map (⇑(MeasurableEquiv.piUnique
          (fun _ : {w : InfinitePlace K // w = w₀} => ℝ)).symm) id)
        ((volume : Measure ℝ).prod (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ)))
        ((Measure.pi fun _ : {w : InfinitePlace K // w = w₀} => (volume : Measure ℝ)).prod
          (Measure.pi fun _ : {w : InfinitePlace K // w ≠ w₀} => (volume : Measure ℝ))) :=
      h2.symm.prod (MeasurePreserving.id _)
    have hpi_eq :
        (@Measure.pi {w : InfinitePlace K // w = w₀} (fun _ => ℝ) (Fintype.subtypeEq w₀) _
          fun _ => (volume : Measure ℝ)) =
        (@Measure.pi {w : InfinitePlace K // w = w₀} (fun _ => ℝ) (Subtype.fintype _) _
          fun _ => (volume : Measure ℝ)) := by
      congr 1; exact Subsingleton.elim _ _
    rw [hpi_eq] at hprod
    have hcomp := h1.symm.comp hprod
    have hfun : (⇑((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K => ℝ)
          (fun w => w = w₀)).symm) ∘
        Prod.map (⇑(MeasurableEquiv.piUnique (fun _ : {w : InfinitePlace K // w = w₀} => ℝ)).symm)
          id) = (e : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) → realSpace K) := by
      ext ⟨v, u⟩ w
      by_cases h : w = w₀
      · subst h; simp [e, unitCoord]
      · simp [e, unitCoord, h]
    rw [← hfun]; exact hcomp
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
  exact MeasureTheory.lintegral_prod (fun p => F (e p)) (hF.comp e.measurable).aemeasurable

/-- Tiling `{w // w ≠ w₀} → ℝ` by integer translates of `unitCube K`. -/
lemma lintegral_tile_unitCube (K : Type*) [Field K] [NumberField K]
    (G : ({w : InfinitePlace K // w ≠ w₀} → ℝ) → ℝ≥0∞) (_hG : Measurable G) :
    (∑' k : {w : InfinitePlace K // w ≠ w₀} → ℤ,
      ∫⁻ u in unitCube K, G (fun i => u i + (k i : ℝ))) =
      ∫⁻ u : {w : InfinitePlace K // w ≠ w₀} → ℝ, G u := by
  let S : ({w : InfinitePlace K // w ≠ w₀} → ℤ) → Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) :=
    fun k => Set.univ.pi fun i => Set.Ioo (k i : ℝ) ((k i : ℝ) + 1)
  have hS_meas : ∀ k, MeasurableSet (S k) := fun _ =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu1 hu2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have h1 := hu1 i (Set.mem_univ i)
    have h2 := hu2 i (Set.mem_univ i)
    have hk12 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := h1.1.trans h2.2
    have hk21 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := h2.1.trans h1.2
    have : k₁ i < k₂ i + 1 := by exact_mod_cast hk12
    have : k₂ i < k₁ i + 1 := by exact_mod_cast hk21
    exact hi (by omega)
  have hshift : ∀ k, (∫⁻ u in unitCube K, G (fun i => u i + (k i : ℝ))) =
      ∫⁻ u in S k, G u := by
    intro k
    let τ : ({w : InfinitePlace K // w ≠ w₀} → ℝ) → ({w : InfinitePlace K // w ≠ w₀} → ℝ) :=
      fun u i => u i + (k i : ℝ)
    have hmp : MeasurePreserving τ volume volume :=
      MeasureTheory.measurePreserving_pi _ _ fun i =>
        MeasureTheory.measurePreserving_add_right volume (k i : ℝ)
    have hemb : MeasurableEmbedding τ :=
      (Homeomorph.addRight (fun i => (k i : ℝ))).toMeasurableEquiv.measurableEmbedding
    have hpre : τ ⁻¹' S k = unitCube K := by
      ext u; simp only [Set.mem_preimage, S, unitCube, Set.mem_univ_pi, Set.mem_Ioo, τ]
      refine forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb hemb G]
  simp_rw [hshift, ← MeasureTheory.lintegral_iUnion hS_meas hS_disj]
  have hcompl_zero : volume (⋃ k, S k)ᶜ = 0 := by
    have hsub : (⋃ k, S k)ᶜ ⊆
        ⋃ (i : {w : InfinitePlace K // w ≠ w₀}), ⋃ (m : ℤ), {u | u i = (m : ℝ)} := by
      intro u hu
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hu
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
      refine hu (fun i => ⌊u i⌋) fun i _ => ?_
      refine ⟨lt_of_le_of_ne (Int.floor_le (u i)) (fun h => hnot i ⌊u i⌋ h.symm),
        Int.lt_floor_add_one (u i)⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun m => ?_)
    have hpi : {u : {w : InfinitePlace K // w ≠ w₀} → ℝ | u i = (m : ℝ)} =
        Set.univ.pi (fun j => if j = i then {(m : ℝ)} else Set.univ) := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h j; split_ifs with hj
        · subst hj; exact h
        · trivial
      · intro h; simpa using h i
    rw [hpi, MeasureTheory.volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  exact (MeasureTheory.setLIntegral_congr (ae_eq_univ.mpr hcompl_zero)).trans (by simp)

/-- Exact `ENNReal` Mellin unfolding of `heckeF I t - 1` on real `σ > 1`. -/
lemma lintegral_mellin_heckeF {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {σ : ℝ} (hσ : 1 < σ) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * ((heckeF I t).re - 1))) =
      ENNReal.ofReal (constJ K * (archimedeanScale K) ^ σ *
        (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) *
      ∑' J : IdealInClass K (ClassGroup.mk K I)⁻¹,
        ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ)) := by
  have hσ0 : 0 < σ := by linarith
  set n := Module.finrank ℚ K
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  -- Step 1: Express `ENNReal.ofReal ((heckeF I t).re - 1)` as `∫⁻ u in unitCube K, ∑' x ≠ 0, ...`.
  have hinner_t : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ (σ - 1) * ((heckeF I t).re - 1)) =
        ∫⁻ u in unitCube K, ∑' x : {x : I.1 // (x : K) ≠ 0},
          ENNReal.ofReal (t ^ (σ - 1) *
            Real.exp (-Real.pi *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x.1 : K)) ^ 2)) := by
    intro t ht
    have htheta_sub : ∀ u ∈ unitCube K,
        ENNReal.ofReal (thetaIdeal I (heckeY I t u) - 1) =
          ∑' x : {x : I.1 // (x : K) ≠ 0},
            ENNReal.ofReal (Real.exp (-Real.pi *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x.1 : K)) ^ 2)) := by
      intro u _
      have hsumm : Summable fun x : I.1 =>
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x : K)) ^ 2) := by
        rw [← (idealLatticeEquiv I).summable_iff]
        have hs := summable_exp_neg_pi_quadForm_shift
          (basisQuadMatrix_posDef (idealBasis I) (heckeY_pos I ht u)) 0
        refine hs.congr fun z => ?_
        rw [sub_zero, basisQuadMatrix_quadForm]; rfl
      let z0 : ↥I.1 := ⟨0, I.1.zero_mem⟩
      have hsplit := hsumm.tsum_eq_add_tsum_ite z0
      have h0 : Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          (w.mult : ℝ) * heckeY I t u w * (w (z0 : K)) ^ 2) = 1 := by simp [z0]
      have hsub_eq : thetaIdeal I (heckeY I t u) - 1 =
          ∑' x : {x : ↥I.1 // (x : K) ≠ 0},
            Real.exp (-Real.pi *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x.1 : K)) ^ 2) := by
        unfold thetaIdeal
        rw [hsplit, h0, add_sub_cancel_left]
        have hsubtype : (∑' x : ↥I.1, if x = z0 then (0 : ℝ) else
            Real.exp (-Real.pi *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x : K)) ^ 2)) =
            ∑' x : {x : ↥I.1 // x ≠ z0},
              Real.exp (-Real.pi *
                ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x.1 : K)) ^ 2) := by
          rw [← tsum_subtype_eq_of_support_subset (s := {x : ↥I.1 | x ≠ z0}) (fun x hx => by
            intro heq; apply hx; simp [heq])]
          exact tsum_congr fun x => ite_eq_right_iff.mpr fun h => (x.2 h).elim
        rw [hsubtype]
        let e0 : {x : ↥I.1 // x ≠ z0} ≃ {x : ↥I.1 // (x : K) ≠ 0} :=
          Equiv.subtypeEquivRight fun x =>
            ⟨fun h h0 => h (Subtype.ext h0), fun h h0 => h (congr_arg Subtype.val h0)⟩
        exact Equiv.tsum_eq e0 (fun x : {x : ↥I.1 // (x : K) ≠ 0} =>
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x.1 : K)) ^ 2))
      rw [hsub_eq]
      have hsumm_nz : Summable fun x : {x : I.1 // (x : K) ≠ 0} =>
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x.1 : K)) ^ 2) :=
        hsumm.comp_injective Subtype.val_injective
      exact ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) hsumm_nz
    have hre_sub : (heckeF I t).re - 1 = ∫ u in unitCube K, (thetaIdeal I (heckeY I t u) - 1) := by
      unfold heckeF
      rw [Complex.ofReal_re]
      have h1 : (1 : ℝ) = ∫ _u in unitCube K, (1 : ℝ) := by
        simp [Measure.real_def, volume_unitCube]
      have hint_th : IntegrableOn (fun u => thetaIdeal I (heckeY I t u)) (unitCube K) :=
        integrableOn_thetaIdeal_heckeY I ht
      have hint_1 : IntegrableOn (fun _ : {w : InfinitePlace K // w ≠ w₀} → ℝ => (1 : ℝ))
          (unitCube K) :=
        integrableOn_const_unitCube (K := K) 1
      conv_lhs => rw [h1]
      rw [← MeasureTheory.integral_sub hint_th hint_1]
    have hnn_u : ∀ u ∈ unitCube K, 0 ≤ thetaIdeal I (heckeY I t u) - 1 := by
      intro u hu
      by_contra hneg; push Not at hneg
      have hsumm : Summable fun x : ↥I.1 =>
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I t u w * (w (x : K)) ^ 2) := by
        rw [← (idealLatticeEquiv I).summable_iff]
        have hs := summable_exp_neg_pi_quadForm_shift
          (basisQuadMatrix_posDef (idealBasis I) (heckeY_pos I ht u)) 0
        refine hs.congr fun z => ?_
        rw [sub_zero, basisQuadMatrix_quadForm]; rfl
      have hge := hsumm.le_tsum (⟨0, I.1.zero_mem⟩ : ↥I.1) (fun _ _ => Real.exp_nonneg _)
      have h0 : Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          (w.mult : ℝ) * heckeY I t u w * (w ((⟨0, I.1.zero_mem⟩ : ↥I.1) : K)) ^ 2) = 1 := by simp
      rw [h0] at hge
      exact hneg.not_ge (sub_nonneg.mpr hge)
    have hint_diff : IntegrableOn (fun u => thetaIdeal I (heckeY I t u) - 1) (unitCube K) :=
      (integrableOn_thetaIdeal_heckeY I ht).sub (integrableOn_const_unitCube (K := K) 1)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), hre_sub,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_diff
        ((ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)).mpr
          (Filter.Eventually.of_forall hnn_u)),
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u hu => ?_
    rw [htheta_sub u hu, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner_t]
  -- Step 2: Change variables `t = (scaleI I)⁻¹ * exp (n * v)` (`v ∈ ℝ`, `dt / t = n dv`).
  let φt : ℝ → ℝ := fun v => (scaleI I)⁻¹ * Real.exp ((n : ℝ) * v)
  have hφt_pos : ∀ v, 0 < φt v := fun v => mul_pos (inv_pos.mpr (scaleI_pos I)) (Real.exp_pos _)
  have hφt_inj : Function.Injective φt := fun v₁ v₂ h => by
    have h1 := mul_left_cancel₀ (inv_pos.mpr (scaleI_pos I)).ne' h
    have h2 := Real.exp_injective h1
    exact mul_left_cancel₀ hn_pos.ne' h2
  have hφt_img : φt '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext t; constructor
    · rintro ⟨v, _, rfl⟩; exact hφt_pos v
    · intro ht
      refine ⟨Real.log (scaleI I * t) / (n : ℝ), Set.mem_univ _, ?_⟩
      dsimp only [φt]
      rw [mul_div_cancel₀ _ hn_pos.ne', Real.exp_log (mul_pos (scaleI_pos I) ht),
        inv_mul_cancel_left₀ (scaleI_pos I).ne']
  have hφt_deriv : ∀ v, HasDerivAt φt ((n : ℝ) * φt v) v := fun v => by
    have h1 := ((Real.hasDerivAt_exp ((n : ℝ) * v)).comp v
      ((hasDerivAt_id v).const_mul (n : ℝ))).const_mul (scaleI I)⁻¹
    simpa [φt, Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using h1
  rw [← hφt_img,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun v _ => (hφt_deriv v).hasDerivWithinAt) hφt_inj.injOn,
    Measure.restrict_univ]
  -- Pull `(scaleI I)⁻ˢ * n` out and simplify `heckeY I (φt v) u = (expMapBasis (unitCoord v u))^2`!
  have hstep_v : ∀ v : ℝ,
      ENNReal.ofReal |(n : ℝ) * φt v| *
        ∫⁻ u in unitCube K, ∑' x : {x : I.1 // (x : K) ≠ 0},
          ENNReal.ofReal ((φt v) ^ (σ - 1) *
            Real.exp (-Real.pi *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * heckeY I (φt v) u w * (w (x.1 : K)) ^ 2)) =
      ENNReal.ofReal ((n : ℝ) * (scaleI I) ^ (-σ)) *
        ∫⁻ u in unitCube K, ∑' x : {x : I.1 // (x : K) ≠ 0},
          ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
            Real.exp (-Real.pi *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
                (w (x.1 : K)) ^ 2)) := by
    intro v
    rw [abs_of_pos (mul_pos hn_pos (hφt_pos v)),
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u _ => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    have hφv := hφt_pos v
    have hsc_pos := scaleI_pos I
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hcoeff : (n : ℝ) * φt v * (φt v) ^ (σ - 1) =
        (n : ℝ) * (scaleI I) ^ (-σ) * Real.exp ((n : ℝ) * σ * v) := by
      have h1 : φt v * (φt v) ^ (σ - 1) = (φt v) ^ σ := by
        rw [← Real.rpow_one_add' hφv.le (by linarith : (1 : ℝ) + (σ - 1) ≠ 0), add_sub_cancel]
      rw [mul_assoc, h1]
      dsimp only [φt]
      rw [Real.mul_rpow (inv_pos.mpr hsc_pos).le (Real.exp_pos _).le,
        Real.inv_rpow hsc_pos.le, ← Real.rpow_neg hsc_pos.le,
        ← Real.exp_mul, ← mul_assoc]
      congr 2; ring
    have hy_eq : ∀ w : InfinitePlace K,
        heckeY I (φt v) u w = (expMapBasis (unitCoord v u) w) ^ 2 := fun w => by
      unfold heckeY
      have hsc : scaleI I * φt v = Real.exp ((n : ℝ) * v) := by
        dsimp only [φt]; rw [mul_inv_cancel_left₀ hsc_pos.ne']
      rw [hsc, ← Real.exp_mul,
        show (n : ℝ) * v * (2 / (n : ℝ)) = 2 * v by field_simp [hn_pos.ne'],
        show Real.exp (2 * v) = (Real.exp v) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf,
        ← mul_pow]
      congr 1
      have h2 := congr_fun (expMapBasis_apply'' (unitCoord v u)) w
      simp only [unitCoord, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at h2
      have huc : unitCoord (K := K) 0 u =
          fun w' => if w' = w₀ then 0 else if h : w' = w₀ then v else u ⟨w', h⟩ := by
        ext w'; by_cases hw : w' = w₀ <;> simp [unitCoord, hw]
      rw [h2, ← huc]
    simp_rw [hy_eq]
    rw [← mul_assoc, hcoeff, mul_assoc]
  simp_rw [hstep_v]
  rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Step 3: Unfold `{x : I.1 // (x : K) ≠ 0}` via `unitIdealEquiv I` + `dirichletUnitEquiv K`!
  let eAll : torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) ×
      IdealInClass K (ClassGroup.mk K I)⁻¹ ≃ {x : ↥I.1 // (x : K) ≠ 0} :=
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((dirichletUnitEquiv K).prodCongr (Equiv.refl _))).trans (unitIdealEquiv I)
  have hunfold : ∀ v : ℝ, ∀ u : {w : InfinitePlace K // w ≠ w₀} → ℝ,
      (∑' x : {x : I.1 // (x : K) ≠ 0},
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
              (w (x.1 : K)) ^ 2))) =
      (torsionOrder K : ℝ≥0∞) *
        ∑' J : IdealInClass K (ClassGroup.mk K I)⁻¹,
          ∑' k : {w : InfinitePlace K // w ≠ w₀} → ℤ,
            ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
              Real.exp (-Real.pi *
                ∑ w : InfinitePlace K, (w.mult : ℝ) *
                  (expMapBasis (unitCoord v (fun i => u i + (k i : ℝ))) w) ^ 2 *
                  (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
    intro v u
    rw [← Equiv.tsum_eq eAll, ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_prod']
    have hterm : ∀ (ζ : torsion K) (k : {w : InfinitePlace K // w ≠ w₀} → ℤ)
        (J : IdealInClass K (ClassGroup.mk K I)⁻¹) (w : InfinitePlace K),
        expMapBasis (unitCoord v u) w * w ((eAll (ζ, k, J) : I.1) : K) =
          expMapBasis (unitCoord v (fun i => u i + (k i : ℝ))) w *
            w ((idealClassRep I J : I.1) : K) := by
      intro ζ k J w
      have hζ_one : w ((ζ.1 : (𝓞 K)ˣ) : K) = 1 := (mem_torsion K).mp ζ.2 w
      have hval : ((eAll (ζ, k, J) : I.1) : K) =
          ((ζ.1 : (𝓞 K)ˣ) : K) *
            (∏ i : {w : InfinitePlace K // w ≠ w₀},
              ((fundSystem K (equivFinRank.symm i) : (𝓞 K)ˣ) : K) ^ k i) *
            ((idealClassRep I J : I.1) : K) := by
        let φK : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
        have hφ : ∀ u : (𝓞 K)ˣ, (algebraMap (𝓞 K) K) (u : 𝓞 K) = ((φK u : Kˣ) : K) :=
          fun _ => rfl
        change (algebraMap (𝓞 K) K) (((ζ.1 : (𝓞 K)ˣ) *
          ∏ i : {w : InfinitePlace K // w ≠ w₀},
            fundSystem K (equivFinRank.symm i) ^ k i : (𝓞 K)ˣ) : 𝓞 K) *
          ((idealClassRep I J : I.1) : K) = _
        rw [hφ, map_mul, map_prod, Units.val_mul]
        congr 1; rw [← hφ ζ.1]; congr 1
        change (Units.coeHom K) (∏ i, φK (fundSystem K (equivFinRank.symm i) ^ k i)) = _
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_zpow, Units.coeHom_apply, Units.val_zpow_eq_zpow_val]; rfl
      rw [hval, map_mul, map_mul, hζ_one, one_mul, map_prod]
      have h1 := congr_fun (expMapBasis_apply' (unitCoord v u)) w
      have h2 := congr_fun (expMapBasis_apply' (unitCoord v (fun i => u i + (k i : ℝ)))) w
      simp only [unitCoord, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, ← mul_assoc, mul_assoc (Real.exp v)]
      congr 2
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hpos : 0 < w ((fundSystem K (equivFinRank.symm i) : (𝓞 K)ˣ) : K) :=
        pos_iff.mpr ((RingOfIntegers.coe_ne_zero_iff).mpr (Units.ne_zero _))
      rw [map_zpow₀, ← Real.rpow_intCast, ← Real.rpow_add hpos]
      simp only [i.2, ↓reduceDIte]
    have hcongr : ∀ ζ k J,
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
              (w ((eAll (ζ, k, J) : I.1) : K)) ^ 2)) =
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) *
              (expMapBasis (unitCoord v (fun i => u i + (k i : ℝ))) w) ^ 2 *
              (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
      intro ζ k J
      congr 4
      refine Finset.sum_congr rfl fun w _ => ?_
      have h := hterm ζ k J w
      calc (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
              (w ((eAll (ζ, k, J) : I.1) : K)) ^ 2
          = (w.mult : ℝ) *
              (expMapBasis (unitCoord v u) w * w ((eAll (ζ, k, J) : I.1) : K)) ^ 2 := by
            ring
        _ = (w.mult : ℝ) * (expMapBasis (unitCoord v (fun i => u i + (k i : ℝ))) w *
              w ((idealClassRep I J : I.1) : K)) ^ 2 := by rw [h]
        _ = _ := by ring
    simp_rw [hcongr]
    let : Fintype (torsion K) := Fintype.ofFinite _
    rw [tsum_eq_sum (s := Finset.univ) (fun _ h => (h (Finset.mem_univ _)).elim),
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    congr 1
    exact ENNReal.tsum_comm
  simp_rw [hunfold]
  -- Establish `Countable (IdealInClass K ...)` from finite fibers of `Ideal.absNorm`.
  have : Countable (Ideal (𝓞 K)) := by
    have : ∀ m : ℕ, Countable {J : Ideal (𝓞 K) // Ideal.absNorm J = m} := fun m =>
      letI : Finite {J : Ideal (𝓞 K) // Ideal.absNorm J = m} :=
        (Ideal.finite_setOfPred_absNorm_eq m).to_subtype
      Finite.to_countable
    exact Function.Injective.countable (f := fun J : Ideal (𝓞 K) =>
      (⟨Ideal.absNorm J, ⟨J, rfl⟩⟩ : Σ m : ℕ, {J : Ideal (𝓞 K) // Ideal.absNorm J = m}))
      fun J₁ J₂ h => congr_arg (fun p : Σ m : ℕ, {J : Ideal (𝓞 K) // Ideal.absNorm J = m} =>
        p.2.1) h
  -- Swap `∫⁻ v`, `∫⁻ u`, `∑' J`, `∑' k` via `lintegral_tsum` (all terms `Measurable`, `≥ 0`).
  have hmeas_term : ∀ (J : IdealInClass K (ClassGroup.mk K I)⁻¹)
      (k : {w : InfinitePlace K // w ≠ w₀} → ℤ) (v : ℝ),
      Measurable fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ =>
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) *
              (expMapBasis (unitCoord v (fun i => u i + (k i : ℝ))) w) ^ 2 *
              (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
    intro J k v
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun w _ => ?_))))
    have hc : Continuous fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ =>
        unitCoord v (fun i => u i + (k i : ℝ)) :=
      continuous_pi fun w' => by
        by_cases h : w' = w₀
        · simp [unitCoord, h]; exact continuous_const
        · simp [unitCoord, h]
          exact (continuous_apply (⟨w', h⟩ : {w : InfinitePlace K // w ≠ w₀})).add continuous_const
    exact (measurable_const.mul
      (((continuous_apply w).comp ((continuous_expMapBasis K).comp hc)).pow 2).measurable).mul
      measurable_const
  have hswap1 : ∀ v : ℝ,
      (∫⁻ u in unitCube K, (torsionOrder K : ℝ≥0∞) *
        ∑' J : IdealInClass K (ClassGroup.mk K I)⁻¹,
          ∑' k : {w : InfinitePlace K // w ≠ w₀} → ℤ,
            ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
              Real.exp (-Real.pi *
                ∑ w : InfinitePlace K, (w.mult : ℝ) *
                  (expMapBasis (unitCoord v (fun i => u i + (k i : ℝ))) w) ^ 2 *
                  (w ((idealClassRep I J : I.1) : K)) ^ 2))) =
      (torsionOrder K : ℝ≥0∞) *
        ∑' J : IdealInClass K (ClassGroup.mk K I)⁻¹,
          ∫⁻ u : {w : InfinitePlace K // w ≠ w₀} → ℝ,
            ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
              Real.exp (-Real.pi *
                ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
                  (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
    intro v
    rw [MeasureTheory.lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
      MeasureTheory.lintegral_tsum fun J =>
        (Measurable.tsum fun k => hmeas_term J k v).aemeasurable]
    congr 1
    refine tsum_congr fun J => ?_
    rw [MeasureTheory.lintegral_tsum fun k => (hmeas_term J k v).aemeasurable]
    have hm0 : Measurable fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ =>
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
              (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
      convert hmeas_term J 0 v using 1
      ext u; simp
    exact lintegral_tile_unitCube K _ hm0
  simp_rw [hswap1]
  rw [MeasureTheory.lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    MeasureTheory.lintegral_tsum fun J => ?_]
  swap
  · refine Measurable.aemeasurable ?_
    have hmeas_vu : Measurable fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) =>
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * p.1) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord p.1 p.2) w) ^ 2 *
              (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_fst))
        (Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun w _ => ?_))))
      have hc : Continuous fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) =>
          unitCoord p.1 p.2 :=
        continuous_pi fun w' => by
          by_cases h : w' = w₀
          · simp [unitCoord, h]; exact continuous_fst
          · simp [unitCoord, h]
            exact (continuous_apply (⟨w', h⟩ : {w : InfinitePlace K // w ≠ w₀})).comp
              continuous_snd
      exact (measurable_const.mul
        (((continuous_apply w).comp ((continuous_expMapBasis K).comp hc)).pow 2).measurable).mul
        measurable_const
    exact hmeas_vu.lintegral_prod_right'
  -- Evaluate each `J`-integral using `expMapBasis` Gaussian formula.
  have hJ_eval : ∀ J : IdealInClass K (ClassGroup.mk K I)⁻¹,
      (∫⁻ v : ℝ, ∫⁻ u : {w : InfinitePlace K // w ≠ w₀} → ℝ,
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * v) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis (unitCoord v u) w) ^ 2 *
              (w ((idealClassRep I J : I.1) : K)) ^ 2))) =
      ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / ((n : ℝ) * regulator K) *
        (2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) *
        ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ n) ^ (-σ) *
        (FractionalIdeal.absNorm I.1 : ℝ) ^ (-σ) *
        (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) *
      ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ)) := by
    intro J
    have hmeas_z : Measurable fun z : realSpace K =>
        ENNReal.ofReal (Real.exp ((n : ℝ) * σ * z w₀) *
          Real.exp (-Real.pi *
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (expMapBasis z w) ^ 2 *
              (w ((idealClassRep I J : I.1) : K)) ^ 2)) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul
        (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply w₀)))
        (Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun w _ =>
          (measurable_const.mul
            (((continuous_apply w).comp (continuous_expMapBasis K)).pow 2).measurable).mul
            measurable_const))))
    have hprod_eq := lintegral_realSpace_eq_prod K _ hmeas_z
    simp only [unitCoord, ↓reduceDIte] at hprod_eq
    rw [← hprod_eq,
      lintegral_expMapBasis_gaussian (idealClassRep I J).2 hσ0,
      norm_idealClassRep I J,
      Real.mul_rpow (Nat.cast_nonneg _) (by exact_mod_cast FractionalIdeal.absNorm_nonneg I.1),
      ← ENNReal.ofReal_mul (by
        have hR := regulator_pos K
        have hG1 := Real.Gamma_pos_of_pos (half_pos hσ0)
        have hG2 := Real.Gamma_pos_of_pos hσ0
        have hI_nn : (0 : ℝ) ≤ (FractionalIdeal.absNorm I.1 : ℝ) := by
          exact_mod_cast FractionalIdeal.absNorm_nonneg I.1
        positivity)]
    congr 1; ring
  simp_rw [hJ_eval, ENNReal.tsum_mul_left, ← mul_assoc]
  congr 1
  -- Combine all real prefactors into `constJ K * (archimedeanScale K) ^ σ * Γ(σ/2)^r₁ * Γ(σ)^r₂`!
  have hI_pos : 0 < (FractionalIdeal.absNorm I.1 : ℝ) := by
    have hne : FractionalIdeal.absNorm I.1 ≠ 0 :=
      mt FractionalIdeal.absNorm_eq_zero_iff.mp (Units.ne_zero I)
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.1) hne.symm
  have hR_pos := regulator_pos K
  have hG1_pos := Real.Gamma_pos_of_pos (half_pos hσ0)
  have hG2_pos := Real.Gamma_pos_of_pos hσ0
  have hsc_pos := scaleI_pos I
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hd_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hscale : (scaleI I) ^ (-σ) =
      (Real.sqrt |(NumberField.discr K : ℝ)|) ^ σ * (FractionalIdeal.absNorm I.1 : ℝ) ^ σ := by
    unfold scaleI
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.mul_rpow (Real.sqrt_nonneg _) hI_pos.le]
  have harch : (archimedeanScale K) ^ σ =
      (Real.sqrt |(NumberField.discr K : ℝ)|) ^ σ *
        ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ n) ^ (-σ) := by
    unfold archimedeanScale
    rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity)]
  have hpow2 : (2 : ℝ) ^ nrComplexPlaces K *
      (2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) = ((2 : ℝ) ^ nrRealPlaces K)⁻¹ := by
    rw [← Real.rpow_natCast (2 : ℝ) (nrComplexPlaces K),
      ← Real.rpow_add zero_lt_two,
      show (nrComplexPlaces K : ℝ) + -(nrRealPlaces K + nrComplexPlaces K : ℝ) =
        -(nrRealPlaces K : ℝ) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hI_cancel : (FractionalIdeal.absNorm I.1 : ℝ) ^ σ *
      (FractionalIdeal.absNorm I.1 : ℝ) ^ (-σ) = 1 := by
    rw [← Real.rpow_add hI_pos, add_neg_cancel, Real.rpow_zero]
  rw [hscale, harch, constJ]
  have hstep : (n : ℝ) * ((Real.sqrt |(NumberField.discr K : ℝ)|) ^ σ *
        (FractionalIdeal.absNorm I.1 : ℝ) ^ σ) * (torsionOrder K : ℝ) *
      ((2 : ℝ) ^ nrComplexPlaces K / ((n : ℝ) * regulator K) *
        (2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ)) *
        ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ n) ^ (-σ) *
        (FractionalIdeal.absNorm I.1 : ℝ) ^ (-σ) *
        (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) =
      ((torsionOrder K : ℝ) / regulator K) *
        ((2 : ℝ) ^ nrComplexPlaces K * (2 : ℝ) ^ (-(nrRealPlaces K + nrComplexPlaces K : ℝ))) *
        ((FractionalIdeal.absNorm I.1 : ℝ) ^ σ * (FractionalIdeal.absNorm I.1 : ℝ) ^ (-σ)) *
        ((Real.sqrt |(NumberField.discr K : ℝ)|) ^ σ *
          ((2 : ℝ) ^ nrComplexPlaces K * (Real.sqrt Real.pi) ^ n) ^ (-σ)) *
        (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K := by
    field_simp [hn_pos.ne', (regulator_pos K).ne']
  rw [hstep, hpow2, hI_cancel, mul_one]
  field_simp [(regulator_pos K).ne']

/-- Partitioning all nonzero integral ideals by ideal class recovers `NumberField.dedekindZeta`
on real `σ > 1`. -/
lemma tsum_idealInClass_eq_dedekindZeta {K : Type*} [Field K] [NumberField K]
    (eC : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K)) {σ : ℝ} (hσ : 1 < σ) :
    (∑ c : ClassGroup (𝓞 K), ∑' J : IdealInClass K (eC c),
      ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ))) =
    ENNReal.ofReal (NumberField.dedekindZeta K (σ : ℂ)).re := by
  have hsum_cls : (∑ c : ClassGroup (𝓞 K), ∑' J : IdealInClass K (eC c),
        ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ))) =
      ∑' J : (Ideal (𝓞 K))⁰, ENNReal.ofReal ((Ideal.absNorm J.1 : ℝ) ^ (-σ)) := by
    rw [Fintype.sum_equiv eC _ (fun c => ∑' J : IdealInClass K c,
      ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ))) fun _ => rfl]
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    let eSig : (Σ c : ClassGroup (𝓞 K), IdealInClass K c) ≃ (Ideal (𝓞 K))⁰ :=
      { toFun := fun p => p.2.1
        invFun := fun J => ⟨ClassGroup.mk K (FractionalIdeal.mk0 K J), ⟨J, rfl⟩⟩
        left_inv := fun ⟨c, ⟨J, hc⟩⟩ => by subst hc; rfl
        right_inv := fun _ => rfl }
    exact (ENNReal.tsum_sigma' (f := fun p : Σ c : ClassGroup (𝓞 K), IdealInClass K c =>
      ENNReal.ofReal ((Ideal.absNorm p.2.1.1 : ℝ) ^ (-σ)))).symm.trans
      (Equiv.tsum_eq eSig fun J : (Ideal (𝓞 K))⁰ =>
        ENNReal.ofReal ((Ideal.absNorm J.1 : ℝ) ^ (-σ)))
  rw [hsum_cls]
  -- Group `(Ideal (𝓞 K))⁰` by `Ideal.absNorm J.1 = m` (`m ≥ 1`).
  have hnorm_group : (∑' J : (Ideal (𝓞 K))⁰, ENNReal.ofReal ((Ideal.absNorm J.1 : ℝ) ^ (-σ))) =
      ∑' m : ℕ, ENNReal.ofReal (if m = 0 then 0 else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (m : ℝ) ^ (-σ)) := by
    let eFib : (Σ m : ℕ, {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm J.1 = m}) ≃ (Ideal (𝓞 K))⁰ :=
      { toFun := fun p => p.2.1
        invFun := fun J => ⟨Ideal.absNorm J.1, ⟨J, rfl⟩⟩
        left_inv := fun ⟨m, ⟨J, hm⟩⟩ => by subst hm; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.tsum_eq eFib, ENNReal.tsum_sigma']
    refine tsum_congr fun m => ?_
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, ENNReal.ofReal_zero]
      refine ENNReal.tsum_eq_zero.mpr fun ⟨J, hJ⟩ => ?_
      exfalso
      exact mem_nonZeroDivisors_iff_ne_zero.mp J.2 (Ideal.absNorm_eq_zero_iff.mp hJ)
    · simp only [hm, ↓reduceIte]
      have hterm : (∑' x : {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm J.1 = m},
          ENNReal.ofReal ((Ideal.absNorm (eFib ⟨m, x⟩).1 : ℝ) ^ (-σ))) =
          ∑' _x : {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm J.1 = m},
            ENNReal.ofReal ((m : ℝ) ^ (-σ)) :=
        tsum_congr fun x => by
          change ENNReal.ofReal ((Ideal.absNorm x.1.1 : ℝ) ^ (-σ)) = _
          rw [x.2]
      rw [hterm]
      have hfin : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = m} :=
        (Ideal.finite_setOfPred_absNorm_eq m).to_subtype
      let eSub : {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm J.1 = m} ≃
          {I : Ideal (𝓞 K) // Ideal.absNorm I = m} :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, mem_nonZeroDivisors_iff_ne_zero.mpr fun h =>
            hm (by rw [← x.2, h, Ideal.zero_eq_bot, Ideal.absNorm_bot])⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have : Finite {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm J.1 = m} :=
        Finite.of_equiv _ eSub.symm
      let : Fintype {J : (Ideal (𝓞 K))⁰ // Ideal.absNorm J.1 = m} := Fintype.ofFinite _
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, Nat.card_congr eSub,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hnorm_group]
  have hzeta_summ := lSeriesSummable_dedekindZeta K (s := (σ : ℂ)) (by simpa using hσ)
  have hzeta_re : (NumberField.dedekindZeta K (σ : ℂ)).re =
      ∑' m : ℕ, (if m = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (m : ℝ) ^ (-σ)) := by
    rw [dedekindZeta_eq_LSeries_idealCount, LSeries, Complex.re_tsum hzeta_summ]
    refine tsum_congr fun m => ?_
    unfold LSeries.term idealCount
    split_ifs with hm
    · simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow hm_pos.le, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsumm_re : Summable fun m : ℕ =>
      if m = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (m : ℝ) ^ (-σ) := by
    refine (Complex.hasSum_re hzeta_summ.hasSum).summable.congr fun m => ?_
    unfold LSeries.term idealCount
    split_ifs with hm
    · simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow hm_pos.le, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hzeta_re, ENNReal.ofReal_tsum_of_nonneg (fun m => by
    split_ifs
    · exact le_rfl
    · positivity) hsumm_re]

/-- Identification of `(heckeWeakFEPair K).Λ` AND `(heckeWeakFEPair K).symm.Λ` on real `σ > 1`. -/
lemma heckeWeakFEPair_Λ_eq_of_real (K : Type*) [Field K] [NumberField K] {σ : ℝ} (hσ : 1 < σ) :
    (heckeWeakFEPair K).Λ (σ : ℂ) =
      (constJ K : ℂ) * gammaFactor K (σ : ℂ) * NumberField.dedekindZeta K (σ : ℂ) ∧
    (heckeWeakFEPair K).symm.Λ (σ : ℂ) =
      (constJ K : ℂ) * gammaFactor K (σ : ℂ) * NumberField.dedekindZeta K (σ : ℂ) := by
  have hσ0 : 0 < σ := by linarith
  have hgf_real : gammaFactor K (σ : ℂ) =
      (((archimedeanScale K) ^ σ * (Real.Gamma (σ / 2)) ^ nrRealPlaces K *
        (Real.Gamma σ) ^ nrComplexPlaces K : ℝ) : ℂ) := by
    unfold gammaFactor
    rw [← Complex.ofReal_cpow (archimedeanScale_pos K).le,
      show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast; rfl
  have hzeta_im : (NumberField.dedekindZeta K (σ : ℂ)).im = 0 := by
    rw [dedekindZeta_eq_LSeries_idealCount, LSeries,
      Complex.im_tsum (lSeriesSummable_dedekindZeta K (s := (σ : ℂ)) (by simpa using hσ))]
    have hz0 : ∀ m : ℕ, (LSeries.term (idealCount K) (σ : ℂ) m).im = 0 := fun m => by
      unfold LSeries.term idealCount
      split_ifs with hm
      · simp
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
          ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow hm_pos.le, ← Complex.ofReal_mul, Complex.ofReal_im]
    simp_rw [hz0]; exact tsum_zero
  have hzeta_nn : 0 ≤ (NumberField.dedekindZeta K (σ : ℂ)).re := by
    rw [dedekindZeta_eq_LSeries_idealCount, LSeries,
      Complex.re_tsum (lSeriesSummable_dedekindZeta K (s := (σ : ℂ)) (by simpa using hσ))]
    refine tsum_nonneg fun m => ?_
    unfold LSeries.term idealCount
    split_ifs with hm
    · simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow hm_pos.le, ← Complex.ofReal_mul, Complex.ofReal_re]
      positivity
  have hzeta_real : NumberField.dedekindZeta K (σ : ℂ) =
      (((NumberField.dedekindZeta K (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [hzeta_im])
  -- Helper proving `mellin (∑ c, heckeF (rep c) · - 1) σ = constJ * gammaFactor σ * dedekindZeta σ`
  -- for ANY family `rep : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ` whose inverse classes
  -- permute `ClassGroup (𝓞 K)`.
  have hgeneral : ∀ (rep : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
      (eC : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K))
      (_he : ∀ c, (ClassGroup.mk K (rep c))⁻¹ = eC c)
      (hm : HasMellin (fun t => (∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) -
        (NumberField.classNumber K : ℂ)) (σ : ℂ) (mellin (fun t =>
          (∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) -
          (NumberField.classNumber K : ℂ)) (σ : ℂ))),
      mellin (fun t => (∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) -
        (NumberField.classNumber K : ℂ)) (σ : ℂ) =
        (constJ K : ℂ) * gammaFactor K (σ : ℂ) * NumberField.dedekindZeta K (σ : ℂ) := by
    intro rep eC he hm
    have hsub_real : ∀ t : ℝ, (∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) -
        (NumberField.classNumber K : ℂ) =
        ((∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1) : ℝ) : ℂ) := fun t => by
      have him : ∀ c, heckeF (rep c) t = (((heckeF (rep c) t).re : ℝ) : ℂ) := fun c => by
        unfold heckeF; rw [Complex.ofReal_re]
      have hsum_re : (∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) =
          ((∑ c : ClassGroup (𝓞 K), (heckeF (rep c) t).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun c _ => him c
      rw [hsum_re, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, Complex.ofReal_sub, NumberField.classNumber]
      push_cast; rfl
    have hint_real : IntegrableOn (fun t : ℝ => t ^ (σ - 1) *
        ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1)) (Set.Ioi 0) := by
      have h1 := hm.1.re
      refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
      change ((t : ℂ) ^ ((σ : ℂ) - 1) *
        ((∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) - (NumberField.classNumber K : ℂ))).re = _
      rw [hsub_real t, show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hmel_eq : mellin (fun t => (∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) -
          (NumberField.classNumber K : ℂ)) (σ : ℂ) =
        ((∫ t in Set.Ioi (0 : ℝ), t ^ (σ - 1) *
          ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1) : ℝ) : ℂ) := by
      unfold mellin
      have hcongr : Set.EqOn
          (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) •
            ((∑ c : ClassGroup (𝓞 K), heckeF (rep c) t) - (NumberField.classNumber K : ℂ)))
          (fun t : ℝ => ((t ^ (σ - 1) *
            ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1) : ℝ) : ℂ)) (Set.Ioi 0) := by
        intro t ht
        dsimp only
        rw [smul_eq_mul, hsub_real t, show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
      exact integral_ofReal
    rw [hmel_eq, hgf_real, hzeta_real]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    -- Both sides are nonnegative reals; compare their `ENNReal.ofReal` values!
    have hnn_int : ∀ t ∈ Set.Ioi (0 : ℝ),
        0 ≤ t ^ (σ - 1) * ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1) := by
      intro t ht
      refine mul_nonneg (Real.rpow_nonneg ht.le _) (Finset.sum_nonneg fun c _ => ?_)
      have h1 : (1 : ℝ) = ∫ _u in unitCube K, (1 : ℝ) := by
        simp [Measure.real_def, volume_unitCube]
      unfold heckeF; rw [Complex.ofReal_re, h1, sub_nonneg]
      refine MeasureTheory.setIntegral_mono_on
        (integrableOn_const_unitCube (K := K) 1) (integrableOn_thetaIdeal_heckeY (rep c) ht)
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u _ => ?_
      have hsumm : Summable fun x : ↥(rep c).1 =>
          Real.exp (-Real.pi * ∑ w : InfinitePlace K,
            (w.mult : ℝ) * heckeY (rep c) t u w * (w (x : K)) ^ 2) := by
        rw [← (idealLatticeEquiv (rep c)).summable_iff]
        have hs := summable_exp_neg_pi_quadForm_shift
          (basisQuadMatrix_posDef (idealBasis (rep c)) (heckeY_pos (rep c) ht u)) 0
        refine hs.congr fun z => by rw [sub_zero, basisQuadMatrix_quadForm]; rfl
      have hge := hsumm.le_tsum (⟨0, (rep c).1.zero_mem⟩ : ↥(rep c).1)
        (fun _ _ => Real.exp_nonneg _)
      simpa [thetaIdeal] using hge
    have hrhs_nn : 0 ≤ constJ K * ((archimedeanScale K) ^ σ *
        (Real.Gamma (σ / 2)) ^ nrRealPlaces K * (Real.Gamma σ) ^ nrComplexPlaces K) *
        (NumberField.dedekindZeta K (σ : ℂ)).re := by
      have := constJ_pos K
      have := archimedeanScale_pos K
      have := Real.Gamma_pos_of_pos (half_pos hσ0)
      have := Real.Gamma_pos_of_pos hσ0
      positivity
    have hlhs_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), t ^ (σ - 1) *
        ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi hnn_int
    rw [← ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_real
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hnn_int))]
    have hsplit_sum : (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (σ - 1) * ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1))) =
        ∑ c : ClassGroup (𝓞 K),
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * ((heckeF (rep c) t).re - 1)) := by
      have hcongr : Set.EqOn
          (fun t : ℝ => ENNReal.ofReal (t ^ (σ - 1) *
            ∑ c : ClassGroup (𝓞 K), ((heckeF (rep c) t).re - 1)))
          (fun t : ℝ => ∑ c : ClassGroup (𝓞 K),
            ENNReal.ofReal (t ^ (σ - 1) * ((heckeF (rep c) t).re - 1))) (Set.Ioi 0) := by
        intro t ht
        dsimp only
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        intro c _
        refine mul_nonneg (Real.rpow_nonneg ht.le _) ?_
        have h1 : (1 : ℝ) = ∫ _u in unitCube K, (1 : ℝ) := by
          simp [Measure.real_def, volume_unitCube]
        unfold heckeF; rw [Complex.ofReal_re, h1, sub_nonneg]
        refine MeasureTheory.setIntegral_mono_on
          (integrableOn_const_unitCube (K := K) 1) (integrableOn_thetaIdeal_heckeY (rep c) ht)
          (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u _ => ?_
        have hsumm : Summable fun x : ↥(rep c).1 =>
            Real.exp (-Real.pi * ∑ w : InfinitePlace K,
              (w.mult : ℝ) * heckeY (rep c) t u w * (w (x : K)) ^ 2) := by
          rw [← (idealLatticeEquiv (rep c)).summable_iff]
          have hs := summable_exp_neg_pi_quadForm_shift
            (basisQuadMatrix_posDef (idealBasis (rep c)) (heckeY_pos (rep c) ht u)) 0
          refine hs.congr fun z => by rw [sub_zero, basisQuadMatrix_quadForm]; rfl
        simpa [thetaIdeal] using hsumm.le_tsum (⟨0, (rep c).1.zero_mem⟩ : ↥(rep c).1)
          (fun _ _ => Real.exp_nonneg _)
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hcongr,
        MeasureTheory.lintegral_finsetSum']
      intro c _
      refine (ENNReal.measurable_ofReal.comp_aemeasurable ?_)
      have hc : ContinuousOn (fun t : ℝ => t ^ (σ - 1) * ((heckeF (rep c) t).re - 1)) (Set.Ioi 0) :=
        (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ht.ne').mul
          ((Complex.continuous_re.comp_continuousOn
            (continuousOn_heckeF (rep c))).sub continuousOn_const)
      exact hc.aemeasurable measurableSet_Ioi
    rw [hsplit_sum]
    simp_rw [lintegral_mellin_heckeF _ hσ, ← Finset.mul_sum]
    have hreidx : (∑ c : ClassGroup (𝓞 K),
        ∑' J : IdealInClass K (ClassGroup.mk K (rep c))⁻¹,
          ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ))) =
        ∑ c : ClassGroup (𝓞 K),
          ∑' J : IdealInClass K (eC c),
            ENNReal.ofReal ((Ideal.absNorm J.1.1 : ℝ) ^ (-σ)) :=
      Finset.sum_congr rfl fun c _ => by rw [he c]
    rw [hreidx, tsum_idealInClass_eq_dedekindZeta eC hσ,
      ← ENNReal.ofReal_mul (by
        have := constJ_pos K; have := archimedeanScale_pos K
        have := Real.Gamma_pos_of_pos (half_pos hσ0); have := Real.Gamma_pos_of_pos hσ0
        positivity)]
    congr 1; ring
  constructor
  · have hm := (heckeWeakFEPair K).hasMellin (s := (σ : ℂ))
      (by change (1 : ℝ) < ((σ : ℂ)).re; simpa using hσ)
    rw [← hm.2]
    exact hgeneral classRep (Equiv.inv (ClassGroup (𝓞 K))) (fun c => by rw [classRep_mk]; rfl)
      ⟨hm.1, rfl⟩
  · have hm := (heckeWeakFEPair K).symm.hasMellin (s := (σ : ℂ))
      (by change (1 : ℝ) < ((σ : ℂ)).re; simpa using hσ)
    rw [← hm.2]
    let d1 : ClassGroup (𝓞 K) := ClassGroup.mk K (dualUnit (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
    have hdual_cls : ∀ c : ClassGroup (𝓞 K),
        (ClassGroup.mk K (dualUnit (classRep c)))⁻¹ = d1⁻¹ * c := fun c => by
      have hmul : dualUnit (classRep c) = dualUnit 1 * (classRep c)⁻¹ := by
        ext1
        simp only [Units.val_mul, dualUnit_val]
        have hinv : ((classRep c)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ).1 = ((classRep c).1)⁻¹ :=
          mul_left_cancel₀ (Units.ne_zero (classRep c))
            (by rw [mul_inv_cancel₀ (Units.ne_zero _)]; exact Units.mul_inv (classRep c))
        rw [hinv]
        exact FractionalIdeal.dual_eq_mul_inv ℤ ℚ (classRep c).1
      rw [hmul, map_mul, map_inv, classRep_mk, mul_inv_rev, inv_inv, mul_comm]
    exact hgeneral (fun c => dualUnit (classRep c)) (Equiv.mulLeft d1⁻¹) hdual_cls ⟨hm.1, rfl⟩

/-! ### Part 4: Identity Principle & `exists_hasCompletedDedekindZeta` -/

/-- **Unconditional Analytic Continuation & Functional Equation (`ARTIN-B3`)**:
Every number field `K` admits `(Z, ξ)` satisfying `HasCompletedDedekindZeta K Z ξ`. -/
theorem exists_hasCompletedDedekindZeta (K : Type*) [Field K] [NumberField K] :
    ∃ Z ξ : ℂ → ℂ, HasCompletedDedekindZeta K Z ξ := by
  let P := heckeWeakFEPair K
  -- Step 1: Identify `P.Λ`, `P.symm.Λ`, and `constJ K * gammaFactor K * dedekindZeta K` on `U`
  -- by the identity principle from real `σ > 1`.
  let U : Set ℂ := {s : ℂ | 1 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 1).isPreconnected
  let rhs : ℂ → ℂ := fun s =>
    (constJ K : ℂ) * gammaFactor K s * NumberField.dedekindZeta K s
  have hΛ_an : AnalyticOnNhd ℂ P.Λ U :=
    DifferentiableOn.analyticOnNhd (fun s hs => by
      have hs1 : 1 < s.re := hs
      have hPk : (P.k : ℂ) = 1 := by simp [P, heckeWeakFEPair]
      exact (P.differentiableAt_Λ (Or.inl fun h => by rw [h, Complex.zero_re] at hs1; linarith)
        (Or.inl fun h => by rw [h, hPk, Complex.one_re] at hs1; linarith)).differentiableWithinAt)
      hU_open
  have hΛs_an : AnalyticOnNhd ℂ P.symm.Λ U :=
    DifferentiableOn.analyticOnNhd (fun s hs => by
      have hs1 : 1 < s.re := hs
      have hPk : (P.symm.k : ℂ) = 1 := by simp [P, heckeWeakFEPair]
      exact (P.symm.differentiableAt_Λ
        (Or.inl fun h => by rw [h, Complex.zero_re] at hs1; linarith)
        (Or.inl fun h => by rw [h, hPk, Complex.one_re] at hs1; linarith)).differentiableWithinAt)
      hU_open
  have hrhs_an : AnalyticOnNhd ℂ rhs U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro s hs
    have hs1 : 1 < s.re := hs
    have hA : (archimedeanScale K : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (archimedeanScale_pos K).ne'
    have hgf : DifferentiableAt ℂ (gammaFactor K) s := by
      unfold gammaFactor
      have hnp : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h => by
        have := congr_arg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hnp2 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m h => by
        have := congr_arg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      exact ((differentiableAt_id.const_cpow (Or.inl hA)).mul
        (((Complex.differentiableAt_Gamma _ hnp2).comp s
          (differentiableAt_id.div_const 2)).pow _)).mul
        ((Complex.differentiableAt_Gamma _ hnp).pow _)
    have hzeta : DifferentiableAt ℂ (NumberField.dedekindZeta K) s :=
      (LSeries_hasDerivAt (f := idealCount K) (s := s)
        (lt_of_le_of_lt (abscissaOfAbsConv_idealCount_le_one K)
          (by exact_mod_cast hs1))).differentiableAt
    exact (((differentiableAt_const _).mul hgf).mul hzeta).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), P.Λ z = rhs z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    rcases hV with ⟨W, hW_open, h2W, hsub⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hW_open 2 h2W
    refine ⟨((2 + δ / 2 : ℝ) : ℂ), hsub ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, show ((2 + δ / 2 : ℝ) : ℂ) - 2 = ((δ / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      linarith
    · intro h
      have := congr_arg Complex.re h; simp at this; linarith
    · exact (heckeWeakFEPair_Λ_eq_of_real K (by linarith : (1 : ℝ) < 2 + δ / 2)).1
  have hfreq_s : ∃ᶠ z in 𝓝[≠] (2 : ℂ), P.symm.Λ z = rhs z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    rcases hV with ⟨W, hW_open, h2W, hsub⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hW_open 2 h2W
    refine ⟨((2 + δ / 2 : ℝ) : ℂ), hsub ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, show ((2 + δ / 2 : ℝ) : ℂ) - 2 = ((δ / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      linarith
    · intro h
      have := congr_arg Complex.re h; simp at this; linarith
    · exact (heckeWeakFEPair_Λ_eq_of_real K (by linarith : (1 : ℝ) < 2 + δ / 2)).2
  have h2U : (2 : ℂ) ∈ U := by simp [U]
  have hΛ_eq_rhs : Set.EqOn P.Λ rhs U :=
    hΛ_an.eqOn_of_preconnected_of_frequently_eq hrhs_an hU_conn h2U hfreq
  have hΛs_eq_rhs : Set.EqOn P.symm.Λ rhs U :=
    hΛs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an hU_conn h2U hfreq_s
  -- Step 2: `P.symm.Λ₀ = P.Λ₀` on `ℂ` (both entire, equal on `U`), so `P.Λ₀ (1 - s) = P.Λ₀ s`.
  have hΛ₀_eq : P.symm.Λ₀ = P.Λ₀ := by
    have hfreq₀ : ∃ᶠ z in 𝓝[≠] (2 : ℂ), P.symm.Λ₀ z = P.Λ₀ z := by
      have hU_mem : U ∈ 𝓝[≠] (2 : ℂ) := nhdsWithin_le_nhds (hU_open.mem_nhds h2U)
      refine (Filter.Eventually.frequently ?_)
      filter_upwards [hU_mem] with s hs
      rw [P.symm_Λ₀_eq s, P.Λ₀_eq s, hΛs_eq_rhs hs, hΛ_eq_rhs hs]
      simp [P, heckeWeakFEPair]
    ext s
    exact ((P.symm.differentiable_Λ₀.differentiableOn.analyticOnNhd
      isOpen_univ).eqOn_of_preconnected_of_frequently_eq
      (P.differentiable_Λ₀.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) hfreq₀)
      (Set.mem_univ s)
  have hΛ₀_symm : ∀ s : ℂ, P.Λ₀ (1 - s) = P.Λ₀ s := fun s => by
    have hfe := P.functional_equation₀ s
    have hP : P.k = 1 ∧ P.ε = 1 := ⟨rfl, rfl⟩
    rw [hP.1, hP.2, Complex.ofReal_one, one_smul, hΛ₀_eq] at hfe
    exact hfe
  -- Step 3: Define entire `ξ` and holomorphic-on-`{1}ᶜ` `Z`!
  let ξ : ℂ → ℂ := fun s =>
    (constJ K : ℂ)⁻¹ * (s * (s - 1) * P.Λ₀ s + (NumberField.classNumber K : ℂ))
  let Z : ℂ → ℂ := fun s => if s = 1 then 0 else ξ s / (s - 1) * invSGammaFactor K s
  have hcJ_ne : (constJ K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (constJ_pos K).ne'
  have hdiff_xi : Differentiable ℂ ξ :=
    (differentiable_const _).mul
      (((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
        P.differentiable_Λ₀).add (differentiable_const _))
  have hfunc_eq : ∀ s : ℂ, ξ (1 - s) = ξ s := fun s => by
    dsimp only [ξ]
    rw [hΛ₀_symm s]; ring
  have hxi_Λ : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → ξ s = (constJ K : ℂ)⁻¹ * (s * (s - 1) * P.Λ s) := by
    intro s hs0 hs1
    dsimp only [ξ]
    congr 1
    have h1 : P.Λ s = P.Λ₀ s - (1 / s) * (NumberField.classNumber K : ℂ) -
        (1 / (1 - s)) * (NumberField.classNumber K : ℂ) := by
      simp [WeakFEPair.Λ, P, heckeWeakFEPair]
    rw [h1]
    have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    field_simp [hs0, h1ms]
    ring
  have hxi_eq : ∀ s : ℂ, (∀ m : ℕ, s ≠ -(m : ℂ)) → s ≠ 1 →
      ξ s = s * (s - 1) * gammaFactor K s * Z s := by
    intro s hs hs1
    simp only [Z, hs1, ↓reduceIte]
    have hs1_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    calc ξ s = ξ s * 1 := (mul_one _).symm
      _ = ξ s * (invSGammaFactor K s * (s * gammaFactor K s)) := by
          rw [invSGammaFactor_mul_s_gammaFactor K hs]
      _ = s * (s - 1) * gammaFactor K s * (ξ s / (s - 1) * invSGammaFactor K s) := by
          field_simp [hs1_sub]
  have hisZeta : ERH.IsDedekindZeta K Z := by
    refine ⟨?_, fun s hs => ?_⟩
    · intro s hs
      have hs1 : s ≠ 1 := hs
      have hev : Z =ᶠ[𝓝 s] fun w => ξ w / (w - 1) * invSGammaFactor K w := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
        have hw' : w ≠ 1 := hw
        simp [Z, hw']
      refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
      exact ((hdiff_xi s).div (differentiableAt_id.sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hs1)).mul (differentiable_invSGammaFactor K s)
    · have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; linarith
      have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
      have hs_np : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h => by
        have := congr_arg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hΛ := hΛ_eq_rhs hs
      dsimp only [rhs] at hΛ
      simp only [Z, hs1, ↓reduceIte]
      rw [hxi_Λ s hs0 hs1, hΛ]
      have hmul := invSGammaFactor_mul_s_gammaFactor K hs_np
      have hs1_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      calc (constJ K : ℂ)⁻¹ * (s * (s - 1) * ((constJ K : ℂ) * gammaFactor K s *
              NumberField.dedekindZeta K s)) / (s - 1) * invSGammaFactor K s
          = ((constJ K : ℂ)⁻¹ * (constJ K : ℂ)) * ((s - 1) / (s - 1)) *
              (invSGammaFactor K s * (s * gammaFactor K s)) * NumberField.dedekindZeta K s := by
            ring
        _ = NumberField.dedekindZeta K s := by
            rw [inv_mul_cancel₀ hcJ_ne, div_self hs1_sub, hmul, one_mul, one_mul, one_mul]
  -- Step 4: Zero-Stirling `strip_growth` with `c = 1 < π / 2`!
  have hstrip : ∃ c < Real.pi / 2, ∃ B : ℝ,
      (fun s : ℂ => (s - 1) * Z s) =O[
        comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ))]
      fun s : ℂ => Real.exp (B * Real.exp (c * |s.im|)) := by
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := norm_heckeWeakFEPair_Λ₀_le_of_strip K
    obtain ⟨C_G, hCG_pos, hCG⟩ := norm_invSGammaFactor_le_of_strip K
    set A : ℝ := (Module.finrank ℚ K : ℝ) * Real.pi + 2
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    set M_tot : ℝ := ((constJ K)⁻¹ * (M₀ + (NumberField.classNumber K : ℝ)) + 1) * C_G
    have hMtot_pos : 0 < M_tot := by
      have := constJ_pos K; dsimp only [M_tot]; positivity
    refine ⟨1, by linarith [Real.pi_gt_three], A, ?_⟩
    refine Asymptotics.IsBigO.of_bound M_tot ?_
    rw [Filter.eventually_inf_principal]
    have hbig : ∀ᶠ s : ℂ in comap (_root_.abs ∘ Complex.im) atTop, 2 ≤ |s.im| :=
      Filter.eventually_comap.mpr ((Filter.eventually_ge_atTop (2 : ℝ)).mono
        fun b hb s hs => by change |s.im| = b at hs; rw [hs]; exact hb)
    filter_upwards [hbig] with s him hs_re
    have hs1 : -(1 / 2 : ℝ) ≤ s.re := by linarith [hs_re.1]
    have hs2 : s.re ≤ 3 / 2 := hs_re.2.le
    have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_im, abs_zero] at him; linarith
    have hmul_eq : (s - 1) * Z s = ξ s * invSGammaFactor K s := by
      simp only [Z, hs_ne1, ↓reduceIte]
      have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
      field_simp [hne]
    rw [hmul_eq, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hxi_norm : ‖ξ s‖ ≤
        (constJ K)⁻¹ * (M₀ + (NumberField.classNumber K : ℝ)) * (|s.im| + 2) ^ 2 := by
      dsimp only [ξ]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (constJ_pos K)]
      have hs_norm : ‖s‖ ≤ |s.im| + 2 := by
        have h1 := Complex.norm_le_abs_re_add_abs_im s
        have hre : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hs1_norm : ‖s - 1‖ ≤ |s.im| + 2 := by
        have h1 := Complex.norm_le_abs_re_add_abs_im (s - 1)
        have hre : |(s - 1).re| ≤ 2 := abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩
        simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
        linarith
      have hsq_ge1 : (1 : ℝ) ≤ (|s.im| + 2) ^ 2 := by nlinarith
      have htri : ‖s * (s - 1) * P.Λ₀ s + (NumberField.classNumber K : ℂ)‖ ≤
          (|s.im| + 2) ^ 2 * M₀ + (NumberField.classNumber K : ℝ) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have h1 : ‖s‖ * ‖s - 1‖ ≤ (|s.im| + 2) ^ 2 := by
          rw [sq]; exact mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 (hM₀ s hs1 hs2) (norm_nonneg _) (by positivity)
        linarith
      have hcls : (NumberField.classNumber K : ℝ) ≤
          (NumberField.classNumber K : ℝ) * (|s.im| + 2) ^ 2 :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hsq_ge1
      have hcomb : ‖s * (s - 1) * P.Λ₀ s + (NumberField.classNumber K : ℂ)‖ ≤
          (M₀ + (NumberField.classNumber K : ℝ)) * (|s.im| + 2) ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr (constJ_pos K)).le
      linarith
    have hpoly_exp : (|s.im| + 2) ^ 2 ≤ Real.exp (2 * |s.im|) := by
      have h1 : |s.im| + 2 ≤ Real.exp |s.im| := by
        have := Real.add_one_le_exp |s.im|
        have h2 : |s.im| ^ 2 / 2 + |s.im| + 1 ≤ Real.exp |s.im| := by
          have := Real.sum_le_exp_of_nonneg (abs_nonneg s.im) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
          norm_num at this
          rw [← sq_abs s.im] at this; linarith
        nlinarith
      have hsq : (|s.im| + 2) ^ 2 ≤ (Real.exp |s.im|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have hexp2 : Real.exp |s.im| ^ 2 = Real.exp (2 * |s.im|) := by
        rw [sq, ← Real.exp_add, ← two_mul]
      rwa [hexp2] at hsq
    have hG_norm := hCG s hs1 hs2 him
    have hexp_dom : Real.exp (A * |s.im|) ≤ Real.exp (A * Real.exp (1 * |s.im|)) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [one_mul]; linarith [Real.add_one_le_exp |s.im|]
    have hcJ_pos := constJ_pos K
    calc ‖ξ s‖ * ‖invSGammaFactor K s‖
        ≤ ((constJ K)⁻¹ * (M₀ + (NumberField.classNumber K : ℝ)) * (|s.im| + 2) ^ 2) *
            (C_G * Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |s.im|)) :=
          mul_le_mul hxi_norm hG_norm (norm_nonneg _) (by positivity)
      _ ≤ M_tot * ((|s.im| + 2) ^ 2 *
            Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |s.im|)) := by
          have h1 : (constJ K)⁻¹ * (M₀ + (NumberField.classNumber K : ℝ)) * C_G ≤ M_tot := by
            dsimp only [M_tot]; nlinarith [hCG_pos]
          have hnn : 0 ≤ (|s.im| + 2) ^ 2 *
              Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |s.im|) := by positivity
          have := mul_le_mul_of_nonneg_right h1 hnn
          linarith
      _ ≤ M_tot * (Real.exp (2 * |s.im|) *
            Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |s.im|)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpoly_exp (Real.exp_nonneg _)) (by positivity)
      _ = M_tot * Real.exp (A * |s.im|) := by
          rw [← Real.exp_add]; congr 2; dsimp only [A]; ring
      _ ≤ M_tot * Real.exp (A * Real.exp (1 * |s.im|)) :=
          mul_le_mul_of_nonneg_left hexp_dom (by positivity)
  exact ⟨Z, ξ, ⟨hisZeta, hdiff_xi, hxi_eq, hfunc_eq, hstrip⟩⟩

end

end ArtinLayerB

