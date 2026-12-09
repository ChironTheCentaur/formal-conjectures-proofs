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

public import Mathlib

/-!
# Cramér (1936) prime gaps, Layer B: the regularized zeta function

`zetaR s = (s - 1) ζ(s)`, filled in by its limit `1` at `s = 1`, is entire
(`differentiable_zetaR`). On `Re s > 0` it equals `s - s (s - 1) ∫_1^∞ {t} t^{-s-1} dt`
(`zetaR_eq_zetaRep`), which gives the growth bound `norm_zetaR_le`. On `Re s = 2` it is bounded
below (`one_third_le_norm_zetaR`). Under the Riemann hypothesis its zeros in `Re s > 0` lie on
`Re s = 1/2` (`re_eq_half_of_zetaR_eq_zero`), and `-ζ'/ζ = 1/(s - 1) - zetaR'/zetaR`
(`LSeries_vonMangoldt_eq_zetaR`).
-/

@[expose] public section

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Cramer1936.LayerB

noncomputable section

/-- `(s - 1) ζ(s)`, filled in at `s = 1` by its limit `1`. -/
def zetaR : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

lemma zetaR_of_ne {s : ℂ} (hs : s ≠ 1) : zetaR s = (s - 1) * riemannZeta s := by
  simp [zetaR, Function.update_of_ne hs]

lemma zetaR_one : zetaR 1 = 1 := by simp [zetaR]

/-- `zetaR` is entire. -/
theorem differentiable_zetaR : Differentiable ℂ zetaR := by
  have hne : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ zetaR s := by
    intro s hs
    have hev : zetaR =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hs)]
        with z hz
      exact zetaR_of_ne (Set.mem_compl_singleton_iff.mp hz)
    exact ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq hev
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact hne s hs
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hne t ht
  · simpa only [zetaR, continuousAt_update_same] using riemannZeta_residue_one

lemma analyticAt_zetaR (s : ℂ) : AnalyticAt ℂ zetaR s :=
  differentiable_zetaR.analyticAt s

lemma zetaR_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : zetaR s ≠ 0 := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  rw [zetaR_of_ne hs1]
  exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_lt_re hs)

/-- `zetaR` has finite analytic order everywhere. -/
lemma analyticOrderAt_zetaR_ne_top (z : ℂ) : analyticOrderAt zetaR z ≠ ⊤ := by
  have h2 : analyticOrderAt zetaR 2 ≠ ⊤ := by
    rw [(analyticAt_zetaR 2).analyticOrderAt_eq_zero.mpr
      (zetaR_ne_zero_of_one_lt_re (by norm_num))]
    exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (fun w _ => analyticAt_zetaR w : AnalyticOnNhd ℂ zetaR univ) isPreconnected_univ
    (mem_univ 2) (mem_univ z) h2

/-! ### The integral representation on `Re s > 0` -/

/-- `∫_1^∞ {t} t^{-(s+1)} dt`. -/
def fractInt (s : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))

lemma norm_fract_mul_cpow_le (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-(s.re + 1)) := by
  rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have h1 : ‖Int.fract t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Int.fract_nonneg t)]; exact (Int.fract_lt_one t).le
  have h2 : (-(s + 1)).re = -(s.re + 1) := by simp
  rw [h2]
  calc ‖Int.fract t‖ * t ^ (-(s.re + 1)) ≤ 1 * t ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = t ^ (-(s.re + 1)) := one_mul _

lemma aestronglyMeasurable_fract_mul_cpow (s : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) μ := by
  refine Measurable.aestronglyMeasurable ?_
  refine (Complex.measurable_ofReal.comp measurable_fract).mul ?_
  exact Complex.measurable_ofReal.pow_const _

lemma integrableOn_fract_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).mono'
    (aestronglyMeasurable_fract_mul_cpow s _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_fract_mul_cpow_le s (lt_trans one_pos ht)

lemma norm_fractInt_le {s : ℂ} (hs : 0 < s.re) : ‖fractInt s‖ ≤ 1 / s.re := by
  unfold fractInt
  calc ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ∫ t in Ioi (1 : ℝ), t ^ (-(s.re + 1)) := by
        refine norm_integral_le_of_norm_le
          (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact norm_fract_mul_cpow_le s (lt_trans one_pos ht)
    _ = 1 / s.re := by
        rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
        have : -(s.re + 1) + 1 = -s.re := by ring
        rw [this]
        field_simp

/-- For `Re s > 1`: `ζ(s) = s / (s - 1) - s ∫_1^∞ {t} t^{-(s+1)} dt`. -/
lemma riemannZeta_eq_fractInt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * fractInt s := by
  have hs0 : 0 < s.re := by linarith
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp [Real.rpow_one]
  have hL := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one (by simpa using hs)
    (LSeriesSummable_one_iff.mpr hs) hO
  rw [LSeries_one_eq_riemannZeta hs] at hL
  rw [hL]
  have hpt : ∀ t ∈ Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht0 : 0 < t := lt_trans one_pos ht
    have hsum : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℝ) : ℂ) := by
      simp
    have hfl : ((⌊t⌋₊ : ℝ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      rw [Int.fract, ← Complex.ofReal_sub]
      congr 1
      rw [sub_sub_cancel, natCast_floor_eq_intCast_floor ht0.le]
    have hcp : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have h1 : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ ((1 : ℂ) + -(s + 1)) := by
        rw [Complex.cpow_add _ _ htc, Complex.cpow_one]
      rw [h1]
      congr 1
      ring
    rw [hsum, hfl, sub_mul, hcp]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub
    (integrableOn_Ioi_cpow_of_lt (by simpa using (by linarith : -s.re < -1)) one_pos)
    (integrableOn_fract_mul_cpow hs0)]
  rw [integral_Ioi_cpow_of_lt (by simpa using (by linarith : -s.re < -1)) one_pos]
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  unfold fractInt
  simp only [Complex.ofReal_one, Complex.one_cpow]
  field_simp
  ring

/-- The integral representation of `zetaR` on `Re s > 0`. -/
def zetaRep (s : ℂ) : ℂ := s - s * (s - 1) * fractInt s

/-- `fractInt` is a Mellin transform, hence differentiable on `Re s > 0`. -/
lemma differentiableAt_fractInt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ fractInt s := by
  let g : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun t => ((Int.fract t : ℝ) : ℂ)
  have hg_le : ∀ t, ‖g t‖ ≤ 1 := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [g, Set.indicator_of_mem ht, Complex.norm_real,
        Real.norm_of_nonneg (Int.fract_nonneg t)]
      exact (Int.fract_lt_one t).le
    · simp [g, Set.indicator_of_notMem ht]
  have hg_meas : Measurable g :=
    Measurable.indicator (f := fun t : ℝ => ((Int.fract t : ℝ) : ℂ))
      (Complex.measurable_ofReal.comp measurable_fract) measurableSet_Ioi
  have hloc : LocallyIntegrableOn g (Ioi 0) := by
    intro x _
    refine ⟨Ioo (x - 1) (x + 1), mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith)
      (by linarith)), ?_⟩
    exact Measure.integrableOn_of_bounded (by simp) hg_meas.aestronglyMeasurable
      (M := 1) (Eventually.of_forall hg_le)
  have htop : g =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simpa using hg_le x
  have hzero : g =O[𝓝[>] 0] fun x : ℝ => x ^ (-(-s.re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have : x ∉ Ioi (1 : ℝ) := fun h => by simp at h; linarith [hx.2]
    simp [g, Set.indicator_of_notMem this]
  have hmd : DifferentiableAt ℂ (mellin g) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by simpa using hs) hzero (by simp)
  have heq : ∀ z : ℂ, 0 < z.re → fractInt z = mellin g (-z) := by
    intro z hz
    unfold fractInt mellin
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    congr 1
    ext t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · have ht0 : t ∈ Ioi (0 : ℝ) := lt_trans one_pos ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht0]
      simp only [g, Set.indicator_of_mem ht, smul_eq_mul]
      rw [mul_comm]
      congr 2
      ring
    · rw [Set.indicator_of_notMem ht]
      by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht0]; simp [g, Set.indicator_of_notMem ht]
      · rw [Set.indicator_of_notMem ht0]
  have hev : fractInt =ᶠ[𝓝 s] fun z => mellin g (-z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact heq z hz
  exact (hmd.comp s differentiableAt_id.neg).congr_of_eventuallyEq hev

lemma differentiableOn_zetaRep : DifferentiableOn ℂ zetaRep {s : ℂ | 0 < s.re} := by
  intro s hs
  unfold zetaRep
  exact (differentiableAt_id.sub ((differentiableAt_id.mul
    (differentiableAt_id.sub_const 1)).mul (differentiableAt_fractInt hs))).differentiableWithinAt

/-- On `Re s > 0`, `zetaR s = s - s (s - 1) ∫_1^∞ {t} t^{-(s+1)} dt`. -/
theorem zetaR_eq_zetaRep {s : ℂ} (hs : 0 < s.re) : zetaR s = zetaRep s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {s : ℂ | 0 < s.re} := convex_halfSpace_re_gt 0
  have hA : AnalyticOnNhd ℂ zetaR {s : ℂ | 0 < s.re} := fun z _ => analyticAt_zetaR z
  have hB : AnalyticOnNhd ℂ zetaRep {s : ℂ | 0 < s.re} :=
    differentiableOn_zetaRep.analyticOnNhd hU
  have hev : zetaR =ᶠ[𝓝 (2 : ℂ)] zetaRep := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [zetaR_of_ne hz1, riemannZeta_eq_fractInt hz, zetaRep]
    field_simp
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconv.isPreconnected
    (show (0 : ℝ) < (2 : ℂ).re by norm_num) hev hs

/-- Growth of `zetaR` on `Re s > 0`. -/
theorem norm_zetaR_le {s : ℂ} (hs : 0 < s.re) : ‖zetaR s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
  rw [zetaR_eq_zetaRep hs, zetaRep]
  calc ‖s - s * (s - 1) * fractInt s‖ ≤ ‖s‖ + ‖s * (s - 1) * fractInt s‖ := norm_sub_le _ _
    _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
        rw [norm_mul, norm_mul]
        have h := norm_fractInt_le hs
        have h1 : ‖s‖ * ‖s - 1‖ * ‖fractInt s‖ ≤ ‖s‖ * ‖s - 1‖ * (1 / s.re) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        have h2 : ‖s‖ * ‖s - 1‖ * (1 / s.re) = ‖s‖ * ‖s - 1‖ / s.re := by ring
        linarith

/-! ### A lower bound on `Re s = 2` -/

lemma one_third_le_norm_riemannZeta (t : ℝ) : 1 / 3 ≤ ‖riemannZeta (2 + t * I)‖ := by
  set s : ℂ := 2 + t * I with hs_def
  have hsre : s.re = 2 := by simp [s]
  have hsum : Summable fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s := by
    have h := (summable_nat_add_iff 1).mpr
      (Complex.summable_one_div_nat_cpow.mpr (by rw [hsre]; norm_num : 1 < s.re))
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hz : riemannZeta s = 1 + ∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by rw [hsre]; norm_num),
      hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one, Nat.cast_add, Nat.cast_one]
    congr 1
    refine tsum_congr fun n => ?_
    ring_nf
  have hnorm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 2) ^ s‖ = 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hc : ((n : ℂ) + 2) = (((n + 2 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [norm_div, norm_one, hc, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hsre]
    norm_cast
  have hreal : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      zero_add] at h
    norm_num at h
    convert h using 1
    · ext n; ring_nf
  have htail : ‖∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ s‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact (hreal.summable.congr fun n => (hnorm n).symm)
    · rw [tsum_congr hnorm, hreal.tsum_eq]
  have hpi : Real.pi ^ 2 / 6 - 1 ≤ 2 / 3 := by
    have h1 := Real.pi_lt_d2
    have h0 := Real.pi_pos
    nlinarith
  rw [hz]
  have := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ s))
  rw [norm_one, norm_neg, sub_neg_eq_add] at this
  linarith

lemma one_third_le_norm_zetaR (t : ℝ) : 1 / 3 ≤ ‖zetaR (2 + t * I)‖ := by
  have hne : (2 + t * I : ℂ) ≠ 1 := by
    intro h; have := congr_arg Complex.re h; norm_num at this
  rw [zetaR_of_ne hne, norm_mul]
  have h1 : 1 ≤ ‖(2 + t * I : ℂ) - 1‖ := by
    have := Complex.abs_re_le_norm ((2 + t * I : ℂ) - 1)
    simp at this
    norm_num at this
    linarith
  have h2 := one_third_le_norm_riemannZeta t
  nlinarith [norm_nonneg (riemannZeta (2 + t * I))]

/-! ### Logarithmic derivatives and the Riemann hypothesis -/

lemma logDeriv_zetaR_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv zetaR s = 1 / (s - 1) + logDeriv riemannZeta s := by
  have hev : zetaR =ᶠ[𝓝 s] (fun z => z - 1) * riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hs)]
      with z hz
    exact zetaR_of_ne (Set.mem_compl_singleton_iff.mp hz)
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_mul (f := fun z : ℂ => z - 1)
    (g := riemannZeta) s (sub_ne_zero.mpr hs) hz
    (differentiableAt_id.sub_const 1) (differentiableAt_riemannZeta hs)]
  congr 1
  rw [logDeriv_apply]
  simp

/-- On `Re s > 1`: `∑ Λ(n) n^{-s} = 1 / (s - 1) - zetaR'(s) / zetaR(s)`. -/
theorem LSeries_vonMangoldt_eq_zetaR {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      1 / (s - 1) - logDeriv zetaR s := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    logDeriv_zetaR_eq hs1 hz, logDeriv_apply]
  ring

/-- Under the Riemann hypothesis the zeros of `zetaR` in `Re s > 0` lie on `Re s = 1 / 2`. -/
theorem re_eq_half_of_zetaR_eq_zero (hRH : RiemannHypothesis) {s : ℂ} (hs : 0 < s.re)
    (hz : zetaR s = 0) : s.re = 1 / 2 := by
  have hs1 : s ≠ 1 := by intro h; rw [h, zetaR_one] at hz; exact one_ne_zero hz
  rw [zetaR_of_ne hs1] at hz
  have hz' : riemannZeta s = 0 :=
    (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs1)
  refine hRH s hz' ?_ hs1
  rintro ⟨n, rfl⟩
  simp at hs
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

end

end Cramer1936.LayerB
