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
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Target 1 Layer B (`ARTIN-B4`): ERH Dedekind Chebyshev Explicit Formula

Proves the ERH-conditional Dedekind Chebyshev error bound
`|psiDedekind K x - x| ≤ C₀ · √x · ([K : ℚ] · (log x)^4 + (log x)^3 · log |discr K|)`
for every number field `K` and every `x ≥ 2`, with an explicit universal constant `C₀`
independent of `K` and `x`, directly from `ERH.ExtendedRiemannHypothesis K` and
`HasConvexDedekindZeta K Z C` (or `HasCompletedDedekindZeta K Z ξ`):
1. Removable singularity `zetaReg K Z` holomorphic and nowhere zero on `{s | 1/2 < s.re}`.
2. Holomorphic logarithm on `ball (2 + t * I) (3 / 2)` via `DifferentiableOn.isExactOn_ball`.
3. Vertical logarithmic-derivative bound `‖logDeriv (zetaReg K Z) (σ + t * I)‖ ≤ C' / (σ - 1/2)^2`
   via `Complex.borelCaratheodory_zero` + `Complex.norm_deriv_le_div_of_mapsTo_ball`.
4. Exact 2nd-order Cesàro Mellin inversion identities (`mellinInv_mellin_eq`), 2nd finite
   difference `Δ2`, pole-free Cauchy rectangle shift to `σ = 1/2 + 1 / log x`
   (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`), and two-regime tail bound.
-/

@[expose] public section

set_option autoImplicit false

open Complex Filter MeasureTheory Metric NumberField Set
open scoped BigOperators Topology Interval

namespace ArtinLayerB

noncomputable section

/-! ### Part 1: Regularized Dedekind zeta `zetaReg K Z` on `{s | 1/2 < s.re}` -/

section RegularizedZeta

variable (K : Type*) [Field K] [NumberField K]

/-- Regularized Dedekind zeta `(s - 1) * Z s`, filled continuously at `s = 1` by the residue
`NumberField.dedekindZeta_residue K`. -/
def zetaReg (Z : ℂ → ℂ) (s : ℂ) : ℂ :=
  if s = 1 then (NumberField.dedekindZeta_residue K : ℂ) else (s - 1) * Z s

lemma zetaReg_of_ne_one (Z : ℂ → ℂ) {s : ℂ} (hs : s ≠ 1) :
    zetaReg K Z s = (s - 1) * Z s := by simp only [zetaReg, hs, ↓reduceIte]

lemma zetaReg_one (Z : ℂ → ℂ) :
    zetaReg K Z 1 = (NumberField.dedekindZeta_residue K : ℂ) := by
  simp only [zetaReg, ↓reduceIte]

/-- Under `HasConvexDedekindZeta K Z C`, `zetaReg K Z` is holomorphic on `{s | 1/2 < s.re}`
(removing the simple pole at `s = 1`). -/
theorem differentiableOn_zetaReg {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C) :
    DifferentiableOn ℂ (zetaReg K Z) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  -- First show differentiability at `s = 1` via `differentiableOn_update_limUnder_of_bddAbove`.
  have hdiff_compl : DifferentiableOn ℂ (fun s : ℂ => (s - 1) * Z s) (ball (1 : ℂ) (1 / 4) \ {1}) :=
    fun s hs =>
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (hconv.isZeta.1.differentiableAt
          (isOpen_compl_singleton.mem_nhds hs.2))).differentiableWithinAt
  have hbdd : BddAbove (norm ∘ (fun s : ℂ => (s - 1) * Z s) '' (ball (1 : ℂ) (1 / 4) \ {1})) := by
    set B : ℝ := Real.exp (C * (Real.log |(NumberField.discr K : ℝ)| +
      (Module.finrank ℚ K : ℝ) * Real.log 3))
    refine ⟨B, ?_⟩
    rintro _ ⟨s, ⟨hs_ball, hs1⟩, rfl⟩
    simp only [Function.comp_apply]
    have hdist : ‖s - 1‖ < 1 / 4 := by simpa [dist_eq_norm] using mem_ball.mp hs_ball
    have hre_sub : |s.re - 1| < 1 / 4 :=
      lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (s - 1)) hdist
    have him_sub : |s.im| < 1 / 4 :=
      lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (s - 1)) hdist
    have hlo : (1 / 2 : ℝ) ≤ s.re := by linarith [(abs_lt.mp hre_sub).1]
    have hhi : s.re ≤ 7 / 2 := by linarith [(abs_lt.mp hre_sub).2]
    calc ‖(s - 1) * Z s‖
        ≤ Real.exp (C * (Real.log |(NumberField.discr K : ℝ)| +
            (Module.finrank ℚ K : ℝ) * Real.log (|s.im| + 2))) :=
          hconv.bound s hlo hhi hs1
      _ ≤ B := by
          refine Real.exp_le_exp.mpr ?_
          have hC := hconv.C_pos.le
          have hlog_le : Real.log (|s.im| + 2) ≤ Real.log 3 :=
            Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
          gcongr
  have hupd_diff : DifferentiableOn ℂ
      (Function.update (fun s : ℂ => (s - 1) * Z s) 1
        (limUnder (𝓝[≠] (1 : ℂ)) (fun s : ℂ => (s - 1) * Z s)))
      (ball (1 : ℂ) (1 / 4)) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num))) hdiff_compl hbdd
  have hupd_at1 : DifferentiableAt ℂ
      (Function.update (fun s : ℂ => (s - 1) * Z s) 1
        (limUnder (𝓝[≠] (1 : ℂ)) (fun s : ℂ => (s - 1) * Z s))) 1 :=
    hupd_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
  -- Identify `limUnder (𝓝[≠] 1) ((s - 1) * Z s)` with `dedekindZeta_residue K`.
  have hlim_eq : limUnder (𝓝[≠] (1 : ℂ)) (fun s : ℂ => (s - 1) * Z s) =
      (NumberField.dedekindZeta_residue K : ℂ) := by
    let u := Function.update (fun s : ℂ => (s - 1) * Z s) 1
      (limUnder (𝓝[≠] (1 : ℂ)) (fun s : ℂ => (s - 1) * Z s))
    have h1 : Tendsto (fun x : ℝ => u (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (u 1)) := by
      have hc := hupd_at1.continuousAt.tendsto
      have hofR : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact hc.comp hofR
    have h2 : Tendsto (fun x : ℝ => u (x : ℂ)) (𝓝[>] (1 : ℝ))
        (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
      refine (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_Ioi] at hx
      have hx1 : (x : ℂ) ≠ 1 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      simp only [u, Function.update_of_ne hx1]
      rw [hconv.isZeta.2 (x : ℂ) (by simpa using hx)]
    have : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have heq := tendsto_nhds_unique h1 h2
    simpa [u] using heq
  have hdiff_at1 : DifferentiableAt ℂ (zetaReg K Z) 1 := by
    have heq : zetaReg K Z =
        Function.update (fun s : ℂ => (s - 1) * Z s) 1
          (limUnder (𝓝[≠] (1 : ℂ)) (fun s : ℂ => (s - 1) * Z s)) := by
      ext s
      by_cases hs : s = 1
      · subst hs; simp [zetaReg, hlim_eq]
      · simp [zetaReg, hs]
    rw [heq]
    exact hupd_at1
  intro s _hs
  by_cases hs1 : s = 1
  · subst hs1; exact hdiff_at1.differentiableWithinAt
  · have hZat : DifferentiableAt ℂ Z s :=
      hconv.isZeta.1.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)
    have hmul : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * Z w) s :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul hZat
    have hev : zetaReg K Z =ᶠ[𝓝 s] fun w : ℂ => (w - 1) * Z w := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
      have hw1 : w ≠ 1 := hw
      simp only [zetaReg, hw1, ↓reduceIte]
    exact (hmul.congr_of_eventuallyEq hev).differentiableWithinAt

lemma norm_zetaReg_le {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    {s : ℂ} (hlo : (1 / 2 : ℝ) ≤ s.re) (hhi : s.re ≤ 7 / 2) :
    ‖zetaReg K Z s‖ ≤ Real.exp (C * (Real.log |(NumberField.discr K : ℝ)| +
      (Module.finrank ℚ K : ℝ) * Real.log (|s.im| + 2))) := by
  by_cases hs1 : s = 1
  · subst hs1
    have hcont : ContinuousAt (zetaReg K Z) 1 :=
      ((differentiableOn_zetaReg K hconv).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))).continuousAt
    have htend_l : Tendsto (fun x : ℝ => ‖zetaReg K Z (x : ℂ)‖) (𝓝[>] (1 : ℝ))
        (𝓝 ‖zetaReg K Z 1‖) := by
      have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact (continuous_norm.continuousAt.tendsto.comp hcont.tendsto).comp h1
    have hle_ev : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
        ‖zetaReg K Z (x : ℂ)‖ ≤ Real.exp (C * (Real.log |(NumberField.discr K : ℝ)| +
          (Module.finrank ℚ K : ℝ) * Real.log (|(1 : ℂ).im| + 2))) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx
      have hx1 : (x : ℂ) ≠ 1 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith [hx.1]
      rw [zetaReg_of_ne_one K Z hx1]
      simpa using hconv.bound (x : ℂ) (by simp; linarith [hx.1]) (by simp; linarith [hx.2]) hx1
    have : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto htend_l hle_ev
  · rw [zetaReg_of_ne_one K Z hs1]
    exact hconv.bound s hlo hhi hs1

theorem zetaReg_ne_zero {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    (hERH : ERH.ExtendedRiemannHypothesis K) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    zetaReg K Z s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    rw [zetaReg_one]
    exact Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
  · rw [zetaReg_of_ne_one K Z hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1)
      (isDedekindZeta_ne_zero_of_ERH K hconv.isZeta hERH hs hs1)

lemma logDeriv_zetaReg_eq_add {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    (hERH : ERH.ExtendedRiemannHypothesis K) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    logDeriv (zetaReg K Z) s = (s - 1)⁻¹ + logDeriv Z s := by
  have hev : zetaReg K Z =ᶠ[𝓝 s] fun w : ℂ => (w - 1) * Z w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
    have hw1 : w ≠ 1 := hw
    simp only [zetaReg, hw1, ↓reduceIte]
  have h1 := (logDeriv_congr_nhds hev).eq_of_nhds
  have hZat : DifferentiableAt ℂ Z s :=
    hconv.isZeta.1.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)
  have hZne : Z s ≠ 0 := isDedekindZeta_ne_zero_of_ERH K hconv.isZeta hERH hs hs1
  rw [h1, logDeriv_fun_mul (f := fun w : ℂ => w - 1) (g := Z) s (sub_ne_zero.mpr hs1) hZne
    (differentiableAt_id.sub (differentiableAt_const 1)) hZat]
  congr 1
  rw [logDeriv_apply]
  have hd : deriv (fun w : ℂ => w - 1) s = 1 :=
    (hasDerivAt_id s |>.sub_const (1 : ℂ)).deriv
  rw [hd, one_div]

/-! ### Part 2: Holomorphic logarithm on a disk and Borel-Carathéodory + Schwarz bound -/

/-- Any nonvanishing holomorphic function `f` on an open disk `ball c R` admits a holomorphic
logarithm `L` normalized by `L c = 0`, `HasDerivAt L (logDeriv f z) z`, and
`(L z).re = Real.log ‖f z‖ - Real.log ‖f c‖`. -/
theorem exists_holomorphic_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hne : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ L : ℂ → ℂ, L c = 0 ∧ (∀ z ∈ ball c R, HasDerivAt L (logDeriv f z) z) ∧
      (∀ z ∈ ball c R, (L z).re = Real.log ‖f z‖ - Real.log ‖f c‖) := by
  have hld_diff : DifferentiableOn ℂ (logDeriv f) (ball c R) := by
    have hderiv_diff : DifferentiableOn ℂ (deriv f) (ball c R) := hf.deriv isOpen_ball
    intro z hz
    have h1 := (hderiv_diff z hz).div (hf z hz) (hne z hz)
    exact h1.congr (fun w _ => logDeriv_apply f w) (logDeriv_apply f z)
  obtain ⟨L₀, hL₀⟩ := hld_diff.isExactOn_ball
  let L : ℂ → ℂ := fun z => L₀ z - L₀ c
  have hL_deriv : ∀ z ∈ ball c R, HasDerivAt L (logDeriv f z) z := fun z hz =>
    (hL₀ z hz).sub_const (L₀ c)
  have hq_const : ∀ z ∈ ball c R, f z * Complex.exp (-L z) = f c := by
    have hq_deriv : ∀ z ∈ ball c R, HasDerivAt (fun w => f w * Complex.exp (-L w)) 0 z := by
      intro z hz
      have hfz : HasDerivAt f (deriv f z) z :=
        (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hexp : HasDerivAt (fun w => Complex.exp (-L w))
          (Complex.exp (-L z) * (-logDeriv f z)) z :=
        ((hL_deriv z hz).neg).cexp
      have hmul := hfz.mul hexp
      have hzero : deriv f z * Complex.exp (-L z) +
          f z * (Complex.exp (-L z) * -logDeriv f z) = 0 := by
        rw [logDeriv_apply]
        have hfne := hne z hz
        field_simp
        ring
      rwa [hzero] at hmul
    intro z hz
    have heq := (convex_ball c R).is_const_of_fderivWithin_eq_zero
      (f := fun w => f w * Complex.exp (-L w))
      (fun w hw => (hq_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [(hq_deriv w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_ball.uniqueDiffWithinAt hw)]
        ext; simp)
      hz (mem_ball_self hR)
    simpa [L] using heq
  refine ⟨L, by simp [L], hL_deriv, fun z hz => ?_⟩
  have heq : f z = f c * Complex.exp (L z) := by
    have h1 := hq_const z hz
    calc f z = (f z * Complex.exp (-L z)) * Complex.exp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = f c * Complex.exp (L z) := by rw [h1]
  have hnorm : ‖f z‖ = ‖f c‖ * Real.exp (L z).re := by
    rw [heq, norm_mul, Complex.norm_exp]
  have hfc_pos : 0 < ‖f c‖ := norm_pos_iff.mpr (hne c (mem_ball_self hR))
  have hfz_pos : 0 < ‖f z‖ := norm_pos_iff.mpr (hne z hz)
  have hlog := congr_arg Real.log hnorm
  rw [Real.log_mul hfc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

/-- **Borel-Carathéodory + Schwarz vertical bound on `logDeriv (zetaReg K Z)` under ERH**:
for all `1/2 < σ ≤ 2` and all `t : ℝ`,
`‖logDeriv (zetaReg K Z) (σ + t * I)‖ ≤ 48 * (C + 1) * (log |d_K| + n * log(|t|+2)) / (σ-1/2)^2`. -/
theorem norm_logDeriv_zetaReg_le {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    (hERH : ERH.ExtendedRiemannHypothesis K) {σ : ℝ} (hσ_lo : (1 / 2 : ℝ) < σ) (hσ_hi : σ ≤ 2)
    (t : ℝ) :
    ‖logDeriv (zetaReg K Z) (σ + t * I)‖ ≤
      48 * (C + 1) * (Real.log |(NumberField.discr K : ℝ)| +
        (Module.finrank ℚ K : ℝ) * Real.log (|t| + 2)) / (σ - 1 / 2) ^ 2 := by
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_ge1 : (1 : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := K))
  set D : ℝ := |(NumberField.discr K : ℝ)|
  have hD_ge1 : (1 : ℝ) ≤ D := by
    dsimp only [D]
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast h1
  have hlogD_nonneg : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log (|t| + 2) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  set c : ℂ := 2 + t * I
  set R : ℝ := 3 / 2
  have hball_sub : ball c R ⊆ {w : ℂ | (1 / 2 : ℝ) < w.re} := by
    intro w hw
    have hdist : ‖w - c‖ < 3 / 2 := by simpa [dist_eq_norm, R] using mem_ball.mp hw
    have hre : |w.re - 2| < 3 / 2 := by
      have h1 := Complex.abs_re_le_norm (w - c)
      have h2 : (w - c).re = w.re - 2 := by simp [c]
      rw [h2] at h1
      exact lt_of_le_of_lt h1 hdist
    simp only [Set.mem_ofPred_eq]
    linarith [(abs_lt.mp hre).1]
  obtain ⟨L, hLc, hL_deriv, hL_re⟩ := exists_holomorphic_log_on_ball (by norm_num : (0 : ℝ) < R)
    ((differentiableOn_zetaReg K hconv).mono hball_sub)
    (fun w hw => zetaReg_ne_zero K hconv hERH (hball_sub hw))
  -- Lower bound `‖zetaReg K Z c‖ ≥ exp (-n)` at `c = 2 + t * I`.
  have hc_ne1 : c ≠ 1 := by
    intro h; have := congr_arg Complex.re h; simp [c] at this
  have hfc_lb : Real.exp (-n) ≤ ‖zetaReg K Z c‖ := by
    rw [zetaReg_of_ne_one K Z hc_ne1, norm_mul, hconv.isZeta.2 c (by simp [c])]
    have hcm1 : (1 : ℝ) ≤ ‖c - 1‖ := by
      have hre : (c - 1).re = 1 := by simp [c]; norm_num
      have := Complex.abs_re_le_norm (c - 1)
      rw [hre] at this; simpa using this
    calc Real.exp (-n) = 1 * Real.exp (-n) := (one_mul _).symm
      _ ≤ ‖c - 1‖ * ‖NumberField.dedekindZeta K c‖ :=
        mul_le_mul hcm1 (norm_dedekindZeta_ge_exp_neg_finrank K t) (by positivity) (norm_nonneg _)
  have hlog_fc : -Real.log ‖zetaReg K Z c‖ ≤ n := by
    have h := Real.log_le_log (Real.exp_pos (-n)) hfc_lb
    rw [Real.log_exp] at h
    linarith
  -- Upper bound `(L w).re ≤ M` on `ball c R`.
  set M : ℝ := 2 * (C + 1) * (Real.log D + n * Real.log (|t| + 2))
  have hM_pos : 0 < M := by
    have hC := hconv.C_pos
    have : 0 < Real.log D + n * Real.log (|t| + 2) := by nlinarith
    positivity
  have hL_re_le : ∀ w ∈ ball c R, (L w).re ≤ M := by
    intro w hw
    have hdist : ‖w - c‖ < 3 / 2 := by simpa [dist_eq_norm, R] using mem_ball.mp hw
    have hre : |w.re - 2| < 3 / 2 := by
      have h1 := Complex.abs_re_le_norm (w - c)
      have h2 : (w - c).re = w.re - 2 := by simp [c]
      rw [h2] at h1
      exact lt_of_le_of_lt h1 hdist
    have him : |w.im - t| < 3 / 2 := by
      have h1 := Complex.abs_im_le_norm (w - c)
      have h2 : (w - c).im = w.im - t := by simp [c]
      rw [h2] at h1
      exact lt_of_le_of_lt h1 hdist
    have hlo : (1 / 2 : ℝ) ≤ w.re := by linarith [(abs_lt.mp hre).1]
    have hhi : w.re ≤ 7 / 2 := by linarith [(abs_lt.mp hre).2]
    have hfw_pos : 0 < ‖zetaReg K Z w‖ :=
      norm_pos_iff.mpr (zetaReg_ne_zero K hconv hERH (hball_sub hw))
    have hlog_fw : Real.log ‖zetaReg K Z w‖ ≤
        C * (Real.log D + n * Real.log (|w.im| + 2)) := by
      have h := Real.log_le_log hfw_pos (norm_zetaReg_le K hconv hlo hhi)
      rwa [Real.log_exp] at h
    have hwim_le : |w.im| + 2 ≤ 2 * (|t| + 2) := by
      have : |w.im| ≤ |t| + |w.im - t| := by
        have := abs_sub_abs_le_abs_sub w.im t; linarith
      linarith [abs_nonneg t]
    have hlog_wim : Real.log (|w.im| + 2) ≤ 2 * Real.log (|t| + 2) := by
      have h1 : Real.log (|w.im| + 2) ≤ Real.log (2 * (|t| + 2)) :=
        Real.log_le_log (by linarith [abs_nonneg w.im]) hwim_le
      rw [Real.log_mul (by norm_num) (by linarith [abs_nonneg t])] at h1
      have h2 : Real.log 2 ≤ Real.log (|t| + 2) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
      linarith
    have hC := hconv.C_pos.le
    rw [hL_re w hw]
    have h1 : Real.log ‖zetaReg K Z w‖ ≤ C * (Real.log D + 2 * n * Real.log (|t| + 2)) := by
      calc Real.log ‖zetaReg K Z w‖
          ≤ C * (Real.log D + n * Real.log (|w.im| + 2)) := hlog_fw
        _ ≤ C * (Real.log D + n * (2 * Real.log (|t| + 2))) := by gcongr
        _ = C * (Real.log D + 2 * n * Real.log (|t| + 2)) := by ring
    have hn_le : n ≤ 2 * n * Real.log (|t| + 2) := by nlinarith
    nlinarith
  -- Apply `Complex.borelCaratheodory_zero` to `z ↦ L (c + z)` on `ball 0 R`.
  have hBC : ∀ w ∈ ball c R, ‖L w‖ ≤ 2 * M * ‖w - c‖ / (R - ‖w - c‖) := by
    intro w hw
    have hdiff_shift : DifferentiableOn ℂ (fun z => L (c + z)) (ball 0 R) := by
      intro z hz
      have hmem : c + z ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hz
      exact ((hL_deriv (c + z) hmem).comp z
        ((hasDerivAt_id z).const_add c)).differentiableAt.differentiableWithinAt
    have hmaps : Set.MapsTo (fun z => L (c + z)) (ball 0 R) {z : ℂ | z.re ≤ M} := by
      intro z hz
      exact hL_re_le (c + z) (by simpa [mem_ball, dist_eq_norm] using hz)
    have hzw : w - c ∈ ball (0 : ℂ) R := by simpa [mem_ball, dist_eq_norm] using hw
    have h := Complex.borelCaratheodory_zero hM_pos hdiff_shift hmaps (by norm_num) hzw
      (by simpa using hLc)
    simpa [add_sub_cancel] using h
  -- Apply Schwarz's derivative bound `norm_deriv_le_div_of_mapsTo_ball` on `ball s δ`.
  set s : ℂ := σ + t * I
  set δ : ℝ := (σ - 1 / 2) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hsc : ‖s - c‖ = 2 - σ := by
    have h1 : s - c = ((σ - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s, c]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hsub_s : ball s δ ⊆ ball c R := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have htri : ‖w - c‖ ≤ ‖w - s‖ + ‖s - c‖ := by
      have : w - c = (w - s) + (s - c) := by ring
      rw [this]; exact norm_add_le _ _
    dsimp only [R, δ] at *; linarith [hsc]
  have hL_on_s : ∀ w ∈ ball s δ, ‖L w‖ ≤ 3 * M / δ := by
    intro w hw
    have hwc_ball := hsub_s hw
    have hwc_lt : ‖w - c‖ < R - δ := by
      rw [mem_ball, dist_eq_norm] at hw
      have htri : ‖w - c‖ ≤ ‖w - s‖ + ‖s - c‖ := by
        have : w - c = (w - s) + (s - c) := by ring
        rw [this]; exact norm_add_le _ _
      dsimp only [R, δ] at *; linarith [hsc]
    have hden_gt : δ < R - ‖w - c‖ := by linarith
    calc ‖L w‖ ≤ 2 * M * ‖w - c‖ / (R - ‖w - c‖) := hBC w hwc_ball
      _ ≤ 2 * M * R / δ := by
          have h1 : 2 * M * ‖w - c‖ ≤ 2 * M * R := by nlinarith [mem_ball.mp hwc_ball]
          have h2 : 2 * M * ‖w - c‖ / (R - ‖w - c‖) ≤ 2 * M * R / (R - ‖w - c‖) :=
            div_le_div_of_nonneg_right h1 (by linarith)
          exact h2.trans (div_le_div_of_nonneg_left (by positivity) hδ_pos hden_gt.le)
      _ = 3 * M / δ := by simp only [R]; ring
  have hmaps_s : Set.MapsTo L (ball s δ) (closedBall (L s) (6 * M / δ)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hL_on_s w hw
    have h2 := hL_on_s s (mem_ball_self hδ_pos)
    calc ‖L w - L s‖ ≤ ‖L w‖ + ‖L s‖ := norm_sub_le _ _
      _ ≤ 3 * M / δ + 3 * M / δ := add_le_add h1 h2
      _ = 6 * M / δ := by ring
  have hdiff_L_s : DifferentiableOn ℂ L (ball s δ) := fun w hw =>
    (hL_deriv w (hsub_s hw)).differentiableAt.differentiableWithinAt
  have hschwarz := Complex.norm_deriv_le_div_of_mapsTo_ball hdiff_L_s hmaps_s hδ_pos
  have hderiv_eq : deriv L s = logDeriv (zetaReg K Z) s :=
    (hL_deriv s (hsub_s (mem_ball_self hδ_pos))).deriv
  rw [hderiv_eq] at hschwarz
  calc ‖logDeriv (zetaReg K Z) s‖ ≤ (6 * M / δ) / δ := hschwarz
    _ = 48 * (C + 1) * (Real.log D + n * Real.log (|t| + 2)) / (σ - 1 / 2) ^ 2 := by
        simp only [M, δ]
        field_simp
        ring

end RegularizedZeta

/-! ### Part 3: Exact 2nd-order Cesàro Mellin inversion identities (`σ = 2`) -/

section MellinCesaro

/-- Rational 2nd-order Cesàro Mellin kernel `(s * (s + 1) * (s + 2))⁻¹`. -/
def ker3 (s : ℂ) : ℂ :=
  (s * (s + 1) * (s + 2))⁻¹

lemma norm_ker3_le {s : ℂ} (hre : (1 / 2 : ℝ) ≤ s.re) :
    ‖ker3 s‖ ≤ 1 / ((1 / 2 : ℝ) * (1 + s.im ^ 2)) := by
  unfold ker3
  rw [norm_inv, norm_mul, norm_mul, one_div]
  have hs0 : (1 / 2 : ℝ) ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    rw [abs_of_nonneg (by linarith)] at this
    exact hre.trans this
  have hs1 : Real.sqrt (1 + s.im ^ 2) ≤ ‖s + 1‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    nlinarith
  have hs2 : Real.sqrt (1 + s.im ^ 2) ≤ ‖s + 2‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero]
    nlinarith
  have hprod : (1 / 2 : ℝ) * (1 + s.im ^ 2) ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by
    have hsq : 1 + s.im ^ 2 ≤ ‖s + 1‖ * ‖s + 2‖ := by
      calc 1 + s.im ^ 2 = Real.sqrt (1 + s.im ^ 2) * Real.sqrt (1 + s.im ^ 2) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ ‖s + 1‖ * ‖s + 2‖ := mul_le_mul hs1 hs2 (by positivity) (norm_nonneg _)
    calc (1 / 2 : ℝ) * (1 + s.im ^ 2) ≤ ‖s‖ * (‖s + 1‖ * ‖s + 2‖) :=
          mul_le_mul hs0 hsq (by positivity) (norm_nonneg _)
      _ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by ring
  exact inv_anti₀ (by positivity) hprod

private lemma integral_Ioc_zero_one_cpow {w : ℂ} (hw : -1 < w.re) :
    (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ w) = (w + 1)⁻¹ := by
  have h1 : (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ w) =
      ((1 : ℂ) ^ (w + 1) - (0 : ℂ) ^ (w + 1)) / (w + 1) :=
    integral_cpow (Or.inl hw)
  rw [intervalIntegral.integral_of_le zero_le_one] at h1
  have hw1 : w + 1 ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have h0 : (0 : ℂ) ^ (w + 1) = 0 := Complex.zero_cpow hw1
  rw [h0, Complex.one_cpow, sub_zero, one_div] at h1
  exact h1

/-- Exact Mellin inversion of `ker3`:
`mellinInv 2 ker3 y = if y < 1 then ((1 - y)^2 / 2 : ℂ) else 0` for all `y > 0`. -/
theorem mellinInv_ker3 {y : ℝ} (hy : 0 < y) :
    mellinInv 2 ker3 y = if y < 1 then (((1 - y) ^ 2 / 2 : ℝ) : ℂ) else 0 := by
  let φ : ℝ → ℂ := fun t => if t ∈ Ioo (0 : ℝ) 1 then (((1 - t) ^ 2 / 2 : ℝ) : ℂ) else 0
  have hφ_eq_y : φ y = if y < 1 then (((1 - y) ^ 2 / 2 : ℝ) : ℂ) else 0 := by
    simp [φ, Set.mem_Ioo, hy]
  rw [← hφ_eq_y]
  have hmellin_eq : ∀ s : ℂ, 0 < s.re → mellin φ s = ker3 s := by
    intro s hs
    have hsplit : mellin φ s = ∫ t : ℝ in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (s - 1) * (((1 - t) ^ 2 / 2 : ℝ) : ℂ) := by
      unfold mellin
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hzero : ∫ t : ℝ in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • φ t =
          ∫ t : ℝ in Ioo (0 : ℝ) 1, (t : ℂ) ^ (s - 1) * (((1 - t) ^ 2 / 2 : ℝ) : ℂ) := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
        congr 1; ext t
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · have ht0 : t ∈ Ioi (0 : ℝ) := ht.1
          rw [Set.indicator_of_mem ht0, Set.indicator_of_mem ht]
          simp only [φ, ht, ↓reduceIte, smul_eq_mul]
        · by_cases ht0 : t ∈ Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht]
            simp only [φ, ht, ↓reduceIte, smul_zero]
          · rw [Set.indicator_of_notMem ht0, Set.indicator_of_notMem ht]
      exact hzero
    rw [hsplit]
    have hexp : ∀ t ∈ Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (s - 1) * (((1 - t) ^ 2 / 2 : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ((t : ℂ) ^ (s - 1) - 2 * (t : ℂ) ^ s + (t : ℂ) ^ (s + 1)) := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
      have hp1 : (t : ℂ) ^ (s - 1) * (t : ℂ) = (t : ℂ) ^ s := by
        conv_lhs => rhs; rw [← Complex.cpow_one (t : ℂ)]
        rw [← Complex.cpow_add _ _ ht0, sub_add_cancel]
      have hp2 : (t : ℂ) ^ (s - 1) * (t : ℂ) ^ 2 = (t : ℂ) ^ (s + 1) := by
        rw [sq, ← mul_assoc, hp1]
        conv_lhs => rhs; rw [← Complex.cpow_one (t : ℂ)]
        rw [← Complex.cpow_add _ _ ht0]
      push_cast
      linear_combination (1 / 2 : ℂ) * (-2 * hp1 + hp2)
    rw [setIntegral_congr_fun measurableSet_Ioc hexp, integral_const_mul]
    have hi0 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).1
    have hi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ s) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by linarith)).1
    have hi2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s + 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).1
    have hi01 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) - 2 * (t : ℂ) ^ s) (Ioc 0 1) :=
      hi0.sub (hi1.const_mul 2)
    rw [integral_add hi01 hi2, integral_sub hi0 (hi1.const_mul 2),
      integral_const_mul, integral_Ioc_zero_one_cpow (by simp; linarith),
      integral_Ioc_zero_one_cpow (by linarith), integral_Ioc_zero_one_cpow (by simp; linarith)]
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    have hs2 : s + 2 ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    unfold ker3
    rw [sub_add_cancel, show s + 1 + 1 = s + 2 by ring]
    field_simp
    ring
  have hcongr : mellinInv 2 ker3 y = mellinInv 2 (mellin φ) y := by
    unfold mellinInv
    congr 2
    ext t
    simp only [Complex.ofReal_ofNat]
    rw [hmellin_eq (2 + t * I) (by simp)]
  rw [hcongr]
  refine mellinInv_mellin_eq 2 φ hy ?_ ?_ ?_
  · -- `MellinConvergent φ 2`
    unfold MellinConvergent
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) - 1) * (((1 - t) ^ 2 / 2 : ℝ) : ℂ))
        (Icc 0 1) := by
      refine ContinuousOn.mul ?_ (by fun_prop)
      have : (fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) - 1)) = fun t : ℝ => (t : ℂ) := by
        ext t; norm_num
      rw [this]; fun_prop
    have hint_Ioc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) - 1) • φ t) (Ioo 0 1) := by
      refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun t ht => ?_)
        measurableSet_Ioo
      simp only [φ, ht, ↓reduceIte, smul_eq_mul]
    have hzero : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) - 1) • φ t) (Ici 1) := by
      refine (integrableOn_zero (s := Ici (1 : ℝ))).congr_fun (fun t ht => ?_) measurableSet_Ici
      have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr ht h.2
      simp only [φ, hnot, ↓reduceIte, smul_zero]
    have hunion : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro h; by_cases h1 : t < 1; exact Or.inl ⟨h, h1⟩; exact Or.inr (not_lt.mp h1)
      · rintro (⟨h, _⟩ | h); exact h; linarith
    rw [hunion]
    exact hint_Ioc.union hzero
  · -- `VerticalIntegrable (mellin φ) 2`
    unfold VerticalIntegrable
    have hdom : Integrable (fun t : ℝ => (1 / ((1 / 2 : ℝ) * (1 + t ^ 2)))) := by
      have h1 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
      simpa [div_eq_mul_inv, mul_inv, mul_comm] using h1.const_mul (2 : ℝ)
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · have hcont : Continuous (fun t : ℝ => ker3 (2 + t * I)) := by
        unfold ker3
        refine Continuous.inv₀ (by fun_prop) fun t => ?_
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
          (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)
      have heq : (fun t : ℝ => mellin φ (((2 : ℝ) : ℂ) + t * I)) =
          fun t : ℝ => ker3 (2 + t * I) := by
        ext t; simp only [Complex.ofReal_ofNat]; exact hmellin_eq (2 + t * I) (by simp)
      rw [heq]; exact hcont.aestronglyMeasurable
    · simp only [Complex.ofReal_ofNat]
      rw [hmellin_eq (2 + t * I) (by simp)]
      simpa using norm_ker3_le (s := 2 + t * I) (by simp; norm_num)
  · -- `ContinuousAt φ y` for `y > 0`
    rcases lt_trichotomy y 1 with hy1 | rfl | hy1
    · have hev : φ =ᶠ[𝓝 y] fun t : ℝ => (((1 - t) ^ 2 / 2 : ℝ) : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hy, hy1⟩] with t ht
        simp only [φ, ht, ↓reduceIte]
      exact (Continuous.continuousAt (by fun_prop)).congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (Real.sqrt (2 * ε)),
        lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)),
        fun t ht => ?_⟩
      have ht_dist : |t - 1| < min (1 / 2) (Real.sqrt (2 * ε)) := by simpa [Real.dist_eq] using ht
      have hφ1 : φ 1 = 0 := by simp [φ]
      rw [hφ1, dist_zero_right]
      by_cases hmem : t ∈ Ioo (0 : ℝ) 1
      · have hnn : (0 : ℝ) ≤ (1 - t) ^ 2 / 2 := by positivity
        simp only [φ, hmem, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg hnn]
        have hlt : |1 - t| < Real.sqrt (2 * ε) := by
          rw [abs_sub_comm]; exact lt_of_lt_of_le ht_dist (min_le_right _ _)
        have hneg : -Real.sqrt (2 * ε) < |1 - t| := by
          linarith [abs_nonneg (1 - t), Real.sqrt_nonneg (2 * ε)]
        have hsq : (1 - t) ^ 2 < 2 * ε := by
          calc (1 - t) ^ 2 = |1 - t| ^ 2 := (sq_abs _).symm
            _ < (Real.sqrt (2 * ε)) ^ 2 := sq_lt_sq' hneg hlt
            _ = 2 * ε := Real.sq_sqrt (by positivity)
        linarith
      · simp only [φ, hmem, ↓reduceIte, norm_zero, hε]
    · have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hy1] with t ht
        have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr (le_of_lt ht) h.2
        simp only [φ, hnot, ↓reduceIte]
      exact continuousAt_const.congr hev.symm

/-- Exact Mellin inversion of the pole term `(s - 1)⁻¹ * ker3 s`:
`mellinInv 2 (fun s => (s - 1)⁻¹ * ker3 s) y = if y < 1 then (1 - y)^3 / (6 * y) else 0`. -/
theorem mellinInv_ker3_mainTerm {y : ℝ} (hy : 0 < y) :
    mellinInv 2 (fun s => (s - 1)⁻¹ * ker3 s) y =
      if y < 1 then (((1 - y) ^ 3 / (6 * y) : ℝ) : ℂ) else 0 := by
  let φ : ℝ → ℂ := fun t => if t ∈ Ioo (0 : ℝ) 1 then (((1 - t) ^ 3 / (6 * t) : ℝ) : ℂ) else 0
  have hφ_eq_y : φ y = if y < 1 then (((1 - y) ^ 3 / (6 * y) : ℝ) : ℂ) else 0 := by
    simp [φ, Set.mem_Ioo, hy]
  rw [← hφ_eq_y]
  have hmellin_eq : ∀ s : ℂ, 1 < s.re → mellin φ s = (s - 1)⁻¹ * ker3 s := by
    intro s hs
    have hsplit : mellin φ s = ∫ t : ℝ in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (s - 1) * (((1 - t) ^ 3 / (6 * t) : ℝ) : ℂ) := by
      unfold mellin
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
      congr 1; ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · have ht0 : t ∈ Ioi (0 : ℝ) := ht.1
        rw [Set.indicator_of_mem ht0, Set.indicator_of_mem ht]
        simp only [φ, ht, ↓reduceIte, smul_eq_mul]
      · by_cases ht0 : t ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht]
          simp only [φ, ht, ↓reduceIte, smul_zero]
        · rw [Set.indicator_of_notMem ht0, Set.indicator_of_notMem ht]
    rw [hsplit]
    have hexp : ∀ t ∈ Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (s - 1) * (((1 - t) ^ 3 / (6 * t) : ℝ) : ℂ) =
        (1 / 6 : ℂ) * ((t : ℂ) ^ (s - 2) - 3 * (t : ℂ) ^ (s - 1) +
          3 * (t : ℂ) ^ s - (t : ℂ) ^ (s + 1)) := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
      have htm1 : (t : ℂ) ^ (s - 1) / (t : ℂ) = (t : ℂ) ^ (s - 2) := by
        rw [div_eq_mul_inv, ← Complex.cpow_neg_one (t : ℂ), ← Complex.cpow_add _ _ ht0]
        congr 1; ring
      have hp1 : (t : ℂ) ^ (s - 1) * (t : ℂ) = (t : ℂ) ^ s := by
        conv_lhs => rhs; rw [← Complex.cpow_one (t : ℂ)]
        rw [← Complex.cpow_add _ _ ht0, sub_add_cancel]
      have hp2 : (t : ℂ) ^ (s - 1) * (t : ℂ) ^ 2 = (t : ℂ) ^ (s + 1) := by
        rw [sq, ← mul_assoc, hp1]
        conv_lhs => rhs; rw [← Complex.cpow_one (t : ℂ)]
        rw [← Complex.cpow_add _ _ ht0]
      push_cast
      rw [← htm1, ← hp1, ← hp2]
      field_simp
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hexp, integral_const_mul]
    have hi_m2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 2)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).1
    have hi_m1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).1
    have hi0 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ s) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by linarith)).1
    have hi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s + 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).1
    have hi_a : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 2) - 3 * (t : ℂ) ^ (s - 1)) (Ioc 0 1) :=
      hi_m2.sub (hi_m1.const_mul 3)
    have hi_b : IntegrableOn (fun t : ℝ =>
        (t : ℂ) ^ (s - 2) - 3 * (t : ℂ) ^ (s - 1) + 3 * (t : ℂ) ^ s) (Ioc 0 1) :=
      hi_a.add (hi0.const_mul 3)
    rw [integral_sub hi_b hi1, integral_add hi_a (hi0.const_mul 3),
      integral_sub hi_m2 (hi_m1.const_mul 3), integral_const_mul, integral_const_mul,
      integral_Ioc_zero_one_cpow (by simp; linarith),
      integral_Ioc_zero_one_cpow (by simp; linarith),
      integral_Ioc_zero_one_cpow (by linarith),
      integral_Ioc_zero_one_cpow (by simp; linarith)]
    have hsm1 : s - 1 ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    have hs2 : s + 2 ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    unfold ker3
    rw [show s - 2 + 1 = s - 1 by ring, sub_add_cancel, show s + 1 + 1 = s + 2 by ring]
    field_simp
    ring
  have hcongr : mellinInv 2 (fun s => (s - 1)⁻¹ * ker3 s) y = mellinInv 2 (mellin φ) y := by
    unfold mellinInv
    congr 2
    ext t
    simp only [Complex.ofReal_ofNat]
    rw [hmellin_eq (2 + t * I) (by simp)]
  rw [hcongr]
  refine mellinInv_mellin_eq 2 φ hy ?_ ?_ ?_
  · unfold MellinConvergent
    have hcont : ContinuousOn (fun t : ℝ => (((1 - t) ^ 3 / 6 : ℝ) : ℂ)) (Icc 0 1) := by fun_prop
    have hint_Ioo : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) - 1) • φ t) (Ioo 0 1) := by
      refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun t ht => ?_)
        measurableSet_Ioo
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
      simp only [φ, ht, ↓reduceIte, smul_eq_mul, show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one]
      push_cast
      field_simp
    have hzero : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((2 : ℂ) - 1) • φ t) (Ici 1) := by
      refine (integrableOn_zero (s := Ici (1 : ℝ))).congr_fun (fun t ht => ?_) measurableSet_Ici
      have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr ht h.2
      simp only [φ, hnot, ↓reduceIte, smul_zero]
    have hunion : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro h; by_cases h1 : t < 1; exact Or.inl ⟨h, h1⟩; exact Or.inr (not_lt.mp h1)
      · rintro (⟨h, _⟩ | h); exact h; linarith
    rw [hunion]
    exact hint_Ioo.union hzero
  · unfold VerticalIntegrable
    have hdom : Integrable (fun t : ℝ => (1 / ((1 / 2 : ℝ) * (1 + t ^ 2)))) := by
      have h1 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
      simpa [div_eq_mul_inv, mul_inv, mul_comm] using h1.const_mul (2 : ℝ)
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · have hcont : Continuous (fun t : ℝ => ((2 + t * I) - 1)⁻¹ * ker3 (2 + t * I)) := by
        unfold ker3
        refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun t => ?_)
          (Continuous.inv₀ (by fun_prop) fun t => ?_)
        · intro h; have := congr_arg Complex.re h; simp at this; norm_num at this
        · refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
            (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)
      have heq : (fun t : ℝ => mellin φ (((2 : ℝ) : ℂ) + t * I)) =
          fun t : ℝ => ((2 + t * I) - 1)⁻¹ * ker3 (2 + t * I) := by
        ext t; simp only [Complex.ofReal_ofNat]; exact hmellin_eq (2 + t * I) (by simp)
      rw [heq]; exact hcont.aestronglyMeasurable
    · simp only [Complex.ofReal_ofNat]
      rw [hmellin_eq (2 + t * I) (by simp), norm_mul, norm_inv]
      have hge1 : (1 : ℝ) ≤ ‖(2 + t * I) - 1‖ := by
        have := Complex.abs_re_le_norm ((2 + t * I) - 1)
        have hre : ((2 + t * I) - 1).re = 1 := by simp; norm_num
        rw [hre] at this; simpa using this
      calc ‖(2 + t * I) - 1‖⁻¹ * ‖ker3 (2 + t * I)‖
          ≤ 1 * ‖ker3 (2 + t * I)‖ :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hge1) (norm_nonneg _)
        _ = ‖ker3 (2 + t * I)‖ := one_mul _
        _ ≤ 1 / ((1 / 2 : ℝ) * (1 + t ^ 2)) := by
            simpa using norm_ker3_le (s := 2 + t * I) (by simp; norm_num)
  · rcases lt_trichotomy y 1 with hy1 | rfl | hy1
    · have hev : φ =ᶠ[𝓝 y] fun t : ℝ => (((1 - t) ^ 3 / (6 * t) : ℝ) : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hy, hy1⟩] with t ht
        simp only [φ, ht, ↓reduceIte]
      have hc : ContinuousAt (fun t : ℝ => (((1 - t) ^ 3 / (6 * t) : ℝ) : ℂ)) y := by
        refine Complex.continuous_ofReal.continuousAt.comp ?_
        exact ((continuousAt_const.sub continuousAt_id).pow 3).div
          (continuousAt_const.mul continuousAt_id) (by positivity)
      exact hc.congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (Real.sqrt (3 * ε)),
        lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)),
        fun t ht => ?_⟩
      have ht_dist : |t - 1| < min (1 / 2) (Real.sqrt (3 * ε)) := by simpa [Real.dist_eq] using ht
      have hφ1 : φ 1 = 0 := by simp [φ]
      rw [hφ1, dist_zero_right]
      by_cases hmem : t ∈ Ioo (0 : ℝ) 1
      · have ht_lo : (1 / 2 : ℝ) < t := by
          have := lt_of_lt_of_le ht_dist (min_le_left _ _)
          linarith [(abs_lt.mp this).1]
        have h1mt_nonneg : 0 ≤ 1 - t := by linarith [hmem.2]
        have h1mt_le1 : 1 - t ≤ 1 := by linarith [hmem.1]
        have hnn : (0 : ℝ) ≤ (1 - t) ^ 3 / (6 * t) := by positivity
        simp only [φ, hmem, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg hnn]
        have hlt : |1 - t| < Real.sqrt (3 * ε) := by
          rw [abs_sub_comm]; exact lt_of_lt_of_le ht_dist (min_le_right _ _)
        have hneg : -Real.sqrt (3 * ε) < |1 - t| := by
          linarith [abs_nonneg (1 - t), Real.sqrt_nonneg (3 * ε)]
        have hsq : (1 - t) ^ 2 < 3 * ε := by
          calc (1 - t) ^ 2 = |1 - t| ^ 2 := (sq_abs _).symm
            _ < (Real.sqrt (3 * ε)) ^ 2 := sq_lt_sq' hneg hlt
            _ = 3 * ε := Real.sq_sqrt (by positivity)
        have hcube : (1 - t) ^ 3 ≤ (1 - t) ^ 2 := by nlinarith
        have hden : (3 : ℝ) < 6 * t := by linarith
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      · simp only [φ, hmem, ↓reduceIte, norm_zero, hε]
    · have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hy1] with t ht
        have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h => not_lt.mpr (le_of_lt ht) h.2
        simp only [φ, hnot, ↓reduceIte]
      exact continuousAt_const.congr hev.symm

end MellinCesaro

/-! ### Part 4: Second-order Cesàro sum, 2nd finite difference, and contour shift -/

section ExplicitFormula

variable (K : Type*) [Field K] [NumberField K]

/-- Second-order Cesàro Chebyshev sum `ψ₂(K, x) = (1 / 2) ∑_{n < x} Λ_K(n) * (x - n)^2`. -/
def psi2 (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n ∈ Finset.range ⌈x⌉₊, dedekindVonMangoldt K n * (x - n) ^ 2

/-- Second finite difference of `ker3`:
`diffKernel x s = ((x + 2)^(s + 2) - 2 * (x + 1)^(s + 2) + x^(s + 2)) * ker3 s`. -/
def diffKernel (x : ℝ) (s : ℂ) : ℂ :=
  (((x + 2 : ℝ) : ℂ) ^ (s + 2) - 2 * ((x + 1 : ℝ) : ℂ) ^ (s + 2) + (x : ℂ) ^ (s + 2)) * ker3 s

lemma psi2_eq_integral {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z) {x : ℝ} (hx : 0 < x) :
    ((psi2 K x : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, (-logDeriv Z (2 + y * I)) * (x : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  -- On `Re s = 2`, `-logDeriv Z s = LSeries Λ_K s = ∑' n, LSeries.term Λ_K s n`.
  have hld : ∀ y : ℝ, -logDeriv Z (2 + y * I) =
      ∑' n : ℕ, LSeries.term (fun m => (dedekindVonMangoldt K m : ℂ)) (2 + y * I) n := by
    intro y
    have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : Z =ᶠ[𝓝 (2 + y * I)] NumberField.dedekindZeta K := by
      filter_upwards [hopen.mem_nhds (by simp : (1 : ℝ) < (2 + y * I).re)] with w hw
      exact hZ.2 w hw
    rw [(logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_dedekindZeta_eq_neg_LSeries K (by simp : (1 : ℝ) < (2 + y * I).re), neg_neg]
    rfl
  let F : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term (fun m => (dedekindVonMangoldt K m : ℂ)) (2 + y * I) n *
      (x : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I)
  have hker_int : Integrable (fun y : ℝ => ‖ker3 (2 + y * I)‖) := by
    have hdom : Integrable (fun y : ℝ => (1 / ((1 / 2 : ℝ) * (1 + y ^ 2)))) := by
      simpa [div_eq_mul_inv, mul_inv, mul_comm] using
        (integrable_inv_one_add_sq.const_mul (2 : ℝ))
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have hcont : Continuous (fun y : ℝ => ‖ker3 (2 + y * I)‖) := by
        refine continuous_norm.comp ?_
        unfold ker3
        refine Continuous.inv₀ (by fun_prop) fun t => ?_
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
          (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)
      exact hcont.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using norm_ker3_le (s := 2 + y * I) (by simp; norm_num)
  have hF_norm : ∀ n y, ‖F n y‖ =
      (if n = 0 then 0 else dedekindVonMangoldt K n * (n : ℝ) ^ (-2 : ℝ)) *
        x ^ (4 : ℝ) * ‖ker3 (2 + y * I)‖ := by
    intro n y
    simp only [F, norm_mul]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (dedekindVonMangoldt_nonneg K n),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Real.rpow_neg (Nat.cast_nonneg n),
        div_eq_mul_inv]
      norm_num
  have hF_int : ∀ n : ℕ, Integrable (F n) := by
    intro n
    have hcont : Continuous (F n) := by
      by_cases hn : n = 0
      · simp [F, hn]; exact continuous_const
      · have h1 : Continuous (fun y : ℝ =>
            LSeries.term (fun m => (dedekindVonMangoldt K m : ℂ)) (2 + y * I) n) := by
          simp only [LSeries.term_of_ne_zero hn]
          refine continuous_const.div ?_ (fun y => Complex.cpow_ne_zero_iff.mpr
            (Or.inl (Nat.cast_ne_zero.mpr hn)))
          exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn))
        have h2 : Continuous (fun y : ℝ => (x : ℂ) ^ ((2 + y * I) + 2)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hx0)
        have h3 : Continuous (fun y : ℝ => ker3 (2 + y * I)) := by
          unfold ker3
          refine Continuous.inv₀ (by fun_prop) fun t => ?_
          refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
            (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)
        exact (h1.mul h2).mul h3
    refine (hker_int.const_mul
      ((if n = 0 then 0 else dedekindVonMangoldt K n * (n : ℝ) ^ (-2 : ℝ)) * x ^ (4 : ℝ))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [hF_norm n y, mul_assoc]
  have hF_sum : Summable (fun n : ℕ => ∫ y : ℝ, ‖F n y‖) := by
    have hS2 : Summable (fun n : ℕ =>
        if n = 0 then (0 : ℝ) else dedekindVonMangoldt K n * (n : ℝ) ^ (-2 : ℝ)) := by
      have hL := (lSeriesSummable_dedekindVonMangoldt K (s := (2 : ℂ)) (by simp)).norm
      refine hL.congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (dedekindVonMangoldt_nonneg K n),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.re_ofNat,
          Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    have hconst := (hS2.mul_right (x ^ (4 : ℝ))).mul_right (∫ y : ℝ, ‖ker3 (2 + y * I)‖)
    refine hconst.congr fun n => ?_
    simp_rw [hF_norm n, integral_const_mul]
  have hswap : ∫ y : ℝ, (-logDeriv Z (2 + y * I)) * (x : ℂ) ^ ((2 + y * I) + 2) *
      ker3 (2 + y * I) = ∑' n : ℕ, ∫ y : ℝ, F n y := by
    have hpt : (fun y : ℝ => (-logDeriv Z (2 + y * I)) * (x : ℂ) ^ ((2 + y * I) + 2) *
        ker3 (2 + y * I)) = fun y : ℝ => ∑' n : ℕ, F n y := by
      ext y
      rw [hld y, ← tsum_mul_right, ← tsum_mul_right]
    rw [hpt, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  rw [hswap, Complex.real_smul, ← tsum_mul_left]
  simp_rw [← Complex.real_smul]
  -- Evaluate each `n`-th term via `mellinInv_ker3` at `y = n / x`!
  have hterm_eval : ∀ n : ℕ,
      (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ, F n y) =
      if (n : ℝ) < x then (((1 / 2 : ℝ) * (dedekindVonMangoldt K n * (x - n) ^ 2) : ℝ) : ℂ)
      else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [F, LSeries.term_zero, zero_mul, integral_zero, smul_zero, Nat.cast_zero, hx,
        ↓reduceIte, dedekindVonMangoldt_zero, zero_mul, mul_zero, Complex.ofReal_zero]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnx_pos : 0 < (n : ℝ) / x := div_pos hn_pos hx
      have hterm_eq : (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ, F n y) =
          (dedekindVonMangoldt K n : ℂ) * (x : ℂ) ^ 2 * mellinInv 2 ker3 ((n : ℝ) / x) := by
        unfold mellinInv
        rw [Complex.real_smul, Complex.real_smul]
        conv_rhs =>
          rw [← mul_assoc, mul_comm ((dedekindVonMangoldt K n : ℂ) * (x : ℂ) ^ 2),
            mul_assoc, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [F, LSeries.term_of_ne_zero hn, smul_eq_mul]
        set s : ℂ := 2 + y * I
        have hcpow : (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s / (n : ℂ) ^ s := by
          have hn0 : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
          have hnx0 : (((n : ℝ) / x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnx_pos.ne'
          rw [Complex.cpow_def_of_ne_zero hnx0, Complex.cpow_def_of_ne_zero hx0,
            Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast n,
            ← Complex.ofReal_log hnx_pos.le, ← Complex.ofReal_log hx.le,
            ← Complex.ofReal_log hn_pos.le, Real.log_div hn_pos.ne' hx.ne',
            ← Complex.exp_sub]
          congr 1; push_cast; ring
        have hx2 : (x : ℂ) ^ (s + 2) = (x : ℂ) ^ 2 * (x : ℂ) ^ s := by
          rw [Complex.cpow_add _ _ hx0, Complex.cpow_two, mul_comm]
        simp only [Complex.ofReal_ofNat]
        rw [hcpow, hx2]
        ring
      rw [hterm_eq, mellinInv_ker3 hnx_pos]
      have hlt_iff : (n : ℝ) / x < 1 ↔ (n : ℝ) < x := div_lt_one hx
      simp only [hlt_iff]
      split_ifs with hlt
      · push_cast
        have hx0c : (x : ℂ) ≠ 0 := hx0
        field_simp
      · simp
  simp_rw [hterm_eval]
  rw [tsum_eq_sum (s := Finset.range ⌈x⌉₊) (fun n hn => by
    have hge : x ≤ (n : ℝ) := by
      have : ⌈x⌉₊ ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
      exact (Nat.le_ceil x).trans (by exact_mod_cast this)
    simp [not_lt.mpr hge])]
  unfold psi2
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hlt : (n : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
  simp [hlt]

lemma mainTerm_eq_integral {x : ℝ} (hx : 1 ≤ x) :
    (((x - 1) ^ 3 / 6 : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, ((2 + y * I) - 1)⁻¹ * (x : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I) := by
  have hx_pos : 0 < x := by linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hinv_pos : 0 < 1 / x := one_div_pos.mpr hx_pos
  have h1 := mellinInv_ker3_mainTerm hinv_pos
  have hmul : (x : ℂ) ^ 2 * mellinInv 2 (fun s => (s - 1)⁻¹ * ker3 s) (1 / x) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, ((2 + y * I) - 1)⁻¹ * (x : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I) := by
    unfold mellinInv
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, mul_comm ((x : ℂ) ^ 2),
      mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Complex.ofReal_ofNat]
    set s : ℂ := 2 + y * I
    have hcpow : ((1 / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s := by
      have hinv0 : ((1 / x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hinv_pos.ne'
      rw [Complex.cpow_def_of_ne_zero hinv0, Complex.cpow_def_of_ne_zero hx0,
        ← Complex.ofReal_log hinv_pos.le, ← Complex.ofReal_log hx_pos.le,
        one_div, Real.log_inv]
      congr 1; push_cast; ring
    have hx2 : (x : ℂ) ^ (s + 2) = (x : ℂ) ^ 2 * (x : ℂ) ^ s := by
      rw [Complex.cpow_add _ _ hx0, Complex.cpow_two, mul_comm]
    simp only [smul_eq_mul, hcpow, hx2]
    ring
  rw [← hmul, h1]
  by_cases hgt : 1 < x
  · have hlt1 : 1 / x < 1 := (div_lt_one hx_pos).mpr hgt
    simp only [hlt1, ↓reduceIte]
    push_cast
    field_simp
  · have hx1 : x = 1 := le_antisymm (not_lt.mp hgt) hx
    subst hx1
    simp

/-- Exact integral formula for the 2nd finite difference `Δ₂ ψ₂(K, x) - x` on `Re s = 2`. -/
theorem diff2_psi2_sub_eq_integral {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    (hERH : ERH.ExtendedRiemannHypothesis K) {x : ℝ} (hx : 1 ≤ x) :
    ((psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, (-logDeriv (zetaReg K Z) (2 + y * I)) * diffKernel x (2 + y * I) := by
  have hpoly : ((x + 2 - 1) ^ 3 / 6 - 2 * ((x + 1 - 1) ^ 3 / 6) + (x - 1) ^ 3 / 6 : ℝ) = x := by
    ring
  have hI_int : ∀ u : ℝ, 0 < u →
      Integrable (fun y : ℝ =>
        (-logDeriv Z (2 + y * I)) * (u : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I)) := by
    intro u hu
    have hZ_bdd : ∀ y : ℝ, ‖logDeriv Z (2 + y * I)‖ ≤
        ∑' n : ℕ, ‖LSeries.term (fun m => (dedekindVonMangoldt K m : ℂ)) (2 : ℂ) n‖ := by
      intro y
      have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hev : Z =ᶠ[𝓝 (2 + y * I)] NumberField.dedekindZeta K := by
        filter_upwards [hopen.mem_nhds (by simp : (1 : ℝ) < (2 + y * I).re)] with w hw
        exact hconv.isZeta.2 w hw
      rw [(logDeriv_congr_nhds hev).eq_of_nhds,
        logDeriv_dedekindZeta_eq_neg_LSeries K (by simp : (1 : ℝ) < (2 + y * I).re), norm_neg]
      unfold LSeries
      have hS := lSeriesSummable_dedekindVonMangoldt K (s := (2 + y * I)) (by simp)
      refine (norm_tsum_le_tsum_norm hS.norm).trans ?_
      refine le_of_eq (tsum_congr fun n => ?_)
      by_cases hn : n = 0
      · simp [hn]
      · simp [LSeries.term_of_ne_zero hn,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    set B := ∑' n : ℕ, ‖LSeries.term (fun m => (dedekindVonMangoldt K m : ℂ)) (2 : ℂ) n‖
    have hdom : Integrable (fun y : ℝ => B * u ^ (4 : ℝ) * (1 / ((1 / 2 : ℝ) * (1 + y ^ 2)))) := by
      have h1 := integrable_inv_one_add_sq.const_mul (B * u ^ (4 : ℝ) * 2)
      refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
      have hy0 : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
      field_simp
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have hcont_ld : Continuous (fun y : ℝ => -logDeriv Z (2 + y * I)) := by
        have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        have hdiff : DifferentiableOn ℂ (logDeriv Z) {s : ℂ | (1 : ℝ) < s.re} := by
          have hZdiff : DifferentiableOn ℂ Z {s : ℂ | (1 : ℝ) < s.re} :=
            hconv.isZeta.1.mono fun s hs => by
              intro h; subst h; simp at hs
          intro s hs
          have hs1 : (1 : ℝ) < s.re := hs
          have h1 := ((hZdiff.deriv hopen) s hs).div (hZdiff s hs)
            (isDedekindZeta_ne_zero_of_ERH K hconv.isZeta hERH (by linarith)
              (by intro h; subst h; simp at hs1))
          exact h1.congr (fun w _ => logDeriv_apply Z w) (logDeriv_apply Z s)
        exact (hdiff.continuousOn.comp_continuous (by fun_prop) (fun y => by simp)).neg
      have hcont_pow : Continuous (fun y : ℝ => (u : ℂ) ^ ((2 + y * I) + 2)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
      have hcont_ker : Continuous (fun y : ℝ => ker3 (2 + y * I)) := by
        unfold ker3
        refine Continuous.inv₀ (by fun_prop) fun t => ?_
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
          (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)
      exact ((hcont_ld.mul hcont_pow).mul hcont_ker).aestronglyMeasurable
    · simp only [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu]
      have hre4 : ((2 + y * I) + 2).re = 4 := by simp; norm_num
      rw [hre4]
      have hB := hZ_bdd y
      have hker : ‖ker3 (2 + y * I)‖ ≤ 1 / ((1 / 2 : ℝ) * (1 + y ^ 2)) := by
        simpa using norm_ker3_le (s := 2 + y * I) (by simp; norm_num)
      have hB0 : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
      have hu0 : 0 ≤ u ^ (4 : ℝ) := by positivity
      gcongr
  have hM_int : ∀ u : ℝ, 0 < u →
      Integrable (fun y : ℝ =>
        ((2 + y * I) - 1)⁻¹ * (u : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I)) := by
    intro u hu
    have hdom : Integrable (fun y : ℝ => u ^ (4 : ℝ) * (1 / ((1 / 2 : ℝ) * (1 + y ^ 2)))) := by
      have h1 := integrable_inv_one_add_sq.const_mul (u ^ (4 : ℝ) * 2)
      refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
      have hy0 : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
      field_simp
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have h1 : Continuous (fun y : ℝ => ((2 + y * I) - 1)⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun y h => by
          have := congr_arg Complex.re h; simp at this; norm_num at this
      have h2 : Continuous (fun y : ℝ => (u : ℂ) ^ ((2 + y * I) + 2)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
      have h3 : Continuous (fun y : ℝ => ker3 (2 + y * I)) := by
        unfold ker3
        refine Continuous.inv₀ (by fun_prop) fun t => ?_
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
          (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)
      exact ((h1.mul h2).mul h3).aestronglyMeasurable
    · simp only [norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hu]
      have hre4 : ((2 + y * I) + 2).re = 4 := by simp; norm_num
      rw [hre4]
      have hge1 : (1 : ℝ) ≤ ‖(2 + y * I) - 1‖ := by
        have := Complex.abs_re_le_norm ((2 + y * I) - 1)
        have hre : ((2 + y * I) - 1).re = 1 := by simp; norm_num
        rw [hre] at this; simpa using this
      calc ‖(2 + y * I) - 1‖⁻¹ * u ^ (4 : ℝ) * ‖ker3 (2 + y * I)‖
          ≤ 1 * u ^ (4 : ℝ) * (1 / ((1 / 2 : ℝ) * (1 + y ^ 2))) := by
            gcongr
            · exact inv_le_one_of_one_le₀ hge1
            · simpa using norm_ker3_le (s := 2 + y * I) (by simp; norm_num)
        _ = u ^ (4 : ℝ) * (1 / ((1 / 2 : ℝ) * (1 + y ^ 2))) := by ring
  have hsub_u : ∀ u : ℝ, 1 ≤ u →
      ((psi2 K u - (u - 1) ^ 3 / 6 : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, (-logDeriv (zetaReg K Z) (2 + y * I)) *
          (u : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I) := by
    intro u hu
    rw [Complex.ofReal_sub, psi2_eq_integral K hconv.isZeta (by linarith),
      mainTerm_eq_integral hu, ← smul_sub, ← integral_sub (hI_int u (by linarith))
        (hM_int u (by linarith))]
    congr 2
    ext y
    have hne1 : (2 + y * I : ℂ) ≠ 1 := by
      intro h; have := congr_arg Complex.re h; simp at this
    rw [logDeriv_zetaReg_eq_add K hconv hERH (by simp; norm_num) hne1]
    ring
  have hsub_int : ∀ u : ℝ, 1 ≤ u →
      Integrable (fun y : ℝ => (-logDeriv (zetaReg K Z) (2 + y * I)) *
        (u : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I)) := by
    intro u hu
    refine ((hI_int u (by linarith)).sub (hM_int u (by linarith))).congr
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.sub_apply]
    have hne1 : (2 + y * I : ℂ) ≠ 1 := by
      intro h; have := congr_arg Complex.re h; simp at this
    rw [logDeriv_zetaReg_eq_add K hconv hERH (by simp; norm_num) hne1]
    ring
  have hlhs : ((psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x : ℝ) : ℂ) =
      ((psi2 K (x + 2) - (x + 2 - 1) ^ 3 / 6 : ℝ) : ℂ) -
      2 * ((psi2 K (x + 1) - (x + 1 - 1) ^ 3 / 6 : ℝ) : ℂ) +
      ((psi2 K x - (x - 1) ^ 3 / 6 : ℝ) : ℂ) := by
    rw [← hpoly]; push_cast; ring
  rw [hlhs, hsub_u (x + 2) (by linarith), hsub_u (x + 1) (by linarith), hsub_u x hx]
  rw [show (2 : ℂ) * ((1 / (2 * Real.pi) : ℝ) •
      ∫ y : ℝ, (-logDeriv (zetaReg K Z) (2 + y * I)) *
        ((x + 1 : ℝ) : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I)) =
      (1 / (2 * Real.pi) : ℝ) •
      ∫ y : ℝ, 2 * ((-logDeriv (zetaReg K Z) (2 + y * I)) *
        ((x + 1 : ℝ) : ℂ) ^ ((2 + y * I) + 2) * ker3 (2 + y * I)) by
    rw [integral_const_mul, Complex.real_smul, Complex.real_smul]; ring]
  have hsub12 : Integrable (fun y : ℝ =>
      (-logDeriv (zetaReg K Z) (2 + y * I)) * ((x + 2 : ℝ) : ℂ) ^ ((2 + y * I) + 2) *
        ker3 (2 + y * I) -
      2 * ((-logDeriv (zetaReg K Z) (2 + y * I)) * ((x + 1 : ℝ) : ℂ) ^ ((2 + y * I) + 2) *
        ker3 (2 + y * I))) :=
    (hsub_int (x + 2) (by linarith)).sub ((hsub_int (x + 1) (by linarith)).const_mul 2)
  rw [← smul_sub, ← smul_add,
    ← integral_sub (hsub_int (x + 2) (by linarith)) ((hsub_int (x + 1) (by linarith)).const_mul 2),
    ← integral_add hsub12 (hsub_int x hx)]
  congr 2
  ext y
  unfold diffKernel
  ring

/-- Large-`|y|` bound on `diffKernel x s` from triangle inequality. -/
lemma norm_diffKernel_le_large {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hre : (0 : ℝ) < s.re) (hy : s.im ≠ 0) :
    ‖diffKernel x s‖ ≤ 4 * (x + 2) ^ (s.re + 2) / |s.im| ^ 3 := by
  unfold diffKernel ker3
  rw [norm_mul, norm_inv, norm_mul, norm_mul]
  have h1 : ‖((x + 2 : ℝ) : ℂ) ^ (s + 2) - 2 * ((x + 1 : ℝ) : ℂ) ^ (s + 2) + (x : ℂ) ^ (s + 2)‖ ≤
      4 * (x + 2) ^ (s.re + 2) := by
    have hre2 : (s + 2).re = s.re + 2 := by simp
    have ha : ‖((x + 2 : ℝ) : ℂ) ^ (s + 2)‖ = (x + 2) ^ (s.re + 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre2]
    have hb : ‖((x + 1 : ℝ) : ℂ) ^ (s + 2)‖ ≤ (x + 2) ^ (s.re + 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre2]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hc : ‖(x : ℂ) ^ (s + 2)‖ ≤ (x + 2) ^ (s.re + 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre2]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    calc ‖((x + 2 : ℝ) : ℂ) ^ (s + 2) - 2 * ((x + 1 : ℝ) : ℂ) ^ (s + 2) + (x : ℂ) ^ (s + 2)‖
        ≤ ‖((x + 2 : ℝ) : ℂ) ^ (s + 2) - 2 * ((x + 1 : ℝ) : ℂ) ^ (s + 2)‖ + ‖(x : ℂ) ^ (s + 2)‖ :=
          norm_add_le _ _
      _ ≤ ‖((x + 2 : ℝ) : ℂ) ^ (s + 2)‖ + ‖2 * ((x + 1 : ℝ) : ℂ) ^ (s + 2)‖ +
            ‖(x : ℂ) ^ (s + 2)‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (x + 2) ^ (s.re + 2) + 2 * (x + 2) ^ (s.re + 2) + (x + 2) ^ (s.re + 2) := by
          rw [ha, norm_mul, Complex.norm_ofNat]; linarith
      _ = 4 * (x + 2) ^ (s.re + 2) := by ring
  have hs0 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hs1 : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have hs2 : |s.im| ≤ ‖s + 2‖ := by simpa using Complex.abs_im_le_norm (s + 2)
  have hden : |s.im| ^ 3 ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by
    have hp : 0 < |s.im| := abs_pos.mpr hy
    calc |s.im| ^ 3 = |s.im| * |s.im| * |s.im| := by ring
      _ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ :=
        mul_le_mul (mul_le_mul hs0 hs1 hp.le (norm_nonneg _)) hs2 hp.le (by positivity)
  rw [← div_eq_mul_inv]
  exact div_le_div₀ (by positivity) h1 (pow_pos (abs_pos.mpr hy) 3) hden

/-- Small/medium-`|y|` bound on `diffKernel x s` via 2x Fundamental Theorem of Calculus:
`‖diffKernel x s‖ ≤ (x + 2)^(s.re) / ‖s‖` for all `s` with `0 < s.re` and `x > 0`. -/
lemma norm_diffKernel_le_small {x : ℝ} (hx : 0 < x) {s : ℂ} (hre : (0 : ℝ) < s.re) :
    ‖diffKernel x s‖ ≤ (x + 2) ^ s.re / ‖s‖ := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; linarith
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hs2 : s + 2 ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  -- Inner FTC: `∫ v in 0..1, (x + u + v)^s = ((x + u + 1)^(s + 1) - (x + u)^(s + 1)) / (s + 1)`.
  have hinner : ∀ u : ℝ, 0 ≤ u →
      (∫ v : ℝ in (0 : ℝ)..1, ((x + u + v : ℝ) : ℂ) ^ s) =
      (((x + u + 1 : ℝ) : ℂ) ^ (s + 1) - ((x + u : ℝ) : ℂ) ^ (s + 1)) / (s + 1) := by
    intro u hu
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun w : ℝ => ((x + u + w : ℝ) : ℂ) ^ (s + 1) / (s + 1))
          (((x + u + v : ℝ) : ℂ) ^ s) v := by
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      have hpos : 0 < x + u + v := by linarith [hv.1]
      have hlin : HasDerivAt (fun w : ℝ => ((x + u + w : ℝ) : ℂ)) 1 v := by
        have h1 : HasDerivAt (fun w : ℝ => x + u + w) 1 v := (hasDerivAt_id v).const_add (x + u)
        simpa using h1.ofReal_comp
      have hpow : HasDerivAt (fun w : ℝ => ((x + u + w : ℝ) : ℂ) ^ (s + 1))
          ((s + 1) * ((x + u + v : ℝ) : ℂ) ^ ((s + 1) - 1) * 1) v :=
        (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [hpos]))).hasDerivAt.comp v hlin
      have hdiv := hpow.div_const (s + 1)
      simpa [mul_div_cancel_left₀ _ hs1] using hdiv
    have hcont : ContinuousOn (fun v : ℝ => ((x + u + v : ℝ) : ℂ) ^ s) (Set.uIcc 0 1) := by
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      have hpos : 0 < x + u + v := by linarith [hv.1]
      have hc : ContinuousAt (fun z : ℂ => z ^ s) ((x + u + v : ℝ) : ℂ) :=
        continuousAt_cpow_const (Or.inl (by simp [hpos]))
      have hlin_c : ContinuousAt (fun w : ℝ => ((x + u + w : ℝ) : ℂ)) v := by fun_prop
      exact (hc.comp (g := fun z : ℂ => z ^ s)
        (f := fun w : ℝ => ((x + u + w : ℝ) : ℂ)) hlin_c).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [sub_div]
  -- Outer FTC: `∫ u in 0..1, ((x + u + 1)^(s+1) - (x + u)^(s+1)) / (s+1)`.
  have houter :
      (∫ u : ℝ in (0 : ℝ)..1,
        (((x + u + 1 : ℝ) : ℂ) ^ (s + 1) - ((x + u : ℝ) : ℂ) ^ (s + 1)) / (s + 1)) =
      (((x + 2 : ℝ) : ℂ) ^ (s + 2) - 2 * ((x + 1 : ℝ) : ℂ) ^ (s + 2) + (x : ℂ) ^ (s + 2)) /
        ((s + 1) * (s + 2)) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun w : ℝ =>
          (((x + w + 1 : ℝ) : ℂ) ^ (s + 2) - ((x + w : ℝ) : ℂ) ^ (s + 2)) /
            ((s + 1) * (s + 2)))
          ((((x + u + 1 : ℝ) : ℂ) ^ (s + 1) - ((x + u : ℝ) : ℂ) ^ (s + 1)) / (s + 1)) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpos1 : 0 < x + u + 1 := by linarith [hu.1]
      have hpos0 : 0 < x + u := by linarith [hu.1]
      have hd1 : HasDerivAt (fun w : ℝ => ((x + w + 1 : ℝ) : ℂ) ^ (s + 2))
          ((s + 2) * ((x + u + 1 : ℝ) : ℂ) ^ (s + 1)) u := by
        have hlin : HasDerivAt (fun w : ℝ => ((x + w + 1 : ℝ) : ℂ)) 1 u := by
          have h1 : HasDerivAt (fun w : ℝ => x + w + 1) 1 u :=
            ((hasDerivAt_id u).const_add x).add_const 1
          simpa using h1.ofReal_comp
        have hpow : HasDerivAt (fun w : ℝ => ((x + w + 1 : ℝ) : ℂ) ^ (s + 2))
            ((s + 2) * ((x + u + 1 : ℝ) : ℂ) ^ ((s + 2) - 1) * 1) u :=
          (Complex.hasStrictDerivAt_cpow_const (c := s + 2)
            (Or.inl (by simp [hpos1]))).hasDerivAt.comp u hlin
        rw [mul_one, show (s + 2) - 1 = s + 1 by ring] at hpow
        exact hpow
      have hd0 : HasDerivAt (fun w : ℝ => ((x + w : ℝ) : ℂ) ^ (s + 2))
          ((s + 2) * ((x + u : ℝ) : ℂ) ^ (s + 1)) u := by
        have hlin : HasDerivAt (fun w : ℝ => ((x + w : ℝ) : ℂ)) 1 u := by
          have h1 : HasDerivAt (fun w : ℝ => x + w) 1 u := (hasDerivAt_id u).const_add x
          simpa using h1.ofReal_comp
        have hpow : HasDerivAt (fun w : ℝ => ((x + w : ℝ) : ℂ) ^ (s + 2))
            ((s + 2) * ((x + u : ℝ) : ℂ) ^ ((s + 2) - 1) * 1) u :=
          (Complex.hasStrictDerivAt_cpow_const (c := s + 2)
            (Or.inl (by simp [hpos0]))).hasDerivAt.comp u hlin
        rw [mul_one, show (s + 2) - 1 = s + 1 by ring] at hpow
        exact hpow
      have hsub := (hd1.sub hd0).div_const ((s + 1) * (s + 2))
      have hsimp : ((s + 2) * ((x + u + 1 : ℝ) : ℂ) ^ (s + 1) -
            (s + 2) * ((x + u : ℝ) : ℂ) ^ (s + 1)) / ((s + 1) * (s + 2)) =
          (((x + u + 1 : ℝ) : ℂ) ^ (s + 1) - ((x + u : ℝ) : ℂ) ^ (s + 1)) / (s + 1) := by
        field_simp
      rwa [hsimp] at hsub
    have hcont : ContinuousOn (fun u : ℝ =>
        (((x + u + 1 : ℝ) : ℂ) ^ (s + 1) - ((x + u : ℝ) : ℂ) ^ (s + 1)) / (s + 1))
        (Set.uIcc 0 1) := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpos1 : 0 < x + u + 1 := by linarith [hu.1]
      have hpos0 : 0 < x + u := by linarith [hu.1]
      have hc1 : ContinuousAt (fun w : ℝ => ((x + w + 1 : ℝ) : ℂ) ^ (s + 1)) u :=
        (continuousAt_cpow_const (Or.inl (by simp [hpos1]))).comp
          (by fun_prop : ContinuousAt (fun w : ℝ => ((x + w + 1 : ℝ) : ℂ)) u)
      have hc0 : ContinuousAt (fun w : ℝ => ((x + w : ℝ) : ℂ) ^ (s + 1)) u :=
        (continuousAt_cpow_const (Or.inl (by simp [hpos0]))).comp
          (by fun_prop : ContinuousAt (fun w : ℝ => ((x + w : ℝ) : ℂ)) u)
      exact ((hc1.sub hc0).div_const _).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h1 : x + 1 + 1 = x + 2 := by ring
    have h2 : x + 0 + 1 = x + 1 := by ring
    have h3 : x + 0 = x := by ring
    rw [h1, h2, h3]
    field_simp
    ring
  have hdk_eq : diffKernel x s =
      s⁻¹ * ∫ u : ℝ in (0 : ℝ)..1, ∫ v : ℝ in (0 : ℝ)..1, ((x + u + v : ℝ) : ℂ) ^ s := by
    have hcongr : (∫ u : ℝ in (0 : ℝ)..1, ∫ v : ℝ in (0 : ℝ)..1, ((x + u + v : ℝ) : ℂ) ^ s) =
        ∫ u : ℝ in (0 : ℝ)..1,
          (((x + u + 1 : ℝ) : ℂ) ^ (s + 1) - ((x + u : ℝ) : ℂ) ^ (s + 1)) / (s + 1) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      exact hinner u hu.1
    rw [hcongr, houter]
    unfold diffKernel ker3
    field_simp
  rw [hdk_eq, norm_mul, norm_inv, ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
  have hbound_outer : ‖∫ u : ℝ in (0 : ℝ)..1,
      ∫ v : ℝ in (0 : ℝ)..1, ((x + u + v : ℝ) : ℂ) ^ s‖ ≤
      (x + 2) ^ s.re * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hbound_inner : ‖∫ v : ℝ in (0 : ℝ)..1, ((x + u + v : ℝ) : ℂ) ^ s‖ ≤
        (x + 2) ^ s.re * |1 - (0 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [Set.uIoc_of_le zero_le_one] at hv
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1, hv.1])]
      exact Real.rpow_le_rpow (by linarith [hu.1, hv.1]) (by linarith [hu.2, hv.2]) hre.le
    simpa using hbound_inner
  simpa using hbound_outer

/-- Contour shift of `(-logDeriv (zetaReg K Z) s) * diffKernel x s` from `Re s = 2` to any
`1/2 < σ ≤ 2`, via `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
theorem vertical_integral_shift_eq {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    (hERH : ERH.ExtendedRiemannHypothesis K) {x : ℝ} (hx : 1 ≤ x)
    {σ : ℝ} (hσ_lo : (1 / 2 : ℝ) < σ) (hσ_hi : σ ≤ 2) :
    (∫ y : ℝ, (-logDeriv (zetaReg K Z) (2 + y * I)) * diffKernel x (2 + y * I)) =
      ∫ y : ℝ, (-logDeriv (zetaReg K Z) (σ + y * I)) * diffKernel x (σ + y * I) := by
  let H : ℂ → ℂ := fun s => (-logDeriv (zetaReg K Z) s) * diffKernel x s
  have hopen : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | (1 / 2 : ℝ) < s.re} := by
    have hld_diff : DifferentiableOn ℂ (logDeriv (zetaReg K Z)) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
      have hg := differentiableOn_zetaReg K hconv
      intro s hs
      have h1 := ((hg.deriv hopen) s hs).div (hg s hs) (zetaReg_ne_zero K hconv hERH hs)
      exact h1.congr (fun w _ => logDeriv_apply (zetaReg K Z) w) (logDeriv_apply (zetaReg K Z) s)
    have hdk_diff : DifferentiableOn ℂ (diffKernel x) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
      unfold diffKernel ker3
      intro s hs
      have h1 : DifferentiableAt ℂ (fun w : ℂ => ((x + 2 : ℝ) : ℂ) ^ (w + 2)) s :=
        (differentiableAt_id.add (differentiableAt_const 2)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
      have h2 : DifferentiableAt ℂ (fun w : ℂ => ((x + 1 : ℝ) : ℂ) ^ (w + 2)) s :=
        (differentiableAt_id.add (differentiableAt_const 2)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
      have h3 : DifferentiableAt ℂ (fun w : ℂ => (x : ℂ) ^ (w + 2)) s :=
        (differentiableAt_id.add (differentiableAt_const 2)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
      have hden : s * (s + 1) * (s + 2) ≠ 0 := by
        have hs_re : (1 / 2 : ℝ) < s.re := hs
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
          (intro h; have := congr_arg Complex.re h; simp at this; linarith)
      have h4 : DifferentiableAt ℂ (fun w : ℂ => (w * (w + 1) * (w + 2))⁻¹) s :=
        (((differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))).mul
          (differentiableAt_id.add (differentiableAt_const 2))).inv hden)
      exact (((h1.sub (h2.const_mul 2)).add h3).mul h4).differentiableWithinAt
    exact hld_diff.neg.mul hdk_diff
  -- Uniform strip bound on `σ ≤ u ≤ 2`, `y : ℝ`: `‖H (u + y * I)‖ ≤ M_s / (1 + y^2)`.
  set D : ℝ := |(NumberField.discr K : ℝ)|
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  set A_s : ℝ := 48 * (C + 1) * (Real.log D + n) / (σ - 1 / 2) ^ 2
  have hD_ge1 : (1 : ℝ) ≤ D := by
    dsimp only [D]
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast h1
  have hlogD_nonneg : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
  have hH_strip : ∀ u : ℝ, σ ≤ u → u ≤ 2 → ∀ y : ℝ, 1 ≤ |y| →
      ‖H (u + y * I)‖ ≤
        (48 * (C + 1) * (Real.log D + n) * 4 * (x + 2) ^ (4 : ℝ) / (σ - 1 / 2) ^ 2) *
          (|y| + 2) / |y| ^ 3 := by
    intro u hu_lo hu_hi y hy1
    have hld := norm_logDeriv_zetaReg_le K hconv hERH (by linarith : (1 / 2 : ℝ) < u) hu_hi y
    have hdk := norm_diffKernel_le_large hx (s := u + y * I) (by simp; linarith)
      (by simp; intro h; rw [h, abs_zero] at hy1; linarith)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hdk
    have hlog_le : Real.log (|y| + 2) ≤ |y| + 2 := by
      have := Real.log_le_sub_one_of_pos (by linarith [abs_nonneg y] : (0 : ℝ) < |y| + 2)
      linarith
    have h1_le_y2 : (1 : ℝ) ≤ |y| + 2 := by linarith [abs_nonneg y]
    have hlog_comb : Real.log D + n * Real.log (|y| + 2) ≤ (Real.log D + n) * (|y| + 2) := by
      have h1 : Real.log D ≤ Real.log D * (|y| + 2) := le_mul_of_one_le_right hlogD_nonneg h1_le_y2
      have h2 : n * Real.log (|y| + 2) ≤ n * (|y| + 2) :=
        mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
      linarith
    have hden_le : (σ - 1 / 2) ^ 2 ≤ (u - 1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hld' : ‖logDeriv (zetaReg K Z) (u + y * I)‖ ≤
        48 * (C + 1) * (Real.log D + n) * (|y| + 2) / (σ - 1 / 2) ^ 2 := by
      have hC := hconv.C_pos.le
      calc ‖logDeriv (zetaReg K Z) (u + y * I)‖
          ≤ 48 * (C + 1) * (Real.log D + n * Real.log (|y| + 2)) / (u - 1 / 2) ^ 2 := hld
        _ ≤ 48 * (C + 1) * ((Real.log D + n) * (|y| + 2)) / (σ - 1 / 2) ^ 2 := by
            have hnum : 48 * (C + 1) * (Real.log D + n * Real.log (|y| + 2)) ≤
                48 * (C + 1) * ((Real.log D + n) * (|y| + 2)) := by gcongr
            exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
        _ = 48 * (C + 1) * (Real.log D + n) * (|y| + 2) / (σ - 1 / 2) ^ 2 := by ring
    have hpow_le : (x + 2) ^ (u + 2) ≤ (x + 2) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hdk' : ‖diffKernel x (u + y * I)‖ ≤ 4 * (x + 2) ^ (4 : ℝ) / |y| ^ 3 :=
      hdk.trans (div_le_div_of_nonneg_right (by gcongr) (by positivity))
    have hC1 : 0 ≤ C + 1 := by linarith [hconv.C_pos]
    have hdn : 0 ≤ Real.log D + n := add_nonneg hlogD_nonneg (Nat.cast_nonneg _)
    calc ‖H (u + y * I)‖ = ‖logDeriv (zetaReg K Z) (u + y * I)‖ * ‖diffKernel x (u + y * I)‖ := by
          simp [H]
      _ ≤ (48 * (C + 1) * (Real.log D + n) * (|y| + 2) / (σ - 1 / 2) ^ 2) *
            (4 * (x + 2) ^ (4 : ℝ) / |y| ^ 3) :=
          mul_le_mul hld' hdk' (norm_nonneg _) (by positivity)
      _ = (48 * (C + 1) * (Real.log D + n) * 4 * (x + 2) ^ (4 : ℝ) / (σ - 1 / 2) ^ 2) *
            (|y| + 2) / |y| ^ 3 := by ring
  -- Integrability of `y ↦ H (u + y * I)` for `u ∈ {σ, 2}`.
  have hH_int : ∀ u : ℝ, σ ≤ u → u ≤ 2 → Integrable (fun y : ℝ => H (u + y * I)) := by
    intro u hu_lo hu_hi
    have hcont : Continuous (fun y : ℝ => H (u + y * I)) :=
      hH_diff.continuousOn.comp_continuous (by fun_prop) (fun y => by simp; linarith)
    set K₀ : ℝ := 48 * (C + 1) * (Real.log D + n) * 4 * (x + 2) ^ (4 : ℝ) / (σ - 1 / 2) ^ 2
    have hK₀ : 0 ≤ K₀ := by have := hconv.C_pos.le; positivity
    have hdom_tail : IntegrableOn (fun y : ℝ => H (u + y * I)) {y : ℝ | 1 ≤ |y|} := by
      have hdom : IntegrableOn (fun y : ℝ => 6 * K₀ * (1 + y ^ 2)⁻¹) {y : ℝ | 1 ≤ |y|} :=
        (integrable_inv_one_add_sq.const_mul (6 * K₀)).integrableOn
      refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_abs).measurableSet]
        with y hy
      have hy1 : 1 ≤ |y| := hy
      have h1 := hH_strip u hu_lo hu_hi y hy1
      have h2 : (|y| + 2) / |y| ^ 3 ≤ 6 * (1 + y ^ 2)⁻¹ := by
        have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
        have hy_pos : 0 < |y| := by linarith
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (|y| - 1)]
      calc ‖H (u + y * I)‖ ≤ K₀ * (|y| + 2) / |y| ^ 3 := h1
        _ = K₀ * ((|y| + 2) / |y| ^ 3) := by ring
        _ ≤ K₀ * (6 * (1 + y ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h2 hK₀
        _ = 6 * K₀ * (1 + y ^ 2)⁻¹ := by ring
    have hdom_mid : IntegrableOn (fun y : ℝ => H (u + y * I)) (Icc (-1) 1) :=
      hcont.continuousOn.integrableOn_Icc
    have huniv : (Set.univ : Set ℝ) = Icc (-1) 1 ∪ {y : ℝ | 1 ≤ |y|} := by
      ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, true_iff]
      by_cases h : |y| ≤ 1
      · exact Or.inl (abs_le.mp h)
      · exact Or.inr (le_of_not_ge h)
    rw [← integrableOn_univ, huniv]
    exact hdom_mid.union hdom_tail
  -- Cauchy rectangle identity on `[σ, 2] × [-T, T]` for `T ≥ 1`.
  have hrect : ∀ T : ℝ, 1 ≤ T →
      (∫ y : ℝ in -T..T, H (2 + y * I)) - (∫ y : ℝ in -T..T, H (σ + y * I)) =
      I * ((∫ u : ℝ in σ..2, H (u + (-T) * I)) - (∫ u : ℝ in σ..2, H (u + T * I))) := by
    intro T _hT
    have hsub : ([[σ, 2]] ×ℂ [[-T, T]]) ⊆ {s : ℂ | (1 / 2 : ℝ) < s.re} := by
      rintro s ⟨hsre, _⟩
      rw [Set.uIcc_of_le hσ_hi] at hsre
      simp only [Set.mem_ofPred_eq]
      linarith [hsre.1]
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
      (σ + (-T) * I) (2 + T * I) (by
        have hre1 : (σ + (-T) * I).re = σ := by simp
        have hre2 : (2 + T * I).re = 2 := by simp
        have him1 : (σ + (-T) * I).im = -T := by simp
        have him2 : (2 + T * I).im = T := by simp
        rw [hre1, hre2, him1, him2]
        exact hH_diff.mono hsub)
    have hre1 : (σ + (-T) * I).re = σ := by simp
    have hre2 : (2 + T * I).re = 2 := by simp
    have him1 : (σ + (-T) * I).im = -T := by simp
    have him2 : (2 + T * I).im = T := by simp
    rw [hre1, hre2, him1, him2] at h0
    simp only [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] at h0
    have h1 : I * ((∫ y : ℝ in -T..T, H (2 + y * I)) - (∫ y : ℝ in -T..T, H (σ + y * I))) =
        -((∫ u : ℝ in σ..2, H (u + (-T) * I)) - (∫ u : ℝ in σ..2, H (u + T * I))) := by
      linear_combination h0
    have h2 := congr_arg (fun z => (-I) * z) h1
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h2
    linear_combination h2
  -- As `T → ∞`, the LHS tends to `(∫ H(2+yi)) - (∫ H(σ+yi))` while the RHS tends to `0`.
  have hlhs_tend : Tendsto (fun T : ℝ =>
      (∫ y : ℝ in -T..T, H (2 + y * I)) - (∫ y : ℝ in -T..T, H (σ + y * I)))
      atTop (𝓝 ((∫ y : ℝ, H (2 + y * I)) - (∫ y : ℝ, H (σ + y * I)))) :=
    (intervalIntegral_tendsto_integral (hH_int 2 hσ_hi le_rfl)
      tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral (hH_int σ le_rfl hσ_hi) tendsto_neg_atTop_atBot tendsto_id)
  have hrhs_tend : Tendsto (fun T : ℝ =>
      I * ((∫ u : ℝ in σ..2, H (u + (-T) * I)) - (∫ u : ℝ in σ..2, H (u + T * I))))
      atTop (𝓝 0) := by
    set K₀ : ℝ := 48 * (C + 1) * (Real.log D + n) * 4 * (x + 2) ^ (4 : ℝ) / (σ - 1 / 2) ^ 2
    have hK₀ : 0 ≤ K₀ := by have := hconv.C_pos.le; positivity
    have hbound : ∀ T : ℝ, 1 ≤ T →
        ‖I * ((∫ u : ℝ in σ..2, H (u + (-T) * I)) - (∫ u : ℝ in σ..2, H (u + T * I)))‖ ≤
        6 * K₀ * (2 - σ) / T ^ 2 := by
      intro T hT
      have hhor : ∀ sgn : ℝ, |sgn| = T →
          ‖∫ u : ℝ in σ..2, H (u + sgn * I)‖ ≤ 3 * K₀ * (2 - σ) / T ^ 2 := by
        intro sgn hsgn
        have h1 : ‖∫ u : ℝ in σ..2, H (u + sgn * I)‖ ≤ (3 * K₀ / T ^ 2) * |2 - σ| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
          rw [Set.uIoc_of_le hσ_hi] at hu
          have hst := hH_strip u hu.1.le hu.2 sgn (by rw [hsgn]; exact hT)
          rw [hsgn] at hst
          have hT2 : (T + 2) / T ^ 3 ≤ 3 / T ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          calc ‖H (u + sgn * I)‖ ≤ K₀ * (T + 2) / T ^ 3 := hst
            _ = K₀ * ((T + 2) / T ^ 3) := by ring
            _ ≤ K₀ * (3 / T ^ 2) := mul_le_mul_of_nonneg_left hT2 hK₀
            _ = 3 * K₀ / T ^ 2 := by ring
        rw [abs_of_nonneg (by linarith)] at h1
        linarith [show (3 * K₀ / T ^ 2) * (2 - σ) = 3 * K₀ * (2 - σ) / T ^ 2 by ring]
      rw [norm_mul, Complex.norm_I, one_mul]
      calc ‖(∫ u : ℝ in σ..2, H (u + (-T) * I)) - (∫ u : ℝ in σ..2, H (u + T * I))‖
          ≤ ‖∫ u : ℝ in σ..2, H (u + (-T) * I)‖ + ‖∫ u : ℝ in σ..2, H (u + T * I)‖ :=
            norm_sub_le _ _
        _ ≤ 3 * K₀ * (2 - σ) / T ^ 2 + 3 * K₀ * (2 - σ) / T ^ 2 := by
            have hneg := hhor (-T) (by rw [abs_neg, abs_of_pos (by linarith)])
            simp only [Complex.ofReal_neg] at hneg
            exact add_le_add hneg (hhor T (abs_of_pos (by linarith)))
        _ = 6 * K₀ * (2 - σ) / T ^ 2 := by ring
    refine squeeze_zero_norm' (a := fun T : ℝ => 6 * K₀ * (2 - σ) / T ^ 2) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
      exact hbound T hT
    · have hinv : Tendsto (fun T : ℝ => (T ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
      simpa [div_eq_mul_inv] using hinv.const_mul (6 * K₀ * (2 - σ))
  have hcongr : Tendsto (fun T : ℝ =>
      (∫ y : ℝ in -T..T, H (2 + y * I)) - (∫ y : ℝ in -T..T, H (σ + y * I)))
      atTop (𝓝 0) :=
    hrhs_tend.congr' (by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
      exact (hrect T hT).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlhs_tend hcongr)

/-- Monotonicity sandwich for the 2nd finite difference of `psi2`:
`psiDedekind K x ≤ psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x ≤ psiDedekind K (x + 2)`. -/
lemma psiDedekind_le_diff2_psi2_le {x : ℝ} (_hx : 0 ≤ x) :
    psiDedekind K x ≤ psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x ∧
    psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x ≤ psiDedekind K (x + 2) := by
  set N := ⌈x + 2⌉₊
  have hle0 : ⌈x⌉₊ ≤ N := Nat.ceil_mono (by linarith)
  have hle1 : ⌈x + 1⌉₊ ≤ N := Nat.ceil_mono (by linarith)
  have hexpand : ∀ u : ℝ, ⌈u⌉₊ ≤ N →
      psi2 K u = ∑ n ∈ Finset.range N,
        dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (u - n)) ^ 2) := by
    intro u hu
    unfold psi2
    rw [Finset.mul_sum]
    have hcongr : ∑ n ∈ Finset.range ⌈u⌉₊, (1 / 2 : ℝ) * (dedekindVonMangoldt K n * (u - n) ^ 2) =
        ∑ n ∈ Finset.range ⌈u⌉₊, dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (u - n)) ^ 2) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlt : (n : ℝ) < u := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
      rw [max_eq_right (by linarith)]; ring
    rw [hcongr]
    refine Finset.sum_subset (Finset.range_mono hu) fun n _ hn => ?_
    have hge : u ≤ (n : ℝ) :=
      (Nat.le_ceil u).trans (by exact_mod_cast (not_lt.mp (by simpa using hn)))
    rw [max_eq_left (by linarith)]; ring
  rw [hexpand (x + 2) le_rfl, hexpand (x + 1) hle1, hexpand x hle0, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hpsi_x : psiDedekind K x = ∑ n ∈ Finset.range N,
      if (n : ℝ) < x then dedekindVonMangoldt K n else 0 := by
    unfold psiDedekind
    have hcongr : ∑ n ∈ Finset.range ⌈x⌉₊, dedekindVonMangoldt K n =
        ∑ n ∈ Finset.range ⌈x⌉₊, if (n : ℝ) < x then dedekindVonMangoldt K n else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlt : (n : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
      simp [hlt]
    rw [hcongr]
    refine Finset.sum_subset (Finset.range_mono hle0) fun n _ hn => ?_
    have hge : x ≤ (n : ℝ) :=
      (Nat.le_ceil x).trans (by exact_mod_cast (not_lt.mp (by simpa using hn)))
    simp [not_lt.mpr hge]
  have hpsi_x2 : psiDedekind K (x + 2) = ∑ n ∈ Finset.range N, dedekindVonMangoldt K n := rfl
  rw [hpsi_x, hpsi_x2]
  constructor
  · refine Finset.sum_le_sum fun n _ => ?_
    have hΛ := dedekindVonMangoldt_nonneg K n
    set w : ℝ := (1 / 2 : ℝ) * (max 0 (x + 2 - n)) ^ 2 -
      2 * ((1 / 2 : ℝ) * (max 0 (x + 1 - n)) ^ 2) + (1 / 2 : ℝ) * (max 0 (x - n)) ^ 2
    have hterm : dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (x + 2 - n)) ^ 2) -
        2 * (dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (x + 1 - n)) ^ 2)) +
        dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (x - n)) ^ 2) =
        dedekindVonMangoldt K n * w := by simp only [w]; ring
    rw [hterm]
    split_ifs with hlt
    · have hw1 : w = 1 := by
        simp only [w, max_eq_right (by linarith : (0 : ℝ) ≤ x + 2 - n),
          max_eq_right (by linarith : (0 : ℝ) ≤ x + 1 - n),
          max_eq_right (by linarith : (0 : ℝ) ≤ x - n)]
        ring
      rw [hw1, mul_one]
    · refine mul_nonneg hΛ ?_
      by_cases h1 : (n : ℝ) < x + 1
      · simp only [w, max_eq_right (by linarith : (0 : ℝ) ≤ x + 2 - n),
          max_eq_right (by linarith : (0 : ℝ) ≤ x + 1 - n),
          max_eq_left (by linarith : x - n ≤ 0)]
        nlinarith [not_lt.mp hlt]
      · simp only [w, max_eq_left (by linarith : x + 1 - n ≤ 0),
          max_eq_left (by linarith : x - n ≤ 0)]
        ring_nf; positivity
  · refine Finset.sum_le_sum fun n _ => ?_
    have hΛ := dedekindVonMangoldt_nonneg K n
    set w : ℝ := (1 / 2 : ℝ) * (max 0 (x + 2 - n)) ^ 2 -
      2 * ((1 / 2 : ℝ) * (max 0 (x + 1 - n)) ^ 2) + (1 / 2 : ℝ) * (max 0 (x - n)) ^ 2
    have hterm : dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (x + 2 - n)) ^ 2) -
        2 * (dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (x + 1 - n)) ^ 2)) +
        dedekindVonMangoldt K n * ((1 / 2 : ℝ) * (max 0 (x - n)) ^ 2) =
        dedekindVonMangoldt K n * w := by simp only [w]; ring
    rw [hterm]
    suffices hw : w ≤ 1 by nlinarith
    by_cases h0 : (n : ℝ) ≤ x
    · simp only [w, max_eq_right (by linarith : (0 : ℝ) ≤ x + 2 - n),
        max_eq_right (by linarith : (0 : ℝ) ≤ x + 1 - n),
        max_eq_right (by linarith : (0 : ℝ) ≤ x - n)]
      linarith
    · by_cases h1 : (n : ℝ) ≤ x + 1
      · simp only [w, max_eq_right (by linarith : (0 : ℝ) ≤ x + 2 - n),
          max_eq_right (by linarith : (0 : ℝ) ≤ x + 1 - n),
          max_eq_left (by linarith : x - n ≤ 0)]
        nlinarith
      · by_cases h2 : (n : ℝ) ≤ x + 2
        · simp only [w, max_eq_right (by linarith : (0 : ℝ) ≤ x + 2 - n),
            max_eq_left (by linarith : x + 1 - n ≤ 0),
            max_eq_left (by linarith : x - n ≤ 0)]
          nlinarith
        · simp only [w, max_eq_left (by linarith : x + 2 - n ≤ 0),
            max_eq_left (by linarith : x + 1 - n ≤ 0),
            max_eq_left (by linarith : x - n ≤ 0)]
          norm_num

lemma psiDedekind_add_two_sub_le {x : ℝ} (hx : 2 ≤ x) :
    psiDedekind K (x + 2) - psiDedekind K x ≤
      3 * (Module.finrank ℚ K : ℝ) * Real.log (x + 2) := by
  have hle : ⌈x⌉₊ ≤ ⌈x + 2⌉₊ := Nat.ceil_mono (by linarith)
  have hcard : ⌈x + 2⌉₊ - ⌈x⌉₊ ≤ 3 := by
    have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have h2 : (⌈x + 2⌉₊ : ℝ) < (x + 2) + 1 := Nat.ceil_lt_add_one (by linarith)
    have h3 : (⌈x + 2⌉₊ : ℝ) < (⌈x⌉₊ : ℝ) + 3 := by linarith
    have h4 : ⌈x + 2⌉₊ < ⌈x⌉₊ + 3 := by exact_mod_cast h3
    omega
  unfold psiDedekind
  have hdiff : (∑ n ∈ Finset.range ⌈x + 2⌉₊, dedekindVonMangoldt K n) -
      (∑ n ∈ Finset.range ⌈x⌉₊, dedekindVonMangoldt K n) =
      ∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈x + 2⌉₊, dedekindVonMangoldt K n := by
    rw [← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
  rw [hdiff]
  calc (∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈x + 2⌉₊, dedekindVonMangoldt K n)
      ≤ ∑ _n ∈ Finset.Ico ⌈x⌉₊ ⌈x + 2⌉₊, (Module.finrank ℚ K : ℝ) * Real.log (x + 2) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn_lo : ⌈x⌉₊ ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_hi : n < ⌈x + 2⌉₊ := (Finset.mem_Ico.mp hn).2
        have hn1 : 1 ≤ n := by
          have : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
            intro h; have := Nat.le_ceil x; rw [h] at this; simp at this; linarith)
          omega
        have hn_lt : (n : ℝ) < x + 2 := Nat.lt_ceil.mp hn_hi
        exact (dedekindVonMangoldt_le K hn1).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hn_lt.le) (Nat.cast_nonneg _))
    _ = ((⌈x + 2⌉₊ - ⌈x⌉₊ : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log (x + 2)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ 3 * ((Module.finrank ℚ K : ℝ) * Real.log (x + 2)) := by
        gcongr
        · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
        · exact_mod_cast hcard
    _ = 3 * (Module.finrank ℚ K : ℝ) * Real.log (x + 2) := by ring

private lemma integral_mid_bound {x B₀ L₀ : ℝ} (hx : 2 ≤ x) (hB₀ : 0 ≤ B₀) (hL₀ : 0 ≤ L₀) :
    let g_mid : ℝ → ℝ := fun y =>
      if |y| ≤ x then B₀ * L₀ * (36 * Real.sqrt x / (1 + |y|)) else 0
    Integrable g_mid ∧ (∫ y : ℝ, g_mid y) ≤ B₀ * L₀ * (144 * Real.sqrt x * Real.log x) := by
  intro g_mid
  have hcont : ContinuousOn (fun y : ℝ => B₀ * L₀ * (36 * Real.sqrt x / (1 + |y|))) (Icc (-x) x) :=
    ContinuousOn.mul continuousOn_const
      (ContinuousOn.div continuousOn_const (by fun_prop) fun y _ => by linarith [abs_nonneg y])
  have hg_eq : g_mid = Set.indicator (Icc (-x) x)
      (fun y : ℝ => B₀ * L₀ * (36 * Real.sqrt x / (1 + |y|))) := by
    ext y; simp only [g_mid, Set.indicator, Set.mem_Icc, ← abs_le]
  have hint : Integrable g_mid := by
    rw [hg_eq]
    exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine ⟨hint, ?_⟩
  rw [hg_eq, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul]
  have hcont_f : Continuous (fun y : ℝ => 36 * Real.sqrt x / (1 + |y|)) :=
    Continuous.div continuous_const (by fun_prop) fun y => by linarith [abs_nonneg y]
  have heven : (∫ y : ℝ in -x..x, 36 * Real.sqrt x / (1 + |y|)) =
      2 * ∫ y : ℝ in (0 : ℝ)..x, 36 * Real.sqrt x / (1 + y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (-x) 0) (hcont_f.intervalIntegrable 0 x)]
    have hneg : (∫ y : ℝ in -x..0, 36 * Real.sqrt x / (1 + |y|)) =
        ∫ y : ℝ in (0 : ℝ)..x, 36 * Real.sqrt x / (1 + |y|) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
        (f := fun y : ℝ => 36 * Real.sqrt x / (1 + |y|))
      simpa [abs_neg] using h.symm
    rw [hneg, two_mul]
    congr 1 <;>
    · refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [abs_of_nonneg hy.1]
  rw [heven]
  have hlog_int : (∫ y : ℝ in (0 : ℝ)..x, 36 * Real.sqrt x / (1 + y)) =
      36 * Real.sqrt x * Real.log (1 + x) := by
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ => 36 * Real.sqrt x * Real.log (1 + t))
          (36 * Real.sqrt x / (1 + y)) y := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id y).const_add 1
      have h2 := (h1.log (by linarith [hy.1])).const_mul (36 * Real.sqrt x)
      simpa [div_eq_mul_inv] using h2
    have hcont0 : ContinuousOn (fun y : ℝ => 36 * Real.sqrt x / (1 + y)) (Set.uIcc 0 x) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun y hy => by
        rw [Set.uIcc_of_le (by linarith)] at hy; linarith [hy.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont0.intervalIntegrable]
    simp [Real.log_one]
  rw [hlog_int]
  have hlog1x : Real.log (1 + x) ≤ 2 * Real.log x := by
    have h1 : Real.log (1 + x) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  calc B₀ * L₀ * (2 * (36 * Real.sqrt x * Real.log (1 + x)))
      ≤ B₀ * L₀ * (2 * (36 * Real.sqrt x * (2 * Real.log x))) := by gcongr
    _ = B₀ * L₀ * (144 * Real.sqrt x * Real.log x) := by ring

private lemma integral_tail_bound {x B₀ L₀ n : ℝ} (hx : 2 ≤ x) :
    let g_tail : ℝ → ℝ := fun y =>
      if x < |y| then
        B₀ * (192 * x ^ 2 * Real.sqrt x) * (L₀ / |y| ^ 3 + n / (x * |y| ^ 2))
      else 0
    Integrable g_tail ∧ (∫ y : ℝ, g_tail y) ≤ B₀ * (192 * Real.sqrt x) * (L₀ + 2 * n) := by
  intro g_tail
  have hp3 : IntegrableOn (fun y : ℝ => y ^ (-3 : ℝ)) (Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
  have hp2 : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
  have hval3 : (∫ y : ℝ in Ioi x, y ^ (-3 : ℝ)) = 1 / (2 * x ^ 2) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
    have h1 : (-3 : ℝ) + 1 = -2 := by norm_num
    rw [h1, Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp
  have hval2 : (∫ y : ℝ in Ioi x, y ^ (-2 : ℝ)) = 1 / x := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
    have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]
    field_simp
  let f_pos : ℝ → ℝ := fun y =>
    B₀ * (192 * x ^ 2 * Real.sqrt x) * (L₀ * y ^ (-3 : ℝ) + (n / x) * y ^ (-2 : ℝ))
  have hf_pos_int : IntegrableOn f_pos (Ioi x) :=
    ((hp3.const_mul L₀).add (hp2.const_mul (n / x))).const_mul _
  have hf_pos_val : (∫ y : ℝ in Ioi x, f_pos y) =
      B₀ * (192 * Real.sqrt x) * (L₀ / 2 + n) := by
    simp only [f_pos]
    rw [integral_const_mul, integral_add (hp3.const_mul L₀) (hp2.const_mul (n / x)),
      integral_const_mul, integral_const_mul, hval3, hval2]
    have hx0 : x ≠ 0 := by linarith
    field_simp
  have hgt_eq : g_tail =
      Set.indicator (Ioi x) f_pos + Set.indicator (Iio (-x)) (fun y => f_pos (-y)) := by
    ext y
    by_cases hp : y ∈ Ioi x
    · have hxp : x < y := hp
      have hnot : y ∉ Iio (-x) := fun h => by simp only [Set.mem_Iio] at h; linarith
      have hy_pos : 0 < y := by linarith
      simp only [g_tail, Pi.add_apply, Set.indicator_of_mem hp,
        Set.indicator_of_notMem hnot, add_zero, f_pos, abs_of_pos hy_pos, hxp, ↓reduceIte]
      rw [Real.rpow_neg hy_pos.le, Real.rpow_neg hy_pos.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    · by_cases hn' : y ∈ Iio (-x)
      · have hxn : y < -x := hn'
        have hy_neg : 0 < -y := by linarith
        have hlt : x < -y := by linarith
        simp only [g_tail, Pi.add_apply, Set.indicator_of_notMem hp,
          Set.indicator_of_mem hn', zero_add, f_pos, abs_of_neg (by linarith : y < 0),
          hlt, ↓reduceIte]
        rw [Real.rpow_neg hy_neg.le, Real.rpow_neg hy_neg.le,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
      · have habs : ¬x < |y| := by
          intro h; rcases lt_or_ge y 0 with h0 | h0
          · rw [abs_of_neg h0] at h; exact hn' (by simp only [Set.mem_Iio]; linarith)
          · rw [abs_of_nonneg h0] at h; exact hp h
        simp only [g_tail, habs, ↓reduceIte, Pi.add_apply, Set.indicator_of_notMem hp,
          Set.indicator_of_notMem hn', add_zero]
  have hf_neg_int : IntegrableOn (fun y => f_pos (-y)) (Iio (-x)) := by
    have h1 : IntegrableOn (fun y => f_pos (-y)) (Iic (-x)) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      let m : MeasurableEmbedding fun y : ℝ => -y := (Homeomorph.neg ℝ).measurableEmbedding
      rw [m.integrableOn_map_iff]
      simp_rw [Function.comp_def, neg_neg, neg_preimage, neg_Iic, neg_neg]
      exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf_pos_int
    exact h1.mono_set Iio_subset_Iic_self
  have hf_neg_val : (∫ y : ℝ in Iio (-x), f_pos (-y)) = ∫ y : ℝ in Ioi x, f_pos y := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio, integral_comp_neg_Iic, neg_neg]
  have hint1 := hf_pos_int.integrable_indicator measurableSet_Ioi
  have hint2 := hf_neg_int.integrable_indicator measurableSet_Iio
  refine ⟨by rw [hgt_eq]; exact hint1.add hint2, ?_⟩
  rw [hgt_eq]
  simp only [Pi.add_apply]
  rw [integral_add hint1 hint2, integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Iio, hf_neg_val, hf_pos_val]
  exact le_of_eq (by ring)

/-- **Main Theorem (`ARTIN-B4`, ERH Dedekind Chebyshev Explicit Formula)**:
for every `[NumberField K]`, `HasConvexDedekindZeta K Z C`, `ERH.ExtendedRiemannHypothesis K`,
and `x ≥ 2`,
`|psiDedekind K x - x| ≤ 30000*(C+1)*√x*([K:ℚ]*(log x)^4 + (log x)^3*log |discr K|)`. -/
theorem psiDedekind_sub_id_le {Z : ℂ → ℂ} {C : ℝ} (hconv : HasConvexDedekindZeta K Z C)
    (hERH : ERH.ExtendedRiemannHypothesis K) {x : ℝ} (hx : 2 ≤ x) :
    |psiDedekind K x - x| ≤
      30000 * (C + 1) * Real.sqrt x *
        ((Module.finrank ℚ K : ℝ) * (Real.log x) ^ 4 +
          (Real.log x) ^ 3 * Real.log |(NumberField.discr K : ℝ)|) := by
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_ge1 : (1 : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := K))
  set D : ℝ := |(NumberField.discr K : ℝ)|
  have hD_ge1 : (1 : ℝ) ≤ D := by
    dsimp only [D]
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast h1
  have hlogD_nonneg : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogx_gt : (2 / 3 : ℝ) < Real.log x :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  set σ : ℝ := 1 / 2 + 1 / Real.log x
  have hσ_lo : (1 / 2 : ℝ) < σ := by simp only [σ]; linarith [one_div_pos.mpr hlogx_pos]
  have hσ_hi : σ ≤ 2 := by
    simp only [σ]
    have h1 : 1 / Real.log x < 3 / 2 := by
      rw [div_lt_iff₀ hlogx_pos]; linarith
    linarith
  have hσ_sub : σ - 1 / 2 = 1 / Real.log x := by simp only [σ]; ring
  -- Step 1: Bound `|Δ₂ ψ₂(K, x) - x|` by the vertical integral on `Re s = σ`.
  have hint_eq : ((psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, (-logDeriv (zetaReg K Z) (σ + y * I)) * diffKernel x (σ + y * I) := by
    rw [diff2_psi2_sub_eq_integral K hconv hERH (by linarith),
      vertical_integral_shift_eq K hconv hERH (by linarith) hσ_lo hσ_hi]
  have hdiff2_bound : |psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x| ≤
      (1 / (2 * Real.pi)) *
        ∫ y : ℝ, ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖ := by
    have hnorm := congr_arg norm hint_eq
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))] at hnorm
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; ext y; simp
  -- Step 2: Elementary growth bounds at `σ = 1/2 + 1 / log x`.
  have hx2_pow_σ : (x + 2) ^ σ ≤ 12 * Real.sqrt x := by
    have hx2_le : x + 2 ≤ 2 * x := by linarith
    have h1 : (x + 2) ^ σ ≤ (2 * x) ^ σ := Real.rpow_le_rpow (by linarith) hx2_le (by linarith)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
    have h2pow : (2 : ℝ) ^ σ ≤ 4 := by
      calc (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ_hi
        _ = 4 := by norm_num
    have hxpow : x ^ σ = Real.sqrt x * Real.exp 1 := by
      simp only [σ]
      rw [Real.rpow_add (by linarith), ← Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos (by linarith), mul_one_div_cancel hlogx_pos.ne']
    have he_le : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    calc (x + 2) ^ σ ≤ (2 : ℝ) ^ σ * x ^ σ := h1
      _ = (2 : ℝ) ^ σ * (Real.sqrt x * Real.exp 1) := by rw [hxpow]
      _ ≤ 4 * (Real.sqrt x * 3) := by gcongr
      _ = 12 * Real.sqrt x := by ring
  have hlog_x2_le : Real.log (x + 2) ≤ 3 * Real.log x := by
    have h1 : Real.log (x + 2) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  -- Step 3: Dominate the integrand on `|y| ≤ x` and `|y| > x` by integrable `g_mid + g_tail`.
  set B₀ : ℝ := 48 * (C + 1) * (Real.log x) ^ 2
  have hB₀ : 0 ≤ B₀ := by have := hconv.C_pos.le; positivity
  set L₀ : ℝ := Real.log D + n * (3 * Real.log x)
  have hL₀ : 0 ≤ L₀ := by positivity
  let g_mid : ℝ → ℝ := fun y =>
    if |y| ≤ x then B₀ * L₀ * (36 * Real.sqrt x / (1 + |y|)) else 0
  let g_tail : ℝ → ℝ := fun y =>
    if x < |y| then
      B₀ * (192 * x ^ 2 * Real.sqrt x) * (L₀ / |y| ^ 3 + n / (x * |y| ^ 2))
    else 0
  have hdom_pt : ∀ y : ℝ,
      ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖ ≤
      g_mid y + g_tail y := by
    intro y
    have hld := norm_logDeriv_zetaReg_le K hconv hERH hσ_lo hσ_hi y
    rw [hσ_sub, one_div, inv_pow, div_inv_eq_mul] at hld
    have hld' : ‖logDeriv (zetaReg K Z) (σ + y * I)‖ ≤
        B₀ * (Real.log D + n * Real.log (|y| + 2)) := by
      dsimp only [B₀, D, n]
      linarith [hld, show 48 * (C + 1) * (Real.log |(NumberField.discr K : ℝ)| +
        (Module.finrank ℚ K : ℝ) * Real.log (|y| + 2)) * (Real.log x) ^ 2 =
        48 * (C + 1) * (Real.log x) ^ 2 * (Real.log |(NumberField.discr K : ℝ)| +
        (Module.finrank ℚ K : ℝ) * Real.log (|y| + 2)) by ring]
    by_cases hy : |y| ≤ x
    · simp only [g_mid, g_tail, hy, not_lt.mpr hy, ↓reduceIte, add_zero]
      have hdk := norm_diffKernel_le_small (by linarith : (0 : ℝ) < x) (s := σ + y * I)
        (by simp; linarith)
      have hre_σ : (σ + y * I).re = σ := by simp
      rw [hre_σ] at hdk
      have hnorm_lb : (1 + |y|) / 3 ≤ ‖σ + y * I‖ := by
        have hsq : ‖σ + y * I‖ ^ 2 = σ ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        have hge : ((1 + |y|) / 3) ^ 2 ≤ ‖σ + y * I‖ ^ 2 := by
          rw [hsq]
          have h1 : |y| ^ 2 = y ^ 2 := sq_abs y
          nlinarith only [abs_nonneg y, hσ_lo, h1, sq_nonneg (|y| - 1 / 8)]
        nlinarith only [hge, norm_nonneg (σ + y * I), abs_nonneg y]
      have hdk' : ‖diffKernel x (σ + y * I)‖ ≤ 36 * Real.sqrt x / (1 + |y|) := by
        calc ‖diffKernel x (σ + y * I)‖
            ≤ (x + 2) ^ σ / ‖σ + y * I‖ := hdk
          _ ≤ (12 * Real.sqrt x) / ((1 + |y|) / 3) :=
              div_le_div₀ (by positivity) hx2_pow_σ (by positivity) hnorm_lb
          _ = 36 * Real.sqrt x / (1 + |y|) := by
              have h1y : (1 : ℝ) + |y| ≠ 0 := by positivity
              field_simp; ring
      have hlog_y : Real.log (|y| + 2) ≤ 3 * Real.log x :=
        (Real.log_le_log (by linarith [abs_nonneg y]) (by linarith)).trans hlog_x2_le
      have hL_y : Real.log D + n * Real.log (|y| + 2) ≤ L₀ := by
        dsimp only [L₀]; gcongr
      exact mul_le_mul (hld'.trans (by gcongr)) hdk' (norm_nonneg _) (by positivity)
    · have hy_gt : x < |y| := not_le.mp hy
      simp only [g_mid, g_tail, hy, hy_gt, ↓reduceIte, zero_add]
      have hy_ne : y ≠ 0 := fun h => by rw [h, abs_zero] at hy_gt; linarith
      have hdk := norm_diffKernel_le_large (by linarith : (1 : ℝ) ≤ x) (s := σ + y * I)
        (by simp; linarith) (by simp [hy_ne])
      have hre_σ : (σ + y * I).re = σ := by simp
      have him_σ : (σ + y * I).im = y := by simp
      rw [hre_σ, him_σ] at hdk
      have hx2_pow2 : (x + 2) ^ (σ + 2) ≤ 48 * x ^ 2 * Real.sqrt x := by
        rw [Real.rpow_add (by linarith),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hsq : (x + 2) ^ 2 ≤ 4 * x ^ 2 := by nlinarith only [hx]
        calc (x + 2) ^ σ * (x + 2) ^ 2 ≤ (12 * Real.sqrt x) * (4 * x ^ 2) :=
              mul_le_mul hx2_pow_σ hsq (by positivity) (by positivity)
          _ = 48 * x ^ 2 * Real.sqrt x := by ring
      have hdk' : ‖diffKernel x (σ + y * I)‖ ≤ 192 * x ^ 2 * Real.sqrt x / |y| ^ 3 := by
        calc ‖diffKernel x (σ + y * I)‖ ≤ 4 * (x + 2) ^ (σ + 2) / |y| ^ 3 := hdk
          _ ≤ 4 * (48 * x ^ 2 * Real.sqrt x) / |y| ^ 3 := by gcongr
          _ = 192 * x ^ 2 * Real.sqrt x / |y| ^ 3 := by ring
      have hlog_y : Real.log (|y| + 2) ≤ 3 * Real.log x + |y| / x := by
        have h1 : Real.log (|y| + 2) = Real.log (x + 2) + Real.log ((|y| + 2) / (x + 2)) := by
          rw [Real.log_div (by linarith [abs_nonneg y]) (by linarith)]; ring
        have h2 : Real.log ((|y| + 2) / (x + 2)) ≤ (|y| + 2) / (x + 2) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith [abs_nonneg y]) (by linarith))
        have h3 : (|y| + 2) / (x + 2) - 1 ≤ |y| / x := by
          rw [div_sub_one (by linarith only [hx] : x + 2 ≠ 0),
            div_le_div_iff₀ (by linarith only [hx]) (by linarith only [hx])]
          nlinarith only [hx, abs_nonneg y]
        linarith only [h1, h2, h3, hlog_x2_le]
      have hL_y : Real.log D + n * Real.log (|y| + 2) ≤ L₀ + n * (|y| / x) := by
        dsimp only [L₀]
        have hn0 : 0 ≤ n := by linarith only [hn_ge1]
        have hm := mul_le_mul_of_nonneg_left hlog_y hn0
        linarith only [hm]
      calc ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖
          ≤ (B₀ * (L₀ + n * (|y| / x))) * (192 * x ^ 2 * Real.sqrt x / |y| ^ 3) :=
            mul_le_mul (hld'.trans (by gcongr)) hdk' (norm_nonneg _) (by positivity)
        _ = B₀ * (192 * x ^ 2 * Real.sqrt x) * (L₀ / |y| ^ 3 + n / (x * |y| ^ 2)) := by
            have hy0 : |y| ≠ 0 := abs_ne_zero.mpr hy_ne
            have hx0 : x ≠ 0 := by linarith
            field_simp
  -- Step 4: Integrate `g_mid` and `g_tail` explicitly via helper lemmas!
  have hg_mid_int := integral_mid_bound hx hB₀ hL₀
  have hg_tail_int := integral_tail_bound (B₀ := B₀) (L₀ := L₀) (n := n) hx
  -- Step 5: Combine the integral bound with the monotonicity sandwich!
  have hint_prod_le : (∫ y : ℝ, ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖) ≤
      B₀ * L₀ * (144 * Real.sqrt x * Real.log x) + B₀ * (192 * Real.sqrt x) * (L₀ + 2 * n) := by
    have hcont_l : Continuous (fun y : ℝ =>
        ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖) := by
      have hopen : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hg := differentiableOn_zetaReg K hconv
      have hld_diff : DifferentiableOn ℂ (logDeriv (zetaReg K Z)) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
        intro s hs
        exact (((hg.deriv hopen) s hs).div (hg s hs) (zetaReg_ne_zero K hconv hERH hs)).congr
          (fun w _ => logDeriv_apply (zetaReg K Z) w) (logDeriv_apply (zetaReg K Z) s)
      have h1 : Continuous (fun y : ℝ => ‖logDeriv (zetaReg K Z) (σ + y * I)‖) :=
        continuous_norm.comp (hld_diff.continuousOn.comp_continuous (by fun_prop)
          (fun y => by simp; linarith))
      have h2 : Continuous (fun y : ℝ => ‖diffKernel x (σ + y * I)‖) := by
        refine continuous_norm.comp ?_
        unfold diffKernel ker3
        have ha : Continuous (fun y : ℝ => ((x + 2 : ℝ) : ℂ) ^ ((σ + y * I) + 2)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
        have hb : Continuous (fun y : ℝ => ((x + 1 : ℝ) : ℂ) ^ ((σ + y * I) + 2)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
        have hc : Continuous (fun y : ℝ => (x : ℂ) ^ ((σ + y * I) + 2)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
        have hd : Continuous (fun y : ℝ => ((σ + y * I) * ((σ + y * I) + 1) *
            ((σ + y * I) + 2))⁻¹) :=
          Continuous.inv₀ (by fun_prop) fun y => by
            refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
              (intro h; have := congr_arg Complex.re h; simp at this; linarith)
        exact ((ha.sub (hb.const_mul 2)).add hc).mul hd
      exact h1.mul h2
    have hint_l : Integrable (fun y : ℝ =>
        ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖) := by
      refine (hg_mid_int.1.add hg_tail_int.1).mono' hcont_l.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hdom_pt y
    calc (∫ y : ℝ, ‖logDeriv (zetaReg K Z) (σ + y * I)‖ * ‖diffKernel x (σ + y * I)‖)
        ≤ ∫ y : ℝ, (g_mid y + g_tail y) :=
          integral_mono hint_l (hg_mid_int.1.add hg_tail_int.1) hdom_pt
      _ = (∫ y : ℝ, g_mid y) + (∫ y : ℝ, g_tail y) := integral_add hg_mid_int.1 hg_tail_int.1
      _ ≤ B₀ * L₀ * (144 * Real.sqrt x * Real.log x) + B₀ * (192 * Real.sqrt x) * (L₀ + 2 * n) :=
          add_le_add hg_mid_int.2 hg_tail_int.2
  have hpi : (1 / (2 * Real.pi) : ℝ) ≤ 1 / 6 := by
    have := Real.pi_gt_three
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hdiff2_num : |psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x| ≤
      29000 * (C + 1) * Real.sqrt x *
        (n * (Real.log x) ^ 4 + (Real.log x) ^ 3 * Real.log D) := by
    have h1 := hdiff2_bound.trans (mul_le_mul_of_nonneg_left hint_prod_le (by positivity))
    have h2 : (1 / (2 * Real.pi)) * (B₀ * L₀ * (144 * Real.sqrt x * Real.log x) +
        B₀ * (192 * Real.sqrt x) * (L₀ + 2 * n)) ≤
        (1 / 6 : ℝ) * (B₀ * L₀ * (144 * Real.sqrt x * Real.log x) +
        B₀ * (192 * Real.sqrt x) * (L₀ + 2 * n)) :=
      mul_le_mul_of_nonneg_right hpi (by positivity)
    have h3 : (1 / 6 : ℝ) * (B₀ * L₀ * (144 * Real.sqrt x * Real.log x) +
        B₀ * (192 * Real.sqrt x) * (L₀ + 2 * n)) =
        (C + 1) * Real.sqrt x *
          (1152 * (Real.log x) ^ 3 * Real.log D + 3456 * n * (Real.log x) ^ 4 +
           1536 * (Real.log x) ^ 2 * Real.log D + 4608 * n * (Real.log x) ^ 3 +
           3072 * n * (Real.log x) ^ 2) := by
      simp only [B₀, L₀]; ring
    have hC1 : 0 ≤ C + 1 := by linarith [hconv.C_pos]
    have hpow23 : (Real.log x) ^ 2 ≤ (3 / 2 : ℝ) * (Real.log x) ^ 3 := by
      have : (2 / 3 : ℝ) * (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := by
        calc (2 / 3 : ℝ) * (Real.log x) ^ 2 ≤ Real.log x * (Real.log x) ^ 2 :=
              mul_le_mul_of_nonneg_right hlogx_gt.le (sq_nonneg _)
          _ = (Real.log x) ^ 3 := by ring
      linarith
    have hpow34 : (Real.log x) ^ 3 ≤ (3 / 2 : ℝ) * (Real.log x) ^ 4 := by
      have : (2 / 3 : ℝ) * (Real.log x) ^ 3 ≤ (Real.log x) ^ 4 := by
        calc (2 / 3 : ℝ) * (Real.log x) ^ 3 ≤ Real.log x * (Real.log x) ^ 3 :=
              mul_le_mul_of_nonneg_right hlogx_gt.le (by positivity)
          _ = (Real.log x) ^ 4 := by ring
      linarith
    have hpow24 : (Real.log x) ^ 2 ≤ (9 / 4 : ℝ) * (Real.log x) ^ 4 := by linarith
    refine (h1.trans h2).trans ?_
    rw [h3]
    have hinner_le :
        1152 * (Real.log x) ^ 3 * Real.log D + 3456 * n * (Real.log x) ^ 4 +
        1536 * (Real.log x) ^ 2 * Real.log D + 4608 * n * (Real.log x) ^ 3 +
        3072 * n * (Real.log x) ^ 2 ≤
        29000 * (n * (Real.log x) ^ 4 + (Real.log x) ^ 3 * Real.log D) := by
      have hD0 := hlogD_nonneg
      have hn0 : 0 ≤ n := by linarith only [hn_ge1]
      have h23D : (Real.log x) ^ 2 * Real.log D ≤ (3 / 2 : ℝ) * ((Real.log x) ^ 3 * Real.log D) :=
        by nlinarith only [hpow23, hD0]
      have h34n : n * (Real.log x) ^ 3 ≤ (3 / 2 : ℝ) * (n * (Real.log x) ^ 4) :=
        by nlinarith only [hpow34, hn0]
      have h24n : n * (Real.log x) ^ 2 ≤ (9 / 4 : ℝ) * (n * (Real.log x) ^ 4) :=
        by nlinarith only [hpow24, hn0]
      have h4n0 : 0 ≤ n * (Real.log x) ^ 4 := by positivity
      have h3D0 : 0 ≤ (Real.log x) ^ 3 * Real.log D := by positivity
      linarith only [h23D, h34n, h24n, h4n0, h3D0]
    have hmul := mul_le_mul_of_nonneg_left hinner_le (mul_nonneg hC1 (Real.sqrt_nonneg x))
    linarith [show 29000 * (C + 1) * Real.sqrt x *
        (n * (Real.log x) ^ 4 + (Real.log x) ^ 3 * Real.log D) =
      (C + 1) * Real.sqrt x *
        (29000 * (n * (Real.log x) ^ 4 + (Real.log x) ^ 3 * Real.log D)) by ring]
  -- Finish via `psiDedekind K x ≤ Δ₂ ψ₂(K, x) ≤ psiDedekind K (x + 2)`.
  obtain ⟨hsand_lo, hsand_hi⟩ := psiDedekind_le_diff2_psi2_le K (by linarith : (0 : ℝ) ≤ x)
  have hgap := psiDedekind_add_two_sub_le K hx
  have hgap_le : 3 * n * Real.log (x + 2) ≤
      1000 * (C + 1) * Real.sqrt x *
        (n * (Real.log x) ^ 4 + (Real.log x) ^ 3 * Real.log D) := by
    have hn0 : 0 ≤ n := by linarith only [hn_ge1]
    have h1 : 3 * n * Real.log (x + 2) ≤ 9 * n * Real.log x := by
      nlinarith only [hlog_x2_le, hn0]
    have hsqx : (1 : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hx])
    have hC1 : (1 : ℝ) ≤ C + 1 := by linarith only [hconv.C_pos]
    have hlog14 : Real.log x ≤ 4 * (Real.log x) ^ 4 := by
      have h2 : (4 / 9 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogx_gt]
      have h3 : (8 / 27 : ℝ) ≤ (Real.log x) ^ 3 := by nlinarith only [hlogx_gt, h2]
      nlinarith only [hlogx_pos, h3]
    have hterm : 9 * n * Real.log x ≤ 1000 * n * (Real.log x) ^ 4 := by
      nlinarith only [hlog14, hn0, hlogx_pos]
    have hterm2 : 1000 * n * (Real.log x) ^ 4 ≤
        1000 * (C + 1) * Real.sqrt x *
          (n * (Real.log x) ^ 4 + (Real.log x) ^ 3 * Real.log D) := by
      have hnonneg : 0 ≤ (Real.log x) ^ 3 * Real.log D := by positivity
      have hprod : (1 : ℝ) ≤ (C + 1) * Real.sqrt x := by nlinarith only [hC1, hsqx]
      have hbase : 0 ≤ n * (Real.log x) ^ 4 := by positivity
      nlinarith only [hprod, hbase, hnonneg]
    linarith only [h1, hterm, hterm2]
  have hdiff_abs : |psiDedekind K x - x| ≤
      |psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x| +
        (psiDedekind K (x + 2) - psiDedekind K x) := by
    rw [abs_le]
    have hd_abs := abs_le.mp (le_refl |psi2 K (x + 2) - 2 * psi2 K (x + 1) + psi2 K x - x|)
    constructor <;> linarith only [hsand_lo, hsand_hi, hd_abs.1, hd_abs.2]
  linarith only [hdiff_abs, hdiff2_num, hgap, hgap_le]

/-- Corollary from `HasCompletedDedekindZeta` (output of `ARTIN-B3`) with universal constant
`C₀ = 570000` independent of `K` and `x`. -/
theorem psiDedekind_sub_id_le_of_completed {Z ξ : ℂ → ℂ}
    (hcomp : HasCompletedDedekindZeta K Z ξ)
    (hERH : ERH.ExtendedRiemannHypothesis K) {x : ℝ} (hx : 2 ≤ x) :
    |psiDedekind K x - x| ≤
      570000 * Real.sqrt x *
        ((Module.finrank ℚ K : ℝ) * (Real.log x) ^ 4 +
          (Real.log x) ^ 3 * Real.log |(NumberField.discr K : ℝ)|) := by
  have h := psiDedekind_sub_id_le K (hasConvexDedekindZeta_of_completed K hcomp) hERH hx
  linarith [show (30000 : ℝ) * (18 + 1) = 570000 by norm_num]

end ExplicitFormula

end

end ArtinLayerB

