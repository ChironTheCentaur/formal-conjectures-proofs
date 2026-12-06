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
public import FormalConjecturesProofs.Geometry2dDefs

/-!
# Erdős Problem 652 Helper Module: Hopf's Umlaufsatz, Planar Euler Bound, and Full Crossing Lemma

Internal geometric infrastructure imported by `FormalConjecturesProofs.Erdos652BipartiteDistancesFC`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Finset
open Filter
open scoped EuclideanGeometry

namespace Erdos652

/-! ### Part 2: Hopf's Umlaufsatz for C¹ Periodic Curves and Simple Closed Polygons -/

noncomputable def unitDir (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

lemma norm_unitDir {z : ℂ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  unfold unitDir
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

lemma unitDir_ne_zero {z : ℂ} (hz : z ≠ 0) : unitDir z ≠ 0 := by
  intro h
  have := norm_unitDir hz
  rw [h, norm_zero] at this
  norm_num at this

lemma unitDir_smul_pos {c : ℝ} (hc : 0 < c) (z : ℂ) :
    unitDir ((c : ℂ) * z) = unitDir z := by
  unfold unitDir
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [mul_div_mul_left _ _ hc']

lemma unitDir_div_pos {c : ℝ} (hc : 0 < c) (z : ℂ) :
    unitDir (z / (c : ℂ)) = unitDir z := by
  have h : z / (c : ℂ) = ((c⁻¹ : ℝ) : ℂ) * z := by
    rw [Complex.ofReal_inv, div_eq_inv_mul]
  rw [h, unitDir_smul_pos (inv_pos.mpr hc)]

lemma arg_unitDir_coe_angle {z : ℂ} (hz : z ≠ 0) :
    (Complex.arg (unitDir z) : Real.Angle) = (Complex.arg z : Real.Angle) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h : unitDir z = ((‖z‖⁻¹ : ℝ) : ℂ) * z := by
    unfold unitDir
    rw [Complex.ofReal_inv, div_eq_inv_mul]
  rw [h, Complex.arg_real_mul _ (inv_pos.mpr hpos)]

lemma arccos_re_coe_angle_of_im_nonneg {z : ℂ} (hnorm : ‖z‖ = 1) (him : 0 ≤ z.im) :
    ((Real.arccos z.re : ℝ) : Real.Angle) = (Complex.arg z : Real.Angle) := by
  have hre_le : |z.re| ≤ 1 := by
    rw [← hnorm]; exact Complex.abs_re_le_norm z
  have hre1 : -1 ≤ z.re := neg_le_of_abs_le hre_le
  have hre2 : z.re ≤ 1 := le_of_abs_le hre_le
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 := Complex.normSq_apply z
    have h2 : Complex.normSq z = ‖z‖ ^ 2 := (Complex.sq_norm z).symm
    rw [hnorm, one_pow] at h2
    linarith [h1, h2]
  have hsin : Real.sin (Real.arccos z.re) = z.im := by
    rw [Real.sin_arccos]
    have : 1 - z.re ^ 2 = z.im ^ 2 := by linarith
    rw [this, Real.sqrt_sq him]
  have hcos : Real.cos (Real.arccos z.re) = z.re := Real.cos_arccos hre1 hre2
  have hz : z = (Real.cos (Real.arccos z.re) : ℂ) +
      (Real.sin (Real.arccos z.re) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hcos, hsin]
  have harg := Complex.arg_cos_add_sin_mul_I_coe_angle ((Real.arccos z.re : ℝ) : Real.Angle)
  rw [Real.Angle.cos_coe, Real.Angle.sin_coe, ← hz] at harg
  exact harg.symm

lemma neg_arccos_re_coe_angle_of_im_nonpos {z : ℂ} (hnorm : ‖z‖ = 1) (him : z.im ≤ 0) :
    ((-Real.arccos z.re : ℝ) : Real.Angle) = (Complex.arg z : Real.Angle) := by
  have hre_le : |z.re| ≤ 1 := by
    rw [← hnorm]; exact Complex.abs_re_le_norm z
  have hre1 : -1 ≤ z.re := neg_le_of_abs_le hre_le
  have hre2 : z.re ≤ 1 := le_of_abs_le hre_le
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 := Complex.normSq_apply z
    have h2 : Complex.normSq z = ‖z‖ ^ 2 := (Complex.sq_norm z).symm
    rw [hnorm, one_pow] at h2
    linarith [h1, h2]
  have hsin : Real.sin (-Real.arccos z.re) = z.im := by
    rw [Real.sin_neg, Real.sin_arccos]
    have : 1 - z.re ^ 2 = (-z.im) ^ 2 := by linarith
    rw [this, Real.sqrt_sq (by linarith)]
    ring
  have hcos : Real.cos (-Real.arccos z.re) = z.re := by
    rw [Real.cos_neg, Real.cos_arccos hre1 hre2]
  have hz : z = (Real.cos (-Real.arccos z.re) : ℂ) +
      (Real.sin (-Real.arccos z.re) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hcos, hsin]
  have harg := Complex.arg_cos_add_sin_mul_I_coe_angle ((-Real.arccos z.re : ℝ) : Real.Angle)
  rw [Real.Angle.cos_coe, Real.Angle.sin_coe, ← hz] at harg
  exact harg.symm

lemma pi_add_arccos_neg_re_coe_angle_of_im_nonpos {z : ℂ} (hnorm : ‖z‖ = 1) (him : z.im ≤ 0) :
    ((Real.pi + Real.arccos (-z.re) : ℝ) : Real.Angle) = (Complex.arg z : Real.Angle) := by
  have hneg_norm : ‖-z‖ = 1 := by rw [norm_neg, hnorm]
  have hneg_im : 0 ≤ (-z).im := by simp [him]
  have h1 := arccos_re_coe_angle_of_im_nonneg hneg_norm hneg_im
  simp only [Complex.neg_re] at h1
  have hz : z ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  rw [Real.Angle.coe_add, h1, Complex.arg_neg_coe_angle hz]
  rw [add_comm (Real.pi : Real.Angle), add_assoc, Real.Angle.coe_pi_add_coe_pi, add_zero]

lemma tendsto_unitDir_of_tendsto {α : Type*} {l : Filter α} {f : α → ℂ} {L : ℂ}
    (hf : Tendsto f l (nhds L)) (hL : L ≠ 0) :
    Tendsto (fun x => unitDir (f x)) l (nhds (unitDir L)) := by
  unfold unitDir
  refine hf.div ?_ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hL))
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (continuous_norm.continuousAt.tendsto.comp hf)

/-- Hopf's Umlaufsatz for a `C¹` periodic simple closed curve of period `1` whose minimum
imaginary part is attained at `t = 0`: any continuous lift `θ` of its tangent angle changes
by `± 2π` over `[0, 1]`. -/
theorem hopf_umlaufsatz_c1
    (γ γ' : ℝ → ℂ)
    (hper : ∀ t, γ (t + 1) = γ t)
    (hderiv : ∀ t, HasDerivAt γ (γ' t) t)
    (hcont' : Continuous γ')
    (hne : ∀ t, γ' t ≠ 0)
    (hinj : Set.InjOn γ (Set.Ico 0 1))
    (hmin : ∀ t, (γ 0).im ≤ (γ t).im)
    (θ : C(unitInterval, ℝ))
    (hθ : ∀ t : unitInterval, ((θ t : ℝ) : Real.Angle) = (Complex.arg (γ' t) : Real.Angle)) :
    θ 1 - θ 0 = 2 * Real.pi ∨ θ 1 - θ 0 = -(2 * Real.pi) := by
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hper' : ∀ t, γ' (t + 1) = γ' t := by
    intro t
    have hshift : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id' t).add_const (1 : ℝ)
    have h1 : HasDerivAt (fun x => γ (x + 1)) (γ' (t + 1)) t := by
      simpa [Function.comp_def] using (hderiv (t + 1)).scomp t hshift
    have h2 : (fun x => γ (x + 1)) = γ := funext hper
    rw [h2] at h1
    exact h1.unique (hderiv t)
  have htan_im : (γ' 0).im = 0 := by
    have hder_im : HasDerivAt (fun t => (γ t).im) (γ' 0).im 0 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hderiv 0))
    have hlmin : IsLocalMin (fun t => (γ t).im) 0 :=
      Eventually.of_forall hmin
    exact hlmin.hasDerivAt_eq_zero hder_im
  have htan_re_ne : (γ' 0).re ≠ 0 := by
    intro hre
    apply hne 0
    exact Complex.ext hre htan_im
  let Tri := { p : unitInterval × unitInterval // (p.1 : ℝ) ≤ (p.2 : ℝ) }
  let secant : Tri → ℂ := fun p =>
    if (p.1.1 : ℝ) = (p.1.2 : ℝ) then unitDir (γ' p.1.1)
    else if (p.1.1 : ℝ) = 0 ∧ (p.1.2 : ℝ) = 1 then -unitDir (γ' 0)
    else unitDir (γ p.1.2 - γ p.1.1)
  have hsec_diff_ne : ∀ p : Tri, (p.1.1 : ℝ) ≠ (p.1.2 : ℝ) →
      ¬((p.1.1 : ℝ) = 0 ∧ (p.1.2 : ℝ) = 1) → γ p.1.2 - γ p.1.1 ≠ 0 := by
    intro p hne_st hnot01 hzero
    have heq : γ p.1.2 = γ p.1.1 := sub_eq_zero.mp hzero
    have hs0 : (0 : ℝ) ≤ p.1.1 := p.1.1.2.1
    have ht1 : (p.1.2 : ℝ) ≤ 1 := p.1.2.2.2
    have hlt : (p.1.1 : ℝ) < p.1.2 := lt_of_le_of_ne p.2 hne_st
    rcases lt_or_eq_of_le ht1 with ht_lt | ht_eq
    · have hs_mem : (p.1.1 : ℝ) ∈ Set.Ico 0 1 := ⟨hs0, hlt.trans ht_lt⟩
      have ht_mem : (p.1.2 : ℝ) ∈ Set.Ico 0 1 := ⟨hs0.trans hlt.le, ht_lt⟩
      exact hne_st (hinj ht_mem hs_mem heq).symm
    · have hs_pos : 0 < (p.1.1 : ℝ) := by
        rcases eq_or_lt_of_le hs0 with hs_zero | hs_gt
        · exfalso; exact hnot01 ⟨hs_zero.symm, ht_eq⟩
        · exact hs_gt
      have hs_lt1 : (p.1.1 : ℝ) < 1 := ht_eq ▸ hlt
      have h0_mem : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
      have hs_mem : (p.1.1 : ℝ) ∈ Set.Ico 0 1 := ⟨hs0, hs_lt1⟩
      have heq0 : γ 0 = γ p.1.1 := by
        have : γ 1 = γ 0 := by simpa using hper 0
        rw [← this, ← ht_eq, heq]
      have := hinj h0_mem hs_mem heq0
      linarith
  have hsec_norm : ∀ p : Tri, ‖secant p‖ = 1 := by
    intro p
    dsimp only [secant]
    split_ifs with h1 h2
    · exact norm_unitDir (hne _)
    · rw [norm_neg]; exact norm_unitDir (hne 0)
    · exact norm_unitDir (hsec_diff_ne p h1 h2)
  have hsec_ne : ∀ p : Tri, secant p ≠ 0 := fun p => by
    intro h; have := hsec_norm p; rw [h, norm_zero] at this; norm_num at this
  have hsec_cont : Continuous secant := by
    rw [continuous_iff_continuousAt]
    intro p
    have hslope : ∀ t₀ : ℝ, Tendsto (fun q : ℝ × ℝ =>
        if q.1 = q.2 then γ' q.1 else (γ q.2 - γ q.1) / ((q.2 - q.1 : ℝ) : ℂ))
        (nhds (t₀, t₀)) (nhds (γ' t₀)) := by
      intro t₀
      rw [Metric.tendsto_nhds_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hcontδ⟩ := Metric.continuousAt_iff.mp (hcont'.continuousAt (x := t₀))
        (ε / 2) (by linarith)
      refine ⟨δ, hδ, fun q hq => ?_⟩
      have hq1 : dist q.1 t₀ < δ := (le_max_left _ _).trans_lt hq
      have hq2 : dist q.2 t₀ < δ := (le_max_right _ _).trans_lt hq
      by_cases hqq : q.1 = q.2
      · simp only [hqq, ↓reduceIte]
        have := hcontδ hq2
        linarith
      · simp only [hqq, ↓reduceIte]
        -- Apply real MVT on re and im over the unordered endpoints a < b
        let a := min q.1 q.2
        let b := max q.1 q.2
        have hab : a < b := by
          rcases lt_or_gt_of_ne hqq with h | h
          · simp [a, b, min_eq_left h.le, max_eq_right h.le, h]
          · simp [a, b, min_eq_right h.le, max_eq_left h.le, h]
        have hre_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (γ t).re) (γ' x).re x :=
          fun x _ => Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x)
        have him_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (γ t).im) (γ' x).im x :=
          fun x _ => Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x)
        obtain ⟨c₁, hc₁, hre_eq⟩ := exists_hasDerivAt_eq_slope (fun t => (γ t).re)
          (fun t => (γ' t).re) hab (Complex.continuous_re.comp hγ_cont).continuousOn hre_deriv
        obtain ⟨c₂, hc₂, him_eq⟩ := exists_hasDerivAt_eq_slope (fun t => (γ t).im)
          (fun t => (γ' t).im) hab (Complex.continuous_im.comp hγ_cont).continuousOn him_deriv
        have hdist_in : ∀ c ∈ Set.Ioo a b, dist c t₀ < δ := by
          intro c ⟨hca, hcb⟩
          rw [Real.dist_eq] at hq1 hq2 ⊢
          rw [abs_lt] at hq1 hq2 ⊢
          have ha_gt : t₀ - δ < a := lt_min (by linarith) (by linarith)
          have hb_lt : b < t₀ + δ := max_lt (by linarith) (by linarith)
          constructor <;> linarith
        have hre_slope : ((γ q.2 - γ q.1) / ((q.2 - q.1 : ℝ) : ℂ)).re = (γ' c₁).re := by
          rw [Complex.div_ofReal_re, Complex.sub_re, hre_eq]
          rcases lt_or_gt_of_ne hqq with h | h
          · simp [a, b, min_eq_left h.le, max_eq_right h.le]
          · simp only [a, b, min_eq_right h.le, max_eq_left h.le]
            have hne' : q.2 - q.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hqq)
            have hne'' : q.1 - q.2 ≠ 0 := sub_ne_zero.mpr hqq
            field_simp; ring
        have him_slope : ((γ q.2 - γ q.1) / ((q.2 - q.1 : ℝ) : ℂ)).im = (γ' c₂).im := by
          rw [Complex.div_ofReal_im, Complex.sub_im, him_eq]
          rcases lt_or_gt_of_ne hqq with h | h
          · simp [a, b, min_eq_left h.le, max_eq_right h.le]
          · simp only [a, b, min_eq_right h.le, max_eq_left h.le]
            have hne' : q.2 - q.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hqq)
            have hne'' : q.1 - q.2 ≠ 0 := sub_ne_zero.mpr hqq
            field_simp; ring
        have hd1 : |(γ' c₁).re - (γ' t₀).re| < ε / 2 := by
          calc |(γ' c₁).re - (γ' t₀).re| = |(γ' c₁ - γ' t₀).re| := by simp
            _ ≤ ‖γ' c₁ - γ' t₀‖ := Complex.abs_re_le_norm _
            _ = dist (γ' c₁) (γ' t₀) := (dist_eq_norm _ _).symm
            _ < ε / 2 := hcontδ (hdist_in c₁ hc₁)
        have hd2 : |(γ' c₂).im - (γ' t₀).im| < ε / 2 := by
          calc |(γ' c₂).im - (γ' t₀).im| = |(γ' c₂ - γ' t₀).im| := by simp
            _ ≤ ‖γ' c₂ - γ' t₀‖ := Complex.abs_im_le_norm _
            _ = dist (γ' c₂) (γ' t₀) := (dist_eq_norm _ _).symm
            _ < ε / 2 := hcontδ (hdist_in c₂ hc₂)
        rw [dist_eq_norm]
        calc ‖(γ q.2 - γ q.1) / ((q.2 - q.1 : ℝ) : ℂ) - γ' t₀‖
            ≤ |((γ q.2 - γ q.1) / ((q.2 - q.1 : ℝ) : ℂ) - γ' t₀).re| +
              |((γ q.2 - γ q.1) / ((q.2 - q.1 : ℝ) : ℂ) - γ' t₀).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |(γ' c₁).re - (γ' t₀).re| + |(γ' c₂).im - (γ' t₀).im| := by
              simp only [Complex.sub_re, Complex.sub_im, hre_slope, him_slope]
          _ < ε := by linarith
    by_cases h1 : (p.1.1 : ℝ) = (p.1.2 : ℝ)
    · have hval : secant p = unitDir (γ' p.1.1) := by simp only [secant, h1, ↓reduceIte]
      rw [ContinuousAt, hval]
      let g : Tri → ℂ := fun q =>
        if (q.1.1 : ℝ) = (q.1.2 : ℝ) then γ' q.1.1
        else (γ q.1.2 - γ q.1.1) / (((q.1.2 : ℝ) - (q.1.1 : ℝ) : ℝ) : ℂ)
      have hg_tend : Tendsto g (nhds p) (nhds (γ' p.1.1)) := by
        have hproj : Tendsto (fun q : Tri => ((q.1.1 : ℝ), (q.1.2 : ℝ)))
            (nhds p) (nhds ((p.1.1 : ℝ), (p.1.1 : ℝ))) := by
          have hc : Continuous (fun q : Tri => ((q.1.1 : ℝ), (q.1.2 : ℝ))) := by fun_prop
          have ht := hc.continuousAt (x := p) |>.tendsto
          rwa [show ((p.1.1 : ℝ), (p.1.2 : ℝ)) = ((p.1.1 : ℝ), (p.1.1 : ℝ)) from
            Prod.ext rfl h1.symm] at ht
        exact (hslope p.1.1).comp hproj
      have hu_tend := tendsto_unitDir_of_tendsto hg_tend (hne _)
      refine hu_tend.congr' ?_
      have hev : ∀ᶠ q : Tri in nhds p, ((q.1.2 : ℝ) - (q.1.1 : ℝ)) < 1 := by
        have hc : Continuous (fun q : Tri => (q.1.2 : ℝ) - (q.1.1 : ℝ)) := by fun_prop
        have hlt : (p.1.2 : ℝ) - (p.1.1 : ℝ) < 1 := by linarith
        exact hc.continuousAt.eventually (gt_mem_nhds hlt)
      refine hev.mono fun q hq => ?_
      dsimp only [g, secant]
      by_cases hqq : (q.1.1 : ℝ) = (q.1.2 : ℝ)
      · simp only [hqq, ↓reduceIte]
      · have hnot01 : ¬((q.1.1 : ℝ) = 0 ∧ (q.1.2 : ℝ) = 1) := by
          rintro ⟨h0, h1'⟩; linarith
        have hpos : 0 < (q.1.2 : ℝ) - (q.1.1 : ℝ) := sub_pos.mpr (lt_of_le_of_ne q.2 hqq)
        simp only [hqq, hnot01, ↓reduceIte]
        exact unitDir_div_pos hpos _
    · by_cases h2 : (p.1.1 : ℝ) = 0 ∧ (p.1.2 : ℝ) = 1
      · have hval : secant p = -unitDir (γ' 0) := by
          simp only [secant, h2.1, h2.2, zero_ne_one, and_self, ↓reduceIte]
        rw [ContinuousAt, hval]
        let g : Tri → ℂ := fun q =>
          if ((q.1.2 : ℝ) - 1) = (q.1.1 : ℝ) then γ' ((q.1.2 : ℝ) - 1)
          else (γ q.1.1 - γ ((q.1.2 : ℝ) - 1)) / (((q.1.1 : ℝ) - ((q.1.2 : ℝ) - 1) : ℝ) : ℂ)
        have hg_tend : Tendsto g (nhds p) (nhds (γ' 0)) := by
          have hproj : Tendsto (fun q : Tri => ((q.1.2 : ℝ) - 1, (q.1.1 : ℝ)))
              (nhds p) (nhds (0, 0)) := by
            have hc : Continuous (fun q : Tri => ((q.1.2 : ℝ) - 1, (q.1.1 : ℝ))) := by fun_prop
            have ht := hc.continuousAt (x := p) |>.tendsto
            rwa [show ((p.1.2 : ℝ) - 1, (p.1.1 : ℝ)) = (0, 0) from
              Prod.ext (by linarith [h2.2]) h2.1] at ht
          exact (hslope 0).comp hproj
        have hu_tend := (tendsto_unitDir_of_tendsto hg_tend (hne 0)).neg
        refine hu_tend.congr' ?_
        have hev : ∀ᶠ q : Tri in nhds p, (1 / 2 : ℝ) < (q.1.2 : ℝ) - (q.1.1 : ℝ) := by
          have hc : Continuous (fun q : Tri => (q.1.2 : ℝ) - (q.1.1 : ℝ)) := by fun_prop
          have hlt : (1 / 2 : ℝ) < (p.1.2 : ℝ) - (p.1.1 : ℝ) := by linarith [h2.1, h2.2]
          exact hc.continuousAt.eventually (lt_mem_nhds hlt)
        refine hev.mono fun q hq => ?_
        have hqne : (q.1.1 : ℝ) ≠ (q.1.2 : ℝ) := by linarith
        dsimp only [g, secant]
        by_cases hq01 : (q.1.1 : ℝ) = 0 ∧ (q.1.2 : ℝ) = 1
        · simp only [hq01.1, hq01.2, zero_ne_one, and_self, sub_self, ↓reduceIte]
        · have hne' : (q.1.2 : ℝ) - 1 ≠ (q.1.1 : ℝ) := by
            intro heq
            have h0 : (0 : ℝ) ≤ q.1.1 := q.1.1.2.1
            have h1' : (q.1.2 : ℝ) ≤ 1 := q.1.2.2.2
            exact hq01 ⟨by linarith, by linarith⟩
          have hpos : 0 < (q.1.1 : ℝ) - ((q.1.2 : ℝ) - 1) := by
            have h0 : (0 : ℝ) ≤ q.1.1 := q.1.1.2.1
            have h1' : (q.1.2 : ℝ) ≤ 1 := q.1.2.2.2
            rcases lt_or_eq_of_le (show (q.1.2 : ℝ) - 1 ≤ (q.1.1 : ℝ) by linarith) with hlt | heq
            · linarith
            · exact (hne' heq).elim
          simp only [hqne, hq01, hne', ↓reduceIte]
          rw [unitDir_div_pos hpos]
          have hper_q : γ ((q.1.2 : ℝ) - 1) = γ q.1.2 := by
            have := hper ((q.1.2 : ℝ) - 1)
            simpa using this.symm
          rw [hper_q]
          unfold unitDir
          rw [← neg_div, neg_sub, norm_sub_rev]
      · have hval : secant p = unitDir (γ p.1.2 - γ p.1.1) := by
          simp only [secant, h1, h2, ↓reduceIte]
        rw [ContinuousAt, hval]
        have hdiff_cont : Continuous (fun q : Tri => γ q.1.2 - γ q.1.1) :=
          (hγ_cont.comp (by fun_prop)).sub (hγ_cont.comp (by fun_prop))
        have hu_tend := tendsto_unitDir_of_tendsto hdiff_cont.continuousAt.tendsto
          (hsec_diff_ne p h1 h2)
        refine hu_tend.congr' ?_
        have hev1 : ∀ᶠ q : Tri in nhds p, (q.1.1 : ℝ) ≠ (q.1.2 : ℝ) := by
          have hc : Continuous (fun q : Tri => (q.1.2 : ℝ) - (q.1.1 : ℝ)) := by fun_prop
          have hpos : 0 < (p.1.2 : ℝ) - (p.1.1 : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.2 h1)
          exact (hc.continuousAt.eventually (lt_mem_nhds hpos)).mono fun q hq => by linarith
        have hev2 : ∀ᶠ q : Tri in nhds p, ¬((q.1.1 : ℝ) = 0 ∧ (q.1.2 : ℝ) = 1) := by
          have hc : Continuous (fun q : Tri => (q.1.2 : ℝ) - (q.1.1 : ℝ)) := by fun_prop
          have hlt : (p.1.2 : ℝ) - (p.1.1 : ℝ) < 1 := by
            have h0 : (0 : ℝ) ≤ p.1.1 := p.1.1.2.1
            have h1' : (p.1.2 : ℝ) ≤ 1 := p.1.2.2.2
            by_contra hge; push Not at hge
            exact h2 ⟨by linarith, by linarith⟩
          exact (hc.continuousAt.eventually (gt_mem_nhds hlt)).mono fun q hq ⟨h0, h1'⟩ => by
            linarith
        refine (hev1.and hev2).mono fun q ⟨hq1, hq2⟩ => ?_
        simp only [secant, hq1, hq2, ↓reduceIte]
  let angleMap : C(Tri, Real.Angle) :=
    ⟨fun p => (Complex.arg (secant p) : Real.Angle), by
      rw [continuous_iff_continuousAt]
      intro p
      exact (Complex.continuousAt_arg_coe_angle (hsec_ne p)).comp hsec_cont.continuousAt⟩
  let diagPath : C(unitInterval, Tri) := ⟨fun t => ⟨(t, t), le_rfl⟩, by fun_prop⟩
  let twoLegsFun : unitInterval → Tri := fun t =>
    ⟨(⟨max 0 (2 * (t : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩,
      ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩), by
      dsimp
      exact max_le (le_min (by linarith [t.2.1]) zero_le_one)
        (le_min (by linarith [t.2.1]) (by linarith [t.2.2]))⟩
  have htwoLegs_cont : Continuous twoLegsFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Continuous.subtype_mk (by fun_prop) _
    · exact Continuous.subtype_mk (by fun_prop) _
  let twoLegs : C(unitInterval, Tri) := ⟨twoLegsFun, htwoLegs_cont⟩
  let γ₀ : C(unitInterval, Real.Angle) := angleMap.comp diagPath
  let γ₁ : C(unitInterval, Real.Angle) := angleMap.comp twoLegs
  have hhom : γ₀.HomotopicRel γ₁ {0, 1} := by
    let Htri : unitInterval × unitInterval → Tri := fun p =>
      ⟨(⟨(1 - (p.1 : ℝ)) * ((diagPath p.2).1.1 : ℝ) + (p.1 : ℝ) * ((twoLegs p.2).1.1 : ℝ), by
          have := p.1.2.1; have := p.1.2.2
          have := (diagPath p.2).1.1.2.1; have := (twoLegs p.2).1.1.2.1; nlinarith, by
          have := p.1.2.1; have := p.1.2.2
          have := (diagPath p.2).1.1.2.2; have := (twoLegs p.2).1.1.2.2; nlinarith⟩,
        ⟨(1 - (p.1 : ℝ)) * ((diagPath p.2).1.2 : ℝ) + (p.1 : ℝ) * ((twoLegs p.2).1.2 : ℝ), by
          have := p.1.2.1; have := p.1.2.2
          have := (diagPath p.2).1.2.2.1; have := (twoLegs p.2).1.2.2.1; nlinarith, by
          have := p.1.2.1; have := p.1.2.2
          have := (diagPath p.2).1.2.2.2; have := (twoLegs p.2).1.2.2.2; nlinarith⟩), by
        dsimp
        have := p.1.2.1; have := p.1.2.2
        have := (diagPath p.2).2; have := (twoLegs p.2).2
        nlinarith⟩
    have hHtri_cont : Continuous Htri := by
      have hc1 : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hcd1 : Continuous (fun p : unitInterval × unitInterval => ((diagPath p.2).1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
          (diagPath.continuous.comp continuous_snd)))
      have hcd2 : Continuous (fun p : unitInterval × unitInterval => ((diagPath p.2).1.2 : ℝ)) :=
        continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
          (diagPath.continuous.comp continuous_snd)))
      have hct1 : Continuous (fun p : unitInterval × unitInterval => ((twoLegs p.2).1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
          (twoLegs.continuous.comp continuous_snd)))
      have hct2 : Continuous (fun p : unitInterval × unitInterval => ((twoLegs p.2).1.2 : ℝ)) :=
        continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
          (twoLegs.continuous.comp continuous_snd)))
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact Continuous.subtype_mk (((continuous_const.sub hc1).mul hcd1).add (hc1.mul hct1)) _
      · exact Continuous.subtype_mk (((continuous_const.sub hc1).mul hcd2).add (hc1.mul hct2)) _
    refine ⟨{
      toFun := fun p => angleMap (Htri p)
      continuous_toFun := angleMap.continuous.comp hHtri_cont
      map_zero_left := fun t => by
        change angleMap (Htri (0, t)) = angleMap (diagPath t)
        congr 1; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [Htri]
      map_one_left := fun t => by
        change angleMap (Htri (1, t)) = angleMap (twoLegs t)
        congr 1; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [Htri]
      prop' := fun σ t ht => by
        rcases ht with rfl | rfl
        · change angleMap (Htri (σ, 0)) = angleMap (diagPath 0)
          congr 1; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;>
            simp [Htri, diagPath, twoLegs, twoLegsFun]
        · change angleMap (Htri (σ, 1)) = angleMap (diagPath 1)
          congr 1; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;>
            (simp [Htri, diagPath, twoLegs, twoLegsFun]; try norm_num)
    }⟩
  have hleft_im : ∀ u : unitInterval, 0 ≤ (secant ⟨(0, u), u.2.1⟩).im := by
    intro u
    dsimp only [secant]
    split_ifs with h1 h2
    · unfold unitDir
      rw [Complex.div_ofReal_im]
      simp [htan_im]
    · unfold unitDir
      rw [Complex.neg_im, Complex.div_ofReal_im, htan_im, zero_div, neg_zero]
    · unfold unitDir
      rw [Complex.div_ofReal_im]
      exact div_nonneg (by simpa [Complex.sub_im] using sub_nonneg.mpr (hmin u)) (norm_nonneg _)
  have htop_im : ∀ u : unitInterval, (secant ⟨(u, 1), u.2.2⟩).im ≤ 0 := by
    intro u
    dsimp only [secant]
    split_ifs with h1 h2
    · unfold unitDir
      rw [Complex.div_ofReal_im]
      have hu1 : (u : ℝ) = 1 := h1
      have h10 : γ' 1 = γ' 0 := by simpa using hper' 0
      rw [hu1, h10, htan_im, zero_div]
    · unfold unitDir
      rw [Complex.neg_im, Complex.div_ofReal_im, htan_im, zero_div, neg_zero]
    · unfold unitDir
      rw [Complex.div_ofReal_im]
      have h10 : γ 1 = γ 0 := by simpa using hper 0
      have him : (γ 1 - γ u).im ≤ 0 := by
        rw [h10, Complex.sub_im]; linarith [hmin u]
      exact div_nonpos_of_nonpos_of_nonneg him (norm_nonneg _)
  have hθ_lifts : ((↑) : ℝ → Real.Angle) ∘ θ = γ₀ := by
    ext t
    simp only [Function.comp_apply, γ₀, ContinuousMap.comp_apply, angleMap, diagPath,
      ContinuousMap.coe_mk, secant, ↓reduceIte]
    rw [arg_unitDir_coe_angle (hne _)]
    exact hθ t
  have hcov : IsCoveringMap ((↑) : ℝ → Real.Angle) :=
    AddCircle.isCoveringMap_coe (2 * Real.pi)
  have hcompare : ∀ f₁ : C(unitInterval, ℝ), (((↑) : ℝ → Real.Angle) ∘ f₁ = γ₁) →
      θ 1 - θ 0 = f₁ 1 - f₁ 0 := by
    intro f₁ hf₁
    have h0eq : ((θ 0 : ℝ) : Real.Angle) = (f₁ 0 : Real.Angle) := by
      have h1 := congr_fun hθ_lifts 0
      have h2 := congr_fun hf₁ 0
      have h3 : γ₀ 0 = γ₁ 0 := by
        change angleMap (diagPath 0) = angleMap (twoLegs 0)
        congr 1; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;>
          simp [diagPath, twoLegs, twoLegsFun]
      exact h1.trans (h3.trans h2.symm)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ 0 - f₁ 0 = k • (2 * Real.pi) := by
      have hmem := QuotientAddGroup.eq_iff_sub_mem.mp h0eq.symm
      rw [AddSubgroup.mem_zmultiples_iff] at hmem
      rcases hmem with ⟨k, hk⟩
      exact ⟨-k, by rw [neg_zsmul]; linarith [hk]⟩
    let θ' : C(unitInterval, ℝ) :=
      ⟨fun t => θ t - k • (2 * Real.pi), by fun_prop⟩
    have hθ'_0 : θ' 0 = f₁ 0 := by dsimp [θ']; linarith
    have hθ'_lifts : ((↑) : ℝ → Real.Angle) ∘ θ' = γ₀ := by
      ext t
      simp only [Function.comp_apply, θ', ContinuousMap.coe_mk]
      rw [Real.Angle.coe_sub]
      have hz : ((k • (2 * Real.pi) : ℝ) : Real.Angle) = 0 := by
        change ((k • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0
        rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
      rw [hz, sub_zero]
      exact congr_fun hθ_lifts t
    have hγ₀_0 : γ₀ 0 = (f₁ 0 : Real.Angle) := by
      rw [← congr_fun hθ'_lifts 0, Function.comp_apply, hθ'_0]
    have hγ₁_0 : γ₁ 0 = (f₁ 0 : Real.Angle) := (congr_fun hf₁ 0).symm
    have hlift0 : θ' = hcov.liftPath γ₀ (f₁ 0) hγ₀_0 :=
      (hcov.eq_liftPath_iff' hγ₀_0).mpr ⟨hθ'_lifts, hθ'_0⟩
    have hlift1 : f₁ = hcov.liftPath γ₁ (f₁ 0) hγ₁_0 :=
      (hcov.eq_liftPath_iff' hγ₁_0).mpr ⟨hf₁, rfl⟩
    have hend : θ' 1 = f₁ 1 := by
      have h1 := congr_arg (fun g : C(unitInterval, ℝ) => g 1) hlift0
      have h2 := congr_arg (fun g : C(unitInterval, ℝ) => g 1) hlift1
      rw [h1, h2]
      exact hcov.liftPath_apply_one_eq_of_homotopicRel hhom (f₁ 0) hγ₀_0 hγ₁_0
    dsimp [θ'] at hend
    linarith
  have htwo_0 : twoLegs 0 = ⟨(0, 0), le_rfl⟩ := by
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [twoLegs, twoLegsFun]
  have htwo_half : twoLegs ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨(0, 1), by norm_num⟩ := by
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [twoLegs, twoLegsFun]
  have htwo_1 : twoLegs 1 = ⟨(1, 1), le_rfl⟩ := by
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;>
      (simp [twoLegs, twoLegsFun]; try norm_num)
  have htwo_left : ∀ (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2),
      twoLegs t = ⟨(0, ⟨2 * t, by linarith [t.2.1], by linarith [ht]⟩), by dsimp; linarith [t.2.1]⟩ := by
    intro t ht
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · simp only [twoLegs, twoLegsFun, ContinuousMap.coe_mk]
      exact max_eq_left (by linarith)
    · simp only [twoLegs, twoLegsFun, ContinuousMap.coe_mk]
      exact min_eq_left (by linarith)
  have htwo_right : ∀ (t : unitInterval) (ht : ¬((t : ℝ) ≤ 1 / 2)),
      twoLegs t = ⟨(⟨2 * t - 1, by linarith [ht], by linarith [t.2.2]⟩, 1), by dsimp; linarith [t.2.2]⟩ := by
    intro t ht
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · simp only [twoLegs, twoLegsFun, ContinuousMap.coe_mk]
      exact max_eq_right (by linarith)
    · simp only [twoLegs, twoLegsFun, ContinuousMap.coe_mk]
      exact min_eq_right (by linarith)
  rcases lt_or_gt_of_ne htan_re_ne with hneg | hpos
  · right
    have hu0 : unitDir (γ' 0) = -1 := by
      unfold unitDir
      have hnorm : ‖γ' 0‖ = -(γ' 0).re := by
        rw [Complex.norm_def, Complex.normSq_apply, htan_im]
        have : (γ' 0).re * (γ' 0).re + 0 * 0 = (γ' 0).re ^ 2 := by ring
        rw [this, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
      rw [hnorm]
      apply Complex.ext
      · rw [Complex.div_ofReal_re]; simp [div_neg, div_self htan_re_ne]
      · rw [Complex.div_ofReal_im, htan_im]; simp
    have hsec_00 : secant (twoLegs 0) = -1 := by
      rw [htwo_0]; simp [secant, hu0]
    have hsec_01 : secant (twoLegs ⟨1 / 2, by norm_num, by norm_num⟩) = 1 := by
      rw [htwo_half]; simp [secant, hu0]
    have hsec_11 : secant (twoLegs 1) = -1 := by
      rw [htwo_1]
      have h10 : γ' 1 = γ' 0 := by simpa using hper' 0
      simp [secant, h10, hu0]
    let f₁Fun : unitInterval → ℝ := fun t =>
      if (t : ℝ) ≤ 1 / 2 then Real.arccos (secant (twoLegs t)).re
      else -Real.arccos (secant (twoLegs t)).re
    have hf₁_cont : Continuous f₁Fun := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const ?_
      intro t ht
      have ht' : t = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext ht
      rw [ht', hsec_01]
      simp [Real.arccos_one]
    let f₁ : C(unitInterval, ℝ) := ⟨f₁Fun, hf₁_cont⟩
    have hf₁_lifts : ((↑) : ℝ → Real.Angle) ∘ f₁ = γ₁ := by
      ext t
      simp only [Function.comp_apply, f₁, f₁Fun, ContinuousMap.coe_mk, γ₁, ContinuousMap.comp_apply,
        angleMap]
      split_ifs with h
      · have him : 0 ≤ (secant (twoLegs t)).im := by
          rw [htwo_left t h]; exact hleft_im _
        exact arccos_re_coe_angle_of_im_nonneg (hsec_norm _) him
      · have him : (secant (twoLegs t)).im ≤ 0 := by
          rw [htwo_right t h]; exact htop_im _
        exact neg_arccos_re_coe_angle_of_im_nonpos (hsec_norm _) him
    rw [hcompare f₁ hf₁_lifts]
    have hf0 : f₁ 0 = Real.pi := by
      simp [f₁, f₁Fun, hsec_00, Real.arccos_neg_one]
    have hf1 : f₁ 1 = -Real.pi := by
      change (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_right (by norm_num), hsec_11]
      simp [Real.arccos_neg_one]
    rw [hf0, hf1]; ring
  · left
    have hu0 : unitDir (γ' 0) = 1 := by
      unfold unitDir
      have hnorm : ‖γ' 0‖ = (γ' 0).re := by
        rw [Complex.norm_def, Complex.normSq_apply, htan_im]
        have : (γ' 0).re * (γ' 0).re + 0 * 0 = (γ' 0).re ^ 2 := by ring
        rw [this, Real.sqrt_sq hpos.le]
      rw [hnorm]
      apply Complex.ext
      · rw [Complex.div_ofReal_re, div_self htan_re_ne]; rfl
      · rw [Complex.div_ofReal_im, htan_im, zero_div]; rfl
    have hsec_00 : secant (twoLegs 0) = 1 := by
      rw [htwo_0]; simp [secant, hu0]
    have hsec_01 : secant (twoLegs ⟨1 / 2, by norm_num, by norm_num⟩) = -1 := by
      rw [htwo_half]; simp [secant, hu0]
    have hsec_11 : secant (twoLegs 1) = 1 := by
      rw [htwo_1]
      have h10 : γ' 1 = γ' 0 := by simpa using hper' 0
      simp [secant, h10, hu0]
    let f₁Fun : unitInterval → ℝ := fun t =>
      if (t : ℝ) ≤ 1 / 2 then Real.arccos (secant (twoLegs t)).re
      else Real.pi + Real.arccos (-(secant (twoLegs t)).re)
    have hf₁_cont : Continuous f₁Fun := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const ?_
      intro t ht
      have ht' : t = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext ht
      rw [ht', hsec_01]
      simp [Real.arccos_neg_one, Real.arccos_one]
    let f₁ : C(unitInterval, ℝ) := ⟨f₁Fun, hf₁_cont⟩
    have hf₁_lifts : ((↑) : ℝ → Real.Angle) ∘ f₁ = γ₁ := by
      ext t
      simp only [Function.comp_apply, f₁, f₁Fun, ContinuousMap.coe_mk, γ₁, ContinuousMap.comp_apply,
        angleMap]
      split_ifs with h
      · have him : 0 ≤ (secant (twoLegs t)).im := by
          rw [htwo_left t h]; exact hleft_im _
        exact arccos_re_coe_angle_of_im_nonneg (hsec_norm _) him
      · have him : (secant (twoLegs t)).im ≤ 0 := by
          rw [htwo_right t h]; exact htop_im _
        exact pi_add_arccos_neg_re_coe_angle_of_im_nonpos (hsec_norm _) him
    rw [hcompare f₁ hf₁_lifts]
    have hf0 : f₁ 0 = 0 := by
      simp [f₁, f₁Fun, hsec_00, Real.arccos_one]
    have hf1 : f₁ 1 = 2 * Real.pi := by
      change (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_right (by norm_num), hsec_11]
      simp [Real.arccos_neg_one]
      ring
    rw [hf0, hf1]; ring

/-! ### Part 2B: Hopf's Umlaufsatz for Simple Closed Polygons -/

structure SimplePolygon where
  n : ℕ
  hn : 3 ≤ n
  verts : Fin n → ℂ
  inj : Function.Injective verts
  no_vert_on_open : ∀ i j : Fin n,
    verts j ∉ openSegment ℝ (verts i) (verts ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)
  disj_open : ∀ i j : Fin n, i ≠ j →
    Disjoint (openSegment ℝ (verts i) (verts ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩))
             (openSegment ℝ (verts j) (verts ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩))

namespace SimplePolygon

def nextIdx (P : SimplePolygon) (i : Fin P.n) : Fin P.n :=
  ⟨(i.1 + 1) % P.n, Nat.mod_lt _ (by have := P.hn; omega)⟩

def prevIdx (P : SimplePolygon) (i : Fin P.n) : Fin P.n :=
  ⟨(i.1 + P.n - 1) % P.n, Nat.mod_lt _ (by have := P.hn; omega)⟩

lemma prev_next (P : SimplePolygon) (i : Fin P.n) :
    P.prevIdx (P.nextIdx i) = i := by
  ext
  dsimp [prevIdx, nextIdx]
  have hi := i.2
  have hn := P.hn
  by_cases h : i.1 + 1 < P.n
  · rw [Nat.mod_eq_of_lt h]
    have : i.1 + 1 + P.n - 1 = i.1 + P.n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.1 + 1 = P.n := by omega
    rw [heq, Nat.mod_self]
    have : 0 + P.n - 1 = i.1 := by omega
    rw [this, Nat.mod_eq_of_lt hi]

lemma next_prev (P : SimplePolygon) (i : Fin P.n) :
    P.nextIdx (P.prevIdx i) = i := by
  ext
  dsimp [prevIdx, nextIdx]
  have hi := i.2
  have hn := P.hn
  by_cases h : i.1 = 0
  · rw [h]
    have h1 : (0 + P.n - 1) % P.n = P.n - 1 := by
      have : 0 + P.n - 1 = P.n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : P.n - 1 + 1 = P.n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.1 + P.n - 1) % P.n = i.1 - 1 := by
      have : i.1 + P.n - 1 = (i.1 - 1) + P.n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

lemma next_ne (P : SimplePolygon) (i : Fin P.n) : P.nextIdx i ≠ i := by
  intro h
  have := congr_arg Fin.val h
  dsimp [nextIdx] at this
  have hi := i.2; have hn := P.hn
  by_cases hlt : i.1 + 1 < P.n
  · rw [Nat.mod_eq_of_lt hlt] at this; omega
  · have heq : i.1 + 1 = P.n := by omega
    rw [heq, Nat.mod_self] at this; omega

lemma next_ne_prev (P : SimplePolygon) (i : Fin P.n) :
    P.nextIdx i ≠ P.prevIdx i := by
  intro h
  have := congr_arg Fin.val h
  dsimp [nextIdx, prevIdx] at this
  have hi := i.2; have hn := P.hn
  by_cases h0 : i.1 = 0
  · rw [h0] at this
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < P.n),
        Nat.mod_eq_of_lt (by omega : 0 + P.n - 1 < P.n)] at this
    omega
  · by_cases hlast : i.1 + 1 = P.n
    · rw [hlast, Nat.mod_self] at this
      have h1 : (i.1 + P.n - 1) % P.n = i.1 - 1 := by
        have : i.1 + P.n - 1 = (i.1 - 1) + P.n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at this; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < P.n)] at this
      have h1 : (i.1 + P.n - 1) % P.n = i.1 - 1 := by
        have : i.1 + P.n - 1 = (i.1 - 1) + P.n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at this; omega

noncomputable def edgeLen (P : SimplePolygon) (i : Fin P.n) : ℝ :=
  ‖P.verts (P.nextIdx i) - P.verts i‖

lemma edgeLen_pos (P : SimplePolygon) (i : Fin P.n) : 0 < P.edgeLen i :=
  norm_pos_iff.mpr (sub_ne_zero.mpr fun h => P.next_ne i (P.inj h))

noncomputable def dir (P : SimplePolygon) (i : Fin P.n) : ℂ :=
  unitDir (P.verts (P.nextIdx i) - P.verts i)

lemma norm_dir (P : SimplePolygon) (i : Fin P.n) : ‖P.dir i‖ = 1 :=
  norm_unitDir (sub_ne_zero.mpr fun h => P.next_ne i (P.inj h))

lemma dir_ne_zero (P : SimplePolygon) (i : Fin P.n) : P.dir i ≠ 0 :=
  unitDir_ne_zero (sub_ne_zero.mpr fun h => P.next_ne i (P.inj h))

lemma edge_eq_len_mul_dir (P : SimplePolygon) (i : Fin P.n) :
    P.verts (P.nextIdx i) - P.verts i = (P.edgeLen i : ℂ) * P.dir i := by
  dsimp [edgeLen, dir, unitDir]
  have hne : (‖P.verts (P.nextIdx i) - P.verts i‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (P.edgeLen_pos i).ne'
  rw [mul_div_cancel₀ _ hne]

lemma dir_ne_neg_prev (P : SimplePolygon) (i : Fin P.n) :
    P.dir i ≠ -P.dir (P.prevIdx i) := by
  intro hback
  let a := P.edgeLen i
  let b := P.edgeLen (P.prevIdx i)
  have ha : 0 < a := P.edgeLen_pos i
  have hb : 0 < b := P.edgeLen_pos (P.prevIdx i)
  have h1 : P.verts (P.nextIdx i) - P.verts i = (a : ℂ) * P.dir i := P.edge_eq_len_mul_dir i
  have h2 : P.verts (P.prevIdx i) - P.verts i = (b : ℂ) * P.dir i := by
    have hprev := P.edge_eq_len_mul_dir (P.prevIdx i)
    rw [P.next_prev] at hprev
    have hneg : P.verts (P.prevIdx i) - P.verts i = -(P.verts i - P.verts (P.prevIdx i)) := by ring
    rw [hneg, hprev, hback]
    ring
  rcases lt_trichotomy a b with hlt | heq | hgt
  · -- a < b: verts (nextIdx i) lies in openSegment (verts (prevIdx i)) (verts i)
    apply P.no_vert_on_open (P.prevIdx i) (P.nextIdx i)
    rw [show (⟨((P.prevIdx i).1 + 1) % P.n, _⟩ : Fin P.n) = i from P.next_prev i]
    refine ⟨a / b, 1 - a / b, div_pos ha hb, sub_pos.mpr ((div_lt_one hb).mpr hlt), by ring, ?_⟩
    have hbne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hgoal : (a / b : ℝ) • P.verts (P.prevIdx i) + (1 - a / b : ℝ) • P.verts i =
        P.verts i + ((a / b : ℝ) : ℂ) * (P.verts (P.prevIdx i) - P.verts i) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hgoal, h2, Complex.ofReal_div]
    rw [show (a : ℂ) / (b : ℂ) * ((b : ℂ) * P.dir i) = (a : ℂ) * P.dir i by
      field_simp]
    rw [← h1]; ring
  · -- a = b: verts (nextIdx i) = verts (prevIdx i)
    have hveq : P.verts (P.nextIdx i) = P.verts (P.prevIdx i) := by
      have : P.verts (P.nextIdx i) - P.verts i = P.verts (P.prevIdx i) - P.verts i := by
        rw [h1, h2, heq]
      exact sub_left_inj.mp this
    exact P.next_ne_prev i (P.inj hveq)
  · -- b < a: verts (prevIdx i) lies in openSegment (verts i) (verts (nextIdx i))
    apply P.no_vert_on_open i (P.prevIdx i)
    refine ⟨1 - b / a, b / a, sub_pos.mpr ((div_lt_one ha).mpr hgt), div_pos hb ha, by ring, ?_⟩
    have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hgoal : (1 - b / a : ℝ) • P.verts i + (b / a : ℝ) • P.verts (P.nextIdx i) =
        P.verts i + ((b / a : ℝ) : ℂ) * (P.verts (P.nextIdx i) - P.verts i) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    change (1 - b / a : ℝ) • P.verts i + (b / a : ℝ) • P.verts (P.nextIdx i) = P.verts (P.prevIdx i)
    rw [hgoal, h1, Complex.ofReal_div]
    rw [show (b : ℂ) / (a : ℂ) * ((a : ℂ) * P.dir i) = (b : ℂ) * P.dir i by
      field_simp]
    rw [← h2]; ring

noncomputable def turnAngle (P : SimplePolygon) (i : Fin P.n) : ℝ :=
  Complex.arg (P.dir i / P.dir (P.prevIdx i))

noncomputable def turningSum (P : SimplePolygon) : ℝ :=
  ∑ i : Fin P.n, P.turnAngle i

lemma turnAngle_ratio_ne_neg_one (P : SimplePolygon) (i : Fin P.n) :
    P.dir i / P.dir (P.prevIdx i) ≠ -1 := by
  intro h
  have hne := P.dir_ne_zero (P.prevIdx i)
  have := (div_eq_iff hne).mp h
  exact P.dir_ne_neg_prev i (by simpa using this)

lemma convex_one_unit_mem_slitPlane {w : ℂ} (hw : ‖w‖ = 1) (hwne : w ≠ -1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((1 - u : ℝ) : ℂ) + (u : ℂ) * w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    have hsq : w.re ^ 2 = 1 := by
      have h1 := Complex.normSq_apply w
      have h2 : Complex.normSq w = ‖w‖ ^ 2 := (Complex.sq_norm w).symm
      rw [hw, one_pow] at h2
      rw [him] at h1
      nlinarith
    have hre1 : w.re = 1 := by
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact h
      · exfalso; exact hwne (Complex.ext h (by simpa using him))
    simp [hre1]
  · rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · left; simp
    · right
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        zero_mul, add_zero]
      exact mul_ne_zero hu_pos.ne' him

/-- Helper: a periodic function of period `T > 0` that agrees on each piece `[c k, c (k+1)]`
with a `C¹` function `g k` whose derivative matches `f'` on `[c k, c (k+1)]` is differentiable
everywhere with derivative `f'`. -/
lemma hasDerivAt_of_periodic_piecewise {M : ℕ} (hM : 0 < M)
    {T : ℝ} (hT : 0 < T)
    (c : ℕ → ℝ) (hc0 : c 0 = 0) (hcM : c M = T)
    (hc_mono : ∀ k < M, c k < c (k + 1))
    (f f' : ℝ → ℂ) (hf_per : ∀ t, f (t + T) = f t) (hf'_per : ∀ t, f' (t + T) = f' t)
    (g g' : Fin M → ℝ → ℂ)
    (hg_deriv : ∀ k : Fin M, ∀ t, HasDerivAt (g k) (g' k t) t)
    (hf_eq : ∀ k : Fin M, ∀ t ∈ Set.Icc (c k.1) (c (k.1 + 1)), f t = g k t)
    (hf'_eq : ∀ k : Fin M, ∀ t ∈ Set.Icc (c k.1) (c (k.1 + 1)), f' t = g' k t) :
    ∀ t : ℝ, HasDerivAt f (f' t) t := by
  have hf_zper : ∀ (n : ℤ) (t : ℝ), f (t + n * T) = f t := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (t + ((n : ℤ) : ℝ) * T) + T := by push_cast; ring
      rw [h1, hf_per, ih]
    | pred n ih =>
      intro t
      have h1 : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + T = t + ((-(n : ℤ) : ℤ) : ℝ) * T := by
        push_cast; ring
      rw [← hf_per (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T), h1, ih]
  have hf'_zper : ∀ (n : ℤ) (t : ℝ), f' (t + n * T) = f' t := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (t + ((n : ℤ) : ℝ) * T) + T := by push_cast; ring
      rw [h1, hf'_per, ih]
    | pred n ih =>
      intro t
      have h1 : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + T = t + ((-(n : ℤ) : ℤ) : ℝ) * T := by
        push_cast; ring
      rw [← hf'_per (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T), h1, ih]
  -- Reduce to s ∈ [0, T)
  suffices hbase : ∀ s ∈ Set.Ico 0 T, HasDerivAt f (f' s) s by
    intro t
    let q : ℤ := ⌊t / T⌋
    let s : ℝ := t - q * T
    have hs : s ∈ Set.Ico 0 T := by
      have h1 : (q : ℝ) ≤ t / T := Int.floor_le (t / T)
      have h2 : t / T < (q : ℝ) + 1 := Int.lt_floor_add_one (t / T)
      have h1' : (q : ℝ) * T ≤ t := (le_div_iff₀ hT).mp h1
      have h2' : t < ((q : ℝ) + 1) * T := (div_lt_iff₀ hT).mp h2
      exact ⟨by linarith, by linarith⟩
    have hd : HasDerivAt f (f' s) (t - (q : ℝ) * T) := hbase s hs
    have hcomp : HasDerivAt (fun x : ℝ => f (x - q * T)) (f' s) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - (q : ℝ) * T) 1 t := (hasDerivAt_id' t).sub_const _
      simpa [Function.comp_def] using hd.scomp t hsub
    have hfun : (fun x : ℝ => f (x - (q : ℝ) * T)) = f := by
      ext x
      have := hf_zper (-q) x
      simpa [sub_eq_add_neg] using this
    have hval : f' s = f' t := by
      have := hf'_zper (-q) t
      simpa [s, sub_eq_add_neg] using this
    rw [hfun, hval] at hcomp
    exact hcomp
  -- Prove HasDerivAt for s ∈ [0, T)
  intro s hs
  have hpart : ∃ k : Fin M, c k.1 ≤ s ∧ s < c (k.1 + 1) := by
    have hex : ∃ m ≤ M, s < c m := ⟨M, le_rfl, hcM.symm ▸ hs.2⟩
    let m := Nat.find hex
    have hm : m ≤ M ∧ s < c m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      rw [hm0, hc0] at hm
      linarith [hs.1]
    have hprev : ¬(m - 1 ≤ M ∧ s < c (m - 1)) := Nat.find_min hex (by omega)
    have hge : c (m - 1) ≤ s := by
      by_contra hlt; push Not at hlt
      exact hprev ⟨by omega, hlt⟩
    refine ⟨⟨m - 1, by omega⟩, hge, ?_⟩
    simpa [show m - 1 + 1 = m by omega] using hm.2
  obtain ⟨k, hck_le, hck_lt⟩ := hpart
  rcases lt_or_eq_of_le hck_le with hlt | heq
  · -- Strictly inside (c k, c (k + 1))
    have hmem : Set.Ioo (c k.1) (c (k.1 + 1)) ∈ nhds s := Ioo_mem_nhds hlt hck_lt
    have hev : f =ᶠ[nhds s] g k :=
      Filter.mem_of_superset hmem fun x hx => hf_eq k x ⟨hx.1.le, hx.2.le⟩
    rw [hf'_eq k s ⟨hlt.le, hck_lt.le⟩]
    exact (hg_deriv k s).congr_of_eventuallyEq hev
  · -- At breakpoint s = c k: combine right derivative from piece k and left derivative from prev piece
    have hright : HasDerivWithinAt f (f' s) (Set.Ici s) s := by
      have hmem : Set.Ico s (c (k.1 + 1)) ∈ nhdsWithin s (Set.Ici s) :=
        Ico_mem_nhdsGE hck_lt
      have hev : f =ᶠ[nhdsWithin s (Set.Ici s)] g k :=
        Filter.mem_of_superset hmem fun x hx => hf_eq k x ⟨heq ▸ hx.1, hx.2.le⟩
      rw [hf'_eq k s ⟨heq.le, hck_lt.le⟩]
      exact (hg_deriv k s).hasDerivWithinAt.congr_of_eventuallyEq hev
        (hf_eq k s ⟨heq.le, hck_lt.le⟩)
    have hleft : HasDerivWithinAt f (f' s) (Set.Iic s) s := by
      by_cases hk0 : k.1 = 0
      · -- s = c 0 = 0: left piece is last piece (M - 1) shifted by -T
        have hs0 : s = 0 := by rw [← heq, hk0, hc0]
        let klast : Fin M := ⟨M - 1, by omega⟩
        have hklast_end : c (klast.1 + 1) = T := by
          have : klast.1 + 1 = M := by dsimp [klast]; omega
          rw [this, hcM]
        have hclast_lt : c klast.1 < T := hklast_end ▸ hc_mono klast.1 klast.2
        have hmem : Set.Ioc (c klast.1 - T) s ∈ nhdsWithin s (Set.Iic s) :=
          Ioc_mem_nhdsLE (by linarith)
        have hev : f =ᶠ[nhdsWithin s (Set.Iic s)] (fun x => g klast (x + T)) :=
          Filter.mem_of_superset hmem fun x hx => by
            show f x = g klast (x + T)
            rw [← hf_per x]
            exact hf_eq klast (x + T) ⟨by linarith [hx.1], by rw [hklast_end]; linarith [hx.2]⟩
        have hd_last : HasDerivAt (fun x : ℝ => g klast (x + T)) (g' klast (s + T)) s := by
          simpa [Function.comp_def] using (hg_deriv klast (s + T)).scomp s ((hasDerivAt_id' s).add_const T)
        have hf'_val : f' s = g' klast (s + T) := by
          rw [← hf'_per s]
          exact hf'_eq klast (s + T) ⟨by linarith, by rw [hklast_end, hs0, zero_add]⟩
        have hf_val : f s = g klast (s + T) := by
          rw [← hf_per s]
          exact hf_eq klast (s + T) ⟨by linarith, by rw [hklast_end, hs0, zero_add]⟩
        rw [hf'_val]
        exact hd_last.hasDerivWithinAt.congr_of_eventuallyEq hev hf_val
      · -- s = c k with k > 0: left piece is k - 1
        let kprev : Fin M := ⟨k.1 - 1, by omega⟩
        have hkprev_end : c (kprev.1 + 1) = s := by
          have : kprev.1 + 1 = k.1 := by dsimp [kprev]; omega
          rw [this, heq]
        have hprev_lt : c kprev.1 < s := hkprev_end ▸ hc_mono kprev.1 kprev.2
        have hmem : Set.Ioc (c kprev.1) s ∈ nhdsWithin s (Set.Iic s) :=
          Ioc_mem_nhdsLE hprev_lt
        have hev : f =ᶠ[nhdsWithin s (Set.Iic s)] g kprev :=
          Filter.mem_of_superset hmem fun x hx =>
            hf_eq kprev x ⟨hx.1.le, hkprev_end.symm ▸ hx.2⟩
        have hf'_val : f' s = g' kprev s :=
          hf'_eq kprev s ⟨hprev_lt.le, hkprev_end.symm ▸ le_rfl⟩
        have hf_val : f s = g kprev s :=
          hf_eq kprev s ⟨hprev_lt.le, hkprev_end.symm ▸ le_rfl⟩
        rw [hf'_val]
        exact (hg_deriv kprev s).hasDerivWithinAt.congr_of_eventuallyEq hev hf_val
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion

/-- Helper: a quasi-periodic function `Θ (t + T) = Θ t + S` that agrees on each piece
`[c k, c (k+1)]` with a continuous function `h k` is continuous on all of `ℝ`. -/
lemma continuous_of_quasiperiodic_piecewise {M : ℕ} (hM : 0 < M)
    {T S : ℝ} (hT : 0 < T)
    (c : ℕ → ℝ) (hc0 : c 0 = 0) (hcM : c M = T)
    (hc_mono : ∀ k < M, c k < c (k + 1))
    (Θ : ℝ → ℝ) (hΘ_per : ∀ t, Θ (t + T) = Θ t + S)
    (h : Fin M → ℝ → ℝ)
    (hh_cont : ∀ k : Fin M, ContinuousOn (h k) (Set.Icc (c k.1) (c (k.1 + 1))))
    (hΘ_eq : ∀ k : Fin M, ∀ t ∈ Set.Icc (c k.1) (c (k.1 + 1)), Θ t = h k t) :
    Continuous Θ := by
  have hΘ_zper : ∀ (n : ℤ) (t : ℝ), Θ (t + n * T) = Θ t + n * S := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (t + ((n : ℤ) : ℝ) * T) + T := by push_cast; ring
      rw [h1, hΘ_per, ih]; push_cast; ring
    | pred n ih =>
      intro t
      have h1 : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + T = t + ((-(n : ℤ) : ℤ) : ℝ) * T := by
        push_cast; ring
      have h2 := hΘ_per (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T)
      rw [h1, ih] at h2
      push_cast at h2 ⊢; linarith
  rw [continuous_iff_continuousAt]
  suffices hbase : ∀ s ∈ Set.Ico 0 T, ContinuousAt Θ s by
    intro t
    let q : ℤ := ⌊t / T⌋
    let s : ℝ := t - q * T
    have hs : s ∈ Set.Ico 0 T := by
      have h1 : (q : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
      have h2 : t < ((q : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
      exact ⟨by linarith, by linarith⟩
    have hc : ContinuousAt (fun x : ℝ => Θ (x - (q : ℝ) * T)) t :=
      (hbase s hs).comp (f := fun x : ℝ => x - (q : ℝ) * T)
        (by fun_prop : ContinuousAt (fun x : ℝ => x - (q : ℝ) * T) t)
    have hc' : ContinuousAt (fun x : ℝ => Θ (x - (q : ℝ) * T) + (q : ℝ) * S) t :=
      hc.add continuousAt_const
    have hfun : (fun x : ℝ => Θ (x - (q : ℝ) * T) + (q : ℝ) * S) = Θ := by
      ext x
      have hq := hΘ_zper (-q) x
      push_cast at hq
      have hx : x + -(q : ℝ) * T = x - (q : ℝ) * T := by ring
      rw [hx] at hq
      linarith
    rwa [hfun] at hc'
  intro s hs
  have hpart : ∃ k : Fin M, c k.1 ≤ s ∧ s < c (k.1 + 1) := by
    have hex : ∃ m ≤ M, s < c m := ⟨M, le_rfl, hcM.symm ▸ hs.2⟩
    let m := Nat.find hex
    have hm : m ≤ M ∧ s < c m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      rw [hm0, hc0] at hm; linarith [hs.1]
    have hprev : ¬(m - 1 ≤ M ∧ s < c (m - 1)) := Nat.find_min hex (by omega)
    have hge : c (m - 1) ≤ s := by
      by_contra hlt; push Not at hlt; exact hprev ⟨by omega, hlt⟩
    refine ⟨⟨m - 1, by omega⟩, hge, ?_⟩
    simpa [show m - 1 + 1 = m by omega] using hm.2
  obtain ⟨k, hck_le, hck_lt⟩ := hpart
  rcases lt_or_eq_of_le hck_le with hlt | heq
  · have hmem : Set.Ioo (c k.1) (c (k.1 + 1)) ∈ nhds s := Ioo_mem_nhds hlt hck_lt
    have hc_on := (hh_cont k s ⟨hlt.le, hck_lt.le⟩).continuousAt (Icc_mem_nhds hlt hck_lt)
    exact hc_on.congr (Filter.mem_of_superset hmem fun x hx => (hΘ_eq k x ⟨hx.1.le, hx.2.le⟩).symm)
  · have hright : ContinuousWithinAt Θ (Set.Ici s) s := by
      have hcw : ContinuousWithinAt (h k) (Set.Ico s (c (k.1 + 1))) s :=
        (hh_cont k s ⟨heq.le, hck_lt.le⟩).mono fun x hx => ⟨heq ▸ hx.1, hx.2.le⟩
      have hcw' : ContinuousWithinAt Θ (Set.Ico s (c (k.1 + 1))) s :=
        hcw.congr (fun x hx => hΘ_eq k x ⟨heq ▸ hx.1, hx.2.le⟩) (hΘ_eq k s ⟨heq.le, hck_lt.le⟩)
      have hnhds : nhdsWithin s (Set.Ici s) = nhdsWithin s (Set.Ico s (c (k.1 + 1))) := by
        rw [← nhdsWithin_inter_of_mem (Ico_mem_nhdsGE hck_lt)]
        congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
        exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, h1.1⟩⟩
      rwa [ContinuousWithinAt, hnhds]
    have hleft : ContinuousWithinAt Θ (Set.Iic s) s := by
      by_cases hk0 : k.1 = 0
      · have hs0 : s = 0 := by rw [← heq, hk0, hc0]
        let klast : Fin M := ⟨M - 1, by omega⟩
        have hklast_end : c (klast.1 + 1) = T := by
          have : klast.1 + 1 = M := by dsimp [klast]; omega
          rw [this, hcM]
        have hclast_lt : c klast.1 < T := hklast_end ▸ hc_mono klast.1 klast.2
        have hcw_base : ContinuousWithinAt (h klast) (Set.Icc (c klast.1) T) (s + T) := by
          simpa [hklast_end] using hh_cont klast (s + T) ⟨by linarith, by rw [hklast_end, hs0, zero_add]⟩
        have hcw_shift : ContinuousWithinAt (fun x : ℝ => h klast (x + T) - S)
            (Set.Ioc (c klast.1 - T) s) s := by
          have hadd : ContinuousWithinAt (fun x : ℝ => x + T) (Set.Ioc (c klast.1 - T) s) s :=
            (continuous_id.add continuous_const).continuousWithinAt
          have hmaps : Set.MapsTo (fun x : ℝ => x + T) (Set.Ioc (c klast.1 - T) s)
              (Set.Icc (c klast.1) T) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (ContinuousWithinAt.comp (f := fun x : ℝ => x + T) hcw_base hadd hmaps).sub
            continuousWithinAt_const
        have hcw' : ContinuousWithinAt Θ (Set.Ioc (c klast.1 - T) s) s :=
          hcw_shift.congr
            (fun x hx => by
              have := hΘ_eq klast (x + T) ⟨by linarith [hx.1], by rw [hklast_end]; linarith [hx.2]⟩
              linarith [hΘ_per x])
            (by
              have := hΘ_eq klast (s + T) ⟨by linarith, by rw [hklast_end, hs0, zero_add]⟩
              linarith [hΘ_per s])
        have hnhds : nhdsWithin s (Set.Iic s) = nhdsWithin s (Set.Ioc (c klast.1 - T) s) := by
          rw [← nhdsWithin_inter_of_mem (Ioc_mem_nhdsLE (show c klast.1 - T < s by linarith))]
          congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, h1.2⟩⟩
        rwa [ContinuousWithinAt, hnhds]
      · let kprev : Fin M := ⟨k.1 - 1, by omega⟩
        have hkprev_end : c (kprev.1 + 1) = s := by
          have : kprev.1 + 1 = k.1 := by dsimp [kprev]; omega
          rw [this, heq]
        have hprev_lt : c kprev.1 < s := hkprev_end ▸ hc_mono kprev.1 kprev.2
        have hcw : ContinuousWithinAt (h kprev) (Set.Ioc (c kprev.1) s) s :=
          (hh_cont kprev s ⟨hprev_lt.le, hkprev_end.symm ▸ le_rfl⟩).mono fun x hx =>
            ⟨hx.1.le, hkprev_end.symm ▸ hx.2⟩
        have hcw' : ContinuousWithinAt Θ (Set.Ioc (c kprev.1) s) s :=
          hcw.congr (fun x hx => hΘ_eq kprev x ⟨hx.1.le, hkprev_end.symm ▸ hx.2⟩)
            (hΘ_eq kprev s ⟨hprev_lt.le, hkprev_end.symm ▸ le_rfl⟩)
        have hnhds : nhdsWithin s (Set.Iic s) = nhdsWithin s (Set.Ioc (c kprev.1) s) := by
          rw [← nhdsWithin_inter_of_mem (Ioc_mem_nhdsLE hprev_lt)]
          congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, h1.2⟩⟩
        rwa [ContinuousWithinAt, hnhds]
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
    exact hunion


/-- Valid corner-rounding radius for a simple closed polygon. -/
structure RoundedPoly (P : SimplePolygon) where
  ε : ℝ
  hε_pos : 0 < ε
  hε_edge : ∀ i : Fin P.n, 4 * ε < P.edgeLen i
  hε_vsep : ∀ i j : Fin P.n, i ≠ j → 4 * ε < ‖P.verts i - P.verts j‖
  hε_vseg : ∀ i j : Fin P.n, i ≠ j → i ≠ P.nextIdx j →
    2 * ε < Metric.infDist (P.verts i) (segment ℝ (P.verts j) (P.verts (P.nextIdx j)))

lemma exists_roundedPoly (P : SimplePolygon) : Nonempty (RoundedPoly P) := by
  classical
  have hNpos : 0 < P.n := by have := P.hn; omega
  have hmin_edge : ∃ e₁ > 0, ∀ i : Fin P.n, e₁ < P.edgeLen i / 4 := by
    have hne : (Finset.univ : Finset (Fin P.n)).Nonempty := ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => P.edgeLen i / 4) hne
    refine ⟨P.edgeLen i₀ / 8, by linarith [P.edgeLen_pos i₀], fun i => ?_⟩
    have := hi₀ i (Finset.mem_univ i)
    linarith [P.edgeLen_pos i₀]
  have hmin_vsep : ∃ e₂ > 0, ∀ i j : Fin P.n, i ≠ j → e₂ < ‖P.verts i - P.verts j‖ / 4 := by
    let S := (Finset.univ : Finset (Fin P.n × Fin P.n)).filter fun p => p.1 ≠ p.2
    have hne : S.Nonempty := ⟨(⟨0, hNpos⟩, P.nextIdx ⟨0, hNpos⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (P.next_ne _).symm⟩⟩
    obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image S (fun p => ‖P.verts p.1 - P.verts p.2‖ / 4) hne
    have hpos : 0 < ‖P.verts p₀.1 - P.verts p₀.2‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (Finset.mem_filter.mp hp₀).2 (P.inj h))
    refine ⟨‖P.verts p₀.1 - P.verts p₀.2‖ / 8, by linarith, fun i j hij => ?_⟩
    have := hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    linarith
  have hnot_mem_noninc : ∀ i j : Fin P.n, i ≠ j → i ≠ P.nextIdx j →
      P.verts i ∉ segment ℝ (P.verts j) (P.verts (P.nextIdx j)) := by
    intro i j hij hin hmem
    rw [segment_eq_image'] at hmem
    obtain ⟨t, ⟨ht0, ht1⟩, heq⟩ := hmem
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simp at heq; exact hij (P.inj heq.symm)
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · simp at heq; exact hin (P.inj heq.symm)
      · apply P.no_vert_on_open j i
        refine ⟨1 - t, t, by linarith, ht0', by ring, ?_⟩
        rw [← heq]
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, SimplePolygon.nextIdx]
        ring
  have hmin_vseg : ∃ e₃ > 0, ∀ i j : Fin P.n, i ≠ j → i ≠ P.nextIdx j →
      e₃ < Metric.infDist (P.verts i) (segment ℝ (P.verts j) (P.verts (P.nextIdx j))) / 2 := by
    let S := (Finset.univ : Finset (Fin P.n × Fin P.n)).filter fun p =>
      p.1 ≠ p.2 ∧ p.1 ≠ P.nextIdx p.2
    by_cases hS : S.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image S
        (fun p => Metric.infDist (P.verts p.1) (segment ℝ (P.verts p.2) (P.verts (P.nextIdx p.2))) / 2) hS
      have hmem0 := (Finset.mem_filter.mp hp₀).2
      have hcompact_seg : IsCompact (segment ℝ (P.verts p₀.2) (P.verts (P.nextIdx p₀.2))) := by
        rw [segment_eq_image']
        exact isCompact_Icc.image (by fun_prop)
      have hclosed : IsClosed (segment ℝ (P.verts p₀.2) (P.verts (P.nextIdx p₀.2))) :=
        hcompact_seg.isClosed
      have hne_seg : (segment ℝ (P.verts p₀.2) (P.verts (P.nextIdx p₀.2))).Nonempty :=
        ⟨P.verts p₀.2, left_mem_segment _ _ _⟩
      have hpos : 0 < Metric.infDist (P.verts p₀.1) (segment ℝ (P.verts p₀.2) (P.verts (P.nextIdx p₀.2))) :=
        (hclosed.notMem_iff_infDist_pos hne_seg).mp (hnot_mem_noninc p₀.1 p₀.2 hmem0.1 hmem0.2)
      refine ⟨Metric.infDist (P.verts p₀.1) (segment ℝ (P.verts p₀.2) (P.verts (P.nextIdx p₀.2))) / 4,
        by linarith, fun i j hij hin => ?_⟩
      have := hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hin⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun i j hij hin => ?_⟩
      exfalso; exact hS ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hin⟩⟩
  obtain ⟨e₁, he₁, hlt₁⟩ := hmin_edge
  obtain ⟨e₂, he₂, hlt₂⟩ := hmin_vsep
  obtain ⟨e₃, he₃, hlt₃⟩ := hmin_vseg
  refine ⟨⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃), fun i => ?_, fun i j hij => ?_,
    fun i j hij hin => ?_⟩⟩
  · have := hlt₁ i; have : min e₁ (min e₂ e₃) ≤ e₁ := min_le_left _ _; linarith
  · have := hlt₂ i j hij
    have : min e₁ (min e₂ e₃) ≤ e₂ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  · have := hlt₃ i j hij hin
    have : min e₁ (min e₂ e₃) ≤ e₃ := (min_le_right _ _).trans (min_le_right _ _)
    linarith

namespace RoundedPoly



noncomputable def aPt {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) : ℂ := P.verts i - (R.ε : ℂ) * P.dir (P.prevIdx i)

noncomputable def bPt {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) : ℂ := P.verts i + (R.ε : ℂ) * P.dir i

noncomputable def Tseg {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) : ℝ := (P.edgeLen i - 2 * R.ε) / (2 * R.ε)

lemma Tseg_pos {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) : 0 < R.Tseg i :=
  div_pos (by linarith [R.hε_edge i, R.hε_pos]) (by linarith [R.hε_pos])

noncomputable def pieceDur {P : SimplePolygon} (R : RoundedPoly P) (k : ℕ) : ℝ :=
  if hk : k < (2 * P.n) then
    if k % 2 = 0 then 1 else R.Tseg ⟨k / 2, by omega⟩
  else 0

lemma pieceDur_pos {P : SimplePolygon} (R : RoundedPoly P) {k : ℕ} (hk : k < (2 * P.n)) : 0 < R.pieceDur k := by
  dsimp only [pieceDur]
  rw [dite_eq_left hk]
  split_ifs
  · exact zero_lt_one
  · exact R.Tseg_pos _

noncomputable def brk {P : SimplePolygon} (R : RoundedPoly P) (m : ℕ) : ℝ := ∑ k ∈ Finset.range m, R.pieceDur k

lemma brk_zero {P : SimplePolygon} (R : RoundedPoly P) : R.brk 0 = 0 := by simp [brk]

lemma brk_succ {P : SimplePolygon} (R : RoundedPoly P) (k : ℕ) : R.brk (k + 1) = R.brk k + R.pieceDur k := by
  simp [brk, Finset.sum_range_succ]

lemma brk_lt_succ {P : SimplePolygon} (R : RoundedPoly P) {k : ℕ} (hk : k < (2 * P.n)) : R.brk k < R.brk (k + 1) := by
  rw [R.brk_succ]; linarith [R.pieceDur_pos hk]

lemma brk_strictMono {P : SimplePolygon} (R : RoundedPoly P) {a b : ℕ} (hab : a < b) (hbM : b ≤ (2 * P.n)) : R.brk a < R.brk b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · exact R.brk_lt_succ (by omega)
    · exact (ih hlt (by omega)).trans (R.brk_lt_succ (by omega))

lemma brk_mono {P : SimplePolygon} (R : RoundedPoly P) {a b : ℕ} (hab : a ≤ b) (hbM : b ≤ (2 * P.n)) : R.brk a ≤ R.brk b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (R.brk_strictMono hlt hbM).le

noncomputable def Ttot {P : SimplePolygon} (R : RoundedPoly P) : ℝ := R.brk (2 * P.n)

lemma Ttot_pos {P : SimplePolygon} (R : RoundedPoly P) : 0 < R.Ttot := by
  rw [Ttot, ← R.brk_zero]; exact R.brk_strictMono (by have := P.hn; omega : 0 < 2 * P.n) le_rfl

noncomputable def bezier {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) (u : ℝ) : ℂ :=
  (((1 - u) ^ 2 : ℝ) : ℂ) * R.aPt i + ((2 * u * (1 - u) : ℝ) : ℂ) * P.verts i +
    ((u ^ 2 : ℝ) : ℂ) * R.bPt i

noncomputable def bezier' {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) (u : ℝ) : ℂ :=
  ((2 * R.ε : ℝ) : ℂ) * (((1 - u : ℝ) : ℂ) * P.dir (P.prevIdx i) + (u : ℂ) * P.dir i)

lemma bezier_hasDerivAt {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) (u : ℝ) :
    HasDerivAt (R.bezier i) (R.bezier' i u) u := by
  have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
  have h1 : HasDerivAt (fun x : ℝ => (((1 - x) ^ 2 : ℝ) : ℂ)) (((-2 * (1 - u) : ℝ) : ℂ)) u := by
    have hr : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 * (1 - u)) u := by
      convert hlin.pow 2 using 1; ring
    exact hr.ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => ((2 * x * (1 - x) : ℝ) : ℂ)) (((2 - 4 * u : ℝ) : ℂ)) u := by
    have hr : HasDerivAt (fun x : ℝ => 2 * x * (1 - x)) (2 - 4 * u) u := by
      have hA : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
        simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
      convert hA.mul hlin using 1; ring
    exact hr.ofReal_comp
  have h3 : HasDerivAt (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) (((2 * u : ℝ) : ℂ)) u := by
    have hr : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      convert (hasDerivAt_id' u).pow 2 using 1; ring
    exact hr.ofReal_comp
  have hsum := ((h1.mul_const (R.aPt i)).add (h2.mul_const (P.verts i))).add (h3.mul_const (R.bPt i))
  have hfun : R.bezier i =
      (((fun y : ℝ => (((1 - y) ^ 2 : ℝ) : ℂ) * R.aPt i) +
        fun y : ℝ => ((2 * y * (1 - y) : ℝ) : ℂ) * P.verts i) +
        fun y : ℝ => ((y ^ 2 : ℝ) : ℂ) * R.bPt i) := by
    ext y; rfl
  have hder : R.bezier' i u =
      (((-2 * (1 - u) : ℝ) : ℂ) * R.aPt i + ((2 - 4 * u : ℝ) : ℂ) * P.verts i +
        ((2 * u : ℝ) : ℂ) * R.bPt i) := by
    dsimp only [bezier', aPt, bPt]; push_cast; ring
  rw [hfun, hder]
  exact hsum

lemma bezier'_factor {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) (u : ℝ) :
    R.bezier' i u = ((2 * R.ε : ℝ) : ℂ) * P.dir (P.prevIdx i) *
      (((1 - u : ℝ) : ℂ) + (u : ℂ) * (P.dir i / P.dir (P.prevIdx i))) := by
  have hne := P.dir_ne_zero (P.prevIdx i)
  dsimp only [bezier']
  field_simp

lemma bezier_sub_vert {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) (u : ℝ) :
    R.bezier i u - P.verts i =
      -((((1 - u) ^ 2 * R.ε : ℝ) : ℂ) * P.dir (P.prevIdx i)) +
        (((u ^ 2 * R.ε : ℝ) : ℂ) * P.dir i) := by
  dsimp only [bezier, aPt, bPt]; push_cast; ring

lemma bezier_dist_le {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) {u : ℝ}
    (_hu0 : 0 ≤ u) (_hu1 : u ≤ 1) :
    ‖R.bezier i u - P.verts i‖ ≤ ((1 - u) ^ 2 + u ^ 2) * R.ε := by
  rw [R.bezier_sub_vert]
  have hε := R.hε_pos.le
  calc ‖-((((1 - u) ^ 2 * R.ε : ℝ) : ℂ) * P.dir (P.prevIdx i)) +
          (((u ^ 2 * R.ε : ℝ) : ℂ) * P.dir i)‖
      ≤ ‖-((((1 - u) ^ 2 * R.ε : ℝ) : ℂ) * P.dir (P.prevIdx i))‖ +
          ‖(((u ^ 2 * R.ε : ℝ) : ℂ) * P.dir i)‖ := norm_add_le _ _
    _ = (1 - u) ^ 2 * R.ε + u ^ 2 * R.ε := by
          rw [norm_neg, norm_mul, norm_mul, P.norm_dir, P.norm_dir, mul_one, mul_one,
            Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    _ = ((1 - u) ^ 2 + u ^ 2) * R.ε := by ring

lemma bezier_inj {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) : Set.InjOn (R.bezier i) (Set.Ico 0 1) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hdiff : R.bezier i u₁ - R.bezier i u₂ = 0 := sub_eq_zero.mpr heq
  have hne := P.dir_ne_zero (P.prevIdx i)
  have hfac : R.bezier i u₁ - R.bezier i u₂ =
      (((u₁ - u₂) * (2 * R.ε) : ℝ) : ℂ) * P.dir (P.prevIdx i) *
        (((1 - (u₁ + u₂) / 2 : ℝ) : ℂ) +
          (((u₁ + u₂) / 2 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i))) := by
    have hsub : R.bezier i u₁ - R.bezier i u₂ =
        (R.bezier i u₁ - P.verts i) - (R.bezier i u₂ - P.verts i) := by ring
    rw [hsub, R.bezier_sub_vert, R.bezier_sub_vert]
    push_cast; field_simp; ring
  rw [hfac] at hdiff
  have hnorm : ‖P.dir i / P.dir (P.prevIdx i)‖ = 1 := by
    rw [norm_div, P.norm_dir, P.norm_dir, div_one]
  have hslit := convex_one_unit_mem_slitPlane hnorm (P.turnAngle_ratio_ne_neg_one i)
    (u := (u₁ + u₂) / 2) (by linarith [hu₁.1, hu₂.1]) (by linarith [hu₁.2, hu₂.2])
  have hne3 : (((1 - (u₁ + u₂) / 2 : ℝ) : ℂ) +
      (((u₁ + u₂) / 2 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i))) ≠ 0 := by
    intro hz; rw [hz, Complex.mem_slitPlane_iff] at hslit; simp at hslit
  rcases mul_eq_zero.mp hdiff with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have hreal : (u₁ - u₂) * (2 * R.ε) = 0 := Complex.ofReal_eq_zero.mp h1
      have : u₁ - u₂ = 0 := (mul_eq_zero.mp hreal).resolve_right (by linarith [R.hε_pos])
      linarith
    · exact (hne h2).elim
  · exact (hne3 h3).elim

lemma straight_mem_open {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < R.Tseg i) :
    R.bPt i + ((2 * R.ε * v : ℝ) : ℂ) * P.dir i ∈
      openSegment ℝ (P.verts i) (P.verts (P.nextIdx i)) := by
  let s := R.ε + 2 * R.ε * v
  have hε := R.hε_pos
  have hs_pos : 0 < s := by dsimp [s]; nlinarith
  have hv' : 2 * R.ε * v < P.edgeLen i - 2 * R.ε := by
    have := (lt_div_iff₀ (show 0 < 2 * R.ε by linarith)).mp hv1
    linarith
  have hs_lt : s < P.edgeLen i := by dsimp [s]; linarith
  have hLpos := P.edgeLen_pos i
  let α := s / P.edgeLen i
  refine ⟨1 - α, α, sub_pos.mpr ((div_lt_one hLpos).mpr hs_lt), div_pos hs_pos hLpos, by ring, ?_⟩
  have hLne : (P.edgeLen i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLpos.ne'
  have hcomb : (1 - α : ℝ) • P.verts i + α • P.verts (P.nextIdx i) =
      P.verts i + (α : ℂ) * (P.verts (P.nextIdx i) - P.verts i) := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hcomb, P.edge_eq_len_mul_dir i]
  dsimp only [α, s, bPt]
  rw [Complex.ofReal_div]
  rw [show ((R.ε + 2 * R.ε * v : ℝ) : ℂ) / (P.edgeLen i : ℂ) * ((P.edgeLen i : ℂ) * P.dir i) =
      ((R.ε + 2 * R.ε * v : ℝ) : ℂ) * P.dir i by field_simp]
  push_cast; ring

lemma corner_ne_straight {P : SimplePolygon} (R : RoundedPoly P) (i j : Fin P.n) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v < R.Tseg j) :
    R.bezier i u ≠ R.bPt j + ((2 * R.ε * v : ℝ) : ℂ) * P.dir j := by
  intro hcs
  have hε := R.hε_pos
  by_cases hij : i = j
  · subst hij
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · have hleft : R.bezier i 0 - P.verts i = -((R.ε : ℂ) * P.dir (P.prevIdx i)) := by
        rw [R.bezier_sub_vert]; simp
      have hright : R.bPt i + ((2 * R.ε * v : ℝ) : ℂ) * P.dir i - P.verts i =
          ((R.ε + 2 * R.ε * v : ℝ) : ℂ) * P.dir i := by dsimp [bPt]; push_cast; ring
      have hsub : -((R.ε : ℂ) * P.dir (P.prevIdx i)) = ((R.ε + 2 * R.ε * v : ℝ) : ℂ) * P.dir i := by
        rw [← hleft, ← hright, hcs]
      have hnorm := congr_arg norm hsub
      rw [norm_neg, norm_mul, norm_mul, P.norm_dir, P.norm_dir, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hε.le,
        Real.norm_of_nonneg (by nlinarith)] at hnorm
      have hv0' : v = 0 := by nlinarith
      rw [hv0'] at hsub
      have hεne : (R.ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      have hdir : P.dir i = -P.dir (P.prevIdx i) :=
        mul_left_cancel₀ hεne (by simpa using hsub.symm)
      exact P.dir_ne_neg_prev i hdir
    · have hlt : ‖R.bezier i u - P.verts i‖ < R.ε := by
        have h1 := R.bezier_dist_le i hu0 hu1.le
        have h2 : (1 - u) ^ 2 + u ^ 2 < 1 := by nlinarith
        nlinarith
      have hge : R.ε ≤ ‖R.bPt i + ((2 * R.ε * v : ℝ) : ℂ) * P.dir i - P.verts i‖ := by
        have h : R.bPt i + ((2 * R.ε * v : ℝ) : ℂ) * P.dir i - P.verts i =
            ((R.ε + 2 * R.ε * v : ℝ) : ℂ) * P.dir i := by dsimp [bPt]; push_cast; ring
        rw [h, norm_mul, P.norm_dir, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by nlinarith)]
        nlinarith
      rw [hcs] at hlt; linarith
  · by_cases hin : i = P.nextIdx j
    · subst hin
      have hle : ‖R.bezier (P.nextIdx j) u - P.verts (P.nextIdx j)‖ ≤ R.ε := by
        have h1 := R.bezier_dist_le (P.nextIdx j) hu0 hu1.le
        have h2 : (1 - u) ^ 2 + u ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hgt : R.ε < ‖R.bPt j + ((2 * R.ε * v : ℝ) : ℂ) * P.dir j - P.verts (P.nextIdx j)‖ := by
        have hrem : 2 * R.ε * v < P.edgeLen j - 2 * R.ε := by
          have := (lt_div_iff₀ (show 0 < 2 * R.ε by linarith)).mp hv1; linarith
        have h : R.bPt j + ((2 * R.ε * v : ℝ) : ℂ) * P.dir j - P.verts (P.nextIdx j) =
            -((P.edgeLen j - R.ε - 2 * R.ε * v : ℝ) : ℂ) * P.dir j := by
          dsimp [bPt]; have hedge := P.edge_eq_len_mul_dir j; push_cast; linear_combination -hedge
        rw [h, norm_mul, norm_neg, P.norm_dir, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      rw [hcs] at hle; linarith
    · have hmem : R.bPt j + ((2 * R.ε * v : ℝ) : ℂ) * P.dir j ∈
          segment ℝ (P.verts j) (P.verts (P.nextIdx j)) :=
        openSegment_subset_segment _ _ _ (R.straight_mem_open j hv0 hv1)
      have hdist_gt : 2 * R.ε < dist (P.verts i) (R.bPt j + ((2 * R.ε * v : ℝ) : ℂ) * P.dir j) :=
        lt_of_lt_of_le (R.hε_vseg i j hij hin) (Metric.infDist_le_dist_of_mem hmem)
      have hdist_le : dist (P.verts i) (R.bezier i u) ≤ R.ε := by
        rw [dist_comm, dist_eq_norm]
        have h1 := R.bezier_dist_le i hu0 hu1.le
        have h2 : (1 - u) ^ 2 + u ^ 2 ≤ 1 := by nlinarith
        nlinarith
      rw [hcs] at hdist_le; linarith

noncomputable def gPiece {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) (t : ℝ) : ℂ :=
  let i : Fin P.n := ⟨k.1 / 2, by have := k.2; omega⟩
  if k.1 % 2 = 0 then R.bezier i (t - R.brk k.1)
  else R.bPt i + ((2 * R.ε * (t - R.brk k.1) : ℝ) : ℂ) * P.dir i

noncomputable def gPiece' {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) (t : ℝ) : ℂ :=
  let i : Fin P.n := ⟨k.1 / 2, by have := k.2; omega⟩
  if k.1 % 2 = 0 then R.bezier' i (t - R.brk k.1)
  else ((2 * R.ε : ℝ) : ℂ) * P.dir i

lemma gPiece_hasDerivAt {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) (t : ℝ) :
    HasDerivAt (R.gPiece k) (R.gPiece' k t) t := by
  show HasDerivAt (fun x => R.gPiece k x) (R.gPiece' k t) t
  dsimp only [gPiece, gPiece']
  split_ifs
  · simpa [Function.comp_def] using (R.bezier_hasDerivAt _ (t - R.brk k.1)).scomp t
      ((hasDerivAt_id' t).sub_const (R.brk k.1))
  · have hr : HasDerivAt (fun x : ℝ => 2 * R.ε * (x - R.brk k.1)) (2 * R.ε) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - R.brk k.1) 1 t :=
        (hasDerivAt_id' t).sub_const (R.brk k.1)
      simpa using hsub.const_mul (2 * R.ε)
    let i : Fin P.n := ⟨k.1 / 2, by have := k.2; omega⟩
    simpa [Function.comp_def] using (hr.ofReal_comp.mul_const (P.dir i)).const_add (R.bPt i)

lemma gPiece_end {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) :
    let kNext : Fin (2 * P.n) := ⟨(k.1 + 1) % (2 * P.n), Nat.mod_lt _ (by have := P.hn; omega : 0 < 2 * P.n)⟩
    R.gPiece k (R.brk (k.1 + 1)) = R.gPiece kNext (R.brk kNext.1) ∧
    R.gPiece' k (R.brk (k.1 + 1)) = R.gPiece' kNext (R.brk kNext.1) := by
  have hck_dur : R.brk (k.1 + 1) - R.brk k.1 = R.pieceDur k.1 := by rw [R.brk_succ]; ring
  let kNext : Fin (2 * P.n) := ⟨(k.1 + 1) % (2 * P.n), Nat.mod_lt _ (by have := P.hn; omega : 0 < 2 * P.n)⟩
  by_cases heven : k.1 % 2 = 0
  · have hlt : k.1 + 1 < (2 * P.n) := by have := k.2; omega
    have hdur : R.brk (k.1 + 1) - R.brk k.1 = 1 := by
      rw [hck_dur]; simp [pieceDur, k.2, heven]
    have hmod : (k.1 + 1) % (2 * P.n) = k.1 + 1 := Nat.mod_eq_of_lt hlt
    have hodd : ((k.1 + 1) % (2 * P.n)) % 2 ≠ 0 := by rw [hmod]; omega
    have hdiv : ((k.1 + 1) % (2 * P.n)) / 2 = k.1 / 2 := by rw [hmod]; omega
    have hi_eq : (⟨((k.1 + 1) % (2 * P.n)) / 2, by have := kNext.2; omega⟩ : Fin P.n) =
        ⟨k.1 / 2, by have := k.2; omega⟩ := Fin.ext hdiv
    simp only [gPiece, gPiece', heven, hodd, ↓reduceIte, hdur, sub_self, hi_eq]
    constructor
    · simp [bezier]
    · simp [bezier']
  · let i : Fin P.n := ⟨k.1 / 2, by have := k.2; omega⟩
    have hdur : R.brk (k.1 + 1) - R.brk k.1 = R.Tseg i := by
      rw [hck_dur]; simp [pieceDur, k.2, heven, i]
    have heven_next : ((k.1 + 1) % (2 * P.n)) % 2 = 0 := by
      have hk2 := k.2
      by_cases hlt : k.1 + 1 < 2 * P.n
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have h1 : k.1 + 1 = 2 * P.n := by omega
        rw [h1, Nat.mod_self]
    have hi_next : (⟨((k.1 + 1) % (2 * P.n)) / 2, by
        have := Nat.mod_lt (k.1 + 1) (by have := P.hn; omega : 0 < 2 * P.n); omega⟩ : Fin P.n) =
        P.nextIdx i := by
      ext
      dsimp only [SimplePolygon.nextIdx, i]; have hk2 := k.2
      by_cases hlt : k.1 + 1 < 2 * P.n
      · rw [Nat.mod_eq_of_lt hlt]
        have h1 : k.1 / 2 + 1 < P.n := by omega
        rw [Nat.mod_eq_of_lt h1]; omega
      · have h1 : k.1 + 1 = 2 * P.n := by omega
        have h2 : k.1 / 2 + 1 = P.n := by omega
        rw [h1, Nat.mod_self, h2, Nat.mod_self]
    simp only [gPiece, gPiece', heven, heven_next, ↓reduceIte, hdur, sub_self, hi_next]
    constructor
    · simp only [bezier, sub_zero, one_pow, mul_zero, zero_mul, zero_pow two_ne_zero,
        Complex.ofReal_one, Complex.ofReal_zero, one_mul, add_zero]
      dsimp only [aPt, bPt, Tseg]
      rw [P.prev_next]
      have h2ε : 2 * R.ε ≠ 0 := by linarith [R.hε_pos]
      have hmul : 2 * R.ε * ((P.edgeLen i - 2 * R.ε) / (2 * R.ε)) = P.edgeLen i - 2 * R.ε :=
        mul_div_cancel₀ _ h2ε
      rw [hmul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hedge := P.edge_eq_len_mul_dir i
      linear_combination -hedge
    · simp only [bezier', sub_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul,
        add_zero, P.prev_next]
      rfl

noncomputable def wrap {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : ℝ := t - (⌊t / R.Ttot⌋ : ℤ) * R.Ttot

lemma wrap_mem {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.wrap t ∈ Set.Ico 0 R.Ttot := by
  have hT := R.Ttot_pos
  have h1 : (⌊t / R.Ttot⌋ : ℝ) * R.Ttot ≤ t := (le_div_iff₀ hT).mp (Int.floor_le _)
  have h2 : t < ((⌊t / R.Ttot⌋ : ℝ) + 1) * R.Ttot := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
  exact ⟨by dsimp [wrap]; linarith, by dsimp [wrap]; linarith⟩

lemma wrap_per {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.wrap (t + R.Ttot) = R.wrap t := by
  dsimp only [wrap]
  rw [add_div, div_self R.Ttot_pos.ne', Int.floor_add_one]
  push_cast; ring

lemma wrap_self {P : SimplePolygon} (R : RoundedPoly P) {s : ℝ} (hs : s ∈ Set.Ico 0 R.Ttot) : R.wrap s = s := by
  have hfl : ⌊s / R.Ttot⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg hs.1 R.Ttot_pos.le, (div_lt_one R.Ttot_pos).mpr hs.2⟩
  simp [wrap, hfl]

lemma find_piece {P : SimplePolygon} (R : RoundedPoly P) {s : ℝ} (hs : s ∈ Set.Ico 0 R.Ttot) :
    ∃ k : Fin (2 * P.n), R.brk k.1 ≤ s ∧ s < R.brk (k.1 + 1) := by
  have hex : ∃ m ≤ (2 * P.n), s < R.brk m := ⟨(2 * P.n), le_rfl, hs.2⟩
  let m := Nat.find hex
  have hm : m ≤ (2 * P.n) ∧ s < R.brk m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    rw [hm0, R.brk_zero] at hm; linarith [hs.1]
  have hprev : ¬(m - 1 ≤ (2 * P.n) ∧ s < R.brk (m - 1)) := Nat.find_min hex (by omega)
  have hge : R.brk (m - 1) ≤ s := by
    by_contra hlt; push Not at hlt; exact hprev ⟨by omega, hlt⟩
  refine ⟨⟨m - 1, by omega⟩, hge, ?_⟩
  simpa [show m - 1 + 1 = m by omega] using hm.2

lemma piece_uniq {P : SimplePolygon} (R : RoundedPoly P) {k₁ k₂ : Fin (2 * P.n)} {s : ℝ}
    (h1l : R.brk k₁.1 ≤ s) (h1r : s < R.brk (k₁.1 + 1))
    (h2l : R.brk k₂.1 ≤ s) (h2r : s < R.brk (k₂.1 + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := R.brk_mono (show k₁.1 + 1 ≤ k₂.1 by omega) k₂.2.le; linarith
  · have := R.brk_mono (show k₂.1 + 1 ≤ k₁.1 by omega) k₁.2.le; linarith

noncomputable def idxOf {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : Fin (2 * P.n) :=
  Classical.choose (R.find_piece (R.wrap_mem t))

lemma idxOf_spec {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) :
    R.brk (R.idxOf t).1 ≤ R.wrap t ∧ R.wrap t < R.brk ((R.idxOf t).1 + 1) :=
  Classical.choose_spec (R.find_piece (R.wrap_mem t))

lemma idxOf_per {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.idxOf (t + R.Ttot) = R.idxOf t := by
  simp only [idxOf, R.wrap_per]

lemma idxOf_eq_of_mem {P : SimplePolygon} (R : RoundedPoly P) {k : Fin (2 * P.n)} {t : ℝ}
    (htl : R.brk k.1 ≤ t) (htr : t < R.brk (k.1 + 1)) :
    R.idxOf t = k ∧ R.wrap t = t := by
  have ht_mem : t ∈ Set.Ico 0 R.Ttot :=
    ⟨(R.brk_zero ▸ R.brk_mono (Nat.zero_le k.1) k.2.le).trans htl,
     htr.trans_le (R.brk_mono (Nat.succ_le_of_lt k.2) le_rfl)⟩
  have hw := R.wrap_self ht_mem
  have hsp := R.idxOf_spec t
  rw [hw] at hsp
  exact ⟨R.piece_uniq hsp.1 hsp.2 htl htr, hw⟩

noncomputable def gam {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : ℂ := R.gPiece (R.idxOf t) (R.wrap t)

noncomputable def gam' {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : ℂ := R.gPiece' (R.idxOf t) (R.wrap t)

lemma gam_per {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.gam (t + R.Ttot) = R.gam t := by
  simp [gam, R.idxOf_per, R.wrap_per]

lemma gam'_per {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.gam' (t + R.Ttot) = R.gam' t := by
  simp [gam', R.idxOf_per, R.wrap_per]

lemma gam_wrap {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.gam (R.wrap t) = R.gam t := by
  simp [gam, idxOf, R.wrap_self (R.wrap_mem t)]

lemma gam_eq_piece {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) {t : ℝ} (ht : t ∈ Set.Icc (R.brk k.1) (R.brk (k.1 + 1))) :
    R.gam t = R.gPiece k t := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · obtain ⟨hi, hw⟩ := R.idxOf_eq_of_mem ht.1 hlt
    simp [gam, hi, hw]
  · have hend := (R.gPiece_end k).1
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.2) with hkM | hklt
    · have hkM' : k.1 + 1 = (2 * P.n) := hkM
      have hw : R.wrap (R.brk (k.1 + 1)) = 0 := by
        rw [hkM', ← Ttot]
        have := R.wrap_per 0
        rw [zero_add, R.wrap_self ⟨le_rfl, R.Ttot_pos⟩] at this; exact this
      have hsp := R.idxOf_spec (R.brk (k.1 + 1))
      rw [hw] at hsp
      have hidx : R.idxOf (R.brk (k.1 + 1)) = ⟨0, (by have := P.hn; omega : 0 < 2 * P.n)⟩ :=
        R.piece_uniq hsp.1 hsp.2 (R.brk_zero ▸ le_rfl) (R.brk_zero ▸ R.brk_lt_succ (by have := P.hn; omega : 0 < 2 * P.n))
      have hmod : (⟨(k.1 + 1) % (2 * P.n), Nat.mod_lt _ (by have := P.hn; omega : 0 < 2 * P.n)⟩ : Fin (2 * P.n)) = ⟨0, (by have := P.hn; omega : 0 < 2 * P.n)⟩ := by
        ext; simp [hkM']
      rw [hmod] at hend
      dsimp only [gam]; rw [hidx, hw, ← R.brk_zero, ← hend]
    · obtain ⟨hi, hw⟩ := R.idxOf_eq_of_mem (k := ⟨k.1 + 1, hklt⟩) le_rfl (R.brk_lt_succ hklt)
      have hmod : (⟨(k.1 + 1) % (2 * P.n), Nat.mod_lt _ (by have := P.hn; omega : 0 < 2 * P.n)⟩ : Fin (2 * P.n)) = ⟨k.1 + 1, hklt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hklt)
      rw [hmod] at hend
      dsimp only [gam]; rw [hi, hw, ← hend]

lemma gam'_eq_piece {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) {t : ℝ} (ht : t ∈ Set.Icc (R.brk k.1) (R.brk (k.1 + 1))) :
    R.gam' t = R.gPiece' k t := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · obtain ⟨hi, hw⟩ := R.idxOf_eq_of_mem ht.1 hlt
    simp [gam', hi, hw]
  · have hend := (R.gPiece_end k).2
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.2) with hkM | hklt
    · have hkM' : k.1 + 1 = (2 * P.n) := hkM
      have hw : R.wrap (R.brk (k.1 + 1)) = 0 := by
        rw [hkM', ← Ttot]
        have := R.wrap_per 0
        rw [zero_add, R.wrap_self ⟨le_rfl, R.Ttot_pos⟩] at this; exact this
      have hsp := R.idxOf_spec (R.brk (k.1 + 1))
      rw [hw] at hsp
      have hidx : R.idxOf (R.brk (k.1 + 1)) = ⟨0, (by have := P.hn; omega : 0 < 2 * P.n)⟩ :=
        R.piece_uniq hsp.1 hsp.2 (R.brk_zero ▸ le_rfl) (R.brk_zero ▸ R.brk_lt_succ (by have := P.hn; omega : 0 < 2 * P.n))
      have hmod : (⟨(k.1 + 1) % (2 * P.n), Nat.mod_lt _ (by have := P.hn; omega : 0 < 2 * P.n)⟩ : Fin (2 * P.n)) = ⟨0, (by have := P.hn; omega : 0 < 2 * P.n)⟩ := by
        ext; simp [hkM']
      rw [hmod] at hend
      dsimp only [gam']; rw [hidx, hw, ← R.brk_zero, ← hend]
    · obtain ⟨hi, hw⟩ := R.idxOf_eq_of_mem (k := ⟨k.1 + 1, hklt⟩) le_rfl (R.brk_lt_succ hklt)
      have hmod : (⟨(k.1 + 1) % (2 * P.n), Nat.mod_lt _ (by have := P.hn; omega : 0 < 2 * P.n)⟩ : Fin (2 * P.n)) = ⟨k.1 + 1, hklt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hklt)
      rw [hmod] at hend
      dsimp only [gam']; rw [hi, hw, ← hend]

lemma gam_hasDerivAt {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : HasDerivAt R.gam (R.gam' t) t :=
  hasDerivAt_of_periodic_piecewise (by have := P.hn; omega : 0 < 2 * P.n) R.Ttot_pos R.brk R.brk_zero rfl
    (fun _ hk => R.brk_lt_succ hk) R.gam R.gam' R.gam_per R.gam'_per R.gPiece R.gPiece'
    R.gPiece_hasDerivAt (fun k _ ht => R.gam_eq_piece k ht) (fun k _ ht => R.gam'_eq_piece k ht) t

lemma gam'_continuous {P : SimplePolygon} (R : RoundedPoly P) : Continuous R.gam' := by
  have hre : Continuous (fun t => (R.gam' t).re) :=
    continuous_of_quasiperiodic_piecewise (by have := P.hn; omega : 0 < 2 * P.n) R.Ttot_pos R.brk R.brk_zero rfl
      (fun _ hk => R.brk_lt_succ hk)
      (fun t => (R.gam' t).re) (fun t => by rw [R.gam'_per, add_zero])
      (fun k t => (R.gPiece' k t).re)
      (fun k => by dsimp only [gPiece', bezier']; split_ifs <;> fun_prop)
      (fun k t ht => by rw [R.gam'_eq_piece k ht])
  have him : Continuous (fun t => (R.gam' t).im) :=
    continuous_of_quasiperiodic_piecewise (by have := P.hn; omega : 0 < 2 * P.n) R.Ttot_pos R.brk R.brk_zero rfl
      (fun _ hk => R.brk_lt_succ hk)
      (fun t => (R.gam' t).im) (fun t => by rw [R.gam'_per, add_zero])
      (fun k t => (R.gPiece' k t).im)
      (fun k => by dsimp only [gPiece', bezier']; split_ifs <;> fun_prop)
      (fun k t ht => by rw [R.gam'_eq_piece k ht])
  rw [show R.gam' = fun t => ((R.gam' t).re : ℂ) + ((R.gam' t).im : ℂ) * Complex.I by
    ext t; simp]
  fun_prop

lemma gam'_ne_zero {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.gam' t ≠ 0 := by
  have hspec := R.idxOf_spec t
  dsimp only [gam', gPiece']
  split_ifs with heven
  · let i : Fin P.n := ⟨(R.idxOf t).1 / 2, by have := (R.idxOf t).2; omega⟩
    have hu0 : 0 ≤ R.wrap t - R.brk (R.idxOf t).1 := sub_nonneg.mpr hspec.1
    have hdur : R.brk ((R.idxOf t).1 + 1) - R.brk (R.idxOf t).1 = 1 := by
      rw [R.brk_succ]; simp [pieceDur, (R.idxOf t).2, heven]
    have hu1 : R.wrap t - R.brk (R.idxOf t).1 ≤ 1 := by linarith [hspec.2]
    rw [R.bezier'_factor]
    refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [R.hε_pos]))
      (P.dir_ne_zero _)) ?_
    have hnorm : ‖P.dir i / P.dir (P.prevIdx i)‖ = 1 := by
      rw [norm_div, P.norm_dir, P.norm_dir, div_one]
    have hslit := convex_one_unit_mem_slitPlane hnorm (P.turnAngle_ratio_ne_neg_one i)
      (u := R.wrap t - R.brk (R.idxOf t).1) hu0 hu1
    intro hzero; rw [hzero, Complex.mem_slitPlane_iff] at hslit; simp at hslit
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [R.hε_pos])) (P.dir_ne_zero _)

lemma gam_injOn {P : SimplePolygon} (R : RoundedPoly P) : Set.InjOn R.gam (Set.Ico 0 R.Ttot) := by
  intro s₁ hs₁ s₂ hs₂ heq
  have hw1 := R.wrap_self hs₁
  have hw2 := R.wrap_self hs₂
  let k₁ := R.idxOf s₁
  let k₂ := R.idxOf s₂
  have hsp1 : R.brk k₁.1 ≤ s₁ ∧ s₁ < R.brk (k₁.1 + 1) := by
    have := R.idxOf_spec s₁; rwa [hw1] at this
  have hsp2 : R.brk k₂.1 ≤ s₂ ∧ s₂ < R.brk (k₂.1 + 1) := by
    have := R.idxOf_spec s₂; rwa [hw2] at this
  have heq' : R.gPiece k₁ s₁ = R.gPiece k₂ s₂ := by
    simpa only [gam, k₁, k₂, hw1, hw2] using heq
  let i₁ : Fin P.n := ⟨k₁.1 / 2, by have := k₁.2; omega⟩
  let i₂ : Fin P.n := ⟨k₂.1 / 2, by have := k₂.2; omega⟩
  let u₁ := s₁ - R.brk k₁.1
  let u₂ := s₂ - R.brk k₂.1
  have hu1_ge : 0 ≤ u₁ := sub_nonneg.mpr hsp1.1
  have hu2_ge : 0 ≤ u₂ := sub_nonneg.mpr hsp2.1
  dsimp only [gPiece] at heq'
  by_cases h1e : k₁.1 % 2 = 0 <;> by_cases h2e : k₂.1 % 2 = 0
  · rw [ite_eq_left h1e, ite_eq_left h2e] at heq'
    have hu1_lt : u₁ < 1 := by
      have hdur : R.brk (k₁.1 + 1) - R.brk k₁.1 = 1 := by rw [R.brk_succ]; simp [pieceDur, k₁.2, h1e]
      dsimp [u₁]; linarith [hsp1.2]
    have hu2_lt : u₂ < 1 := by
      have hdur : R.brk (k₂.1 + 1) - R.brk k₂.1 = 1 := by rw [R.brk_succ]; simp [pieceDur, k₂.2, h2e]
      dsimp [u₂]; linarith [hsp2.2]
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have hsep := R.hε_vsep i₁ i₂ hne
      have h1 : ‖R.bezier i₁ u₁ - P.verts i₁‖ ≤ R.ε := by
        have := R.bezier_dist_le i₁ hu1_ge hu1_lt.le
        have : (1 - u₁) ^ 2 + u₁ ^ 2 ≤ 1 := by nlinarith
        nlinarith [R.hε_pos]
      have h2 : ‖R.bezier i₂ u₂ - P.verts i₂‖ ≤ R.ε := by
        have := R.bezier_dist_le i₂ hu2_ge hu2_lt.le
        have : (1 - u₂) ^ 2 + u₂ ^ 2 ≤ 1 := by nlinarith
        nlinarith [R.hε_pos]
      have htri : ‖P.verts i₁ - P.verts i₂‖ ≤
          ‖R.bezier i₁ u₁ - P.verts i₁‖ + ‖R.bezier i₂ u₂ - P.verts i₂‖ := by
        have heq'' : P.verts i₁ - P.verts i₂ =
            -(R.bezier i₁ u₁ - P.verts i₁) + (R.bezier i₂ u₂ - P.verts i₂) := by
          linear_combination heq'
        rw [heq'']
        calc ‖-(R.bezier i₁ u₁ - P.verts i₁) + (R.bezier i₂ u₂ - P.verts i₂)‖
            ≤ ‖-(R.bezier i₁ u₁ - P.verts i₁)‖ + ‖R.bezier i₂ u₂ - P.verts i₂‖ := norm_add_le _ _
          _ = ‖R.bezier i₁ u₁ - P.verts i₁‖ + ‖R.bezier i₂ u₂ - P.verts i₂‖ := by rw [norm_neg]
      linarith [R.hε_pos]
    have hk_eq : k₁ = k₂ := by
      ext; have hval := congr_arg Fin.val hi_eq; dsimp [i₁, i₂] at hval; omega
    have hu_eq : u₁ = u₂ := by
      apply R.bezier_inj i₁ ⟨hu1_ge, hu1_lt⟩ ⟨hu2_ge, hu2_lt⟩
      rw [heq', hi_eq]
    dsimp only [u₁, u₂] at hu_eq; rw [hk_eq] at hu_eq; linarith
  · rw [ite_eq_left h1e, ite_eq_right h2e] at heq'
    have hu1_lt : u₁ < 1 := by
      have hdur : R.brk (k₁.1 + 1) - R.brk k₁.1 = 1 := by rw [R.brk_succ]; simp [pieceDur, k₁.2, h1e]
      dsimp [u₁]; linarith [hsp1.2]
    have hu2_lt : u₂ < R.Tseg i₂ := by
      have hdur : R.brk (k₂.1 + 1) - R.brk k₂.1 = R.Tseg i₂ := by
        rw [R.brk_succ]; simp [pieceDur, k₂.2, h2e, i₂]
      dsimp [u₂]; linarith [hsp2.2]
    exact (R.corner_ne_straight i₁ i₂ hu1_ge hu1_lt hu2_ge hu2_lt heq').elim
  · rw [ite_eq_right h1e, ite_eq_left h2e] at heq'
    have hu1_lt : u₁ < R.Tseg i₁ := by
      have hdur : R.brk (k₁.1 + 1) - R.brk k₁.1 = R.Tseg i₁ := by
        rw [R.brk_succ]; simp [pieceDur, k₁.2, h1e, i₁]
      dsimp [u₁]; linarith [hsp1.2]
    have hu2_lt : u₂ < 1 := by
      have hdur : R.brk (k₂.1 + 1) - R.brk k₂.1 = 1 := by rw [R.brk_succ]; simp [pieceDur, k₂.2, h2e]
      dsimp [u₂]; linarith [hsp2.2]
    exact (R.corner_ne_straight i₂ i₁ hu2_ge hu2_lt hu1_ge hu1_lt heq'.symm).elim
  · rw [ite_eq_right h1e, ite_eq_right h2e] at heq'
    have hu1_lt : u₁ < R.Tseg i₁ := by
      have hdur : R.brk (k₁.1 + 1) - R.brk k₁.1 = R.Tseg i₁ := by
        rw [R.brk_succ]; simp [pieceDur, k₁.2, h1e, i₁]
      dsimp [u₁]; linarith [hsp1.2]
    have hu2_lt : u₂ < R.Tseg i₂ := by
      have hdur : R.brk (k₂.1 + 1) - R.brk k₂.1 = R.Tseg i₂ := by
        rw [R.brk_succ]; simp [pieceDur, k₂.2, h2e, i₂]
      dsimp [u₂]; linarith [hsp2.2]
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have hm1 := R.straight_mem_open i₁ hu1_ge hu1_lt
      have hm2 := R.straight_mem_open i₂ hu2_ge hu2_lt
      rw [← heq'] at hm2
      exact Set.disjoint_left.mp (P.disj_open i₁ i₂ hne) hm1 hm2
    have hk_eq : k₁ = k₂ := by
      ext; have hval := congr_arg Fin.val hi_eq; dsimp [i₁, i₂] at hval; omega
    have hu_eq : u₁ = u₂ := by
      change R.bPt i₁ + ((2 * R.ε * u₁ : ℝ) : ℂ) * P.dir i₁ =
          R.bPt i₂ + ((2 * R.ε * u₂ : ℝ) : ℂ) * P.dir i₂ at heq'
      rw [hi_eq] at heq'
      have hmul : ((2 * R.ε * u₁ : ℝ) : ℂ) * P.dir i₂ = ((2 * R.ε * u₂ : ℝ) : ℂ) * P.dir i₂ :=
        add_left_cancel heq'
      have hreal : (2 * R.ε * u₁ : ℝ) = (2 * R.ε * u₂ : ℝ) :=
        Complex.ofReal_injective (mul_right_cancel₀ (P.dir_ne_zero i₂) hmul)
      nlinarith [R.hε_pos]
    dsimp only [u₁, u₂] at hu_eq; rw [hk_eq] at hu_eq; linarith

noncomputable def phiStart {P : SimplePolygon} (_R : RoundedPoly P) (j : ℕ) : ℝ :=
  Complex.arg (P.dir (P.prevIdx ⟨0, by have := P.hn; omega⟩)) +
    ∑ m ∈ Finset.range j, if hm : m < P.n then P.turnAngle ⟨m, hm⟩ else 0

lemma phiStart_succ {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) :
    R.phiStart (i.1 + 1) = R.phiStart i.1 + P.turnAngle i := by
  dsimp only [phiStart]
  rw [Finset.sum_range_succ, dite_eq_left i.2]
  ring

lemma phiStart_end {P : SimplePolygon} (R : RoundedPoly P) : R.phiStart P.n = R.phiStart 0 + P.turningSum := by
  dsimp only [phiStart, SimplePolygon.turningSum]
  simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => if hi : i < P.n then P.turnAngle ⟨i, hi⟩ else 0) P.n]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.2]

lemma phiStart_angle {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) :
    ((R.phiStart i.1 : ℝ) : Real.Angle) = (Complex.arg (P.dir (P.prevIdx i)) : Real.Angle) := by
  rcases i with ⟨j, hj⟩
  induction j with
  | zero => simp [phiStart]
  | succ j ih =>
    have hprev_eq : P.prevIdx ⟨j + 1, hj⟩ = ⟨j, by omega⟩ := by
      ext
      dsimp [SimplePolygon.prevIdx]
      have : j + 1 + P.n - 1 = j + P.n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [R.phiStart_succ ⟨j, by omega⟩, Real.Angle.coe_add, ih (by omega), hprev_eq]
    dsimp only [SimplePolygon.turnAngle]
    rw [Complex.arg_div_coe_angle (P.dir_ne_zero _) (P.dir_ne_zero _)]
    abel

lemma turningSum_angle_zero {P : SimplePolygon} (R : RoundedPoly P) : ((P.turningSum : ℝ) : Real.Angle) = 0 := by
  have hNpos : 0 < P.n := by have := P.hn; omega
  have h1 := R.phiStart_end
  have h2 : ((R.phiStart P.n : ℝ) : Real.Angle) = ((R.phiStart 0 : ℝ) : Real.Angle) := by
    have hprev0 : P.prevIdx ⟨0, hNpos⟩ = ⟨P.n - 1, by omega⟩ := by
      ext; dsimp [SimplePolygon.prevIdx]
      have : 0 + P.n - 1 = P.n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hpn : R.phiStart P.n = R.phiStart (P.n - 1) + P.turnAngle ⟨P.n - 1, by omega⟩ := by
      have := R.phiStart_succ ⟨P.n - 1, by omega⟩
      simpa [show P.n - 1 + 1 = P.n by omega] using this
    rw [hpn, Real.Angle.coe_add, R.phiStart_angle ⟨P.n - 1, by omega⟩]
    dsimp only [SimplePolygon.turnAngle]
    rw [Complex.arg_div_coe_angle (P.dir_ne_zero _) (P.dir_ne_zero _)]
    have h0 : ((R.phiStart 0 : ℝ) : Real.Angle) =
        (Complex.arg (P.dir ⟨P.n - 1, by omega⟩) : Real.Angle) := by
      simp [phiStart, hprev0]
    rw [h0]; abel
  rw [h1, Real.Angle.coe_add] at h2
  exact add_left_cancel (h2.trans (add_zero _).symm)

noncomputable def hTheta {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) (t : ℝ) : ℝ :=
  let i : Fin P.n := ⟨k.1 / 2, by have := k.2; omega⟩
  if k.1 % 2 = 0 then
    R.phiStart i.1 + Complex.arg (((1 - (t - R.brk k.1) : ℝ) : ℂ) +
      ((t - R.brk k.1 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i)))
  else R.phiStart (i.1 + 1)

noncomputable def Theta {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : ℝ :=
  (⌊t / R.Ttot⌋ : ℤ) * P.turningSum + R.hTheta (R.idxOf t) (R.wrap t)

lemma Theta_per {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.Theta (t + R.Ttot) = R.Theta t + P.turningSum := by
  dsimp only [Theta]
  rw [R.idxOf_per, R.wrap_per, add_div, div_self R.Ttot_pos.ne', Int.floor_add_one]
  push_cast; ring

lemma hTheta_end {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) :
    R.hTheta k (R.brk (k.1 + 1)) =
      if hklt : k.1 + 1 < (2 * P.n) then R.hTheta ⟨k.1 + 1, hklt⟩ (R.brk (k.1 + 1))
      else R.hTheta ⟨0, (by have := P.hn; omega : 0 < 2 * P.n)⟩ 0 + P.turningSum := by
  have hck_dur : R.brk (k.1 + 1) - R.brk k.1 = R.pieceDur k.1 := by rw [R.brk_succ]; ring
  by_cases heven : k.1 % 2 = 0
  · have hklt : k.1 + 1 < (2 * P.n) := by have := k.2; omega
    have hdur : R.brk (k.1 + 1) - R.brk k.1 = 1 := by rw [hck_dur]; simp [pieceDur, k.2, heven]
    have hodd : (k.1 + 1) % 2 ≠ 0 := by omega
    have hdiv : (k.1 + 1) / 2 = k.1 / 2 := by omega
    rw [dite_eq_left hklt]
    dsimp only [hTheta]
    rw [ite_eq_left heven, ite_eq_right hodd, hdur]
    simp only [sub_self, Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul]
    rw [hdiv, R.phiStart_succ ⟨k.1 / 2, by have := k.2; omega⟩]
    rfl
  · dsimp only [hTheta]
    rw [ite_eq_right heven]
    by_cases hklt : k.1 + 1 < (2 * P.n)
    · rw [dite_eq_left hklt]
      have heven_next : (k.1 + 1) % 2 = 0 := by omega
      have hdiv : (k.1 + 1) / 2 = k.1 / 2 + 1 := by omega
      rw [ite_eq_left heven_next, sub_self]
      simp only [sub_zero, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.arg_one, hdiv]
    · rw [dite_eq_right hklt]
      have hdiv_end : k.1 / 2 + 1 = P.n := by have := k.2; omega
      rw [ite_eq_left (by norm_num : 0 % 2 = 0), R.brk_zero, sub_zero]
      simp only [sub_zero, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.arg_one, Nat.zero_div, hdiv_end, R.phiStart_end]

lemma Theta_eq_piece {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) {t : ℝ}
    (ht : t ∈ Set.Icc (R.brk k.1) (R.brk (k.1 + 1))) :
    R.Theta t = R.hTheta k t := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · obtain ⟨hi, hw⟩ := R.idxOf_eq_of_mem ht.1 hlt
    have ht_mem : t ∈ Set.Ico 0 R.Ttot :=
      ⟨(R.brk_zero ▸ R.brk_mono (Nat.zero_le k.1) k.2.le).trans ht.1,
       hlt.trans_le (R.brk_mono (Nat.succ_le_of_lt k.2) le_rfl)⟩
    have hfl : ⌊t / R.Ttot⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg ht_mem.1 R.Ttot_pos.le, (div_lt_one R.Ttot_pos).mpr ht_mem.2⟩
    simp [Theta, hfl, hi, hw]
  · have hend := R.hTheta_end k
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.2) with hkM | hklt
    · have hkM' : k.1 + 1 = (2 * P.n) := hkM
      have hnot : ¬(k.1 + 1 < (2 * P.n)) := by omega
      rw [dite_eq_right hnot] at hend
      have hfl : ⌊R.brk (k.1 + 1) / R.Ttot⌋ = 1 := by
        rw [hkM', ← Ttot, div_self R.Ttot_pos.ne', Int.floor_one]
      have hw : R.wrap (R.brk (k.1 + 1)) = 0 := by
        rw [hkM', ← Ttot]
        have := R.wrap_per 0
        rw [zero_add, R.wrap_self ⟨le_rfl, R.Ttot_pos⟩] at this; exact this
      have hsp := R.idxOf_spec (R.brk (k.1 + 1))
      rw [hw] at hsp
      have hidx : R.idxOf (R.brk (k.1 + 1)) = ⟨0, (by have := P.hn; omega : 0 < 2 * P.n)⟩ :=
        R.piece_uniq hsp.1 hsp.2 (R.brk_zero ▸ le_rfl) (R.brk_zero ▸ R.brk_lt_succ (by have := P.hn; omega : 0 < 2 * P.n))
      dsimp only [Theta]; rw [hfl, hidx, hw]; push_cast; linarith
    · rw [dite_eq_left hklt] at hend
      obtain ⟨hi, hw⟩ := R.idxOf_eq_of_mem (k := ⟨k.1 + 1, hklt⟩) le_rfl (R.brk_lt_succ hklt)
      have ht_mem : R.brk (k.1 + 1) ∈ Set.Ico 0 R.Ttot :=
        ⟨(R.brk_zero ▸ R.brk_mono (Nat.zero_le _) hklt.le),
         R.brk_strictMono hklt le_rfl⟩
      have hfl : ⌊R.brk (k.1 + 1) / R.Ttot⌋ = 0 := Int.floor_eq_zero_iff.mpr
        ⟨div_nonneg ht_mem.1 R.Ttot_pos.le, (div_lt_one R.Ttot_pos).mpr ht_mem.2⟩
      simp [Theta, hfl, hi, hw, hend]

lemma Theta_continuous {P : SimplePolygon} (R : RoundedPoly P) : Continuous R.Theta := by
  refine continuous_of_quasiperiodic_piecewise (by have := P.hn; omega : 0 < 2 * P.n) R.Ttot_pos R.brk R.brk_zero rfl
    (fun _ hk => R.brk_lt_succ hk) R.Theta R.Theta_per R.hTheta (fun k => ?_)
    (fun k _ ht => R.Theta_eq_piece k ht)
  show ContinuousOn (fun t => R.hTheta k t) _
  dsimp only [hTheta]
  split_ifs with heven
  · let i : Fin P.n := ⟨k.1 / 2, by have := k.2; omega⟩
    have hdur : R.brk (k.1 + 1) - R.brk k.1 = 1 := by rw [R.brk_succ]; simp [pieceDur, k.2, heven]
    refine continuousOn_const.add ?_
    intro t ht
    have hnorm : ‖P.dir i / P.dir (P.prevIdx i)‖ = 1 := by
      rw [norm_div, P.norm_dir, P.norm_dir, div_one]
    have hslit := convex_one_unit_mem_slitPlane hnorm (P.turnAngle_ratio_ne_neg_one i)
      (u := t - R.brk k.1) (sub_nonneg.mpr ht.1) (by linarith [ht.2])
    have harg_cont : ContinuousAt Complex.arg
        (((1 - (t - R.brk k.1) : ℝ) : ℂ) +
          ((t - R.brk k.1 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i))) :=
      Complex.continuousAt_arg hslit
    have hinner : Continuous (fun x : ℝ =>
        ((1 - (x - R.brk k.1) : ℝ) : ℂ) +
          ((x - R.brk k.1 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i))) := by fun_prop
    exact (ContinuousAt.comp (f := fun x : ℝ =>
        ((1 - (x - R.brk k.1) : ℝ) : ℂ) +
          ((x - R.brk k.1 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i)))
      harg_cont hinner.continuousAt).continuousWithinAt
  · exact continuousOn_const

lemma Theta_lifts {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) :
    ((R.Theta t : ℝ) : Real.Angle) = (Complex.arg (R.gam' t) : Real.Angle) := by
  dsimp only [Theta, gam']
  have hturn0 : ((((⌊t / R.Ttot⌋ : ℤ) : ℝ) * P.turningSum : ℝ) : Real.Angle) = 0 := by
    rw [show (((⌊t / R.Ttot⌋ : ℤ) : ℝ) * P.turningSum : ℝ) = (⌊t / R.Ttot⌋ : ℤ) • P.turningSum by
      rw [zsmul_eq_mul]]
    change (((⌊t / R.Ttot⌋ : ℤ) • P.turningSum : ℝ) : AddCircle (2 * Real.pi)) = 0
    rw [AddCircle.coe_zsmul]
    change (⌊t / R.Ttot⌋ : ℤ) • ((P.turningSum : ℝ) : Real.Angle) = 0
    rw [R.turningSum_angle_zero, smul_zero]
  rw [Real.Angle.coe_add, hturn0, zero_add]
  have hspec := R.idxOf_spec t
  dsimp only [hTheta, gPiece']
  split_ifs with heven
  · let i : Fin P.n := ⟨(R.idxOf t).1 / 2, by have := (R.idxOf t).2; omega⟩
    have hu0 : 0 ≤ R.wrap t - R.brk (R.idxOf t).1 := sub_nonneg.mpr hspec.1
    have hdur : R.brk ((R.idxOf t).1 + 1) - R.brk (R.idxOf t).1 = 1 := by
      rw [R.brk_succ]; simp [pieceDur, (R.idxOf t).2, heven]
    have hu1 : R.wrap t - R.brk (R.idxOf t).1 ≤ 1 := by linarith [hspec.2]
    rw [R.bezier'_factor]
    have hnorm : ‖P.dir i / P.dir (P.prevIdx i)‖ = 1 := by
      rw [norm_div, P.norm_dir, P.norm_dir, div_one]
    have hslit := convex_one_unit_mem_slitPlane hnorm (P.turnAngle_ratio_ne_neg_one i)
      (u := R.wrap t - R.brk (R.idxOf t).1) hu0 hu1
    have hne_z : (((1 - (R.wrap t - R.brk (R.idxOf t).1) : ℝ) : ℂ) +
        ((R.wrap t - R.brk (R.idxOf t).1 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i))) ≠ 0 := by
      intro hz; rw [hz, Complex.mem_slitPlane_iff] at hslit; simp at hslit
    rw [Complex.arg_mul_coe_angle
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [R.hε_pos])) (P.dir_ne_zero _)) hne_z]
    rw [Complex.arg_real_mul _ (by linarith [R.hε_pos] : 0 < 2 * R.ε)]
    rw [Real.Angle.coe_add, R.phiStart_angle i]
  · let i : Fin P.n := ⟨(R.idxOf t).1 / 2, by have := (R.idxOf t).2; omega⟩
    rw [Complex.arg_real_mul _ (by linarith [R.hε_pos] : 0 < 2 * R.ε)]
    rw [R.phiStart_succ i, Real.Angle.coe_add, R.phiStart_angle i]
    dsimp only [SimplePolygon.turnAngle]
    rw [Complex.arg_div_coe_angle (P.dir_ne_zero _) (P.dir_ne_zero _)]
    abel

end RoundedPoly

/-- **Hopf's Umlaufsatz for a simple closed polygon:** the sum of turning angles is `± 2π`. -/
theorem hopf_umlaufsatz_polygon (P : SimplePolygon) :
    P.turningSum = 2 * Real.pi ∨ P.turningSum = -(2 * Real.pi) := by
  obtain ⟨R⟩ := exists_roundedPoly P
  have hgam_cont : Continuous R.gam :=
    continuous_iff_continuousAt.mpr fun t => (R.gam_hasDerivAt t).continuousAt
  obtain ⟨t₀, _, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr R.Ttot_pos.le)
    (Complex.continuous_im.comp hgam_cont).continuousOn
  have ht₀_global : ∀ t : ℝ, (R.gam t₀).im ≤ (R.gam t).im := fun t => by
    have hmem : R.wrap t ∈ Set.Icc 0 R.Ttot := ⟨(R.wrap_mem t).1, (R.wrap_mem t).2.le⟩
    simpa [R.gam_wrap] using ht₀_min hmem
  let γ : ℝ → ℂ := fun t => R.gam (t₀ + R.Ttot * t)
  let γ' : ℝ → ℂ := fun t => (R.Ttot : ℂ) * R.gam' (t₀ + R.Ttot * t)
  let θ : C(unitInterval, ℝ) :=
    ⟨fun t => R.Theta (t₀ + R.Ttot * (t : ℝ)),
     R.Theta_continuous.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩
  have hγ_per : ∀ t, γ (t + 1) = γ t := fun t => by
    dsimp only [γ]; rw [show t₀ + R.Ttot * (t + 1) = (t₀ + R.Ttot * t) + R.Ttot by ring, R.gam_per]
  have hγ_deriv : ∀ t, HasDerivAt γ (γ' t) t := fun t => by
    have haff : HasDerivAt (fun x : ℝ => t₀ + R.Ttot * x) R.Ttot t := by
      simpa using ((hasDerivAt_id' t).const_mul R.Ttot).const_add t₀
    have hc := (R.gam_hasDerivAt (t₀ + R.Ttot * t)).scomp t haff
    simpa [Function.comp_def, γ, γ', Complex.real_smul] using hc
  have hγ'_cont : Continuous γ' :=
    continuous_const.mul (R.gam'_continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hγ'_ne : ∀ t, γ' t ≠ 0 := fun t =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr R.Ttot_pos.ne') (R.gam'_ne_zero _)
  have hγ_inj : Set.InjOn γ (Set.Ico 0 1) := by
    intro a ha b hb hab
    have hweq : R.wrap (t₀ + R.Ttot * a) = R.wrap (t₀ + R.Ttot * b) :=
      R.gam_injOn (R.wrap_mem _) (R.wrap_mem _) (by rw [R.gam_wrap, R.gam_wrap]; exact hab)
    dsimp only [RoundedPoly.wrap] at hweq
    set d : ℤ := ⌊(t₀ + R.Ttot * a) / R.Ttot⌋ - ⌊(t₀ + R.Ttot * b) / R.Ttot⌋
    have hab_int : a - b = (d : ℝ) := by
      apply mul_right_cancel₀ R.Ttot_pos.ne'
      dsimp only [d]; push_cast; linarith
    have hd1 : (-1 : ℤ) < d := by exact_mod_cast (show (-1 : ℝ) < (d : ℝ) by linarith [ha.1, hb.2])
    have hd2 : d < 1 := by exact_mod_cast (show (d : ℝ) < 1 by linarith [ha.2, hb.1])
    have hd0 : d = 0 := by omega
    rw [hd0, Int.cast_zero] at hab_int; linarith
  have hγ_min : ∀ t, (γ 0).im ≤ (γ t).im := fun t => by
    dsimp only [γ]; rw [mul_zero, add_zero]; exact ht₀_global _
  have hθ_lifts : ∀ t : unitInterval, ((θ t : ℝ) : Real.Angle) = (Complex.arg (γ' t) : Real.Angle) := by
    intro t
    dsimp only [θ, γ', ContinuousMap.coe_mk]
    rw [Complex.arg_real_mul _ R.Ttot_pos]
    exact R.Theta_lifts _
  have hres := hopf_umlaufsatz_c1 γ γ' hγ_per hγ_deriv hγ'_cont hγ'_ne hγ_inj hγ_min θ hθ_lifts
  have hchange : θ 1 - θ 0 = P.turningSum := by
    dsimp only [θ, ContinuousMap.coe_mk]
    change R.Theta (t₀ + R.Ttot * 1) - R.Theta (t₀ + R.Ttot * 0) = P.turningSum
    rw [mul_one, mul_zero, add_zero, R.Theta_per]; ring
  rwa [hchange] at hres

end SimplePolygon


/-! ### Part 3: Discrete Gauss–Bonnet and Planar Edge Bound (`|E| ≤ 3 |V|`) -/

noncomputable def ang0 (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

lemma ang0_mem_Ico (z : ℂ) : ang0 z ∈ Set.Ico 0 (2 * Real.pi) := by
  dsimp only [ang0]
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith, by linarith⟩

lemma ang0_coe_angle (z : ℂ) :
    ((ang0 z : ℝ) : Real.Angle) = (Complex.arg z : Real.Angle) := by
  dsimp only [ang0]
  split_ifs
  · rfl
  · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

lemma exp_ang0_eq_unitDir {z : ℂ} (hz : z ≠ 0) :
    Complex.exp ((ang0 z : ℂ) * Complex.I) = unitDir z := by
  rw [Complex.exp_mul_I]
  have hcos : Real.cos (ang0 z) = z.re / ‖z‖ := by
    have h1 : Real.Angle.cos (ang0 z : Real.Angle) = Real.Angle.cos (Complex.arg z : Real.Angle) :=
      congr_arg Real.Angle.cos (ang0_coe_angle z)
    rw [Real.Angle.cos_coe, Real.Angle.cos_coe] at h1
    rw [h1, Complex.cos_arg hz]
  have hsin : Real.sin (ang0 z) = z.im / ‖z‖ := by
    have h1 : Real.Angle.sin (ang0 z : Real.Angle) = Real.Angle.sin (Complex.arg z : Real.Angle) :=
      congr_arg Real.Angle.sin (ang0_coe_angle z)
    rw [Real.Angle.sin_coe, Real.Angle.sin_coe] at h1
    rw [h1, Complex.sin_arg]
  apply Complex.ext
  · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, hcos, unitDir, Complex.div_ofReal_re]
  · simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, hsin, unitDir, Complex.div_ofReal_im]

lemma ang0_eq_iff_unitDir_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ang0 z = ang0 w ↔ unitDir z = unitDir w := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  constructor
  · intro h
    rw [← exp_ang0_eq_unitDir hz, ← exp_ang0_eq_unitDir hw, h]
  · intro h
    have h1 : ((ang0 z : ℝ) : Real.Angle) = ((ang0 w : ℝ) : Real.Angle) := by
      rw [ang0_coe_angle, ang0_coe_angle, ← arg_unitDir_coe_angle hz, ← arg_unitDir_coe_angle hw, h]
    have hm1 : ang0 z ∈ Set.Ico 0 (0 + 2 * Real.pi) := by simpa using ang0_mem_Ico z
    have hm2 : ang0 w ∈ Set.Ico 0 (0 + 2 * Real.pi) := by simpa using ang0_mem_Ico w
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hm1 hm2).mp h1

lemma norm_exp_mul_I (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

lemma exp_mul_I_ne_zero (θ : ℝ) : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
  Complex.exp_ne_zero _

lemma arg_exp_mul_I_of_mem_Ioc {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

/-- Unit direction of a clockwise chord on a circle of radius `r > 0` spanning angle `φ ∈ (0, π)`. -/
lemma chord_unitDir {r β φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi) :
    unitDir ((r : ℂ) * Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I) -
      (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) =
      Complex.exp (((β - φ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have hsin_pos : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hscale_pos : 0 < 2 * r * Real.sin (φ / 2) := by positivity
  have hident : (r : ℂ) * Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I) -
      (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I) =
      ((2 * r * Real.sin (φ / 2) : ℝ) : ℂ) *
        Complex.exp (((β - φ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    have he1 : Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp ((β : ℂ) * Complex.I) =
        Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he3 : Complex.exp (((β - φ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) * (-Complex.I) := by
      have hnegI : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        simp
      rw [← hnegI, ← Complex.exp_add]; congr 1; push_cast; ring
    have hdiff : Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.sin (φ / 2) : ℝ) : ℂ) * (-Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [he1, he2, he3]
    calc (r : ℂ) * (Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I)) -
          (r : ℂ) * (Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I))
        = (r : ℂ) * Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I)) := by ring
      _ = (r : ℂ) * Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) *
            (((2 * Real.sin (φ / 2) : ℝ) : ℂ) * (-Complex.I)) := by rw [hdiff]
      _ = ((2 * r * Real.sin (φ / 2) : ℝ) : ℂ) *
            (Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) * (-Complex.I)) := by
            push_cast; ring
  rw [hident, unitDir_smul_pos hscale_pos]
  unfold unitDir
  rw [norm_exp_mul_I, Complex.ofReal_one, div_one]

/-- Every interior point of a chord spanning angle `φ ∈ (0, π / 2)` on `∂B(v, r)` lies strictly
inside `B(v, r)` and has radial direction strictly between `β - φ` and `β`. -/
lemma chord_openSegment_ball_and_angle {v x : ℂ} {r β φ : ℝ}
    (hr : 0 < r) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi / 2)
    (hx : x ∈ openSegment ℝ (v + (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I))
      (v + (r : ℂ) * Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I))) :
    ‖x - v‖ < r ∧ ∃ ψ ∈ Set.Ioo (β - φ) β,
      unitDir (x - v) = Complex.exp ((ψ : ℂ) * Complex.I) := by
  obtain ⟨a, b, ha, hb, hab, hx_eq⟩ := hx
  let w : ℂ := (a : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) + (b : ℂ)
  have hxv : x - v = (r : ℂ) * Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I) * w := by
    have hx' : x = (a : ℂ) * (v + (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) +
        (b : ℂ) * (v + (r : ℂ) * Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I)) := by
      simpa only [Complex.real_smul] using hx_eq.symm
    have he : Complex.exp ((β : ℂ) * Complex.I) =
        Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [hx', he]
    dsimp only [w]
    linear_combination v * habC
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ1⟩
  have hcos_lt : Real.cos φ < 1 := by
    have hsq : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
    nlinarith
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hw_re : w.re = a * Real.cos φ + b := by
    dsimp only [w]; rw [Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hw_im : w.im = a * Real.sin φ := by
    dsimp only [w]; rw [Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hw_re_pos : 0 < w.re := by rw [hw_re]; nlinarith
  have hw_im_pos : 0 < w.im := by rw [hw_im]; positivity
  have hw_ne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw_re_pos; linarith
  have hw_norm_sq : ‖w‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]
    have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hexpand : (a * Real.cos φ + b) * (a * Real.cos φ + b) + (a * Real.sin φ) * (a * Real.sin φ) =
        a ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + b ^ 2 + 2 * a * b * Real.cos φ := by ring
    rw [hexpand, hcs, mul_one]
    have hsum1 : a ^ 2 + b ^ 2 + 2 * a * b = 1 := by nlinarith
    nlinarith [mul_pos ha hb]
  have hw_norm_lt : ‖w‖ < 1 := by nlinarith [norm_nonneg w]
  constructor
  · rw [hxv, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_exp_mul_I, mul_one]
    nlinarith
  · let ψ₀ := Complex.arg w
    have hψ₀_pos : 0 < ψ₀ := by
      by_contra hle; push Not at hle
      have hsin_neg : 0 ≤ Real.sin (-ψ₀) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Complex.neg_pi_lt_arg w])
      rw [Real.sin_neg] at hsin_neg
      have hsin_pos' : 0 < Real.sin ψ₀ := by
        dsimp [ψ₀]; rw [Complex.sin_arg]; exact div_pos hw_im_pos (norm_pos_iff.mpr hw_ne)
      linarith
    have hψ₀_lt_pi2 : ψ₀ < Real.pi / 2 := (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos))
    have htan_lt : Real.tan ψ₀ < Real.tan φ := by
      have h1 : Real.tan ψ₀ = w.im / w.re := Complex.tan_arg w
      rw [h1, hw_im, hw_re, Real.tan_eq_sin_div_cos]
      rw [div_lt_div_iff₀ (by nlinarith) hcos_pos]
      nlinarith
    have hψ₀_lt_φ : ψ₀ < φ := by
      by_contra hge; push Not at hge
      have := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], hφ1⟩ ⟨by linarith [Real.pi_pos], hψ₀_lt_pi2⟩ hge
      linarith
    refine ⟨β - φ + ψ₀, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hxv, mul_assoc, unitDir_smul_pos hr]
    have hw_exp : unitDir w = Complex.exp ((ψ₀ : ℂ) * Complex.I) := by
      have ha0 : ang0 w = ψ₀ := by dsimp [ang0, ψ₀]; rw [ite_eq_left hψ₀_pos.le]
      rw [← ha0, exp_ang0_eq_unitDir hw_ne]
    unfold unitDir
    rw [norm_mul, norm_exp_mul_I, one_mul, mul_div_assoc]
    have hunit : w / (‖w‖ : ℂ) = Complex.exp ((ψ₀ : ℂ) * Complex.I) := hw_exp
    rw [hunit, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- A straight-line crossing-free planar graph embedded in `ℂ`. -/
structure StraightPlanarGraph where
  V : Finset ℂ
  G : SimpleGraph V
  no_vert_on_edge : ∀ (u v w : V), G.Adj u v → (w : ℂ) ∉ openSegment ℝ (u : ℂ) (v : ℂ)
  disj_edges : ∀ (u₁ v₁ u₂ v₂ : V), G.Adj u₁ v₁ → G.Adj u₂ v₂ →
    s(u₁, v₁) ≠ s(u₂, v₂) →
    Disjoint (openSegment ℝ (u₁ : ℂ) (v₁ : ℂ)) (openSegment ℝ (u₂ : ℂ) (v₂ : ℂ))

namespace StraightPlanarGraph

def SPDart (S : StraightPlanarGraph) : Type :=
  { p : S.V × S.V // S.G.Adj p.1 p.2 }

noncomputable instance instFintypeSPDart (S : StraightPlanarGraph) : Fintype (S.SPDart) := by
  classical
  dsimp [SPDart]
  infer_instance

lemma adj_ne_coe (S : StraightPlanarGraph) {u v : S.V} (h : S.G.Adj u v) :
    (v : ℂ) - (u : ℂ) ≠ 0 :=
  sub_ne_zero.mpr fun heq => S.G.ne_of_adj h (Subtype.ext heq.symm)

/-- Distinct neighbors of `v` lie on distinct rays from `v`. -/
lemma adj_ang0_inj (S : StraightPlanarGraph) (v : S.V) {w₁ w₂ : S.V}
    (h₁ : S.G.Adj v w₁) (h₂ : S.G.Adj v w₂)
    (heq : ang0 ((w₁ : ℂ) - (v : ℂ)) = ang0 ((w₂ : ℂ) - (v : ℂ))) : w₁ = w₂ := by
  have hne1 := S.adj_ne_coe h₁
  have hne2 := S.adj_ne_coe h₂
  have hu : unitDir ((w₁ : ℂ) - (v : ℂ)) = unitDir ((w₂ : ℂ) - (v : ℂ)) :=
    (ang0_eq_iff_unitDir_eq hne1 hne2).mp heq
  let a := ‖(w₁ : ℂ) - (v : ℂ)‖
  let b := ‖(w₂ : ℂ) - (v : ℂ)‖
  have ha : 0 < a := norm_pos_iff.mpr hne1
  have hb : 0 < b := norm_pos_iff.mpr hne2
  have h1 : (w₁ : ℂ) - (v : ℂ) = (a : ℂ) * unitDir ((w₁ : ℂ) - (v : ℂ)) := by
    dsimp [a, unitDir]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
  have h2 : (w₂ : ℂ) - (v : ℂ) = (b : ℂ) * unitDir ((w₁ : ℂ) - (v : ℂ)) := by
    rw [hu]; dsimp [b, unitDir]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne')]
  rcases lt_trichotomy a b with hlt | hab | hgt
  · exfalso
    apply S.no_vert_on_edge v w₂ w₁ h₂
    refine ⟨1 - a / b, a / b, sub_pos.mpr ((div_lt_one hb).mpr hlt), div_pos ha hb, by ring, ?_⟩
    have hbne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hcomb : (1 - a / b : ℝ) • (v : ℂ) + (a / b : ℝ) • (w₂ : ℂ) =
        (v : ℂ) + ((a / b : ℝ) : ℂ) * ((w₂ : ℂ) - (v : ℂ)) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hcomb, h2, Complex.ofReal_div]
    rw [show (a : ℂ) / (b : ℂ) * ((b : ℂ) * unitDir ((w₁ : ℂ) - (v : ℂ))) =
        (a : ℂ) * unitDir ((w₁ : ℂ) - (v : ℂ)) by field_simp]
    rw [← h1]; ring
  · apply Subtype.ext
    have : (w₁ : ℂ) - (v : ℂ) = (w₂ : ℂ) - (v : ℂ) := by rw [h1, h2, hab]
    exact sub_left_inj.mp this
  · exfalso
    apply S.no_vert_on_edge v w₁ w₂ h₁
    refine ⟨1 - b / a, b / a, sub_pos.mpr ((div_lt_one ha).mpr hgt), div_pos hb ha, by ring, ?_⟩
    have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hcomb : (1 - b / a : ℝ) • (v : ℂ) + (b / a : ℝ) • (w₁ : ℂ) =
        (v : ℂ) + ((b / a : ℝ) : ℂ) * ((w₁ : ℂ) - (v : ℂ)) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hcomb, h1, Complex.ofReal_div]
    rw [show (b : ℂ) / (a : ℂ) * ((a : ℂ) * unitDir ((w₁ : ℂ) - (v : ℂ))) =
        (b : ℂ) * unitDir ((w₁ : ℂ) - (v : ℂ)) by field_simp]
    rw [← h2]; ring

open scoped Classical in
noncomputable def nbrFinset (S : StraightPlanarGraph) (v : S.V) : Finset S.V :=
  S.G.neighborFinset v

noncomputable def deg (S : StraightPlanarGraph) (v : S.V) : ℕ :=
  (S.nbrFinset v).card

open scoped Classical in
noncomputable def nbrAngleSet (S : StraightPlanarGraph) (v : S.V) : Finset ℝ :=
  (S.nbrFinset v).image fun (w : S.V) => ang0 ((w : ℂ) - (v : ℂ))

open scoped Classical in
lemma card_nbrAngleSet (S : StraightPlanarGraph) (v : S.V) :
    (S.nbrAngleSet v).card = S.deg v := by
  dsimp only [nbrAngleSet, deg]
  refine Finset.card_image_of_injOn (f := fun (w : S.V) => ang0 ((w : ℂ) - (v : ℂ)))
    fun w₁ hw₁ w₂ hw₂ heq => ?_
  rw [Finset.mem_coe, nbrFinset, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
  exact S.adj_ang0_inj v hw₁ hw₂ heq

/-- Strictly increasing order embedding of the angles of neighbors of `v`. -/
noncomputable def nbrAngleEmb (S : StraightPlanarGraph) (v : S.V) : Fin (S.deg v) ↪o ℝ :=
  (S.nbrAngleSet v).orderEmbOfFin (S.card_nbrAngleSet v)

lemma exists_nbr_of_nbrAngleEmb (S : StraightPlanarGraph) (v : S.V) (j : Fin (S.deg v)) :
    ∃ w ∈ S.nbrFinset v, ang0 ((w : ℂ) - (v : ℂ)) = S.nbrAngleEmb v j := by
  classical
  have hmem : S.nbrAngleEmb v j ∈ S.nbrAngleSet v := Finset.orderEmbOfFin_mem _ _ j
  simpa [nbrAngleSet] using hmem

/-- Sorted bijection `Fin (deg v) ≃ {w // G.Adj v w}` ordered by `ang0 (w - v)`. -/
noncomputable def nbrSorted (S : StraightPlanarGraph) (v : S.V) :
    Fin (S.deg v) ≃ {w : S.V // S.G.Adj v w} := by
  classical
  let toNbr : Fin (S.deg v) → {w : S.V // S.G.Adj v w} := fun j =>
    ⟨Classical.choose (S.exists_nbr_of_nbrAngleEmb v j),
      (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Classical.choose_spec (S.exists_nbr_of_nbrAngleEmb v j)).1⟩
  have htoNbr_ang : ∀ j, ang0 ((toNbr j : ℂ) - (v : ℂ)) = S.nbrAngleEmb v j := fun j =>
    (Classical.choose_spec (S.exists_nbr_of_nbrAngleEmb v j)).2
  have hinj : Function.Injective toNbr := by
    intro j₁ j₂ h
    have hang : S.nbrAngleEmb v j₁ = S.nbrAngleEmb v j₂ := by
      rw [← htoNbr_ang j₁, ← htoNbr_ang j₂, h]
    exact (S.nbrAngleEmb v).injective hang
  have hcard : Fintype.card (Fin (S.deg v)) = Fintype.card {w : S.V // S.G.Adj v w} := by
    rw [Fintype.card_fin]
    dsimp only [deg, nbrFinset]
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩,
      fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact Equiv.ofBijective toNbr ((Fintype.bijective_iff_injective_and_card toNbr).mpr ⟨hinj, hcard⟩)

lemma nbrSorted_ang (S : StraightPlanarGraph) (v : S.V) (j : Fin (S.deg v)) :
    ang0 (((S.nbrSorted v j).1 : ℂ) - (v : ℂ)) = S.nbrAngleEmb v j := by
  dsimp only [nbrSorted, Equiv.ofBijective_apply]
  exact (Classical.choose_spec (S.exists_nbr_of_nbrAngleEmb v j)).2

lemma nbrSorted_strictMono (S : StraightPlanarGraph) (v : S.V) :
    StrictMono (fun j : Fin (S.deg v) => ang0 (((S.nbrSorted v j).1 : ℂ) - (v : ℂ))) := by
  intro a b hab
  dsimp only
  rw [S.nbrSorted_ang, S.nbrSorted_ang]
  exact (S.nbrAngleEmb v).strictMono hab

/-- Clockwise rotation of neighbors around vertex `v` (decreasing index mod `deg v`). -/
noncomputable def rotCW (S : StraightPlanarGraph) (v : S.V) :
    Equiv.Perm {w : S.V // S.G.Adj v w} :=
  let d := S.deg v
  let step : Equiv.Perm (Fin d) :=
    if hd : 0 < d then
      { toFun := fun j => ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hd⟩
        invFun := fun j => ⟨(j.1 + 1) % d, Nat.mod_lt _ hd⟩
        left_inv := fun j => by
          ext; dsimp
          have hj := j.2
          by_cases h0 : j.1 = 0
          · rw [h0]
            have h1 : (0 + d - 1) % d = d - 1 := by
              have : 0 + d - 1 = d - 1 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show d - 1 + 1 = d by omega, Nat.mod_self]
          · have h1 : (j.1 + d - 1) % d = j.1 - 1 := by
              have : j.1 + d - 1 = (j.1 - 1) + d := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj]
        right_inv := fun j => by
          ext; dsimp
          have hj := j.2
          by_cases hlt : j.1 + 1 < d
          · rw [Nat.mod_eq_of_lt hlt, show j.1 + 1 + d - 1 = j.1 + d by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · have heq : j.1 + 1 = d := by omega
            rw [heq, Nat.mod_self, show 0 + d - 1 = j.1 by omega, Nat.mod_eq_of_lt hj] }
    else Equiv.refl _
  (S.nbrSorted v).symm.trans (step.trans (S.nbrSorted v))

/-- The face-boundary permutation on darts: `u → v` maps to `v → rotCW v u`. -/
noncomputable def faceNext (S : StraightPlanarGraph) : Equiv.Perm (S.SPDart) where
  toFun d := ⟨(d.1.2, (S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).1),
    (S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).2⟩
  invFun d := ⟨(((S.rotCW d.1.1).symm ⟨d.1.2, d.2⟩).1, d.1.1),
    ((S.rotCW d.1.1).symm ⟨d.1.2, d.2⟩).2.symm⟩
  left_inv d := by
    apply Subtype.ext; apply Prod.ext
    · dsimp; exact congr_arg Subtype.val ((S.rotCW d.1.2).symm_apply_apply ⟨d.1.1, d.2.symm⟩)
    · rfl
  right_inv d := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · dsimp; exact congr_arg Subtype.val ((S.rotCW d.1.1).apply_symm_apply ⟨d.1.2, d.2⟩)

lemma faceNext_ne_self (S : StraightPlanarGraph) (d : S.SPDart) : S.faceNext d ≠ d := by
  intro h
  have hfst : d.1.2 = d.1.1 := congr_arg (fun x : S.SPDart => x.1.1) h
  exact S.G.ne_of_adj d.2 hfst.symm

/-- Clockwise interior angle swept from backward ray `v → u` to outgoing ray `v → rotCW v u`. -/
noncomputable def intAngle (S : StraightPlanarGraph) (d : S.SPDart) : ℝ :=
  let v := d.1.2
  let u := d.1.1
  let w := (S.rotCW v ⟨u, d.2.symm⟩).1
  let θb := ang0 ((u : ℂ) - (v : ℂ))
  let θo := ang0 ((w : ℂ) - (v : ℂ))
  if S.deg v ≤ 1 then 2 * Real.pi
  else if θo < θb then θb - θo
  else θb - θo + 2 * Real.pi

lemma intAngle_pos (S : StraightPlanarGraph) (d : S.SPDart) : 0 < S.intAngle d := by
  dsimp only [intAngle]
  split_ifs with h1 h2
  · positivity
  · linarith
  · have hm1 := ang0_mem_Ico ((d.1.1 : ℂ) - (d.1.2 : ℂ))
    have hm2 := ang0_mem_Ico (((S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).1 : ℂ) - (d.1.2 : ℂ))
    linarith [hm1.1, hm2.2]

lemma intAngle_le_two_pi (S : StraightPlanarGraph) (d : S.SPDart) :
    S.intAngle d ≤ 2 * Real.pi := by
  dsimp only [intAngle]
  split_ifs with h1 h2
  · exact le_rfl
  · have hm1 := ang0_mem_Ico ((d.1.1 : ℂ) - (d.1.2 : ℂ))
    have hm2 := ang0_mem_Ico (((S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).1 : ℂ) - (d.1.2 : ℂ))
    linarith [hm1.2, hm2.1]
  · linarith

lemma intAngle_coe_angle (S : StraightPlanarGraph) (d : S.SPDart) :
    ((ang0 ((d.1.1 : ℂ) - (d.1.2 : ℂ)) - S.intAngle d : ℝ) : Real.Angle) =
      ((ang0 (((S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).1 : ℂ) - (d.1.2 : ℂ)) : ℝ) : Real.Angle) := by
  dsimp only [intAngle]
  split_ifs with h1 h2
  · -- deg v ≤ 1, so rotCW v u = u
    have hdeg1 : S.deg d.1.2 = 1 := by
      have hpos : 0 < S.deg d.1.2 := by
        classical
        exact Finset.card_pos.mpr ⟨d.1.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr d.2.symm⟩
      omega
    have huniq : S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩ = ⟨d.1.1, d.2.symm⟩ := by
      apply (S.nbrSorted d.1.2).symm.injective
      apply Fin.ext
      have ha := ((S.nbrSorted d.1.2).symm (S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩)).2
      have hb := ((S.nbrSorted d.1.2).symm ⟨d.1.1, d.2.symm⟩).2
      omega
    rw [huniq, Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
  · congr 1; ring
  · have : ang0 ((d.1.1 : ℂ) - (d.1.2 : ℂ)) -
        (ang0 ((d.1.1 : ℂ) - (d.1.2 : ℂ)) -
          ang0 (((S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).1 : ℂ) - (d.1.2 : ℂ)) + 2 * Real.pi) =
        ang0 (((S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).1 : ℂ) - (d.1.2 : ℂ)) - 2 * Real.pi := by ring
    rw [this, Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]

open scoped Classical in
lemma sum_intAngle_at_vertex (S : StraightPlanarGraph) (v : S.V) (hv : 0 < S.deg v) :
    ∑ w : {w : S.V // S.G.Adj v w}, S.intAngle ⟨(w.1, v), w.2.symm⟩ = 2 * Real.pi := by
  -- Reindex along the sorted bijection nbrSorted v : Fin (deg v) ≃ {w // G.Adj v w}
  rw [← Equiv.sum_comp (S.nbrSorted v)]
  let d := S.deg v
  let θ : Fin d → ℝ := fun j => ang0 (((S.nbrSorted v j).1 : ℂ) - (v : ℂ))
  have hθ_mono : StrictMono θ := S.nbrSorted_strictMono v
  by_cases hd1 : d = 1
  · have hterm : ∀ j : Fin d, S.intAngle ⟨((S.nbrSorted v j).1, v), (S.nbrSorted v j).2.symm⟩ =
        2 * Real.pi := fun j => by
      dsimp only [intAngle]; rw [ite_eq_left (by omega)]
    simp [hterm]; exact hd1
  · have hd2 : 2 ≤ d := by omega
    have hrot : ∀ j : Fin d, S.rotCW v (S.nbrSorted v j) =
        S.nbrSorted v ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hv⟩ := fun j => by
      dsimp only [rotCW, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply, dite_eq_left hv]
      rfl
    have hterm : ∀ j : Fin d, S.intAngle ⟨((S.nbrSorted v j).1, v), (S.nbrSorted v j).2.symm⟩ =
        if j.1 = 0 then θ ⟨0, hv⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi
        else θ j - θ ⟨j.1 - 1, by omega⟩ := by
      intro j
      dsimp only [intAngle]
      rw [ite_eq_right (by omega : ¬(S.deg v ≤ 1)), hrot j]
      by_cases hj0 : j.1 = 0
      · have hprev : (⟨(j.1 + d - 1) % d, Nat.mod_lt _ hv⟩ : Fin d) = ⟨d - 1, by omega⟩ := by
          ext; dsimp; rw [hj0, show 0 + d - 1 = d - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have hj_eq : j = ⟨0, hv⟩ := Fin.ext hj0
        rw [hprev, hj_eq]
        have hlt : θ ⟨0, hv⟩ < θ ⟨d - 1, by omega⟩ := hθ_mono (show (⟨0, hv⟩ : Fin d) < ⟨d - 1, by omega⟩ by
          simp [Fin.lt_def]; omega)
        rw [ite_eq_right (by linarith), ite_eq_left rfl]
      · have hprev : (⟨(j.1 + d - 1) % d, Nat.mod_lt _ hv⟩ : Fin d) = ⟨j.1 - 1, by omega⟩ := by
          ext; dsimp
          have : j.1 + d - 1 = (j.1 - 1) + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprev]
        have hlt : θ ⟨j.1 - 1, by omega⟩ < θ j := hθ_mono (show (⟨j.1 - 1, by omega⟩ : Fin d) < j by
          simp [Fin.lt_def]; omega)
        rw [ite_eq_left hlt, ite_eq_right hj0]
    simp_rw [hterm]
    -- Telescoping sum on Fin d
    have htele : ∀ m (hm : m < d),
        ∑ j ∈ (Finset.range (m + 1)),
          (if h : j < d then
            if j = 0 then θ ⟨0, hv⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi
            else θ ⟨j, h⟩ - θ ⟨j - 1, by omega⟩
          else 0) = θ ⟨m, hm⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi := by
      intro m
      induction m with
      | zero =>
        intro hm
        simp [hm]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hm, ite_eq_right (Nat.succ_ne_zero m)]
        have : m + 1 - 1 = m := by omega
        simp only [this]
        ring
    have hfin := Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      if h : j < d then
        if j = 0 then θ ⟨0, hv⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi
        else θ ⟨j, h⟩ - θ ⟨j - 1, by omega⟩
      else 0) d
    have hconv : ∑ j : Fin d, (if j.1 = 0 then θ ⟨0, hv⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi
        else θ j - θ ⟨j.1 - 1, by omega⟩) =
        ∑ j ∈ Finset.range d, (if h : j < d then
          if j = 0 then θ ⟨0, hv⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi
          else θ ⟨j, h⟩ - θ ⟨j - 1, by omega⟩
        else 0) := by
      rw [← hfin]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    rw [hconv]
    have h1 := htele (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega] at h1
    rw [h1]
    ring

end StraightPlanarGraph

namespace StraightPlanarGraph

/-- Sum of interior angles over all darts equals `2π * (# non-isolated vertices)`. -/
lemma sum_intAngle_all (S : StraightPlanarGraph) :
    ∑ d : S.SPDart, S.intAngle d =
      2 * Real.pi * ((Finset.univ : Finset S.V).filter fun v => 0 < S.deg v).card := by
  classical
  let e : S.SPDart ≃ Σ v : S.V, {w : S.V // S.G.Adj v w} :=
    { toFun := fun d => ⟨d.1.2, ⟨d.1.1, d.2.symm⟩⟩
      invFun := fun x => ⟨(x.2.1, x.1), x.2.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
  have hinner : ∀ v : S.V,
      ∑ w : {w : S.V // S.G.Adj v w}, S.intAngle (e.symm ⟨v, w⟩) =
        if 0 < S.deg v then 2 * Real.pi else 0 := by
    intro v
    split_ifs with hv
    · exact S.sum_intAngle_at_vertex v hv
    · have hempty : IsEmpty {w : S.V // S.G.Adj v w} := by
        refine ⟨fun ⟨w, hw⟩ => hv ?_⟩
        exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw⟩
      simp
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma card_SPDart_eq_sum_deg (S : StraightPlanarGraph) :
    Fintype.card S.SPDart = ∑ v : S.V, S.deg v := by
  classical
  let e : S.SPDart ≃ Σ v : S.V, {w : S.V // S.G.Adj v w} :=
    { toFun := fun d => ⟨d.1.1, ⟨d.1.2, d.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only [deg, nbrFinset]
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ⟨fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩,
    fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- Period of the face orbit containing dart `d₀`. -/
noncomputable def facePeriod (S : StraightPlanarGraph) (d₀ : S.SPDart) : ℕ :=
  Function.minimalPeriod S.faceNext d₀

lemma facePeriod_pos (S : StraightPlanarGraph) (d₀ : S.SPDart) :
    0 < S.facePeriod d₀ := by
  dsimp only [facePeriod]
  have hmem : d₀ ∈ Function.periodicPts S.faceNext := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => S.faceNext^[n] d₀)
    have hstep : ∀ a b : ℕ, a < b → S.faceNext^[a] d₀ = S.faceNext^[b] d₀ →
        d₀ ∈ Function.periodicPts S.faceNext := by
      intro a b hab he
      refine ⟨b - a, by omega, ?_⟩
      apply (S.faceNext.injective.iterate a)
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, he]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hstep i j hlt heq
    · exact hstep j i hgt heq.symm
  exact Function.minimalPeriod_pos_of_mem_periodicPts hmem

lemma two_le_facePeriod (S : StraightPlanarGraph) (d₀ : S.SPDart) :
    2 ≤ S.facePeriod d₀ := by
  have hpos := S.facePeriod_pos d₀
  by_contra hlt; push Not at hlt
  have h1 : Function.minimalPeriod S.faceNext d₀ = 1 := by dsimp [facePeriod] at hlt hpos; omega
  have hfix : S.faceNext d₀ = d₀ := by
    have := Function.iterate_minimalPeriod (f := S.faceNext) (x := d₀)
    rw [h1, Function.iterate_one] at this
    exact this
  exact S.faceNext_ne_self d₀ hfix

noncomputable def faceDart (S : StraightPlanarGraph) (d₀ : S.SPDart)
    (i : Fin (S.facePeriod d₀)) : S.SPDart :=
  S.faceNext^[i.1] d₀

lemma faceDart_inj (S : StraightPlanarGraph) (d₀ : S.SPDart) :
    Function.Injective (S.faceDart d₀) := by
  intro i j hij
  by_contra hne
  have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  have hstep : ∀ a b : Fin (S.facePeriod d₀), a.1 < b.1 →
      S.faceNext^[a.1] d₀ = S.faceNext^[b.1] d₀ → False := by
    intro a b hab he
    have hper : Function.IsPeriodicPt S.faceNext (b.1 - a.1) d₀ := by
      change S.faceNext^[b.1 - a.1] d₀ = d₀
      apply (S.faceNext.injective.iterate a.1)
      rw [← Function.iterate_add_apply, show a.1 + (b.1 - a.1) = b.1 by omega, he]
    have hle := hper.minimalPeriod_le (by omega)
    have hb := b.2
    dsimp [facePeriod] at hb
    omega
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact hstep i j hlt hij
  · exact hstep j i hgt hij.symm

lemma faceDart_succ (S : StraightPlanarGraph) (d₀ : S.SPDart)
    (i : Fin (S.facePeriod d₀)) :
    S.faceNext (S.faceDart d₀ i) =
      S.faceDart d₀ ⟨(i.1 + 1) % S.facePeriod d₀, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩ := by
  dsimp only [faceDart, facePeriod]
  rw [← Function.iterate_succ_apply' S.faceNext i.1 d₀]
  exact (Function.iterate_mod_minimalPeriod_eq (f := S.faceNext) (x := d₀) (n := i.1 + 1)).symm

noncomputable def faceTurnSum (S : StraightPlanarGraph) (d₀ : S.SPDart) : ℝ :=
  ∑ i : Fin (S.facePeriod d₀), (Real.pi - S.intAngle (S.faceDart d₀ i))

lemma dart_same_dir_mem_sector (S : StraightPlanarGraph)
    {d₁ d₂ : S.SPDart} (hv : d₁.1.2 = d₂.1.2) (hne : d₁ ≠ d₂)
    {ψ₁ ψ₂ : ℝ}
    (h₁ : ψ₁ ∈ Set.Ioo (ang0 ((d₁.1.1 : ℂ) - (d₁.1.2 : ℂ)) - S.intAngle d₁)
      (ang0 ((d₁.1.1 : ℂ) - (d₁.1.2 : ℂ))))
    (h₂ : ψ₂ ∈ Set.Ioo (ang0 ((d₂.1.1 : ℂ) - (d₂.1.2 : ℂ)) - S.intAngle d₂)
      (ang0 ((d₂.1.1 : ℂ) - (d₂.1.2 : ℂ)))) :
    ((ψ₁ : ℝ) : Real.Angle) ≠ ((ψ₂ : ℝ) : Real.Angle) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let v := d₁.1.2
  have hu_ne : d₁.1.1 ≠ d₂.1.1 := fun hu => hne (Subtype.ext (Prod.ext hu hv))
  have hadj1 : S.G.Adj v d₁.1.1 := d₁.2.symm
  have hadj2 : S.G.Adj v d₂.1.1 := by dsimp only [v]; rw [hv]; exact d₂.2.symm
  have hd2 : 2 ≤ S.deg v := by
    classical
    have hsub : ({d₁.1.1, d₂.1.1} : Finset S.V) ⊆ S.nbrFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj1
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj2
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hu_ne] at this
    exact this
  let d := S.deg v
  have hdv : 0 < d := by omega
  let θ : Fin d → ℝ := fun j => ang0 (((S.nbrSorted v j).1 : ℂ) - (v : ℂ))
  have hθ_mono : StrictMono θ := S.nbrSorted_strictMono v
  let j₁ : Fin d := (S.nbrSorted v).symm ⟨d₁.1.1, hadj1⟩
  let j₂ : Fin d := (S.nbrSorted v).symm ⟨d₂.1.1, hadj2⟩
  have hj_ne : j₁ ≠ j₂ := fun h => hu_ne (congr_arg Subtype.val ((S.nbrSorted v).symm.injective h))
  -- Helper: normalize any angle in (θ j - intAngle, θ j) into [0, 2π)
  have hnorm_in : ∀ (d_ : S.SPDart) (hdv_ : d_.1.2 = v) (j : Fin d)
      (hj : S.nbrSorted v j = ⟨d_.1.1, hdv_ ▸ d_.2.symm⟩) (ψ : ℝ),
      ψ ∈ Set.Ioo (ang0 ((d_.1.1 : ℂ) - (d_.1.2 : ℂ)) - S.intAngle d_)
        (ang0 ((d_.1.1 : ℂ) - (d_.1.2 : ℂ))) →
      ∃ ψ' ∈ Set.Ico 0 (0 + 2 * Real.pi),
        ((ψ' : ℝ) : Real.Angle) = ((ψ : ℝ) : Real.Angle) ∧
        (if h0 : j.1 = 0 then ψ' < θ ⟨0, hdv⟩ ∨ θ ⟨d - 1, by omega⟩ < ψ'
         else θ ⟨j.1 - 1, by omega⟩ < ψ' ∧ ψ' < θ j) := by
    intro d_ hdv_ j hj ψ hψ
    have hθj : ang0 ((d_.1.1 : ℂ) - (d_.1.2 : ℂ)) = θ j := by
      have h1 : (S.nbrSorted v j).1 = d_.1.1 := congr_arg Subtype.val hj
      dsimp only [θ]; rw [h1, hdv_]
    have hrot : S.rotCW v ⟨d_.1.1, hdv_ ▸ d_.2.symm⟩ =
        S.nbrSorted v ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hdv⟩ := by
      rw [← hj]; dsimp only [rotCW, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply, dite_eq_left hdv]; rfl
    have hint : S.intAngle d_ =
        if j.1 = 0 then θ ⟨0, hdv⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi
        else θ j - θ ⟨j.1 - 1, by omega⟩ := by
      dsimp only [intAngle]
      have hdeg_not : ¬(S.deg d_.1.2 ≤ 1) := by rw [hdv_]; omega
      rw [ite_eq_right hdeg_not]
      have hrot' : (S.rotCW d_.1.2 ⟨d_.1.1, d_.2.symm⟩).1 =
          (S.nbrSorted v ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hdv⟩).1 := by
        rcases d_ with ⟨⟨u_, v_⟩, hadj_⟩
        dsimp at hdv_ hrot ⊢
        subst hdv_
        exact congr_arg Subtype.val hrot
      rw [hθj, hrot', hdv_]
      by_cases hj0 : j.1 = 0
      · have hprev : (⟨(j.1 + d - 1) % d, Nat.mod_lt _ hdv⟩ : Fin d) = ⟨d - 1, by omega⟩ := by
          ext; dsimp; rw [hj0, show 0 + d - 1 = d - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have hjeq : j = ⟨0, hdv⟩ := Fin.ext hj0
        rw [hprev, hjeq]
        have hlt : θ ⟨0, hdv⟩ < θ ⟨d - 1, by omega⟩ := hθ_mono (by simp [Fin.lt_def]; omega)
        rw [ite_eq_right (by linarith), ite_eq_left rfl]
      · have hprev : (⟨(j.1 + d - 1) % d, Nat.mod_lt _ hdv⟩ : Fin d) = ⟨j.1 - 1, by omega⟩ := by
          ext; dsimp
          have : j.1 + d - 1 = (j.1 - 1) + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprev]
        have hlt : θ ⟨j.1 - 1, by omega⟩ < θ j := hθ_mono (by simp [Fin.lt_def]; omega)
        rw [ite_eq_left hlt, ite_eq_right hj0]
    rw [hθj, hint] at hψ
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0] at hψ
      have hjeq : j = ⟨0, hdv⟩ := Fin.ext hj0
      rw [hjeq] at hψ
      have hθ0_mem := ang0_mem_Ico (((S.nbrSorted v ⟨0, hdv⟩).1 : ℂ) - (v : ℂ))
      have hθlast_mem := ang0_mem_Ico (((S.nbrSorted v ⟨d - 1, by omega⟩).1 : ℂ) - (v : ℂ))
      by_cases hψ0 : 0 ≤ ψ
      · refine ⟨ψ, ⟨hψ0, by linarith [hψ.2, hθ0_mem.2]⟩, rfl, ?_⟩
        rw [dite_eq_left hj0]; exact Or.inl hψ.2
      · refine ⟨ψ + 2 * Real.pi, ⟨by linarith [hψ.1, hθlast_mem.1], by linarith⟩, ?_, ?_⟩
        · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
        · rw [dite_eq_left hj0]; exact Or.inr (by linarith [hψ.1])
    · rw [ite_eq_right hj0] at hψ
      have hθp_mem := ang0_mem_Ico (((S.nbrSorted v ⟨j.1 - 1, by omega⟩).1 : ℂ) - (v : ℂ))
      have hθj_mem := ang0_mem_Ico (((S.nbrSorted v j).1 : ℂ) - (v : ℂ))
      refine ⟨ψ, ⟨by linarith [hψ.1, hθp_mem.1], by linarith [hψ.2, hθj_mem.2]⟩, rfl, ?_⟩
      rw [dite_eq_right hj0]
      exact ⟨by linarith [hψ.1], hψ.2⟩
  obtain ⟨ψ₁', hm₁, hang₁, hloc₁⟩ := hnorm_in d₁ rfl j₁ (Equiv.apply_symm_apply _ _) ψ₁ h₁
  obtain ⟨ψ₂', hm₂, hang₂, hloc₂⟩ := hnorm_in d₂ hv.symm j₂ (Equiv.apply_symm_apply _ _) ψ₂ h₂
  intro heq
  have hreal : ψ₁' = ψ₂' :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hm₁ hm₂).mp (hang₁.trans (heq.trans hang₂.symm))
  subst hreal
  -- Contradiction from disjointness of open intervals in [0, 2π)
  by_cases h10 : j₁.1 = 0 <;> by_cases h20 : j₂.1 = 0
  · exact hj_ne (Fin.ext (by omega))
  · rw [dite_eq_left h10] at hloc₁; rw [dite_eq_right h20] at hloc₂
    have hle1 : θ ⟨0, hdv⟩ ≤ θ ⟨j₂.1 - 1, by omega⟩ :=
      hθ_mono.monotone (by simp [Fin.le_def])
    have hle2 : θ j₂ ≤ θ ⟨d - 1, by omega⟩ :=
      hθ_mono.monotone (by simp [Fin.le_def]; omega)
    rcases hloc₁ with h | h <;> linarith [hloc₂.1, hloc₂.2]
  · rw [dite_eq_right h10] at hloc₁; rw [dite_eq_left h20] at hloc₂
    have hle1 : θ ⟨0, hdv⟩ ≤ θ ⟨j₁.1 - 1, by omega⟩ :=
      hθ_mono.monotone (by simp [Fin.le_def])
    have hle2 : θ j₁ ≤ θ ⟨d - 1, by omega⟩ :=
      hθ_mono.monotone (by simp [Fin.le_def]; omega)
    rcases hloc₂ with h | h <;> linarith [hloc₁.1, hloc₁.2]
  · rw [dite_eq_right h10] at hloc₁; rw [dite_eq_right h20] at hloc₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj_ne) with hlt | hgt
    · have hle : θ j₁ ≤ θ ⟨j₂.1 - 1, by omega⟩ :=
        hθ_mono.monotone (by simp [Fin.le_def]; omega)
      linarith [hloc₁.2, hloc₂.1]
    · have hle : θ j₂ ≤ θ ⟨j₁.1 - 1, by omega⟩ :=
        hθ_mono.monotone (by simp [Fin.le_def]; omega)
      linarith [hloc₂.2, hloc₁.1]

/-- Valid geometric offset parameters `(r, δ)` for building the simple offset polygon of any face
of `S : StraightPlanarGraph`. -/
structure OffsetParams (S : StraightPlanarGraph) where
  r : ℝ
  δ : ℝ
  hr_pos : 0 < r
  hδ_pos : 0 < δ
  hδ_lt_pi8 : δ < Real.pi / 8
  hr_vsep : ∀ u v : S.V, u ≠ v → 4 * r < ‖(u : ℂ) - (v : ℂ)‖
  hr_vseg : ∀ (u v w : S.V), S.G.Adj u v → w ≠ u → w ≠ v →
    2 * r < Metric.infDist (w : ℂ) (segment ℝ (u : ℂ) (v : ℂ))
  hδ_ang : ∀ d : S.SPDart, 4 * δ < S.intAngle d
  hδ_trunc : ∀ (u₁ v₁ u₂ v₂ : S.V), S.G.Adj u₁ v₁ → S.G.Adj u₂ v₂ →
    s(u₁, v₁) ≠ s(u₂, v₂) →
    ∀ x ∈ segment ℝ ((u₁ : ℂ) + (r : ℂ) * unitDir ((v₁ : ℂ) - (u₁ : ℂ)))
      ((v₁ : ℂ) - (r : ℂ) * unitDir ((v₁ : ℂ) - (u₁ : ℂ))),
    ∀ y ∈ segment ℝ ((u₂ : ℂ) + (r : ℂ) * unitDir ((v₂ : ℂ) - (u₂ : ℂ)))
      ((v₂ : ℂ) - (r : ℂ) * unitDir ((v₂ : ℂ) - (u₂ : ℂ))),
    4 * r * δ < ‖x - y‖

lemma exists_offsetParams (S : StraightPlanarGraph) : Nonempty (S.OffsetParams) := by
  classical
  -- Step 1: Choose r > 0 satisfying hr_vsep and hr_vseg
  have hr_ex : ∃ r > 0, (∀ u v : S.V, u ≠ v → 4 * r < ‖(u : ℂ) - (v : ℂ)‖) ∧
      (∀ u v w : S.V, S.G.Adj u v → w ≠ u → w ≠ v →
        2 * r < Metric.infDist (w : ℂ) (segment ℝ (u : ℂ) (v : ℂ))) := by
    let P1 := (Finset.univ : Finset (S.V × S.V)).filter fun p => p.1 ≠ p.2
    have h1 : ∃ r₁ > 0, ∀ u v : S.V, u ≠ v → 4 * r₁ < ‖(u : ℂ) - (v : ℂ)‖ := by
      by_cases hne : P1.Nonempty
      · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image P1 (fun p => ‖(p.1 : ℂ) - (p.2 : ℂ)‖ / 4) hne
        have hpos : 0 < ‖(p₀.1 : ℂ) - (p₀.2 : ℂ)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (Finset.mem_filter.mp hp₀).2 (Subtype.ext h))
        refine ⟨‖(p₀.1 : ℂ) - (p₀.2 : ℂ)‖ / 8, by linarith, fun u v huv => ?_⟩
        have := hmin (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
        linarith
      · refine ⟨1, zero_lt_one, fun u v huv => ?_⟩
        exfalso; exact hne ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
    let P2 := (Finset.univ : Finset (S.V × S.V × S.V)).filter fun t =>
      S.G.Adj t.1 t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1
    have h2 : ∃ r₂ > 0, ∀ u v w : S.V, S.G.Adj u v → w ≠ u → w ≠ v →
        2 * r₂ < Metric.infDist (w : ℂ) (segment ℝ (u : ℂ) (v : ℂ)) := by
      by_cases hne : P2.Nonempty
      · obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image P2
          (fun t => Metric.infDist (t.2.2 : ℂ) (segment ℝ (t.1 : ℂ) (t.2.1 : ℂ)) / 2) hne
        have hm0 := (Finset.mem_filter.mp ht₀).2
        have hnotmem : (t₀.2.2 : ℂ) ∉ segment ℝ (t₀.1 : ℂ) (t₀.2.1 : ℂ) := by
          intro hm
          rw [segment_eq_image'] at hm
          obtain ⟨s, ⟨hs0, hs1⟩, heq⟩ := hm
          rcases eq_or_lt_of_le hs0 with rfl | hs0'
          · simp at heq; exact hm0.2.1 heq.symm
          · rcases eq_or_lt_of_le hs1 with rfl | hs1'
            · simp at heq; exact hm0.2.2 heq.symm
            · apply S.no_vert_on_edge t₀.1 t₀.2.1 t₀.2.2 hm0.1
              refine ⟨1 - s, s, by linarith, hs0', by ring, ?_⟩
              rw [← heq]; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
        have hcomp : IsCompact (segment ℝ (t₀.1 : ℂ) (t₀.2.1 : ℂ)) := by
          rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
        have hpos : 0 < Metric.infDist (t₀.2.2 : ℂ) (segment ℝ (t₀.1 : ℂ) (t₀.2.1 : ℂ)) :=
          (hcomp.isClosed.notMem_iff_infDist_pos ⟨(t₀.1 : ℂ), left_mem_segment _ _ _⟩).mp hnotmem
        refine ⟨Metric.infDist (t₀.2.2 : ℂ) (segment ℝ (t₀.1 : ℂ) (t₀.2.1 : ℂ)) / 4, by linarith,
          fun u v w huv hwu hwv => ?_⟩
        have := hmin (u, v, w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hwu, hwv⟩)
        linarith
      · refine ⟨1, zero_lt_one, fun u v w huv hwu hwv => ?_⟩
        exfalso; exact hne ⟨(u, v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hwu, hwv⟩⟩
    obtain ⟨r₁, hr₁, h1'⟩ := h1
    obtain ⟨r₂, hr₂, h2'⟩ := h2
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun u v huv => ?_, fun u v w huv hwu hwv => ?_⟩
    · have := h1' u v huv; have : min r₁ r₂ ≤ r₁ := min_le_left _ _; linarith
    · have := h2' u v w huv hwu hwv; have : min r₁ r₂ ≤ r₂ := min_le_right _ _; linarith
  obtain ⟨r, hr_pos, hr_vsep, hr_vseg⟩ := hr_ex
  -- Step 2: Choose δ > 0 satisfying hδ_lt_pi8, hδ_ang, and hδ_trunc
  have hδ1 : ∃ δ₁ > 0, ∀ d : S.SPDart, 4 * δ₁ < S.intAngle d := by
    by_cases hne : (Finset.univ : Finset S.SPDart).Nonempty
    · obtain ⟨d₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun d => S.intAngle d / 4) hne
      refine ⟨S.intAngle d₀ / 8, by linarith [S.intAngle_pos d₀], fun d => ?_⟩
      have := hmin d (Finset.mem_univ d); linarith [S.intAngle_pos d₀]
    · refine ⟨1, zero_lt_one, fun d => ?_⟩
      exfalso; exact hne ⟨d, Finset.mem_univ d⟩
  -- For distinct edges, truncated segments are compact and disjoint, so have positive separation
  let truncSeg : S.V → S.V → Set ℂ := fun u v =>
    segment ℝ ((u : ℂ) + (r : ℂ) * unitDir ((v : ℂ) - (u : ℂ)))
      ((v : ℂ) - (r : ℂ) * unitDir ((v : ℂ) - (u : ℂ)))
  have htrunc_sub_open : ∀ u v : S.V, S.G.Adj u v →
      truncSeg u v ⊆ openSegment ℝ (u : ℂ) (v : ℂ) := by
    intro u v huv x hx
    have hne := S.adj_ne_coe huv
    have hL : 4 * r < ‖(v : ℂ) - (u : ℂ)‖ := hr_vsep v u (S.G.ne_of_adj huv).symm
    have hLpos : 0 < ‖(v : ℂ) - (u : ℂ)‖ := by linarith
    dsimp only [truncSeg] at hx
    rw [segment_eq_image'] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    let α := (r + t * (‖(v : ℂ) - (u : ℂ)‖ - 2 * r)) / ‖(v : ℂ) - (u : ℂ)‖
    have hα0 : 0 < α := div_pos (by nlinarith) hLpos
    have hα1 : α < 1 := (div_lt_one hLpos).mpr (by nlinarith)
    refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
    have hv_eq : (v : ℂ) - (u : ℂ) = (‖(v : ℂ) - (u : ℂ)‖ : ℂ) * unitDir ((v : ℂ) - (u : ℂ)) := by
      unfold unitDir; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hLpos.ne')]
    have hLne : (‖(v : ℂ) - (u : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLpos.ne'
    have hcomb : (1 - α : ℝ) • (u : ℂ) + α • (v : ℂ) =
        (u : ℂ) + (α : ℂ) * ((v : ℂ) - (u : ℂ)) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hcomb]
    conv_lhs => rw [hv_eq]
    dsimp only [α]
    rw [Complex.ofReal_div]
    rw [show ((r + t * (‖(v : ℂ) - (u : ℂ)‖ - 2 * r) : ℝ) : ℂ) / (‖(v : ℂ) - (u : ℂ)‖ : ℂ) *
        ((‖(v : ℂ) - (u : ℂ)‖ : ℂ) * unitDir ((v : ℂ) - (u : ℂ))) =
        ((r + t * (‖(v : ℂ) - (u : ℂ)‖ - 2 * r) : ℝ) : ℂ) * unitDir ((v : ℂ) - (u : ℂ)) by
      field_simp]
    simp only [Complex.real_smul]
    have hdiff : ((v : ℂ) - (r : ℂ) * unitDir ((v : ℂ) - (u : ℂ))) -
        ((u : ℂ) + (r : ℂ) * unitDir ((v : ℂ) - (u : ℂ))) =
        ((‖(v : ℂ) - (u : ℂ)‖ - 2 * r : ℝ) : ℂ) * unitDir ((v : ℂ) - (u : ℂ)) := by
      push_cast; linear_combination hv_eq
    rw [hdiff]; push_cast; ring
  have htrunc_sep : ∀ u₁ v₁ u₂ v₂ : S.V, S.G.Adj u₁ v₁ → S.G.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) →
      ∃ d > 0, ∀ x ∈ truncSeg u₁ v₁, ∀ y ∈ truncSeg u₂ v₂, d ≤ ‖x - y‖ := by
    intro u₁ v₁ u₂ v₂ h1 h2 hne
    have hc1 : IsCompact (truncSeg u₁ v₁) := by
      dsimp only [truncSeg]; rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
    have hc2 : IsCompact (truncSeg u₂ v₂) := by
      dsimp only [truncSeg]; rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
    have hne1 : (truncSeg u₁ v₁).Nonempty := ⟨_, left_mem_segment _ _ _⟩
    have hne2 : (truncSeg u₂ v₂).Nonempty := ⟨_, left_mem_segment _ _ _⟩
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := (hc1.prod hc2).exists_isMinOn (hne1.prod hne2)
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).continuousOn
    have hdisj := S.disj_edges u₁ v₁ u₂ v₂ h1 h2 hne
    have hx_ne_y : x₀ ≠ y₀ := by
      intro h
      have hx₀' := htrunc_sub_open u₁ v₁ h1 hx₀
      have hy₀' := htrunc_sub_open u₂ v₂ h2 hy₀
      rw [← h] at hy₀'
      exact Set.disjoint_left.mp hdisj hx₀' hy₀'
    refine ⟨‖x₀ - y₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne_y), fun x hx y hy => ?_⟩
    simpa using hmin (show (x, y) ∈ truncSeg u₁ v₁ ×ˢ truncSeg u₂ v₂ from ⟨hx, hy⟩)
  let Qpairs := (Finset.univ : Finset (S.SPDart × S.SPDart)).filter fun p =>
    s(p.1.1.1, p.1.1.2) ≠ s(p.2.1.1, p.2.1.2)
  have hδ2 : ∃ δ₂ > 0, ∀ u₁ v₁ u₂ v₂ : S.V, S.G.Adj u₁ v₁ → S.G.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ x ∈ truncSeg u₁ v₁, ∀ y ∈ truncSeg u₂ v₂, 4 * r * δ₂ < ‖x - y‖ := by
    by_cases hne : Qpairs.Nonempty
    · let sepFn : S.SPDart × S.SPDart → ℝ := fun p =>
        if h : s(p.1.1.1, p.1.1.2) ≠ s(p.2.1.1, p.2.1.2) then
          Classical.choose (htrunc_sep p.1.1.1 p.1.1.2 p.2.1.1 p.2.1.2 p.1.2 p.2.2 h)
        else 1
      have hsep_pos : ∀ p ∈ Qpairs, 0 < sepFn p := fun p hp => by
        have h := (Finset.mem_filter.mp hp).2
        dsimp only [sepFn]; rw [dite_eq_left h]
        exact (Classical.choose_spec (htrunc_sep _ _ _ _ p.1.2 p.2.2 h)).1
      obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image Qpairs sepFn hne
      have hpos0 : 0 < sepFn p₀ := hsep_pos p₀ hp₀
      refine ⟨sepFn p₀ / (8 * r), by positivity, fun u₁ v₁ u₂ v₂ h1 h2 hneq x hx y hy => ?_⟩
      let p : S.SPDart × S.SPDart := (⟨(u₁, v₁), h1⟩, ⟨(u₂, v₂), h2⟩)
      have hp : p ∈ Qpairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩
      have hle1 : sepFn p₀ ≤ sepFn p := hmin p hp
      have hle2 : sepFn p ≤ ‖x - y‖ := by
        dsimp only [sepFn, p]; rw [dite_eq_left hneq]
        exact (Classical.choose_spec (htrunc_sep _ _ _ _ h1 h2 hneq)).2 x hx y hy
      have hmul : 4 * r * (sepFn p₀ / (8 * r)) = sepFn p₀ / 2 := by
        have hrne : r ≠ 0 := hr_pos.ne'; field_simp; ring
      linarith
    · refine ⟨1, zero_lt_one, fun u₁ v₁ u₂ v₂ h1 h2 hneq _ _ _ _ => ?_⟩
      exfalso; exact hne ⟨(⟨(u₁, v₁), h1⟩, ⟨(u₂, v₂), h2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩⟩
  obtain ⟨δ₁, hδ₁, h1'⟩ := hδ1
  obtain ⟨δ₂, hδ₂, h2'⟩ := hδ2
  let δ := min (Real.pi / 16) (min δ₁ δ₂)
  refine ⟨⟨r, δ, hr_pos, lt_min (by positivity) (lt_min hδ₁ hδ₂), ?_, hr_vsep, hr_vseg, ?_, ?_⟩⟩
  · have : δ ≤ Real.pi / 16 := min_le_left _ _; linarith [Real.pi_pos]
  · intro d; have := h1' d; have : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _); linarith
  · intro u₁ v₁ u₂ v₂ h1 h2 hneq x hx y hy
    have := h2' u₁ v₁ u₂ v₂ h1 h2 hneq x hx y hy
    have hle : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith

end StraightPlanarGraph

namespace StraightPlanarGraph

lemma ang0_neg_coe_angle {z : ℂ} (hz : z ≠ 0) :
    ((ang0 (-z) : ℝ) : Real.Angle) = ((ang0 z + Real.pi : ℝ) : Real.Angle) := by
  rw [ang0_coe_angle, Real.Angle.coe_add, ang0_coe_angle]
  exact Complex.arg_neg_coe_angle hz

lemma exp_eq_exp_of_coe_angle_eq {a b : ℝ}
    (h : ((a : ℝ) : Real.Angle) = ((b : ℝ) : Real.Angle)) :
    Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
  have hcos : Real.cos a = Real.cos b := by
    have := congr_arg Real.Angle.cos h
    simpa [Real.Angle.cos_coe] using this
  have hsin : Real.sin a = Real.sin b := by
    have := congr_arg Real.Angle.sin h
    simpa [Real.Angle.sin_coe] using this
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]

lemma coe_angle_eq_of_exp_eq {a b : ℝ}
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    ((a : ℝ) : Real.Angle) = ((b : ℝ) : Real.Angle) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I] at h
  have hre := congr_arg Complex.re h
  have him := congr_arg Complex.im h
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add] at hre him
  exact Real.Angle.cos_sin_inj hre him

lemma norm_exp_sub_one_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi) :
    ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ ≤ δ := by
  have hsin : ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (δ / 2) := by
    have he : Complex.exp ((δ : ℂ) * Complex.I) - 1 =
        Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : ((δ / 2 : ℝ) : ℂ) * Complex.I + ((δ / 2 : ℝ) : ℂ) * Complex.I =
          (δ : ℂ) * Complex.I := by push_cast; ring
      have h2 : ((δ / 2 : ℝ) : ℂ) * Complex.I + ((-(δ / 2) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [h1, h2, Complex.exp_zero]
    have hdiff : Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.sin (δ / 2) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [he, hdiff, norm_mul, norm_exp_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg]
    have : 0 ≤ Real.sin (δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  rw [hsin]
  have := Real.sin_le (show 0 ≤ δ / 2 by linarith)
  linarith

/-- Vertex `(5 * i + m)` of the simple offset polygon tracing the face orbit of `d₀`. -/
noncomputable def offVert {S : StraightPlanarGraph} (O : S.OffsetParams) (d₀ : S.SPDart)
    (idx : Fin (5 * S.facePeriod d₀)) : ℂ :=
  let k := S.facePeriod d₀
  let i : Fin k := ⟨idx.1 / 5, by have := idx.2; omega⟩
  let m : ℕ := idx.1 % 5
  let d := S.faceDart d₀ i
  let v := d.1.2
  let θb := ang0 ((d.1.1 : ℂ) - (v : ℂ))
  let φ := (S.intAngle d - 2 * O.δ) / 4
  (v : ℂ) + (O.r : ℂ) * Complex.exp (((θb - O.δ - (m : ℝ) * φ : ℝ) : ℂ) * Complex.I)

/-- Geometric properties of `offVert O d₀` and its dart segments. -/
lemma offVert_dart_props (S : StraightPlanarGraph) (O : S.OffsetParams) (d₀ : S.SPDart) :
    let k := S.facePeriod d₀
    let N := 5 * k
    let q : Fin N → ℂ := S.offVert O d₀
    let dartOf : Fin k → S.SPDart := S.faceDart d₀
    (∀ idx : Fin N, ‖q idx - ((dartOf ⟨idx.1 / 5, by have := idx.2; omega⟩).1.2 : ℂ)‖ = O.r) ∧
    (∀ (idx : Fin N) (w : S.V), O.r ≤ ‖q idx - (w : ℂ)‖) ∧
    Function.Injective q ∧
    (∀ i : Fin k,
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by have := S.facePeriod_pos d₀; omega)⟩ -
          q ⟨5 * i.1 + 4, by have := i.2; omega⟩ =
        ((‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ : ℝ) : ℂ) *
          Complex.exp ((θo : ℂ) * Complex.I)) ∧
    (∀ (i : Fin k) (x : ℂ),
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      x ∈ openSegment ℝ (q ⟨5 * i.1 + 4, by have := i.2; omega⟩)
            (q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by have := S.facePeriod_pos d₀; omega)⟩) →
        (∀ w : S.V, O.r < ‖x - (w : ℂ)‖) ∧
        ((x - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I)).im = O.r * Real.sin O.δ ∧
        ∃ y ∈ segment ℝ ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))
                        ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))),
          ‖x - y‖ ≤ O.r * O.δ) := by
  let k := S.facePeriod d₀
  have hk2 : 2 ≤ k := S.two_le_facePeriod d₀
  have hkpos : 0 < k := by omega
  let N := 5 * k
  have hN3 : 3 ≤ N := by dsimp [N]; omega
  let q : Fin N → ℂ := S.offVert O d₀
  let dartOf : Fin k → S.SPDart := S.faceDart d₀
  let θbOf : Fin k → ℝ := fun i => ang0 (((dartOf i).1.1 : ℂ) - ((dartOf i).1.2 : ℂ))
  let φOf : Fin k → ℝ := fun i => (S.intAngle (dartOf i) - 2 * O.δ) / 4
  have hφ_pos : ∀ i : Fin k, 0 < φOf i := fun i => by
    dsimp only [φOf]; linarith [O.hδ_ang (dartOf i), O.hδ_pos]
  have hφ_lt_pi2 : ∀ i : Fin k, φOf i < Real.pi / 2 := fun i => by
    dsimp only [φOf]; linarith [S.intAngle_le_two_pi (dartOf i), O.hδ_pos]
  -- Properties of vertices q idx
  have hq_dist : ∀ idx : Fin N,
      ‖q idx - ((dartOf ⟨idx.1 / 5, by have := idx.2; omega⟩).1.2 : ℂ)‖ = O.r := by
    intro idx
    dsimp only [q, offVert, dartOf]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg O.hr_pos.le,
      norm_exp_mul_I, mul_one]
  have hq_dist_ge : ∀ (idx : Fin N) (w : S.V), O.r ≤ ‖q idx - (w : ℂ)‖ := by
    intro idx w
    let v := (dartOf ⟨idx.1 / 5, by have := idx.2; omega⟩).1.2
    by_cases hvw : v = w
    · rw [← hvw]; exact (hq_dist idx).ge
    · have hsep := O.hr_vsep v w hvw
      have hd := hq_dist idx
      have htri : ‖(v : ℂ) - (w : ℂ)‖ ≤ ‖q idx - (v : ℂ)‖ + ‖q idx - (w : ℂ)‖ := by
        have : (v : ℂ) - (w : ℂ) = -(q idx - (v : ℂ)) + (q idx - (w : ℂ)) := by ring
        rw [this]
        calc ‖-(q idx - (v : ℂ)) + (q idx - (w : ℂ))‖
            ≤ ‖-(q idx - (v : ℂ))‖ + ‖q idx - (w : ℂ)‖ := norm_add_le _ _
          _ = ‖q idx - (v : ℂ)‖ + ‖q idx - (w : ℂ)‖ := by rw [norm_neg]
      linarith [O.hr_pos]
  -- Injectivity of q
  have hq_inj : Function.Injective q := by
    intro a b hab
    let ia : Fin k := ⟨a.1 / 5, by have := a.2; omega⟩
    let ib : Fin k := ⟨b.1 / 5, by have := b.2; omega⟩
    let va := (dartOf ia).1.2
    let vb := (dartOf ib).1.2
    have hv_eq : va = vb := by
      by_contra hne
      have hsep := O.hr_vsep va vb hne
      have hda := hq_dist a
      have hdb := hq_dist b
      have htri : ‖(va : ℂ) - (vb : ℂ)‖ ≤ ‖q a - (va : ℂ)‖ + ‖q b - (vb : ℂ)‖ := by
        have : (va : ℂ) - (vb : ℂ) = -(q a - (va : ℂ)) + (q b - (vb : ℂ)) := by
          linear_combination hab
        rw [this]
        calc ‖-(q a - (va : ℂ)) + (q b - (vb : ℂ))‖
            ≤ ‖-(q a - (va : ℂ))‖ + ‖q b - (vb : ℂ)‖ := norm_add_le _ _
          _ = ‖q a - (va : ℂ)‖ + ‖q b - (vb : ℂ)‖ := by rw [norm_neg]
      linarith [O.hr_pos]
    have hexp_eq : Complex.exp (((θbOf ia - O.δ - (a.1 % 5 : ℕ) * φOf ia : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((θbOf ib - O.δ - (b.1 % 5 : ℕ) * φOf ib : ℝ) : ℂ) * Complex.I) := by
      have hsub : q a - (va : ℂ) = q b - (vb : ℂ) := by rw [hab, hv_eq]
      dsimp only [q, offVert, va, vb, ia, ib, dartOf, θbOf, φOf] at hsub
      simp only [add_sub_cancel_left] at hsub
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr O.hr_pos.ne') hsub
    have hang_eq := coe_angle_eq_of_exp_eq hexp_eq
    have hi_eq : ia = ib := by
      by_contra hne
      have hd_ne : dartOf ia ≠ dartOf ib := fun h => hne (S.faceDart_inj d₀ h)
      have hma : θbOf ia - O.δ - (a.1 % 5 : ℕ) * φOf ia ∈
          Set.Ioo (θbOf ia - S.intAngle (dartOf ia)) (θbOf ia) := by
        have hm4 : ((a.1 % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show a.1 % 5 ≤ 4 by omega)
        have h4φ : 4 * φOf ia = S.intAngle (dartOf ia) - 2 * O.δ := by dsimp [φOf]; ring
        constructor
        · nlinarith [hφ_pos ia, O.hδ_pos]
        · nlinarith [hφ_pos ia, O.hδ_pos, Nat.cast_nonneg (α := ℝ) (a.1 % 5)]
      have hmb : θbOf ib - O.δ - (b.1 % 5 : ℕ) * φOf ib ∈
          Set.Ioo (θbOf ib - S.intAngle (dartOf ib)) (θbOf ib) := by
        have hm4 : ((b.1 % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show b.1 % 5 ≤ 4 by omega)
        have h4φ : 4 * φOf ib = S.intAngle (dartOf ib) - 2 * O.δ := by dsimp [φOf]; ring
        constructor
        · nlinarith [hφ_pos ib, O.hδ_pos]
        · nlinarith [hφ_pos ib, O.hδ_pos, Nat.cast_nonneg (α := ℝ) (b.1 % 5)]
      exact S.dart_same_dir_mem_sector hv_eq hd_ne hma hmb hang_eq
    rw [hi_eq] at hang_eq
    have hdiff0 : ((((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib : ℝ) : Real.Angle) = 0 := by
      have hsub := sub_eq_zero.mpr hang_eq
      rw [← Real.Angle.coe_sub] at hsub
      convert hsub using 2; ring
    have hmem : ((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib ∈ Set.Ioo (-2 * Real.pi) (2 * Real.pi) := by
      have ha4 : ((a.1 % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show a.1 % 5 ≤ 4 by omega)
      have hb4 : ((b.1 % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show b.1 % 5 ≤ 4 by omega)
      have ha0 : (0 : ℝ) ≤ (a.1 % 5 : ℕ) := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ (b.1 % 5 : ℕ) := Nat.cast_nonneg _
      have h4φ : 4 * φOf ib < 2 * Real.pi := by linarith [hφ_lt_pi2 ib]
      constructor <;> nlinarith [hφ_pos ib]
    have hzero : ((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib = 0 := by
      have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
      have h1 : ((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib + 2 * Real.pi ∈
          Set.Ico 0 (0 + 2 * Real.pi) ∨
          ((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib ∈ Set.Ico 0 (0 + 2 * Real.pi) := by
        rcases lt_or_ge (((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib) 0 with hlt | hge
        · left; exact ⟨by linarith [hmem.1], by linarith⟩
        · right; exact ⟨hge, by linarith [hmem.2]⟩
      rcases h1 with hlt | hge
      · have heq' : ((((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib + 2 * Real.pi : ℝ) : Real.Angle) =
            ((0 : ℝ) : Real.Angle) := by
          rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]; exact hdiff0
        have h0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico hlt ⟨le_rfl, by linarith [Real.pi_pos]⟩).mp heq'
        linarith [hmem.1]
      · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hge ⟨le_rfl, by linarith [Real.pi_pos]⟩).mp hdiff0
    have hmod_real : ((b.1 % 5 : ℕ) : ℝ) = ((a.1 % 5 : ℕ) : ℝ) := by
      have := (mul_eq_zero.mp hzero).resolve_right (hφ_pos ib).ne'
      linarith
    have hmod_eq : a.1 % 5 = b.1 % 5 := (Nat.cast_injective hmod_real).symm
    have hdiv_eq : a.1 / 5 = b.1 / 5 := congr_arg Fin.val hi_eq
    exact Fin.ext (by omega)
  -- Helper for dart edges: q (5*i + 4) to q (5*((i+1)%k) + 0)
  have hq_dart_start : ∀ i : Fin k,
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩ =
        (dn.1.1 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) := by
    intro i
    let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
    have hdn : dn = S.faceNext (dartOf i) := (S.faceDart_succ d₀ i).symm
    have hv_eq : dn.1.1 = (dartOf i).1.2 := by rw [hdn]; rfl
    have hw_eq : dn.1.2 = (S.rotCW (dartOf i).1.2 ⟨(dartOf i).1.1, (dartOf i).2.symm⟩).1 := by
      rw [hdn]; rfl
    have hang : ((θbOf i - O.δ - (4 : ℝ) * φOf i : ℝ) : Real.Angle) =
        ((ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) + O.δ : ℝ) : Real.Angle) := by
      have h1 : θbOf i - O.δ - 4 * φOf i = θbOf i - S.intAngle (dartOf i) + O.δ := by
        dsimp [φOf]; ring
      rw [h1, Real.Angle.coe_add, Real.Angle.coe_add, hv_eq, hw_eq]
      congr 1
      exact S.intAngle_coe_angle (dartOf i)
    dsimp only [q, offVert]
    have hdiv : (5 * i.1 + 4) / 5 = i.1 := by omega
    have hmod : (5 * i.1 + 4) % 5 = 4 := by omega
    have hi_eq : (⟨(5 * i.1 + 4) / 5, by have := i.2; omega⟩ : Fin k) = i := Fin.ext hdiv
    simp only [hi_eq, hmod, Nat.cast_ofNat]
    dsimp only [θbOf, φOf, dartOf, dn] at hang
    rw [hv_eq] at hang
    rw [hv_eq]
    congr 2
    exact exp_eq_exp_of_coe_angle_eq hang
  have hq_dart_end : ∀ i : Fin k,
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by omega)⟩ =
        (dn.1.2 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I) := by
    intro i
    let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
    have hidx_div : (((5 * i.1 + 4) + 1) % N) / 5 = (i.1 + 1) % k := by
      dsimp only [N]
      have hi2 := i.2
      by_cases hlt : i.1 + 1 < k
      · rw [Nat.mod_eq_of_lt (by omega : 5 * i.1 + 4 + 1 < 5 * k), Nat.mod_eq_of_lt hlt]; omega
      · have heq : i.1 + 1 = k := by omega
        have h1 : 5 * i.1 + 4 + 1 = 5 * k := by omega
        rw [h1, Nat.mod_self, heq, Nat.mod_self]
    have hidx_mod : (((5 * i.1 + 4) + 1) % N) % 5 = 0 := by
      dsimp only [N]
      have hi2 := i.2
      by_cases hlt : i.1 + 1 < k
      · rw [Nat.mod_eq_of_lt (by omega : 5 * i.1 + 4 + 1 < 5 * k)]; omega
      · have h1 : 5 * i.1 + 4 + 1 = 5 * k := by omega
        rw [h1, Nat.mod_self]
    have hi_eq : (⟨(((5 * i.1 + 4) + 1) % N) / 5, by
        have := Nat.mod_lt ((5 * i.1 + 4) + 1) (by omega : 0 < N); omega⟩ : Fin k) =
        ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩ := Fin.ext hidx_div
    dsimp only [q, offVert]
    simp only [hi_eq, hidx_mod, Nat.cast_zero, zero_mul, sub_zero]
    congr 2
    apply exp_eq_exp_of_coe_angle_eq
    have hneg : ((dn.1.1 : ℂ) - (dn.1.2 : ℂ)) = -((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) := by ring
    rw [hneg, Real.Angle.coe_sub, Real.Angle.coe_sub, ang0_neg_coe_angle (S.adj_ne_coe dn.2)]
  -- Exact geometry of dart segment i (index 5*i + 4 -> next)
  have hdart_seg_diff : ∀ i : Fin k,
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by omega)⟩ -
          q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩ =
        ((‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ : ℝ) : ℂ) *
          Complex.exp ((θo : ℂ) * Complex.I) := by
    intro i
    rw [hq_dart_end i, hq_dart_start i]
    let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
    let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
    have hne := S.adj_ne_coe dn.2
    have hedge : (dn.1.2 : ℂ) - (dn.1.1 : ℂ) =
        (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℂ) * Complex.exp ((θo : ℂ) * Complex.I) := by
      rw [exp_ang0_eq_unitDir hne]; unfold unitDir
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))]
    have hexp_diff : Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) =
        ((-2 * Real.cos O.δ : ℝ) : ℂ) * Complex.exp ((θo : ℂ) * Complex.I) := by
      have h1 : Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θo : ℂ) * Complex.I) * (-Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I)) := by
        have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
        rw [show -Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((Real.pi : ℂ) * Complex.I) * Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) by
          rw [hpi]; ring]
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θo : ℂ) * Complex.I) * Complex.exp ((O.δ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1, h2, ← mul_sub]
      have h3 : -Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) - Complex.exp ((O.δ : ℂ) * Complex.I) =
          ((-2 * Real.cos O.δ : ℝ) : ℂ) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [h3]; ring
    calc ((dn.1.2 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I)) -
          ((dn.1.1 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I))
        = ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) + (O.r : ℂ) *
            (Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I)) := by ring
      _ = (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℂ) * Complex.exp ((θo : ℂ) * Complex.I) +
          (O.r : ℂ) * (((-2 * Real.cos O.δ : ℝ) : ℂ) * Complex.exp ((θo : ℂ) * Complex.I)) := by
            conv_lhs => rw [hedge, hexp_diff]
      _ = ((‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ : ℝ) : ℂ) *
            Complex.exp ((θo : ℂ) * Complex.I) := by push_cast; ring
  have hdart_seg_props : ∀ (i : Fin k) (x : ℂ),
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      x ∈ openSegment ℝ (q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩)
        (q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by omega)⟩) →
      (∀ w : S.V, O.r < ‖x - (w : ℂ)‖) ∧
      ((x - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I)).im = O.r * Real.sin O.δ ∧
      ∃ y ∈ segment ℝ ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))
        ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))),
        ‖x - y‖ ≤ O.r * O.δ := by
    intro i x
    dsimp only
    intro hx
    let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
    let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
    have hne := S.adj_ne_coe dn.2
    have hL : 4 * O.r < ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ := O.hr_vsep dn.1.2 dn.1.1 (S.G.ne_of_adj dn.2).symm
    obtain ⟨a, b, ha, hb, hab, hx_eq⟩ := hx
    have hx_form : x = q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩ +
        (b : ℂ) * (q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by omega)⟩ -
          q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩) := by
      have ha' : a = 1 - b := by linarith
      rw [← hx_eq, ha']; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    -- Compute (x - dn.1.1) * exp(-θo * I)
    have hrot : (x - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) =
        ((O.r * Real.cos O.δ + b * (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ) : ℝ) : ℂ) +
        ((O.r * Real.sin O.δ : ℝ) : ℂ) * Complex.I := by
      rw [hx_form, hdart_seg_diff i, hq_dart_start i]
      have he1 : Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) = Complex.exp ((O.δ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp ((θo : ℂ) * Complex.I) *
          Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      have hsplit : ((dn.1.1 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) +
          (b : ℂ) * (((‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ : ℝ) : ℂ) *
            Complex.exp ((θo : ℂ) * Complex.I)) - (dn.1.1 : ℂ)) *
            Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) =
          (O.r : ℂ) * (Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-θo : ℝ) : ℂ) * Complex.I)) +
          (b : ℂ) * ((‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ : ℝ) : ℂ) *
            (Complex.exp ((θo : ℂ) * Complex.I) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I)) := by ring
      rw [hsplit, he1, he2, mul_one, Complex.exp_mul_I]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    -- Construct nearby point y on truncated segment
    let y : ℂ := a • ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))) +
        b • ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))
    have hy_mem : y ∈ segment ℝ ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))
        ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))) :=
      ⟨a, b, ha.le, hb.le, hab, rfl⟩
    have hxy_le : ‖x - y‖ ≤ O.r * O.δ := by
      have h1 : ‖q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩ -
          ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))‖ ≤ O.r * O.δ := by
        rw [hq_dart_start i, ← exp_ang0_eq_unitDir hne]
        have he : (dn.1.1 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) -
            ((dn.1.1 : ℂ) + (O.r : ℂ) * Complex.exp ((θo : ℂ) * Complex.I)) =
            (O.r : ℂ) * Complex.exp ((θo : ℂ) * Complex.I) * (Complex.exp ((O.δ : ℂ) * Complex.I) - 1) := by
          rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
          have : (θo : ℂ) * Complex.I + (O.δ : ℂ) * Complex.I = ((θo + O.δ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this]; ring
        rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg O.hr_pos.le,
          norm_exp_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_le O.hδ_pos.le (by linarith [O.hδ_lt_pi8, Real.pi_pos]))
          O.hr_pos.le
      have h2 : ‖q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by omega)⟩ -
          ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))‖ ≤ O.r * O.δ := by
        rw [hq_dart_end i, ← exp_ang0_eq_unitDir hne]
        have he : (dn.1.2 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I) -
            ((dn.1.2 : ℂ) - (O.r : ℂ) * Complex.exp ((θo : ℂ) * Complex.I)) =
            -(O.r : ℂ) * Complex.exp ((θo : ℂ) * Complex.I) * (Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) - 1) := by
          have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
          have hsub : Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I) =
              -Complex.exp ((θo : ℂ) * Complex.I) * Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) := by
            rw [show -Complex.exp ((θo : ℂ) * Complex.I) =
                Complex.exp ((θo : ℂ) * Complex.I) * Complex.exp ((Real.pi : ℂ) * Complex.I) by rw [hpi]; ring]
            rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [hsub]; ring
        rw [he, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg O.hr_pos.le,
          norm_exp_mul_I, mul_one]
        have hconj : ‖Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) - 1‖ =
            ‖Complex.exp ((O.δ : ℂ) * Complex.I) - 1‖ := by
          have hc : starRingEnd ℂ (Complex.exp ((O.δ : ℂ) * Complex.I) - 1) =
              Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) - 1 := by
            rw [map_sub, map_one, ← Complex.exp_conj]
            simp
          rw [← hc, Complex.norm_conj]
        rw [hconj]
        exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_le O.hδ_pos.le (by linarith [O.hδ_lt_pi8, Real.pi_pos]))
          O.hr_pos.le
      have hcomb : x - y =
          a • (q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩ -
            ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))) +
          b • (q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by omega)⟩ -
            ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))) := by
        rw [← hx_eq]; dsimp only [y]; simp only [Complex.real_smul]; ring
      rw [hcomb]
      calc ‖a • (q ⟨5 * i.1 + 4, _⟩ - _) + b • (q ⟨((5 * i.1 + 4) + 1) % N, _⟩ - _)‖
          ≤ ‖a • (q ⟨5 * i.1 + 4, _⟩ - _)‖ + ‖b • (q ⟨((5 * i.1 + 4) + 1) % N, _⟩ - _)‖ := norm_add_le _ _
        _ = a * ‖q ⟨5 * i.1 + 4, _⟩ - _‖ + b * ‖q ⟨((5 * i.1 + 4) + 1) % N, _⟩ - _‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
        _ ≤ a * (O.r * O.δ) + b * (O.r * O.δ) := by gcongr
        _ = O.r * O.δ := by linear_combination (O.r * O.δ) * hab
    refine ⟨?_, ?_, y, hy_mem, hxy_le⟩
    · intro w
      have hcos_pos : 0 < Real.cos O.δ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [O.hδ_pos, Real.pi_pos], by linarith [O.hδ_lt_pi8, Real.pi_pos]⟩
      have hcos_le1 : Real.cos O.δ ≤ 1 := Real.cos_le_one _
      have hcs : Real.cos O.δ ^ 2 + Real.sin O.δ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      by_cases hw1 : w = dn.1.1
      · subst hw1
        have hsq : O.r ^ 2 < ‖x - (dn.1.1 : ℂ)‖ ^ 2 := by
          have hnorm_rot : ‖x - (dn.1.1 : ℂ)‖ =
              ‖(x - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I)‖ := by
            rw [norm_mul, norm_exp_mul_I, mul_one]
          rw [hnorm_rot, Complex.sq_norm, hrot, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          set s := O.r * Real.cos O.δ + b * (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ)
          have hdiff_pos : 0 < ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ := by
            nlinarith [O.hr_pos]
          have hs_gt : O.r * Real.cos O.δ < s := by
            dsimp only [s]; linarith [mul_pos hb hdiff_pos]
          have hr_cos_pos : 0 < O.r * Real.cos O.δ := mul_pos O.hr_pos hcos_pos
          have hsq_r : (O.r * Real.cos O.δ) ^ 2 + (O.r * Real.sin O.δ) ^ 2 = O.r ^ 2 := by
            linear_combination O.r ^ 2 * hcs
          nlinarith
        nlinarith [norm_nonneg (x - (dn.1.1 : ℂ)), O.hr_pos]
      · by_cases hw2 : w = dn.1.2
        · subst hw2
          have hsq : O.r ^ 2 < ‖x - (dn.1.2 : ℂ)‖ ^ 2 := by
            have hnorm_rot : ‖x - (dn.1.2 : ℂ)‖ =
                ‖(x - (dn.1.2 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I)‖ := by
              rw [norm_mul, norm_exp_mul_I, mul_one]
            have hrot2 : (x - (dn.1.2 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) =
                ((O.r * Real.cos O.δ + b * (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ) -
                  ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℝ) : ℂ) +
                ((O.r * Real.sin O.δ : ℝ) : ℂ) * Complex.I := by
              have hedge : ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) =
                  (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℂ) := by
                have h1 : (dn.1.2 : ℂ) - (dn.1.1 : ℂ) =
                    (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℂ) * Complex.exp ((θo : ℂ) * Complex.I) := by
                  rw [exp_ang0_eq_unitDir hne]; unfold unitDir
                  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))]
                rw [h1, mul_assoc, ← Complex.exp_add]; simp
              have hsplit : (x - (dn.1.2 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) =
                  (x - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) -
                  ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) := by ring
              rw [hsplit, hrot, hedge]; push_cast; ring
            rw [hnorm_rot, Complex.sq_norm, hrot2, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
              Complex.mul_im, zero_add]
            set s := ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ -
              (O.r * Real.cos O.δ + b * (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ))
            have hdiff_pos : 0 < ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ := by
              nlinarith [O.hr_pos]
            have hs_gt : O.r * Real.cos O.δ < s := by
              have hmul : 0 < a * (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ) :=
                mul_pos ha hdiff_pos
              dsimp only [s]; nlinarith [hab]
            have hr_cos_pos : 0 < O.r * Real.cos O.δ := mul_pos O.hr_pos hcos_pos
            have hsq_r : (O.r * Real.cos O.δ) ^ 2 + (O.r * Real.sin O.δ) ^ 2 = O.r ^ 2 := by
              linear_combination O.r ^ 2 * hcs
            nlinarith
          nlinarith [norm_nonneg (x - (dn.1.2 : ℂ)), O.hr_pos]
        · -- w ∉ {dn.1.1, dn.1.2}: y ∈ segment (dn.1.1) (dn.1.2) so dist(w, y) > 2r, and ‖x - y‖ ≤ r δ < r/2
          have hy_seg : y ∈ segment ℝ (dn.1.1 : ℂ) (dn.1.2 : ℂ) := by
            have hsub : segment ℝ ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))
                ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))) ⊆
                segment ℝ (dn.1.1 : ℂ) (dn.1.2 : ℂ) := by
              refine (convex_segment (dn.1.1 : ℂ) (dn.1.2 : ℂ)).segment_subset ?_ ?_
              · let α := O.r / ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖
                have hLpos : 0 < ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ := by linarith [O.hr_pos]
                refine ⟨1 - α, α, by rw [sub_nonneg]; exact (div_le_one hLpos).mpr (by linarith [O.hr_pos]),
                  div_nonneg O.hr_pos.le hLpos.le, by ring, ?_⟩
                have hLne : (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr hLpos.ne'
                simp only [Complex.real_smul, α, Complex.ofReal_sub, Complex.ofReal_one,
                  Complex.ofReal_div, unitDir]
                field_simp; ring
              · let α := O.r / ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖
                have hLpos : 0 < ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ := by linarith [O.hr_pos]
                refine ⟨α, 1 - α, div_nonneg O.hr_pos.le hLpos.le,
                  by rw [sub_nonneg]; exact (div_le_one hLpos).mpr (by linarith [O.hr_pos]), by ring, ?_⟩
                have hLne : (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr hLpos.ne'
                simp only [Complex.real_smul, α, Complex.ofReal_sub, Complex.ofReal_one,
                  Complex.ofReal_div, unitDir]
                field_simp; ring
            exact hsub hy_mem
          have hwy : 2 * O.r < ‖y - (w : ℂ)‖ := by
            rw [← dist_eq_norm, dist_comm]
            exact lt_of_lt_of_le (O.hr_vseg dn.1.1 dn.1.2 w dn.2 hw1 hw2)
              (Metric.infDist_le_dist_of_mem hy_seg)
          have htri : ‖y - (w : ℂ)‖ ≤ ‖x - y‖ + ‖x - (w : ℂ)‖ := by
            have : y - (w : ℂ) = -(x - y) + (x - (w : ℂ)) := by ring
            rw [this]; calc ‖-(x - y) + (x - (w : ℂ))‖ ≤ ‖-(x - y)‖ + ‖x - (w : ℂ)‖ := norm_add_le _ _
              _ = ‖x - y‖ + ‖x - (w : ℂ)‖ := by rw [norm_neg]
          have hδ_half : O.δ < 1 := by linarith [O.hδ_lt_pi8, Real.pi_lt_four]
          nlinarith [O.hr_pos]
    · rw [hrot]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
        Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
  exact ⟨hq_dist, hq_dist_ge, hq_inj, hdart_seg_diff, hdart_seg_props⟩

/-- The offset vertices `offVert O d₀` form a simple closed polygon and satisfy the exact
dart-segment difference formula. -/
lemma offVert_props (S : StraightPlanarGraph) (O : S.OffsetParams) (d₀ : S.SPDart) :
    let k := S.facePeriod d₀
    let N := 5 * k
    let q : Fin N → ℂ := S.offVert O d₀
    let dartOf : Fin k → S.SPDart := S.faceDart d₀
    Function.Injective q ∧
    (∀ (i j : Fin N), q j ∉ openSegment ℝ (q i) (q ⟨(i.1 + 1) % N, Nat.mod_lt _ (by have := S.facePeriod_pos d₀; omega)⟩)) ∧
    (∀ (a b : Fin N), a ≠ b →
      Disjoint (openSegment ℝ (q a) (q ⟨(a.1 + 1) % N, Nat.mod_lt _ (by have := S.facePeriod_pos d₀; omega)⟩))
               (openSegment ℝ (q b) (q ⟨(b.1 + 1) % N, Nat.mod_lt _ (by have := S.facePeriod_pos d₀; omega)⟩))) ∧
    (∀ i : Fin k,
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by have := S.facePeriod_pos d₀; omega)⟩ -
          q ⟨5 * i.1 + 4, by have := i.2; omega⟩ =
        ((‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ : ℝ) : ℂ) *
          Complex.exp ((θo : ℂ) * Complex.I)) := by
  let k := S.facePeriod d₀
  have hk2 : 2 ≤ k := S.two_le_facePeriod d₀
  have hkpos : 0 < k := by omega
  let N := 5 * k
  let q : Fin N → ℂ := S.offVert O d₀
  let dartOf : Fin k → S.SPDart := S.faceDart d₀
  let θbOf : Fin k → ℝ := fun i => ang0 (((dartOf i).1.1 : ℂ) - ((dartOf i).1.2 : ℂ))
  let φOf : Fin k → ℝ := fun i => (S.intAngle (dartOf i) - 2 * O.δ) / 4
  have hφ_pos : ∀ i : Fin k, 0 < φOf i := fun i => by
    dsimp only [φOf]; linarith [O.hδ_ang (dartOf i), O.hδ_pos]
  have hφ_lt_pi2 : ∀ i : Fin k, φOf i < Real.pi / 2 := fun i => by
    dsimp only [φOf]; linarith [S.intAngle_le_two_pi (dartOf i), O.hδ_pos]
  obtain ⟨hq_dist, hq_dist_ge, hq_inj, hdart_seg_diff, hdart_seg_props⟩ := S.offVert_dart_props O d₀
  refine ⟨hq_inj, ?_, ?_, hdart_seg_diff⟩
  · intro idx j hx
    by_cases hm4 : idx.1 % 5 = 4
    · let i : Fin k := ⟨idx.1 / 5, by have := idx.2; omega⟩
      have hidx : idx = ⟨5 * i.1 + 4, by have := i.2; omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hidx] at hx
      have hgt := (hdart_seg_props i (q j) hx).1
        ((dartOf ⟨j.1 / 5, by have := j.2; omega⟩).1.2)
      have heq := hq_dist j
      linarith
    · let i : Fin k := ⟨idx.1 / 5, by have := idx.2; omega⟩
      let m := idx.1 % 5
      have hnext : (⟨(idx.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨idx.1 + 1, by have := idx.2; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := idx.2; omega))
      rw [hnext] at hx
      have hdiv1 : (idx.1 + 1) / 5 = i.1 := by dsimp [i]; omega
      have hmod1 : (idx.1 + 1) % 5 = m + 1 := by dsimp [m]; omega
      have hi_eq : (⟨(idx.1 + 1) / 5, by have := idx.2; omega⟩ : Fin k) = i := Fin.ext hdiv1
      have hq0 : q idx = ((dartOf i).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp (((θbOf i - O.δ - (m : ℝ) * φOf i : ℝ) : ℂ) * Complex.I) := rfl
      have hq1 : q ⟨idx.1 + 1, by have := idx.2; omega⟩ = ((dartOf i).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp ((((θbOf i - O.δ - (m : ℝ) * φOf i) - φOf i : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]; simp only [hi_eq, hmod1, Nat.cast_add, Nat.cast_one]
        congr 3; push_cast; ring
      dsimp only [q] at hq0 hq1
      rw [hq0, hq1] at hx
      have hlt := (chord_openSegment_ball_and_angle O.hr_pos (hφ_pos i) (hφ_lt_pi2 i) hx).1
      have hge := hq_dist_ge j (dartOf i).1.2
      linarith
  · intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    by_cases ha4 : a.1 % 5 = 4 <;> by_cases hb4 : b.1 % 5 = 4
    · -- Both dart segments
      let ia : Fin k := ⟨a.1 / 5, by have := a.2; omega⟩
      let ib : Fin k := ⟨b.1 / 5, by have := b.2; omega⟩
      have ha_eq : a = ⟨5 * ia.1 + 4, by have := ia.2; omega⟩ := Fin.ext (by dsimp [ia]; omega)
      have hb_eq : b = ⟨5 * ib.1 + 4, by have := ib.2; omega⟩ := Fin.ext (by dsimp [ib]; omega)
      have hi_ne : ia ≠ ib := fun h => hab (Fin.ext (by
        have hval := congr_arg Fin.val h; dsimp [ia, ib] at hval; omega))
      rw [ha_eq] at hxa; rw [hb_eq] at hxb
      have hpa := hdart_seg_props ia x hxa
      have hpb := hdart_seg_props ib x hxb
      let da := dartOf ⟨(ia.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      let db := dartOf ⟨(ib.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      have hda_ne_db : da ≠ db := by
        intro h
        have heq := S.faceDart_inj d₀ h
        have hval := congr_arg Fin.val heq
        dsimp at hval
        have ha2 := ia.2; have hb2 := ib.2
        apply hi_ne; apply Fin.ext
        by_cases h1 : ia.1 + 1 < k <;> by_cases h2 : ib.1 + 1 < k
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
        · rw [Nat.mod_eq_of_lt h1, show ib.1 + 1 = k by omega, Nat.mod_self] at hval; omega
        · rw [show ia.1 + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
        · omega
      by_cases hsame : s(da.1.1, da.1.2) = s(db.1.1, db.1.2)
      · -- Reverse darts of the same edge: opposite signs of imaginary component!
        rw [Sym2.eq_iff] at hsame
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hda_ne_db (Subtype.ext (Prod.ext h1 h2))
        · let θa := ang0 ((da.1.2 : ℂ) - (da.1.1 : ℂ))
          let θb := ang0 ((db.1.2 : ℂ) - (db.1.1 : ℂ))
          have hθb : Complex.exp (((-θb : ℝ) : ℂ) * Complex.I) =
              -Complex.exp (((-θa : ℝ) : ℂ) * Complex.I) := by
            have hneg : (db.1.2 : ℂ) - (db.1.1 : ℂ) = -((da.1.2 : ℂ) - (da.1.1 : ℂ)) := by
              rw [h1, h2]; ring
            have hang : ((θb : ℝ) : Real.Angle) = ((θa + Real.pi : ℝ) : Real.Angle) := by
              dsimp only [θb, θa]; rw [hneg]; exact ang0_neg_coe_angle (S.adj_ne_coe da.2)
            have hang' : ((-θb : ℝ) : Real.Angle) = ((-θa - Real.pi : ℝ) : Real.Angle) := by
              rw [Real.Angle.coe_neg, hang, Real.Angle.coe_add, neg_add, Real.Angle.coe_sub,
                Real.Angle.coe_neg, sub_eq_add_neg]
            rw [exp_eq_exp_of_coe_angle_eq hang']
            have hpi : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
              rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
            rw [show ((-θa - Real.pi : ℝ) : ℂ) * Complex.I =
                ((-θa : ℝ) : ℂ) * Complex.I + ((-Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_add, hpi]; ring
          have him_a : ((x - (da.1.1 : ℂ)) * Complex.exp (((-θa : ℝ) : ℂ) * Complex.I)).im =
              O.r * Real.sin O.δ := hpa.2.1
          have him_b : ((x - (db.1.1 : ℂ)) * Complex.exp (((-θb : ℝ) : ℂ) * Complex.I)).im =
              O.r * Real.sin O.δ := hpb.2.1
          have hdiff_real : (((da.1.2 : ℂ) - (da.1.1 : ℂ)) *
              Complex.exp (((-θa : ℝ) : ℂ) * Complex.I)).im = 0 := by
            have hedge : (da.1.2 : ℂ) - (da.1.1 : ℂ) =
                (‖(da.1.2 : ℂ) - (da.1.1 : ℂ)‖ : ℂ) * Complex.exp ((θa : ℂ) * Complex.I) := by
              rw [exp_ang0_eq_unitDir (S.adj_ne_coe da.2)]; unfold unitDir
              rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (S.adj_ne_coe da.2)))]
            rw [hedge, mul_assoc, ← Complex.exp_add]; simp
          have hrel : (x - (db.1.1 : ℂ)) * Complex.exp (((-θb : ℝ) : ℂ) * Complex.I) =
              -((x - (da.1.1 : ℂ)) * Complex.exp (((-θa : ℝ) : ℂ) * Complex.I)) +
              ((da.1.2 : ℂ) - (da.1.1 : ℂ)) * Complex.exp (((-θa : ℝ) : ℂ) * Complex.I) := by
            rw [hθb, ← h2]; ring
          have him_eq : ((x - (db.1.1 : ℂ)) * Complex.exp (((-θb : ℝ) : ℂ) * Complex.I)).im =
              -(O.r * Real.sin O.δ) := by
            rw [hrel, Complex.add_im, Complex.neg_im, him_a, hdiff_real, add_zero]
          have hsin_pos : 0 < Real.sin O.δ :=
            Real.sin_pos_of_pos_of_lt_pi O.hδ_pos (by linarith [O.hδ_lt_pi8, Real.pi_pos])
          nlinarith [O.hr_pos]
      · -- Distinct undirected edges: truncated segments separated by > 4 r δ
        obtain ⟨ya, hya, hxa_le⟩ := hpa.2.2
        obtain ⟨yb, hyb, hxb_le⟩ := hpb.2.2
        have hsep := O.hδ_trunc da.1.1 da.1.2 db.1.1 db.1.2 da.2 db.2 hsame ya hya yb hyb
        have htri : ‖ya - yb‖ ≤ ‖x - ya‖ + ‖x - yb‖ := by
          have : ya - yb = -(x - ya) + (x - yb) := by ring
          rw [this]; calc ‖-(x - ya) + (x - yb)‖ ≤ ‖-(x - ya)‖ + ‖x - yb‖ := norm_add_le _ _
            _ = ‖x - ya‖ + ‖x - yb‖ := by rw [norm_neg]
        nlinarith [O.hr_pos, O.hδ_pos]
    · -- Dart vs Corner
      let ia : Fin k := ⟨a.1 / 5, by have := a.2; omega⟩
      let ib : Fin k := ⟨b.1 / 5, by have := b.2; omega⟩
      have ha_eq : a = ⟨5 * ia.1 + 4, by have := ia.2; omega⟩ := Fin.ext (by dsimp [ia]; omega)
      rw [ha_eq] at hxa
      have hgt := (hdart_seg_props ia x hxa).1 (dartOf ib).1.2
      have hnext : (⟨(b.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨b.1 + 1, by have := b.2; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := b.2; omega))
      rw [hnext] at hxb
      have hi_eq : (⟨(b.1 + 1) / 5, by have := b.2; omega⟩ : Fin k) = ib := Fin.ext (by dsimp [ib]; omega)
      have hmod1 : (b.1 + 1) % 5 = b.1 % 5 + 1 := by omega
      have hq0 : q b = ((dartOf ib).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp (((θbOf ib - O.δ - (b.1 % 5 : ℕ) * φOf ib : ℝ) : ℂ) * Complex.I) := rfl
      have hq1 : q ⟨b.1 + 1, by have := b.2; omega⟩ = ((dartOf ib).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp ((((θbOf ib - O.δ - (b.1 % 5 : ℕ) * φOf ib) - φOf ib : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]; simp only [hi_eq, hmod1, Nat.cast_add, Nat.cast_one]
        congr 3; push_cast; ring
      dsimp only [q] at hq0 hq1
      rw [hq0, hq1] at hxb
      have hlt := (chord_openSegment_ball_and_angle O.hr_pos (hφ_pos ib) (hφ_lt_pi2 ib) hxb).1
      linarith
    · -- Corner vs Dart
      let ia : Fin k := ⟨a.1 / 5, by have := a.2; omega⟩
      let ib : Fin k := ⟨b.1 / 5, by have := b.2; omega⟩
      have hb_eq : b = ⟨5 * ib.1 + 4, by have := ib.2; omega⟩ := Fin.ext (by dsimp [ib]; omega)
      rw [hb_eq] at hxb
      have hgt := (hdart_seg_props ib x hxb).1 (dartOf ia).1.2
      have hnext : (⟨(a.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨a.1 + 1, by have := a.2; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := a.2; omega))
      rw [hnext] at hxa
      have hi_eq : (⟨(a.1 + 1) / 5, by have := a.2; omega⟩ : Fin k) = ia := Fin.ext (by dsimp [ia]; omega)
      have hmod1 : (a.1 + 1) % 5 = a.1 % 5 + 1 := by omega
      have hq0 : q a = ((dartOf ia).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp (((θbOf ia - O.δ - (a.1 % 5 : ℕ) * φOf ia : ℝ) : ℂ) * Complex.I) := rfl
      have hq1 : q ⟨a.1 + 1, by have := a.2; omega⟩ = ((dartOf ia).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp ((((θbOf ia - O.δ - (a.1 % 5 : ℕ) * φOf ia) - φOf ia : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]; simp only [hi_eq, hmod1, Nat.cast_add, Nat.cast_one]
        congr 3; push_cast; ring
      dsimp only [q] at hq0 hq1
      rw [hq0, hq1] at hxa
      have hlt := (chord_openSegment_ball_and_angle O.hr_pos (hφ_pos ia) (hφ_lt_pi2 ia) hxa).1
      linarith
    · -- Corner vs Corner
      let ia : Fin k := ⟨a.1 / 5, by have := a.2; omega⟩
      let ib : Fin k := ⟨b.1 / 5, by have := b.2; omega⟩
      have hna : (⟨(a.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨a.1 + 1, by have := a.2; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := a.2; omega))
      have hnb : (⟨(b.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨b.1 + 1, by have := b.2; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := b.2; omega))
      rw [hna] at hxa; rw [hnb] at hxb
      have hia : (⟨(a.1 + 1) / 5, by have := a.2; omega⟩ : Fin k) = ia := Fin.ext (by dsimp [ia]; omega)
      have hib : (⟨(b.1 + 1) / 5, by have := b.2; omega⟩ : Fin k) = ib := Fin.ext (by dsimp [ib]; omega)
      have hma1 : (a.1 + 1) % 5 = a.1 % 5 + 1 := by omega
      have hmb1 : (b.1 + 1) % 5 = b.1 % 5 + 1 := by omega
      have hqa0 : q a = ((dartOf ia).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp (((θbOf ia - O.δ - (a.1 % 5 : ℕ) * φOf ia : ℝ) : ℂ) * Complex.I) := rfl
      have hqa1 : q ⟨a.1 + 1, by have := a.2; omega⟩ = ((dartOf ia).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp ((((θbOf ia - O.δ - (a.1 % 5 : ℕ) * φOf ia) - φOf ia : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]; simp only [hia, hma1, Nat.cast_add, Nat.cast_one]; congr 3; push_cast; ring
      have hqb0 : q b = ((dartOf ib).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp (((θbOf ib - O.δ - (b.1 % 5 : ℕ) * φOf ib : ℝ) : ℂ) * Complex.I) := rfl
      have hqb1 : q ⟨b.1 + 1, by have := b.2; omega⟩ = ((dartOf ib).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp ((((θbOf ib - O.δ - (b.1 % 5 : ℕ) * φOf ib) - φOf ib : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]; simp only [hib, hmb1, Nat.cast_add, Nat.cast_one]; congr 3; push_cast; ring
      dsimp only [q] at hqa0 hqa1 hqb0 hqb1
      rw [hqa0, hqa1] at hxa; rw [hqb0, hqb1] at hxb
      obtain ⟨hlta, ψa, hψa, hdira⟩ := chord_openSegment_ball_and_angle O.hr_pos (hφ_pos ia) (hφ_lt_pi2 ia) hxa
      obtain ⟨hltb, ψb, hψb, hdirb⟩ := chord_openSegment_ball_and_angle O.hr_pos (hφ_pos ib) (hφ_lt_pi2 ib) hxb
      by_cases hv : (dartOf ia).1.2 = (dartOf ib).1.2
      · have hang_eq : ((ψa : ℝ) : Real.Angle) = ((ψb : ℝ) : Real.Angle) := by
          apply coe_angle_eq_of_exp_eq
          rw [← hdira, ← hdirb, hv]
        by_cases hi : ia = ib
        · have hdiv_eq : a.1 / 5 = b.1 / 5 := congr_arg Fin.val hi
          rw [hi] at hψa
          have hm_ne : a.1 % 5 ≠ b.1 % 5 := fun hm => hab (Fin.ext (by omega))
          -- Disjoint open intervals inside (θb - intAngle, θb) of width < 2π
          have hdiff_ne : ψa ≠ ψb := by
            rcases lt_or_gt_of_ne hm_ne with hlt | hgt
            · have hle : ((a.1 % 5 : ℕ) : ℝ) + 1 ≤ (b.1 % 5 : ℕ) := by exact_mod_cast (show a.1 % 5 + 1 ≤ b.1 % 5 by omega)
              nlinarith [hψa.1, hψb.2, hφ_pos ib]
            · have hle : ((b.1 % 5 : ℕ) : ℝ) + 1 ≤ (a.1 % 5 : ℕ) := by exact_mod_cast (show b.1 % 5 + 1 ≤ a.1 % 5 by omega)
              nlinarith [hψb.1, hψa.2, hφ_pos ib]
          have hwidth : |ψa - ψb| < 2 * Real.pi := by
            have ha4 : ((a.1 % 5 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show a.1 % 5 ≤ 3 by omega)
            have hb4 : ((b.1 % 5 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show b.1 % 5 ≤ 3 by omega)
            have h4φ : 4 * φOf ib < 2 * Real.pi := by linarith [hφ_lt_pi2 ib]
            rw [abs_lt]
            constructor <;> nlinarith [hψa.1, hψa.2, hψb.1, hψb.2, hφ_pos ib,
              Nat.cast_nonneg (α := ℝ) (a.1 % 5), Nat.cast_nonneg (α := ℝ) (b.1 % 5)]
          have hdiff0 : ((ψa - ψb : ℝ) : Real.Angle) = 0 := by
            rw [Real.Angle.coe_sub, hang_eq, sub_self]
          have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
          rw [abs_lt] at hwidth
          rcases lt_or_ge (ψa - ψb) 0 with hlt | hge
          · have hm : ψa - ψb + 2 * Real.pi ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
              ⟨by linarith, by linarith⟩
            have heq' : ((ψa - ψb + 2 * Real.pi : ℝ) : Real.Angle) = ((0 : ℝ) : Real.Angle) := by
              rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]; exact hdiff0
            have := (AddCircle.coe_eq_coe_iff_of_mem_Ico hm ⟨le_rfl, by linarith [Real.pi_pos]⟩).mp heq'
            linarith
          · have hm : ψa - ψb ∈ Set.Ico 0 (0 + 2 * Real.pi) := ⟨hge, by linarith⟩
            have := (AddCircle.coe_eq_coe_iff_of_mem_Ico hm ⟨le_rfl, by linarith [Real.pi_pos]⟩).mp hdiff0
            exact hdiff_ne (sub_eq_zero.mp this)
        · have hma : ψa ∈ Set.Ioo (θbOf ia - S.intAngle (dartOf ia)) (θbOf ia) := by
            have ha3 : ((a.1 % 5 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show a.1 % 5 ≤ 3 by omega)
            have h4φ : 4 * φOf ia = S.intAngle (dartOf ia) - 2 * O.δ := by dsimp [φOf]; ring
            exact ⟨by nlinarith [hψa.1, hφ_pos ia, O.hδ_pos],
                   by nlinarith [hψa.2, hφ_pos ia, O.hδ_pos, Nat.cast_nonneg (α := ℝ) (a.1 % 5)]⟩
          have hmb : ψb ∈ Set.Ioo (θbOf ib - S.intAngle (dartOf ib)) (θbOf ib) := by
            have hb3 : ((b.1 % 5 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show b.1 % 5 ≤ 3 by omega)
            have h4φ : 4 * φOf ib = S.intAngle (dartOf ib) - 2 * O.δ := by dsimp [φOf]; ring
            exact ⟨by nlinarith [hψb.1, hφ_pos ib, O.hδ_pos],
                   by nlinarith [hψb.2, hφ_pos ib, O.hδ_pos, Nat.cast_nonneg (α := ℝ) (b.1 % 5)]⟩
          exact S.dart_same_dir_mem_sector hv (fun h => hi (S.faceDart_inj d₀ h)) hma hmb hang_eq
      · have hsep := O.hr_vsep (dartOf ia).1.2 (dartOf ib).1.2 hv
        have htri : ‖((dartOf ia).1.2 : ℂ) - ((dartOf ib).1.2 : ℂ)‖ ≤
            ‖x - ((dartOf ia).1.2 : ℂ)‖ + ‖x - ((dartOf ib).1.2 : ℂ)‖ := by
          have : ((dartOf ia).1.2 : ℂ) - ((dartOf ib).1.2 : ℂ) =
              -(x - ((dartOf ia).1.2 : ℂ)) + (x - ((dartOf ib).1.2 : ℂ)) := by ring
          rw [this]
          calc ‖-(x - ((dartOf ia).1.2 : ℂ)) + (x - ((dartOf ib).1.2 : ℂ))‖
              ≤ ‖-(x - ((dartOf ia).1.2 : ℂ))‖ + ‖x - ((dartOf ib).1.2 : ℂ)‖ := norm_add_le _ _
            _ = ‖x - ((dartOf ia).1.2 : ℂ)‖ + ‖x - ((dartOf ib).1.2 : ℂ)‖ := by rw [norm_neg]
        linarith [O.hr_pos]

/-- Any face orbit of a crossing-free straight-line graph has turning sum `≤ 2π`. -/
lemma faceTurnSum_le_two_pi (S : StraightPlanarGraph) (d₀ : S.SPDart) :
    S.faceTurnSum d₀ ≤ 2 * Real.pi := by
  obtain ⟨O⟩ := S.exists_offsetParams
  let k := S.facePeriod d₀
  have hk2 : 2 ≤ k := S.two_le_facePeriod d₀
  have hkpos : 0 < k := by omega
  let N := 5 * k
  have hN3 : 3 ≤ N := by dsimp [N]; omega
  let q : Fin N → ℂ := S.offVert O d₀
  let dartOf : Fin k → S.SPDart := S.faceDart d₀
  let θbOf : Fin k → ℝ := fun i => ang0 (((dartOf i).1.1 : ℂ) - ((dartOf i).1.2 : ℂ))
  let φOf : Fin k → ℝ := fun i => (S.intAngle (dartOf i) - 2 * O.δ) / 4
  have hφ_pos : ∀ i : Fin k, 0 < φOf i := fun i => by
    dsimp only [φOf]; linarith [O.hδ_ang (dartOf i), O.hδ_pos]
  have hφ_lt_pi2 : ∀ i : Fin k, φOf i < Real.pi / 2 := fun i => by
    dsimp only [φOf]; linarith [S.intAngle_le_two_pi (dartOf i), O.hδ_pos]
  obtain ⟨hq_inj, hno_v, hdisj, hdart_seg_diff⟩ := S.offVert_props O d₀
  let offP : SimplePolygon :=
    { n := N, hn := hN3, verts := q, inj := hq_inj, no_vert_on_open := hno_v, disj_open := hdisj }
  -- Compute exact edge directions and turningSum of offP!
  have hoff_dir : ∀ (i : Fin k) (m : Fin 5),
      offP.dir ⟨5 * i.1 + m.1, by have := i.2; have := m.2; dsimp [offP, N]; omega⟩ =
        if m.1 < 4 then
          Complex.exp (((θbOf i - O.δ - (m.1 : ℝ) * φOf i - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I)
        else
          Complex.exp (((ang0 (((dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩).1.2 : ℂ) -
            ((dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩).1.1 : ℂ)) : ℝ) : ℂ) * Complex.I) := by
    intro i m
    dsimp only [SimplePolygon.dir, SimplePolygon.nextIdx]
    split_ifs with hm4
    · have hnext : (⟨(5 * i.1 + m.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨5 * i.1 + m.1 + 1, by have := i.2; dsimp [N]; omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by have := i.2; dsimp [N]; omega))
      change unitDir (q ⟨(5 * i.1 + m.1 + 1) % N, _⟩ - q ⟨5 * i.1 + m.1, _⟩) = _
      rw [hnext]
      have hdiv0 : (5 * i.1 + m.1) / 5 = i.1 := by omega
      have hmod0 : (5 * i.1 + m.1) % 5 = m.1 := by omega
      have hdiv1 : (5 * i.1 + m.1 + 1) / 5 = i.1 := by omega
      have hmod1 : (5 * i.1 + m.1 + 1) % 5 = m.1 + 1 := by omega
      have hq0 : q ⟨5 * i.1 + m.1, by have := i.2; have := m.2; dsimp [N]; omega⟩ =
          ((dartOf i).1.2 : ℂ) + (O.r : ℂ) *
            Complex.exp (((θbOf i - O.δ - (m.1 : ℝ) * φOf i : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]
        have hi0 : (⟨(5 * i.1 + m.1) / 5, by have := i.2; have := m.2; omega⟩ : Fin k) = i := Fin.ext hdiv0
        simp only [hi0, hmod0]
      have hq1 : q ⟨5 * i.1 + m.1 + 1, by have := i.2; dsimp [N]; omega⟩ =
          ((dartOf i).1.2 : ℂ) + (O.r : ℂ) *
            Complex.exp ((((θbOf i - O.δ - (m.1 : ℝ) * φOf i) - φOf i : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]
        have hi1 : (⟨(5 * i.1 + m.1 + 1) / 5, by have := i.2; omega⟩ : Fin k) = i := Fin.ext hdiv1
        simp only [hi1, hmod1, Nat.cast_add, Nat.cast_one]; congr 3; push_cast; ring
      rw [hq0, hq1]
      have hsub : (((dartOf i).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp ((((θbOf i - O.δ - (m.1 : ℝ) * φOf i) - φOf i : ℝ) : ℂ) * Complex.I)) -
          (((dartOf i).1.2 : ℂ) + (O.r : ℂ) *
            Complex.exp (((θbOf i - O.δ - (m.1 : ℝ) * φOf i : ℝ) : ℂ) * Complex.I)) =
          (O.r : ℂ) * Complex.exp ((((θbOf i - O.δ - (m.1 : ℝ) * φOf i) - φOf i : ℝ) : ℂ) * Complex.I) -
          (O.r : ℂ) * Complex.exp (((θbOf i - O.δ - (m.1 : ℝ) * φOf i : ℝ) : ℂ) * Complex.I) := by ring
      rw [hsub]
      exact chord_unitDir O.hr_pos (hφ_pos i) (by linarith [hφ_lt_pi2 i, Real.pi_pos])
    · have hm_eq : m.1 = 4 := by have := m.2; omega
      change unitDir (q ⟨(5 * i.1 + m.1 + 1) % N, _⟩ - q ⟨5 * i.1 + m.1, _⟩) = _
      simp only [hm_eq]
      rw [hdart_seg_diff i]
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      have hL := O.hr_vsep dn.1.2 dn.1.1 (S.G.ne_of_adj dn.2).symm
      have hscale : 0 < ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ := by
        nlinarith [Real.cos_le_one O.δ, O.hr_pos]
      rw [unitDir_smul_pos hscale]
      unfold unitDir
      rw [norm_exp_mul_I, Complex.ofReal_one, div_one]
  -- Compute turningSum offP = faceTurnSum S d₀
  have hturn_eq : offP.turningSum = S.faceTurnSum d₀ := by
    dsimp only [SimplePolygon.turningSum, faceTurnSum]
    let eIdx : Fin k × Fin 5 ≃ Fin offP.n :=
      { toFun := fun p => ⟨5 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; show 5 * p.1.1 + p.2.1 < 5 * k; omega⟩
        invFun := fun j => (⟨j.1 / 5, by have hj : j.1 < 5 * k := j.2; omega⟩,
          ⟨j.1 % 5, Nat.mod_lt _ (by norm_num)⟩)
        left_inv := fun ⟨i, m⟩ => Prod.ext (Fin.ext (by have := m.2; dsimp only; omega))
          (Fin.ext (by have := m.2; dsimp only; omega))
        right_inv := fun j => Fin.ext (by dsimp only; omega) }
    rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Sum of 5 turning angles at corner i equals π - intAngle (dartOf i)
    rw [Fin.sum_univ_five]
    have hturn_m : ∀ (m : Fin 5),
        offP.turnAngle (eIdx (i, m)) =
          if m.1 = 0 then Real.pi / 2 - O.δ - φOf i / 2
          else if m.1 < 4 then -φOf i
          else Real.pi / 2 - O.δ - φOf i / 2 := by
      intro m
      dsimp only [SimplePolygon.turnAngle]
      have hdir_cur := hoff_dir i m
      change Complex.arg (offP.dir (eIdx (i, m)) / offP.dir (offP.prevIdx (eIdx (i, m)))) = _
      by_cases hm0 : m.1 = 0
      · -- prev is dart segment of prev(i) (m = 4), cur is chord 0
        let iprev : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hkpos⟩
        have hprev_eq : offP.prevIdx (eIdx (i, m)) = eIdx (iprev, ⟨4, by norm_num⟩) := by
          ext
          dsimp only [SimplePolygon.prevIdx, eIdx, Equiv.coe_fn_mk, iprev, offP, N]
          rw [hm0, add_zero]
          have hi2 := i.2
          by_cases hi0 : i.1 = 0
          · rw [hi0, show 0 + 5 * k - 1 = 5 * k - 1 by omega,
                Nat.mod_eq_of_lt (by omega : 5 * k - 1 < 5 * k),
                show 0 + k - 1 = k - 1 by omega,
                Nat.mod_eq_of_lt (by omega : k - 1 < k)]; omega
          · have h1 : (5 * i.1 + 5 * k - 1) % (5 * k) = 5 * i.1 - 1 := by
              rw [show 5 * i.1 + 5 * k - 1 = (5 * i.1 - 1) + 5 * k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : (i.1 + k - 1) % k = i.1 - 1 := by
              rw [show i.1 + k - 1 = (i.1 - 1) + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, h2]; omega
        have hiprev_next : (⟨(iprev.1 + 1) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = i := by
          ext; dsimp only [iprev]
          have hi2 := i.2
          by_cases hi0 : i.1 = 0
          · rw [hi0, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k),
              show k - 1 + 1 = k by omega, Nat.mod_self]
          · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : i.1 - 1 < k), show i.1 - 1 + 1 = i.1 by omega,
              Nat.mod_eq_of_lt hi2]
        rw [hprev_eq]
        dsimp only [eIdx, Equiv.coe_fn_mk]
        rw [hdir_cur, hoff_dir iprev ⟨4, by norm_num⟩]
        simp only [hm0, show (0 : ℕ) < 4 by norm_num, lt_irrefl, ↓reduceIte, Nat.cast_zero,
          zero_mul, sub_zero, hiprev_next]
        rw [← Complex.exp_sub]
        have hang_prev : ((ang0 (((dartOf i).1.2 : ℂ) - ((dartOf i).1.1 : ℂ)) : ℝ) : Real.Angle) =
            ((θbOf i + Real.pi : ℝ) : Real.Angle) := by
          have hneg : ((dartOf i).1.2 : ℂ) - ((dartOf i).1.1 : ℂ) =
              -(((dartOf i).1.1 : ℂ) - ((dartOf i).1.2 : ℂ)) := by ring
          dsimp only [θbOf]; rw [hneg]
          exact ang0_neg_coe_angle (S.adj_ne_coe (dartOf i).2.symm)
        have hexp : Complex.exp (((θbOf i - O.δ - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I -
            ((ang0 (((dartOf i).1.2 : ℂ) - ((dartOf i).1.1 : ℂ)) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((Real.pi / 2 - O.δ - φOf i / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [show ((θbOf i - O.δ - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I -
              ((ang0 (((dartOf i).1.2 : ℂ) - ((dartOf i).1.1 : ℂ)) : ℝ) : ℂ) * Complex.I =
              (((θbOf i - O.δ - φOf i / 2 - Real.pi / 2 -
                ang0 (((dartOf i).1.2 : ℂ) - ((dartOf i).1.1 : ℂ)) : ℝ) : ℂ) * Complex.I) by
            push_cast; ring]
          apply exp_eq_exp_of_coe_angle_eq
          rw [Real.Angle.coe_sub, hang_prev]
          have h2pi : ((θbOf i - O.δ - φOf i / 2 - Real.pi / 2 : ℝ) : Real.Angle) -
              ((θbOf i + Real.pi : ℝ) : Real.Angle) =
              ((Real.pi / 2 - O.δ - φOf i / 2 - 2 * Real.pi : ℝ) : Real.Angle) := by
            rw [← Real.Angle.coe_sub]; congr 1; ring
          rw [h2pi, Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
        rw [hexp]
        exact arg_exp_mul_I_of_mem_Ioc (by linarith [O.hδ_lt_pi8, hφ_lt_pi2 i, Real.pi_pos])
          (by linarith [O.hδ_pos, hφ_pos i, Real.pi_pos])
      · -- m ≥ 1: prev is eIdx (i, m - 1)
        have hm_pos : 1 ≤ m.1 := by omega
        let mprev : Fin 5 := ⟨m.1 - 1, by have := m.2; omega⟩
        have hprev_eq : offP.prevIdx (eIdx (i, m)) = eIdx (i, mprev) := by
          ext
          dsimp only [SimplePolygon.prevIdx, eIdx, Equiv.coe_fn_mk, mprev, offP, N]
          have hi2 := i.2; have hm2 := m.2
          rw [show 5 * i.1 + m.1 + 5 * k - 1 = (5 * i.1 + (m.1 - 1)) + 5 * k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprev_eq]
        dsimp only [eIdx, Equiv.coe_fn_mk]
        rw [hdir_cur, hoff_dir i mprev]
        have hmprev4 : mprev.1 < 4 := by dsimp [mprev]; have := m.2; omega
        rw [ite_eq_left hmprev4, ite_eq_right hm0]
        by_cases hm4 : m.1 < 4
        · rw [ite_eq_left hm4, ite_eq_left hm4, ← Complex.exp_sub]
          have hexp : ((θbOf i - O.δ - (m.1 : ℝ) * φOf i - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I -
              ((θbOf i - O.δ - (mprev.1 : ℝ) * φOf i - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I =
              ((-φOf i : ℝ) : ℂ) * Complex.I := by
            have hcast : ((mprev.1 : ℕ) : ℝ) = (m.1 : ℝ) - 1 := by
              dsimp [mprev]; rw [Nat.cast_sub hm_pos, Nat.cast_one]
            rw [hcast]; push_cast; ring
          rw [hexp]
          exact arg_exp_mul_I_of_mem_Ioc (by linarith [hφ_lt_pi2 i, Real.pi_pos])
            (by linarith [hφ_pos i, Real.pi_pos])
        · have hm_eq : m.1 = 4 := by have := m.2; omega
          have hmprev_eq : mprev.1 = 3 := by dsimp [mprev]; omega
          rw [ite_eq_right hm4, ite_eq_right hm4, ← Complex.exp_sub]
          let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
          have hdn : dn = S.faceNext (dartOf i) := (S.faceDart_succ d₀ i).symm
          have hang_dn : ((ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) : ℝ) : Real.Angle) =
              ((θbOf i - S.intAngle (dartOf i) : ℝ) : Real.Angle) := by
            have hv : dn.1.1 = (dartOf i).1.2 := by rw [hdn]; rfl
            have hw : dn.1.2 = (S.rotCW (dartOf i).1.2 ⟨(dartOf i).1.1, (dartOf i).2.symm⟩).1 := by
              rw [hdn]; rfl
            rw [hv, hw]; exact (S.intAngle_coe_angle (dartOf i)).symm
          have hexp : Complex.exp (((ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) : ℝ) : ℂ) * Complex.I -
              ((θbOf i - O.δ - (mprev.1 : ℝ) * φOf i - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((Real.pi / 2 - O.δ - φOf i / 2 : ℝ) : ℂ) * Complex.I) := by
            rw [show ((ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) : ℝ) : ℂ) * Complex.I -
                ((θbOf i - O.δ - (mprev.1 : ℝ) * φOf i - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I =
                (((ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) -
                  (θbOf i - O.δ - (mprev.1 : ℝ) * φOf i - φOf i / 2 - Real.pi / 2) : ℝ) : ℂ) * Complex.I) by
              push_cast; ring]
            apply exp_eq_exp_of_coe_angle_eq
            rw [Real.Angle.coe_sub, hang_dn, ← Real.Angle.coe_sub, hmprev_eq]
            congr 1; dsimp only [φOf]; push_cast; ring
          rw [hexp]
          exact arg_exp_mul_I_of_mem_Ioc (by linarith [O.hδ_lt_pi8, hφ_lt_pi2 i, Real.pi_pos])
            (by linarith [O.hδ_pos, hφ_pos i, Real.pi_pos])
    simp only [hturn_m]
    norm_num
    dsimp only [φOf]; ring
  rcases SimplePolygon.hopf_umlaufsatz_polygon offP with hpos | hneg
  · linarith
  · linarith [Real.pi_pos]

/-- **Discrete Gauss–Bonnet Planar Edge Bound for Subdivided Simple Graphs:**
If `S` is a crossing-free straight-line graph whose non-original vertices all have degree 2,
with total original degree `2 * Eorig`, and every face cycle with `< 3` darts starting in `Vorig`
has non-positive turning sum, then `Eorig ≤ 3 * Vorig.card`. -/
theorem subdiv_card_edges_le (S : StraightPlanarGraph)
    (Vorig : Finset S.V) (Eorig : ℕ)
    (hdeg_bend : ∀ v : S.V, v ∉ Vorig → S.deg v = 2)
    (hsum_orig : ∑ v ∈ Vorig, S.deg v = 2 * Eorig)
    (hsmall_face : ∀ d₀ : S.SPDart,
      ((Finset.univ : Finset (Fin (S.facePeriod d₀))).filter fun i =>
        (S.faceDart d₀ i).1.1 ∈ Vorig).card < 3 →
      S.faceTurnSum d₀ ≤ 0) :
    Eorig ≤ 3 * Vorig.card := by
  classical
  -- Partition SPDart S into face cycles via SameCycle.setoid
  let : Setoid S.SPDart := Equiv.Perm.SameCycle.setoid S.faceNext
  let Faces := Quotient (Equiv.Perm.SameCycle.setoid S.faceNext)
  -- For any f : Faces, pick a representative d₀ and show the fiber {d | ⟦d⟧ = f} ≃ Fin (facePeriod d₀)
  let hfiber_equiv : ∀ f : Faces,
      let d₀ := Quotient.out f
      { d : S.SPDart // Quotient.mk _ d = f } ≃ Fin (S.facePeriod d₀) := fun f => by
    let d₀ := Quotient.out f
    have hd₀ : Quotient.mk _ d₀ = f := Quotient.out_eq f
    let g : Fin (S.facePeriod d₀) → { d : S.SPDart // Quotient.mk _ d = f } := fun i =>
      ⟨S.faceDart d₀ i, by
        rw [← hd₀]
        exact Quotient.sound (Equiv.Perm.SameCycle.symm
          ⟨(i.1 : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl⟩)⟩
    have hbij : Function.Bijective g := by
      refine ⟨fun i j hij => S.faceDart_inj d₀ (congr_arg Subtype.val hij), fun ⟨d, hd⟩ => ?_⟩
      have hsc : S.faceNext.SameCycle d₀ d := Quotient.exact (hd₀.trans hd.symm)
      obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      let r : Fin (S.facePeriod d₀) := ⟨n % S.facePeriod d₀, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩
      refine ⟨r, Subtype.ext ?_⟩
      dsimp only [g, faceDart, r, facePeriod]
      rw [Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]
      exact hn
    exact (Equiv.ofBijective g hbij).symm
  -- Helper: sum of any function over SPDart S equals sum over Faces of cycle sums
  have hsum_faces : ∀ (F : S.SPDart → ℝ),
      ∑ d : S.SPDart, F d =
        ∑ f : Faces, ∑ i : Fin (S.facePeriod (Quotient.out f)), F (S.faceDart (Quotient.out f) i) := by
    intro F
    rw [← Fintype.sum_fiberwise (fun d : S.SPDart => (Quotient.mk _ d : Faces)) F]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Equiv.sum_comp (hfiber_equiv f).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [hfiber_equiv, Equiv.symm_symm]
    rfl
  -- Lower bound: ∑ d, (π - intAngle d) ≥ 2π * (Eorig - Vorig.card)
  have hsum_deg_all : Fintype.card S.SPDart = 2 * Eorig + 2 * (Fintype.card S.V - Vorig.card) := by
    rw [S.card_SPDart_eq_sum_deg]
    have hsplit : ∑ v : S.V, S.deg v = ∑ v ∈ Vorig, S.deg v + ∑ v ∈ Vorigᶜ, S.deg v := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hsplit, hsum_orig]
    have hcompl : ∑ v ∈ Vorigᶜ, S.deg v = 2 * (Fintype.card S.V - Vorig.card) := by
      have h2 : ∑ v ∈ Vorigᶜ, S.deg v = ∑ _v ∈ Vorigᶜ, 2 :=
        Finset.sum_congr rfl fun v hv => hdeg_bend v (Finset.mem_compl.mp hv)
      rw [h2, Finset.sum_const, smul_eq_mul, Finset.card_compl, mul_comm]
    rw [hcompl]
  have hnoniso_le : ((Finset.univ : Finset S.V).filter fun v => 0 < S.deg v).card ≤ Fintype.card S.V := by
    simpa using Finset.card_filter_le (Finset.univ : Finset S.V) (fun v => 0 < S.deg v)
  have hcard_le : Vorig.card ≤ Fintype.card S.V := Finset.card_le_univ Vorig
  have hlower : 2 * Real.pi * ((Eorig : ℝ) - (Vorig.card : ℝ)) ≤
      ∑ d : S.SPDart, (Real.pi - S.intAngle d) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      S.sum_intAngle_all, hsum_deg_all]
    have hsub : ((Fintype.card S.V - Vorig.card : ℕ) : ℝ) =
        (Fintype.card S.V : ℝ) - (Vorig.card : ℝ) := Nat.cast_sub hcard_le
    have hni : (((Finset.univ : Finset S.V).filter fun v => 0 < S.deg v).card : ℝ) ≤
        (Fintype.card S.V : ℝ) := by exact_mod_cast hnoniso_le
    push_cast
    rw [hsub]
    nlinarith [Real.pi_pos]
  -- Upper bound: ∑ f, faceTurnSum f ≤ (2π / 3) * (2 * Eorig)
  have hstart_sum : ∑ f : Faces,
      (((Finset.univ : Finset (Fin (S.facePeriod (Quotient.out f)))).filter fun i =>
        (S.faceDart (Quotient.out f) i).1.1 ∈ Vorig).card : ℝ) = (2 * Eorig : ℝ) := by
    have h1 := hsum_faces (fun d => if d.1.1 ∈ Vorig then (1 : ℝ) else 0)
    have hrhs : ∀ f : Faces,
        ∑ i : Fin (S.facePeriod (Quotient.out f)),
          (if (S.faceDart (Quotient.out f) i).1.1 ∈ Vorig then (1 : ℝ) else 0) =
        (((Finset.univ : Finset (Fin (S.facePeriod (Quotient.out f)))).filter fun i =>
          (S.faceDart (Quotient.out f) i).1.1 ∈ Vorig).card : ℝ) := fun f => by
      rw [Finset.sum_boole]
    simp_rw [hrhs] at h1
    rw [← h1]
    -- Count darts d with d.1.1 ∈ Vorig = ∑ v ∈ Vorig, deg v = 2 * Eorig
    let e : S.SPDart ≃ Σ v : S.V, {w : S.V // S.G.Adj v w} :=
      { toFun := fun d => ⟨d.1.1, ⟨d.1.2, d.2⟩⟩
        invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
    have hinner : ∀ v : S.V,
        ∑ w : {w : S.V // S.G.Adj v w}, (if (e.symm ⟨v, w⟩).1.1 ∈ Vorig then (1 : ℝ) else 0) =
          if v ∈ Vorig then (S.deg v : ℝ) else 0 := by
      intro v
      change ∑ _w : {w : S.V // S.G.Adj v w}, (if v ∈ Vorig then (1 : ℝ) else 0) = _
      split_ifs with hv
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        dsimp only [deg, nbrFinset]
        rw [← Fintype.card_coe]
        let ev : {w : S.V // S.G.Adj v w} ≃ {w : S.V // w ∈ S.G.neighborFinset v} :=
          { toFun := fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩
            invFun := fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact_mod_cast Fintype.card_congr ev
      · simp
    simp_rw [hinner]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact_mod_cast hsum_orig
  have hupper : ∑ d : S.SPDart, (Real.pi - S.intAngle d) ≤
      (2 * Real.pi / 3) * (2 * Eorig : ℝ) := by
    rw [hsum_faces (fun d => Real.pi - S.intAngle d)]
    calc ∑ f : Faces, S.faceTurnSum (Quotient.out f)
        ≤ ∑ f : Faces, (2 * Real.pi / 3) *
            (((Finset.univ : Finset (Fin (S.facePeriod (Quotient.out f)))).filter fun i =>
              (S.faceDart (Quotient.out f) i).1.1 ∈ Vorig).card : ℝ) := by
          refine Finset.sum_le_sum fun f _ => ?_
          set cnt := ((Finset.univ : Finset (Fin (S.facePeriod (Quotient.out f)))).filter fun i =>
            (S.faceDart (Quotient.out f) i).1.1 ∈ Vorig).card
          by_cases hlt : cnt < 3
          · have hle0 := hsmall_face (Quotient.out f) hlt
            have hnn : 0 ≤ (2 * Real.pi / 3) * (cnt : ℝ) := by positivity
            linarith
          · have hge3 : (3 : ℝ) ≤ (cnt : ℝ) := by exact_mod_cast (show 3 ≤ cnt by omega)
            have hle := S.faceTurnSum_le_two_pi (Quotient.out f)
            nlinarith [Real.pi_pos]
      _ = (2 * Real.pi / 3) * ∑ f : Faces,
            (((Finset.univ : Finset (Fin (S.facePeriod (Quotient.out f)))).filter fun i =>
              (S.faceDart (Quotient.out f) i).1.1 ∈ Vorig).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ = (2 * Real.pi / 3) * (2 * Eorig : ℝ) := by rw [hstart_sum]
  have hreal : (Eorig : ℝ) ≤ 3 * (Vorig.card : ℝ) := by
    have hcomb : 2 * Real.pi * ((Eorig : ℝ) - (Vorig.card : ℝ)) ≤
        (2 * Real.pi / 3) * (2 * Eorig : ℝ) := hlower.trans hupper
    nlinarith [Real.pi_pos]
  exact_mod_cast hreal

end StraightPlanarGraph

/-! ### Part 4: Good Drawings and the Crossing Lemma -/

/-- Strict lexicographic order on `ℂ`, used to canonically orient undirected edges. -/
def cLt (a b : ℂ) : Prop :=
  a.re < b.re ∨ (a.re = b.re ∧ a.im < b.im)

lemma cLt_irrefl (a : ℂ) : ¬cLt a a := by
  rintro (h | ⟨_, h⟩) <;> linarith

lemma cLt_asymm {a b : ℂ} (h : cLt a b) : ¬cLt b a := by
  rcases h with h1 | ⟨h1, h2⟩ <;> rintro (h3 | ⟨h3, h4⟩) <;> linarith

lemma cLt_total {a b : ℂ} (hne : a ≠ b) : cLt a b ∨ cLt b a := by
  rcases lt_trichotomy a.re b.re with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy a.im b.im with hlt | him | hgt
    · exact Or.inl (Or.inr ⟨heq, hlt⟩)
    · exact (hne (Complex.ext heq him)).elim
    · exact Or.inr (Or.inr ⟨heq.symm, hgt⟩)
  · exact Or.inr (Or.inl hgt)

/-- 2D cross product of two complex vectors. -/
def cross2 (u v : ℂ) : ℝ :=
  u.re * v.im - u.im * v.re

lemma cross2_self (u : ℂ) : cross2 u u = 0 := by
  dsimp only [cross2]; ring

lemma cross2_neg_left (u v : ℂ) : cross2 (-u) v = -cross2 u v := by
  dsimp only [cross2]; simp; ring

lemma cross2_neg_right (u v : ℂ) : cross2 u (-v) = -cross2 u v := by
  dsimp only [cross2]; simp; ring

lemma cross2_antisymm (u v : ℂ) : cross2 u v = -cross2 v u := by
  dsimp only [cross2]; ring

lemma cross2_add_left (u₁ u₂ v : ℂ) : cross2 (u₁ + u₂) v = cross2 u₁ v + cross2 u₂ v := by
  dsimp only [cross2]; simp; ring

lemma cross2_add_right (u v₁ v₂ : ℂ) : cross2 u (v₁ + v₂) = cross2 u v₁ + cross2 u v₂ := by
  dsimp only [cross2]; simp; ring

lemma cross2_smul_left (c : ℝ) (u v : ℂ) : cross2 ((c : ℂ) * u) v = c * cross2 u v := by
  dsimp only [cross2]; simp; ring

lemma cross2_smul_right (c : ℝ) (u v : ℂ) : cross2 u ((c : ℂ) * v) = c * cross2 u v := by
  dsimp only [cross2]; simp; ring

/-- Two non-parallel lines intersect in at most one point. -/
lemma eq_of_mem_lines_cross2_ne {a₁ b₁ a₂ b₂ x y : ℂ}
    (hcr : cross2 (b₁ - a₁) (b₂ - a₂) ≠ 0)
    (hx1 : ∃ t : ℝ, x = a₁ + (t : ℂ) * (b₁ - a₁))
    (hy1 : ∃ t : ℝ, y = a₁ + (t : ℂ) * (b₁ - a₁))
    (hx2 : ∃ s : ℝ, x = a₂ + (s : ℂ) * (b₂ - a₂))
    (hy2 : ∃ s : ℝ, y = a₂ + (s : ℂ) * (b₂ - a₂)) : x = y := by
  obtain ⟨tx, rfl⟩ := hx1
  obtain ⟨ty, rfl⟩ := hy1
  obtain ⟨sx, hsx⟩ := hx2
  obtain ⟨sy, hsy⟩ := hy2
  have hdiff : ((tx - ty : ℝ) : ℂ) * (b₁ - a₁) = ((sx - sy : ℝ) : ℂ) * (b₂ - a₂) := by
    push_cast; linear_combination hsx - hsy
  have h0 : cross2 (((tx - ty : ℝ) : ℂ) * (b₁ - a₁)) (b₂ - a₂) = 0 := by
    rw [hdiff, cross2_smul_left, cross2_self, mul_zero]
  rw [cross2_smul_left] at h0
  have htx : tx - ty = 0 := (mul_eq_zero.mp h0).resolve_right hcr
  have : tx = ty := sub_eq_zero.mp htx
  rw [this]

lemma mem_openSegment_iff_param {a b x : ℂ} :
    x ∈ openSegment ℝ a b ↔ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = a + (t : ℂ) * (b - a) := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨t, ht, by linarith, ?_⟩
    have hs' : s = 1 - t := by linarith
    rw [hs']
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring

lemma mem_segment_iff_param {a b x : ℂ} :
    x ∈ segment ℝ a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = a + (t : ℂ) * (b - a) := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨t, ht, by linarith, ?_⟩
    have hs' : s = 1 - t := by linarith
    rw [hs']
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring

/-- Canonically oriented edges of a simple graph on a finite set `V ⊂ ℂ`. -/
abbrev CanonEdge {V : Finset ℂ} (H : SimpleGraph V) : Type :=
  { p : V × V // H.Adj p.1 p.2 ∧ cLt (p.1 : ℂ) (p.2 : ℂ) }

open scoped Classical in
lemma card_canonEdge_eq_card_edgeFinset {V : Finset ℂ} (H : SimpleGraph V) :
    Fintype.card (CanonEdge H) = H.edgeFinset.card := by
  rw [← Fintype.card_coe]
  let f : CanonEdge H → { e : Sym2 V // e ∈ H.edgeFinset } :=
    fun e => ⟨s(e.1.1, e.1.2), H.mem_edgeFinset.mpr e.2.1⟩
  have hinj : Function.Injective f := by
    intro e₁ e₂ h
    have hsym : s(e₁.1.1, e₁.1.2) = s(e₂.1.1, e₂.1.2) := congr_arg Subtype.val h
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso
      have hc1 := e₁.2.2
      have hc2 := e₂.2.2
      rw [h1, h2] at hc1
      exact cLt_asymm hc1 hc2
  have hsurj : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := H.mem_edgeFinset.mp he
      have hne : (u : ℂ) ≠ (v : ℂ) := fun h => H.ne_of_adj hadj (Subtype.ext h)
      rcases cLt_total hne with hlt | hgt
      · exact ⟨⟨(u, v), hadj, hlt⟩, Subtype.ext rfl⟩
      · exact ⟨⟨(v, u), hadj.symm, hgt⟩, Subtype.ext (Sym2.eq_swap)⟩
  exact Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

/-- A simple polygonal arc from `a` to `b` in `ℂ`. -/
structure PolyArc (a b : ℂ) where
  k : ℕ
  hk : 1 ≤ k
  pts : Fin (k + 1) → ℂ
  hstart : pts ⟨0, by omega⟩ = a
  hend : pts ⟨k, by omega⟩ = b
  hinj : Function.Injective pts
  hno_pt_on_seg : ∀ (i : Fin k) (j : Fin (k + 1)),
    pts j ∉ openSegment ℝ (pts ⟨i.1, by omega⟩) (pts ⟨i.1 + 1, by omega⟩)
  hdisj_seg : ∀ (i j : Fin k), i ≠ j →
    Disjoint (openSegment ℝ (pts ⟨i.1, by omega⟩) (pts ⟨i.1 + 1, by omega⟩))
             (openSegment ℝ (pts ⟨j.1, by omega⟩) (pts ⟨j.1 + 1, by omega⟩))

namespace PolyArc

def segStart {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) : ℂ :=
  A.pts ⟨i.1, by omega⟩

def segEnd {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) : ℂ :=
  A.pts ⟨i.1 + 1, by omega⟩

def segOpen {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) : Set ℂ :=
  openSegment ℝ (A.segStart i) (A.segEnd i)

def segClosed {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) : Set ℂ :=
  segment ℝ (A.segStart i) (A.segEnd i)

def isBend {a b : ℂ} (A : PolyArc a b) (j : Fin (A.k + 1)) : Prop :=
  0 < j.1 ∧ j.1 < A.k

lemma seg_ne {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) :
    A.segStart i ≠ A.segEnd i := by
  intro h
  have := A.hinj h
  have hval := congr_arg Fin.val this
  dsimp at hval
  omega

lemma a_ne_b {a b : ℂ} (A : PolyArc a b) : a ≠ b := by
  intro h
  have hval := congr_arg Fin.val (A.hinj (A.hstart.trans (h.trans A.hend.symm)))
  dsimp at hval
  have := A.hk; omega

end PolyArc

/-- A polygonal drawing of a simple graph `H` on `V ⊂ ℂ` in which vertices and bend vertices
are pairwise disjoint and avoid all open segments, and any two intersecting open segments of
distinct edges cross transversely (`cross2 ≠ 0`). -/
structure GoodDrawing (V : Finset ℂ) (H : SimpleGraph V) where
  arc : (e : CanonEdge H) → PolyArc (e.1.1 : ℂ) (e.1.2 : ℂ)
  hvert_not_bend : ∀ (e : CanonEdge H) (j : Fin ((arc e).k + 1)),
    (arc e).isBend j → (arc e).pts j ∉ (V : Set ℂ)
  hvert_not_seg : ∀ (e : CanonEdge H) (i : Fin (arc e).k) (v : V),
    (v : ℂ) ∉ (arc e).segOpen i
  hbend_disj : ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ →
    ∀ (j₁ : Fin ((arc e₁).k + 1)) (j₂ : Fin ((arc e₂).k + 1)),
      (arc e₁).isBend j₁ → (arc e₂).isBend j₂ → (arc e₁).pts j₁ ≠ (arc e₂).pts j₂
  hbend_not_seg : ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ →
    ∀ (j₁ : Fin ((arc e₁).k + 1)) (i₂ : Fin (arc e₂).k),
      (arc e₁).isBend j₁ → (arc e₁).pts j₁ ∉ (arc e₂).segOpen i₂
  hseg_transverse : ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ →
    ∀ (i₁ : Fin (arc e₁).k) (i₂ : Fin (arc e₂).k),
      ((arc e₁).segOpen i₁ ∩ (arc e₂).segOpen i₂).Nonempty →
      cross2 ((arc e₁).segEnd i₁ - (arc e₁).segStart i₁)
             ((arc e₂).segEnd i₂ - (arc e₂).segStart i₂) ≠ 0

namespace GoodDrawing

open scoped Classical

noncomputable def segCrossCount {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₁ e₂ : CanonEdge H) : ℕ :=
  ((Finset.univ : Finset (Fin (D.arc e₁).k × Fin (D.arc e₂).k)).filter fun p =>
    ((D.arc e₁).segOpen p.1 ∩ (D.arc e₂).segOpen p.2).Nonempty).card

lemma segCrossCount_comm {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₁ e₂ : CanonEdge H) :
    D.segCrossCount e₁ e₂ = D.segCrossCount e₂ e₁ := by
  dsimp only [segCrossCount]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [Set.inter_comm]
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
  · intro q hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rwa [Set.inter_comm]

noncomputable def ordCrossings {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) : ℕ :=
  ∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
    D.segCrossCount e₁ e₂

lemma ordCrossings_eq_zero_iff {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) :
    D.ordCrossings = 0 ↔
      ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ →
        ∀ (i₁ : Fin (D.arc e₁).k) (i₂ : Fin (D.arc e₂).k),
          Disjoint ((D.arc e₁).segOpen i₁) ((D.arc e₂).segOpen i₂) := by
  dsimp only [ordCrossings, segCrossCount]
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left, Finset.mem_erase,
    and_true, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h e₁ e₂ hne i₁ i₂
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact h e₁ e₂ hne.symm (x := (i₁, i₂)) ⟨z, hz1, hz2⟩
  · intro h e₁ e₂ hne p ⟨z, hz1, hz2⟩
    exact Set.disjoint_left.mp (h e₁ e₂ hne.symm p.1 p.2) hz1 hz2

/-- Subdivided vertex set of a `GoodDrawing`: original vertices plus all arc vertices. -/
noncomputable def subdivV {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) : Finset ℂ :=
  V ∪ (Finset.univ : Finset (CanonEdge H)).biUnion fun e =>
    (Finset.univ : Finset (Fin ((D.arc e).k + 1))).image (D.arc e).pts

lemma subdivV_superset {V : Finset ℂ} {H : SimpleGraph V} (D : GoodDrawing V H) :
    V ⊆ D.subdivV := Finset.subset_union_left

lemma pt_mem_subdivV {V : Finset ℂ} {H : SimpleGraph V} (D : GoodDrawing V H)
    (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)) : (D.arc e).pts j ∈ D.subdivV :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)

lemma bend_of_mem_subdivV_not_V {V : Finset ℂ} {H : SimpleGraph V} (D : GoodDrawing V H)
    {z : ℂ} (hz : z ∈ D.subdivV) (hzV : z ∉ V) :
    ∃ (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)), (D.arc e).isBend j ∧ (D.arc e).pts j = z := by
  rcases Finset.mem_union.mp hz with h | h
  · exact (hzV h).elim
  · rcases Finset.mem_biUnion.mp h with ⟨e, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨j, _, rfl⟩
    refine ⟨e, j, ?_, rfl⟩
    constructor
    · by_contra hle; push Not at hle
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj0, (D.arc e).hstart] at hzV
      exact hzV e.1.1.2
    · by_contra hge; push Not at hge
      have hjk : j = ⟨(D.arc e).k, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
      rw [hjk, (D.arc e).hend] at hzV
      exact hzV e.1.2.2

lemma seg_endpoints_uniq {V : Finset ℂ} {H : SimpleGraph V} (D : GoodDrawing V H)
    (e₁ e₂ : CanonEdge H) (i₁ : Fin (D.arc e₁).k) (i₂ : Fin (D.arc e₂).k)
    (heq : ({(D.arc e₁).segStart i₁, (D.arc e₁).segEnd i₁} : Set ℂ) =
      ({(D.arc e₂).segStart i₂, (D.arc e₂).segEnd i₂} : Set ℂ)) :
    e₁ = e₂ ∧ i₁.1 = i₂.1 := by
  have hmem_s : (D.arc e₁).segStart i₁ = (D.arc e₂).segStart i₂ ∨
      (D.arc e₁).segStart i₁ = (D.arc e₂).segEnd i₂ := by
    have : (D.arc e₁).segStart i₁ ∈ ({(D.arc e₂).segStart i₂, (D.arc e₂).segEnd i₂} : Set ℂ) := by
      rw [← heq]; left; rfl
    simpa using this
  have hmem_e : (D.arc e₁).segEnd i₁ = (D.arc e₂).segStart i₂ ∨
      (D.arc e₁).segEnd i₁ = (D.arc e₂).segEnd i₂ := by
    have : (D.arc e₁).segEnd i₁ ∈ ({(D.arc e₂).segStart i₂, (D.arc e₂).segEnd i₂} : Set ℂ) := by
      rw [← heq]; right; rfl
    simpa using this
  have he_eq : e₁ = e₂ := by
    by_contra hne
    by_cases hb1 : (D.arc e₁).isBend ⟨i₁.1, by omega⟩
    · rcases hmem_s with h | h
      · by_cases hb2 : (D.arc e₂).isBend ⟨i₂.1, by omega⟩
        · exact D.hbend_disj e₁ e₂ hne _ _ hb1 hb2 h
        · have hV2 : (D.arc e₂).segStart i₂ ∈ (V : Set ℂ) := by
            dsimp only [PolyArc.isBend] at hb2
            have hi2 : i₂.1 = 0 := by have := i₂.2; omega
            have : (⟨i₂.1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨0, by omega⟩ := Fin.ext hi2
            dsimp only [PolyArc.segStart]; rw [this, (D.arc e₂).hstart]; exact e₂.1.1.2
          exact D.hvert_not_bend e₁ _ hb1 (by change (D.arc e₁).segStart i₁ ∈ (V : Set ℂ); rw [h]; exact hV2)
      · by_cases hb2 : (D.arc e₂).isBend ⟨i₂.1 + 1, by omega⟩
        · exact D.hbend_disj e₁ e₂ hne _ _ hb1 hb2 h
        · have hV2 : (D.arc e₂).segEnd i₂ ∈ (V : Set ℂ) := by
            dsimp only [PolyArc.isBend] at hb2
            have hi2 : i₂.1 + 1 = (D.arc e₂).k := by have := i₂.2; omega
            have : (⟨i₂.1 + 1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨(D.arc e₂).k, by omega⟩ := Fin.ext hi2
            dsimp only [PolyArc.segEnd]; rw [this, (D.arc e₂).hend]; exact e₂.1.2.2
          exact D.hvert_not_bend e₁ _ hb1 (by change (D.arc e₁).segStart i₁ ∈ (V : Set ℂ); rw [h]; exact hV2)
    · by_cases hb1' : (D.arc e₁).isBend ⟨i₁.1 + 1, by omega⟩
      · rcases hmem_e with h | h
        · by_cases hb2 : (D.arc e₂).isBend ⟨i₂.1, by omega⟩
          · exact D.hbend_disj e₁ e₂ hne _ _ hb1' hb2 h
          · have hV2 : (D.arc e₂).segStart i₂ ∈ (V : Set ℂ) := by
              dsimp only [PolyArc.isBend] at hb2
              have hi2 : i₂.1 = 0 := by have := i₂.2; omega
              have : (⟨i₂.1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨0, by omega⟩ := Fin.ext hi2
              dsimp only [PolyArc.segStart]; rw [this, (D.arc e₂).hstart]; exact e₂.1.1.2
            exact D.hvert_not_bend e₁ _ hb1' (by change (D.arc e₁).segEnd i₁ ∈ (V : Set ℂ); rw [h]; exact hV2)
        · by_cases hb2 : (D.arc e₂).isBend ⟨i₂.1 + 1, by omega⟩
          · exact D.hbend_disj e₁ e₂ hne _ _ hb1' hb2 h
          · have hV2 : (D.arc e₂).segEnd i₂ ∈ (V : Set ℂ) := by
              dsimp only [PolyArc.isBend] at hb2
              have hi2 : i₂.1 + 1 = (D.arc e₂).k := by have := i₂.2; omega
              have : (⟨i₂.1 + 1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨(D.arc e₂).k, by omega⟩ := Fin.ext hi2
              dsimp only [PolyArc.segEnd]; rw [this, (D.arc e₂).hend]; exact e₂.1.2.2
            exact D.hvert_not_bend e₁ _ hb1' (by change (D.arc e₁).segEnd i₁ ∈ (V : Set ℂ); rw [h]; exact hV2)
      · dsimp only [PolyArc.isBend] at hb1 hb1'
        have hi1 : i₁.1 = 0 := by have := i₁.2; omega
        have hk1 : (D.arc e₁).k = 1 := by have := i₁.2; omega
        have hs1 : (D.arc e₁).segStart i₁ = (e₁.1.1 : ℂ) := by
          dsimp only [PolyArc.segStart]
          rw [show (⟨i₁.1, by omega⟩ : Fin ((D.arc e₁).k + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
            (D.arc e₁).hstart]
        have he1 : (D.arc e₁).segEnd i₁ = (e₁.1.2 : ℂ) := by
          dsimp only [PolyArc.segEnd]
          rw [show (⟨i₁.1 + 1, by omega⟩ : Fin ((D.arc e₁).k + 1)) = ⟨(D.arc e₁).k, by omega⟩ from Fin.ext (by dsimp; omega),
            (D.arc e₁).hend]
        have hnb2s : ¬(D.arc e₂).isBend ⟨i₂.1, by omega⟩ := by
          intro hb2
          have hm : (D.arc e₂).segStart i₂ ∈ ({(D.arc e₁).segStart i₁, (D.arc e₁).segEnd i₁} : Set ℂ) := by
            rw [heq]; left; rfl
          rw [hs1, he1] at hm
          rcases hm with h | h
          · exact D.hvert_not_bend e₂ _ hb2 (by change (D.arc e₂).segStart i₂ ∈ (V : Set ℂ); rw [h]; exact e₁.1.1.2)
          · exact D.hvert_not_bend e₂ _ hb2 (by change (D.arc e₂).segStart i₂ ∈ (V : Set ℂ); rw [Set.mem_singleton_iff.mp h]; exact e₁.1.2.2)
        have hnb2e : ¬(D.arc e₂).isBend ⟨i₂.1 + 1, by omega⟩ := by
          intro hb2
          have hm : (D.arc e₂).segEnd i₂ ∈ ({(D.arc e₁).segStart i₁, (D.arc e₁).segEnd i₁} : Set ℂ) := by
            rw [heq]; right; rfl
          rw [hs1, he1] at hm
          rcases hm with h | h
          · exact D.hvert_not_bend e₂ _ hb2 (by change (D.arc e₂).segEnd i₂ ∈ (V : Set ℂ); rw [h]; exact e₁.1.1.2)
          · exact D.hvert_not_bend e₂ _ hb2 (by change (D.arc e₂).segEnd i₂ ∈ (V : Set ℂ); rw [Set.mem_singleton_iff.mp h]; exact e₁.1.2.2)
        dsimp only [PolyArc.isBend] at hnb2s hnb2e
        have hi2 : i₂.1 = 0 := by have := i₂.2; omega
        have hk2 : (D.arc e₂).k = 1 := by have := i₂.2; omega
        have hs2 : (D.arc e₂).segStart i₂ = (e₂.1.1 : ℂ) := by
          dsimp only [PolyArc.segStart]
          rw [show (⟨i₂.1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
            (D.arc e₂).hstart]
        have he2 : (D.arc e₂).segEnd i₂ = (e₂.1.2 : ℂ) := by
          dsimp only [PolyArc.segEnd]
          rw [show (⟨i₂.1 + 1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨(D.arc e₂).k, by omega⟩ from Fin.ext (by dsimp; omega),
            (D.arc e₂).hend]
        rw [hs1, hs2, he2] at hmem_s
        rw [he1, hs2, he2] at hmem_e
        rcases hmem_s with hs | hs
        · rcases hmem_e with he | he
          · exact (D.arc e₁).a_ne_b (hs.trans he.symm)
          · exact hne (Subtype.ext (Prod.ext (Subtype.ext hs) (Subtype.ext he)))
        · rcases hmem_e with he | he
          · exact cLt_asymm e₁.2.2 (hs ▸ he ▸ e₂.2.2)
          · exact (D.arc e₁).a_ne_b (hs.trans he.symm)
  subst he_eq
  refine ⟨rfl, ?_⟩
  rcases hmem_s with h | h
  · have := congr_arg Fin.val ((D.arc e₁).hinj h); dsimp at this; exact this
  · rcases hmem_e with h' | h'
    · have h1 := congr_arg Fin.val ((D.arc e₁).hinj h)
      have h2 := congr_arg Fin.val ((D.arc e₁).hinj h')
      dsimp at h1 h2; omega
    · have h2 := congr_arg Fin.val ((D.arc e₁).hinj h'); dsimp at h2; omega

/-- Subdivided `StraightPlanarGraph` of a crossing-free `GoodDrawing`. -/
noncomputable def subdivGraph {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) : StraightPlanarGraph where
  V := D.subdivV
  G :=
    { Adj := fun x y =>
        ∃ (e : CanonEdge H) (i : Fin (D.arc e).k),
          ((x : ℂ) = (D.arc e).segStart i ∧ (y : ℂ) = (D.arc e).segEnd i) ∨
          ((x : ℂ) = (D.arc e).segEnd i ∧ (y : ℂ) = (D.arc e).segStart i)
      symm := ⟨fun _ _ ⟨e, i, h⟩ => ⟨e, i, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun _ ⟨e, i, h⟩ => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (D.arc e).seg_ne i (h1.symm.trans h2)
        · exact (D.arc e).seg_ne i (h2.symm.trans h1)⟩ }
  no_vert_on_edge := fun u v w ⟨e, i, huv⟩ hw => by
    have hw' : (w : ℂ) ∈ (D.arc e).segOpen i := by
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hw
      · rw [openSegment_symm] at hw; rwa [h2, h1] at hw
    by_cases hwV : (w : ℂ) ∈ V
    · exact D.hvert_not_seg e i ⟨w.1, hwV⟩ hw'
    · obtain ⟨e', j', hjb, hpt⟩ := D.bend_of_mem_subdivV_not_V w.2 hwV
      by_cases hee : e' = e
      · subst hee; rw [← hpt] at hw'; exact (D.arc e').hno_pt_on_seg i j' hw'
      · rw [← hpt] at hw'; exact D.hbend_not_seg e' e hee j' i hjb hw'
  disj_edges := fun u₁ v₁ u₂ v₂ ⟨e₁, i₁, h1⟩ ⟨e₂, i₂, h2⟩ hne => by
    have hdisj_all := (D.ordCrossings_eq_zero_iff).mp h0
    have hopen1 : openSegment ℝ (u₁ : ℂ) (v₁ : ℂ) = (D.arc e₁).segOpen i₁ := by
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; rfl
      · rw [openSegment_symm, hb, ha]; rfl
    have hopen2 : openSegment ℝ (u₂ : ℂ) (v₂ : ℂ) = (D.arc e₂).segOpen i₂ := by
      rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; rfl
      · rw [openSegment_symm, hb, ha]; rfl
    rw [hopen1, hopen2]
    by_cases hee : e₁ = e₂
    · subst hee
      have hi_ne : i₁ ≠ i₂ := by
        intro hi; subst hi
        apply hne
        rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · exact congr_arg₂ (fun x y => s(x, y)) (Subtype.ext (ha1.trans ha2.symm)) (Subtype.ext (hb1.trans hb2.symm))
        · rw [Sym2.eq_swap]; exact congr_arg₂ (fun x y => s(x, y)) (Subtype.ext (hb1.trans ha2.symm)) (Subtype.ext (ha1.trans hb2.symm))
        · rw [Sym2.eq_swap]; exact congr_arg₂ (fun x y => s(x, y)) (Subtype.ext (hb1.trans ha2.symm)) (Subtype.ext (ha1.trans hb2.symm))
        · exact congr_arg₂ (fun x y => s(x, y)) (Subtype.ext (ha1.trans ha2.symm)) (Subtype.ext (hb1.trans hb2.symm))
      exact (D.arc e₁).hdisj_seg i₁ i₂ hi_ne
    · exact hdisj_all e₁ e₂ hee i₁ i₂

noncomputable def subdivDartMk {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (e : CanonEdge H) (fwd : Bool) (i : Fin (D.arc e).k) : (D.subdivGraph h0).SPDart :=
  if fwd then
    ⟨(⟨(D.arc e).segStart i, D.pt_mem_subdivV e _⟩, ⟨(D.arc e).segEnd i, D.pt_mem_subdivV e _⟩),
      ⟨e, i, Or.inl ⟨rfl, rfl⟩⟩⟩
  else
    ⟨(⟨(D.arc e).segEnd i, D.pt_mem_subdivV e _⟩, ⟨(D.arc e).segStart i, D.pt_mem_subdivV e _⟩),
      ⟨e, i, Or.inr ⟨rfl, rfl⟩⟩⟩

lemma subdivDartMk_surj {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) (d : (D.subdivGraph h0).SPDart) :
    ∃ (e : CanonEdge H) (fwd : Bool) (i : Fin (D.arc e).k), d = D.subdivDartMk h0 e fwd i := by
  obtain ⟨e, i, h⟩ := d.2
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨e, true, i, Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))⟩
  · exact ⟨e, false, i, Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))⟩

lemma subdivDartMk_inj {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (e₁ e₂ : CanonEdge H) (f₁ f₂ : Bool)
    (i₁ : Fin (D.arc e₁).k) (i₂ : Fin (D.arc e₂).k)
    (heq : D.subdivDartMk h0 e₁ f₁ i₁ = D.subdivDartMk h0 e₂ f₂ i₂) :
    e₁ = e₂ ∧ f₁ = f₂ ∧ i₁.1 = i₂.1 := by
  have hset : ({(D.arc e₁).segStart i₁, (D.arc e₁).segEnd i₁} : Set ℂ) =
      ({(D.arc e₂).segStart i₂, (D.arc e₂).segEnd i₂} : Set ℂ) := by
    have h1 : ((D.subdivDartMk h0 e₁ f₁ i₁).1.1 : ℂ) = ((D.subdivDartMk h0 e₂ f₂ i₂).1.1 : ℂ) :=
      congr_arg (fun d : (D.subdivGraph h0).SPDart => (d.1.1 : ℂ)) heq
    have h2 : ((D.subdivDartMk h0 e₁ f₁ i₁).1.2 : ℂ) = ((D.subdivDartMk h0 e₂ f₂ i₂).1.2 : ℂ) :=
      congr_arg (fun d : (D.subdivGraph h0).SPDart => (d.1.2 : ℂ)) heq
    cases f₁ <;> cases f₂ <;>
      simp only [subdivDartMk, Bool.false_eq_true, ↓reduceIte] at h1 h2
    · rw [h1, h2]
    · rw [h1, h2, Set.pair_comm]
    · rw [h1, h2, Set.pair_comm]
    · rw [h1, h2]
  obtain ⟨he, hi⟩ := D.seg_endpoints_uniq e₁ e₂ i₁ i₂ hset
  subst he
  have hi' : i₁ = i₂ := Fin.ext hi
  subst hi'
  refine ⟨rfl, ?_, rfl⟩
  by_contra hf
  have h1 : ((D.subdivDartMk h0 e₁ f₁ i₁).1.1 : ℂ) = ((D.subdivDartMk h0 e₁ f₂ i₁).1.1 : ℂ) :=
    congr_arg (fun d : (D.subdivGraph h0).SPDart => (d.1.1 : ℂ)) heq
  cases f₁ <;> cases f₂
  · exact hf rfl
  · simp only [subdivDartMk, Bool.false_eq_true, ↓reduceIte] at h1; exact (D.arc e₁).seg_ne i₁ h1.symm
  · simp only [subdivDartMk, Bool.false_eq_true, ↓reduceIte] at h1; exact (D.arc e₁).seg_ne i₁ h1
  · exact hf rfl

lemma subdivGraph_deg_bend {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (v : (D.subdivGraph h0).V) (hv : (v : ℂ) ∉ V) :
    (D.subdivGraph h0).deg v = 2 := by
  let S := D.subdivGraph h0
  obtain ⟨e, j, hjb, hpt⟩ := D.bend_of_mem_subdivV_not_V v.2 hv
  let pPrev : S.V := ⟨(D.arc e).pts ⟨j.1 - 1, by have := j.2; omega⟩, D.pt_mem_subdivV e _⟩
  let pNext : S.V := ⟨(D.arc e).pts ⟨j.1 + 1, by have := hjb.2; omega⟩, D.pt_mem_subdivV e _⟩
  have hne : pPrev ≠ pNext := by
    intro h
    have hval := congr_arg Fin.val ((D.arc e).hinj (congr_arg Subtype.val h))
    dsimp at hval; omega
  have hnbr_eq : S.nbrFinset v = {pPrev, pNext} := by
    ext w
    rw [StraightPlanarGraph.nbrFinset, SimpleGraph.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e', i', hvw⟩
      have hfind : ∀ (j' : Fin ((D.arc e').k + 1)), (D.arc e').pts j' = (v : ℂ) →
          e' = e ∧ j'.1 = j.1 := by
        intro j' hj'
        have hjb' : (D.arc e').isBend j' := by
          constructor
          · by_contra h0'; push Not at h0'
            have : j' = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this, (D.arc e').hstart] at hj'; exact hv (hj' ▸ e'.1.1.2)
          · by_contra hk; push Not at hk
            have : j' = ⟨(D.arc e').k, by omega⟩ := Fin.ext (by dsimp; have := j'.2; omega)
            rw [this, (D.arc e').hend] at hj'; exact hv (hj' ▸ e'.1.2.2)
        have he' : e' = e := by
          by_contra hne'
          exact D.hbend_disj e' e hne' j' j hjb' hjb (hj'.trans hpt.symm)
        subst he'
        exact ⟨rfl, congr_arg Fin.val ((D.arc e').hinj (hj'.trans hpt.symm))⟩
      rcases hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, hi⟩ := hfind ⟨i'.1, by omega⟩ h1.symm
        right; apply Subtype.ext; rw [h2]; dsimp [pNext, PolyArc.segEnd]
        congr 1; exact Fin.ext (by dsimp at hi ⊢; omega)
      · obtain ⟨rfl, hi⟩ := hfind ⟨i'.1 + 1, by omega⟩ h1.symm
        left; apply Subtype.ext; rw [h2]; dsimp [pPrev, PolyArc.segStart]
        congr 1; exact Fin.ext (by dsimp at hi ⊢; omega)
    · rintro (rfl | rfl)
      · refine ⟨e, ⟨j.1 - 1, by have := hjb.2; omega⟩, Or.inr ⟨?_, rfl⟩⟩
        dsimp [PolyArc.segEnd]
        rw [show (⟨j.1 - 1 + 1, by have := hjb.1; have := hjb.2; omega⟩ : Fin ((D.arc e).k + 1)) = j from
          Fin.ext (by dsimp; have := hjb.1; omega), hpt]
      · refine ⟨e, ⟨j.1, hjb.2⟩, Or.inl ⟨?_, rfl⟩⟩
        dsimp [PolyArc.segStart]
        exact hpt.symm
  dsimp only [StraightPlanarGraph.deg]
  rw [hnbr_eq, Finset.card_pair hne]

lemma subdivGraph_sum_orig {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) :
    let S := D.subdivGraph h0
    let Vorig : Finset S.V := (Finset.univ : Finset S.V).filter fun x => (x : ℂ) ∈ V
    ∑ v ∈ Vorig, S.deg v = 2 * Fintype.card (CanonEdge H) := by
  let S := D.subdivGraph h0
  let Vorig : Finset S.V := (Finset.univ : Finset S.V).filter fun x => (x : ℂ) ∈ V
  let dartMk := D.subdivDartMk h0
  have hcard_start : ((Finset.univ : Finset S.SPDart).filter fun d => d.1.1 ∈ Vorig).card =
      2 * Fintype.card (CanonEdge H) := by
    symm
    rw [mul_comm, ← Fintype.card_bool, ← Fintype.card_prod, ← Finset.card_univ]
    refine Finset.card_bij
      (fun (p : CanonEdge H × Bool) _ =>
        dartMk p.1 p.2 (if p.2 then ⟨0, by have := (D.arc p.1).hk; omega⟩
                        else ⟨(D.arc p.1).k - 1, by have := (D.arc p.1).hk; omega⟩)) ?_ ?_ ?_
    · rintro ⟨e, fwd⟩ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      cases fwd
      · simp only [dartMk, subdivDartMk, Bool.false_eq_true, ↓reduceIte, PolyArc.segEnd]
        rw [show (⟨(D.arc e).k - 1 + 1, by have := (D.arc e).hk; omega⟩ : Fin ((D.arc e).k + 1)) =
            ⟨(D.arc e).k, by omega⟩ from Fin.ext (by dsimp; have := (D.arc e).hk; omega), (D.arc e).hend]
        exact e.1.2.2
      · simp only [dartMk, subdivDartMk, ↓reduceIte, PolyArc.segStart]
        rw [(D.arc e).hstart]
        exact e.1.1.2
    · rintro ⟨e₁, f₁⟩ _ ⟨e₂, f₂⟩ _ heq
      obtain ⟨he, hf, _⟩ := D.subdivDartMk_inj h0 e₁ e₂ f₁ f₂ _ _ heq
      exact Prod.ext he hf
    · intro d hd
      have hv : (d.1.1 : ℂ) ∈ V := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).2).2
      obtain ⟨e, f, i, rfl⟩ := D.subdivDartMk_surj h0 d
      refine ⟨(e, f), Finset.mem_univ _, ?_⟩
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [subdivDartMk, Bool.false_eq_true, ↓reduceIte] at hv
        have hb : ¬(D.arc e).isBend ⟨i.1 + 1, by omega⟩ := fun h => D.hvert_not_bend e _ h hv
        dsimp only [PolyArc.isBend] at hb
        have hi : i = ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩ :=
          Fin.ext (by dsimp; have := i.2; omega)
        rw [hi]
      · simp only [↓reduceIte]
        simp only [subdivDartMk, ↓reduceIte] at hv
        have hb : ¬(D.arc e).isBend ⟨i.1, by omega⟩ := fun h => D.hvert_not_bend e _ h hv
        dsimp only [PolyArc.isBend] at hb
        have hi : i = ⟨0, by have := (D.arc e).hk; omega⟩ :=
          Fin.ext (by dsimp; have := i.2; omega)
        rw [hi]
  rw [← hcard_start]
  let e : S.SPDart ≃ Σ v : S.V, {w : S.V // S.G.Adj v w} :=
    { toFun := fun d => ⟨d.1.1, ⟨d.1.2, d.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum_nat : ((Finset.univ : Finset S.SPDart).filter fun d => d.1.1 ∈ Vorig).card =
      ∑ d : S.SPDart, if d.1.1 ∈ Vorig then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hsum_nat, ← Equiv.sum_comp e.symm, Fintype.sum_sigma]
  have hinner : ∀ v : S.V,
      ∑ w : {w : S.V // S.G.Adj v w}, (if (e.symm ⟨v, w⟩).1.1 ∈ Vorig then 1 else 0) =
        if v ∈ Vorig then S.deg v else 0 := by
    intro v
    change ∑ _w : {w : S.V // S.G.Adj v w}, (if v ∈ Vorig then 1 else 0) = _
    split_ifs with hv
    · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      dsimp only [StraightPlanarGraph.deg, StraightPlanarGraph.nbrFinset]
      rw [← Fintype.card_coe]
      let ev : {w : S.V // S.G.Adj v w} ≃ {w : S.V // w ∈ S.G.neighborFinset v} :=
        { toFun := fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩
          invFun := fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.card_congr ev
    · simp
  simp_rw [hinner]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma subdivDartMk_true_fst {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) (e : CanonEdge H) (i : Fin (D.arc e).k) :
    ((D.subdivDartMk h0 e true i).1.1 : ℂ) = (D.arc e).segStart i := rfl

lemma subdivDartMk_true_snd {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) (e : CanonEdge H) (i : Fin (D.arc e).k) :
    ((D.subdivDartMk h0 e true i).1.2 : ℂ) = (D.arc e).segEnd i := rfl

lemma subdivDartMk_false_fst {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) (e : CanonEdge H) (i : Fin (D.arc e).k) :
    ((D.subdivDartMk h0 e false i).1.1 : ℂ) = (D.arc e).segEnd i := rfl

lemma subdivDartMk_false_snd {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) (e : CanonEdge H) (i : Fin (D.arc e).k) :
    ((D.subdivDartMk h0 e false i).1.2 : ℂ) = (D.arc e).segStart i := rfl

lemma rotCW_ne_self_of_ge_two (S : StraightPlanarGraph) (v : S.V)
    (hge2 : 2 ≤ S.deg v) (w : {w : S.V // S.G.Adj v w}) : S.rotCW v w ≠ w := by
  intro hfix
  have hpos : 0 < S.deg v := by omega
  have hfix' := congr_arg (S.nbrSorted v).symm hfix
  dsimp only [StraightPlanarGraph.rotCW, Equiv.trans_apply] at hfix'
  rw [Equiv.symm_apply_apply, dite_eq_left hpos] at hfix'
  have hval := congr_arg Fin.val hfix'
  dsimp at hval
  set j := ((S.nbrSorted v).symm w).1
  have hj : j < S.deg v := ((S.nbrSorted v).symm w).2
  by_cases hj0 : j = 0
  · rw [hj0, show 0 + S.deg v - 1 = S.deg v - 1 by omega,
      Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · rw [show j + S.deg v - 1 = (j - 1) + S.deg v by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
    omega

lemma facePeriod_iterate_eq (S : StraightPlanarGraph) (d₀ : S.SPDart) (n : ℕ) :
    S.facePeriod (S.faceNext^[n] d₀) = S.facePeriod d₀ := by
  have hiff : ∀ p : ℕ, Function.IsPeriodicPt S.faceNext p (S.faceNext^[n] d₀) ↔
      Function.IsPeriodicPt S.faceNext p d₀ := by
    intro p
    change S.faceNext^[p] (S.faceNext^[n] d₀) = S.faceNext^[n] d₀ ↔ S.faceNext^[p] d₀ = d₀
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    exact (S.faceNext.injective.iterate n).eq_iff
  have hpos0 : 0 < S.facePeriod d₀ := S.facePeriod_pos d₀
  have hpos1 : 0 < S.facePeriod (S.faceNext^[n] d₀) := S.facePeriod_pos _
  have h1 : S.facePeriod (S.faceNext^[n] d₀) ≤ S.facePeriod d₀ :=
    ((hiff _).mpr (Function.isPeriodicPt_minimalPeriod S.faceNext d₀)).minimalPeriod_le hpos0
  have h2 : S.facePeriod d₀ ≤ S.facePeriod (S.faceNext^[n] d₀) :=
    ((hiff _).mp (Function.isPeriodicPt_minimalPeriod S.faceNext (S.faceNext^[n] d₀))).minimalPeriod_le hpos1
  omega

lemma subdiv_faceNext_bend {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (e : CanonEdge H) (i : Fin (D.arc e).k) :
    (∀ (hilt : i.1 + 1 < (D.arc e).k),
      (D.subdivGraph h0).faceNext (D.subdivDartMk h0 e true i) =
        D.subdivDartMk h0 e true ⟨i.1 + 1, hilt⟩) ∧
    (∀ (hipos : 0 < i.1),
      (D.subdivGraph h0).faceNext (D.subdivDartMk h0 e false i) =
        D.subdivDartMk h0 e false ⟨i.1 - 1, by have := i.2; omega⟩) := by
  let S := D.subdivGraph h0
  let dartMk := D.subdivDartMk h0
  have hpt_mem := D.pt_mem_subdivV
  constructor
  · intro hilt
    let d := dartMk e true i
    let v := d.1.2
    have hjb : (D.arc e).isBend ⟨i.1 + 1, by have := i.2; omega⟩ := ⟨Nat.succ_pos _, hilt⟩
    have hv_not : (v : ℂ) ∉ V := fun h => D.hvert_not_bend e _ hjb h
    have hdeg2 : S.deg v = 2 := D.subdivGraph_deg_bend h0 v hv_not
    let w_in : {w : S.V // S.G.Adj v w} := ⟨d.1.1, d.2.symm⟩
    let w_out : {w : S.V // S.G.Adj v w} :=
      ⟨⟨(D.arc e).pts ⟨i.1 + 2, by omega⟩, hpt_mem e _⟩,
       ⟨e, ⟨i.1 + 1, hilt⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hw_ne : w_in ≠ w_out := by
      intro h
      have hval := congr_arg Fin.val
        ((D.arc e).hinj (congr_arg (fun x : {w : S.V // S.G.Adj v w} => (x.1 : ℂ)) h))
      dsimp [w_in, w_out, d, dartMk, subdivDartMk, PolyArc.segStart] at hval; omega
    have hrot_ne : S.rotCW v w_in ≠ w_in := rotCW_ne_self_of_ge_two S v (by omega) w_in
    have hrot_eq : S.rotCW v w_in = w_out := by
      have hcard2 : Fintype.card {w : S.V // S.G.Adj v w} = 2 := by
        rw [← hdeg2]; dsimp only [StraightPlanarGraph.deg, StraightPlanarGraph.nbrFinset]
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩,
           fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩,
           fun _ => rfl, fun _ => rfl⟩
      have huniv : ({w_in, w_out} : Finset {w : S.V // S.G.Adj v w}) = Finset.univ := by
        apply Finset.eq_univ_of_card; rw [Finset.card_pair hw_ne, hcard2]
      have hmem : S.rotCW v w_in ∈ ({w_in, w_out} : Finset _) := huniv ▸ Finset.mem_univ _
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hrot_ne
    apply Subtype.ext; apply Prod.ext
    · rfl
    · exact congr_arg Subtype.val hrot_eq
  · intro hipos
    let d := dartMk e false i
    let v := d.1.2
    have hjb : (D.arc e).isBend ⟨i.1, by have := i.2; omega⟩ := ⟨hipos, i.2⟩
    have hv_not : (v : ℂ) ∉ V := fun h => D.hvert_not_bend e _ hjb h
    have hdeg2 : S.deg v = 2 := D.subdivGraph_deg_bend h0 v hv_not
    let w_in : {w : S.V // S.G.Adj v w} := ⟨d.1.1, d.2.symm⟩
    let w_out : {w : S.V // S.G.Adj v w} :=
      ⟨⟨(D.arc e).pts ⟨i.1 - 1, by have := i.2; omega⟩, hpt_mem e _⟩,
       ⟨e, ⟨i.1 - 1, by have := i.2; omega⟩, Or.inr ⟨by
         dsimp [v, d, dartMk, subdivDartMk, PolyArc.segStart, PolyArc.segEnd]
         congr 1; exact Fin.ext (by dsimp; omega), rfl⟩⟩⟩
    have hw_ne : w_in ≠ w_out := by
      intro h
      have hval := congr_arg Fin.val
        ((D.arc e).hinj (congr_arg (fun x : {w : S.V // S.G.Adj v w} => (x.1 : ℂ)) h))
      dsimp [w_in, w_out, d, dartMk, subdivDartMk, PolyArc.segEnd] at hval; omega
    have hrot_ne : S.rotCW v w_in ≠ w_in := rotCW_ne_self_of_ge_two S v (by omega) w_in
    have hrot_eq : S.rotCW v w_in = w_out := by
      have hcard2 : Fintype.card {w : S.V // S.G.Adj v w} = 2 := by
        rw [← hdeg2]; dsimp only [StraightPlanarGraph.deg, StraightPlanarGraph.nbrFinset]
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩,
           fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩,
           fun _ => rfl, fun _ => rfl⟩
      have huniv : ({w_in, w_out} : Finset {w : S.V // S.G.Adj v w}) = Finset.univ := by
        apply Finset.eq_univ_of_card; rw [Finset.card_pair hw_ne, hcard2]
      have hmem : S.rotCW v w_in ∈ ({w_in, w_out} : Finset _) := huniv ▸ Finset.mem_univ _
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hrot_ne
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext
      change ((D.subdivDartMk h0 e false i).1.2 : ℂ) =
        ((D.subdivDartMk h0 e false ⟨i.1 - 1, by have := i.2; omega⟩).1.1 : ℂ)
      rw [D.subdivDartMk_false_snd, D.subdivDartMk_false_fst]
      dsimp only [PolyArc.segStart, PolyArc.segEnd]
      congr 1; exact Fin.ext (by dsimp; omega)
    · exact congr_arg Subtype.val hrot_eq

lemma subdiv_walk_fwd {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (e : CanonEdge H) (m : ℕ) (hm : m < (D.arc e).k) :
    (D.subdivGraph h0).faceNext^[m] (D.subdivDartMk h0 e true ⟨0, by have := (D.arc e).hk; omega⟩) =
      D.subdivDartMk h0 e true ⟨m, hm⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact (D.subdiv_faceNext_bend h0 e ⟨m, by omega⟩).1 hm

lemma subdiv_walk_bwd {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (e : CanonEdge H) (m : ℕ) (hm : m < (D.arc e).k) :
    (D.subdivGraph h0).faceNext^[m] (D.subdivDartMk h0 e false ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩) =
      D.subdivDartMk h0 e false ⟨(D.arc e).k - 1 - m, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hpos : 0 < (D.arc e).k - 1 - m := by omega
    have h := (D.subdiv_faceNext_bend h0 e ⟨(D.arc e).k - 1 - m, by omega⟩).2 hpos
    convert h using 2

lemma subdiv_step_edge {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (e : CanonEdge H) (fwd : Bool) (idx : Fin (D.arc e).k)
    (hV : ((D.subdivDartMk h0 e fwd idx).1.1 : ℂ) ∈ V) :
    (fwd = true ∧ idx.1 = 0 ∧
      ((D.subdivGraph h0).faceNext^[(D.arc e).k] (D.subdivDartMk h0 e fwd idx)).1.1 =
        ⟨(e.1.2 : ℂ), D.subdivV_superset e.1.2.2⟩) ∨
    (fwd = false ∧ idx.1 = (D.arc e).k - 1 ∧
      ((D.subdivGraph h0).faceNext^[(D.arc e).k] (D.subdivDartMk h0 e fwd idx)).1.1 =
        ⟨(e.1.1 : ℂ), D.subdivV_superset e.1.1.2⟩) := by
  let S := D.subdivGraph h0
  cases fwd
  · right
    rw [D.subdivDartMk_false_fst] at hV
    have hnb : ¬(D.arc e).isBend ⟨idx.1 + 1, by omega⟩ := fun hb => D.hvert_not_bend e _ hb hV
    dsimp only [PolyArc.isBend] at hnb
    have hidx : idx.1 = (D.arc e).k - 1 := by have := idx.2; omega
    refine ⟨rfl, hidx, ?_⟩
    have hidx_eq : idx = ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩ := Fin.ext hidx
    rw [hidx_eq]
    have hk_eq : (D.arc e).k = ((D.arc e).k - 1) + 1 := by have := (D.arc e).hk; omega
    have hstep : S.faceNext^[(D.arc e).k] (D.subdivDartMk h0 e false ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩) =
        S.faceNext (D.subdivDartMk h0 e false ⟨0, by have := (D.arc e).hk; omega⟩) := by
      have h1 : S.faceNext^[(D.arc e).k] (D.subdivDartMk h0 e false ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩) =
          S.faceNext (S.faceNext^[(D.arc e).k - 1] (D.subdivDartMk h0 e false ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩)) := by
        rw [congrArg (fun n => S.faceNext^[n] _) hk_eq, Function.iterate_succ_apply']
      rw [h1, D.subdiv_walk_bwd h0 e ((D.arc e).k - 1) (by have := (D.arc e).hk; omega)]
      congr 2; exact Fin.ext (by dsimp; omega)
    rw [hstep]
    apply Subtype.ext
    change ((D.subdivDartMk h0 e false ⟨0, by have := (D.arc e).hk; omega⟩).1.2 : ℂ) = (e.1.1 : ℂ)
    rw [D.subdivDartMk_false_snd]; exact (D.arc e).hstart
  · left
    rw [D.subdivDartMk_true_fst] at hV
    have hnb : ¬(D.arc e).isBend ⟨idx.1, by omega⟩ := fun hb => D.hvert_not_bend e _ hb hV
    dsimp only [PolyArc.isBend] at hnb
    have hidx : idx.1 = 0 := by have := idx.2; omega
    refine ⟨rfl, hidx, ?_⟩
    have hidx_eq : idx = ⟨0, by have := (D.arc e).hk; omega⟩ := Fin.ext hidx
    rw [hidx_eq]
    have hk_eq : (D.arc e).k = ((D.arc e).k - 1) + 1 := by have := (D.arc e).hk; omega
    have hstep : S.faceNext^[(D.arc e).k] (D.subdivDartMk h0 e true ⟨0, by have := (D.arc e).hk; omega⟩) =
        S.faceNext (D.subdivDartMk h0 e true ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩) := by
      have h1 : S.faceNext^[(D.arc e).k] (D.subdivDartMk h0 e true ⟨0, by have := (D.arc e).hk; omega⟩) =
          S.faceNext (S.faceNext^[(D.arc e).k - 1] (D.subdivDartMk h0 e true ⟨0, by have := (D.arc e).hk; omega⟩)) := by
        rw [congrArg (fun n => S.faceNext^[n] _) hk_eq, Function.iterate_succ_apply']
      rw [h1, D.subdiv_walk_fwd h0 e ((D.arc e).k - 1) (by have := (D.arc e).hk; omega)]
    rw [hstep]
    apply Subtype.ext
    change ((D.subdivDartMk h0 e true ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩).1.2 : ℂ) = (e.1.2 : ℂ)
    rw [D.subdivDartMk_true_snd]; dsimp only [PolyArc.segEnd]
    rw [show (⟨(D.arc e).k - 1 + 1, by have := (D.arc e).hk; omega⟩ : Fin ((D.arc e).k + 1)) =
        ⟨(D.arc e).k, by omega⟩ from Fin.ext (by dsimp; have := (D.arc e).hk; omega), (D.arc e).hend]

lemma subdiv_shift_invar {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (d₀ : (D.subdivGraph h0).SPDart) (i₀ : Fin ((D.subdivGraph h0).facePeriod d₀)) :
    let S := D.subdivGraph h0
    let Vorig : Finset S.V := (Finset.univ : Finset S.V).filter fun x => (x : ℂ) ∈ V
    let d₁ := S.faceDart d₀ i₀
    S.facePeriod d₁ = S.facePeriod d₀ ∧
    S.faceTurnSum d₁ = S.faceTurnSum d₀ ∧
    ((Finset.univ : Finset (Fin (S.facePeriod d₁))).filter fun i =>
      (S.faceDart d₁ i).1.1 ∈ Vorig).card =
    ((Finset.univ : Finset (Fin (S.facePeriod d₀))).filter fun i =>
      (S.faceDart d₀ i).1.1 ∈ Vorig).card := by
  let S := D.subdivGraph h0
  let Vorig : Finset S.V := (Finset.univ : Finset S.V).filter fun x => (x : ℂ) ∈ V
  let d₁ := S.faceDart d₀ i₀
  have hp : S.facePeriod d₁ = S.facePeriod d₀ := facePeriod_iterate_eq S d₀ i₀.1
  have hdart_shift : ∀ i : Fin (S.facePeriod d₁),
      S.faceDart d₁ i = S.faceDart d₀ ⟨(i.1 + i₀.1) % S.facePeriod d₀,
        Nat.mod_lt _ (S.facePeriod_pos d₀)⟩ := by
    intro i
    dsimp only [StraightPlanarGraph.faceDart, d₁, StraightPlanarGraph.facePeriod]
    rw [← Function.iterate_add_apply, Function.iterate_mod_minimalPeriod_eq]
  let p := S.facePeriod d₀
  have hp_pos : 0 < p := S.facePeriod_pos d₀
  let rot : Fin (S.facePeriod d₁) ≃ Fin p :=
    { toFun := fun i => ⟨(i.1 + i₀.1) % p, Nat.mod_lt _ hp_pos⟩
      invFun := fun j => ⟨(j.1 + p - i₀.1) % p, by rw [hp]; exact Nat.mod_lt _ hp_pos⟩
      left_inv := fun i => by
        ext; dsimp
        have hi : i.1 < p := by dsimp only [p]; rw [← hp]; exact i.2
        have hi0 : i₀.1 < p := i₀.2
        by_cases hlt : i.1 + i₀.1 < p
        · have h1 : (i.1 + i₀.1) % p = i.1 + i₀.1 := Nat.mod_eq_of_lt hlt
          rw [h1, show i.1 + i₀.1 + p - i₀.1 = i.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have h1 : (i.1 + i₀.1) % p = i.1 + i₀.1 - p := by
            conv_lhs => rw [show i.1 + i₀.1 = (i.1 + i₀.1 - p) + p by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show i.1 + i₀.1 - p + p - i₀.1 = i.1 by omega, Nat.mod_eq_of_lt hi]
      right_inv := fun j => by
        ext; dsimp
        have hj : j.1 < p := j.2
        have hi0 : i₀.1 < p := i₀.2
        by_cases hle : i₀.1 ≤ j.1
        · have h1 : (j.1 + p - i₀.1) % p = j.1 - i₀.1 := by
            conv_lhs => rw [show j.1 + p - i₀.1 = (j.1 - i₀.1) + p by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show j.1 - i₀.1 + i₀.1 = j.1 by omega, Nat.mod_eq_of_lt hj]
        · have h1 : (j.1 + p - i₀.1) % p = j.1 + p - i₀.1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show j.1 + p - i₀.1 + i₀.1 = j.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
  refine ⟨hp, ?_, ?_⟩
  · dsimp only [StraightPlanarGraph.faceTurnSum]
    rw [← Equiv.sum_comp rot]
    exact Finset.sum_congr rfl fun i _ => by rw [hdart_shift i]; rfl
  · refine Finset.card_bij (fun i _ => rot i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      change ((S.faceDart d₀ ⟨(i.1 + i₀.1) % S.facePeriod d₀, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩).1.1 : ℂ) ∈ V
      rw [← hdart_shift i]; exact hi
    · intro i₁ _ i₂ _ h; exact rot.injective h
    · intro j hj
      refine ⟨rot.symm j, ?_, rot.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hsh := hdart_shift (rot.symm j)
      have hrot : (⟨((rot.symm j).1 + i₀.1) % S.facePeriod d₀, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩ :
          Fin (S.facePeriod d₀)) = j := rot.apply_symm_apply j
      rw [hsh, hrot]
      exact hj

lemma subdiv_isolated_edge_turn_le_zero {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (d₁ : (D.subdivGraph h0).SPDart) (e₁ : CanonEdge H)
    (hper_eq : (D.subdivGraph h0).facePeriod d₁ = 2 * (D.arc e₁).k)
    (hdeg_end1 : (D.subdivGraph h0).deg ⟨(e₁.1.1 : ℂ), D.subdivV_superset e₁.1.1.2⟩ = 1)
    (hdeg_end2 : (D.subdivGraph h0).deg ⟨(e₁.1.2 : ℂ), D.subdivV_superset e₁.1.2.2⟩ = 1)
    (hbij_orbit : ∃ e_orb : Fin ((D.subdivGraph h0).facePeriod d₁) ≃ Bool × Fin (D.arc e₁).k,
      ∀ i, (D.subdivGraph h0).faceDart d₁ i = D.subdivDartMk h0 e₁ (e_orb i).1 (e_orb i).2) :
    (D.subdivGraph h0).faceTurnSum d₁ ≤ 0 := by
  let S := D.subdivGraph h0
  let dartMk := D.subdivDartMk h0
  let k₁ := (D.arc e₁).k
  have hk1_pos : 1 ≤ k₁ := (D.arc e₁).hk
  obtain ⟨e_orb, he_orb⟩ := hbij_orbit
  let allDarts : Bool × Fin k₁ → S.SPDart := fun p => dartMk e₁ p.1 p.2
  have h1 : ∑ i : Fin (S.facePeriod d₁), S.intAngle (S.faceDart d₁ i) =
      ∑ p : Bool × Fin k₁, S.intAngle (allDarts p) := by
    rw [← Equiv.sum_comp e_orb.symm]
    exact Finset.sum_congr rfl fun p _ => by
      dsimp only [allDarts]; rw [he_orb, Equiv.apply_symm_apply]
  have htrue_last : S.intAngle (allDarts (true, ⟨k₁ - 1, by omega⟩)) = 2 * Real.pi := by
    dsimp only [StraightPlanarGraph.intAngle]
    have hv_eq : (allDarts (true, ⟨k₁ - 1, by omega⟩)).1.2 = ⟨(e₁.1.2 : ℂ), D.subdivV_superset e₁.1.2.2⟩ := by
      apply Subtype.ext
      change ((D.subdivDartMk h0 e₁ true ⟨k₁ - 1, by omega⟩).1.2 : ℂ) = (e₁.1.2 : ℂ)
      rw [D.subdivDartMk_true_snd]; dsimp only [PolyArc.segEnd]
      rw [show (⟨k₁ - 1 + 1, by omega⟩ : Fin ((D.arc e₁).k + 1)) =
          ⟨(D.arc e₁).k, by omega⟩ from Fin.ext (by dsimp [k₁]; omega)]
      exact (D.arc e₁).hend
    have hdeg1 : S.deg (allDarts (true, ⟨k₁ - 1, by omega⟩)).1.2 = 1 := by rw [hv_eq]; exact hdeg_end2
    rw [ite_eq_left (by omega)]
  have hfalse_first : S.intAngle (allDarts (false, ⟨0, by omega⟩)) = 2 * Real.pi := by
    dsimp only [StraightPlanarGraph.intAngle]
    have hv_eq : (allDarts (false, ⟨0, by omega⟩)).1.2 = ⟨(e₁.1.1 : ℂ), D.subdivV_superset e₁.1.1.2⟩ := by
      apply Subtype.ext
      change ((D.subdivDartMk h0 e₁ false ⟨0, by omega⟩).1.2 : ℂ) = (e₁.1.1 : ℂ)
      rw [D.subdivDartMk_false_snd]; exact (D.arc e₁).hstart
    have hdeg1 : S.deg (allDarts (false, ⟨0, by omega⟩)).1.2 = 1 := by rw [hv_eq]; exact hdeg_end1
    rw [ite_eq_left (by omega)]
  have hbend_pair : ∀ (j : ℕ) (hj1 : 0 < j) (hj2 : j < k₁),
      S.intAngle (allDarts (true, ⟨j - 1, by omega⟩)) +
      S.intAngle (allDarts (false, ⟨j, hj2⟩)) = 2 * Real.pi := by
    intro j hj1 hj2
    let v : S.V := ⟨(D.arc e₁).pts ⟨j, by omega⟩, D.pt_mem_subdivV e₁ _⟩
    have hjb : (D.arc e₁).isBend ⟨j, by omega⟩ := ⟨hj1, hj2⟩
    have hdeg2 : S.deg v = 2 := D.subdivGraph_deg_bend h0 v (fun h => D.hvert_not_bend e₁ _ hjb h)
    let w1 : {w : S.V // S.G.Adj v w} :=
      ⟨⟨(D.arc e₁).pts ⟨j - 1, by omega⟩, D.pt_mem_subdivV e₁ _⟩,
       ⟨e₁, ⟨j - 1, by omega⟩, Or.inr ⟨by
         dsimp [v, PolyArc.segEnd]; congr 1; exact Fin.ext (by dsimp; omega), rfl⟩⟩⟩
    let w2 : {w : S.V // S.G.Adj v w} :=
      ⟨⟨(D.arc e₁).pts ⟨j + 1, by omega⟩, D.pt_mem_subdivV e₁ _⟩,
       ⟨e₁, ⟨j, hj2⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hw_ne : w1 ≠ w2 := by
      intro h
      have hval := congr_arg Fin.val ((D.arc e₁).hinj
        (congr_arg (fun x : {w : S.V // S.G.Adj v w} => (x.1 : ℂ)) h))
      dsimp [w1, w2] at hval; omega
    have huniv : (Finset.univ : Finset {w : S.V // S.G.Adj v w}) = {w1, w2} := by
      symm; apply Finset.eq_univ_of_card
      rw [Finset.card_pair hw_ne]
      have hcard2 : Fintype.card {w : S.V // S.G.Adj v w} = 2 := by
        rw [← hdeg2]; dsimp only [StraightPlanarGraph.deg, StraightPlanarGraph.nbrFinset]
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩,
           fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩,
           fun _ => rfl, fun _ => rfl⟩
      exact hcard2.symm
    have hsum_v := S.sum_intAngle_at_vertex v (by omega)
    rw [huniv, Finset.sum_pair hw_ne] at hsum_v
    have ha1 : (⟨(w1.1, v), w1.2.symm⟩ : S.SPDart) = allDarts (true, ⟨j - 1, by omega⟩) := by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · apply Subtype.ext; dsimp [v, allDarts, dartMk, subdivDartMk, PolyArc.segEnd]
        congr 1; exact Fin.ext (by dsimp; omega)
    have ha2 : (⟨(w2.1, v), w2.2.symm⟩ : S.SPDart) = allDarts (false, ⟨j, hj2⟩) := by
      apply Subtype.ext; apply Prod.ext <;> rfl
    rw [ha1, ha2] at hsum_v
    exact hsum_v
  have hsum_t : ∑ i : Fin k₁, S.intAngle (allDarts (true, i)) =
      (∑ j ∈ Finset.range (k₁ - 1),
        if h : j < k₁ then S.intAngle (allDarts (true, ⟨j, h⟩)) else 0) +
      S.intAngle (allDarts (true, ⟨k₁ - 1, by omega⟩)) := by
    have h0' : ∑ i : Fin k₁, S.intAngle (allDarts (true, i)) =
        ∑ i : Fin k₁, if h : i.1 < k₁ then S.intAngle (allDarts (true, ⟨i.1, h⟩)) else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2]
    rw [h0', Fin.sum_univ_eq_sum_range (fun j => if h : j < k₁ then S.intAngle (allDarts (true, ⟨j, h⟩)) else 0) k₁]
    have hks : k₁ = (k₁ - 1) + 1 := by omega
    rw [show Finset.range k₁ = Finset.range ((k₁ - 1) + 1) from congrArg Finset.range hks,
      Finset.sum_range_succ, dite_eq_left (by omega)]
  have hsum_f : ∑ i : Fin k₁, S.intAngle (allDarts (false, i)) =
      S.intAngle (allDarts (false, ⟨0, by omega⟩)) +
      (∑ j ∈ Finset.range (k₁ - 1),
        if h : j + 1 < k₁ then S.intAngle (allDarts (false, ⟨j + 1, h⟩)) else 0) := by
    have h0' : ∑ i : Fin k₁, S.intAngle (allDarts (false, i)) =
        ∑ i : Fin k₁, if h : i.1 < k₁ then S.intAngle (allDarts (false, ⟨i.1, h⟩)) else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2]
    rw [h0', Fin.sum_univ_eq_sum_range (fun j => if h : j < k₁ then S.intAngle (allDarts (false, ⟨j, h⟩)) else 0) k₁]
    have hks : k₁ = (k₁ - 1) + 1 := by omega
    rw [show Finset.range k₁ = Finset.range ((k₁ - 1) + 1) from congrArg Finset.range hks,
      Finset.sum_range_succ', dite_eq_left (by omega), add_comm]
  have hpair_sum : (∑ j ∈ Finset.range (k₁ - 1),
        if h : j < k₁ then S.intAngle (allDarts (true, ⟨j, h⟩)) else 0) +
      (∑ j ∈ Finset.range (k₁ - 1),
        if h : j + 1 < k₁ then S.intAngle (allDarts (false, ⟨j + 1, h⟩)) else 0) =
      2 * Real.pi * ((k₁ - 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.range (k₁ - 1),
        (if h : j < k₁ then S.intAngle (allDarts (true, ⟨j, h⟩)) else 0) +
        (if h : j + 1 < k₁ then S.intAngle (allDarts (false, ⟨j + 1, h⟩)) else 0) =
        2 * Real.pi := by
      intro j hj
      have hjlt : j < k₁ - 1 := Finset.mem_range.mp hj
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact hbend_pair (j + 1) (by omega) (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hint_sum : ∑ i : Fin (S.facePeriod d₁), S.intAngle (S.faceDart d₁ i) =
      2 * Real.pi * ((k₁ : ℝ) + 1) := by
    rw [h1, Fintype.sum_prod_type, Fintype.sum_bool, hsum_t, hsum_f, htrue_last, hfalse_first]
    have hcast : ((k₁ - 1 : ℕ) : ℝ) = (k₁ : ℝ) - 1 := by simpa using Nat.cast_sub hk1_pos
    rw [hcast] at hpair_sum
    linarith
  dsimp only [StraightPlanarGraph.faceTurnSum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hint_sum, hper_eq]
  push_cast
  linarith [Real.pi_pos]

lemma subdiv_small_face_turn_le_zero {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (d₁ : (D.subdivGraph h0).SPDart)
    (hd1V : (d₁.1.1 : ℂ) ∈ V)
    (hlt3 : ((Finset.univ : Finset (Fin ((D.subdivGraph h0).facePeriod d₁))).filter fun i =>
      (((D.subdivGraph h0).faceDart d₁ i).1.1 : ℂ) ∈ V).card < 3) :
    (D.subdivGraph h0).faceTurnSum d₁ ≤ 0 := by
  let S := D.subdivGraph h0
  let dartMk := D.subdivDartMk h0
  have hV_sub : V ⊆ S.V := D.subdivV_superset
  have hdart_surj := D.subdivDartMk_surj h0
  have hdart_inj := D.subdivDartMk_inj h0
  obtain ⟨e₁, fwd₁, idx₁, hd1_eq⟩ := hdart_surj d₁
  have hd1V' : ((dartMk e₁ fwd₁ idx₁).1.1 : ℂ) ∈ V := by dsimp only [dartMk]; rw [← hd1_eq]; exact hd1V
  have h1 := D.subdiv_step_edge h0 e₁ fwd₁ idx₁ hd1V'
  let k₁ := (D.arc e₁).k
  have hk1_pos : 1 ≤ k₁ := (D.arc e₁).hk
  let d₂ := S.faceNext^[k₁] d₁
  have hd2_orig : (d₂.1.1 : ℂ) ∈ V := by
    dsimp only [d₂, k₁]; rw [hd1_eq]
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · rw [h]; exact e₁.1.2.2
    · rw [h]; exact e₁.1.1.2
  have hd1_start : (d₁.1.1 : ℂ) = if fwd₁ then (e₁.1.1 : ℂ) else (e₁.1.2 : ℂ) := by
    rw [hd1_eq]
    rcases h1 with ⟨rfl, hi, _⟩ | ⟨rfl, hi, _⟩
    · rw [D.subdivDartMk_true_fst]; simp only [↓reduceIte, PolyArc.segStart]
      rw [show (⟨idx₁.1, by omega⟩ : Fin ((D.arc e₁).k + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
        (D.arc e₁).hstart]
    · rw [D.subdivDartMk_false_fst]; simp only [Bool.false_eq_true, ↓reduceIte, PolyArc.segEnd]
      rw [show (⟨idx₁.1 + 1, by omega⟩ : Fin ((D.arc e₁).k + 1)) = ⟨(D.arc e₁).k, by omega⟩ from
        Fin.ext (by dsimp; omega), (D.arc e₁).hend]
  have hd2_start_from_e1 : (d₂.1.1 : ℂ) = if fwd₁ then (e₁.1.2 : ℂ) else (e₁.1.1 : ℂ) := by
    dsimp only [d₂, k₁]; rw [hd1_eq]
    rcases h1 with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩
    · rw [h]; rfl
    · rw [h]; rfl
  have hd2_ne_d1 : d₂ ≠ d₁ := by
    intro h
    have hfst : (d₂.1.1 : ℂ) = (d₁.1.1 : ℂ) := congr_arg (fun d : S.SPDart => (d.1.1 : ℂ)) h
    rw [hd2_start_from_e1, hd1_start] at hfst
    cases fwd₁
    · exact (D.arc e₁).a_ne_b hfst
    · exact (D.arc e₁).a_ne_b hfst.symm
  obtain ⟨e₂, fwd₂, idx₂, hd2_eq⟩ := hdart_surj d₂
  have hd2V' : ((dartMk e₂ fwd₂ idx₂).1.1 : ℂ) ∈ V := by dsimp only [dartMk]; rw [← hd2_eq]; exact hd2_orig
  have h2 := D.subdiv_step_edge h0 e₂ fwd₂ idx₂ hd2V'
  let k₂ := (D.arc e₂).k
  let d₃ := S.faceNext^[k₂] d₂
  have hd2_start : (d₂.1.1 : ℂ) = if fwd₂ then (e₂.1.1 : ℂ) else (e₂.1.2 : ℂ) := by
    rw [hd2_eq]
    rcases h2 with ⟨rfl, hi, _⟩ | ⟨rfl, hi, _⟩
    · rw [D.subdivDartMk_true_fst]; simp only [↓reduceIte, PolyArc.segStart]
      rw [show (⟨idx₂.1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
        (D.arc e₂).hstart]
    · rw [D.subdivDartMk_false_fst]; simp only [Bool.false_eq_true, ↓reduceIte, PolyArc.segEnd]
      rw [show (⟨idx₂.1 + 1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨(D.arc e₂).k, by omega⟩ from
        Fin.ext (by dsimp; have := (D.arc e₂).hk; omega), (D.arc e₂).hend]
  have hd3_start_from_e2 : (d₃.1.1 : ℂ) = if fwd₂ then (e₂.1.2 : ℂ) else (e₂.1.1 : ℂ) := by
    dsimp only [d₃, k₂]; rw [hd2_eq]
    rcases h2 with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩
    · rw [h]; rfl
    · rw [h]; rfl
  have hd3_orig : (d₃.1.1 : ℂ) ∈ V := by
    rw [hd3_start_from_e2]; cases fwd₂
    · exact e₂.1.1.2
    · exact e₂.1.2.2
  have hd3_ne_d2 : d₃ ≠ d₂ := by
    intro h
    have hfst : (d₃.1.1 : ℂ) = (d₂.1.1 : ℂ) := congr_arg (fun d : S.SPDart => (d.1.1 : ℂ)) h
    rw [hd3_start_from_e2, hd2_start] at hfst
    cases fwd₂
    · exact (D.arc e₂).a_ne_b hfst
    · exact (D.arc e₂).a_ne_b hfst.symm
  have hd3_eq_d1 : d₃ = d₁ := by
    by_contra hne31
    let j1 : Fin (S.facePeriod d₁) := ⟨0, S.facePeriod_pos d₁⟩
    let j2 : Fin (S.facePeriod d₁) := ⟨k₁ % S.facePeriod d₁, Nat.mod_lt _ (S.facePeriod_pos d₁)⟩
    let j3 : Fin (S.facePeriod d₁) := ⟨(k₂ + k₁) % S.facePeriod d₁, Nat.mod_lt _ (S.facePeriod_pos d₁)⟩
    have hfd1 : S.faceDart d₁ j1 = d₁ := rfl
    have hfd2 : S.faceDart d₁ j2 = d₂ := Function.iterate_mod_minimalPeriod_eq
    have hfd3 : S.faceDart d₁ j3 = d₃ := by
      dsimp only [StraightPlanarGraph.faceDart, StraightPlanarGraph.facePeriod, j3, d₃, d₂]
      rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_add_apply]
    have hne12 : j1 ≠ j2 := fun h => hd2_ne_d1 (hfd2.symm.trans (h ▸ hfd1))
    have hne23 : j2 ≠ j3 := fun h => hd3_ne_d2 (hfd3.symm.trans (h ▸ hfd2))
    have hne31' : j3 ≠ j1 := fun h => hne31 (hfd3.symm.trans (h ▸ hfd1))
    have hsub : ({j1, j2, j3} : Finset (Fin (S.facePeriod d₁))) ⊆
        (Finset.univ : Finset (Fin (S.facePeriod d₁))).filter fun i =>
          ((S.faceDart d₁ i).1.1 : ℂ) ∈ V := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hj with rfl | rfl | rfl
      · rwa [hfd1]
      · rwa [hfd2]
      · rwa [hfd3]
    have hcard3 : ({j1, j2, j3} : Finset (Fin (S.facePeriod d₁))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]; simp [hne12, hne31'.symm]
    have hle := Finset.card_le_card hsub
    rw [hcard3] at hle
    exact absurd (lt_of_le_of_lt hle hlt3) (lt_irrefl 3)
  have he2_eq_e1 : e₂ = e₁ ∧ fwd₂ = !fwd₁ := by
    have hs12 := hd2_start_from_e1
    have hs23 : (d₁.1.1 : ℂ) = if fwd₂ then (e₂.1.2 : ℂ) else (e₂.1.1 : ℂ) := by
      rw [← hd3_eq_d1]; exact hd3_start_from_e2
    have hs1 := hd1_start
    have hs2 := hd2_start
    cases fwd₁ <;> cases fwd₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at hs12 hs23 hs1 hs2 ⊢
    · exfalso; have hlt1 := e₁.2.2; have hlt2 := e₂.2.2
      rw [← hs12, hs2] at hlt1; rw [← hs23, hs1] at hlt2; exact cLt_asymm hlt1 hlt2
    · exact ⟨Subtype.ext (Prod.ext (Subtype.ext (hs2.symm.trans hs12)) (Subtype.ext (hs23.symm.trans hs1))), trivial⟩
    · exact ⟨Subtype.ext (Prod.ext (Subtype.ext (hs23.symm.trans hs1)) (Subtype.ext (hs2.symm.trans hs12))), trivial⟩
    · exfalso; have hlt1 := e₁.2.2; have hlt2 := e₂.2.2
      rw [← hs12, hs2] at hlt1; rw [← hs23, hs1] at hlt2; exact cLt_asymm hlt1 hlt2
  obtain ⟨he_eq, hf_eq⟩ := he2_eq_e1
  subst he_eq; subst hf_eq
  have hd1_explicit : d₁ = dartMk e₂ fwd₁ (if fwd₁ then ⟨0, by omega⟩ else ⟨(D.arc e₂).k - 1, by omega⟩) := by
    rw [hd1_eq]
    rcases h1 with ⟨rfl, hi, _⟩ | ⟨rfl, hi, _⟩
    · simp only [↓reduceIte]; congr 1; exact Fin.ext hi
    · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; exact Fin.ext hi
  have hd2_explicit : d₂ = dartMk e₂ (!fwd₁) (if !fwd₁ then ⟨0, by omega⟩ else ⟨(D.arc e₂).k - 1, by omega⟩) := by
    rw [hd2_eq]
    rcases h2 with ⟨hf, hi, _⟩ | ⟨hf, hi, _⟩
    · rw [hf]; simp only [↓reduceIte]; congr 1; exact Fin.ext hi
    · rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; exact Fin.ext hi
  have hiter_dart : ∀ (f : Bool) (j : Fin (D.arc e₂).k),
      S.faceNext^[if f = fwd₁ then (if fwd₁ then j.1 else (D.arc e₂).k - 1 - j.1)
                  else (D.arc e₂).k + (if !fwd₁ then j.1 else (D.arc e₂).k - 1 - j.1)] d₁ = dartMk e₂ f j := by
    intro f j
    have hj := j.2
    by_cases hfeq : f = fwd₁
    · subst hfeq; rw [ite_eq_left rfl, hd1_explicit]
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hw := D.subdiv_walk_bwd h0 e₂ ((D.arc e₂).k - 1 - j.1) (by omega)
        convert hw using 2; exact Fin.ext (by dsimp; omega)
      · simp only [↓reduceIte]
        exact D.subdiv_walk_fwd h0 e₂ j.1 hj
    · rw [ite_eq_right hfeq]
      have hf_not : f = !fwd₁ := by cases f <;> cases fwd₁ <;> first | rfl | exact (hfeq rfl).elim
      subst hf_not
      rw [Nat.add_comm (D.arc e₂).k, Function.iterate_add_apply]
      change S.faceNext^[_] d₂ = _
      rw [hd2_explicit]
      cases fwd₁
      · simp only [Bool.not_false, ↓reduceIte]
        exact D.subdiv_walk_fwd h0 e₂ j.1 hj
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hw := D.subdiv_walk_bwd h0 e₂ ((D.arc e₂).k - 1 - j.1) (by omega)
        convert hw using 2; exact Fin.ext (by dsimp; omega)
  have hk2_pos : 1 ≤ (D.arc e₂).k := (D.arc e₂).hk
  have hper_eq : S.facePeriod d₁ = 2 * (D.arc e₂).k := by
    have hper2 : Function.IsPeriodicPt S.faceNext (2 * (D.arc e₂).k) d₁ := by
      change S.faceNext^[2 * (D.arc e₂).k] d₁ = d₁
      rw [show 2 * (D.arc e₂).k = (D.arc e₂).k + (D.arc e₂).k by omega, Function.iterate_add_apply]
      exact hd3_eq_d1
    have hle : S.facePeriod d₁ ≤ 2 * (D.arc e₂).k := hper2.minimalPeriod_le (by omega)
    have hge : 2 * (D.arc e₂).k ≤ S.facePeriod d₁ := by
      by_contra hlt; push Not at hlt
      have hpos := S.facePeriod_pos d₁
      have hfp : S.faceNext^[S.facePeriod d₁] d₁ = S.faceNext^[0] d₁ :=
        Function.iterate_minimalPeriod (f := S.faceNext) (x := d₁)
      have h0' : S.faceNext^[0] d₁ = dartMk e₂ fwd₁ (if fwd₁ then ⟨0, by omega⟩ else ⟨(D.arc e₂).k - 1, by omega⟩) :=
        hd1_explicit
      by_cases hpk : S.facePeriod d₁ < (D.arc e₂).k
      · let j : Fin (D.arc e₂).k :=
          if fwd₁ then ⟨S.facePeriod d₁, hpk⟩ else ⟨(D.arc e₂).k - 1 - S.facePeriod d₁, by omega⟩
        have hj_eq : (if fwd₁ = fwd₁ then (if fwd₁ then j.1 else (D.arc e₂).k - 1 - j.1)
            else (D.arc e₂).k + (if !fwd₁ then j.1 else (D.arc e₂).k - 1 - j.1)) = S.facePeriod d₁ := by
          rw [ite_eq_left rfl]; cases fwd₁
          · simp [j]; omega
          · simp [j]
        have heq := hiter_dart fwd₁ j
        rw [hj_eq, hfp, h0'] at heq
        obtain ⟨_, _, hi⟩ := hdart_inj e₂ e₂ fwd₁ fwd₁ _ j heq
        cases fwd₁ <;> simp [j] at hi <;> omega
      · let j : Fin (D.arc e₂).k :=
          if !fwd₁ then ⟨S.facePeriod d₁ - (D.arc e₂).k, by omega⟩
          else ⟨2 * (D.arc e₂).k - 1 - S.facePeriod d₁, by omega⟩
        have hne : (!fwd₁) ≠ fwd₁ := by cases fwd₁ <;> decide
        have hj_eq : (if (!fwd₁) = fwd₁ then (if fwd₁ then j.1 else (D.arc e₂).k - 1 - j.1)
            else (D.arc e₂).k + (if !fwd₁ then j.1 else (D.arc e₂).k - 1 - j.1)) = S.facePeriod d₁ := by
          rw [ite_eq_right hne]; cases fwd₁
          · simp [j]; omega
          · simp [j]; omega
        have heq := hiter_dart (!fwd₁) j
        rw [hj_eq, hfp, h0'] at heq
        obtain ⟨_, hf, _⟩ := hdart_inj e₂ e₂ fwd₁ (!fwd₁) _ j heq
        exact hne hf.symm
    omega
  have hfix_deg : ∀ d_in : S.SPDart, S.faceNext d_in = ⟨(d_in.1.2, d_in.1.1), d_in.2.symm⟩ →
      S.deg d_in.1.2 = 1 := by
    intro d_in hrev
    have hpos : 0 < S.deg d_in.1.2 := by
      dsimp only [StraightPlanarGraph.deg, StraightPlanarGraph.nbrFinset]
      exact Finset.card_pos.mpr ⟨d_in.1.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr d_in.2.symm⟩
    by_contra hne1
    exact rotCW_ne_self_of_ge_two S d_in.1.2 (by omega) ⟨d_in.1.1, d_in.2.symm⟩
      (Subtype.ext (congr_arg (fun d : S.SPDart => d.1.2) hrev))
  have hrev0 : S.faceNext (dartMk e₂ false ⟨0, by omega⟩) = dartMk e₂ true ⟨0, by omega⟩ := by
    have hw0 := hiter_dart false ⟨0, by omega⟩
    have hw1 := hiter_dart true ⟨0, by omega⟩
    cases fwd₁
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Nat.sub_zero, add_zero] at hw0 hw1
      rw [← hw0, ← Function.iterate_succ_apply' S.faceNext ((D.arc e₂).k - 1),
        show ((D.arc e₂).k - 1).succ = (D.arc e₂).k by omega]
      exact hw1
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Nat.sub_zero] at hw0 hw1
      rw [← hw0, ← Function.iterate_succ_apply' S.faceNext ((D.arc e₂).k + ((D.arc e₂).k - 1)),
        show ((D.arc e₂).k + ((D.arc e₂).k - 1)).succ = (D.arc e₂).k + (D.arc e₂).k by omega,
        Function.iterate_add_apply]
      exact hd3_eq_d1.trans hw1
  have hrev1 : S.faceNext (dartMk e₂ true ⟨(D.arc e₂).k - 1, by omega⟩) =
      dartMk e₂ false ⟨(D.arc e₂).k - 1, by omega⟩ := by
    have hw0 := hiter_dart true ⟨(D.arc e₂).k - 1, by omega⟩
    have hw1 := hiter_dart false ⟨(D.arc e₂).k - 1, by omega⟩
    cases fwd₁
    · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_false, Nat.sub_self] at hw0 hw1
      rw [← hw0, ← Function.iterate_succ_apply' S.faceNext ((D.arc e₂).k + ((D.arc e₂).k - 1)),
        show ((D.arc e₂).k + ((D.arc e₂).k - 1)).succ = (D.arc e₂).k + (D.arc e₂).k by omega,
        Function.iterate_add_apply]
      exact hd3_eq_d1.trans hw1
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Nat.sub_self, add_zero] at hw0 hw1
      rw [← hw0, ← Function.iterate_succ_apply' S.faceNext ((D.arc e₂).k - 1),
        show ((D.arc e₂).k - 1).succ = (D.arc e₂).k by omega]
      exact hw1
  have hdeg_end1 : S.deg ⟨(e₂.1.1 : ℂ), hV_sub e₂.1.1.2⟩ = 1 := by
    have hdeg := hfix_deg (dartMk e₂ false ⟨0, by omega⟩) (by
      rw [hrev0]; apply Subtype.ext; apply Prod.ext <;> rfl)
    convert hdeg using 2
    apply Subtype.ext
    change (e₂.1.1 : ℂ) = ((D.subdivDartMk h0 e₂ false ⟨0, by omega⟩).1.2 : ℂ)
    rw [D.subdivDartMk_false_snd]; exact (D.arc e₂).hstart.symm
  have hdeg_end2 : S.deg ⟨(e₂.1.2 : ℂ), hV_sub e₂.1.2.2⟩ = 1 := by
    have hdeg := hfix_deg (dartMk e₂ true ⟨(D.arc e₂).k - 1, by omega⟩) (by
      rw [hrev1]; apply Subtype.ext; apply Prod.ext <;> rfl)
    convert hdeg using 2
    apply Subtype.ext
    change (e₂.1.2 : ℂ) = ((D.subdivDartMk h0 e₂ true ⟨(D.arc e₂).k - 1, by omega⟩).1.2 : ℂ)
    rw [D.subdivDartMk_true_snd]; dsimp only [PolyArc.segEnd]
    rw [show (⟨(D.arc e₂).k - 1 + 1, by omega⟩ : Fin ((D.arc e₂).k + 1)) =
        ⟨(D.arc e₂).k, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact (D.arc e₂).hend.symm
  have hbij_orbit : ∃ e_orb : Fin (S.facePeriod d₁) ≃ Bool × Fin (D.arc e₂).k,
      ∀ i, S.faceDart d₁ i = dartMk e₂ (e_orb i).1 (e_orb i).2 := by
    let pos : Bool × Fin (D.arc e₂).k → Fin (S.facePeriod d₁) := fun p =>
      ⟨if p.1 = fwd₁ then (if fwd₁ then p.2.1 else (D.arc e₂).k - 1 - p.2.1)
       else (D.arc e₂).k + (if !fwd₁ then p.2.1 else (D.arc e₂).k - 1 - p.2.1), by
         rw [hper_eq]; have := p.2.2; split_ifs <;> omega⟩
    have hpos_spec : ∀ p : Bool × Fin (D.arc e₂).k, S.faceDart d₁ (pos p) = dartMk e₂ p.1 p.2 :=
      fun p => hiter_dart p.1 p.2
    have hinj : Function.Injective pos := by
      intro p₁ p₂ h
      have hd := (hpos_spec p₁).symm.trans ((congr_arg (S.faceDart d₁) h).trans (hpos_spec p₂))
      obtain ⟨_, hf, hi⟩ := hdart_inj e₂ e₂ p₁.1 p₂.1 p₁.2 p₂.2 hd
      exact Prod.ext hf (Fin.ext hi)
    have hcard : Fintype.card (Bool × Fin (D.arc e₂).k) = Fintype.card (Fin (S.facePeriod d₁)) := by
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, hper_eq]
    let e_inv := Equiv.ofBijective pos ((Fintype.bijective_iff_injective_and_card pos).mpr ⟨hinj, hcard⟩)
    refine ⟨e_inv.symm, fun i => ?_⟩
    have h1 := hpos_spec (e_inv.symm i)
    have h2 : pos (e_inv.symm i) = i := e_inv.apply_symm_apply i
    rwa [h2] at h1
  exact D.subdiv_isolated_edge_turn_le_zero h0 d₁ e₂ hper_eq hdeg_end1 hdeg_end2 hbij_orbit

/-- A crossing-free `GoodDrawing` yields a planar edge bound `|E| ≤ 3 |V|`. -/
lemma crossing_free_card_edges_le {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) :
    Fintype.card (CanonEdge H) ≤ 3 * V.card := by
  let S := D.subdivGraph h0
  let Vorig : Finset S.V := (Finset.univ : Finset S.V).filter fun x => (x : ℂ) ∈ V
  have hVorig_card : Vorig.card = V.card := by
    refine Finset.card_bij (fun x _ => (x : ℂ)) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro z hz
      exact ⟨⟨z, D.subdivV_superset hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
  let dartMk := D.subdivDartMk h0
  have hdeg_bend : ∀ v : S.V, v ∉ Vorig → S.deg v = 2 := fun v hv =>
    D.subdivGraph_deg_bend h0 v (fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hsum_orig : ∑ v ∈ Vorig, S.deg v = 2 * Fintype.card (CanonEdge H) :=
    D.subdivGraph_sum_orig h0
  have hex_orig_in_orbit : ∀ d₀ : S.SPDart,
      ∃ i : Fin (S.facePeriod d₀), (S.faceDart d₀ i).1.1 ∈ Vorig := by
    intro d₀
    obtain ⟨e, fwd, idx, rfl⟩ := D.subdivDartMk_surj h0 d₀
    have hreach : ∃ n : ℕ, (S.faceNext^[n] (dartMk e fwd idx)).1.1 ∈ Vorig := by
      cases fwd
      · refine ⟨idx.1 + 1, ?_⟩
        have h0' : S.faceNext^[idx.1] (dartMk e false idx) = dartMk e false ⟨0, by have := (D.arc e).hk; omega⟩ := by
          have h1 := D.subdiv_walk_bwd h0 e ((D.arc e).k - 1 - idx.1) (by omega)
          have h2 := D.subdiv_walk_bwd h0 e ((D.arc e).k - 1) (by have := (D.arc e).hk; omega)
          have h1' : S.faceNext^[(D.arc e).k - 1 - idx.1]
              (dartMk e false ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩) = dartMk e false idx := by
            convert h1 using 2; exact Fin.ext (by dsimp; have := idx.2; omega)
          rw [← h1', ← Function.iterate_add_apply,
            show idx.1 + ((D.arc e).k - 1 - idx.1) = (D.arc e).k - 1 by have := idx.2; omega]
          convert h2 using 2; exact Fin.ext (by dsimp; omega)
        rw [Function.iterate_succ_apply', h0']
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ((D.subdivDartMk h0 e false ⟨0, by have := (D.arc e).hk; omega⟩).1.2 : ℂ) ∈ V
        rw [D.subdivDartMk_false_snd]; dsimp only [PolyArc.segStart]; rw [(D.arc e).hstart]; exact e.1.1.2
      · refine ⟨(D.arc e).k - idx.1, ?_⟩
        have h0' : S.faceNext^[(D.arc e).k - 1 - idx.1] (dartMk e true idx) =
            dartMk e true ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩ := by
          have hwf := D.subdiv_walk_fwd h0 e idx.1 idx.2
          simp only [Fin.eta] at hwf
          dsimp only [dartMk]
          rw [← hwf, ← Function.iterate_add_apply,
            show (D.arc e).k - 1 - idx.1 + idx.1 = (D.arc e).k - 1 by have := idx.2; omega]
          exact D.subdiv_walk_fwd h0 e ((D.arc e).k - 1) (by have := (D.arc e).hk; omega)
        have hstep_n : (D.arc e).k - idx.1 = ((D.arc e).k - 1 - idx.1) + 1 := by have := idx.2; omega
        rw [congrArg (fun n => S.faceNext^[n] _) hstep_n, Function.iterate_succ_apply', h0']
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ((D.subdivDartMk h0 e true ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩).1.2 : ℂ) ∈ V
        rw [D.subdivDartMk_true_snd]; dsimp only [PolyArc.segEnd]
        rw [show (⟨(D.arc e).k - 1 + 1, by have := (D.arc e).hk; omega⟩ : Fin ((D.arc e).k + 1)) =
            ⟨(D.arc e).k, by omega⟩ from Fin.ext (by dsimp; have := (D.arc e).hk; omega), (D.arc e).hend]
        exact e.1.2.2
    obtain ⟨n, hn⟩ := hreach
    refine ⟨⟨n % S.facePeriod (dartMk e fwd idx), Nat.mod_lt _ (S.facePeriod_pos _)⟩, ?_⟩
    dsimp only [StraightPlanarGraph.faceDart, StraightPlanarGraph.facePeriod]
    rw [Function.iterate_mod_minimalPeriod_eq]
    exact hn
  have hsmall_face : ∀ d₀ : S.SPDart,
      ((Finset.univ : Finset (Fin (S.facePeriod d₀))).filter fun i =>
        (S.faceDart d₀ i).1.1 ∈ Vorig).card < 3 →
      S.faceTurnSum d₀ ≤ 0 := by
    intro d₀ hlt3
    obtain ⟨i₀, hi₀⟩ := hex_orig_in_orbit d₀
    obtain ⟨_, hturn_eq, hcard_eq⟩ := D.subdiv_shift_invar h0 d₀ i₀
    rw [← hturn_eq]
    rw [← hcard_eq] at hlt3
    have hlt3' : ((Finset.univ : Finset (Fin (S.facePeriod (S.faceDart d₀ i₀)))).filter fun i =>
        ((S.faceDart (S.faceDart d₀ i₀) i).1.1 : ℂ) ∈ V).card < 3 := by
      convert hlt3 using 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    exact D.subdiv_small_face_turn_le_zero h0 (S.faceDart d₀ i₀) (Finset.mem_filter.mp hi₀).2 hlt3'
  have hres := S.subdiv_card_edges_le Vorig (Fintype.card (CanonEdge H)) hdeg_bend hsum_orig hsmall_face
  rwa [hVorig_card] at hres

/-- Erasing a single edge from a `GoodDrawing` drops `ordCrossings` by twice its crossings. -/
def eraseEdge {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₀ : CanonEdge H) :
    GoodDrawing V (H.deleteEdges {s(e₀.1.1, e₀.1.2)}) where
  arc e := D.arc ⟨e.1, (H.deleteEdges_adj.mp e.2.1).1, e.2.2⟩
  hvert_not_bend _e j hj := D.hvert_not_bend _ j hj
  hvert_not_seg _e i v := D.hvert_not_seg _ i v
  hbend_disj _e₁ _e₂ hne j₁ j₂ hb1 hb2 :=
    D.hbend_disj _ _ (fun h => hne (Subtype.ext (congr_arg (fun z : CanonEdge H => z.1) h))) j₁ j₂ hb1 hb2
  hbend_not_seg _e₁ _e₂ hne j₁ i₂ hb1 :=
    D.hbend_not_seg _ _ (fun h => hne (Subtype.ext (congr_arg (fun z : CanonEdge H => z.1) h))) j₁ i₂ hb1
  hseg_transverse _e₁ _e₂ hne i₁ i₂ hne' :=
    D.hseg_transverse _ _ (fun h => hne (Subtype.ext (congr_arg (fun z : CanonEdge H => z.1) h))) i₁ i₂ hne'

/-- Base crossing inequality: `|E| ≤ 3 |V| + ordCrossings / 2`. -/
lemma base_crossing_bound {V : Finset ℂ} :
    ∀ (m : ℕ) {H : SimpleGraph V} (D : GoodDrawing V H),
      D.ordCrossings ≤ m →
      Fintype.card (CanonEdge H) ≤ 3 * V.card + D.ordCrossings / 2 := by
  intro m
  induction m with
  | zero =>
    intro H D h0
    have hz : D.ordCrossings = 0 := Nat.le_zero.mp h0
    rw [hz]; simpa using D.crossing_free_card_edges_le hz
  | succ m ih =>
    intro H D hm
    by_cases h0 : D.ordCrossings = 0
    · rw [h0]; simpa using D.crossing_free_card_edges_le h0
    · -- Pick a crossing pair e₁ ≠ e₂
      have hex : ∃ e₁ : CanonEdge H, ∃ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          0 < D.segCrossCount e₁ e₂ := by
        by_contra hall; push Not at hall
        apply h0
        dsimp only [ordCrossings]
        refine Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e₂ he₂ => ?_
        exact Nat.eq_zero_of_le_zero (hall e₁ e₂ he₂)
      obtain ⟨e₀, e₂, he₂, hpos⟩ := hex
      let H' := H.deleteEdges {s(e₀.1.1, e₀.1.2)}
      let D' := D.eraseEdge e₀
      -- Inclusion map emb : CanonEdge H' ↪ CanonEdge H with image = univ.erase e₀
      let emb : CanonEdge H' → CanonEdge H :=
        fun e => ⟨e.1, (H.deleteEdges_adj.mp e.2.1).1, e.2.2⟩
      have hemb_inj : Function.Injective emb :=
        fun a b h => Subtype.ext (congr_arg (fun z : CanonEdge H => z.1) h)
      have hemb_ne : ∀ e : CanonEdge H', emb e ≠ e₀ := by
        intro e h
        have hnot := (H.deleteEdges_adj.mp e.2.1).2
        have hp : e.1 = e₀.1 := congr_arg Subtype.val h
        apply hnot
        simp [hp]
      have hbij_erase : ∃ ev : CanonEdge H' ≃ { e : CanonEdge H // e ≠ e₀ },
          ∀ e, (ev e).1 = emb e := by
        let f : CanonEdge H' → { e : CanonEdge H // e ≠ e₀ } := fun e => ⟨emb e, hemb_ne e⟩
        refine ⟨Equiv.ofBijective f ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), ?_⟩, fun _ => rfl⟩
        rintro ⟨e, hne⟩
        have hnot_sym : s(e.1.1, e.1.2) ≠ s(e₀.1.1, e₀.1.2) := by
          intro hsym
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne (Subtype.ext (Prod.ext h1 h2))
          · exact cLt_asymm e.2.2 (h1 ▸ h2 ▸ e₀.2.2)
        refine ⟨⟨e.1, H.deleteEdges_adj.mpr ⟨e.2.1, by simpa using hnot_sym⟩, e.2.2⟩,
          Subtype.ext rfl⟩
      obtain ⟨ev, hev⟩ := hbij_erase
      have hcard' : Fintype.card (CanonEdge H) = Fintype.card (CanonEdge H') + 1 := by
        have h1 : Fintype.card (CanonEdge H') = ((Finset.univ : Finset (CanonEdge H)).erase e₀).card := by
          rw [Fintype.card_congr ev, ← Fintype.card_coe]
          refine Fintype.card_congr
            ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
             fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
             fun _ => rfl, fun _ => rfl⟩
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ]
        have : 1 ≤ Fintype.card (CanonEdge H) := Fintype.card_pos_iff.mpr ⟨e₀⟩
        omega
      -- ordCrossings D' + 2 ≤ ordCrossings D
      have hcr_drop : D'.ordCrossings + 2 ≤ D.ordCrossings := by
        have hcr_eq : D'.ordCrossings =
            ∑ x ∈ (Finset.univ : Finset (CanonEdge H)).erase e₀,
              ∑ y ∈ ((Finset.univ : Finset (CanonEdge H)).erase e₀).erase x,
                D.segCrossCount x y := by
          have hsum_inst : D'.ordCrossings =
              @Finset.sum (CanonEdge H') ℕ _ (@Finset.univ (CanonEdge H') inferInstance)
                (fun e₁ => @Finset.sum (CanonEdge H') ℕ _ ((@Finset.univ (CanonEdge H') inferInstance).erase e₁)
                  (fun e₂ => D'.segCrossCount e₁ e₂)) := by
            dsimp only [ordCrossings]
            refine Finset.sum_congr (by ext; simp) fun e₁ _ => Finset.sum_congr (by ext; simp) fun e₂ _ => rfl
          rw [hsum_inst]
          refine Finset.sum_bij (fun e _ => emb e) ?_ ?_ ?_ ?_
          · intro e _; exact Finset.mem_erase.mpr ⟨hemb_ne e, Finset.mem_univ _⟩
          · intro a _ b _ h; exact hemb_inj h
          · intro x hx
            have hne : x ≠ e₀ := (Finset.mem_erase.mp hx).1
            exact ⟨ev.symm ⟨x, hne⟩, Finset.mem_univ _, by rw [← hev, Equiv.apply_symm_apply]⟩
          · intro e₁ _
            refine Finset.sum_bij (fun e₂ _ => emb e₂) ?_ ?_ ?_ ?_
            · intro e₂ he₂
              exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp he₂).1 (hemb_inj h),
                Finset.mem_erase.mpr ⟨hemb_ne e₂, Finset.mem_univ _⟩⟩
            · intro a _ b _ h; exact hemb_inj h
            · intro y hy
              have hy1 : y ≠ emb e₁ := (Finset.mem_erase.mp hy).1
              have hy0 : y ≠ e₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
              refine ⟨ev.symm ⟨y, hy0⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
                by rw [← hev, Equiv.apply_symm_apply]⟩
              intro heq; apply hy1
              have := congr_arg (fun z => (ev z).1) heq
              rw [Equiv.apply_symm_apply, hev] at this; exact this
            · intro e₂ _; rfl
        have hdecomp : D.ordCrossings = D'.ordCrossings +
            2 * ∑ x ∈ (Finset.univ : Finset (CanonEdge H)).erase e₀, D.segCrossCount e₀ x := by
          conv_lhs => dsimp only [ordCrossings]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), hcr_eq]
          have hinner : ∀ x ∈ (Finset.univ : Finset (CanonEdge H)).erase e₀,
              ∑ y ∈ (Finset.univ : Finset (CanonEdge H)).erase x, D.segCrossCount x y =
                D.segCrossCount e₀ x +
                  ∑ y ∈ ((Finset.univ : Finset (CanonEdge H)).erase e₀).erase x,
                    D.segCrossCount x y := by
            intro x hx
            have hne : e₀ ≠ x := (Finset.mem_erase.mp hx).1.symm
            have hmem : e₀ ∈ (Finset.univ : Finset (CanonEdge H)).erase x :=
              Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hmem, D.segCrossCount_comm x e₀, Finset.erase_right_comm]
          rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
          ring
        have hsum_ge1 : 1 ≤ ∑ x ∈ (Finset.univ : Finset (CanonEdge H)).erase e₀,
            D.segCrossCount e₀ x := by
          have := Finset.single_le_sum (f := fun x => D.segCrossCount e₀ x) (fun _ _ => Nat.zero_le _) he₂
          omega
        omega
      have hih : Fintype.card (CanonEdge H') ≤ 3 * V.card + D'.ordCrossings / 2 := by
        convert ih D' (by omega)
      omega

/-- Restriction of a `GoodDrawing V H` to a vertex subset `U ⊆ V`. -/
def induce {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (U : Finset ℂ) (hUV : U ⊆ V) :
    GoodDrawing U (H.comap (fun u : U => ⟨u.1, hUV u.2⟩)) where
  arc e := D.arc ⟨(⟨e.1.1.1, hUV e.1.1.2⟩, ⟨e.1.2.1, hUV e.1.2.2⟩), e.2.1, e.2.2⟩
  hvert_not_bend _e j hj hm := D.hvert_not_bend _ j hj (hUV hm)
  hvert_not_seg _e i v := D.hvert_not_seg _ i ⟨v.1, hUV v.2⟩
  hbend_disj _e₁ _e₂ hne j₁ j₂ hb1 hb2 :=
    D.hbend_disj _ _ (fun h => hne (Subtype.ext (Prod.ext
      (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.1 : ℂ)) h))
      (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.2 : ℂ)) h))))) j₁ j₂ hb1 hb2
  hbend_not_seg _e₁ _e₂ hne j₁ i₂ hb1 :=
    D.hbend_not_seg _ _ (fun h => hne (Subtype.ext (Prod.ext
      (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.1 : ℂ)) h))
      (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.2 : ℂ)) h))))) j₁ i₂ hb1
  hseg_transverse _e₁ _e₂ hne i₁ i₂ hne' :=
    D.hseg_transverse _ _ (fun h => hne (Subtype.ext (Prod.ext
      (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.1 : ℂ)) h))
      (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.2 : ℂ)) h))))) i₁ i₂ hne'

/-- Weighted binomial subset sum: probability that a fixed `A ⊆ V` is contained in a random
subset `U ⊆ V` (each element kept independently with probability `p`) equals `p ^ A.card`. -/
lemma powerset_prob_subset {α : Type*} [DecidableEq α] (V A : Finset α) (hAV : A ⊆ V)
    (p : ℝ) :
    ∑ U ∈ V.powerset,
      (if A ⊆ U then p ^ U.card * (1 - p) ^ (V.card - U.card) else 0) = p ^ A.card := by
  classical
  let W := V \ A
  have hdisj : Disjoint A W := Finset.disjoint_sdiff
  have hunion : A ∪ W = V := Finset.union_sdiff_of_subset hAV
  have hcardV : V.card = A.card + W.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hsum : ∑ U ∈ V.powerset,
      (if A ⊆ U then p ^ U.card * (1 - p) ^ (V.card - U.card) else 0) =
      ∑ T ∈ W.powerset, p ^ (A.card + T.card) * (1 - p) ^ (W.card - T.card) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun U _ => U \ A) ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_filter, Finset.mem_powerset] at hU
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hU.1 le_rfl
    · intro U₁ hU₁ U₂ hU₂ heq
      rw [Finset.mem_filter] at hU₁ hU₂
      rw [← Finset.union_sdiff_of_subset hU₁.2, ← Finset.union_sdiff_of_subset hU₂.2, heq]
    · intro T hT
      rw [Finset.mem_powerset] at hT
      have hdisjAT : Disjoint A T := Disjoint.mono_right hT hdisj
      refine ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hAV (hT.trans Finset.sdiff_subset)), Finset.subset_union_left⟩, ?_⟩
      exact Finset.union_sdiff_cancel_left hdisjAT
    · intro U hU
      rw [Finset.mem_filter, Finset.mem_powerset] at hU
      have hdisjU : Disjoint A (U \ A) := Finset.disjoint_sdiff
      have hcardU : U.card = A.card + (U \ A).card := by
        rw [← Finset.card_union_of_disjoint hdisjU, Finset.union_sdiff_of_subset hU.2]
      have hsub : V.card - U.card = W.card - (U \ A).card := by omega
      rw [hsub, hcardU]
  rw [hsum]
  have hfactor : ∀ T ∈ W.powerset,
      p ^ (A.card + T.card) * (1 - p) ^ (W.card - T.card) =
        p ^ A.card * (p ^ T.card * (1 - p) ^ (W.card - T.card)) := fun T _ => by
    rw [pow_add]; ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  -- Evaluate ∑ T ∈ W.powerset, p^|T| (1-p)^(|W|-|T|) = (p + (1 - p))^|W| = 1
  have htot : ∑ T ∈ W.powerset, p ^ T.card * (1 - p) ^ (W.card - T.card) = 1 := by
    have h1 : ∀ (S : Finset α),
        ∑ T ∈ S.powerset, p ^ T.card * (1 - p) ^ (S.card - T.card) = (p + (1 - p)) ^ S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
        · have hcard_ins : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
          have hA : ∑ T ∈ S.powerset, p ^ T.card * (1 - p) ^ ((insert a S).card - T.card) =
              (1 - p) * ∑ T ∈ S.powerset, p ^ T.card * (1 - p) ^ (S.card - T.card) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T hT => ?_
            have hle : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
            rw [hcard_ins, show S.card + 1 - T.card = (S.card - T.card) + 1 by omega, pow_succ]
            ring
          have hB : ∑ T ∈ S.powerset,
              p ^ (insert a T).card * (1 - p) ^ ((insert a S).card - (insert a T).card) =
              p * ∑ T ∈ S.powerset, p ^ T.card * (1 - p) ^ (S.card - T.card) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T hT => ?_
            have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
            rw [Finset.card_insert_of_notMem haT, hcard_ins,
              show S.card + 1 - (T.card + 1) = S.card - T.card by omega, pow_succ]
            ring
          rw [hA, hB, ih, hcard_ins, pow_succ]; ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
          have h2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
          have := congr_arg (fun s => Finset.erase s a) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro T hT hT'
          rcases Finset.mem_image.mp hT' with ⟨T', _, rfl⟩
          exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a T'))
    rw [h1 W]; simp
  rw [htot, mul_one]

/-- Crossing Lemma for a `GoodDrawing` with no crossings between adjacent edges:
if `6 * |V| ≤ |E|`, then `|E|³ / (72 * |V|²) ≤ ordCrossings D / 2`. -/
lemma crossing_lemma_of_no_adj {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H)
    (hno_adj : ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ → 0 < D.segCrossCount e₁ e₂ →
      e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2)
    (hE : 6 * V.card ≤ Fintype.card (CanonEdge H)) :
    ((Fintype.card (CanonEdge H) : ℝ) ^ 3) / (72 * (V.card : ℝ) ^ 2) ≤
      (D.ordCrossings : ℝ) / 2 := by
  classical
  by_cases hV0 : V.card = 0
  · have : Fintype.card (CanonEdge H) = 0 := by
      have hempty : IsEmpty V := ⟨fun v => by
        have he := Finset.card_eq_zero.mp hV0
        exact Finset.notMem_empty v.1 (he ▸ v.2)⟩
      exact Fintype.card_eq_zero_iff.mpr ⟨fun e => hempty.false e.1.1⟩
    simp [hV0]; positivity
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hV0
  have hEpos : (0 : ℝ) < (Fintype.card (CanonEdge H) : ℝ) := by
    have : 0 < Fintype.card (CanonEdge H) := by omega
    exact_mod_cast this
  let p : ℝ := 6 * (V.card : ℝ) / (Fintype.card (CanonEdge H) : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hEpos).mpr (by exact_mod_cast hE)
  let w : Finset ℂ → ℝ := fun U => p ^ U.card * (1 - p) ^ (V.card - U.card)
  have hw_nonneg : ∀ U ∈ V.powerset, 0 ≤ w U := fun U _ => by
    dsimp only [w]; exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  -- Step 1: For every U ⊆ V, relate |E(U)| and ordCrossings(D.induce U) to indicator sums
  have hU_bound : ∀ U ∈ V.powerset,
      (∑ e : CanonEdge H, if ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ) ⊆ U then (1 : ℝ) else 0) ≤
        3 * (U.card : ℝ) +
        (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
          then (D.segCrossCount e₁ e₂ : ℝ) else 0) / 2 := by
    intro U hU
    have hUV : U ⊆ V := Finset.mem_powerset.mp hU
    let HU := H.comap (fun u : U => ⟨u.1, hUV u.2⟩)
    let DU := D.induce U hUV
    have hbase := DU.base_crossing_bound DU.ordCrossings le_rfl
    have hbaseR : (Fintype.card (CanonEdge HU) : ℝ) ≤
        3 * (U.card : ℝ) + (DU.ordCrossings : ℝ) / 2 := by
      have h1 : (Fintype.card (CanonEdge HU) : ℝ) ≤
          (3 * U.card + DU.ordCrossings / 2 : ℕ) := by exact_mod_cast hbase
      have hdiv : ((DU.ordCrossings / 2 : ℕ) : ℝ) ≤ (DU.ordCrossings : ℝ) / 2 := by
        have : 2 * (DU.ordCrossings / 2) ≤ DU.ordCrossings := Nat.mul_div_le _ 2
        have h' : (2 : ℝ) * ((DU.ordCrossings / 2 : ℕ) : ℝ) ≤ (DU.ordCrossings : ℝ) := by exact_mod_cast this
        linarith
      push_cast at h1; linarith
    -- Lift map: CanonEdge HU → CanonEdge H
    let liftE : CanonEdge HU → CanonEdge H :=
      fun e => ⟨(⟨e.1.1.1, hUV e.1.1.2⟩, ⟨e.1.2.1, hUV e.1.2.2⟩), e.2.1, e.2.2⟩
    have hlift_inj : Function.Injective liftE := fun a b h =>
      Subtype.ext (Prod.ext
        (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.1 : ℂ)) h))
        (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.2 : ℂ)) h)))
    have hcard_E : (Fintype.card (CanonEdge HU) : ℝ) =
        ∑ e : CanonEdge H, if ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ) ⊆ U then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      congr 1
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun e _ => liftE e) ?_ ?_ ?_
      · intro e _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact e.1.1.2
        · exact e.1.2.2
      · intro a _ b _ h; exact hlift_inj h
      · intro e he
        have hsub := (Finset.mem_filter.mp he).2
        have hu1 : (e.1.1 : ℂ) ∈ U := hsub (Finset.mem_insert_self _ _)
        have hu2 : (e.1.2 : ℂ) ∈ U := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact ⟨⟨(⟨e.1.1.1, hu1⟩, ⟨e.1.2.1, hu2⟩), e.2.1, e.2.2⟩, Finset.mem_univ _, rfl⟩
    have hcr_U : (DU.ordCrossings : ℝ) =
        ∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
          then (D.segCrossCount e₁ e₂ : ℝ) else 0 := by
      dsimp only [ordCrossings]
      push_cast
      have hfilt1 : ∀ (F : CanonEdge H → ℝ),
          ∑ e₁ : CanonEdge HU, F (liftE e₁) =
            ∑ e₁ : CanonEdge H, if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ)} : Finset ℂ) ⊆ U then F e₁ else 0 := by
        intro F
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun e _ => liftE e) ?_ ?_ ?_ ?_
        · intro e _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact e.1.1.2
          · exact e.1.2.2
        · intro a _ b _ h; exact hlift_inj h
        · intro e he
          have hsub := (Finset.mem_filter.mp he).2
          have hu1 : (e.1.1 : ℂ) ∈ U := hsub (Finset.mem_insert_self _ _)
          have hu2 : (e.1.2 : ℂ) ∈ U := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          exact ⟨⟨(⟨e.1.1.1, hu1⟩, ⟨e.1.2.1, hu2⟩), e.2.1, e.2.2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have hinner : ∀ e₁ : CanonEdge HU,
          ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge HU)).erase e₁, (DU.segCrossCount e₁ e₂ : ℝ) =
          ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase (liftE e₁),
            if ({((liftE e₁).1.1 : ℂ), ((liftE e₁).1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
            then (D.segCrossCount (liftE e₁) e₂ : ℝ) else 0 := by
        intro e₁
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun e₂ _ => liftE e₂) ?_ ?_ ?_ ?_
        · intro e₂ he₂
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp he₂).1 (hlift_inj h), Finset.mem_univ _⟩, ?_⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact e₁.1.1.2
          · exact e₁.1.2.2
          · exact e₂.1.1.2
          · exact e₂.1.2.2
        · intro a _ b _ h; exact hlift_inj h
        · intro e₂ he₂
          rw [Finset.mem_filter, Finset.mem_erase] at he₂
          have hsub := he₂.2
          have hu1 : (e₂.1.1 : ℂ) ∈ U := hsub (by simp)
          have hu2 : (e₂.1.2 : ℂ) ∈ U := hsub (by simp)
          let e₂' : CanonEdge HU := ⟨(⟨e₂.1.1.1, hu1⟩, ⟨e₂.1.2.1, hu2⟩), e₂.2.1, e₂.2.2⟩
          refine ⟨e₂', Finset.mem_erase.mpr ⟨fun h => he₂.1.1 (by have := congr_arg liftE h; exact this), Finset.mem_univ _⟩, rfl⟩
        · intro e₂ _; rfl
      have houter : ∑ e₁ : CanonEdge HU,
          ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge HU)).erase e₁, (DU.segCrossCount e₁ e₂ : ℝ) =
          ∑ e₁ : CanonEdge HU,
            ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase (liftE e₁),
              if ({((liftE e₁).1.1 : ℂ), ((liftE e₁).1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
              then (D.segCrossCount (liftE e₁) e₂ : ℝ) else 0 :=
        Finset.sum_congr rfl fun e₁ _ => hinner e₁
      change ∑ e₁ : CanonEdge HU, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge HU)).erase e₁, (DU.segCrossCount e₁ e₂ : ℝ) = _
      rw [houter, hfilt1 (fun e₁ => ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
        if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
        then (D.segCrossCount e₁ e₂ : ℝ) else 0)]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      split_ifs with h1
      · rfl
      · symm
        refine Finset.sum_eq_zero fun e₂ _ => ?_
        rw [ite_eq_right]
        intro h4; apply h1
        intro z hz
        apply h4
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl
        · left; rfl
        · right; left; rfl
    rw [← hcard_E, ← hcr_U]
    exact hbaseR
  -- Step 2: Multiply by w U and sum over U ∈ V.powerset!
  have hsum_ineq :
      ∑ U ∈ V.powerset, w U *
        (∑ e : CanonEdge H, if ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ) ⊆ U then (1 : ℝ) else 0) ≤
      ∑ U ∈ V.powerset, w U *
        (3 * (U.card : ℝ) +
        (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
          then (D.segCrossCount e₁ e₂ : ℝ) else 0) / 2) :=
    Finset.sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (hU_bound U hU) (hw_nonneg U hU)
  -- Evaluate the 3 weighted expectations!
  have hexp_E : ∑ U ∈ V.powerset, w U *
        (∑ e : CanonEdge H, if ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ) ⊆ U then (1 : ℝ) else 0) =
      p ^ 2 * (Fintype.card (CanonEdge H) : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ e : CanonEdge H,
        ∑ U ∈ V.powerset, w U * (if ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ) ⊆ U then (1 : ℝ) else 0) =
        p ^ 2 := by
      intro e
      have hsub : ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ) ⊆ V := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact e.1.1.2
        · exact e.1.2.2
      have hcard2 : ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ).card = 2 :=
        Finset.card_pair (fun h => H.ne_of_adj e.2.1 (Subtype.ext h))
      have heq := powerset_prob_subset V {(e.1.1 : ℂ), (e.1.2 : ℂ)} hsub p
      rw [hcard2] at heq
      rw [← heq]
      refine Finset.sum_congr rfl fun U _ => ?_
      split_ifs <;> simp [w]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hexp_V : ∑ U ∈ V.powerset, w U * (U.card : ℝ) = p * (V.card : ℝ) := by
    have hcard_sum : ∀ U ∈ V.powerset, (U.card : ℝ) =
        ∑ v ∈ V, if ({v} : Finset ℂ) ⊆ U then (1 : ℝ) else 0 := by
      intro U hU
      rw [Finset.sum_boole]
      congr 1
      have hfilt : V.filter (fun v => ({v} : Finset ℂ) ⊆ U) = U := by
        ext v; simp only [Finset.mem_filter, Finset.singleton_subset_iff]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hU h, h⟩⟩
      rw [hfilt]
    rw [Finset.sum_congr rfl fun U hU => by rw [hcard_sum U hU, Finset.mul_sum]]
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ V,
        ∑ U ∈ V.powerset, w U * (if ({v} : Finset ℂ) ⊆ U then (1 : ℝ) else 0) = p := by
      intro v hv
      have heq := powerset_prob_subset V {v} (Finset.singleton_subset_iff.mpr hv) p
      simp only [Finset.card_singleton, pow_one] at heq
      rw [← heq]
      refine Finset.sum_congr rfl fun U _ => ?_
      split_ifs <;> simp [w]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hexp_cr : ∑ U ∈ V.powerset, w U *
        (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
          then (D.segCrossCount e₁ e₂ : ℝ) else 0) =
      p ^ 4 * (D.ordCrossings : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ e₁ : CanonEdge H,
        ∑ U ∈ V.powerset, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          w U * (if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
            then (D.segCrossCount e₁ e₂ : ℝ) else 0) =
        p ^ 4 * ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁, (D.segCrossCount e₁ e₂ : ℝ) := by
      intro e₁
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ he₂ => ?_
      have hne : e₁ ≠ e₂ := (Finset.mem_erase.mp he₂).1.symm
      by_cases hcr0 : D.segCrossCount e₁ e₂ = 0
      · simp [hcr0]
      · have hpos : 0 < D.segCrossCount e₁ e₂ := Nat.pos_of_ne_zero hcr0
        obtain ⟨h11, h12, h21, h22⟩ := hno_adj e₁ e₂ hne hpos
        let A : Finset ℂ := {(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)}
        have hAV : A ⊆ V := by
          intro z hz; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact e₁.1.1.2
          · exact e₁.1.2.2
          · exact e₂.1.1.2
          · exact e₂.1.2.2
        have hcard4 : A.card = 4 := by
          have hc12 : (e₁.1.1 : ℂ) ≠ (e₁.1.2 : ℂ) := fun h => H.ne_of_adj e₁.2.1 (Subtype.ext h)
          have hc34 : (e₂.1.1 : ℂ) ≠ (e₂.1.2 : ℂ) := fun h => H.ne_of_adj e₂.2.1 (Subtype.ext h)
          have hc13 : (e₁.1.1 : ℂ) ≠ (e₂.1.1 : ℂ) := fun h => h11 (Subtype.ext h)
          have hc14 : (e₁.1.1 : ℂ) ≠ (e₂.1.2 : ℂ) := fun h => h12 (Subtype.ext h)
          have hc23 : (e₁.1.2 : ℂ) ≠ (e₂.1.1 : ℂ) := fun h => h21 (Subtype.ext h)
          have hc24 : (e₁.1.2 : ℂ) ≠ (e₂.1.2 : ℂ) := fun h => h22 (Subtype.ext h)
          dsimp only [A]
          rw [Finset.card_insert_of_notMem (by simp [hc12, hc13, hc14]),
            Finset.card_insert_of_notMem (by simp [hc23, hc24]),
            Finset.card_pair hc34]
        have heq := powerset_prob_subset V A hAV p
        rw [hcard4] at heq
        have hrw : ∑ U ∈ V.powerset, w U * (if A ⊆ U then (D.segCrossCount e₁ e₂ : ℝ) else 0) =
            (D.segCrossCount e₁ e₂ : ℝ) * ∑ U ∈ V.powerset, if A ⊆ U then w U else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ => ?_
          split_ifs <;> ring
        rw [hrw, heq]; ring
    simp_rw [h1]
    rw [← Finset.mul_sum]
    dsimp only [ordCrossings]
    push_cast; rfl
  -- Combine expectations and simplify algebraically!
  have hcomb : p ^ 2 * (Fintype.card (CanonEdge H) : ℝ) ≤
      3 * (p * (V.card : ℝ)) + p ^ 4 * (D.ordCrossings : ℝ) / 2 := by
    have hsplit : ∑ U ∈ V.powerset, w U *
        (3 * (U.card : ℝ) +
        (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
          then (D.segCrossCount e₁ e₂ : ℝ) else 0) / 2) =
        3 * (∑ U ∈ V.powerset, w U * (U.card : ℝ)) +
        (∑ U ∈ V.powerset, w U *
          (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
            if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
            then (D.segCrossCount e₁ e₂ : ℝ) else 0)) / 2 := by
      have hterm : ∀ U ∈ V.powerset,
          w U * (3 * (U.card : ℝ) +
            (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
              if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
              then (D.segCrossCount e₁ e₂ : ℝ) else 0) / 2) =
          3 * (w U * (U.card : ℝ)) +
          (w U * (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
            if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
            then (D.segCrossCount e₁ e₂ : ℝ) else 0)) / 2 := fun U _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hexp_E, hsplit, hexp_V, hexp_cr] at hsum_ineq
    linarith
  have hp_pos : 0 < p := div_pos (by positivity) hEpos
  have h1 : 18 * (V.card : ℝ) ^ 2 / (Fintype.card (CanonEdge H) : ℝ) ≤
      p ^ 4 * ((D.ordCrossings : ℝ) / 2) := by
    have hlhs : p ^ 2 * (Fintype.card (CanonEdge H) : ℝ) - 3 * (p * (V.card : ℝ)) =
        18 * (V.card : ℝ) ^ 2 / (Fintype.card (CanonEdge H) : ℝ) := by
      dsimp only [p]; field_simp; ring
    linarith
  have h2 : p ^ 4 = 1296 * (V.card : ℝ) ^ 4 / (Fintype.card (CanonEdge H) : ℝ) ^ 4 := by
    dsimp only [p]; rw [div_pow]; ring
  rw [h2] at h1
  have hmul := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (Fintype.card (CanonEdge H) : ℝ) ^ 4 / (1296 * (V.card : ℝ) ^ 4) by positivity)
  have hL : (Fintype.card (CanonEdge H) : ℝ) ^ 4 / (1296 * (V.card : ℝ) ^ 4) *
      (18 * (V.card : ℝ) ^ 2 / (Fintype.card (CanonEdge H) : ℝ)) =
      (Fintype.card (CanonEdge H) : ℝ) ^ 3 / (72 * (V.card : ℝ) ^ 2) := by
    field_simp; ring
  have hR : (Fintype.card (CanonEdge H) : ℝ) ^ 4 / (1296 * (V.card : ℝ) ^ 4) *
      (1296 * (V.card : ℝ) ^ 4 / (Fintype.card (CanonEdge H) : ℝ) ^ 4 *
        ((D.ordCrossings : ℝ) / 2)) = (D.ordCrossings : ℝ) / 2 := by
    field_simp
  linarith

end GoodDrawing

/-! ### Part 4B: Uncrossing Adjacent Edges and Full Crossing Lemma -/

lemma left_notMem_openSegment_of_ne {a b : ℂ} (hab : a ≠ b) :
    a ∉ openSegment ℝ a b := by
  intro h
  obtain ⟨t, ht0, _, heq⟩ := mem_openSegment_iff_param.mp h
  have h0 : (t : ℂ) * (b - a) = 0 := by linear_combination -heq
  exact hab ((sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr ht0.ne'))).symm)

lemma right_notMem_openSegment_of_ne {a b : ℂ} (hab : a ≠ b) :
    b ∉ openSegment ℝ a b := by
  rw [openSegment_symm]
  exact left_notMem_openSegment_of_ne hab.symm

namespace PolyArc

/-- Reversal of a simple polygonal arc `a → b` to `b → a`. -/
def rev {a b : ℂ} (A : PolyArc a b) : PolyArc b a where
  k := A.k
  hk := A.hk
  pts j := A.pts ⟨A.k - j.1, by have := j.2; omega⟩
  hstart := by simpa using A.hend
  hend := by simpa using A.hstart
  hinj i j h := by
    have hval := congr_arg Fin.val (A.hinj h)
    dsimp at hval
    have hi := i.2; have hj := j.2
    exact Fin.ext (by omega)
  hno_pt_on_seg i j hm := by
    have hi := i.2
    have hidx : (⟨A.k - i.1, by omega⟩ : Fin (A.k + 1)) = ⟨(A.k - 1 - i.1) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨A.k - (i.1 + 1), by omega⟩ : Fin (A.k + 1)) = ⟨A.k - 1 - i.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hidx2, openSegment_symm] at hm
    exact A.hno_pt_on_seg ⟨A.k - 1 - i.1, by omega⟩ ⟨A.k - j.1, by have := j.2; omega⟩ hm
  hdisj_seg i j hij := by
    have hi := i.2; have hj := j.2
    have hi1 : (⟨A.k - i.1, by omega⟩ : Fin (A.k + 1)) = ⟨(A.k - 1 - i.1) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hi2 : (⟨A.k - (i.1 + 1), by omega⟩ : Fin (A.k + 1)) = ⟨A.k - 1 - i.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hj1 : (⟨A.k - j.1, by omega⟩ : Fin (A.k + 1)) = ⟨(A.k - 1 - j.1) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hj2 : (⟨A.k - (j.1 + 1), by omega⟩ : Fin (A.k + 1)) = ⟨A.k - 1 - j.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hi1, hi2, hj1, hj2]
    have hbase := A.hdisj_seg ⟨A.k - 1 - i.1, by omega⟩ ⟨A.k - 1 - j.1, by omega⟩
      (fun h => hij (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)))
    dsimp only [segOpen, segStart, segEnd] at hbase
    rw [openSegment_symm (𝕜 := ℝ) (x := A.pts ⟨A.k - 1 - i.1, by omega⟩),
      openSegment_symm (𝕜 := ℝ) (x := A.pts ⟨A.k - 1 - j.1, by omega⟩)] at hbase
    exact hbase

lemma rev_segOpen {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) :
    A.rev.segOpen i = A.segOpen ⟨A.k - 1 - i.1, by have := i.2; omega⟩ := by
  dsimp only [segOpen, segStart, segEnd, rev]
  have hi := i.2
  have h1 : (⟨A.k - i.1, by omega⟩ : Fin (A.k + 1)) = ⟨(A.k - 1 - i.1) + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h2 : (⟨A.k - (i.1 + 1), by omega⟩ : Fin (A.k + 1)) = ⟨A.k - 1 - i.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2, openSegment_symm]

lemma rev_segDir {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) :
    A.rev.segEnd i - A.rev.segStart i =
      -(A.segEnd ⟨A.k - 1 - i.1, by have := i.2; omega⟩ -
        A.segStart ⟨A.k - 1 - i.1, by have := i.2; omega⟩) := by
  dsimp only [segStart, segEnd, rev]
  have hi := i.2
  have h1 : (⟨A.k - i.1, by omega⟩ : Fin (A.k + 1)) = ⟨(A.k - 1 - i.1) + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h2 : (⟨A.k - (i.1 + 1), by omega⟩ : Fin (A.k + 1)) = ⟨A.k - 1 - i.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2]; ring

lemma rev_isBend {a b : ℂ} (A : PolyArc a b) (j : Fin (A.k + 1)) :
    A.rev.isBend j ↔ A.isBend ⟨A.k - j.1, by have := j.2; omega⟩ := by
  dsimp only [isBend, rev]
  have hj := j.2
  omega

/-- Parameter `t ∈ (0, 1)` of a point `x ∈ A.segOpen i`. -/
lemma segOpen_param_uniq {p q x : ℂ} (hne : p ≠ q) {t₁ t₂ : ℝ}
    (h1 : x = p + (t₁ : ℂ) * (q - p)) (h2 : x = p + (t₂ : ℂ) * (q - p)) : t₁ = t₂ := by
  have hsub : ((t₁ - t₂ : ℝ) : ℂ) * (q - p) = 0 := by
    push_cast; linear_combination h2 - h1
  have h0 : ((t₁ - t₂ : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne.symm)
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)

/-- Vertex sequence of a spliced arc: prefix of `P` through `iP`, bypass `[a, b]`, suffix of `Q` from `iQ`. -/
def splicePts {u v₁ v₂ : ℂ} (P : PolyArc u v₁) (Q : PolyArc u v₂)
    (iP : Fin P.k) (iQ : Fin Q.k) (a b : ℂ) : Fin ((iP.1 + 2 + (Q.k - iQ.1)) + 1) → ℂ := fun r =>
  if h1 : r.1 ≤ iP.1 then P.pts ⟨r.1, by have := iP.2; omega⟩
  else if r.1 = iP.1 + 1 then a
  else if r.1 = iP.1 + 2 then b
  else Q.pts ⟨iQ.1 + (r.1 - (iP.1 + 2)), by have := r.2; have := iQ.2; omega⟩

lemma splicePts_seg_form {u v₁ v₂ : ℂ} (P : PolyArc u v₁) (Q : PolyArc u v₂)
    (iP : Fin P.k) (iQ : Fin Q.k) (a b : ℂ) (s : Fin (iP.1 + 2 + (Q.k - iQ.1))) :
    openSegment ℝ (splicePts P Q iP iQ a b ⟨s.1, by omega⟩)
                  (splicePts P Q iP iQ a b ⟨s.1 + 1, by omega⟩) =
      if h1 : s.1 < iP.1 then P.segOpen ⟨s.1, by have := iP.2; omega⟩
      else if s.1 = iP.1 then openSegment ℝ (P.segStart iP) a
      else if s.1 = iP.1 + 1 then openSegment ℝ a b
      else if s.1 = iP.1 + 2 then openSegment ℝ b (Q.segEnd iQ)
      else Q.segOpen ⟨iQ.1 + (s.1 - (iP.1 + 2)), by have := s.2; have := iQ.2; omega⟩ := by
  have hs := s.2
  dsimp only [splicePts]
  by_cases h1 : s.1 < iP.1
  · rw [dite_eq_left h1, dite_eq_left (by omega), dite_eq_left (by omega)]; rfl
  · rw [dite_eq_right h1]
    by_cases h2 : s.1 = iP.1
    · rw [ite_eq_left h2, dite_eq_left (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; dsimp [PolyArc.segStart]; congr 1; exact Fin.ext h2
    · rw [ite_eq_right h2]
      by_cases h3 : s.1 = iP.1 + 1
      · rw [ite_eq_left h3, dite_eq_right (by omega), ite_eq_left h3,
          dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right h3]
        by_cases h4 : s.1 = iP.1 + 2
        · rw [ite_eq_left h4, dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h4,
            dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          congr 1; dsimp [PolyArc.segEnd]; congr 1; exact Fin.ext (by dsimp; omega)
        · rw [ite_eq_right h4, dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h4,
            dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          dsimp [PolyArc.segOpen, PolyArc.segStart, PolyArc.segEnd]
          congr 2; exact Fin.ext (by dsimp; omega)

/-- Construct a spliced `PolyArc u v₂` by taking the prefix of `P` up to `a ∈ P.segOpen iP`,
then a single bypass chord `[a, b]`, then the suffix of `Q` from `b ∈ Q.segOpen iQ`. -/
def splice {u v₁ v₂ : ℂ} (P : PolyArc u v₁) (Q : PolyArc u v₂)
    (iP : Fin P.k) (iQ : Fin Q.k) (a b : ℂ)
    (tP tQ : ℝ) (htP0 : 0 < tP) (htP1 : tP < 1) (htQ0 : 0 < tQ) (htQ1 : tQ < 1)
    (ha_eq : a = P.segStart iP + (tP : ℂ) * (P.segEnd iP - P.segStart iP))
    (hb_eq : b = Q.segStart iQ + (tQ : ℂ) * (Q.segEnd iQ - Q.segStart iQ))
    (hab_ne : a ≠ b)
    (ha_not_Q : ∀ j : Fin (Q.k + 1), iQ.1 < j.1 → a ≠ Q.pts j)
    (hb_not_P : ∀ j : Fin (P.k + 1), j.1 ≤ iP.1 → b ≠ P.pts j)
    (hPQ_pts : ∀ (jP : Fin (P.k + 1)) (jQ : Fin (Q.k + 1)),
      jP.1 ≤ iP.1 → iQ.1 < jQ.1 → P.pts jP ≠ Q.pts jQ)
    (hP_no_Qseg : ∀ (jP : Fin (P.k + 1)) (sQ : Fin Q.k),
      jP.1 ≤ iP.1 → iQ.1 ≤ sQ.1 → P.pts jP ∉ Q.segOpen sQ)
    (hQ_no_Pseg : ∀ (jQ : Fin (Q.k + 1)) (sP : Fin P.k),
      iQ.1 < jQ.1 → sP.1 ≤ iP.1 → Q.pts jQ ∉ P.segOpen sP)
    (ha_not_Qseg : ∀ sQ : Fin Q.k, iQ.1 ≤ sQ.1 → a ∉ Q.segOpen sQ)
    (hb_not_Pseg : ∀ sP : Fin P.k, sP.1 ≤ iP.1 → b ∉ P.segOpen sP)
    (hno_pt_chord : (∀ jP : Fin (P.k + 1), jP.1 ≤ iP.1 → P.pts jP ∉ openSegment ℝ a b) ∧
      (∀ jQ : Fin (Q.k + 1), iQ.1 < jQ.1 → Q.pts jQ ∉ openSegment ℝ a b))
    (hchord_disj_P : (∀ sP : Fin P.k, sP.1 < iP.1 → Disjoint (openSegment ℝ a b) (P.segOpen sP)) ∧
      Disjoint (openSegment ℝ a b) (openSegment ℝ (P.segStart iP) a))
    (hchord_disj_Q : (∀ sQ : Fin Q.k, iQ.1 < sQ.1 → Disjoint (openSegment ℝ a b) (Q.segOpen sQ)) ∧
      Disjoint (openSegment ℝ a b) (openSegment ℝ b (Q.segEnd iQ)))
    (hPQ_seg_disj : ∀ (sP : Fin P.k) (sQ : Fin Q.k),
      sP.1 ≤ iP.1 → iQ.1 ≤ sQ.1 →
      Disjoint (if sP.1 = iP.1 then openSegment ℝ (P.segStart iP) a else P.segOpen sP)
               (if sQ.1 = iQ.1 then openSegment ℝ b (Q.segEnd iQ) else Q.segOpen sQ)) :
    PolyArc u v₂ where
  k := iP.1 + 2 + (Q.k - iQ.1)
  hk := by omega
  pts := splicePts P Q iP iQ a b
  hstart := by dsimp only [splicePts]; rw [dite_eq_left (Nat.zero_le _)]; exact P.hstart
  hend := by
    dsimp only [splicePts]
    have h1 : ¬(iP.1 + 2 + (Q.k - iQ.1) ≤ iP.1) := by have := iQ.2; omega
    have h2 : iP.1 + 2 + (Q.k - iQ.1) ≠ iP.1 + 1 := by have := iQ.2; omega
    have h3 : iP.1 + 2 + (Q.k - iQ.1) ≠ iP.1 + 2 := by have := iQ.2; omega
    rw [dite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    rw [show (⟨iQ.1 + (iP.1 + 2 + (Q.k - iQ.1) - (iP.1 + 2)), by have := iQ.2; omega⟩ : Fin (Q.k + 1)) =
        ⟨Q.k, by omega⟩ from Fin.ext (by dsimp; have := iQ.2; omega)]
    exact Q.hend
  hinj r₁ r₂ heq := by
    have ha_in_P : a ∈ P.segOpen iP := mem_openSegment_iff_param.mpr ⟨tP, htP0, htP1, ha_eq⟩
    have hb_in_Q : b ∈ Q.segOpen iQ := mem_openSegment_iff_param.mpr ⟨tQ, htQ0, htQ1, hb_eq⟩
    have hsym : ∀ r₁ r₂ : Fin ((iP.1 + 2 + (Q.k - iQ.1)) + 1), r₁.1 < r₂.1 →
        splicePts P Q iP iQ a b r₁ ≠ splicePts P Q iP iQ a b r₂ := by
      intro r₁ r₂ hlt h
      dsimp only [splicePts] at h
      by_cases a1 : r₁.1 ≤ iP.1
      · rw [dite_eq_left a1] at h
        by_cases b1 : r₂.1 ≤ iP.1
        · rw [dite_eq_left b1] at h
          have := congr_arg Fin.val (P.hinj h); dsimp at this; omega
        · rw [dite_eq_right b1] at h
          by_cases b2 : r₂.1 = iP.1 + 1
          · rw [ite_eq_left b2] at h; exact P.hno_pt_on_seg iP ⟨r₁.1, by have := iP.2; omega⟩ (h ▸ ha_in_P)
          · rw [ite_eq_right b2] at h
            by_cases b3 : r₂.1 = iP.1 + 2
            · rw [ite_eq_left b3] at h; exact hb_not_P ⟨r₁.1, by have := iP.2; omega⟩ a1 h.symm
            · rw [ite_eq_right b3] at h
              exact hPQ_pts ⟨r₁.1, by have := iP.2; omega⟩
                ⟨iQ.1 + (r₂.1 - (iP.1 + 2)), by have := r₂.2; have := iQ.2; omega⟩ a1 (by dsimp; omega) h
      · rw [dite_eq_right a1, dite_eq_right (by omega : ¬(r₂.1 ≤ iP.1))] at h
        by_cases a2 : r₁.1 = iP.1 + 1
        · rw [ite_eq_left a2, ite_eq_right (by omega : r₂.1 ≠ iP.1 + 1)] at h
          by_cases b3 : r₂.1 = iP.1 + 2
          · rw [ite_eq_left b3] at h; exact hab_ne h
          · rw [ite_eq_right b3] at h
            exact ha_not_Q ⟨iQ.1 + (r₂.1 - (iP.1 + 2)), by have := r₂.2; have := iQ.2; omega⟩ (by dsimp; omega) h
        · rw [ite_eq_right a2, ite_eq_right (by omega : r₂.1 ≠ iP.1 + 1)] at h
          by_cases a3 : r₁.1 = iP.1 + 2
          · rw [ite_eq_left a3, ite_eq_right (by omega : r₂.1 ≠ iP.1 + 2)] at h
            exact Q.hno_pt_on_seg iQ ⟨iQ.1 + (r₂.1 - (iP.1 + 2)), by have := r₂.2; have := iQ.2; omega⟩ (h ▸ hb_in_Q)
          · rw [ite_eq_right a3, ite_eq_right (by omega : r₂.1 ≠ iP.1 + 2)] at h
            have := congr_arg Fin.val (Q.hinj h); dsimp at this; omega
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | he | hgt
    · exact (hsym r₁ r₂ hlt heq).elim
    · exact Fin.ext he
    · exact (hsym r₂ r₁ hgt heq.symm).elim
  hno_pt_on_seg s r hm := by
    have ha_in_P : a ∈ P.segOpen iP := mem_openSegment_iff_param.mpr ⟨tP, htP0, htP1, ha_eq⟩
    have hb_in_Q : b ∈ Q.segOpen iQ := mem_openSegment_iff_param.mpr ⟨tQ, htQ0, htQ1, hb_eq⟩
    have hsub_P : openSegment ℝ (P.segStart iP) a ⊆ P.segOpen iP := fun z hz => by
      obtain ⟨s_, hs0, hs1, rfl⟩ := mem_openSegment_iff_param.mp hz
      refine mem_openSegment_iff_param.mpr ⟨s_ * tP, by positivity, by nlinarith, ?_⟩
      rw [ha_eq]; push_cast; ring
    have hsub_Q : openSegment ℝ b (Q.segEnd iQ) ⊆ Q.segOpen iQ := fun z hz => by
      obtain ⟨s_, hs0, hs1, rfl⟩ := mem_openSegment_iff_param.mp hz
      refine mem_openSegment_iff_param.mpr ⟨tQ + s_ * (1 - tQ), by nlinarith, by nlinarith, ?_⟩
      rw [hb_eq]; push_cast; ring
    rw [splicePts_seg_form] at hm
    dsimp only [splicePts] at hm
    by_cases hs1 : s.1 < iP.1
    · rw [dite_eq_left hs1] at hm
      split_ifs at hm with hr1 hr2 hr3
      · exact P.hno_pt_on_seg ⟨s.1, by have := iP.2; omega⟩ ⟨r.1, by have := iP.2; omega⟩ hm
      · exact Set.disjoint_left.mp (P.hdisj_seg iP ⟨s.1, by have := iP.2; omega⟩
          (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)) ha_in_P hm
      · exact hb_not_Pseg ⟨s.1, by have := iP.2; omega⟩ (by dsimp; omega) hm
      · exact hQ_no_Pseg ⟨iQ.1 + (r.1 - (iP.1 + 2)), by have := r.2; have := iQ.2; omega⟩
          ⟨s.1, by have := iP.2; omega⟩ (by dsimp; omega) (by dsimp; omega) hm
    · rw [dite_eq_right hs1] at hm
      by_cases hs2 : s.1 = iP.1
      · rw [ite_eq_left hs2] at hm
        split_ifs at hm with hr1 hr2 hr3
        · exact P.hno_pt_on_seg iP ⟨r.1, by have := iP.2; omega⟩ (hsub_P hm)
        · exact right_notMem_openSegment_of_ne (fun h => by
            have h0 : (tP : ℂ) * (P.segEnd iP - P.segStart iP) = 0 := by linear_combination -ha_eq - h
            exact P.seg_ne iP (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr htP0.ne'))).symm) hm
        · exact hb_not_Pseg iP le_rfl (hsub_P hm)
        · exact hQ_no_Pseg ⟨iQ.1 + (r.1 - (iP.1 + 2)), by have := r.2; have := iQ.2; omega⟩
            iP (by dsimp; omega) le_rfl (hsub_P hm)
      · rw [ite_eq_right hs2] at hm
        by_cases hs3 : s.1 = iP.1 + 1
        · rw [ite_eq_left hs3] at hm
          split_ifs at hm with hr1 hr2 hr3
          · exact hno_pt_chord.1 ⟨r.1, by have := iP.2; omega⟩ hr1 hm
          · exact left_notMem_openSegment_of_ne hab_ne hm
          · exact right_notMem_openSegment_of_ne hab_ne hm
          · exact hno_pt_chord.2 ⟨iQ.1 + (r.1 - (iP.1 + 2)), by have := r.2; have := iQ.2; omega⟩ (by dsimp; omega) hm
        · rw [ite_eq_right hs3] at hm
          by_cases hs4 : s.1 = iP.1 + 2
          · rw [ite_eq_left hs4] at hm
            split_ifs at hm with hr1 hr2 hr3
            · exact hP_no_Qseg ⟨r.1, by have := iP.2; omega⟩ iQ hr1 le_rfl (hsub_Q hm)
            · exact ha_not_Qseg iQ le_rfl (hsub_Q hm)
            · exact left_notMem_openSegment_of_ne (fun h => by
                have h0 : ((1 - tQ : ℝ) : ℂ) * (Q.segEnd iQ - Q.segStart iQ) = 0 := by push_cast; linear_combination hb_eq - h
                exact Q.seg_ne iQ (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith)))).symm) hm
            · exact Q.hno_pt_on_seg iQ ⟨iQ.1 + (r.1 - (iP.1 + 2)), by have := r.2; have := iQ.2; omega⟩ (hsub_Q hm)
          · rw [ite_eq_right hs4] at hm
            split_ifs at hm with hr1 hr2 hr3
            · exact hP_no_Qseg ⟨r.1, by have := iP.2; omega⟩
                ⟨iQ.1 + (s.1 - (iP.1 + 2)), by have := s.2; have := iQ.2; omega⟩ hr1 (by dsimp; omega) hm
            · exact ha_not_Qseg ⟨iQ.1 + (s.1 - (iP.1 + 2)), by have := s.2; have := iQ.2; omega⟩ (by dsimp; omega) hm
            · exact Set.disjoint_left.mp (Q.hdisj_seg iQ
                ⟨iQ.1 + (s.1 - (iP.1 + 2)), by have := s.2; have := iQ.2; omega⟩
                (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)) hb_in_Q hm
            · exact Q.hno_pt_on_seg ⟨iQ.1 + (s.1 - (iP.1 + 2)), by have := s.2; have := iQ.2; omega⟩
                ⟨iQ.1 + (r.1 - (iP.1 + 2)), by have := r.2; have := iQ.2; omega⟩ hm
  hdisj_seg s₁ s₂ hne := by
    have hsub_P : openSegment ℝ (P.segStart iP) a ⊆ P.segOpen iP := fun z hz => by
      obtain ⟨s_, hs0, hs1, rfl⟩ := mem_openSegment_iff_param.mp hz
      refine mem_openSegment_iff_param.mpr ⟨s_ * tP, by positivity, by nlinarith, ?_⟩
      rw [ha_eq]; push_cast; ring
    have hsub_Q : openSegment ℝ b (Q.segEnd iQ) ⊆ Q.segOpen iQ := fun z hz => by
      obtain ⟨s_, hs0, hs1, rfl⟩ := mem_openSegment_iff_param.mp hz
      refine mem_openSegment_iff_param.mpr ⟨tQ + s_ * (1 - tQ), by nlinarith, by nlinarith, ?_⟩
      rw [hb_eq]; push_cast; ring
    have hsym : ∀ s₁ s₂ : Fin (iP.1 + 2 + (Q.k - iQ.1)), s₁.1 < s₂.1 →
        Disjoint (openSegment ℝ (splicePts P Q iP iQ a b ⟨s₁.1, by omega⟩)
                                (splicePts P Q iP iQ a b ⟨s₁.1 + 1, by omega⟩))
                 (openSegment ℝ (splicePts P Q iP iQ a b ⟨s₂.1, by omega⟩)
                                (splicePts P Q iP iQ a b ⟨s₂.1 + 1, by omega⟩)) := by
      intro s₁ s₂ hlt
      rw [splicePts_seg_form, splicePts_seg_form]
      by_cases a1 : s₁.1 < iP.1
      · rw [dite_eq_left a1]
        by_cases b1 : s₂.1 < iP.1
        · rw [dite_eq_left b1]
          exact P.hdisj_seg ⟨s₁.1, by have := iP.2; omega⟩ ⟨s₂.1, by have := iP.2; omega⟩
            (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)
        · rw [dite_eq_right b1]
          by_cases b2 : s₂.1 = iP.1
          · rw [ite_eq_left b2]
            exact (P.hdisj_seg ⟨s₁.1, by have := iP.2; omega⟩ iP
              (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)).mono_right hsub_P
          · rw [ite_eq_right b2]
            by_cases b3 : s₂.1 = iP.1 + 1
            · rw [ite_eq_left b3]; exact (hchord_disj_P.1 ⟨s₁.1, by have := iP.2; omega⟩ a1).symm
            · rw [ite_eq_right b3]
              by_cases b4 : s₂.1 = iP.1 + 2
              · rw [ite_eq_left b4]
                have h := hPQ_seg_disj ⟨s₁.1, by have := iP.2; omega⟩ iQ (by dsimp; omega) le_rfl
                rw [ite_eq_right (by dsimp; omega), ite_eq_left rfl] at h; exact h
              · rw [ite_eq_right b4]
                have h := hPQ_seg_disj ⟨s₁.1, by have := iP.2; omega⟩
                  ⟨iQ.1 + (s₂.1 - (iP.1 + 2)), by have := s₂.2; have := iQ.2; omega⟩ (by dsimp; omega) (by dsimp; omega)
                rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)] at h; exact h
      · rw [dite_eq_right a1, dite_eq_right (by omega : ¬(s₂.1 < iP.1))]
        by_cases a2 : s₁.1 = iP.1
        · rw [ite_eq_left a2, ite_eq_right (by omega : s₂.1 ≠ iP.1)]
          by_cases b3 : s₂.1 = iP.1 + 1
          · rw [ite_eq_left b3]; exact hchord_disj_P.2.symm
          · rw [ite_eq_right b3]
            by_cases b4 : s₂.1 = iP.1 + 2
            · rw [ite_eq_left b4]; simpa using hPQ_seg_disj iP iQ le_rfl le_rfl
            · rw [ite_eq_right b4]
              have h := hPQ_seg_disj iP
                ⟨iQ.1 + (s₂.1 - (iP.1 + 2)), by have := s₂.2; have := iQ.2; omega⟩ le_rfl (by dsimp; omega)
              rw [ite_eq_left rfl, ite_eq_right (by dsimp; omega)] at h; exact h
        · rw [ite_eq_right a2, ite_eq_right (by omega : s₂.1 ≠ iP.1)]
          by_cases a3 : s₁.1 = iP.1 + 1
          · rw [ite_eq_left a3, ite_eq_right (by omega : s₂.1 ≠ iP.1 + 1)]
            by_cases b4 : s₂.1 = iP.1 + 2
            · rw [ite_eq_left b4]; exact hchord_disj_Q.2
            · rw [ite_eq_right b4]
              exact hchord_disj_Q.1 ⟨iQ.1 + (s₂.1 - (iP.1 + 2)), by have := s₂.2; have := iQ.2; omega⟩ (by dsimp; omega)
          · rw [ite_eq_right a3, ite_eq_right (by omega : s₂.1 ≠ iP.1 + 1)]
            by_cases a4 : s₁.1 = iP.1 + 2
            · rw [ite_eq_left a4, ite_eq_right (by omega : s₂.1 ≠ iP.1 + 2)]
              exact (Q.hdisj_seg iQ
                ⟨iQ.1 + (s₂.1 - (iP.1 + 2)), by have := s₂.2; have := iQ.2; omega⟩
                (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)).mono_left hsub_Q
            · rw [ite_eq_right a4, ite_eq_right (by omega : s₂.1 ≠ iP.1 + 2)]
              exact Q.hdisj_seg
                ⟨iQ.1 + (s₁.1 - (iP.1 + 2)), by have := s₁.2; have := iQ.2; omega⟩
                ⟨iQ.1 + (s₂.1 - (iP.1 + 2)), by have := s₂.2; have := iQ.2; omega⟩
                (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hsym s₁ s₂ hlt
    · exact (hsym s₂ s₁ hgt).symm

/-- Segment classification for any `PolyArc.splice` output (in terms of `splicePts`). -/
lemma splicePts_seg_cases {u v₁ v₂ : ℂ} (P : PolyArc u v₁) (Q : PolyArc u v₂)
    (iP : Fin P.k) (iQ : Fin Q.k) (a b : ℂ) {tP tQ : ℝ}
    (htP0 : 0 < tP) (htQ1 : tQ < 1)
    (ha_eq : a = P.segStart iP + (tP : ℂ) * (P.segEnd iP - P.segStart iP))
    (hb_eq : b = Q.segStart iQ + (tQ : ℂ) * (Q.segEnd iQ - Q.segStart iQ))
    (s : Fin (iP.1 + 2 + (Q.k - iQ.1))) :
    let st := splicePts P Q iP iQ a b ⟨s.1, by omega⟩
    let en := splicePts P Q iP iQ a b ⟨s.1 + 1, by omega⟩
    (∃ hs : s.1 < iP.1, openSegment ℝ st en = P.segOpen ⟨s.1, by have := iP.2; omega⟩ ∧
      ∃ c : ℝ, 0 < c ∧ en - st = (c : ℂ) * (P.segEnd ⟨s.1, by have := iP.2; omega⟩ - P.segStart ⟨s.1, by have := iP.2; omega⟩)) ∨
    (s.1 = iP.1 ∧ openSegment ℝ st en = openSegment ℝ (P.segStart iP) a ∧
      ∃ c : ℝ, 0 < c ∧ en - st = (c : ℂ) * (P.segEnd iP - P.segStart iP)) ∨
    (s.1 = iP.1 + 1 ∧ openSegment ℝ st en = openSegment ℝ a b ∧ en - st = b - a) ∨
    (s.1 = iP.1 + 2 ∧ openSegment ℝ st en = openSegment ℝ b (Q.segEnd iQ) ∧
      ∃ c : ℝ, 0 < c ∧ en - st = (c : ℂ) * (Q.segEnd iQ - Q.segStart iQ)) ∨
    (iP.1 + 2 < s.1 ∧ ∃ (sQ : Fin Q.k), iQ.1 < sQ.1 ∧ sQ.1 = iQ.1 + (s.1 - (iP.1 + 2)) ∧
      openSegment ℝ st en = Q.segOpen sQ ∧
      ∃ c : ℝ, 0 < c ∧ en - st = (c : ℂ) * (Q.segEnd sQ - Q.segStart sQ)) := by
  intro st en
  have hs := s.2
  by_cases h1 : s.1 < iP.1
  · left; refine ⟨h1, by rw [splicePts_seg_form, dite_eq_left h1], 1, zero_lt_one, ?_⟩
    dsimp only [st, en, splicePts]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]; simp [PolyArc.segStart, PolyArc.segEnd]
  · by_cases h2 : s.1 = iP.1
    · right; left; refine ⟨h2, by rw [splicePts_seg_form, dite_eq_right h1, ite_eq_left h2], tP, htP0, ?_⟩
      dsimp only [st, en, splicePts]; rw [dite_eq_right (by omega), ite_eq_left (by omega), dite_eq_left (by omega)]
      rw [show P.pts ⟨s.1, by have := iP.2; omega⟩ = P.segStart iP from congr_arg P.pts (Fin.ext h2), ha_eq]; ring
    · by_cases h3 : s.1 = iP.1 + 1
      · right; right; left; refine ⟨h3, by rw [splicePts_seg_form, dite_eq_right h1, ite_eq_right h2, ite_eq_left h3], ?_⟩
        dsimp only [st, en, splicePts]
        rw [dite_eq_right (by omega), ite_eq_left h3, dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · by_cases h4 : s.1 = iP.1 + 2
        · right; right; right; left
          refine ⟨h4, by rw [splicePts_seg_form, dite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4],
            1 - tQ, by linarith, ?_⟩
          dsimp only [st, en, splicePts]
          rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h4,
            dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [show Q.pts ⟨iQ.1 + (s.1 + 1 - (iP.1 + 2)), by have := iQ.2; omega⟩ = Q.segEnd iQ from
            congr_arg Q.pts (Fin.ext (by dsimp; omega)), hb_eq]; push_cast; ring
        · right; right; right; right
          let sQ : Fin Q.k := ⟨iQ.1 + (s.1 - (iP.1 + 2)), by have := iQ.2; omega⟩
          refine ⟨by omega, sQ, by dsimp [sQ]; omega, rfl,
            by rw [splicePts_seg_form, dite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4],
            1, zero_lt_one, ?_⟩
          dsimp only [st, en, splicePts]
          rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h4,
            dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [show Q.pts ⟨iQ.1 + (s.1 + 1 - (iP.1 + 2)), by have := iQ.2; omega⟩ = Q.segEnd sQ from
            congr_arg Q.pts (Fin.ext (by dsimp [sQ]; omega))]
          simp [PolyArc.segStart, sQ]

lemma splicePts_bend_cases {u v₁ v₂ : ℂ} (P : PolyArc u v₁) (Q : PolyArc u v₂)
    (iP : Fin P.k) (iQ : Fin Q.k) (a b : ℂ)
    (j : Fin ((iP.1 + 2 + (Q.k - iQ.1)) + 1)) (hj : 0 < j.1 ∧ j.1 < iP.1 + 2 + (Q.k - iQ.1)) :
    (∃ jP : Fin (P.k + 1), P.isBend jP ∧ jP.1 ≤ iP.1 ∧ splicePts P Q iP iQ a b j = P.pts jP) ∨
    splicePts P Q iP iQ a b j = a ∨ splicePts P Q iP iQ a b j = b ∨
    (∃ jQ : Fin (Q.k + 1), Q.isBend jQ ∧ iQ.1 < jQ.1 ∧ splicePts P Q iP iQ a b j = Q.pts jQ) := by
  dsimp only [splicePts]
  by_cases h1 : j.1 ≤ iP.1
  · left; rw [dite_eq_left h1]
    exact ⟨⟨j.1, by have := iP.2; omega⟩, ⟨hj.1, by dsimp; have := iP.2; omega⟩, h1, rfl⟩
  · rw [dite_eq_right h1]
    by_cases h2 : j.1 = iP.1 + 1
    · right; left; exact ite_eq_left h2
    · rw [ite_eq_right h2]
      by_cases h3 : j.1 = iP.1 + 2
      · right; right; left; exact ite_eq_left h3
      · right; right; right; rw [ite_eq_right h3]
        exact ⟨⟨iQ.1 + (j.1 - (iP.1 + 2)), by have := iQ.2; omega⟩,
          ⟨by dsimp; omega, by dsimp; have := iQ.2; omega⟩, by dsimp; omega, rfl⟩

end PolyArc

/-- Geometric helper for bypass chords around a transverse intersection `x`. -/
lemma bypass_chord_geometry {x v₁ v₂ : ℂ} {ε : ℝ}
    (hv1 : ‖v₁‖ = 1) (hv2 : ‖v₂‖ = 1) (hcr : cross2 v₁ v₂ ≠ 0) (hε : 0 < ε) :
    let a₁ := x - (ε : ℂ) * v₁
    let b₁ := x + (ε : ℂ) * v₁
    let a₂ := x - (ε : ℂ) * v₂
    let b₂ := x + (ε : ℂ) * v₂
    a₂ ≠ b₁ ∧ a₁ ≠ b₂ ∧
    Disjoint (segment ℝ a₂ b₁) (segment ℝ a₁ b₂) ∧
    (∀ z ∈ segment ℝ a₂ b₁, cross2 (z - x) (b₁ - a₂) = ε ^ 2 * cross2 v₁ v₂) ∧
    (∀ z ∈ segment ℝ a₁ b₂, cross2 (z - x) (b₂ - a₁) = -(ε ^ 2 * cross2 v₁ v₂)) ∧
    (∀ z ∈ segment ℝ a₂ b₁, ‖z - x‖ ≤ ε) ∧
    (∀ z ∈ segment ℝ a₁ b₂, ‖z - x‖ ≤ ε) ∧
    cross2 v₁ (b₁ - a₂) ≠ 0 ∧ cross2 v₂ (b₁ - a₂) ≠ 0 ∧
    cross2 v₁ (b₂ - a₁) ≠ 0 ∧ cross2 v₂ (b₂ - a₁) ≠ 0 := by
  intro a₁ b₁ a₂ b₂
  have hd1 : b₁ - a₂ = (ε : ℂ) * (v₁ + v₂) := by dsimp [a₂, b₁]; ring
  have hd2 : b₂ - a₁ = (ε : ℂ) * (v₁ + v₂) := by dsimp [a₁, b₂]; ring
  have hc_v1 : cross2 v₁ (b₁ - a₂) = ε * cross2 v₁ v₂ := by
    rw [hd1, cross2_smul_right, cross2_add_right, cross2_self, zero_add]
  have hc_v2 : cross2 v₂ (b₁ - a₂) = -(ε * cross2 v₁ v₂) := by
    rw [hd1, cross2_smul_right, cross2_add_right, cross2_self, add_zero, cross2_antisymm v₂ v₁]; ring
  have hc_v1' : cross2 v₁ (b₂ - a₁) = ε * cross2 v₁ v₂ := by rw [hd2, ← hd1]; exact hc_v1
  have hc_v2' : cross2 v₂ (b₂ - a₁) = -(ε * cross2 v₁ v₂) := by rw [hd2, ← hd1]; exact hc_v2
  have h1 : ∀ z ∈ segment ℝ a₂ b₁, cross2 (z - x) (b₁ - a₂) = ε ^ 2 * cross2 v₁ v₂ := by
    intro z hz
    obtain ⟨t, _, _, rfl⟩ := mem_segment_iff_param.mp hz
    have hzx : a₂ + (t : ℂ) * (b₁ - a₂) - x = -((ε : ℂ) * v₂) + (t : ℂ) * (b₁ - a₂) := by dsimp [a₂]; ring
    rw [hzx, cross2_add_left, cross2_smul_left, cross2_self, mul_zero, add_zero,
      cross2_neg_left, cross2_smul_left, hc_v2]; ring
  have h2 : ∀ z ∈ segment ℝ a₁ b₂, cross2 (z - x) (b₂ - a₁) = -(ε ^ 2 * cross2 v₁ v₂) := by
    intro z hz
    obtain ⟨t, _, _, rfl⟩ := mem_segment_iff_param.mp hz
    have hzx : a₁ + (t : ℂ) * (b₂ - a₁) - x = -((ε : ℂ) * v₁) + (t : ℂ) * (b₂ - a₁) := by dsimp [a₁]; ring
    rw [hzx, cross2_add_left, cross2_smul_left, cross2_self, mul_zero, add_zero,
      cross2_neg_left, cross2_smul_left, hc_v1']; ring
  have hne1 : a₂ ≠ b₁ := fun h => by
    have : cross2 v₁ (b₁ - a₂) = 0 := by rw [h, sub_self]; simp [cross2]
    rw [hc_v1] at this; exact mul_ne_zero hε.ne' hcr this
  have hne2 : a₁ ≠ b₂ := fun h => by
    have : cross2 v₁ (b₂ - a₁) = 0 := by rw [h, sub_self]; simp [cross2]
    rw [hc_v1'] at this; exact mul_ne_zero hε.ne' hcr this
  have hdisj : Disjoint (segment ℝ a₂ b₁) (segment ℝ a₁ b₂) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    have c1 := h1 z hz1; have c2 := h2 z hz2
    rw [hd1] at c1; rw [hd2] at c2
    have : ε ^ 2 * cross2 v₁ v₂ = 0 := by linarith
    exact mul_ne_zero (pow_ne_zero 2 hε.ne') hcr this
  have hball1 : ∀ z ∈ segment ℝ a₂ b₁, ‖z - x‖ ≤ ε := by
    intro z hz; obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hcomb : a • a₂ + b • b₁ - x = a • (a₂ - x) + b • (b₁ - x) := by
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      simp only [Complex.real_smul]; linear_combination x * habC
    rw [hcomb]
    have ha2 : ‖a₂ - x‖ = ε := by
      dsimp [a₂]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hv2, mul_one]
    have hb1 : ‖b₁ - x‖ = ε := by
      dsimp [b₁]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hv1, mul_one]
    calc ‖a • (a₂ - x) + b • (b₁ - x)‖ ≤ ‖a • (a₂ - x)‖ + ‖b • (b₁ - x)‖ := norm_add_le _ _
      _ = a * ε + b * ε := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ha2, hb1]
      _ = ε := by nlinarith
  have hball2 : ∀ z ∈ segment ℝ a₁ b₂, ‖z - x‖ ≤ ε := by
    intro z hz; obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hcomb : a • a₁ + b • b₂ - x = a • (a₁ - x) + b • (b₂ - x) := by
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      simp only [Complex.real_smul]; linear_combination x * habC
    rw [hcomb]
    have ha1 : ‖a₁ - x‖ = ε := by
      dsimp [a₁]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hv1, mul_one]
    have hb2 : ‖b₂ - x‖ = ε := by
      dsimp [b₂]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hv2, mul_one]
    calc ‖a • (a₁ - x) + b • (b₂ - x)‖ ≤ ‖a • (a₁ - x)‖ + ‖b • (b₂ - x)‖ := norm_add_le _ _
      _ = a * ε + b * ε := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ha1, hb2]
      _ = ε := by nlinarith
  exact ⟨hne1, hne2, hdisj, h1, h2, hball1, hball2,
    by rw [hc_v1]; exact mul_ne_zero hε.ne' hcr,
    by rw [hc_v2]; exact neg_ne_zero.mpr (mul_ne_zero hε.ne' hcr),
    by rw [hc_v1']; exact mul_ne_zero hε.ne' hcr,
    by rw [hc_v2']; exact neg_ne_zero.mpr (mul_ne_zero hε.ne' hcr)⟩

namespace GoodDrawing

open scoped Classical

/-- If two drawings `D, D'` agree on all edges outside `{e₁, e₂}`, the mutual crossings
between `e₁, e₂` strictly decrease, and for every 3rd edge `e₃ ∉ {e₁, e₂}` its sum of crossings
with `e₁` and `e₂` does not increase, then `D'.ordCrossings < D.ordCrossings`. -/
lemma ordCrossings_lt_of_replace_two {V : Finset ℂ} {H : SimpleGraph V}
    (D D' : GoodDrawing V H) (e₁ e₂ : CanonEdge H) (hne12 : e₁ ≠ e₂)
    (hagree : ∀ e : CanonEdge H, e ≠ e₁ → e ≠ e₂ → D'.arc e = D.arc e)
    (hmut : D'.segCrossCount e₁ e₂ < D.segCrossCount e₁ e₂)
    (hother : ∀ e₃ : CanonEdge H, e₃ ≠ e₁ → e₃ ≠ e₂ →
      D'.segCrossCount e₃ e₁ + D'.segCrossCount e₃ e₂ ≤
      D.segCrossCount e₃ e₁ + D.segCrossCount e₃ e₂) :
    D'.ordCrossings < D.ordCrossings := by
  let R : Finset (CanonEdge H) := ((Finset.univ : Finset (CanonEdge H)).erase e₁).erase e₂
  have hcr_same : ∀ x ∈ R, ∀ y ∈ R, D'.segCrossCount x y = D.segCrossCount x y := by
    intro x hx y hy
    have hx2 : x ≠ e₂ := (Finset.mem_erase.mp hx).1
    have hx1 : x ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hy2 : y ≠ e₂ := (Finset.mem_erase.mp hy).1
    have hy1 : y ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    dsimp only [segCrossCount]; rw [hagree x hx1 hx2, hagree y hy1 hy2]
  have hdecomp : ∀ (X : GoodDrawing V H),
      X.ordCrossings =
        (∑ x ∈ R, ∑ y ∈ R.erase x, X.segCrossCount x y) +
        2 * (∑ e₃ ∈ R, (X.segCrossCount e₃ e₁ + X.segCrossCount e₃ e₂)) +
        2 * X.segCrossCount e₁ e₂ := by
    intro X
    dsimp only [ordCrossings]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁)]
    have he2_in1 : e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁ :=
      Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
    have h1 : ∑ y ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁, X.segCrossCount e₁ y =
        X.segCrossCount e₁ e₂ + ∑ y ∈ R, X.segCrossCount y e₁ := by
      rw [← Finset.add_sum_erase _ _ he2_in1]
      exact congr_arg (X.segCrossCount e₁ e₂ + ·) (Finset.sum_congr rfl fun y _ => X.segCrossCount_comm e₁ y)
    have h2 : ∑ y ∈ (Finset.univ : Finset (CanonEdge H)).erase e₂, X.segCrossCount e₂ y =
        X.segCrossCount e₁ e₂ + ∑ y ∈ R, X.segCrossCount y e₂ := by
      have he1_in2 : e₁ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₂ :=
        Finset.mem_erase.mpr ⟨hne12, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ he1_in2, X.segCrossCount_comm e₂ e₁, Finset.erase_right_comm]
      exact congr_arg (X.segCrossCount e₁ e₂ + ·) (Finset.sum_congr rfl fun y _ => X.segCrossCount_comm e₂ y)
    have h3 : ∀ x ∈ R, ∑ y ∈ (Finset.univ : Finset (CanonEdge H)).erase x, X.segCrossCount x y =
        (X.segCrossCount x e₁ + X.segCrossCount x e₂) + ∑ y ∈ R.erase x, X.segCrossCount x y := by
      intro x hx
      have hx2 : x ≠ e₂ := (Finset.mem_erase.mp hx).1
      have hx1 : x ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hm1 : e₁ ∈ (Finset.univ : Finset (CanonEdge H)).erase x :=
        Finset.mem_erase.mpr ⟨hx1.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hm1]
      have hm2 : e₂ ∈ ((Finset.univ : Finset (CanonEdge H)).erase x).erase e₁ :=
        Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_erase.mpr ⟨hx2.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hm2]
      have her : (((Finset.univ : Finset (CanonEdge H)).erase x).erase e₁).erase e₂ = R.erase x := by
        ext y; simp only [R, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      rw [her]; ring
    rw [h1, ← Finset.add_sum_erase _ _ he2_in1, h2, Finset.sum_congr rfl h3,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  rw [hdecomp D', hdecomp D]
  have hsum_R : ∑ x ∈ R, ∑ y ∈ R.erase x, D'.segCrossCount x y =
      ∑ x ∈ R, ∑ y ∈ R.erase x, D.segCrossCount x y :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
      hcr_same x hx y (Finset.mem_of_mem_erase hy)
  have hsum_other : ∑ e₃ ∈ R, (D'.segCrossCount e₃ e₁ + D'.segCrossCount e₃ e₂) ≤
      ∑ e₃ ∈ R, (D.segCrossCount e₃ e₁ + D.segCrossCount e₃ e₂) :=
    Finset.sum_le_sum fun e₃ he₃ =>
      hother e₃ (Finset.mem_erase.mp (Finset.mem_erase.mp he₃).2).1 (Finset.mem_erase.mp he₃).1
  omega

/-- Express `D.segCrossCount e₃ e` as a sum over segments of `e₃` using any equivalent arc `A`. -/
lemma segCrossCount_eq_sum_equiv {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₃ e : CanonEdge H) {a b : ℂ} (A : PolyArc a b)
    (σ : Fin A.k ≃ Fin (D.arc e).k)
    (hopen : ∀ i, A.segOpen i = (D.arc e).segOpen (σ i)) :
    D.segCrossCount e₃ e =
      ∑ s₃ : Fin (D.arc e₃).k,
        ((Finset.univ : Finset (Fin A.k)).filter fun s =>
          ((D.arc e₃).segOpen s₃ ∩ A.segOpen s).Nonempty).card := by
  dsimp only [segCrossCount]
  have hbi : ∑ s₃ : Fin (D.arc e₃).k,
      ((Finset.univ : Finset (Fin A.k)).filter fun s =>
        ((D.arc e₃).segOpen s₃ ∩ A.segOpen s).Nonempty).card =
      ((Finset.univ : Finset (Fin (D.arc e₃).k × Fin A.k)).filter fun p =>
        ((D.arc e₃).segOpen p.1 ∩ A.segOpen p.2).Nonempty).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
    · intro p hp; simp at hp ⊢; exact hp
    · intro a _ b _ h; exact Sigma.ext (congr_arg Prod.fst h) (heq_of_eq (congr_arg Prod.snd h))
    · intro q hq; refine ⟨⟨q.1, q.2⟩, ?_, rfl⟩; simp at hq ⊢; exact hq
  rw [hbi]
  refine Finset.card_bij (fun p _ => (p.1, σ.symm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [hopen, Equiv.apply_symm_apply]
  · intro a _ b _ h
    exact Prod.ext (Prod.mk.inj h).1 (σ.symm.injective (Prod.mk.inj h).2)
  · intro q hq
    refine ⟨(q.1, σ q.2), ?_, Prod.ext rfl (σ.symm_apply_apply _)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rwa [← hopen]

/-- If `w` lies on a closed segment of `D` and is not in `allPts D` (any vertex or bend),
then `w` lies on the open segment. -/
lemma seg_open_of_closed_not_pts {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) {w : ℂ}
    (hnot : ∀ (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)), w ≠ (D.arc e).pts j)
    {e : CanonEdge H} {s : Fin (D.arc e).k}
    (hcl : w ∈ (D.arc e).segClosed s) : w ∈ (D.arc e).segOpen s := by
  obtain ⟨t, ht0, ht1, hwt⟩ := mem_segment_iff_param.mp hcl
  refine mem_openSegment_iff_param.mpr ⟨t, ?_, ?_, hwt⟩
  · rcases eq_or_lt_of_le ht0 with rfl | hlt
    · exfalso; apply hnot e ⟨s.1, by omega⟩; simpa [PolyArc.segStart] using hwt
    · exact hlt
  · rcases eq_or_lt_of_le ht1 with rfl | hlt
    · exfalso; apply hnot e ⟨s.1 + 1, by omega⟩
      rw [hwt]; simp [PolyArc.segStart, PolyArc.segEnd]
    · exact hlt

/-- Orient a canonical edge `e` away from a specified endpoint `u` to its other endpoint `v`. -/
lemma orient_edge_from {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e : CanonEdge H) (u v : V)
    (hor : (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.2 = u ∧ e.1.1 = v)) :
    ∃ A : PolyArc (u : ℂ) (v : ℂ),
      (∃ σ : Fin A.k ≃ Fin (D.arc e).k,
        (∀ i, A.segOpen i = (D.arc e).segOpen (σ i)) ∧
        (∀ i, A.segEnd i - A.segStart i = (D.arc e).segEnd (σ i) - (D.arc e).segStart (σ i) ∨
              A.segEnd i - A.segStart i = -((D.arc e).segEnd (σ i) - (D.arc e).segStart (σ i))) ∧
        (∀ j, A.isBend j → ∃ j', (D.arc e).isBend j' ∧ A.pts j = (D.arc e).pts j')) ∧
      (∀ A' : PolyArc (u : ℂ) (v : ℂ), ∃ B : PolyArc (e.1.1 : ℂ) (e.1.2 : ℂ),
        ∃ τ : Fin B.k ≃ Fin A'.k,
          (∀ i, B.segOpen i = A'.segOpen (τ i)) ∧
          (∀ i, B.segEnd i - B.segStart i = A'.segEnd (τ i) - A'.segStart (τ i) ∨
                B.segEnd i - B.segStart i = -(A'.segEnd (τ i) - A'.segStart (τ i))) ∧
          (∀ j, B.isBend j → ∃ j', A'.isBend j' ∧ B.pts j = A'.pts j')) := by
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2
    refine ⟨D.arc e, ⟨Equiv.refl _, fun _ => rfl, fun _ => Or.inl rfl, fun j hj => ⟨j, hj, rfl⟩⟩,
      fun A' => ⟨A', Equiv.refl _, fun _ => rfl, fun _ => Or.inl rfl, fun j hj => ⟨j, hj, rfl⟩⟩⟩
  · subst h1; subst h2
    let revFin : (n : ℕ) → Fin n ≃ Fin n := fun n =>
      { toFun := fun i => ⟨n - 1 - i.1, by have := i.2; omega⟩
        invFun := fun i => ⟨n - 1 - i.1, by have := i.2; omega⟩
        left_inv := fun i => Fin.ext (by dsimp; have := i.2; omega)
        right_inv := fun i => Fin.ext (by dsimp; have := i.2; omega) }
    refine ⟨(D.arc e).rev,
      ⟨revFin _, fun i => (D.arc e).rev_segOpen i, fun i => Or.inr ((D.arc e).rev_segDir i),
        fun j hj => ⟨⟨(D.arc e).k - j.1, by have := j.2; omega⟩, ((D.arc e).rev_isBend j).mp hj, rfl⟩⟩,
      fun A' => ⟨A'.rev, revFin _, fun i => A'.rev_segOpen i, fun i => Or.inr (A'.rev_segDir i),
        fun j hj => ⟨⟨A'.k - j.1, by have := j.2; omega⟩, (A'.rev_isBend j).mp hj, rfl⟩⟩⟩

/-- Replace the two arcs at `e₁ ≠ e₂` in `D` with `B₁, B₂` to build a new `GoodDrawing V H`. -/
noncomputable def replace_two_arcs {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₁ e₂ : CanonEdge H) (hne12 : e₁ ≠ e₂)
    (B₁ : PolyArc (e₁.1.1 : ℂ) (e₁.1.2 : ℂ)) (B₂ : PolyArc (e₂.1.1 : ℂ) (e₂.1.2 : ℂ))
    (hvb1 : ∀ j, B₁.isBend j → B₁.pts j ∉ V)
    (hvb2 : ∀ j, B₂.isBend j → B₂.pts j ∉ V)
    (hvs1 : ∀ i (v : V), (v : ℂ) ∉ B₁.segOpen i)
    (hvs2 : ∀ i (v : V), (v : ℂ) ∉ B₂.segOpen i)
    (hbd12 : ∀ j₁ j₂, B₁.isBend j₁ → B₂.isBend j₂ → B₁.pts j₁ ≠ B₂.pts j₂)
    (hbd13 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ j₁ j₃, B₁.isBend j₁ → (D.arc e₃).isBend j₃ → B₁.pts j₁ ≠ (D.arc e₃).pts j₃)
    (hbd23 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ j₂ j₃, B₂.isBend j₂ → (D.arc e₃).isBend j₃ → B₂.pts j₂ ≠ (D.arc e₃).pts j₃)
    (hbs12 : ∀ j₁ i₂, B₁.isBend j₁ → B₁.pts j₁ ∉ B₂.segOpen i₂)
    (hbs21 : ∀ j₂ i₁, B₂.isBend j₂ → B₂.pts j₂ ∉ B₁.segOpen i₁)
    (hbs13 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ j₁ i₃, B₁.isBend j₁ → B₁.pts j₁ ∉ (D.arc e₃).segOpen i₃)
    (hbs23 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ j₂ i₃, B₂.isBend j₂ → B₂.pts j₂ ∉ (D.arc e₃).segOpen i₃)
    (hbs31 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ j₃ i₁, (D.arc e₃).isBend j₃ → (D.arc e₃).pts j₃ ∉ B₁.segOpen i₁)
    (hbs32 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ j₃ i₂, (D.arc e₃).isBend j₃ → (D.arc e₃).pts j₃ ∉ B₂.segOpen i₂)
    (htr12 : ∀ i₁ i₂, (B₁.segOpen i₁ ∩ B₂.segOpen i₂).Nonempty →
      cross2 (B₁.segEnd i₁ - B₁.segStart i₁) (B₂.segEnd i₂ - B₂.segStart i₂) ≠ 0)
    (htr31 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ i₃ i₁, ((D.arc e₃).segOpen i₃ ∩ B₁.segOpen i₁).Nonempty →
      cross2 ((D.arc e₃).segEnd i₃ - (D.arc e₃).segStart i₃) (B₁.segEnd i₁ - B₁.segStart i₁) ≠ 0)
    (htr32 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ i₃ i₂, ((D.arc e₃).segOpen i₃ ∩ B₂.segOpen i₂).Nonempty →
      cross2 ((D.arc e₃).segEnd i₃ - (D.arc e₃).segStart i₃) (B₂.segEnd i₂ - B₂.segStart i₂) ≠ 0) :
    GoodDrawing V H := by
  let f : (e : CanonEdge H) → PolyArc (e.1.1 : ℂ) (e.1.2 : ℂ) := fun e =>
    if h1 : e = e₁ then h1 ▸ B₁ else if h2 : e = e₂ then h2 ▸ B₂ else D.arc e
  have hf1 : f e₁ = B₁ := by dsimp [f]; simp
  have hf2 : f e₂ = B₂ := by dsimp [f]; simp [hne12.symm]
  have hfo : ∀ e, e ≠ e₁ → e ≠ e₂ → f e = D.arc e := fun e h1 h2 => by dsimp [f]; simp [h1, h2]
  exact
    { arc := f
      hvert_not_bend := fun e => by
        by_cases h1 : e = e₁
        · subst h1; rw [hf1]; exact hvb1
        · by_cases h2 : e = e₂
          · subst h2; rw [hf2]; exact hvb2
          · rw [hfo e h1 h2]; exact D.hvert_not_bend e
      hvert_not_seg := fun e => by
        by_cases h1 : e = e₁
        · subst h1; rw [hf1]; exact hvs1
        · by_cases h2 : e = e₂
          · subst h2; rw [hf2]; exact hvs2
          · rw [hfo e h1 h2]; exact D.hvert_not_seg e
      hbend_disj := fun ea eb hne => by
        by_cases ha1 : ea = e₁
        · subst ha1
          by_cases hb2 : eb = e₂
          · subst hb2; rw [hf1, hf2]; exact hbd12
          · rw [hf1, hfo eb hne.symm hb2]; exact hbd13 eb hne.symm hb2
        · by_cases ha2 : ea = e₂
          · subst ha2
            by_cases hb1 : eb = e₁
            · subst hb1; rw [hf2, hf1]; exact fun ja jb hba hbb => (hbd12 jb ja hbb hba).symm
            · rw [hf2, hfo eb hb1 hne.symm]; exact hbd23 eb hb1 hne.symm
          · by_cases hb1 : eb = e₁
            · subst hb1; rw [hfo ea ha1 ha2, hf1]; exact fun ja jb hba hbb => (hbd13 ea ha1 ha2 jb ja hbb hba).symm
            · by_cases hb2 : eb = e₂
              · subst hb2; rw [hfo ea ha1 ha2, hf2]; exact fun ja jb hba hbb => (hbd23 ea ha1 ha2 jb ja hbb hba).symm
              · rw [hfo ea ha1 ha2, hfo eb hb1 hb2]; exact D.hbend_disj ea eb hne
      hbend_not_seg := fun ea eb hne => by
        by_cases ha1 : ea = e₁
        · subst ha1
          by_cases hb2 : eb = e₂
          · subst hb2; rw [hf1, hf2]; exact hbs12
          · rw [hf1, hfo eb hne.symm hb2]; exact hbs13 eb hne.symm hb2
        · by_cases ha2 : ea = e₂
          · subst ha2
            by_cases hb1 : eb = e₁
            · subst hb1; rw [hf2, hf1]; exact hbs21
            · rw [hf2, hfo eb hb1 hne.symm]; exact hbs23 eb hb1 hne.symm
          · by_cases hb1 : eb = e₁
            · subst hb1; rw [hfo ea ha1 ha2, hf1]; exact hbs31 ea ha1 ha2
            · by_cases hb2 : eb = e₂
              · subst hb2; rw [hfo ea ha1 ha2, hf2]; exact hbs32 ea ha1 ha2
              · rw [hfo ea ha1 ha2, hfo eb hb1 hb2]; exact D.hbend_not_seg ea eb hne
      hseg_transverse := fun ea eb hne => by
        by_cases ha1 : ea = e₁
        · subst ha1
          by_cases hb2 : eb = e₂
          · subst hb2; rw [hf1, hf2]; exact htr12
          · rw [hf1, hfo eb hne.symm hb2]
            exact fun ia ib hne_int => by
              rw [cross2_antisymm]; exact neg_ne_zero.mpr (htr31 eb hne.symm hb2 ib ia (Set.inter_comm _ _ ▸ hne_int))
        · by_cases ha2 : ea = e₂
          · subst ha2
            by_cases hb1 : eb = e₁
            · subst hb1; rw [hf2, hf1]
              exact fun ia ib hne_int => by
                rw [cross2_antisymm]; exact neg_ne_zero.mpr (htr12 ib ia (Set.inter_comm _ _ ▸ hne_int))
            · rw [hf2, hfo eb hb1 hne.symm]
              exact fun ia ib hne_int => by
                rw [cross2_antisymm]; exact neg_ne_zero.mpr (htr32 eb hb1 hne.symm ib ia (Set.inter_comm _ _ ▸ hne_int))
          · by_cases hb1 : eb = e₁
            · subst hb1; rw [hfo ea ha1 ha2, hf1]; exact htr31 ea ha1 ha2
            · by_cases hb2 : eb = e₂
              · subst hb2; rw [hfo ea ha1 ha2, hf2]; exact htr32 ea ha1 ha2
              · rw [hfo ea ha1 ha2, hfo eb hb1 hb2]; exact D.hseg_transverse ea eb hne }

structure AdjCrossData {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₁ e₂ : CanonEdge H) where
  u : V
  v₁ : V
  v₂ : V
  hv12_ne : v₁ ≠ v₂
  A₁ : PolyArc (u : ℂ) (v₁ : ℂ)
  A₂ : PolyArc (u : ℂ) (v₂ : ℂ)
  σ₁ : Fin A₁.k ≃ Fin (D.arc e₁).k
  hσ1_open : ∀ i, A₁.segOpen i = (D.arc e₁).segOpen (σ₁ i)
  hσ1_dir : ∀ i, A₁.segEnd i - A₁.segStart i = (D.arc e₁).segEnd (σ₁ i) - (D.arc e₁).segStart (σ₁ i) ∨
                 A₁.segEnd i - A₁.segStart i = -((D.arc e₁).segEnd (σ₁ i) - (D.arc e₁).segStart (σ₁ i))
  hσ1_bend : ∀ j, A₁.isBend j → ∃ j', (D.arc e₁).isBend j' ∧ A₁.pts j = (D.arc e₁).pts j'
  σ₂ : Fin A₂.k ≃ Fin (D.arc e₂).k
  hσ2_open : ∀ i, A₂.segOpen i = (D.arc e₂).segOpen (σ₂ i)
  hσ2_dir : ∀ i, A₂.segEnd i - A₂.segStart i = (D.arc e₂).segEnd (σ₂ i) - (D.arc e₂).segStart (σ₂ i) ∨
                 A₂.segEnd i - A₂.segStart i = -((D.arc e₂).segEnd (σ₂ i) - (D.arc e₂).segStart (σ₂ i))
  hσ2_bend : ∀ j, A₂.isBend j → ∃ j', (D.arc e₂).isBend j' ∧ A₂.pts j = (D.arc e₂).pts j'
  rev1 : ∀ A₁' : PolyArc (u : ℂ) (v₁ : ℂ), ∃ B₁ : PolyArc (e₁.1.1 : ℂ) (e₁.1.2 : ℂ),
    ∃ τ₁ : Fin B₁.k ≃ Fin A₁'.k,
      (∀ i, B₁.segOpen i = A₁'.segOpen (τ₁ i)) ∧
      (∀ i, B₁.segEnd i - B₁.segStart i = A₁'.segEnd (τ₁ i) - A₁'.segStart (τ₁ i) ∨
            B₁.segEnd i - B₁.segStart i = -(A₁'.segEnd (τ₁ i) - A₁'.segStart (τ₁ i))) ∧
      (∀ j, B₁.isBend j → ∃ j', A₁'.isBend j' ∧ B₁.pts j = A₁'.pts j')
  rev2 : ∀ A₂' : PolyArc (u : ℂ) (v₂ : ℂ), ∃ B₂ : PolyArc (e₂.1.1 : ℂ) (e₂.1.2 : ℂ),
    ∃ τ₂ : Fin B₂.k ≃ Fin A₂'.k,
      (∀ i, B₂.segOpen i = A₂'.segOpen (τ₂ i)) ∧
      (∀ i, B₂.segEnd i - B₂.segStart i = A₂'.segEnd (τ₂ i) - A₂'.segStart (τ₂ i) ∨
            B₂.segEnd i - B₂.segStart i = -(A₂'.segEnd (τ₂ i) - A₂'.segStart (τ₂ i))) ∧
      (∀ j, B₂.isBend j → ∃ j', A₂'.isBend j' ∧ B₂.pts j = A₂'.pts j')
  i₁ : Fin A₁.k
  i₂ : Fin A₂.k
  j₁ : Fin A₁.k
  j₂ : Fin A₂.k
  x : ℂ
  y : ℂ
  t₁ : ℝ
  t₂ : ℝ
  s₁ : ℝ
  s₂ : ℝ
  ε : ℝ
  ht10 : 0 < t₁
  ht11 : t₁ < 1
  ht20 : 0 < t₂
  ht21 : t₂ < 1
  hs10 : 0 < s₁
  hs11 : s₁ < 1
  hs20 : 0 < s₂
  hs21 : s₂ < 1
  hx1 : x = A₁.segStart i₁ + (t₁ : ℂ) * (A₁.segEnd i₁ - A₁.segStart i₁)
  hx2 : x = A₂.segStart i₂ + (t₂ : ℂ) * (A₂.segEnd i₂ - A₂.segStart i₂)
  hy1 : y = A₁.segStart j₁ + (s₁ : ℂ) * (A₁.segEnd j₁ - A₁.segStart j₁)
  hy2 : y = A₂.segStart j₂ + (s₂ : ℂ) * (A₂.segEnd j₂ - A₂.segStart j₂)
  hmin1 : ∀ (r₁ : Fin A₁.k) (r₂ : Fin A₂.k) (z : ℂ) (t : ℝ), 0 < t → t < 1 →
    z = A₁.segStart r₁ + (t : ℂ) * (A₁.segEnd r₁ - A₁.segStart r₁) → z ∈ A₂.segOpen r₂ →
    (i₁.1 : ℝ) + t₁ ≤ (r₁.1 : ℝ) + t
  hmin2 : ∀ (r₁ : Fin A₁.k) (r₂ : Fin A₂.k) (z : ℂ) (t : ℝ), 0 < t → t < 1 →
    z ∈ A₁.segOpen r₁ → z = A₂.segStart r₂ + (t : ℂ) * (A₂.segEnd r₂ - A₂.segStart r₂) →
    (j₂.1 : ℝ) + s₂ ≤ (r₂.1 : ℝ) + t
  hε_pos : 0 < ε
  hεt1l : ε < t₁ * ‖A₁.segEnd i₁ - A₁.segStart i₁‖
  hεt1r : ε < (1 - t₁) * ‖A₁.segEnd i₁ - A₁.segStart i₁‖
  hεt2l : ε < t₂ * ‖A₂.segEnd i₂ - A₂.segStart i₂‖
  hεt2r : ε < (1 - t₂) * ‖A₂.segEnd i₂ - A₂.segStart i₂‖
  hεs1l : ε < s₁ * ‖A₁.segEnd j₁ - A₁.segStart j₁‖
  hεs1r : ε < (1 - s₁) * ‖A₁.segEnd j₁ - A₁.segStart j₁‖
  hεs2l : ε < s₂ * ‖A₂.segEnd j₂ - A₂.segStart j₂‖
  hεs2r : ε < (1 - s₂) * ‖A₂.segEnd j₂ - A₂.segStart j₂‖
  hεxy : x ≠ y → 3 * ε < ‖x - y‖
  hεV : ∀ v : V, ε < ‖(v : ℂ) - x‖ ∧ ε < ‖(v : ℂ) - y‖
  hεpts : ∀ (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)), ε < ‖(D.arc e).pts j - x‖ ∧ ε < ‖(D.arc e).pts j - y‖
  hεsegs : ∀ (e : CanonEdge H) (s : Fin (D.arc e).k),
    (x ∉ (D.arc e).segClosed s → ∀ z ∈ (D.arc e).segClosed s, ε < ‖z - x‖) ∧
    (y ∉ (D.arc e).segClosed s → ∀ z ∈ (D.arc e).segClosed s, ε < ‖z - y‖)

lemma exists_adjCrossData {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₁ e₂ : CanonEdge H) (hne12 : e₁ ≠ e₂)
    (hcr : 0 < D.segCrossCount e₁ e₂)
    (hadj : e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 ∨ e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) :
    Nonempty (AdjCrossData D e₁ e₂) := by
  obtain ⟨u, v₁, v₂, hv1_eq, hv2_eq⟩ :
      ∃ (u v₁ v₂ : V),
        ((e₁.1.1 = u ∧ e₁.1.2 = v₁) ∨ (e₁.1.2 = u ∧ e₁.1.1 = v₁)) ∧
        ((e₂.1.1 = u ∧ e₂.1.2 = v₂) ∨ (e₂.1.2 = u ∧ e₂.1.1 = v₂)) := by
    rcases hadj with h | h | h | h
    · exact ⟨e₁.1.1, e₁.1.2, e₂.1.2, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨h.symm, rfl⟩⟩
    · exact ⟨e₁.1.1, e₁.1.2, e₂.1.1, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨h.symm, rfl⟩⟩
    · exact ⟨e₁.1.2, e₁.1.1, e₂.1.2, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨h.symm, rfl⟩⟩
    · exact ⟨e₁.1.2, e₁.1.1, e₂.1.1, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨h.symm, rfl⟩⟩
  obtain ⟨A₁, ⟨σ₁, hσ1_open, hσ1_dir, hσ1_bend⟩, rev1⟩ := D.orient_edge_from e₁ u v₁ hv1_eq
  obtain ⟨A₂, ⟨σ₂, hσ2_open, hσ2_dir, hσ2_bend⟩, rev2⟩ := D.orient_edge_from e₂ u v₂ hv2_eq
  have hv12_ne : v₁ ≠ v₂ := by
    intro heq; subst heq; apply hne12
    rcases hv1_eq with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hv2_eq with ⟨h21, h22⟩ | ⟨h21, h22⟩
    · exact Subtype.ext (Prod.ext (h11.trans h21.symm) (h12.trans h22.symm))
    · exfalso; have c1 := e₁.2.2; have c2 := e₂.2.2; rw [h11, h12] at c1; rw [h21, h22] at c2; exact cLt_asymm c1 c2
    · exfalso; have c1 := e₁.2.2; have c2 := e₂.2.2; rw [h11, h12] at c1; rw [h21, h22] at c2; exact cLt_asymm c1 c2
    · exact Subtype.ext (Prod.ext (h12.trans h22.symm) (h11.trans h21.symm))
  have hA12_trans : ∀ (i : Fin A₁.k) (j : Fin A₂.k),
      (A₁.segOpen i ∩ A₂.segOpen j).Nonempty →
      cross2 (A₁.segEnd i - A₁.segStart i) (A₂.segEnd j - A₂.segStart j) ≠ 0 := by
    intro i j hne
    rw [hσ1_open i, hσ2_open j] at hne
    have htr := D.hseg_transverse e₁ e₂ hne12 (σ₁ i) (σ₂ j) hne
    rcases hσ1_dir i with h1 | h1 <;> rcases hσ2_dir j with h2 | h2
    · rwa [h1, h2]
    · rw [h1, h2, cross2_neg_right]; exact neg_ne_zero.mpr htr
    · rw [h1, h2, cross2_neg_left]; exact neg_ne_zero.mpr htr
    · rw [h1, h2, cross2_neg_left, cross2_neg_right, neg_neg]; exact htr
  let CP : Finset (Fin A₁.k × Fin A₂.k) :=
    Finset.univ.filter fun p => (A₁.segOpen p.1 ∩ A₂.segOpen p.2).Nonempty
  have hCP_card : CP.card = D.segCrossCount e₁ e₂ := by
    dsimp only [CP, segCrossCount]
    refine Finset.card_bij (fun p _ => (σ₁ p.1, σ₂ p.2)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [← hσ1_open, ← hσ2_open]
    · intro a _ b _ h; exact Prod.ext (σ₁.injective (congr_arg Prod.fst h)) (σ₂.injective (congr_arg Prod.snd h))
    · intro q hq
      refine ⟨(σ₁.symm q.1, σ₂.symm q.2), ?_, Prod.ext (σ₁.apply_symm_apply _) (σ₂.apply_symm_apply _)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rwa [hσ1_open, hσ2_open, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hCP_ne : CP.Nonempty := Finset.card_pos.mp (hCP_card.symm ▸ hcr)
  have hcross_data : ∀ p ∈ CP, ∃ x : ℂ, ∃ t₁ t₂ : ℝ,
      0 < t₁ ∧ t₁ < 1 ∧ 0 < t₂ ∧ t₂ < 1 ∧
      x = A₁.segStart p.1 + (t₁ : ℂ) * (A₁.segEnd p.1 - A₁.segStart p.1) ∧
      x = A₂.segStart p.2 + (t₂ : ℂ) * (A₂.segEnd p.2 - A₂.segStart p.2) := by
    intro p hp
    obtain ⟨x, hx1, hx2⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨t₁, ht10, ht11, hx1'⟩ := mem_openSegment_iff_param.mp hx1
    obtain ⟨t₂, ht20, ht21, hx2'⟩ := mem_openSegment_iff_param.mp hx2
    exact ⟨x, t₁, t₂, ht10, ht11, ht20, ht21, hx1', hx2'⟩
  let xOf : (Fin A₁.k × Fin A₂.k) → ℂ := fun p => if hp : p ∈ CP then Classical.choose (hcross_data p hp) else 0
  let t1Of : (Fin A₁.k × Fin A₂.k) → ℝ := fun p =>
    if hp : p ∈ CP then Classical.choose (Classical.choose_spec (hcross_data p hp)) else 0
  let t2Of : (Fin A₁.k × Fin A₂.k) → ℝ := fun p =>
    if hp : p ∈ CP then Classical.choose (Classical.choose_spec (Classical.choose_spec (hcross_data p hp))) else 0
  have hspec : ∀ p ∈ CP, 0 < t1Of p ∧ t1Of p < 1 ∧ 0 < t2Of p ∧ t2Of p < 1 ∧
      xOf p = A₁.segStart p.1 + (t1Of p : ℂ) * (A₁.segEnd p.1 - A₁.segStart p.1) ∧
      xOf p = A₂.segStart p.2 + (t2Of p : ℂ) * (A₂.segEnd p.2 - A₂.segStart p.2) := by
    intro p hp; dsimp only [xOf, t1Of, t2Of]
    rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcross_data p hp)))
  have huniq_pt : ∀ p ∈ CP, ∀ z, z ∈ A₁.segOpen p.1 → z ∈ A₂.segOpen p.2 → z = xOf p := by
    intro p hp z hz1 hz2
    have hsp := hspec p hp
    have htr := hA12_trans p.1 p.2 ⟨z, hz1, hz2⟩
    obtain ⟨tz1, _, _, hz1'⟩ := mem_openSegment_iff_param.mp hz1
    obtain ⟨tz2, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
    exact eq_of_mem_lines_cross2_ne htr ⟨tz1, hz1'⟩ ⟨t1Of p, hsp.2.2.2.2.1⟩ ⟨tz2, hz2'⟩ ⟨t2Of p, hsp.2.2.2.2.2⟩
  obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image CP (fun p => (p.1.1 : ℝ) + t1Of p) hCP_ne
  obtain ⟨q₀, hq₀, hq₀_min⟩ := Finset.exists_min_image CP (fun p => (p.2.1 : ℝ) + t2Of p) hCP_ne
  let i₁ := p₀.1; let i₂ := p₀.2; let x := xOf p₀; let t₁ := t1Of p₀; let t₂ := t2Of p₀
  let j₁ := q₀.1; let j₂ := q₀.2; let y := xOf q₀; let s₁ := t1Of q₀; let s₂ := t2Of q₀
  have hsp_p := hspec p₀ hp₀; have hsp_q := hspec q₀ hq₀
  let allPts : Finset ℂ := V ∪ (Finset.univ : Finset (CanonEdge H)).biUnion fun e =>
    (Finset.univ : Finset (Fin ((D.arc e).k + 1))).image (D.arc e).pts
  have hnot_allPts : ∀ (w : ℂ) (s : Fin (D.arc e₁).k), w ∈ (D.arc e₁).segOpen s → w ∉ allPts := by
    intro w s hw hm
    rcases Finset.mem_union.mp hm with hV | hB
    · exact D.hvert_not_seg e₁ s ⟨w, hV⟩ hw
    · rcases Finset.mem_biUnion.mp hB with ⟨e, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨j, _, rfl⟩
      by_cases hb : (D.arc e).isBend j
      · by_cases hee : e = e₁
        · subst hee; exact (D.arc e).hno_pt_on_seg s j hw
        · exact D.hbend_not_seg e e₁ hee j s hb hw
      · dsimp only [PolyArc.isBend] at hb
        have hV : (D.arc e).pts j ∈ V := by
          by_cases h0 : j.1 = 0
          · rw [show j = ⟨0, by omega⟩ from Fin.ext h0, (D.arc e).hstart]; exact e.1.1.2
          · rw [show j = ⟨(D.arc e).k, by omega⟩ from Fin.ext (by dsimp; have := j.2; omega), (D.arc e).hend]; exact e.1.2.2
        exact D.hvert_not_seg e₁ s ⟨_, hV⟩ hw
  have hx_not_pts : x ∉ allPts := hnot_allPts x (σ₁ i₁)
    (by rw [← hσ1_open i₁]; exact mem_openSegment_iff_param.mpr ⟨t₁, hsp_p.1, hsp_p.2.1, hsp_p.2.2.2.2.1⟩)
  have hy_not_pts : y ∉ allPts := hnot_allPts y (σ₁ j₁)
    (by rw [← hσ1_open j₁]; exact mem_openSegment_iff_param.mpr ⟨s₁, hsp_q.1, hsp_q.2.1, hsp_q.2.2.2.2.1⟩)
  have hpts : ∃ ε₁ > 0, ∀ z ∈ allPts, ε₁ < ‖z - x‖ ∧ ε₁ < ‖z - y‖ := by
    by_cases hne : allPts.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := Finset.exists_min_image allPts (fun z => min ‖z - x‖ ‖z - y‖) hne
      have hpos : 0 < min ‖z₀ - x‖ ‖z₀ - y‖ := lt_min
        (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hx_not_pts (h ▸ hz₀)))
        (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hy_not_pts (h ▸ hz₀)))
      refine ⟨min ‖z₀ - x‖ ‖z₀ - y‖ / 2, by positivity, fun z hz => ?_⟩
      have hle := hmin z hz
      exact ⟨by linarith [min_le_left ‖z - x‖ ‖z - y‖], by linarith [min_le_right ‖z - x‖ ‖z - y‖]⟩
    · refine ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  have hsegs : ∃ ε₂ > 0, ∀ (e : CanonEdge H) (s : Fin (D.arc e).k),
      (x ∉ (D.arc e).segClosed s → ∀ z ∈ (D.arc e).segClosed s, ε₂ < ‖z - x‖) ∧
      (y ∉ (D.arc e).segClosed s → ∀ z ∈ (D.arc e).segClosed s, ε₂ < ‖z - y‖) := by
    let Segs : Type := Σ e : CanonEdge H, Fin (D.arc e).k
    let fx : Segs → ℝ := fun p => if x ∉ (D.arc p.1).segClosed p.2 then Metric.infDist x ((D.arc p.1).segClosed p.2) else 1
    let fy : Segs → ℝ := fun p => if y ∉ (D.arc p.1).segClosed p.2 then Metric.infDist y ((D.arc p.1).segClosed p.2) else 1
    have hpos_seg : ∀ (w : ℂ) (p : Segs), w ∉ (D.arc p.1).segClosed p.2 → 0 < Metric.infDist w ((D.arc p.1).segClosed p.2) := by
      intro w p hnot
      have hcomp : IsCompact ((D.arc p.1).segClosed p.2) := by
        dsimp only [PolyArc.segClosed]; rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
      exact (hcomp.isClosed.notMem_iff_infDist_pos ⟨_, left_mem_segment _ _ _⟩).mp hnot
    by_cases hne : (Finset.univ : Finset Segs).Nonempty
    · obtain ⟨p', _, hmin⟩ := Finset.exists_min_image Finset.univ (fun p => min (fx p) (fy p)) hne
      have hpos : 0 < min (fx p') (fy p') := lt_min
        (by dsimp only [fx]; by_cases h : x ∉ (D.arc p'.1).segClosed p'.2
            · rw [ite_eq_left h]; exact hpos_seg x p' h
            · rw [ite_eq_right h]; exact zero_lt_one)
        (by dsimp only [fy]; by_cases h : y ∉ (D.arc p'.1).segClosed p'.2
            · rw [ite_eq_left h]; exact hpos_seg y p' h
            · rw [ite_eq_right h]; exact zero_lt_one)
      refine ⟨min (fx p') (fy p') / 2, by positivity, fun e s => ⟨fun hnot z hz => ?_, fun hnot z hz => ?_⟩⟩
      · have hle := hmin ⟨e, s⟩ (Finset.mem_univ _)
        have h1 : fx ⟨e, s⟩ = Metric.infDist x ((D.arc e).segClosed s) := by dsimp [fx]; rw [ite_eq_left hnot]
        have h2 : Metric.infDist x ((D.arc e).segClosed s) ≤ ‖z - x‖ := by rw [← dist_eq_norm, dist_comm]; exact Metric.infDist_le_dist_of_mem hz
        linarith [min_le_left (fx ⟨e, s⟩) (fy ⟨e, s⟩)]
      · have hle := hmin ⟨e, s⟩ (Finset.mem_univ _)
        have h1 : fy ⟨e, s⟩ = Metric.infDist y ((D.arc e).segClosed s) := by dsimp [fy]; rw [ite_eq_left hnot]
        have h2 : Metric.infDist y ((D.arc e).segClosed s) ≤ ‖z - y‖ := by rw [← dist_eq_norm, dist_comm]; exact Metric.infDist_le_dist_of_mem hz
        linarith [min_le_right (fx ⟨e, s⟩) (fy ⟨e, s⟩)]
    · refine ⟨1, zero_lt_one, fun e s => (hne ⟨⟨e, s⟩, Finset.mem_univ _⟩).elim⟩
  obtain ⟨ε₁, hε1, h1⟩ := hpts; obtain ⟨ε₂, hε2, h2⟩ := hsegs
  let ε_xy : ℝ := if x ≠ y then ‖x - y‖ / 4 else 1
  have hεxy_pos : 0 < ε_xy := by
    dsimp only [ε_xy]; split_ifs with h
    · exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (by norm_num)
    · exact zero_lt_one
  let ε_seg1 := min (min (t₁ * ‖A₁.segEnd i₁ - A₁.segStart i₁‖) ((1 - t₁) * ‖A₁.segEnd i₁ - A₁.segStart i₁‖))
                    (min (t₂ * ‖A₂.segEnd i₂ - A₂.segStart i₂‖) ((1 - t₂) * ‖A₂.segEnd i₂ - A₂.segStart i₂‖))
  let ε_seg2 := min (min (s₁ * ‖A₁.segEnd j₁ - A₁.segStart j₁‖) ((1 - s₁) * ‖A₁.segEnd j₁ - A₁.segStart j₁‖))
                    (min (s₂ * ‖A₂.segEnd j₂ - A₂.segStart j₂‖) ((1 - s₂) * ‖A₂.segEnd j₂ - A₂.segStart j₂‖))
  have hεs1 : 0 < ε_seg1 := by
    have hn1 : 0 < ‖A₁.segEnd i₁ - A₁.segStart i₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (A₁.seg_ne i₁).symm)
    have hn2 : 0 < ‖A₂.segEnd i₂ - A₂.segStart i₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (A₂.seg_ne i₂).symm)
    exact lt_min (lt_min (mul_pos hsp_p.1 hn1) (mul_pos (by linarith [hsp_p.2.1]) hn1))
                 (lt_min (mul_pos hsp_p.2.2.1 hn2) (mul_pos (by linarith [hsp_p.2.2.2.1]) hn2))
  have hεs2 : 0 < ε_seg2 := by
    have hn1 : 0 < ‖A₁.segEnd j₁ - A₁.segStart j₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (A₁.seg_ne j₁).symm)
    have hn2 : 0 < ‖A₂.segEnd j₂ - A₂.segStart j₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (A₂.seg_ne j₂).symm)
    exact lt_min (lt_min (mul_pos hsp_q.1 hn1) (mul_pos (by linarith [hsp_q.2.1]) hn1))
                 (lt_min (mul_pos hsp_q.2.2.1 hn2) (mul_pos (by linarith [hsp_q.2.2.2.1]) hn2))
  let ε := min (min ε₁ ε₂) (min ε_xy (min (ε_seg1 / 2) (ε_seg2 / 2)))
  have hε_pos : 0 < ε := lt_min (lt_min hε1 hε2) (lt_min hεxy_pos (lt_min (by positivity) (by positivity)))
  have hle1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hlexy : ε ≤ ε_xy := (min_le_right _ _).trans (min_le_left _ _)
  have hles1 : ε ≤ ε_seg1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hles2 : ε ≤ ε_seg2 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨{
    u := u, v₁ := v₁, v₂ := v₂, hv12_ne := hv12_ne, A₁ := A₁, A₂ := A₂,
    σ₁ := σ₁, hσ1_open := hσ1_open, hσ1_dir := hσ1_dir, hσ1_bend := hσ1_bend,
    σ₂ := σ₂, hσ2_open := hσ2_open, hσ2_dir := hσ2_dir, hσ2_bend := hσ2_bend,
    rev1 := rev1, rev2 := rev2,
    i₁ := i₁, i₂ := i₂, j₁ := j₁, j₂ := j₂, x := x, y := y,
    t₁ := t₁, t₂ := t₂, s₁ := s₁, s₂ := s₂, ε := ε,
    ht10 := hsp_p.1, ht11 := hsp_p.2.1, ht20 := hsp_p.2.2.1, ht21 := hsp_p.2.2.2.1,
    hs10 := hsp_q.1, hs11 := hsp_q.2.1, hs20 := hsp_q.2.2.1, hs21 := hsp_q.2.2.2.1,
    hx1 := hsp_p.2.2.2.2.1, hx2 := hsp_p.2.2.2.2.2, hy1 := hsp_q.2.2.2.2.1, hy2 := hsp_q.2.2.2.2.2,
    hmin1 := fun r₁ r₂ z t ht0 ht1 hz1 hz2 => by
      have hz1o : z ∈ A₁.segOpen r₁ := mem_openSegment_iff_param.mpr ⟨t, ht0, ht1, hz1⟩
      have hmem : (r₁, r₂) ∈ CP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz1o, hz2⟩⟩
      have hzeq := huniq_pt (r₁, r₂) hmem z hz1o hz2
      have hteq := PolyArc.segOpen_param_uniq (A₁.seg_ne r₁) hz1 (hzeq ▸ (hspec (r₁, r₂) hmem).2.2.2.2.1)
      have hmin := hp₀_min (r₁, r₂) hmem
      rwa [← hteq] at hmin
    hmin2 := fun r₁ r₂ z t ht0 ht1 hz1 hz2 => by
      have hz2o : z ∈ A₂.segOpen r₂ := mem_openSegment_iff_param.mpr ⟨t, ht0, ht1, hz2⟩
      have hmem : (r₁, r₂) ∈ CP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz1, hz2o⟩⟩
      have hzeq := huniq_pt (r₁, r₂) hmem z hz1 hz2o
      have hteq := PolyArc.segOpen_param_uniq (A₂.seg_ne r₂) hz2 (hzeq ▸ (hspec (r₁, r₂) hmem).2.2.2.2.2)
      have hmin := hq₀_min (r₁, r₂) hmem
      rwa [← hteq] at hmin
    hε_pos := hε_pos,
    hεt1l := by linarith [((min_le_left _ _).trans (min_le_left _ _) : ε_seg1 ≤ t₁ * ‖A₁.segEnd i₁ - A₁.segStart i₁‖)],
    hεt1r := by linarith [((min_le_left _ _).trans (min_le_right _ _) : ε_seg1 ≤ (1 - t₁) * ‖A₁.segEnd i₁ - A₁.segStart i₁‖)],
    hεt2l := by linarith [((min_le_right _ _).trans (min_le_left _ _) : ε_seg1 ≤ t₂ * ‖A₂.segEnd i₂ - A₂.segStart i₂‖)],
    hεt2r := by linarith [((min_le_right _ _).trans (min_le_right _ _) : ε_seg1 ≤ (1 - t₂) * ‖A₂.segEnd i₂ - A₂.segStart i₂‖)],
    hεs1l := by linarith [((min_le_left _ _).trans (min_le_left _ _) : ε_seg2 ≤ s₁ * ‖A₁.segEnd j₁ - A₁.segStart j₁‖)],
    hεs1r := by linarith [((min_le_left _ _).trans (min_le_right _ _) : ε_seg2 ≤ (1 - s₁) * ‖A₁.segEnd j₁ - A₁.segStart j₁‖)],
    hεs2l := by linarith [((min_le_right _ _).trans (min_le_left _ _) : ε_seg2 ≤ s₂ * ‖A₂.segEnd j₂ - A₂.segStart j₂‖)],
    hεs2r := by linarith [((min_le_right _ _).trans (min_le_right _ _) : ε_seg2 ≤ (1 - s₂) * ‖A₂.segEnd j₂ - A₂.segStart j₂‖)],
    hεxy := fun hxy => by
      have : ε_xy = ‖x - y‖ / 4 := by dsimp [ε_xy]; rw [ite_eq_left hxy]
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      linarith,
    hεV := fun v => let h := h1 v.1 (Finset.mem_union_left _ v.2); ⟨lt_of_le_of_lt hle1 h.1, lt_of_le_of_lt hle1 h.2⟩,
    hεpts := fun e j => let h := h1 ((D.arc e).pts j) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)); ⟨lt_of_le_of_lt hle1 h.1, lt_of_le_of_lt hle1 h.2⟩,
    hεsegs := fun e s => ⟨fun hnot z hz => lt_of_le_of_lt hle2 ((h2 e s).1 hnot z hz),
      fun hnot z hz => lt_of_le_of_lt hle2 ((h2 e s).2 hnot z hz)⟩ }⟩

namespace AdjCrossData

noncomputable def v₁x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  unitDir (G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁)

noncomputable def v₂x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  unitDir (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂)

noncomputable def v₁y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  unitDir (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁)

noncomputable def v₂y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  unitDir (G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂)

noncomputable def d1x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℝ :=
  ‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖

noncomputable def d2x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℝ :=
  ‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖

noncomputable def d1y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℝ :=
  ‖G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁‖

noncomputable def d2y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℝ :=
  ‖G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂‖

noncomputable def ax {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  G.x - (G.ε : ℂ) * G.v₁x

noncomputable def bx {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  G.x + (G.ε : ℂ) * G.v₂x

noncomputable def ay {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  G.y - (G.ε : ℂ) * G.v₂y

noncomputable def by_ {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  G.y + (G.ε : ℂ) * G.v₁y

lemma d1x_pos {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : 0 < G.d1x :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (G.A₁.seg_ne G.i₁).symm)

lemma d2x_pos {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : 0 < G.d2x :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (G.A₂.seg_ne G.i₂).symm)

lemma d1y_pos {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : 0 < G.d1y :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (G.A₁.seg_ne G.j₁).symm)

lemma d2y_pos {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : 0 < G.d2y :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (G.A₂.seg_ne G.j₂).symm)

lemma norm_v₁x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ‖G.v₁x‖ = 1 :=
  norm_unitDir (sub_ne_zero.mpr (G.A₁.seg_ne G.i₁).symm)

lemma norm_v₂x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ‖G.v₂x‖ = 1 :=
  norm_unitDir (sub_ne_zero.mpr (G.A₂.seg_ne G.i₂).symm)

lemma norm_v₁y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ‖G.v₁y‖ = 1 :=
  norm_unitDir (sub_ne_zero.mpr (G.A₁.seg_ne G.j₁).symm)

lemma norm_v₂y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ‖G.v₂y‖ = 1 :=
  norm_unitDir (sub_ne_zero.mpr (G.A₂.seg_ne G.j₂).symm)

lemma A12_trans {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (i : Fin G.A₁.k) (j : Fin G.A₂.k) (hne : (G.A₁.segOpen i ∩ G.A₂.segOpen j).Nonempty) :
    cross2 (G.A₁.segEnd i - G.A₁.segStart i) (G.A₂.segEnd j - G.A₂.segStart j) ≠ 0 := by
  rw [G.hσ1_open i, G.hσ2_open j] at hne
  have htr := D.hseg_transverse e₁ e₂ hne12 (G.σ₁ i) (G.σ₂ j) hne
  rcases G.hσ1_dir i with h1 | h1 <;> rcases G.hσ2_dir j with h2 | h2
  · rwa [h1, h2]
  · rw [h1, h2, cross2_neg_right]; exact neg_ne_zero.mpr htr
  · rw [h1, h2, cross2_neg_left]; exact neg_ne_zero.mpr htr
  · rw [h1, h2, cross2_neg_left, cross2_neg_right, neg_neg]; exact htr

lemma cross_x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂) :
    cross2 G.v₁x G.v₂x ≠ 0 := by
  have htr := G.A12_trans hne12 G.i₁ G.i₂ ⟨G.x,
    mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩,
    mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩⟩
  have h1 : G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁ = (G.d1x : ℂ) * G.v₁x := by
    have hd : (‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1x_pos.ne'
    dsimp [v₁x, d1x, unitDir]; rw [mul_div_cancel₀ _ hd]
  have h2 : G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂ = (G.d2x : ℂ) * G.v₂x := by
    have hd : (‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2x_pos.ne'
    dsimp [v₂x, d2x, unitDir]; rw [mul_div_cancel₀ _ hd]
  rw [h1, h2, cross2_smul_left, cross2_smul_right] at htr
  exact fun h => htr (by rw [h, mul_zero, mul_zero])

lemma cross_y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂) :
    cross2 G.v₁y G.v₂y ≠ 0 := by
  have htr := G.A12_trans hne12 G.j₁ G.j₂ ⟨G.y,
    mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩,
    mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩⟩
  have h1 : G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁ = (G.d1y : ℂ) * G.v₁y := by
    have hd : (‖G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1y_pos.ne'
    dsimp [v₁y, d1y, unitDir]; rw [mul_div_cancel₀ _ hd]
  have h2 : G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂ = (G.d2y : ℂ) * G.v₂y := by
    have hd : (‖G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2y_pos.ne'
    dsimp [v₂y, d2y, unitDir]; rw [mul_div_cancel₀ _ hd]
  rw [h1, h2, cross2_smul_left, cross2_smul_right] at htr
  exact fun h => htr (by rw [h, mul_zero, mul_zero])

lemma ax_eq {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    G.ax = G.A₁.segStart G.i₁ + ((G.t₁ - G.ε / G.d1x : ℝ) : ℂ) * (G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁) := by
  dsimp only [ax, v₁x, unitDir, d1x]; rw [G.hx1]
  have hdne : (‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1x_pos.ne'
  push_cast; field_simp; ring

lemma bx_eq {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    G.bx = G.A₂.segStart G.i₂ + ((G.t₂ + G.ε / G.d2x : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) := by
  dsimp only [bx, v₂x, unitDir, d2x]; rw [G.hx2]
  have hdne : (‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2x_pos.ne'
  push_cast; field_simp; ring

lemma ay_eq {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    G.ay = G.A₂.segStart G.j₂ + ((G.s₂ - G.ε / G.d2y : ℝ) : ℂ) * (G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂) := by
  dsimp only [ay, v₂y, unitDir, d2y]; rw [G.hy2]
  have hdne : (‖G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2y_pos.ne'
  push_cast; field_simp; ring

lemma by_eq {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    G.by_ = G.A₁.segStart G.j₁ + ((G.s₁ + G.ε / G.d1y : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) := by
  dsimp only [by_, v₁y, unitDir, d1y]; rw [G.hy1]
  have hdne : (‖G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1y_pos.ne'
  push_cast; field_simp; ring

lemma x_eq_y_iff {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂) :
    G.x = G.y ↔ G.i₁ = G.j₁ ∧ G.i₂ = G.j₂ := by
  constructor
  · intro hxy
    have hx1 : G.x ∈ G.A₁.segOpen G.i₁ := mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩
    have hy1 : G.y ∈ G.A₁.segOpen G.j₁ := mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩
    have hx2 : G.x ∈ G.A₂.segOpen G.i₂ := mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩
    have hy2 : G.y ∈ G.A₂.segOpen G.j₂ := mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩
    exact ⟨by by_contra h; exact Set.disjoint_left.mp (G.A₁.hdisj_seg G.i₁ G.j₁ h) hx1 (hxy ▸ hy1),
           by by_contra h; exact Set.disjoint_left.mp (G.A₂.hdisj_seg G.i₂ G.j₂ h) hx2 (hxy ▸ hy2)⟩
  · rintro ⟨h1, h2⟩
    have htr := G.A12_trans hne12 G.j₁ G.j₂ ⟨G.y,
      mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩,
      mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩⟩
    exact eq_of_mem_lines_cross2_ne htr ⟨G.t₁, h1 ▸ G.hx1⟩ ⟨G.s₁, G.hy1⟩ ⟨G.t₂, h2 ▸ G.hx2⟩ ⟨G.s₂, G.hy2⟩

lemma le_i1_j1 {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : G.i₁.1 ≤ G.j₁.1 := by
  have h := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1
    (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
  have : (G.i₁.1 : ℝ) < (G.j₁.1 : ℝ) + 1 := by linarith [G.ht10, G.hs11]
  have hnat : G.i₁.1 < G.j₁.1 + 1 := by exact_mod_cast this
  omega

lemma le_j2_i2 {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : G.j₂.1 ≤ G.i₂.1 := by
  have h := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21
    (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
  have : (G.j₂.1 : ℝ) < (G.i₂.1 : ℝ) + 1 := by linarith [G.hs20, G.ht21]
  have hnat : G.j₂.1 < G.i₂.1 + 1 := by exact_mod_cast this
  omega

lemma x_not_pts {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)) :
    G.x ≠ (D.arc e).pts j := fun h => by
  have := (G.hεpts e j).1; rw [← h, sub_self, norm_zero] at this; linarith [G.hε_pos]

lemma y_not_pts {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)) :
    G.y ≠ (D.arc e).pts j := fun h => by
  have := (G.hεpts e j).2; rw [← h, sub_self, norm_zero] at this; linarith [G.hε_pos]

lemma A1_pts_dist {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (j : Fin (G.A₁.k + 1)) :
    G.ε < ‖G.A₁.pts j - G.x‖ ∧ G.ε < ‖G.A₁.pts j - G.y‖ := by
  by_cases hb : G.A₁.isBend j
  · obtain ⟨j', _, heq⟩ := G.hσ1_bend j hb; rw [heq]; exact G.hεpts e₁ j'
  · dsimp only [PolyArc.isBend] at hb
    by_cases h0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext h0, G.A₁.hstart]; exact G.hεV G.u
    · rw [show j = ⟨G.A₁.k, by omega⟩ from Fin.ext (by dsimp; have := j.2; omega), G.A₁.hend]; exact G.hεV G.v₁

lemma A2_pts_dist {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (j : Fin (G.A₂.k + 1)) :
    G.ε < ‖G.A₂.pts j - G.x‖ ∧ G.ε < ‖G.A₂.pts j - G.y‖ := by
  by_cases hb : G.A₂.isBend j
  · obtain ⟨j', _, heq⟩ := G.hσ2_bend j hb; rw [heq]; exact G.hεpts e₂ j'
  · dsimp only [PolyArc.isBend] at hb
    by_cases h0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext h0, G.A₂.hstart]; exact G.hεV G.u
    · rw [show j = ⟨G.A₂.k, by omega⟩ from Fin.ext (by dsimp; have := j.2; omega), G.A₂.hend]; exact G.hεV G.v₂

lemma pref1_disj_A2 {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂)
    (s1 : Fin G.A₁.k) (s2 : Fin G.A₂.k) (hs1 : s1.1 ≤ G.i₁.1) :
    Disjoint (if s1.1 = G.i₁.1 then openSegment ℝ (G.A₁.segStart G.i₁) G.ax else G.A₁.segOpen s1)
             (G.A₂.segOpen s2) := by
  rw [Set.disjoint_left]; intro z hz1 hz2
  by_cases heq : s1.1 = G.i₁.1
  · rw [ite_eq_left heq] at hz1
    obtain ⟨u_, hu0, hu1, hzu⟩ := mem_openSegment_iff_param.mp hz1
    have hpos : 0 < G.t₁ - G.ε / G.d1x := sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)
    have hlt1 : u_ * (G.t₁ - G.ε / G.d1x) < 1 := by nlinarith [div_pos G.hε_pos G.d1x_pos, G.ht11]
    have hmin := G.hmin1 G.i₁ s2 z (u_ * (G.t₁ - G.ε / G.d1x)) (mul_pos hu0 hpos) hlt1
      (by rw [hzu, G.ax_eq]; push_cast; ring) hz2
    have : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
    nlinarith
  · rw [ite_eq_right heq] at hz1
    obtain ⟨u_, hu0, hu1, hzu⟩ := mem_openSegment_iff_param.mp hz1
    have hmin := G.hmin1 s1 s2 z u_ hu0 hu1 hzu hz2
    have hlt : (s1.1 : ℝ) + 1 ≤ (G.i₁.1 : ℝ) := by exact_mod_cast (show s1.1 + 1 ≤ G.i₁.1 by omega)
    linarith [G.ht10]

lemma pref2_disj_A1 {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂)
    (s2 : Fin G.A₂.k) (s1 : Fin G.A₁.k) (hs2 : s2.1 ≤ G.j₂.1) :
    Disjoint (if s2.1 = G.j₂.1 then openSegment ℝ (G.A₂.segStart G.j₂) G.ay else G.A₂.segOpen s2)
             (G.A₁.segOpen s1) := by
  rw [Set.disjoint_left]; intro z hz2 hz1
  by_cases heq : s2.1 = G.j₂.1
  · rw [ite_eq_left heq] at hz2
    obtain ⟨u_, hu0, hu1, hzu⟩ := mem_openSegment_iff_param.mp hz2
    have hpos : 0 < G.s₂ - G.ε / G.d2y := sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)
    have hlt1 : u_ * (G.s₂ - G.ε / G.d2y) < 1 := by nlinarith [div_pos G.hε_pos G.d2y_pos, G.hs21]
    have hmin := G.hmin2 s1 G.j₂ z (u_ * (G.s₂ - G.ε / G.d2y)) (mul_pos hu0 hpos) hlt1
      hz1 (by rw [hzu, G.ay_eq]; push_cast; ring)
    have : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
    nlinarith
  · rw [ite_eq_right heq] at hz2
    obtain ⟨u_, hu0, hu1, hzu⟩ := mem_openSegment_iff_param.mp hz2
    have hmin := G.hmin2 s1 s2 z u_ hu0 hu1 hz1 hzu
    have hlt : (s2.1 : ℝ) + 1 ≤ (G.j₂.1 : ℝ) := by exact_mod_cast (show s2.1 + 1 ≤ G.j₂.1 by omega)
    linarith [G.hs20]

lemma A1_not_A2_pts {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (r₁ : Fin (G.A₁.k + 1)) (r₂ : Fin (G.A₂.k + 1)) (hpos : 0 < r₁.1 ∨ 0 < r₂.1) :
    G.A₁.pts r₁ ≠ G.A₂.pts r₂ := by
  intro heq
  by_cases hb1 : G.A₁.isBend r₁
  · obtain ⟨j₁', hb1', h1⟩ := G.hσ1_bend r₁ hb1
    by_cases hb2 : G.A₂.isBend r₂
    · obtain ⟨j₂', hb2', h2⟩ := G.hσ2_bend r₂ hb2
      exact D.hbend_disj e₁ e₂ hne12 j₁' j₂' hb1' hb2' (h1.symm.trans (heq.trans h2))
    · dsimp only [PolyArc.isBend] at hb2
      have hV : G.A₂.pts r₂ ∈ V := by
        by_cases h0 : r₂.1 = 0
        · rw [show r₂ = ⟨0, by omega⟩ from Fin.ext h0, G.A₂.hstart]; exact G.u.2
        · rw [show r₂ = ⟨G.A₂.k, by omega⟩ from Fin.ext (by dsimp; have := r₂.2; omega), G.A₂.hend]; exact G.v₂.2
      exact D.hvert_not_bend e₁ j₁' hb1' (h1 ▸ heq ▸ hV)
  · by_cases hb2 : G.A₂.isBend r₂
    · obtain ⟨j₂', hb2', h2⟩ := G.hσ2_bend r₂ hb2
      dsimp only [PolyArc.isBend] at hb1
      have hV : G.A₁.pts r₁ ∈ V := by
        by_cases h0 : r₁.1 = 0
        · rw [show r₁ = ⟨0, by omega⟩ from Fin.ext h0, G.A₁.hstart]; exact G.u.2
        · rw [show r₁ = ⟨G.A₁.k, by omega⟩ from Fin.ext (by dsimp; have := r₁.2; omega), G.A₁.hend]; exact G.v₁.2
      exact D.hvert_not_bend e₂ j₂' hb2' (h2 ▸ heq.symm ▸ hV)
    · dsimp only [PolyArc.isBend] at hb1 hb2
      by_cases h10 : r₁.1 = 0 <;> by_cases h20 : r₂.1 = 0
      · omega
      · rw [show r₁ = ⟨0, by omega⟩ from Fin.ext h10, G.A₁.hstart,
          show r₂ = ⟨G.A₂.k, by omega⟩ from Fin.ext (by dsimp; have := r₂.2; omega), G.A₂.hend] at heq
        exact G.A₂.a_ne_b heq
      · rw [show r₁ = ⟨G.A₁.k, by omega⟩ from Fin.ext (by dsimp; have := r₁.2; omega), G.A₁.hend,
          show r₂ = ⟨0, by omega⟩ from Fin.ext h20, G.A₂.hstart] at heq
        exact G.A₁.a_ne_b heq.symm
      · rw [show r₁ = ⟨G.A₁.k, by omega⟩ from Fin.ext (by dsimp; have := r₁.2; omega), G.A₁.hend,
          show r₂ = ⟨G.A₂.k, by omega⟩ from Fin.ext (by dsimp; have := r₂.2; omega), G.A₂.hend] at heq
        exact G.hv12_ne (Subtype.ext heq)

lemma A1_pt_not_A2_seg {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (r₁ : Fin (G.A₁.k + 1)) (s₂ : Fin G.A₂.k) : G.A₁.pts r₁ ∉ G.A₂.segOpen s₂ := by
  intro hm; rw [G.hσ2_open s₂] at hm
  by_cases hb1 : G.A₁.isBend r₁
  · obtain ⟨j₁', hb1', h1⟩ := G.hσ1_bend r₁ hb1
    exact D.hbend_not_seg e₁ e₂ hne12 j₁' (G.σ₂ s₂) hb1' (h1 ▸ hm)
  · dsimp only [PolyArc.isBend] at hb1
    by_cases h0 : r₁.1 = 0
    · rw [show r₁ = ⟨0, by omega⟩ from Fin.ext h0, G.A₁.hstart] at hm; exact D.hvert_not_seg e₂ (G.σ₂ s₂) G.u hm
    · rw [show r₁ = ⟨G.A₁.k, by omega⟩ from Fin.ext (by dsimp; have := r₁.2; omega), G.A₁.hend] at hm; exact D.hvert_not_seg e₂ (G.σ₂ s₂) G.v₁ hm

lemma A2_pt_not_A1_seg {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (r₂ : Fin (G.A₂.k + 1)) (s₁ : Fin G.A₁.k) : G.A₂.pts r₂ ∉ G.A₁.segOpen s₁ := by
  intro hm; rw [G.hσ1_open s₁] at hm
  by_cases hb2 : G.A₂.isBend r₂
  · obtain ⟨j₂', hb2', h2⟩ := G.hσ2_bend r₂ hb2
    exact D.hbend_not_seg e₂ e₁ hne12.symm j₂' (G.σ₁ s₁) hb2' (h2 ▸ hm)
  · dsimp only [PolyArc.isBend] at hb2
    by_cases h0 : r₂.1 = 0
    · rw [show r₂ = ⟨0, by omega⟩ from Fin.ext h0, G.A₂.hstart] at hm; exact D.hvert_not_seg e₁ (G.σ₁ s₁) G.u hm
    · rw [show r₂ = ⟨G.A₂.k, by omega⟩ from Fin.ext (by dsimp; have := r₂.2; omega), G.A₂.hend] at hm; exact D.hvert_not_seg e₁ (G.σ₁ s₁) G.v₂ hm

/-- Generic helper: if `p ≠ w` satisfies `‖p - w‖ = ε`, both `p, w ∈ (D.arc e₀).segOpen s₀`,
and `w` avoids all arc vertices and all segments not containing `w` stay at distance `> ε` from `w`,
then `p` lies on NO other open segment of `D`. -/
lemma bypass_pt_not_other_seg {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) {w p : ℂ} {ε : ℝ} (hε : 0 < ε) (hnorm : ‖p - w‖ = ε)
    (hnot_pts : ∀ (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)), w ≠ (D.arc e).pts j)
    (hsegs : ∀ (e : CanonEdge H) (s : Fin (D.arc e).k), w ∉ (D.arc e).segClosed s → ∀ z ∈ (D.arc e).segClosed s, ε < ‖z - w‖)
    {e₀ : CanonEdge H} {s₀ : Fin (D.arc e₀).k}
    (hw0 : w ∈ (D.arc e₀).segOpen s₀) (hp0 : p ∈ (D.arc e₀).segOpen s₀)
    (e : CanonEdge H) (s : Fin (D.arc e).k) (hne : ∀ h : e = e₀, h ▸ s ≠ s₀) :
    p ∉ (D.arc e).segOpen s := by
  intro hm
  have hw_cl : w ∈ (D.arc e).segClosed s := by
    by_contra hnot; have := hsegs e s hnot p (openSegment_subset_segment ℝ _ _ hm); linarith
  have hw_open : w ∈ (D.arc e).segOpen s := D.seg_open_of_closed_not_pts hnot_pts hw_cl
  by_cases hee : e = e₀
  · subst hee
    exact Set.disjoint_left.mp ((D.arc e).hdisj_seg s s₀ (hne rfl)) hw_open hw0
  · have htr := D.hseg_transverse e₀ e (Ne.symm hee) s₀ s ⟨w, hw0, hw_open⟩
    obtain ⟨tp, _, _, htp⟩ := mem_openSegment_iff_param.mp hp0
    obtain ⟨tw, _, _, htw⟩ := mem_openSegment_iff_param.mp hw0
    obtain ⟨sp, _, _, hsp⟩ := mem_openSegment_iff_param.mp hm
    obtain ⟨sw, _, _, hsw⟩ := mem_openSegment_iff_param.mp hw_open
    have hpw := eq_of_mem_lines_cross2_ne htr ⟨tp, htp⟩ ⟨tw, htw⟩ ⟨sp, hsp⟩ ⟨sw, hsw⟩
    rw [hpw, sub_self, norm_zero] at hnorm; linarith

lemma ax_not_seg {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂)
    (e : CanonEdge H) (s : Fin (D.arc e).k) (hne : ∀ h : e = e₁, h ▸ s ≠ G.σ₁ G.i₁) :
    G.ax ∉ (D.arc e).segOpen s :=
  bypass_pt_not_other_seg D G.hε_pos
    (by dsimp [ax]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁x, mul_one])
    G.x_not_pts (fun e s => (G.hεsegs e s).1)
    (by rw [← G.hσ1_open]; exact mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩)
    (by rw [← G.hσ1_open]; exact mem_openSegment_iff_param.mpr ⟨G.t₁ - G.ε / G.d1x,
      sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l), by linarith [div_pos G.hε_pos G.d1x_pos, G.ht11], G.ax_eq⟩)
    e s hne

lemma bx_not_seg {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂)
    (e : CanonEdge H) (s : Fin (D.arc e).k) (hne : ∀ h : e = e₂, h ▸ s ≠ G.σ₂ G.i₂) :
    G.bx ∉ (D.arc e).segOpen s :=
  bypass_pt_not_other_seg D G.hε_pos
    (by dsimp [bx]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂x, mul_one])
    G.x_not_pts (fun e s => (G.hεsegs e s).1)
    (by rw [← G.hσ2_open]; exact mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩)
    (by rw [← G.hσ2_open]; exact mem_openSegment_iff_param.mpr ⟨G.t₂ + G.ε / G.d2x,
      by linarith [div_pos G.hε_pos G.d2x_pos, G.ht20], by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith, G.bx_eq⟩)
    e s hne

lemma ay_not_seg {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂)
    (e : CanonEdge H) (s : Fin (D.arc e).k) (hne : ∀ h : e = e₂, h ▸ s ≠ G.σ₂ G.j₂) :
    G.ay ∉ (D.arc e).segOpen s :=
  bypass_pt_not_other_seg D G.hε_pos
    (by dsimp [ay]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂y, mul_one])
    G.y_not_pts (fun e s => (G.hεsegs e s).2)
    (by rw [← G.hσ2_open]; exact mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
    (by rw [← G.hσ2_open]; exact mem_openSegment_iff_param.mpr ⟨G.s₂ - G.ε / G.d2y,
      sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l), by linarith [div_pos G.hε_pos G.d2y_pos, G.hs21], G.ay_eq⟩)
    e s hne

lemma by_not_seg {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂)
    (e : CanonEdge H) (s : Fin (D.arc e).k) (hne : ∀ h : e = e₁, h ▸ s ≠ G.σ₁ G.j₁) :
    G.by_ ∉ (D.arc e).segOpen s :=
  bypass_pt_not_other_seg D G.hε_pos
    (by dsimp [by_]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁y, mul_one])
    G.y_not_pts (fun e s => (G.hεsegs e s).2)
    (by rw [← G.hσ1_open]; exact mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩)
    (by rw [← G.hσ1_open]; exact mem_openSegment_iff_param.mpr ⟨G.s₁ + G.ε / G.d1y,
      by linarith [div_pos G.hε_pos G.d1y_pos, G.hs10], by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith, G.by_eq⟩)
    e s hne

noncomputable def spliceA1 {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂) :
    PolyArc (G.u : ℂ) (G.v₁ : ℂ) :=
  let hgy := bypass_chord_geometry (x := G.y) G.norm_v₁y G.norm_v₂y (G.cross_y hne12) G.hε_pos
  PolyArc.splice G.A₂ G.A₁ G.j₂ G.j₁ G.ay G.by_
    (G.s₂ - G.ε / G.d2y) (G.s₁ + G.ε / G.d1y)
    (sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)) (by linarith [div_pos G.hε_pos G.d2y_pos, G.hs21])
    (by linarith [div_pos G.hε_pos G.d1y_pos, G.hs10]) (by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith)
    G.ay_eq G.by_eq hgy.1
    (fun j _ h => by
      have := (G.A1_pts_dist j).2; rw [← h] at this; dsimp [ay] at this
      rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂y, mul_one] at this; linarith)
    (fun j _ h => by
      have := (G.A2_pts_dist j).2; rw [← h] at this; dsimp [by_] at this
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁y, mul_one] at this; linarith)
    (fun j2 j1 _ hj1 => (G.A1_not_A2_pts hne12 j1 j2 (Or.inl (by omega))).symm)
    (fun j2 s1 _ _ => G.A2_pt_not_A1_seg hne12 j2 s1)
    (fun j1 s2 _ _ => G.A1_pt_not_A2_seg hne12 j1 s2)
    (fun s1 _ hm => G.ay_not_seg e₁ (G.σ₁ s1) (fun h => (hne12 h).elim) (G.hσ1_open s1 ▸ hm))
    (fun s2 _ hm => G.by_not_seg e₂ (G.σ₂ s2) (fun h => (hne12.symm h).elim) (G.hσ2_open s2 ▸ hm))
    ⟨fun j2 _ hm => by linarith [(G.A2_pts_dist j2).2, hgy.2.2.2.2.2.1 _ (openSegment_subset_segment ℝ _ _ hm)],
     fun j1 _ hm => by linarith [(G.A1_pts_dist j1).2, hgy.2.2.2.2.2.1 _ (openSegment_subset_segment ℝ _ _ hm)]⟩
    ⟨fun s2 hs2 => Set.disjoint_left.mpr fun z hz1 hz2 => by
      have hy_not : G.y ∉ (D.arc e₂).segClosed (G.σ₂ s2) := fun hcl =>
        Set.disjoint_left.mp (G.A₂.hdisj_seg s2 G.j₂ (fun h => by have := congr_arg Fin.val h; omega))
          (by change G.y ∈ G.A₂.segOpen s2; rw [G.hσ2_open]; exact D.seg_open_of_closed_not_pts G.y_not_pts hcl)
          (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
      have hz2' : z ∈ (D.arc e₂).segOpen (G.σ₂ s2) := G.hσ2_open s2 ▸ hz2
      have hgt := (G.hεsegs e₂ (G.σ₂ s2)).2 hy_not z (openSegment_subset_segment ℝ _ _ hz2')
      linarith [hgy.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz1)],
     Set.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hcr' : cross2 (G.by_ - G.ay) (G.ay - G.A₂.segStart G.j₂) ≠ 0 := by
        have hdir : G.ay - G.A₂.segStart G.j₂ = ((G.s₂ * G.d2y - G.ε : ℝ) : ℂ) * G.v₂y := by
          rw [G.ay_eq]; dsimp [v₂y, unitDir, d2y]
          have hdne : (‖G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2y_pos.ne'
          push_cast; field_simp; ring
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d2y]; linarith [G.hεs2l]) (neg_ne_zero.mpr hgy.2.2.2.2.2.2.2.2.1)
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨0, by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨1, by push_cast; ring⟩
      rw [hzeq] at hz1; exact left_notMem_openSegment_of_ne hgy.1 hz1⟩
    ⟨fun s1 hs1 => Set.disjoint_left.mpr fun z hz1 hz2 => by
      have hy_not : G.y ∉ (D.arc e₁).segClosed (G.σ₁ s1) := fun hcl =>
        Set.disjoint_left.mp (G.A₁.hdisj_seg s1 G.j₁ (fun h => by have := congr_arg Fin.val h; omega))
          (by change G.y ∈ G.A₁.segOpen s1; rw [G.hσ1_open]; exact D.seg_open_of_closed_not_pts G.y_not_pts hcl)
          (mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩)
      have hz2' : z ∈ (D.arc e₁).segOpen (G.σ₁ s1) := G.hσ1_open s1 ▸ hz2
      have hgt := (G.hεsegs e₁ (G.σ₁ s1)).2 hy_not z (openSegment_subset_segment ℝ _ _ hz2')
      linarith [hgy.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz1)],
     Set.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hcr' : cross2 (G.by_ - G.ay) (G.A₁.segEnd G.j₁ - G.by_) ≠ 0 := by
        have hdir : G.A₁.segEnd G.j₁ - G.by_ = (((1 - G.s₁) * G.d1y - G.ε : ℝ) : ℂ) * G.v₁y := by
          rw [G.by_eq]; dsimp [v₁y, unitDir, d1y]
          have hdne : (‖G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1y_pos.ne'
          push_cast; field_simp; ring
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d1y]; linarith [G.hεs1r]) (neg_ne_zero.mpr hgy.2.2.2.2.2.2.2.1)
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨1, show G.by_ = G.ay + ((1 : ℝ) : ℂ) * (G.by_ - G.ay) by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨0, show G.by_ = G.by_ + ((0 : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.by_) by push_cast; ring⟩
      rw [hzeq] at hz1; exact right_notMem_openSegment_of_ne hgy.1 hz1⟩
    (fun s2 s1 hs2 _ => (G.pref2_disj_A1 s2 s1 hs2).mono_right (by
      split_ifs with heq
      · have hs1_eq : s1 = G.j₁ := Fin.ext heq; subst hs1_eq; intro z hz
        obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz
        refine mem_openSegment_iff_param.mpr ⟨(G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)),
          by nlinarith [div_pos G.hε_pos G.d1y_pos, G.hs10, (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r],
          by nlinarith [div_pos G.hε_pos G.d1y_pos, G.hs10, (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r], ?_⟩
        rw [G.by_eq]; push_cast; ring
      · exact le_rfl))

noncomputable def spliceA2 {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂) :
    PolyArc (G.u : ℂ) (G.v₂ : ℂ) :=
  let hgx := bypass_chord_geometry (x := G.x) G.norm_v₁x G.norm_v₂x (G.cross_x hne12) G.hε_pos
  PolyArc.splice G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx
    (G.t₁ - G.ε / G.d1x) (G.t₂ + G.ε / G.d2x)
    (sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)) (by linarith [div_pos G.hε_pos G.d1x_pos, G.ht11])
    (by linarith [div_pos G.hε_pos G.d2x_pos, G.ht20]) (by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith)
    G.ax_eq G.bx_eq hgx.2.1
    (fun j _ h => by
      have := (G.A2_pts_dist j).1; rw [← h] at this; dsimp [ax] at this
      rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁x, mul_one] at this; linarith)
    (fun j _ h => by
      have := (G.A1_pts_dist j).1; rw [← h] at this; dsimp [bx] at this
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂x, mul_one] at this; linarith)
    (fun j1 j2 _ hj2 => G.A1_not_A2_pts hne12 j1 j2 (Or.inr (by omega)))
    (fun j1 s2 _ _ => G.A1_pt_not_A2_seg hne12 j1 s2)
    (fun j2 s1 _ _ => G.A2_pt_not_A1_seg hne12 j2 s1)
    (fun s2 _ hm => G.ax_not_seg e₂ (G.σ₂ s2) (fun h => (hne12.symm h).elim) (G.hσ2_open s2 ▸ hm))
    (fun s1 _ hm => G.bx_not_seg e₁ (G.σ₁ s1) (fun h => (hne12 h).elim) (G.hσ1_open s1 ▸ hm))
    ⟨fun j1 _ hm => by linarith [(G.A1_pts_dist j1).1, hgx.2.2.2.2.2.2.1 _ (openSegment_subset_segment ℝ _ _ hm)],
     fun j2 _ hm => by linarith [(G.A2_pts_dist j2).1, hgx.2.2.2.2.2.2.1 _ (openSegment_subset_segment ℝ _ _ hm)]⟩
    ⟨fun s1 hs1 => Set.disjoint_left.mpr fun z hz1 hz2 => by
      have hx_not : G.x ∉ (D.arc e₁).segClosed (G.σ₁ s1) := fun hcl =>
        Set.disjoint_left.mp (G.A₁.hdisj_seg s1 G.i₁ (fun h => by have := congr_arg Fin.val h; omega))
          (by change G.x ∈ G.A₁.segOpen s1; rw [G.hσ1_open]; exact D.seg_open_of_closed_not_pts G.x_not_pts hcl)
          (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩)
      have hz2' : z ∈ (D.arc e₁).segOpen (G.σ₁ s1) := G.hσ1_open s1 ▸ hz2
      have hgt := (G.hεsegs e₁ (G.σ₁ s1)).1 hx_not z (openSegment_subset_segment ℝ _ _ hz2')
      linarith [hgx.2.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz1)],
     Set.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hcr' : cross2 (G.bx - G.ax) (G.ax - G.A₁.segStart G.i₁) ≠ 0 := by
        have hdir : G.ax - G.A₁.segStart G.i₁ = ((G.t₁ * G.d1x - G.ε : ℝ) : ℂ) * G.v₁x := by
          rw [G.ax_eq]; dsimp [v₁x, unitDir, d1x]
          have hdne : (‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1x_pos.ne'
          push_cast; field_simp; ring
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d1x]; linarith [G.hεt1l]) (neg_ne_zero.mpr hgx.2.2.2.2.2.2.2.2.2.1)
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨0, by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨1, by push_cast; ring⟩
      rw [hzeq] at hz1; exact left_notMem_openSegment_of_ne hgx.2.1 hz1⟩
    ⟨fun s2 hs2 => Set.disjoint_left.mpr fun z hz1 hz2 => by
      have hx_not : G.x ∉ (D.arc e₂).segClosed (G.σ₂ s2) := fun hcl =>
        Set.disjoint_left.mp (G.A₂.hdisj_seg s2 G.i₂ (fun h => by have := congr_arg Fin.val h; omega))
          (by change G.x ∈ G.A₂.segOpen s2; rw [G.hσ2_open]; exact D.seg_open_of_closed_not_pts G.x_not_pts hcl)
          (mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩)
      have hz2' : z ∈ (D.arc e₂).segOpen (G.σ₂ s2) := G.hσ2_open s2 ▸ hz2
      have hgt := (G.hεsegs e₂ (G.σ₂ s2)).1 hx_not z (openSegment_subset_segment ℝ _ _ hz2')
      linarith [hgx.2.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz1)],
     Set.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hcr' : cross2 (G.bx - G.ax) (G.A₂.segEnd G.i₂ - G.bx) ≠ 0 := by
        have hdir : G.A₂.segEnd G.i₂ - G.bx = (((1 - G.t₂) * G.d2x - G.ε : ℝ) : ℂ) * G.v₂x := by
          rw [G.bx_eq]; dsimp [v₂x, unitDir, d2x]
          have hdne : (‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2x_pos.ne'
          push_cast; field_simp; ring
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d2x]; linarith [G.hεt2r]) (neg_ne_zero.mpr hgx.2.2.2.2.2.2.2.2.2.2)
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨1, show G.bx = G.ax + ((1 : ℝ) : ℂ) * (G.bx - G.ax) by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨0, show G.bx = G.bx + ((0 : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.bx) by push_cast; ring⟩
      rw [hzeq] at hz1; exact right_notMem_openSegment_of_ne hgx.2.1 hz1⟩
    (fun s1 s2 hs1 _ => (G.pref1_disj_A2 s1 s2 hs1).mono_right (by
      split_ifs with heq
      · have hs2_eq : s2 = G.i₂ := Fin.ext heq; subst hs2_eq; intro z hz
        obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz
        refine mem_openSegment_iff_param.mpr ⟨(G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)),
          by nlinarith [div_pos G.hε_pos G.d2x_pos, G.ht20, (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r],
          by nlinarith [div_pos G.hε_pos G.d2x_pos, G.ht20, (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r], ?_⟩
        rw [G.bx_eq]; push_cast; ring
      · exact le_rfl))

lemma spliceA1_seg_cases {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (s : Fin (G.spliceA1 hne12).k) :
    (∃ hs : s.1 < G.j₂.1, (G.spliceA1 hne12).segOpen s = G.A₂.segOpen ⟨s.1, by have := G.j₂.2; omega⟩ ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA1 hne12).segEnd s - (G.spliceA1 hne12).segStart s =
        (c : ℂ) * (G.A₂.segEnd ⟨s.1, by have := G.j₂.2; omega⟩ - G.A₂.segStart ⟨s.1, by have := G.j₂.2; omega⟩)) ∨
    (s.1 = G.j₂.1 ∧ (G.spliceA1 hne12).segOpen s = openSegment ℝ (G.A₂.segStart G.j₂) G.ay ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA1 hne12).segEnd s - (G.spliceA1 hne12).segStart s =
        (c : ℂ) * (G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂)) ∨
    (s.1 = G.j₂.1 + 1 ∧ (G.spliceA1 hne12).segOpen s = openSegment ℝ G.ay G.by_ ∧
      (G.spliceA1 hne12).segEnd s - (G.spliceA1 hne12).segStart s = G.by_ - G.ay) ∨
    (s.1 = G.j₂.1 + 2 ∧ (G.spliceA1 hne12).segOpen s = openSegment ℝ G.by_ (G.A₁.segEnd G.j₁) ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA1 hne12).segEnd s - (G.spliceA1 hne12).segStart s =
        (c : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁)) ∨
    (G.j₂.1 + 2 < s.1 ∧ ∃ (sQ : Fin G.A₁.k), G.j₁.1 < sQ.1 ∧ sQ.1 = G.j₁.1 + (s.1 - (G.j₂.1 + 2)) ∧
      (G.spliceA1 hne12).segOpen s = G.A₁.segOpen sQ ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA1 hne12).segEnd s - (G.spliceA1 hne12).segStart s =
        (c : ℂ) * (G.A₁.segEnd sQ - G.A₁.segStart sQ)) :=
  PolyArc.splicePts_seg_cases G.A₂ G.A₁ G.j₂ G.j₁ G.ay G.by_
    (sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l))
    (by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith) G.ay_eq G.by_eq s

lemma spliceA2_seg_cases {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (s : Fin (G.spliceA2 hne12).k) :
    (∃ hs : s.1 < G.i₁.1, (G.spliceA2 hne12).segOpen s = G.A₁.segOpen ⟨s.1, by have := G.i₁.2; omega⟩ ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA2 hne12).segEnd s - (G.spliceA2 hne12).segStart s =
        (c : ℂ) * (G.A₁.segEnd ⟨s.1, by have := G.i₁.2; omega⟩ - G.A₁.segStart ⟨s.1, by have := G.i₁.2; omega⟩)) ∨
    (s.1 = G.i₁.1 ∧ (G.spliceA2 hne12).segOpen s = openSegment ℝ (G.A₁.segStart G.i₁) G.ax ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA2 hne12).segEnd s - (G.spliceA2 hne12).segStart s =
        (c : ℂ) * (G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁)) ∨
    (s.1 = G.i₁.1 + 1 ∧ (G.spliceA2 hne12).segOpen s = openSegment ℝ G.ax G.bx ∧
      (G.spliceA2 hne12).segEnd s - (G.spliceA2 hne12).segStart s = G.bx - G.ax) ∨
    (s.1 = G.i₁.1 + 2 ∧ (G.spliceA2 hne12).segOpen s = openSegment ℝ G.bx (G.A₂.segEnd G.i₂) ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA2 hne12).segEnd s - (G.spliceA2 hne12).segStart s =
        (c : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂)) ∨
    (G.i₁.1 + 2 < s.1 ∧ ∃ (sQ : Fin G.A₂.k), G.i₂.1 < sQ.1 ∧ sQ.1 = G.i₂.1 + (s.1 - (G.i₁.1 + 2)) ∧
      (G.spliceA2 hne12).segOpen s = G.A₂.segOpen sQ ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA2 hne12).segEnd s - (G.spliceA2 hne12).segStart s =
        (c : ℂ) * (G.A₂.segEnd sQ - G.A₂.segStart sQ)) :=
  PolyArc.splicePts_seg_cases G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx
    (sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l))
    (by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith) G.ax_eq G.bx_eq s

lemma sub_ay {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    openSegment ℝ (G.A₂.segStart G.j₂) G.ay ⊆ G.A₂.segOpen G.j₂ := fun _ hz => by
  obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz
  refine mem_openSegment_iff_param.mpr ⟨r * (G.s₂ - G.ε / G.d2y),
    mul_pos hr0 (sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)),
    by nlinarith [div_pos G.hε_pos G.d2y_pos, G.hs21], ?_⟩
  rw [G.ay_eq]; push_cast; ring

lemma sub_by {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    openSegment ℝ G.by_ (G.A₁.segEnd G.j₁) ⊆ G.A₁.segOpen G.j₁ := fun _ hz => by
  obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz
  refine mem_openSegment_iff_param.mpr ⟨(G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)),
    by nlinarith [div_pos G.hε_pos G.d1y_pos, G.hs10, (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r],
    by nlinarith [div_pos G.hε_pos G.d1y_pos, G.hs10, (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r], ?_⟩
  rw [G.by_eq]; push_cast; ring

lemma sub_ax {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    openSegment ℝ (G.A₁.segStart G.i₁) G.ax ⊆ G.A₁.segOpen G.i₁ := fun _ hz => by
  obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz
  refine mem_openSegment_iff_param.mpr ⟨r * (G.t₁ - G.ε / G.d1x),
    mul_pos hr0 (sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)),
    by nlinarith [div_pos G.hε_pos G.d1x_pos, G.ht11], ?_⟩
  rw [G.ax_eq]; push_cast; ring

lemma sub_bx {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    openSegment ℝ G.bx (G.A₂.segEnd G.i₂) ⊆ G.A₂.segOpen G.i₂ := fun _ hz => by
  obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz
  refine mem_openSegment_iff_param.mpr ⟨(G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)),
    by nlinarith [div_pos G.hε_pos G.d2x_pos, G.ht20, (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r],
    by nlinarith [div_pos G.hε_pos G.d2x_pos, G.ht20, (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r], ?_⟩
  rw [G.bx_eq]; push_cast; ring

lemma four_bends_disj {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂) :
    G.ay ≠ G.ax ∧ G.ay ≠ G.bx ∧ G.by_ ≠ G.ax ∧ G.by_ ≠ G.bx := by
  by_cases hxy : G.x = G.y
  · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
    have hv1eq : G.v₁y = G.v₁x := by dsimp [v₁y, v₁x]; rw [h1]
    have hv2eq : G.v₂y = G.v₂x := by dsimp [v₂y, v₂x]; rw [h2]
    have hcr := G.cross_x hne12
    have hneq_v : G.v₁x ≠ G.v₂x := fun h => hcr (by rw [h, cross2_self])
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; dsimp [ay, ax] at h; rw [← hxy, hv2eq] at h
      exact hneq_v (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr G.hε_pos.ne') (by linear_combination -h)).symm
    · intro h; dsimp [ay, bx] at h; rw [← hxy, hv2eq] at h
      have h2v : ((2 * G.ε : ℝ) : ℂ) * G.v₂x = 0 := by push_cast; linear_combination -h
      have := (mul_eq_zero.mp h2v).resolve_left (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) G.hε_pos.ne'))
      have hn := G.norm_v₂x; rw [this, norm_zero] at hn; linarith
    · intro h; dsimp [by_, ax] at h; rw [← hxy, hv1eq] at h
      have h2v : ((2 * G.ε : ℝ) : ℂ) * G.v₁x = 0 := by push_cast; linear_combination h
      have := (mul_eq_zero.mp h2v).resolve_left (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) G.hε_pos.ne'))
      have hn := G.norm_v₁x; rw [this, norm_zero] at hn; linarith
    · intro h; dsimp [by_, bx] at h; rw [← hxy, hv1eq] at h
      exact hneq_v (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr G.hε_pos.ne') (by linear_combination h))
  · have hsep := G.hεxy hxy
    have htri : ∀ p q : ℂ, ‖p - G.y‖ ≤ G.ε → ‖q - G.x‖ ≤ G.ε → p ≠ q := fun p q hp hq heq => by
      have : ‖G.x - G.y‖ ≤ ‖p - G.y‖ + ‖q - G.x‖ := by
        rw [show G.x - G.y = (p - G.y) - (q - G.x) by rw [heq]; ring]; exact norm_sub_le _ _
      linarith [G.hε_pos]
    have hna : ‖G.ay - G.y‖ ≤ G.ε := by dsimp [ay]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂y, mul_one]
    have hnb : ‖G.by_ - G.y‖ ≤ G.ε := by dsimp [by_]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁y, mul_one]
    have hnc : ‖G.ax - G.x‖ ≤ G.ε := by dsimp [ax]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁x, mul_one]
    have hnd : ‖G.bx - G.x‖ ≤ G.ε := by dsimp [bx]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂x, mul_one]
    exact ⟨htri _ _ hna hnc, htri _ _ hna hnd, htri _ _ hnb hnc, htri _ _ hnb hnd⟩

lemma trans_chordy {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (e₃ : CanonEdge H) (s₃ : Fin (D.arc e₃).k)
    (hne : ((D.arc e₃).segOpen s₃ ∩ openSegment ℝ G.ay G.by_).Nonempty) :
    G.y ∈ (D.arc e₃).segOpen s₃ ∧
    cross2 ((D.arc e₃).segEnd s₃ - (D.arc e₃).segStart s₃) (G.by_ - G.ay) ≠ 0 := by
  have hgy := bypass_chord_geometry (x := G.y) G.norm_v₁y G.norm_v₂y (G.cross_y hne12) G.hε_pos
  obtain ⟨z, hz3, hzc⟩ := hne
  have hy_cl : G.y ∈ (D.arc e₃).segClosed s₃ := by
    by_contra hnot
    linarith [(G.hεsegs e₃ s₃).2 hnot z (openSegment_subset_segment ℝ _ _ hz3),
      hgy.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hzc)]
  have hy_open : G.y ∈ (D.arc e₃).segOpen s₃ := D.seg_open_of_closed_not_pts G.y_not_pts hy_cl
  refine ⟨hy_open, fun hcr0 => ?_⟩
  obtain ⟨tz, _, _, htz⟩ := mem_openSegment_iff_param.mp hz3
  obtain ⟨ty, _, _, hty⟩ := mem_openSegment_iff_param.mp hy_open
  have hzy : z - G.y = ((tz - ty : ℝ) : ℂ) * ((D.arc e₃).segEnd s₃ - (D.arc e₃).segStart s₃) := by
    rw [htz, hty]; push_cast; ring
  have h0 : cross2 (z - G.y) (G.by_ - G.ay) = 0 := by rw [hzy, cross2_smul_left, hcr0, mul_zero]
  dsimp only [by_, ay] at h0
  rw [hgy.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hzc)] at h0
  exact mul_ne_zero (pow_ne_zero 2 G.hε_pos.ne') (G.cross_y hne12) h0

lemma trans_chordx {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (e₃ : CanonEdge H) (s₃ : Fin (D.arc e₃).k)
    (hne : ((D.arc e₃).segOpen s₃ ∩ openSegment ℝ G.ax G.bx).Nonempty) :
    G.x ∈ (D.arc e₃).segOpen s₃ ∧
    cross2 ((D.arc e₃).segEnd s₃ - (D.arc e₃).segStart s₃) (G.bx - G.ax) ≠ 0 := by
  have hgx := bypass_chord_geometry (x := G.x) G.norm_v₁x G.norm_v₂x (G.cross_x hne12) G.hε_pos
  obtain ⟨z, hz3, hzc⟩ := hne
  have hx_cl : G.x ∈ (D.arc e₃).segClosed s₃ := by
    by_contra hnot
    linarith [(G.hεsegs e₃ s₃).1 hnot z (openSegment_subset_segment ℝ _ _ hz3),
      hgx.2.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hzc)]
  have hx_open : G.x ∈ (D.arc e₃).segOpen s₃ := D.seg_open_of_closed_not_pts G.x_not_pts hx_cl
  refine ⟨hx_open, fun hcr0 => ?_⟩
  obtain ⟨tz, _, _, htz⟩ := mem_openSegment_iff_param.mp hz3
  obtain ⟨tx, _, _, htx⟩ := mem_openSegment_iff_param.mp hx_open
  have hzx : z - G.x = ((tz - tx : ℝ) : ℂ) * ((D.arc e₃).segEnd s₃ - (D.arc e₃).segStart s₃) := by
    rw [htz, htx]; push_cast; ring
  have h0 : cross2 (z - G.x) (G.bx - G.ax) = 0 := by rw [hzx, cross2_smul_left, hcr0, mul_zero]
  dsimp only [bx, ax] at h0
  rw [hgx.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hzc)] at h0
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 G.hε_pos.ne') (G.cross_x hne12)) h0

lemma chordy_disj_A2' {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (s : Fin (G.spliceA2 hne12).k) :
    Disjoint (openSegment ℝ G.ay G.by_) ((G.spliceA2 hne12).segOpen s) := by
  have hgx := bypass_chord_geometry (x := G.x) G.norm_v₁x G.norm_v₂x (G.cross_x hne12) G.hε_pos
  have hgy := bypass_chord_geometry (x := G.y) G.norm_v₁y G.norm_v₂y (G.cross_y hne12) G.hε_pos
  have hseg := G.spliceA2_seg_cases hne12 s
  have hle1 := G.le_i1_j1; have hle2 := G.le_j2_i2
  rw [Set.disjoint_left]; intro z hz1 hz2
  have hzy : ‖z - G.y‖ ≤ G.ε := hgy.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz1)
  rcases hseg with ⟨hlt, hopen, _⟩ | ⟨heq, hopen, _⟩ | ⟨heq, hopen, _⟩ | ⟨heq, hopen, _⟩ | ⟨_, s2, hs2, _, hopen, _⟩
  · rw [hopen] at hz2
    have hy_not : G.y ∉ (D.arc e₁).segClosed (G.σ₁ ⟨s.1, by have := G.i₁.2; omega⟩) := fun hcl =>
      Set.disjoint_left.mp (G.A₁.hdisj_seg ⟨s.1, by have := G.i₁.2; omega⟩ G.j₁
        (fun h => by have := congr_arg Fin.val h; dsimp at this; omega))
        (by change G.y ∈ G.A₁.segOpen _; rw [G.hσ1_open]; exact D.seg_open_of_closed_not_pts G.y_not_pts hcl)
        (mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩)
    have hz2' : z ∈ (D.arc e₁).segOpen (G.σ₁ ⟨s.1, by have := G.i₁.2; omega⟩) := G.hσ1_open _ ▸ hz2
    linarith [(G.hεsegs e₁ (G.σ₁ ⟨s.1, by have := G.i₁.2; omega⟩)).2 hy_not z
      (openSegment_subset_segment ℝ _ _ hz2')]
  · rw [hopen] at hz2
    by_cases hxy : G.x = G.y
    · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
      have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [ay, v₂y, v₂x]; rw [← hxy, h2]
      have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [by_, v₁y, v₁x]; rw [← hxy, h1]
      rw [hay', hby'] at hz1
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hdir : G.ax - G.A₁.segStart G.i₁ = ((G.t₁ * G.d1x - G.ε : ℝ) : ℂ) * G.v₁x := by
        rw [G.ax_eq]; dsimp [v₁x, unitDir, d1x]
        have hdne : (‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1x_pos.ne'
        push_cast; field_simp; ring
      have hcr' : cross2 ((G.x + (G.ε : ℂ) * G.v₁x) - (G.x - (G.ε : ℂ) * G.v₂x)) (G.ax - G.A₁.segStart G.i₁) ≠ 0 := by
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d1x]; linarith [G.hεt1l]) (neg_ne_zero.mpr hgx.2.2.2.2.2.2.2.1)
      have hline_b : G.x + (G.ε : ℂ) * G.v₁x =
          G.A₁.segStart G.i₁ + (((G.t₁ * G.d1x + G.ε) / (G.t₁ * G.d1x - G.ε) : ℝ) : ℂ) * (G.ax - G.A₁.segStart G.i₁) := by
        have h2' : G.x + (G.ε : ℂ) * G.v₁x - G.A₁.segStart G.i₁ = ((G.t₁ * G.d1x + G.ε : ℝ) : ℂ) * G.v₁x := by
          rw [G.hx1]; dsimp [v₁x, unitDir, d1x]
          have hdne : (‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1x_pos.ne'
          push_cast; field_simp; ring
        have hne_den : ((G.t₁ * G.d1x - G.ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [d1x]; linarith [G.hεt1l])
        rw [hdir, Complex.ofReal_div]
        have hmul : ((G.t₁ * G.d1x + G.ε : ℝ) : ℂ) / ((G.t₁ * G.d1x - G.ε : ℝ) : ℂ) * (((G.t₁ * G.d1x - G.ε : ℝ) : ℂ) * G.v₁x) =
            ((G.t₁ * G.d1x + G.ε : ℝ) : ℂ) * G.v₁x := by field_simp
        rw [hmul, ← h2']; ring
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨1, by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨_, hline_b⟩
      rw [hzeq] at hz1; exact right_notMem_openSegment_of_ne hgx.1 hz1
    · by_cases hij : G.i₁ = G.j₁
      · have hmin := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
        have h1' : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [hij]
        have hne_t : G.t₁ ≠ G.s₁ := fun ht => hxy (by rw [G.hx1, G.hy1, hij, ht])
        have htlt : G.t₁ < G.s₁ := lt_of_le_of_ne (by linarith) hne_t
        obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz2
        have hzy_eq : (G.A₁.segStart G.i₁ + (r : ℂ) * (G.ax - G.A₁.segStart G.i₁)) - G.y =
            ((r * (G.t₁ - G.ε / G.d1x) - G.s₁ : ℝ) : ℂ) * (G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁) := by
          rw [G.ax_eq, G.hy1, ← hij]; push_cast; ring
        have hpos1 : 0 < G.t₁ - G.ε / G.d1x := sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)
        have hpos2 : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
        have hnorm_zy : ‖(G.A₁.segStart G.i₁ + (r : ℂ) * (G.ax - G.A₁.segStart G.i₁)) - G.y‖ =
            (G.s₁ - r * (G.t₁ - G.ε / G.d1x)) * G.d1x := by
          rw [hzy_eq, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by nlinarith)]; dsimp [d1x]; ring
        have hxy_norm : ‖G.x - G.y‖ = (G.s₁ - G.t₁) * G.d1x := by
          have : G.x - G.y = ((G.t₁ - G.s₁ : ℝ) : ℂ) * (G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁) := by
            rw [G.hx1, G.hy1, ← hij]; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith)]; dsimp [d1x]; ring
        have hinner : G.s₁ - G.t₁ + G.ε / G.d1x < G.s₁ - r * (G.t₁ - G.ε / G.d1x) := by nlinarith
        have hsc := mul_lt_mul_of_pos_right hinner G.d1x_pos
        have hmul : (G.ε / G.d1x) * G.d1x = G.ε := div_mul_cancel₀ _ G.d1x_pos.ne'
        have hpos_xy : 0 < (G.s₁ - G.t₁) * G.d1x := mul_pos (by linarith) G.d1x_pos
        linarith [show (G.s₁ - G.t₁ + G.ε / G.d1x) * G.d1x = (G.s₁ - G.t₁) * G.d1x + G.ε by linear_combination hmul]
      · have hy_not : G.y ∉ (D.arc e₁).segClosed (G.σ₁ G.i₁) := fun hcl =>
          Set.disjoint_left.mp (G.A₁.hdisj_seg G.i₁ G.j₁ hij)
            (by change G.y ∈ G.A₁.segOpen G.i₁; rw [G.hσ1_open]; exact D.seg_open_of_closed_not_pts G.y_not_pts hcl)
            (mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩)
        have hz2' : z ∈ (D.arc e₁).segOpen (G.σ₁ G.i₁) := G.hσ1_open _ ▸ G.sub_ax hz2
        linarith [(G.hεsegs e₁ (G.σ₁ G.i₁)).2 hy_not z (openSegment_subset_segment ℝ _ _ hz2')]
  · rw [hopen] at hz2
    by_cases hxy : G.x = G.y
    · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
      have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [ay, v₂y, v₂x]; rw [← hxy, h2]
      have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [by_, v₁y, v₁x]; rw [← hxy, h1]
      rw [hay', hby'] at hz1
      exact Set.disjoint_left.mp hgx.2.2.1 (openSegment_subset_segment ℝ _ _ hz1) (openSegment_subset_segment ℝ _ _ hz2)
    · have hzx : ‖z - G.x‖ ≤ G.ε := hgx.2.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz2)
      have htri : ‖G.x - G.y‖ ≤ ‖z - G.y‖ + ‖z - G.x‖ := by
        rw [show G.x - G.y = (z - G.y) - (z - G.x) by ring]; exact norm_sub_le _ _
      linarith [G.hεxy hxy, G.hε_pos]
  · rw [hopen] at hz2
    by_cases hxy : G.x = G.y
    · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
      have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [ay, v₂y, v₂x]; rw [← hxy, h2]
      have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [by_, v₁y, v₁x]; rw [← hxy, h1]
      rw [hay', hby'] at hz1
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hdir : G.A₂.segEnd G.i₂ - G.bx = (((1 - G.t₂) * G.d2x - G.ε : ℝ) : ℂ) * G.v₂x := by
        rw [G.bx_eq]; dsimp [v₂x, unitDir, d2x]
        have hdne : (‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2x_pos.ne'
        push_cast; field_simp; ring
      have hcr' : cross2 ((G.x + (G.ε : ℂ) * G.v₁x) - (G.x - (G.ε : ℂ) * G.v₂x)) (G.A₂.segEnd G.i₂ - G.bx) ≠ 0 := by
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d2x]; linarith [G.hεt2r]) (neg_ne_zero.mpr hgx.2.2.2.2.2.2.2.2.1)
      have hline_a : G.x - (G.ε : ℂ) * G.v₂x =
          G.bx + (((-2 * G.ε) / ((1 - G.t₂) * G.d2x - G.ε) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.bx) := by
        have hne_den : (((1 - G.t₂) * G.d2x - G.ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [d2x]; linarith [G.hεt2r])
        rw [hdir, Complex.ofReal_div]
        have hmul : ((-2 * G.ε : ℝ) : ℂ) / (((1 - G.t₂) * G.d2x - G.ε : ℝ) : ℂ) * ((((1 - G.t₂) * G.d2x - G.ε : ℝ) : ℂ) * G.v₂x) =
            ((-2 * G.ε : ℝ) : ℂ) * G.v₂x := by field_simp
        rw [hmul]; dsimp [bx]; push_cast; ring
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨0, by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨_, hline_a⟩
      rw [hzeq] at hz1; exact left_notMem_openSegment_of_ne hgx.1 hz1
    · by_cases hij : G.j₂ = G.i₂
      · have hmin := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
        have h1' : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [hij]
        have hne_t : G.s₂ ≠ G.t₂ := fun ht => hxy (by rw [G.hx2, G.hy2, hij, ht])
        have hslt : G.s₂ < G.t₂ := lt_of_le_of_ne (by linarith) hne_t
        obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz2
        have hzy_eq : (G.bx + (r : ℂ) * (G.A₂.segEnd G.i₂ - G.bx)) - G.y =
            (((G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)) - G.s₂ : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) := by
          rw [G.bx_eq, G.hy2, hij]; push_cast; ring
        have hlt1 : G.t₂ + G.ε / G.d2x < 1 := by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith
        have hpos2 : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
        have hnorm_zy : ‖(G.bx + (r : ℂ) * (G.A₂.segEnd G.i₂ - G.bx)) - G.y‖ =
            ((G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)) - G.s₂) * G.d2x := by
          rw [hzy_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]; rfl
        have hxy_norm : ‖G.x - G.y‖ = (G.t₂ - G.s₂) * G.d2x := by
          have : G.x - G.y = ((G.t₂ - G.s₂ : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) := by
            rw [G.hx2, G.hy2, hij]; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; rfl
        have hinner : G.t₂ - G.s₂ + G.ε / G.d2x < (G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)) - G.s₂ := by nlinarith
        have hsc := mul_lt_mul_of_pos_right hinner G.d2x_pos
        have hmul : (G.ε / G.d2x) * G.d2x = G.ε := div_mul_cancel₀ _ G.d2x_pos.ne'
        have hpos_xy : 0 < (G.t₂ - G.s₂) * G.d2x := mul_pos (by linarith) G.d2x_pos
        linarith [show (G.t₂ - G.s₂ + G.ε / G.d2x) * G.d2x = (G.t₂ - G.s₂) * G.d2x + G.ε by linear_combination hmul]
      · have hy_not : G.y ∉ (D.arc e₂).segClosed (G.σ₂ G.i₂) := fun hcl =>
          Set.disjoint_left.mp (G.A₂.hdisj_seg G.i₂ G.j₂ (Ne.symm hij))
            (by change G.y ∈ G.A₂.segOpen G.i₂; rw [G.hσ2_open]; exact D.seg_open_of_closed_not_pts G.y_not_pts hcl)
            (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
        have hz2' : z ∈ (D.arc e₂).segOpen (G.σ₂ G.i₂) := G.hσ2_open _ ▸ G.sub_bx hz2
        linarith [(G.hεsegs e₂ (G.σ₂ G.i₂)).2 hy_not z (openSegment_subset_segment ℝ _ _ hz2')]
  · rw [hopen] at hz2
    have hy_not : G.y ∉ (D.arc e₂).segClosed (G.σ₂ s2) := fun hcl =>
      Set.disjoint_left.mp (G.A₂.hdisj_seg s2 G.j₂ (fun h => by have := congr_arg Fin.val h; omega))
        (by change G.y ∈ G.A₂.segOpen s2; rw [G.hσ2_open]; exact D.seg_open_of_closed_not_pts G.y_not_pts hcl)
        (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
    have hz2' : z ∈ (D.arc e₂).segOpen (G.σ₂ s2) := G.hσ2_open _ ▸ hz2
    linarith [(G.hεsegs e₂ (G.σ₂ s2)).2 hy_not z (openSegment_subset_segment ℝ _ _ hz2')]

lemma chordx_disj_A1' {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (s : Fin (G.spliceA1 hne12).k) :
    Disjoint (openSegment ℝ G.ax G.bx) ((G.spliceA1 hne12).segOpen s) := by
  have hgx := bypass_chord_geometry (x := G.x) G.norm_v₁x G.norm_v₂x (G.cross_x hne12) G.hε_pos
  have hgy := bypass_chord_geometry (x := G.y) G.norm_v₁y G.norm_v₂y (G.cross_y hne12) G.hε_pos
  have hseg := G.spliceA1_seg_cases hne12 s
  have hle1 := G.le_i1_j1; have hle2 := G.le_j2_i2
  rw [Set.disjoint_left]; intro z hz1 hz2
  have hzx : ‖z - G.x‖ ≤ G.ε := hgx.2.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz1)
  rcases hseg with ⟨hlt, hopen, _⟩ | ⟨heq, hopen, _⟩ | ⟨heq, hopen, _⟩ | ⟨heq, hopen, _⟩ | ⟨_, s1, hs1, _, hopen, _⟩
  · rw [hopen] at hz2
    have hx_not : G.x ∉ (D.arc e₂).segClosed (G.σ₂ ⟨s.1, by have := G.j₂.2; omega⟩) := fun hcl =>
      Set.disjoint_left.mp (G.A₂.hdisj_seg ⟨s.1, by have := G.j₂.2; omega⟩ G.i₂
        (fun h => by have := congr_arg Fin.val h; dsimp at this; omega))
        (by change G.x ∈ G.A₂.segOpen _; rw [G.hσ2_open]; exact D.seg_open_of_closed_not_pts G.x_not_pts hcl)
        (mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩)
    have hz2' : z ∈ (D.arc e₂).segOpen (G.σ₂ ⟨s.1, by have := G.j₂.2; omega⟩) := G.hσ2_open _ ▸ hz2
    linarith [(G.hεsegs e₂ (G.σ₂ ⟨s.1, by have := G.j₂.2; omega⟩)).1 hx_not z
      (openSegment_subset_segment ℝ _ _ hz2')]
  · rw [hopen] at hz2
    by_cases hxy : G.x = G.y
    · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
      have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [ay, v₂y, v₂x]; rw [← hxy, h2]
      rw [← h2, hay'] at hz2
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hdir : (G.x - (G.ε : ℂ) * G.v₂x) - G.A₂.segStart G.i₂ = ((G.t₂ * G.d2x - G.ε : ℝ) : ℂ) * G.v₂x := by
        rw [G.hx2]; dsimp [v₂x, unitDir, d2x]
        have hdne : (‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2x_pos.ne'
        push_cast; field_simp; ring
      have hcr' : cross2 (G.bx - G.ax) ((G.x - (G.ε : ℂ) * G.v₂x) - G.A₂.segStart G.i₂) ≠ 0 := by
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d2x]; linarith [G.hεt2l]) (neg_ne_zero.mpr hgx.2.2.2.2.2.2.2.2.2.2)
      have hline_b : G.bx = G.A₂.segStart G.i₂ + (((G.t₂ * G.d2x + G.ε) / (G.t₂ * G.d2x - G.ε) : ℝ) : ℂ) *
          ((G.x - (G.ε : ℂ) * G.v₂x) - G.A₂.segStart G.i₂) := by
        have h2' : G.bx - G.A₂.segStart G.i₂ = ((G.t₂ * G.d2x + G.ε : ℝ) : ℂ) * G.v₂x := by
          rw [G.bx_eq]; dsimp [v₂x, unitDir, d2x]
          have hdne : (‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2x_pos.ne'
          push_cast; field_simp; ring
        have hne_den : ((G.t₂ * G.d2x - G.ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [d2x]; linarith [G.hεt2l])
        rw [hdir, Complex.ofReal_div]
        have hmul : ((G.t₂ * G.d2x + G.ε : ℝ) : ℂ) / ((G.t₂ * G.d2x - G.ε : ℝ) : ℂ) * (((G.t₂ * G.d2x - G.ε : ℝ) : ℂ) * G.v₂x) =
            ((G.t₂ * G.d2x + G.ε : ℝ) : ℂ) * G.v₂x := by field_simp
        rw [hmul, ← h2']; ring
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨1, by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨_, hline_b⟩
      rw [hzeq] at hz1; exact right_notMem_openSegment_of_ne hgx.2.1 hz1
    · by_cases hij : G.j₂ = G.i₂
      · have hmin := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
        have h1' : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [hij]
        have hne_t : G.s₂ ≠ G.t₂ := fun ht => hxy (by rw [G.hx2, G.hy2, hij, ht])
        have hslt : G.s₂ < G.t₂ := lt_of_le_of_ne (by linarith) hne_t
        obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz2
        have hzx_eq : (G.A₂.segStart G.j₂ + (r : ℂ) * (G.ay - G.A₂.segStart G.j₂)) - G.x =
            ((r * (G.s₂ - G.ε / G.d2y) - G.t₂ : ℝ) : ℂ) * (G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂) := by
          rw [G.ay_eq, G.hx2, ← hij]; push_cast; ring
        have hpos1 : 0 < G.s₂ - G.ε / G.d2y := sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)
        have hpos2 : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
        have hnorm_zx : ‖(G.A₂.segStart G.j₂ + (r : ℂ) * (G.ay - G.A₂.segStart G.j₂)) - G.x‖ =
            (G.t₂ - r * (G.s₂ - G.ε / G.d2y)) * G.d2y := by
          rw [hzx_eq, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by nlinarith)]; dsimp [d2y]; ring
        have hxy_norm : ‖G.x - G.y‖ = (G.t₂ - G.s₂) * G.d2y := by
          have : G.x - G.y = ((G.t₂ - G.s₂ : ℝ) : ℂ) * (G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂) := by
            rw [G.hx2, G.hy2, ← hij]; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; rfl
        have hinner : G.t₂ - G.s₂ + G.ε / G.d2y < G.t₂ - r * (G.s₂ - G.ε / G.d2y) := by nlinarith
        have hsc := mul_lt_mul_of_pos_right hinner G.d2y_pos
        have hmul : (G.ε / G.d2y) * G.d2y = G.ε := div_mul_cancel₀ _ G.d2y_pos.ne'
        have hpos_xy : 0 < (G.t₂ - G.s₂) * G.d2y := mul_pos (by linarith) G.d2y_pos
        linarith [show (G.t₂ - G.s₂ + G.ε / G.d2y) * G.d2y = (G.t₂ - G.s₂) * G.d2y + G.ε by linear_combination hmul]
      · have hx_not : G.x ∉ (D.arc e₂).segClosed (G.σ₂ G.j₂) := fun hcl =>
          Set.disjoint_left.mp (G.A₂.hdisj_seg G.j₂ G.i₂ hij)
            (by change G.x ∈ G.A₂.segOpen G.j₂; rw [G.hσ2_open]; exact D.seg_open_of_closed_not_pts G.x_not_pts hcl)
            (mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩)
        have hz2' : z ∈ (D.arc e₂).segOpen (G.σ₂ G.j₂) := G.hσ2_open _ ▸ G.sub_ay hz2
        linarith [(G.hεsegs e₂ (G.σ₂ G.j₂)).1 hx_not z (openSegment_subset_segment ℝ _ _ hz2')]
  · rw [hopen] at hz2
    by_cases hxy : G.x = G.y
    · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
      have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [ay, v₂y, v₂x]; rw [← hxy, h2]
      have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [by_, v₁y, v₁x]; rw [← hxy, h1]
      rw [hay', hby'] at hz2
      exact Set.disjoint_left.mp hgx.2.2.1 (openSegment_subset_segment ℝ _ _ hz2) (openSegment_subset_segment ℝ _ _ hz1)
    · have hzy : ‖z - G.y‖ ≤ G.ε := hgy.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz2)
      have htri : ‖G.x - G.y‖ ≤ ‖z - G.y‖ + ‖z - G.x‖ := by
        rw [show G.x - G.y = (z - G.y) - (z - G.x) by ring]; exact norm_sub_le _ _
      linarith [G.hεxy hxy, G.hε_pos]
  · rw [hopen] at hz2
    by_cases hxy : G.x = G.y
    · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
      have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [by_, v₁y, v₁x]; rw [← hxy, h1]
      rw [← h1, hby'] at hz2
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hdir : G.A₁.segEnd G.i₁ - (G.x + (G.ε : ℂ) * G.v₁x) = (((1 - G.t₁) * G.d1x - G.ε : ℝ) : ℂ) * G.v₁x := by
        rw [G.hx1]; dsimp [v₁x, unitDir, d1x]
        have hdne : (‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1x_pos.ne'
        push_cast; field_simp; ring
      have hcr' : cross2 (G.bx - G.ax) (G.A₁.segEnd G.i₁ - (G.x + (G.ε : ℂ) * G.v₁x)) ≠ 0 := by
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d1x]; linarith [G.hεt1r]) (neg_ne_zero.mpr hgx.2.2.2.2.2.2.2.2.2.1)
      have hline_a : G.ax = (G.x + (G.ε : ℂ) * G.v₁x) +
          (((-2 * G.ε) / ((1 - G.t₁) * G.d1x - G.ε) : ℝ) : ℂ) * (G.A₁.segEnd G.i₁ - (G.x + (G.ε : ℂ) * G.v₁x)) := by
        have hne_den : (((1 - G.t₁) * G.d1x - G.ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [d1x]; linarith [G.hεt1r])
        rw [hdir, Complex.ofReal_div]
        have hmul : ((-2 * G.ε : ℝ) : ℂ) / (((1 - G.t₁) * G.d1x - G.ε : ℝ) : ℂ) * ((((1 - G.t₁) * G.d1x - G.ε : ℝ) : ℂ) * G.v₁x) =
            ((-2 * G.ε : ℝ) : ℂ) * G.v₁x := by field_simp
        rw [hmul]; dsimp [ax]; push_cast; ring
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨0, by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨_, hline_a⟩
      rw [hzeq] at hz1; exact left_notMem_openSegment_of_ne hgx.2.1 hz1
    · by_cases hij : G.i₁ = G.j₁
      · have hmin := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
        have h1' : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [hij]
        have hne_t : G.t₁ ≠ G.s₁ := fun ht => hxy (by rw [G.hx1, G.hy1, hij, ht])
        have htlt : G.t₁ < G.s₁ := lt_of_le_of_ne (by linarith) hne_t
        obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz2
        have hzx_eq : (G.by_ + (r : ℂ) * (G.A₁.segEnd G.j₁ - G.by_)) - G.x =
            (((G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)) - G.t₁ : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) := by
          rw [G.by_eq, G.hx1, hij]; push_cast; ring
        have hlt1 : G.s₁ + G.ε / G.d1y < 1 := by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith
        have hpos2 : 0 < G.ε / G.d1y := div_pos G.hε_pos G.d1y_pos
        have hnorm_zx : ‖(G.by_ + (r : ℂ) * (G.A₁.segEnd G.j₁ - G.by_)) - G.x‖ =
            ((G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)) - G.t₁) * G.d1y := by
          rw [hzx_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]; rfl
        have hxy_norm : ‖G.x - G.y‖ = (G.s₁ - G.t₁) * G.d1y := by
          have : G.x - G.y = ((G.t₁ - G.s₁ : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) := by
            rw [G.hx1, G.hy1, hij]; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith)]; dsimp [d1y]; ring
        have hinner : G.s₁ - G.t₁ + G.ε / G.d1y < (G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)) - G.t₁ := by nlinarith
        have hsc := mul_lt_mul_of_pos_right hinner G.d1y_pos
        have hmul : (G.ε / G.d1y) * G.d1y = G.ε := div_mul_cancel₀ _ G.d1y_pos.ne'
        have hpos_xy : 0 < (G.s₁ - G.t₁) * G.d1y := mul_pos (by linarith) G.d1y_pos
        linarith [show (G.s₁ - G.t₁ + G.ε / G.d1y) * G.d1y = (G.s₁ - G.t₁) * G.d1y + G.ε by linear_combination hmul]
      · have hx_not : G.x ∉ (D.arc e₁).segClosed (G.σ₁ G.j₁) := fun hcl =>
          Set.disjoint_left.mp (G.A₁.hdisj_seg G.j₁ G.i₁ (Ne.symm hij))
            (by change G.x ∈ G.A₁.segOpen G.j₁; rw [G.hσ1_open]; exact D.seg_open_of_closed_not_pts G.x_not_pts hcl)
            (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩)
        have hz2' : z ∈ (D.arc e₁).segOpen (G.σ₁ G.j₁) := G.hσ1_open _ ▸ G.sub_by hz2
        linarith [(G.hεsegs e₁ (G.σ₁ G.j₁)).1 hx_not z (openSegment_subset_segment ℝ _ _ hz2')]
  · rw [hopen] at hz2
    have hx_not : G.x ∉ (D.arc e₁).segClosed (G.σ₁ s1) := fun hcl =>
      Set.disjoint_left.mp (G.A₁.hdisj_seg s1 G.i₁ (fun h => by have := congr_arg Fin.val h; omega))
        (by change G.x ∈ G.A₁.segOpen s1; rw [G.hσ1_open]; exact D.seg_open_of_closed_not_pts G.x_not_pts hcl)
        (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩)
    have hz2' : z ∈ (D.arc e₁).segOpen (G.σ₁ s1) := G.hσ1_open _ ▸ hz2
    linarith [(G.hεsegs e₁ (G.σ₁ s1)).1 hx_not z (openSegment_subset_segment ℝ _ _ hz2')]

lemma mutual_cross_suffix {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (s₁' : Fin (G.spliceA1 hne12).k) (s₂' : Fin (G.spliceA2 hne12).k)
    (hne_int : ((G.spliceA1 hne12).segOpen s₁' ∩ (G.spliceA2 hne12).segOpen s₂').Nonempty) :
    G.j₂.1 + 2 ≤ s₁'.1 ∧ G.i₁.1 + 2 ≤ s₂'.1 ∧
    ∃ (r₁ : Fin G.A₁.k) (r₂ : Fin G.A₂.k),
      r₁.1 = G.j₁.1 + (s₁'.1 - (G.j₂.1 + 2)) ∧
      r₂.1 = G.i₂.1 + (s₂'.1 - (G.i₁.1 + 2)) ∧
      (G.A₁.segOpen r₁ ∩ G.A₂.segOpen r₂).Nonempty ∧ (r₁, r₂) ≠ (G.i₁, G.i₂) ∧
      cross2 ((G.spliceA1 hne12).segEnd s₁' - (G.spliceA1 hne12).segStart s₁')
             ((G.spliceA2 hne12).segEnd s₂' - (G.spliceA2 hne12).segStart s₂') ≠ 0 := by
  have hseg1 := G.spliceA1_seg_cases hne12 s₁'
  have hseg2 := G.spliceA2_seg_cases hne12 s₂'
  obtain ⟨z, hz1, hz2⟩ := hne_int
  have hle1 := G.le_i1_j1; have hle2 := G.le_j2_i2
  have hnot_c1 : s₁'.1 ≠ G.j₂.1 + 1 := fun h => by
    rcases hseg1 with ⟨h', _, _⟩ | ⟨h', _, _⟩ | ⟨_, hopen, _⟩ | ⟨h', _, _⟩ | ⟨h', _, _⟩
    · omega
    · omega
    · exact Set.disjoint_left.mp (G.chordy_disj_A2' hne12 s₂') (hopen ▸ hz1) hz2
    · omega
    · omega
  have hnot_c2 : s₂'.1 ≠ G.i₁.1 + 1 := fun h => by
    rcases hseg2 with ⟨h', _, _⟩ | ⟨h', _, _⟩ | ⟨_, hopen, _⟩ | ⟨h', _, _⟩ | ⟨h', _, _⟩
    · omega
    · omega
    · exact Set.disjoint_left.mp (G.chordx_disj_A1' hne12 s₁') (hopen ▸ hz2) hz1
    · omega
    · omega
  have hge1 : G.j₂.1 + 2 ≤ s₁'.1 := by
    by_contra hlt; push Not at hlt
    have hle : s₁'.1 ≤ G.j₂.1 := by omega
    have h1_in : z ∈ (if s₁'.1 = G.j₂.1 then openSegment ℝ (G.A₂.segStart G.j₂) G.ay else G.A₂.segOpen ⟨s₁'.1, by have := G.j₂.2; omega⟩) := by
      rcases hseg1 with ⟨hl, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
      · rw [ite_eq_right (by omega)]; exact hopen ▸ hz1
      · rw [ite_eq_left he]; exact hopen ▸ hz1
      · omega
      · omega
      · omega
    have h1_full : z ∈ G.A₂.segOpen ⟨s₁'.1, by have := G.j₂.2; omega⟩ := by
      split_ifs at h1_in with h1e
      · rw [show (⟨s₁'.1, by have := G.j₂.2; omega⟩ : Fin G.A₂.k) = G.j₂ from Fin.ext h1e]; exact G.sub_ay h1_in
      · exact h1_in
    rcases hseg2 with ⟨hl, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, _, _⟩ | ⟨he, hopen, _⟩ | ⟨_, s2, hs2, _, hopen, _⟩
    · exact Set.disjoint_left.mp (G.pref2_disj_A1 ⟨s₁'.1, by have := G.j₂.2; omega⟩ ⟨s₂'.1, by have := G.i₁.2; omega⟩ hle) h1_in (hopen ▸ hz2)
    · exact Set.disjoint_left.mp (G.pref2_disj_A1 ⟨s₁'.1, by have := G.j₂.2; omega⟩ G.i₁ hle) h1_in (G.sub_ax (hopen ▸ hz2))
    · exact hnot_c2 he
    · by_cases hsame : s₁'.1 = G.i₂.1
      · have heq_j2 : G.j₂ = G.i₂ := Fin.ext (by omega)
        rw [ite_eq_left (by omega : s₁'.1 = G.j₂.1)] at h1_in
        obtain ⟨r1, hr10, hr11, hz1'⟩ := mem_openSegment_iff_param.mp h1_in
        obtain ⟨r2, hr20, hr21, hz2'⟩ := mem_openSegment_iff_param.mp (hopen ▸ hz2)
        have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂)
          (show z = G.A₂.segStart G.i₂ + ((r1 * (G.s₂ - G.ε / G.d2y) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
            rw [hz1', G.ay_eq, ← heq_j2]; push_cast; ring)
          (show z = G.A₂.segStart G.i₂ + (((G.t₂ + G.ε / G.d2x) + r2 * (1 - (G.t₂ + G.ε / G.d2x)) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
            rw [hz2', G.bx_eq]; push_cast; ring)
        have hst : G.s₂ ≤ G.t₂ := by
          have hm := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
          have : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [heq_j2]
          linarith
        have : 0 < G.s₂ - G.ε / G.d2y := sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)
        have : G.t₂ + G.ε / G.d2x < 1 := by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith
        have : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
        have : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
        nlinarith
      · exact Set.disjoint_left.mp (G.A₂.hdisj_seg ⟨s₁'.1, by have := G.j₂.2; omega⟩ G.i₂ (fun h => hsame (congr_arg Fin.val h))) h1_full (G.sub_bx (hopen ▸ hz2))
    · exact Set.disjoint_left.mp (G.A₂.hdisj_seg ⟨s₁'.1, by have := G.j₂.2; omega⟩ s2 (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)) h1_full (show z ∈ G.A₂.segOpen s2 from hopen ▸ hz2)
  have hge2 : G.i₁.1 + 2 ≤ s₂'.1 := by
    by_contra hlt; push Not at hlt
    have hle : s₂'.1 ≤ G.i₁.1 := by omega
    have h2_in : z ∈ (if s₂'.1 = G.i₁.1 then openSegment ℝ (G.A₁.segStart G.i₁) G.ax else G.A₁.segOpen ⟨s₂'.1, by have := G.i₁.2; omega⟩) := by
      rcases hseg2 with ⟨hl, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
      · rw [ite_eq_right (by omega)]; exact hopen ▸ hz2
      · rw [ite_eq_left he]; exact hopen ▸ hz2
      · omega
      · omega
      · omega
    have h2_full : z ∈ G.A₁.segOpen ⟨s₂'.1, by have := G.i₁.2; omega⟩ := by
      split_ifs at h2_in with h2e
      · rw [show (⟨s₂'.1, by have := G.i₁.2; omega⟩ : Fin G.A₁.k) = G.i₁ from Fin.ext h2e]; exact G.sub_ax h2_in
      · exact h2_in
    rcases hseg1 with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, hopen, _⟩ | ⟨_, s1, hs1, _, hopen, _⟩
    · omega
    · omega
    · omega
    · by_cases hsame : s₂'.1 = G.j₁.1
      · have heq_i1 : G.i₁ = G.j₁ := Fin.ext (by omega)
        rw [ite_eq_left (by omega : s₂'.1 = G.i₁.1)] at h2_in
        obtain ⟨r1, hr10, hr11, hz1'⟩ := mem_openSegment_iff_param.mp (hopen ▸ hz1)
        obtain ⟨r2, hr20, hr21, hz2'⟩ := mem_openSegment_iff_param.mp h2_in
        have hp_eq := PolyArc.segOpen_param_uniq (G.A₁.seg_ne G.j₁)
          (show z = G.A₁.segStart G.j₁ + (((G.s₁ + G.ε / G.d1y) + r1 * (1 - (G.s₁ + G.ε / G.d1y)) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
            rw [hz1', G.by_eq]; push_cast; ring)
          (show z = G.A₁.segStart G.j₁ + ((r2 * (G.t₁ - G.ε / G.d1x) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
            rw [hz2', G.ax_eq, heq_i1]; push_cast; ring)
        have hts : G.t₁ ≤ G.s₁ := by
          have hm := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
          have : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [heq_i1]
          linarith
        have : 0 < G.t₁ - G.ε / G.d1x := sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)
        have : G.s₁ + G.ε / G.d1y < 1 := by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith
        have : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
        have : 0 < G.ε / G.d1y := div_pos G.hε_pos G.d1y_pos
        nlinarith
      · exact Set.disjoint_left.mp (G.A₁.hdisj_seg ⟨s₂'.1, by have := G.i₁.2; omega⟩ G.j₁ (fun h => hsame (congr_arg Fin.val h))) h2_full (G.sub_by (hopen ▸ hz1))
    · exact Set.disjoint_left.mp (G.A₁.hdisj_seg ⟨s₂'.1, by have := G.i₁.2; omega⟩ s1 (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)) h2_full (show z ∈ G.A₁.segOpen s1 from hopen ▸ hz1)
  refine ⟨hge1, hge2, ?_⟩
  rcases hseg1 with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨h41, hopen1, c1, hc1, hdir1⟩ | ⟨h51, r₁, hr1, hr1eq, hopen1, c1, hc1, hdir1⟩
  · omega
  · omega
  · omega
  · rcases hseg2 with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨h42, hopen2, c2, hc2, hdir2⟩ | ⟨h52, r₂, hr2, hr2eq, hopen2, c2, hc2, hdir2⟩
    · omega
    · omega
    · omega
    · have hne12' : (G.A₁.segOpen G.j₁ ∩ G.A₂.segOpen G.i₂).Nonempty := ⟨z, G.sub_by (hopen1 ▸ hz1), G.sub_bx (hopen2 ▸ hz2)⟩
      have hne_p0 : (G.j₁, G.i₂) ≠ (G.i₁, G.i₂) := fun h => by
        have h1 : G.j₁ = G.i₁ := congr_arg Prod.fst h
        have htr := G.A12_trans hne12 G.i₁ G.i₂ ⟨z, h1 ▸ G.sub_by (hopen1 ▸ hz1), G.sub_bx (hopen2 ▸ hz2)⟩
        obtain ⟨tz1, _, _, htz1⟩ := mem_openSegment_iff_param.mp (h1 ▸ G.sub_by (hopen1 ▸ hz1))
        obtain ⟨tz2, _, _, htz2⟩ := mem_openSegment_iff_param.mp (G.sub_bx (hopen2 ▸ hz2))
        have hzeq := eq_of_mem_lines_cross2_ne htr ⟨tz1, htz1⟩ ⟨G.t₁, G.hx1⟩ ⟨tz2, htz2⟩ ⟨G.t₂, G.hx2⟩
        obtain ⟨r, hr0, hr1, hzr⟩ := mem_openSegment_iff_param.mp (hopen2 ▸ hz2)
        have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂)
          (show z = G.A₂.segStart G.i₂ + (G.t₂ : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by rw [hzeq]; exact G.hx2)
          (show z = G.A₂.segStart G.i₂ + (((G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
            rw [hzr, G.bx_eq]; push_cast; ring)
        have : G.t₂ + G.ε / G.d2x < 1 := by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith
        have : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
        nlinarith
      refine ⟨G.j₁, G.i₂, by omega, by omega, hne12', hne_p0, ?_⟩
      rw [hdir1, hdir2, cross2_smul_left, cross2_smul_right]
      exact mul_ne_zero hc1.ne' (mul_ne_zero hc2.ne' (G.A12_trans hne12 G.j₁ G.i₂ hne12'))
    · have hne12' : (G.A₁.segOpen G.j₁ ∩ G.A₂.segOpen r₂).Nonempty := ⟨z, G.sub_by (hopen1 ▸ hz1), hopen2 ▸ hz2⟩
      refine ⟨G.j₁, r₂, by omega, hr2eq, hne12', fun h => by have := congr_arg Fin.val (Prod.mk.inj h).2; omega, ?_⟩
      rw [hdir1, hdir2, cross2_smul_left, cross2_smul_right]
      exact mul_ne_zero hc1.ne' (mul_ne_zero hc2.ne' (G.A12_trans hne12 G.j₁ r₂ hne12'))
  · rcases hseg2 with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨h42, hopen2, c2, hc2, hdir2⟩ | ⟨h52, r₂, hr2, hr2eq, hopen2, c2, hc2, hdir2⟩
    · omega
    · omega
    · omega
    · have hne12' : (G.A₁.segOpen r₁ ∩ G.A₂.segOpen G.i₂).Nonempty := ⟨z, hopen1 ▸ hz1, G.sub_bx (hopen2 ▸ hz2)⟩
      refine ⟨r₁, G.i₂, hr1eq, by omega, hne12', fun h => by have := congr_arg Fin.val (Prod.mk.inj h).1; omega, ?_⟩
      rw [hdir1, hdir2, cross2_smul_left, cross2_smul_right]
      exact mul_ne_zero hc1.ne' (mul_ne_zero hc2.ne' (G.A12_trans hne12 r₁ G.i₂ hne12'))
    · have hne12' : (G.A₁.segOpen r₁ ∩ G.A₂.segOpen r₂).Nonempty := ⟨z, hopen1 ▸ hz1, hopen2 ▸ hz2⟩
      refine ⟨r₁, r₂, hr1eq, hr2eq, hne12', fun h => by have := congr_arg Fin.val (Prod.mk.inj h).1; omega, ?_⟩
      rw [hdir1, hdir2, cross2_smul_left, cross2_smul_right]
      exact mul_ne_zero hc1.ne' (mul_ne_zero hc2.ne' (G.A12_trans hne12 r₁ r₂ hne12'))

lemma third_edge_seg_le {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (e₃ : CanonEdge H) (h31 : e₃ ≠ e₁) (h32 : e₃ ≠ e₂) (s₃ : Fin (D.arc e₃).k) :
    ((Finset.univ : Finset (Fin (G.spliceA1 hne12).k)).filter fun s =>
      ((D.arc e₃).segOpen s₃ ∩ (G.spliceA1 hne12).segOpen s).Nonempty).card +
    ((Finset.univ : Finset (Fin (G.spliceA2 hne12).k)).filter fun s =>
      ((D.arc e₃).segOpen s₃ ∩ (G.spliceA2 hne12).segOpen s).Nonempty).card ≤
    ((Finset.univ : Finset (Fin G.A₁.k)).filter fun s =>
      ((D.arc e₃).segOpen s₃ ∩ G.A₁.segOpen s).Nonempty).card +
    ((Finset.univ : Finset (Fin G.A₂.k)).filter fun s =>
      ((D.arc e₃).segOpen s₃ ∩ G.A₂.segOpen s).Nonempty).card := by
  let A₁' := G.spliceA1 hne12
  let A₂' := G.spliceA2 hne12
  let S1' := (Finset.univ : Finset (Fin A₁'.k)).filter fun s => ((D.arc e₃).segOpen s₃ ∩ A₁'.segOpen s).Nonempty
  let S2' := (Finset.univ : Finset (Fin A₂'.k)).filter fun s => ((D.arc e₃).segOpen s₃ ∩ A₂'.segOpen s).Nonempty
  let S1 := (Finset.univ : Finset (Fin G.A₁.k)).filter fun s => ((D.arc e₃).segOpen s₃ ∩ G.A₁.segOpen s).Nonempty
  let S2 := (Finset.univ : Finset (Fin G.A₂.k)).filter fun s => ((D.arc e₃).segOpen s₃ ∩ G.A₂.segOpen s).Nonempty
  change S1'.card + S2'.card ≤ S1.card + S2.card
  rw [← Finset.card_disjSum, ← Finset.card_disjSum]
  have hle1 := G.le_i1_j1; have hle2 := G.le_j2_i2
  have hseg1 : ∀ s : Fin A₁'.k, _ := fun s => G.spliceA1_seg_cases hne12 s
  have hseg2 : ∀ s : Fin A₂'.k, _ := fun s => G.spliceA2_seg_cases hne12 s
  let fMap : Fin A₁'.k ⊕ Fin A₂'.k → Fin G.A₁.k ⊕ Fin G.A₂.k := fun x_ =>
    match x_ with
    | Sum.inl s =>
      if h1 : s.1 ≤ G.j₂.1 then Sum.inr ⟨s.1, by have := G.j₂.2; omega⟩
      else if s.1 = G.j₂.1 + 1 then Sum.inl G.j₁
      else Sum.inl ⟨G.j₁.1 + (s.1 - (G.j₂.1 + 2)), by have := s.2; change s.1 < G.j₂.1 + 2 + (G.A₁.k - G.j₁.1) at this; omega⟩
    | Sum.inr s =>
      if h1 : s.1 ≤ G.i₁.1 then Sum.inl ⟨s.1, by have := G.i₁.2; omega⟩
      else if s.1 = G.i₁.1 + 1 then Sum.inr G.i₂
      else Sum.inr ⟨G.i₂.1 + (s.1 - (G.i₁.1 + 2)), by have := s.2; change s.1 < G.i₁.1 + 2 + (G.A₂.k - G.i₂.1) at this; omega⟩
  have huniq_A1 : ∀ (r : Fin G.A₁.k) (z₁ z₂ : ℂ),
      z₁ ∈ (D.arc e₃).segOpen s₃ → z₁ ∈ G.A₁.segOpen r →
      z₂ ∈ (D.arc e₃).segOpen s₃ → z₂ ∈ G.A₁.segOpen r → z₁ = z₂ := by
    intro r z₁ z₂ h1a h1b h2a h2b
    have htr := D.hseg_transverse e₃ e₁ h31 s₃ (G.σ₁ r) ⟨z₁, h1a, G.hσ1_open r ▸ h1b⟩
    obtain ⟨t1, _, _, ht1⟩ := mem_openSegment_iff_param.mp h1a
    obtain ⟨t2, _, _, ht2⟩ := mem_openSegment_iff_param.mp h2a
    obtain ⟨u1, _, _, hu1⟩ := mem_openSegment_iff_param.mp (G.hσ1_open r ▸ h1b)
    obtain ⟨u2, _, _, hu2⟩ := mem_openSegment_iff_param.mp (G.hσ1_open r ▸ h2b)
    exact eq_of_mem_lines_cross2_ne htr ⟨t1, ht1⟩ ⟨t2, ht2⟩ ⟨u1, hu1⟩ ⟨u2, hu2⟩
  have huniq_A2 : ∀ (r : Fin G.A₂.k) (z₁ z₂ : ℂ),
      z₁ ∈ (D.arc e₃).segOpen s₃ → z₁ ∈ G.A₂.segOpen r →
      z₂ ∈ (D.arc e₃).segOpen s₃ → z₂ ∈ G.A₂.segOpen r → z₁ = z₂ := by
    intro r z₁ z₂ h1a h1b h2a h2b
    have htr := D.hseg_transverse e₃ e₂ h32 s₃ (G.σ₂ r) ⟨z₁, h1a, G.hσ2_open r ▸ h1b⟩
    obtain ⟨t1, _, _, ht1⟩ := mem_openSegment_iff_param.mp h1a
    obtain ⟨t2, _, _, ht2⟩ := mem_openSegment_iff_param.mp h2a
    obtain ⟨u1, _, _, hu1⟩ := mem_openSegment_iff_param.mp (G.hσ2_open r ▸ h1b)
    obtain ⟨u2, _, _, hu2⟩ := mem_openSegment_iff_param.mp (G.hσ2_open r ▸ h2b)
    exact eq_of_mem_lines_cross2_ne htr ⟨t1, ht1⟩ ⟨t2, ht2⟩ ⟨u1, hu1⟩ ⟨u2, hu2⟩
  have hdisj_ax_by : G.i₁ = G.j₁ → Disjoint (openSegment ℝ (G.A₁.segStart G.i₁) G.ax) (openSegment ℝ G.by_ (G.A₁.segEnd G.j₁)) := by
    intro hij; rw [Set.disjoint_left]; intro z hz1 hz2
    obtain ⟨r1, hr10, hr11, hz1'⟩ := mem_openSegment_iff_param.mp hz1
    obtain ⟨r2, hr20, hr21, hz2'⟩ := mem_openSegment_iff_param.mp hz2
    have hp_eq := PolyArc.segOpen_param_uniq (G.A₁.seg_ne G.j₁)
      (show z = G.A₁.segStart G.j₁ + ((r1 * (G.t₁ - G.ε / G.d1x) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
        rw [hz1', G.ax_eq, hij]; push_cast; ring)
      (show z = G.A₁.segStart G.j₁ + (((G.s₁ + G.ε / G.d1y) + r2 * (1 - (G.s₁ + G.ε / G.d1y)) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
        rw [hz2', G.by_eq]; push_cast; ring)
    have hts : G.t₁ ≤ G.s₁ := by
      have hm := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
      have : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [hij]
      linarith
    have : 0 < G.t₁ - G.ε / G.d1x := sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)
    have : G.s₁ + G.ε / G.d1y < 1 := by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith
    have : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
    have : 0 < G.ε / G.d1y := div_pos G.hε_pos G.d1y_pos
    nlinarith
  have hdisj_ay_bx : G.j₂ = G.i₂ → Disjoint (openSegment ℝ (G.A₂.segStart G.j₂) G.ay) (openSegment ℝ G.bx (G.A₂.segEnd G.i₂)) := by
    intro hji; rw [Set.disjoint_left]; intro z hz1 hz2
    obtain ⟨r1, hr10, hr11, hz1'⟩ := mem_openSegment_iff_param.mp hz1
    obtain ⟨r2, hr20, hr21, hz2'⟩ := mem_openSegment_iff_param.mp hz2
    have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂)
      (show z = G.A₂.segStart G.i₂ + ((r1 * (G.s₂ - G.ε / G.d2y) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
        rw [hz1', G.ay_eq, ← hji]; push_cast; ring)
      (show z = G.A₂.segStart G.i₂ + (((G.t₂ + G.ε / G.d2x) + r2 * (1 - (G.t₂ + G.ε / G.d2x)) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
        rw [hz2', G.bx_eq]; push_cast; ring)
    have hst : G.s₂ ≤ G.t₂ := by
      have hm := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
      have : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [hji]
      linarith
    have : 0 < G.s₂ - G.ε / G.d2y := sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)
    have : G.t₂ + G.ε / G.d2x < 1 := by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith
    have : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
    have : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
    nlinarith
  have hy_not_by : G.y ∉ openSegment ℝ G.by_ (G.A₁.segEnd G.j₁) := fun h => by
    obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp h
    have hp_eq := PolyArc.segOpen_param_uniq (G.A₁.seg_ne G.j₁) G.hy1
      (show G.y = G.A₁.segStart G.j₁ + (((G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
        rw [hr, G.by_eq]; push_cast; ring)
    have : G.s₁ + G.ε / G.d1y < 1 := by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith
    have : 0 < G.ε / G.d1y := div_pos G.hε_pos G.d1y_pos
    nlinarith
  have hy_not_ax : G.i₁ = G.j₁ → G.y ∉ openSegment ℝ (G.A₁.segStart G.i₁) G.ax := fun hij h => by
    obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp h
    have hp_eq := PolyArc.segOpen_param_uniq (G.A₁.seg_ne G.j₁) G.hy1
      (show G.y = G.A₁.segStart G.j₁ + ((r * (G.t₁ - G.ε / G.d1x) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
        rw [hr, G.ax_eq, hij]; push_cast; ring)
    have hts : G.t₁ ≤ G.s₁ := by
      have hm := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
      have : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [hij]
      linarith
    have : 0 < G.t₁ - G.ε / G.d1x := sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)
    have : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
    nlinarith
  have hx_not_bx : G.x ∉ openSegment ℝ G.bx (G.A₂.segEnd G.i₂) := fun h => by
    obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp h
    have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂) G.hx2
      (show G.x = G.A₂.segStart G.i₂ + (((G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
        rw [hr, G.bx_eq]; push_cast; ring)
    have : G.t₂ + G.ε / G.d2x < 1 := by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith
    have : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
    nlinarith
  have hx_not_ay : G.j₂ = G.i₂ → G.x ∉ openSegment ℝ (G.A₂.segStart G.j₂) G.ay := fun hji h => by
    obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp h
    have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂) G.hx2
      (show G.x = G.A₂.segStart G.i₂ + ((r * (G.s₂ - G.ε / G.d2y) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
        rw [hr, G.ay_eq, ← hji]; push_cast; ring)
    have hst : G.s₂ ≤ G.t₂ := by
      have hm := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
      have : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [hji]
      linarith
    have : 0 < G.s₂ - G.ε / G.d2y := sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)
    have : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
    nlinarith
  refine Finset.card_le_card_of_injOn fMap ?_ ?_
  · intro a ha; rcases a with s | s
    · have hs : ((D.arc e₃).segOpen s₃ ∩ A₁'.segOpen s).Nonempty := by simpa [S1'] using ha
      dsimp only [fMap]
      rcases hseg1 s with ⟨hl, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨hg, s1, _, hs1eq, hopen, _⟩
      · rw [dite_eq_left (by omega), Finset.mem_coe, Finset.inr_mem_disjSum]; simpa [S2] using (hopen ▸ hs)
      · rw [dite_eq_left (by omega), Finset.mem_coe, Finset.inr_mem_disjSum]; obtain ⟨z, hz3, hz2⟩ := hopen ▸ hs
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show (⟨s.1, by have := G.j₂.2; omega⟩ : Fin G.A₂.k) = G.j₂ from Fin.ext he]; exact ⟨z, hz3, G.sub_ay hz2⟩
      · rw [dite_eq_right (by omega), ite_eq_left he, Finset.mem_coe, Finset.inl_mem_disjSum]
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨G.y, (G.trans_chordy hne12 e₃ s₃ (hopen ▸ hs)).1, mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩⟩
      · rw [dite_eq_right (by omega), ite_eq_right (by omega), Finset.mem_coe, Finset.inl_mem_disjSum]; obtain ⟨z, hz3, hz1⟩ := hopen ▸ hs
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show (⟨G.j₁.1 + (s.1 - (G.j₂.1 + 2)), by have := s.2; change s.1 < G.j₂.1 + 2 + (G.A₁.k - G.j₁.1) at this; omega⟩ : Fin G.A₁.k) = G.j₁ from Fin.ext (by dsimp; omega)]
        exact ⟨z, hz3, G.sub_by hz1⟩
      · rw [dite_eq_right (by omega), ite_eq_right (by omega), Finset.mem_coe, Finset.inl_mem_disjSum]
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show (⟨G.j₁.1 + (s.1 - (G.j₂.1 + 2)), by have := s.2; change s.1 < G.j₂.1 + 2 + (G.A₁.k - G.j₁.1) at this; omega⟩ : Fin G.A₁.k) = s1 from Fin.ext hs1eq.symm]
        exact hopen ▸ hs
    · have hs : ((D.arc e₃).segOpen s₃ ∩ A₂'.segOpen s).Nonempty := by simpa [S2'] using ha
      dsimp only [fMap]
      rcases hseg2 s with ⟨hl, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨hg, s2, _, hs2eq, hopen, _⟩
      · rw [dite_eq_left (by omega), Finset.mem_coe, Finset.inl_mem_disjSum]; simpa [S1] using (hopen ▸ hs)
      · rw [dite_eq_left (by omega), Finset.mem_coe, Finset.inl_mem_disjSum]; obtain ⟨z, hz3, hz1⟩ := hopen ▸ hs
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show (⟨s.1, by have := G.i₁.2; omega⟩ : Fin G.A₁.k) = G.i₁ from Fin.ext he]; exact ⟨z, hz3, G.sub_ax hz1⟩
      · rw [dite_eq_right (by omega), ite_eq_left he, Finset.mem_coe, Finset.inr_mem_disjSum]
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨G.x, (G.trans_chordx hne12 e₃ s₃ (hopen ▸ hs)).1, mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩⟩
      · rw [dite_eq_right (by omega), ite_eq_right (by omega), Finset.mem_coe, Finset.inr_mem_disjSum]; obtain ⟨z, hz3, hz2⟩ := hopen ▸ hs
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show (⟨G.i₂.1 + (s.1 - (G.i₁.1 + 2)), by have := s.2; change s.1 < G.i₁.1 + 2 + (G.A₂.k - G.i₂.1) at this; omega⟩ : Fin G.A₂.k) = G.i₂ from Fin.ext (by dsimp; omega)]
        exact ⟨z, hz3, G.sub_bx hz2⟩
      · rw [dite_eq_right (by omega), ite_eq_right (by omega), Finset.mem_coe, Finset.inr_mem_disjSum]
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show (⟨G.i₂.1 + (s.1 - (G.i₁.1 + 2)), by have := s.2; change s.1 < G.i₁.1 + 2 + (G.A₂.k - G.i₂.1) at this; omega⟩ : Fin G.A₂.k) = s2 from Fin.ext hs2eq.symm]
        exact hopen ▸ hs
  · intro a ha b hb hfeq
    have hsym_cross : ∀ (sa : Fin A₁'.k) (sb : Fin A₂'.k),
        ((D.arc e₃).segOpen s₃ ∩ A₁'.segOpen sa).Nonempty → ((D.arc e₃).segOpen s₃ ∩ A₂'.segOpen sb).Nonempty →
        fMap (Sum.inl sa) = fMap (Sum.inr sb) → False := by
      intro sa sb hsa hsb hfeq'; dsimp only [fMap] at hfeq'
      by_cases ha1 : sa.1 ≤ G.j₂.1
      · rw [dite_eq_left ha1] at hfeq'
        by_cases hb1 : sb.1 ≤ G.i₁.1
        · rw [dite_eq_left hb1] at hfeq'; cases hfeq'
        · rw [dite_eq_right hb1] at hfeq'
          by_cases hb2 : sb.1 = G.i₁.1 + 1
          · rw [ite_eq_left hb2] at hfeq'
            have hval : sa.1 = G.i₂.1 := congr_arg Fin.val (Sum.inr.inj hfeq')
            have hji : G.j₂ = G.i₂ := Fin.ext (by omega)
            rcases hseg1 sa with ⟨hl, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
            · omega
            · obtain ⟨z, hz3, hza⟩ := hopena ▸ hsa
              rcases hseg2 sb with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
              · omega
              · omega
              · exact hx_not_ay hji (huniq_A2 G.i₂ z G.x hz3 (hji ▸ G.sub_ay hza)
                  (G.trans_chordx hne12 e₃ s₃ (hopenb ▸ hsb)).1 (mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩) ▸ hza)
              · omega
              · omega
            · omega
            · omega
            · omega
          · rw [ite_eq_right hb2] at hfeq'
            have hval : sa.1 = G.i₂.1 + (sb.1 - (G.i₁.1 + 2)) := congr_arg Fin.val (Sum.inr.inj hfeq')
            have hji : G.j₂ = G.i₂ := Fin.ext (by omega)
            rcases hseg1 sa with ⟨hl, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
            · omega
            · rcases hseg2 sb with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩
              · omega
              · omega
              · omega
              · obtain ⟨za, hza3, hza⟩ := hopena ▸ hsa; obtain ⟨zb, hzb3, hzb⟩ := hopenb ▸ hsb
                exact Set.disjoint_left.mp (hdisj_ay_bx hji) hza (huniq_A2 G.i₂ za zb hza3 (hji ▸ G.sub_ay hza) hzb3 (G.sub_bx hzb) ▸ hzb)
              · omega
            · omega
            · omega
            · omega
      · rw [dite_eq_right ha1] at hfeq'
        by_cases hb1 : sb.1 ≤ G.i₁.1
        · rw [dite_eq_left hb1] at hfeq'
          by_cases ha2 : sa.1 = G.j₂.1 + 1
          · rw [ite_eq_left ha2] at hfeq'
            have hval : G.j₁.1 = sb.1 := congr_arg Fin.val (Sum.inl.inj hfeq')
            have hij : G.i₁ = G.j₁ := Fin.ext (by omega)
            rcases hseg1 sa with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
            · omega
            · omega
            · rcases hseg2 sb with ⟨hl, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
              · omega
              · obtain ⟨z, hz3, hzb⟩ := hopenb ▸ hsb
                exact hy_not_ax hij (huniq_A1 G.j₁ z G.y hz3 (hij ▸ G.sub_ax hzb)
                  (G.trans_chordy hne12 e₃ s₃ (hopena ▸ hsa)).1 (mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩) ▸ hzb)
              · omega
              · omega
              · omega
            · omega
            · omega
          · rw [ite_eq_right ha2] at hfeq'
            have hval : G.j₁.1 + (sa.1 - (G.j₂.1 + 2)) = sb.1 := congr_arg Fin.val (Sum.inl.inj hfeq')
            have hij : G.i₁ = G.j₁ := Fin.ext (by omega)
            rcases hseg1 sa with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩
            · omega
            · omega
            · omega
            · rcases hseg2 sb with ⟨hl, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
              · omega
              · obtain ⟨za, hza3, hza⟩ := hopena ▸ hsa; obtain ⟨zb, hzb3, hzb⟩ := hopenb ▸ hsb
                exact Set.disjoint_left.mp (hdisj_ax_by hij) hzb ((huniq_A1 G.j₁ za zb hza3 (G.sub_by hza) hzb3 (hij ▸ G.sub_ax hzb)).symm ▸ hza)
              · omega
              · omega
              · omega
            · omega
        · rw [dite_eq_right hb1] at hfeq'; split_ifs at hfeq'
    rcases a with sa | sa <;> rcases b with sb | sb
    · have hsa : ((D.arc e₃).segOpen s₃ ∩ A₁'.segOpen sa).Nonempty := by simpa [S1'] using ha
      have hsb : ((D.arc e₃).segOpen s₃ ∩ A₁'.segOpen sb).Nonempty := by simpa [S1'] using hb
      congr 1; dsimp only [fMap] at hfeq
      by_cases ha1 : sa.1 ≤ G.j₂.1 <;> by_cases hb1 : sb.1 ≤ G.j₂.1
      · rw [dite_eq_left ha1, dite_eq_left hb1] at hfeq
        have heq' := Sum.inr.inj hfeq
        have hval := congr_arg Fin.val heq'
        exact Fin.ext hval
      · rw [dite_eq_left ha1, dite_eq_right hb1] at hfeq; split_ifs at hfeq
      · rw [dite_eq_right ha1, dite_eq_left hb1] at hfeq; split_ifs at hfeq
      · rw [dite_eq_right ha1, dite_eq_right hb1] at hfeq
        by_cases ha2 : sa.1 = G.j₂.1 + 1 <;> by_cases hb2 : sb.1 = G.j₂.1 + 1
        · exact Fin.ext (by omega)
        · rw [ite_eq_left ha2, ite_eq_right hb2] at hfeq
          have hval : G.j₁.1 = G.j₁.1 + (sb.1 - (G.j₂.1 + 2)) := congr_arg Fin.val (Sum.inl.inj hfeq)
          exfalso
          rcases hseg1 sa with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
          · omega
          · omega
          · rcases hseg1 sb with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩
            · omega
            · omega
            · omega
            · obtain ⟨z, hz3, hzb⟩ := hopenb ▸ hsb
              exact hy_not_by (huniq_A1 G.j₁ z G.y hz3 (G.sub_by hzb)
                (G.trans_chordy hne12 e₃ s₃ (hopena ▸ hsa)).1 (mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩) ▸ hzb)
            · omega
          · omega
          · omega
        · rw [ite_eq_right ha2, ite_eq_left hb2] at hfeq
          have hval : G.j₁.1 + (sa.1 - (G.j₂.1 + 2)) = G.j₁.1 := congr_arg Fin.val (Sum.inl.inj hfeq)
          exfalso
          rcases hseg1 sb with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
          · omega
          · omega
          · rcases hseg1 sa with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩
            · omega
            · omega
            · omega
            · obtain ⟨z, hz3, hza⟩ := hopena ▸ hsa
              exact hy_not_by (huniq_A1 G.j₁ z G.y hz3 (G.sub_by hza)
                (G.trans_chordy hne12 e₃ s₃ (hopenb ▸ hsb)).1 (mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩) ▸ hza)
            · omega
          · omega
          · omega
        · rw [ite_eq_right ha2, ite_eq_right hb2] at hfeq
          have hval : G.j₁.1 + (sa.1 - (G.j₂.1 + 2)) = G.j₁.1 + (sb.1 - (G.j₂.1 + 2)) := congr_arg Fin.val (Sum.inl.inj hfeq)
          exact Fin.ext (by omega)
    · exact (hsym_cross sa sb (by simpa [S1'] using ha) (by simpa [S2'] using hb) hfeq).elim
    · exact (hsym_cross sb sa (by simpa [S1'] using hb) (by simpa [S2'] using ha) hfeq.symm).elim
    · have hsa : ((D.arc e₃).segOpen s₃ ∩ A₂'.segOpen sa).Nonempty := by simpa [S2'] using ha
      have hsb : ((D.arc e₃).segOpen s₃ ∩ A₂'.segOpen sb).Nonempty := by simpa [S2'] using hb
      congr 1; dsimp only [fMap] at hfeq
      by_cases ha1 : sa.1 ≤ G.i₁.1 <;> by_cases hb1 : sb.1 ≤ G.i₁.1
      · rw [dite_eq_left ha1, dite_eq_left hb1] at hfeq
        have heq' := Sum.inl.inj hfeq
        have hval := congr_arg Fin.val heq'
        exact Fin.ext hval
      · rw [dite_eq_left ha1, dite_eq_right hb1] at hfeq; split_ifs at hfeq
      · rw [dite_eq_right ha1, dite_eq_left hb1] at hfeq; split_ifs at hfeq
      · rw [dite_eq_right ha1, dite_eq_right hb1] at hfeq
        by_cases ha2 : sa.1 = G.i₁.1 + 1 <;> by_cases hb2 : sb.1 = G.i₁.1 + 1
        · exact Fin.ext (by omega)
        · rw [ite_eq_left ha2, ite_eq_right hb2] at hfeq
          have hval : G.i₂.1 = G.i₂.1 + (sb.1 - (G.i₁.1 + 2)) := congr_arg Fin.val (Sum.inr.inj hfeq)
          exfalso
          rcases hseg2 sa with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
          · omega
          · omega
          · rcases hseg2 sb with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩
            · omega
            · omega
            · omega
            · obtain ⟨z, hz3, hzb⟩ := hopenb ▸ hsb
              exact hx_not_bx (huniq_A2 G.i₂ z G.x hz3 (G.sub_bx hzb)
                (G.trans_chordx hne12 e₃ s₃ (hopena ▸ hsa)).1 (mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩) ▸ hzb)
            · omega
          · omega
          · omega
        · rw [ite_eq_right ha2, ite_eq_left hb2] at hfeq
          have hval : G.i₂.1 + (sa.1 - (G.i₁.1 + 2)) = G.i₂.1 := congr_arg Fin.val (Sum.inr.inj hfeq)
          exfalso
          rcases hseg2 sb with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
          · omega
          · omega
          · rcases hseg2 sa with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩
            · omega
            · omega
            · omega
            · obtain ⟨z, hz3, hza⟩ := hopena ▸ hsa
              exact hx_not_bx (huniq_A2 G.i₂ z G.x hz3 (G.sub_bx hza)
                (G.trans_chordx hne12 e₃ s₃ (hopenb ▸ hsb)).1 (mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩) ▸ hza)
            · omega
          · omega
          · omega
        · rw [ite_eq_right ha2, ite_eq_right hb2] at hfeq
          have hval : G.i₂.1 + (sa.1 - (G.i₁.1 + 2)) = G.i₂.1 + (sb.1 - (G.i₁.1 + 2)) := congr_arg Fin.val (Sum.inr.inj hfeq)
          exact Fin.ext (by omega)

end AdjCrossData

/-- If two adjacent edges `e₁ ≠ e₂` cross in `D`, then there exists a `GoodDrawing V H` `D'`
with strictly smaller `ordCrossings`. -/
lemma exists_smaller_of_adj_crossing {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₁ e₂ : CanonEdge H) (hne12 : e₁ ≠ e₂)
    (hcr : 0 < D.segCrossCount e₁ e₂)
    (hadj : e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 ∨ e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) :
    ∃ D' : GoodDrawing V H, D'.ordCrossings < D.ordCrossings := by
  obtain ⟨G⟩ := D.exists_adjCrossData e₁ e₂ hne12 hcr hadj
  let A₁' := G.spliceA1 hne12
  let A₂' := G.spliceA2 hne12
  obtain ⟨B₁, τ₁, hτ1_open, hτ1_dir, hτ1_bend⟩ := G.rev1 A₁'
  obtain ⟨B₂, τ₂, hτ2_open, hτ2_dir, hτ2_bend⟩ := G.rev2 A₂'
  have hgx := bypass_chord_geometry (x := G.x) G.norm_v₁x G.norm_v₂x (G.cross_x hne12) G.hε_pos
  have hgy := bypass_chord_geometry (x := G.y) G.norm_v₁y G.norm_v₂y (G.cross_y hne12) G.hε_pos
  have hseg1 : ∀ s : Fin A₁'.k, _ := fun s => G.spliceA1_seg_cases hne12 s
  have hseg2 : ∀ s : Fin A₂'.k, _ := fun s => G.spliceA2_seg_cases hne12 s
  have h4b := G.four_bends_disj hne12
  have hdist_new : ∀ z : ℂ, G.ε < ‖z - G.x‖ → G.ε < ‖z - G.y‖ →
      z ≠ G.ay ∧ z ≠ G.by_ ∧ z ≠ G.ax ∧ z ≠ G.bx ∧
      z ∉ openSegment ℝ G.ay G.by_ ∧ z ∉ openSegment ℝ G.ax G.bx := by
    intro z hdx hdy
    have hna : ‖G.ay - G.y‖ = G.ε := by dsimp [AdjCrossData.ay]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂y, mul_one]
    have hnb : ‖G.by_ - G.y‖ = G.ε := by dsimp [AdjCrossData.by_]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁y, mul_one]
    have hnc : ‖G.ax - G.x‖ = G.ε := by dsimp [AdjCrossData.ax]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁x, mul_one]
    have hnd : ‖G.bx - G.x‖ = G.ε := by dsimp [AdjCrossData.bx]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂x, mul_one]
    exact ⟨fun h => by linarith [h ▸ hdy], fun h => by linarith [h ▸ hdy],
      fun h => by linarith [h ▸ hdx], fun h => by linarith [h ▸ hdx],
      fun h => by linarith [hgy.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ h)],
      fun h => by linarith [hgx.2.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ h)]⟩
  have hlift_dir : ∀ {u₁ u₂ v₁ v₂ : ℂ}, (u₁ = v₁ ∨ u₁ = -v₁) → (u₂ = v₂ ∨ u₂ = -v₂) →
      cross2 v₁ v₂ ≠ 0 → cross2 u₁ u₂ ≠ 0 := by
    intro u₁ u₂ v₁ v₂ h1 h2 hne
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact hne
    · rw [cross2_neg_right]; exact neg_ne_zero.mpr hne
    · rw [cross2_neg_left]; exact neg_ne_zero.mpr hne
    · rw [cross2_neg_left, cross2_neg_right, neg_neg]; exact hne
  have hA1'_bend_orig : ∀ j : Fin (A₁'.k + 1), A₁'.isBend j →
      (∃ j', (D.arc e₂).isBend j' ∧ A₁'.pts j = (D.arc e₂).pts j') ∨
      A₁'.pts j = G.ay ∨ A₁'.pts j = G.by_ ∨
      (∃ j', (D.arc e₁).isBend j' ∧ A₁'.pts j = (D.arc e₁).pts j') := fun j hj => by
    rcases PolyArc.splicePts_bend_cases G.A₂ G.A₁ G.j₂ G.j₁ G.ay G.by_ j hj with
      ⟨j2, hb2, _, heq⟩ | heq | heq | ⟨j1, hb1, _, heq⟩
    · left; obtain ⟨j', hb', h'⟩ := G.hσ2_bend j2 hb2; exact ⟨j', hb', heq.trans h'⟩
    · right; left; exact heq
    · right; right; left; exact heq
    · right; right; right; obtain ⟨j', hb', h'⟩ := G.hσ1_bend j1 hb1; exact ⟨j', hb', heq.trans h'⟩
  have hA2'_bend_orig : ∀ j : Fin (A₂'.k + 1), A₂'.isBend j →
      (∃ j', (D.arc e₁).isBend j' ∧ A₂'.pts j = (D.arc e₁).pts j') ∨
      A₂'.pts j = G.ax ∨ A₂'.pts j = G.bx ∨
      (∃ j', (D.arc e₂).isBend j' ∧ A₂'.pts j = (D.arc e₂).pts j') := fun j hj => by
    rcases PolyArc.splicePts_bend_cases G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx j hj with
      ⟨j1, hb1, _, heq⟩ | heq | heq | ⟨j2, hb2, _, heq⟩
    · left; obtain ⟨j', hb', h'⟩ := G.hσ1_bend j1 hb1; exact ⟨j', hb', heq.trans h'⟩
    · right; left; exact heq
    · right; right; left; exact heq
    · right; right; right; obtain ⟨j', hb', h'⟩ := G.hσ2_bend j2 hb2; exact ⟨j', hb', heq.trans h'⟩
  have hpt_not_A1' : ∀ (z : ℂ), (G.ε < ‖z - G.x‖ ∧ G.ε < ‖z - G.y‖) →
      (∀ s, z ∉ (D.arc e₁).segOpen s) → (∀ s, z ∉ (D.arc e₂).segOpen s) →
      ∀ s : Fin A₁'.k, z ∉ A₁'.segOpen s := fun z hdz h1 h2 s hm => by
    rcases hseg1 s with ⟨_, hopen, _⟩ | ⟨_, hopen, _⟩ | ⟨_, hopen, _⟩ | ⟨_, hopen, _⟩ | ⟨_, s1, _, _, hopen, _⟩
    · exact h2 _ (G.hσ2_open _ ▸ (hopen ▸ hm))
    · exact h2 _ (G.hσ2_open _ ▸ G.sub_ay (hopen ▸ hm))
    · exact (hdist_new z hdz.1 hdz.2).2.2.2.2.1 (hopen ▸ hm)
    · exact h1 _ (G.hσ1_open _ ▸ G.sub_by (hopen ▸ hm))
    · exact h1 _ (G.hσ1_open _ ▸ (hopen ▸ hm))
  have hpt_not_A2' : ∀ (z : ℂ), (G.ε < ‖z - G.x‖ ∧ G.ε < ‖z - G.y‖) →
      (∀ s, z ∉ (D.arc e₁).segOpen s) → (∀ s, z ∉ (D.arc e₂).segOpen s) →
      ∀ s : Fin A₂'.k, z ∉ A₂'.segOpen s := fun z hdz h1 h2 s hm => by
    rcases hseg2 s with ⟨_, hopen, _⟩ | ⟨_, hopen, _⟩ | ⟨_, hopen, _⟩ | ⟨_, hopen, _⟩ | ⟨_, s2, _, _, hopen, _⟩
    · exact h1 _ (G.hσ1_open _ ▸ (hopen ▸ hm))
    · exact h1 _ (G.hσ1_open _ ▸ G.sub_ax (hopen ▸ hm))
    · exact (hdist_new z hdz.1 hdz.2).2.2.2.2.2 (hopen ▸ hm)
    · exact h2 _ (G.hσ2_open _ ▸ G.sub_bx (hopen ▸ hm))
    · exact h2 _ (G.hσ2_open _ ▸ (hopen ▸ hm))
  have hD'_ex : ∃ D' : GoodDrawing V H,
      D'.arc e₁ = B₁ ∧ D'.arc e₂ = B₂ ∧ ∀ e, e ≠ e₁ → e ≠ e₂ → D'.arc e = D.arc e := by
    refine ⟨D.replace_two_arcs e₁ e₂ hne12 B₁ B₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      by simp [replace_two_arcs],
      by simp [replace_two_arcs, hne12.symm],
      fun e h1 h2 => by simp [replace_two_arcs, h1, h2]⟩
    · intro j hj hV; obtain ⟨j', hb', heq⟩ := hτ1_bend j hj; rw [heq] at hV
      rcases hA1'_bend_orig j' hb' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact D.hvert_not_bend e₂ k hbk (h ▸ hV)
      · exact (hdist_new _ (G.hεV ⟨_, hV⟩).1 (G.hεV ⟨_, hV⟩).2).1 h
      · exact (hdist_new _ (G.hεV ⟨_, hV⟩).1 (G.hεV ⟨_, hV⟩).2).2.1 h
      · exact D.hvert_not_bend e₁ k hbk (h ▸ hV)
    · intro j hj hV; obtain ⟨j', hb', heq⟩ := hτ2_bend j hj; rw [heq] at hV
      rcases hA2'_bend_orig j' hb' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact D.hvert_not_bend e₁ k hbk (h ▸ hV)
      · exact (hdist_new _ (G.hεV ⟨_, hV⟩).1 (G.hεV ⟨_, hV⟩).2).2.2.1 h
      · exact (hdist_new _ (G.hεV ⟨_, hV⟩).1 (G.hεV ⟨_, hV⟩).2).2.2.2.1 h
      · exact D.hvert_not_bend e₂ k hbk (h ▸ hV)
    · intro i v hm; rw [hτ1_open] at hm
      exact hpt_not_A1' v.1 (G.hεV v) (fun s => D.hvert_not_seg e₁ s v) (fun s => D.hvert_not_seg e₂ s v) _ hm
    · intro i v hm; rw [hτ2_open] at hm
      exact hpt_not_A2' v.1 (G.hεV v) (fun s => D.hvert_not_seg e₁ s v) (fun s => D.hvert_not_seg e₂ s v) _ hm
    · intro j₁ j₂ hb1 hb2 heq
      obtain ⟨j1', hb1', h1⟩ := hτ1_bend j₁ hb1; obtain ⟨j2', hb2', h2⟩ := hτ2_bend j₂ hb2
      have h12 : A₁'.pts j1' = A₂'.pts j2' := h1.symm.trans (heq.trans h2)
      dsimp only [A₁', AdjCrossData.spliceA1, PolyArc.splice] at h12
      rcases PolyArc.splicePts_bend_cases G.A₂ G.A₁ G.j₂ G.j₁ G.ay G.by_ j1' hb1' with ⟨k1, hbk1, hk1, ha⟩ | ha | ha | ⟨k1, hbk1, hk1, ha⟩
      · have hdz := G.A2_pts_dist k1; rw [ha] at h12
        rcases PolyArc.splicePts_bend_cases G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx j2' hb2' with ⟨k2, hbk2, _, hb⟩ | hb | hb | ⟨k2, hbk2, hk2, hb⟩
        · exact G.A1_not_A2_pts hne12 k2 k1 (Or.inl hbk2.1) (hb.symm.trans h12.symm)
        · exact (hdist_new _ hdz.1 hdz.2).2.2.1 (h12.trans hb)
        · exact (hdist_new _ hdz.1 hdz.2).2.2.2.1 (h12.trans hb)
        · have := congr_arg Fin.val (G.A₂.hinj (h12.trans hb)); have := G.le_j2_i2; omega
      · rw [ha] at h12
        rcases PolyArc.splicePts_bend_cases G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx j2' hb2' with ⟨k2, _, _, hb⟩ | hb | hb | ⟨k2, _, _, hb⟩
        · exact (hdist_new _ (G.A1_pts_dist k2).1 (G.A1_pts_dist k2).2).1 (hb.symm.trans h12.symm)
        · exact h4b.1 (h12.trans hb)
        · exact h4b.2.1 (h12.trans hb)
        · exact (hdist_new _ (G.A2_pts_dist k2).1 (G.A2_pts_dist k2).2).1 (hb.symm.trans h12.symm)
      · rw [ha] at h12
        rcases PolyArc.splicePts_bend_cases G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx j2' hb2' with ⟨k2, _, _, hb⟩ | hb | hb | ⟨k2, _, _, hb⟩
        · exact (hdist_new _ (G.A1_pts_dist k2).1 (G.A1_pts_dist k2).2).2.1 (hb.symm.trans h12.symm)
        · exact h4b.2.2.1 (h12.trans hb)
        · exact h4b.2.2.2 (h12.trans hb)
        · exact (hdist_new _ (G.A2_pts_dist k2).1 (G.A2_pts_dist k2).2).2.1 (hb.symm.trans h12.symm)
      · have hdz := G.A1_pts_dist k1; rw [ha] at h12
        rcases PolyArc.splicePts_bend_cases G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx j2' hb2' with ⟨k2, hbk2, hk2, hb⟩ | hb | hb | ⟨k2, hbk2, _, hb⟩
        · have := congr_arg Fin.val (G.A₁.hinj (h12.trans hb)); have := G.le_i1_j1; omega
        · exact (hdist_new _ hdz.1 hdz.2).2.2.1 (h12.trans hb)
        · exact (hdist_new _ hdz.1 hdz.2).2.2.2.1 (h12.trans hb)
        · exact G.A1_not_A2_pts hne12 k1 k2 (Or.inl hbk1.1) (h12.trans hb)
    · intro e₃ h31 h32 j₁ j₃ hb1 hb3 heq
      obtain ⟨j1', hb1', h1⟩ := hτ1_bend j₁ hb1; rw [h1] at heq
      rcases hA1'_bend_orig j1' hb1' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact D.hbend_disj e₂ e₃ h32.symm k j₃ hbk hb3 (h.symm.trans heq)
      · exact (hdist_new _ (G.hεpts e₃ j₃).1 (G.hεpts e₃ j₃).2).1 (heq.symm.trans h)
      · exact (hdist_new _ (G.hεpts e₃ j₃).1 (G.hεpts e₃ j₃).2).2.1 (heq.symm.trans h)
      · exact D.hbend_disj e₁ e₃ h31.symm k j₃ hbk hb3 (h.symm.trans heq)
    · intro e₃ h31 h32 j₂ j₃ hb2 hb3 heq
      obtain ⟨j2', hb2', h2⟩ := hτ2_bend j₂ hb2; rw [h2] at heq
      rcases hA2'_bend_orig j2' hb2' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact D.hbend_disj e₁ e₃ h31.symm k j₃ hbk hb3 (h.symm.trans heq)
      · exact (hdist_new _ (G.hεpts e₃ j₃).1 (G.hεpts e₃ j₃).2).2.2.1 (heq.symm.trans h)
      · exact (hdist_new _ (G.hεpts e₃ j₃).1 (G.hεpts e₃ j₃).2).2.2.2.1 (heq.symm.trans h)
      · exact D.hbend_disj e₂ e₃ h32.symm k j₃ hbk hb3 (h.symm.trans heq)
    · intro j₁ i₂ hb1 hm
      obtain ⟨j1', hb1', h1⟩ := hτ1_bend j₁ hb1; rw [h1, hτ2_open] at hm
      rcases hA1'_bend_orig j1' hb1' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact hpt_not_A2' _ (G.hεpts e₂ k) (fun s => D.hbend_not_seg e₂ e₁ hne12.symm k s hbk)
          (fun s => (D.arc e₂).hno_pt_on_seg s k) _ (h ▸ hm)
      · rw [h] at hm
        rcases hseg2 (τ₂ i₂) with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, _, _, _, ho, _⟩
        · exact G.ay_not_seg e₁ (G.σ₁ _) (fun h => (hne12 h).elim) (G.hσ1_open _ ▸ (ho ▸ hm))
        · exact G.ay_not_seg e₁ (G.σ₁ _) (fun h => (hne12 h).elim) (G.hσ1_open _ ▸ G.sub_ax (ho ▸ hm))
        · by_cases hxy : G.x = G.y
          · obtain ⟨h1', h2'⟩ := (G.x_eq_y_iff hne12).mp hxy
            have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [AdjCrossData.ay, AdjCrossData.v₂y, AdjCrossData.v₂x]; rw [← hxy, h2']
            exact Set.disjoint_left.mp hgx.2.2.1 (hay' ▸ left_mem_segment ℝ _ _) (openSegment_subset_segment ℝ _ _ (ho ▸ hm))
          · have hna : ‖G.ay - G.y‖ = G.ε := by dsimp [AdjCrossData.ay]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂y, mul_one]
            have hax : ‖G.ay - G.x‖ ≤ G.ε := hgx.2.2.2.2.2.2.1 G.ay (openSegment_subset_segment ℝ _ _ (ho ▸ hm))
            have : ‖G.x - G.y‖ ≤ ‖G.ay - G.y‖ + ‖G.ay - G.x‖ := by rw [show G.x - G.y = (G.ay - G.y) - (G.ay - G.x) by ring]; exact norm_sub_le _ _
            linarith [G.hεxy hxy, G.hε_pos]
        · by_cases hji : G.j₂ = G.i₂
          · obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp (ho ▸ hm)
            have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂)
              (show G.ay = G.A₂.segStart G.i₂ + ((G.s₂ - G.ε / G.d2y : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by rw [G.ay_eq, ← hji])
              (show G.ay = G.A₂.segStart G.i₂ + (((G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
                rw [hr, G.bx_eq]; push_cast; ring)
            have hst : G.s₂ ≤ G.t₂ := by
              have h_ := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
              have : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [hji]
              linarith
            have : G.t₂ + G.ε / G.d2x < 1 := by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith
            have : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
            have : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
            nlinarith
          · exact G.ay_not_seg e₂ (G.σ₂ G.i₂) (fun _ h => hji (G.σ₂.injective h).symm) (G.hσ2_open _ ▸ G.sub_bx (ho ▸ hm))
        · rename_i s2 hs2 _ _; have hle2 := G.le_j2_i2
          exact G.ay_not_seg e₂ (G.σ₂ s2) (fun _ h => by have := congr_arg Fin.val (G.σ₂.injective h); omega) (G.hσ2_open _ ▸ (ho ▸ hm))
      · rw [h] at hm
        rcases hseg2 (τ₂ i₂) with ⟨hlt, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, _, _, _, ho, _⟩
        · have hle1 := G.le_i1_j1
          exact G.by_not_seg e₁ (G.σ₁ ⟨(τ₂ i₂).1, by have := G.i₁.2; omega⟩)
            (fun _ h => by have := congr_arg Fin.val (G.σ₁.injective h); dsimp at this; omega) (G.hσ1_open _ ▸ (ho ▸ hm))
        · by_cases hij : G.i₁ = G.j₁
          · obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp (ho ▸ hm)
            have hp_eq := PolyArc.segOpen_param_uniq (G.A₁.seg_ne G.j₁)
              (show G.by_ = G.A₁.segStart G.j₁ + ((G.s₁ + G.ε / G.d1y : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) from G.by_eq)
              (show G.by_ = G.A₁.segStart G.j₁ + ((r * (G.t₁ - G.ε / G.d1x) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
                rw [hr, G.ax_eq, hij]; push_cast; ring)
            have hts : G.t₁ ≤ G.s₁ := by
              have h_ := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
              have : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [hij]
              linarith
            have : 0 < G.t₁ - G.ε / G.d1x := sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)
            have : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
            have : 0 < G.ε / G.d1y := div_pos G.hε_pos G.d1y_pos
            nlinarith
          · exact G.by_not_seg e₁ (G.σ₁ G.i₁) (fun _ h => hij (G.σ₁.injective h)) (G.hσ1_open _ ▸ G.sub_ax (ho ▸ hm))
        · by_cases hxy : G.x = G.y
          · obtain ⟨h1', _⟩ := (G.x_eq_y_iff hne12).mp hxy
            have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [AdjCrossData.by_, AdjCrossData.v₁y, AdjCrossData.v₁x]; rw [← hxy, h1']
            exact Set.disjoint_left.mp hgx.2.2.1 (hby' ▸ right_mem_segment ℝ _ _) (openSegment_subset_segment ℝ _ _ (ho ▸ hm))
          · have hnb : ‖G.by_ - G.y‖ = G.ε := by dsimp [AdjCrossData.by_]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁y, mul_one]
            have hbx : ‖G.by_ - G.x‖ ≤ G.ε := hgx.2.2.2.2.2.2.1 G.by_ (openSegment_subset_segment ℝ _ _ (ho ▸ hm))
            have : ‖G.x - G.y‖ ≤ ‖G.by_ - G.y‖ + ‖G.by_ - G.x‖ := by rw [show G.x - G.y = (G.by_ - G.y) - (G.by_ - G.x) by ring]; exact norm_sub_le _ _
            linarith [G.hεxy hxy, G.hε_pos]
        · exact G.by_not_seg e₂ (G.σ₂ G.i₂) (fun h => (hne12.symm h).elim) (G.hσ2_open _ ▸ G.sub_bx (ho ▸ hm))
        · exact G.by_not_seg e₂ (G.σ₂ _) (fun h => (hne12.symm h).elim) (G.hσ2_open _ ▸ (ho ▸ hm))
      · exact hpt_not_A2' _ (G.hεpts e₁ k) (fun s => (D.arc e₁).hno_pt_on_seg s k)
          (fun s => D.hbend_not_seg e₁ e₂ hne12 k s hbk) _ (h ▸ hm)
    · intro j₂ i₁ hb2 hm
      obtain ⟨j2', hb2', h2⟩ := hτ2_bend j₂ hb2; rw [h2, hτ1_open] at hm
      rcases hA2'_bend_orig j2' hb2' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact hpt_not_A1' _ (G.hεpts e₁ k) (fun s => (D.arc e₁).hno_pt_on_seg s k)
          (fun s => D.hbend_not_seg e₁ e₂ hne12 k s hbk) _ (h ▸ hm)
      · rw [h] at hm
        rcases hseg1 (τ₁ i₁) with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, s1, hs1, _, ho, _⟩
        · exact G.ax_not_seg e₂ (G.σ₂ _) (fun h => (hne12.symm h).elim) (G.hσ2_open _ ▸ (ho ▸ hm))
        · exact G.ax_not_seg e₂ (G.σ₂ _) (fun h => (hne12.symm h).elim) (G.hσ2_open _ ▸ G.sub_ay (ho ▸ hm))
        · by_cases hxy : G.x = G.y
          · obtain ⟨h1', h2'⟩ := (G.x_eq_y_iff hne12).mp hxy
            have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [AdjCrossData.ay, AdjCrossData.v₂y, AdjCrossData.v₂x]; rw [← hxy, h2']
            have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [AdjCrossData.by_, AdjCrossData.v₁y, AdjCrossData.v₁x]; rw [← hxy, h1']
            rw [hay', hby'] at ho
            exact Set.disjoint_left.mp hgx.2.2.1 (openSegment_subset_segment ℝ _ _ (ho ▸ hm)) (left_mem_segment ℝ _ _)
          · have hnc : ‖G.ax - G.x‖ = G.ε := by dsimp [AdjCrossData.ax]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁x, mul_one]
            have hay_ : ‖G.ax - G.y‖ ≤ G.ε := hgy.2.2.2.2.2.1 G.ax (openSegment_subset_segment ℝ _ _ (ho ▸ hm))
            have : ‖G.x - G.y‖ ≤ ‖G.ax - G.y‖ + ‖G.ax - G.x‖ := by rw [show G.x - G.y = (G.ax - G.y) - (G.ax - G.x) by ring]; exact norm_sub_le _ _
            linarith [G.hεxy hxy, G.hε_pos]
        · by_cases hij : G.i₁ = G.j₁
          · obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp (ho ▸ hm)
            have hp_eq := PolyArc.segOpen_param_uniq (G.A₁.seg_ne G.j₁)
              (show G.ax = G.A₁.segStart G.j₁ + ((G.t₁ - G.ε / G.d1x : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by rw [G.ax_eq, hij])
              (show G.ax = G.A₁.segStart G.j₁ + (((G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
                rw [hr, G.by_eq]; push_cast; ring)
            have hts : G.t₁ ≤ G.s₁ := by
              have h_ := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
              have : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [hij]
              linarith
            have : G.s₁ + G.ε / G.d1y < 1 := by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith
            have : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
            have : 0 < G.ε / G.d1y := div_pos G.hε_pos G.d1y_pos
            nlinarith
          · exact G.ax_not_seg e₁ (G.σ₁ G.j₁) (fun _ h => hij (G.σ₁.injective h).symm) (G.hσ1_open _ ▸ G.sub_by (ho ▸ hm))
        · have hle1 := G.le_i1_j1
          exact G.ax_not_seg e₁ (G.σ₁ s1) (fun _ h => by have := congr_arg Fin.val (G.σ₁.injective h); omega) (G.hσ1_open _ ▸ (ho ▸ hm))
      · rw [h] at hm
        rcases hseg1 (τ₁ i₁) with ⟨hlt, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, _, _, _, ho, _⟩
        · have hle2 := G.le_j2_i2
          exact G.bx_not_seg e₂ (G.σ₂ ⟨(τ₁ i₁).1, by have := G.j₂.2; omega⟩)
            (fun _ h => by have := congr_arg Fin.val (G.σ₂.injective h); dsimp at this; omega) (G.hσ2_open _ ▸ (ho ▸ hm))
        · by_cases hji : G.j₂ = G.i₂
          · obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp (ho ▸ hm)
            have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂)
              (show G.bx = G.A₂.segStart G.i₂ + ((G.t₂ + G.ε / G.d2x : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) from G.bx_eq)
              (show G.bx = G.A₂.segStart G.i₂ + ((r * (G.s₂ - G.ε / G.d2y) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
                rw [hr, G.ay_eq, ← hji]; push_cast; ring)
            have hst : G.s₂ ≤ G.t₂ := by
              have h_ := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
              have : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [hji]
              linarith
            have : 0 < G.s₂ - G.ε / G.d2y := sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)
            have : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
            have : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
            nlinarith
          · exact G.bx_not_seg e₂ (G.σ₂ G.j₂) (fun _ h => hji (G.σ₂.injective h)) (G.hσ2_open _ ▸ G.sub_ay (ho ▸ hm))
        · by_cases hxy : G.x = G.y
          · obtain ⟨h1', h2'⟩ := (G.x_eq_y_iff hne12).mp hxy
            have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [AdjCrossData.ay, AdjCrossData.v₂y, AdjCrossData.v₂x]; rw [← hxy, h2']
            have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [AdjCrossData.by_, AdjCrossData.v₁y, AdjCrossData.v₁x]; rw [← hxy, h1']
            rw [hay', hby'] at ho
            exact Set.disjoint_left.mp hgx.2.2.1 (openSegment_subset_segment ℝ _ _ (ho ▸ hm)) (right_mem_segment ℝ _ _)
          · have hnd : ‖G.bx - G.x‖ = G.ε := by dsimp [AdjCrossData.bx]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂x, mul_one]
            have hby_ : ‖G.bx - G.y‖ ≤ G.ε := hgy.2.2.2.2.2.1 G.bx (openSegment_subset_segment ℝ _ _ (ho ▸ hm))
            have : ‖G.x - G.y‖ ≤ ‖G.bx - G.y‖ + ‖G.bx - G.x‖ := by rw [show G.x - G.y = (G.bx - G.y) - (G.bx - G.x) by ring]; exact norm_sub_le _ _
            linarith [G.hεxy hxy, G.hε_pos]
        · exact G.bx_not_seg e₁ (G.σ₁ G.j₁) (fun h => (hne12 h).elim) (G.hσ1_open _ ▸ G.sub_by (ho ▸ hm))
        · exact G.bx_not_seg e₁ (G.σ₁ _) (fun h => (hne12 h).elim) (G.hσ1_open _ ▸ (ho ▸ hm))
      · exact hpt_not_A1' _ (G.hεpts e₂ k) (fun s => D.hbend_not_seg e₂ e₁ hne12.symm k s hbk)
          (fun s => (D.arc e₂).hno_pt_on_seg s k) _ (h ▸ hm)
    · intro e₃ h31 h32 j₁ i₃ hb1 hm
      obtain ⟨j1', hb1', h1⟩ := hτ1_bend j₁ hb1; rw [h1] at hm
      rcases hA1'_bend_orig j1' hb1' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact D.hbend_not_seg e₂ e₃ h32.symm k i₃ hbk (h ▸ hm)
      · exact G.ay_not_seg e₃ i₃ (fun h => (h32 h).elim) (h ▸ hm)
      · exact G.by_not_seg e₃ i₃ (fun h => (h31 h).elim) (h ▸ hm)
      · exact D.hbend_not_seg e₁ e₃ h31.symm k i₃ hbk (h ▸ hm)
    · intro e₃ h31 h32 j₂ i₃ hb2 hm
      obtain ⟨j2', hb2', h2⟩ := hτ2_bend j₂ hb2; rw [h2] at hm
      rcases hA2'_bend_orig j2' hb2' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact D.hbend_not_seg e₁ e₃ h31.symm k i₃ hbk (h ▸ hm)
      · exact G.ax_not_seg e₃ i₃ (fun h => (h31 h).elim) (h ▸ hm)
      · exact G.bx_not_seg e₃ i₃ (fun h => (h32 h).elim) (h ▸ hm)
      · exact D.hbend_not_seg e₂ e₃ h32.symm k i₃ hbk (h ▸ hm)
    · intro e₃ h31 h32 j₃ i₁ hb3 hm; rw [hτ1_open] at hm
      exact hpt_not_A1' _ (G.hεpts e₃ j₃) (fun s => D.hbend_not_seg e₃ e₁ h31 j₃ s hb3)
        (fun s => D.hbend_not_seg e₃ e₂ h32 j₃ s hb3) _ hm
    · intro e₃ h31 h32 j₃ i₂ hb3 hm; rw [hτ2_open] at hm
      exact hpt_not_A2' _ (G.hεpts e₃ j₃) (fun s => D.hbend_not_seg e₃ e₁ h31 j₃ s hb3)
        (fun s => D.hbend_not_seg e₃ e₂ h32 j₃ s hb3) _ hm
    · intro i₁ i₂ hne_int
      rw [hτ1_open, hτ2_open] at hne_int
      obtain ⟨_, _, _, _, _, _, _, _, htr⟩ := G.mutual_cross_suffix hne12 (τ₁ i₁) (τ₂ i₂) hne_int
      exact hlift_dir (hτ1_dir i₁) (hτ2_dir i₂) htr
    · intro e₃ h31 h32 i₃ i₁ hne_int
      rw [hτ1_open] at hne_int
      refine hlift_dir (Or.inl rfl) (hτ1_dir i₁) ?_
      rcases hseg1 (τ₁ i₁) with ⟨_, ho, c, hc, hd⟩ | ⟨_, ho, c, hc, hd⟩ | ⟨_, ho, hd⟩ | ⟨_, ho, c, hc, hd⟩ | ⟨_, s1, _, _, ho, c, hc, hd⟩
      · rw [hd, cross2_smul_right]
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ2_dir _) (D.hseg_transverse e₃ e₂ h32 i₃ (G.σ₂ _)
          (by rw [← G.hσ2_open]; exact ho ▸ hne_int)))
      · rw [hd, cross2_smul_right]
        obtain ⟨z, hz3, hz2⟩ := ho ▸ hne_int
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ2_dir G.j₂) (D.hseg_transverse e₃ e₂ h32 i₃ (G.σ₂ G.j₂)
          ⟨z, hz3, G.hσ2_open _ ▸ G.sub_ay hz2⟩))
      · rw [hd]; exact (G.trans_chordy hne12 e₃ i₃ (ho ▸ hne_int)).2
      · rw [hd, cross2_smul_right]
        obtain ⟨z, hz3, hz1⟩ := ho ▸ hne_int
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ1_dir G.j₁) (D.hseg_transverse e₃ e₁ h31 i₃ (G.σ₁ G.j₁)
          ⟨z, hz3, G.hσ1_open _ ▸ G.sub_by hz1⟩))
      · rw [hd, cross2_smul_right]
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ1_dir s1) (D.hseg_transverse e₃ e₁ h31 i₃ (G.σ₁ s1)
          (by rw [← G.hσ1_open]; exact ho ▸ hne_int)))
    · intro e₃ h31 h32 i₃ i₂ hne_int
      rw [hτ2_open] at hne_int
      refine hlift_dir (Or.inl rfl) (hτ2_dir i₂) ?_
      rcases hseg2 (τ₂ i₂) with ⟨_, ho, c, hc, hd⟩ | ⟨_, ho, c, hc, hd⟩ | ⟨_, ho, hd⟩ | ⟨_, ho, c, hc, hd⟩ | ⟨_, s2, _, _, ho, c, hc, hd⟩
      · rw [hd, cross2_smul_right]
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ1_dir _) (D.hseg_transverse e₃ e₁ h31 i₃ (G.σ₁ _)
          (by rw [← G.hσ1_open]; exact ho ▸ hne_int)))
      · rw [hd, cross2_smul_right]
        obtain ⟨z, hz3, hz1⟩ := ho ▸ hne_int
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ1_dir G.i₁) (D.hseg_transverse e₃ e₁ h31 i₃ (G.σ₁ G.i₁)
          ⟨z, hz3, G.hσ1_open _ ▸ G.sub_ax hz1⟩))
      · rw [hd]; exact (G.trans_chordx hne12 e₃ i₃ (ho ▸ hne_int)).2
      · rw [hd, cross2_smul_right]
        obtain ⟨z, hz3, hz2⟩ := ho ▸ hne_int
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ2_dir G.i₂) (D.hseg_transverse e₃ e₂ h32 i₃ (G.σ₂ G.i₂)
          ⟨z, hz3, G.hσ2_open _ ▸ G.sub_bx hz2⟩))
      · rw [hd, cross2_smul_right]
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ2_dir s2) (D.hseg_transverse e₃ e₂ h32 i₃ (G.σ₂ s2)
          (by rw [← G.hσ2_open]; exact ho ▸ hne_int)))
  obtain ⟨D', hD'1, hD'2, hD'other⟩ := hD'_ex
  have hcast_open : ∀ {a b : ℂ} {P Q : PolyArc a b} (h : P = Q) (i : Fin P.k),
      Q.segOpen (Equiv.cast (congrArg (fun X : PolyArc a b => Fin X.k) h) i) = P.segOpen i := by
    rintro a b P _ rfl i; rfl
  refine ⟨D', ordCrossings_lt_of_replace_two D D' e₁ e₂ hne12 hD'other ?_ ?_⟩
  · -- Mutual crossings strictly decrease: inject (A₁', A₂')-crossings into CP.erase (G.i₁, G.i₂)!
    let CP : Finset (Fin G.A₁.k × Fin G.A₂.k) :=
      Finset.univ.filter fun p => (G.A₁.segOpen p.1 ∩ G.A₂.segOpen p.2).Nonempty
    have hCP_card : CP.card = D.segCrossCount e₁ e₂ := by
      dsimp only [CP, segCrossCount]
      refine Finset.card_bij (fun p _ => (G.σ₁ p.1, G.σ₂ p.2)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; rwa [← G.hσ1_open, ← G.hσ2_open]
      · intro a _ b _ h; exact Prod.ext (G.σ₁.injective (Prod.mk.inj h).1) (G.σ₂.injective (Prod.mk.inj h).2)
      · intro q hq; refine ⟨(G.σ₁.symm q.1, G.σ₂.symm q.2), ?_, Prod.ext (G.σ₁.apply_symm_apply _) (G.σ₂.apply_symm_apply _)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rwa [G.hσ1_open, G.hσ2_open, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hcard_D' : D'.segCrossCount e₁ e₂ =
        ((Finset.univ : Finset (Fin A₁'.k × Fin A₂'.k)).filter fun p => (A₁'.segOpen p.1 ∩ A₂'.segOpen p.2).Nonempty).card := by
      let e1_eq : Fin (D'.arc e₁).k ≃ Fin B₁.k := Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) hD'1)
      let e2_eq : Fin (D'.arc e₂).k ≃ Fin B₂.k := Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) hD'2)
      dsimp only [segCrossCount]
      refine Finset.card_bij (fun p _ => (τ₁ (e1_eq p.1), τ₂ (e2_eq p.2))) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rwa [← hτ1_open, ← hτ2_open, show B₁.segOpen (e1_eq p.1) = (D'.arc e₁).segOpen p.1 from hcast_open hD'1 p.1,
          show B₂.segOpen (e2_eq p.2) = (D'.arc e₂).segOpen p.2 from hcast_open hD'2 p.2]
      · intro a _ b _ h
        exact Prod.ext (e1_eq.injective (τ₁.injective (Prod.mk.inj h).1))
          (e2_eq.injective (τ₂.injective (Prod.mk.inj h).2))
      · intro q hq
        refine ⟨(e1_eq.symm (τ₁.symm q.1), e2_eq.symm (τ₂.symm q.2)), ?_,
          Prod.ext (by simp) (by simp)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have h1 : (D'.arc e₁).segOpen (e1_eq.symm (τ₁.symm q.1)) = A₁'.segOpen q.1 := by
          rw [← hcast_open hD'1, show Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) hD'1) (e1_eq.symm (τ₁.symm q.1)) = τ₁.symm q.1 from e1_eq.apply_symm_apply _,
            hτ1_open, τ₁.apply_symm_apply]
        have h2 : (D'.arc e₂).segOpen (e2_eq.symm (τ₂.symm q.2)) = A₂'.segOpen q.2 := by
          rw [← hcast_open hD'2, show Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) hD'2) (e2_eq.symm (τ₂.symm q.2)) = τ₂.symm q.2 from e2_eq.apply_symm_apply _,
            hτ2_open, τ₂.apply_symm_apply]
        rwa [h1, h2]
    rw [hcard_D', ← hCP_card]
    have hp0_mem : (G.i₁, G.i₂) ∈ CP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨G.x,
      mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩,
      mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩⟩⟩
    have hlt_erase : (CP.erase (G.i₁, G.i₂)).card < CP.card := by
      rw [Finset.card_erase_of_mem hp0_mem]; have := Finset.card_pos.mpr ⟨_, hp0_mem⟩; omega
    refine lt_of_le_of_lt ?_ hlt_erase
    refine Finset.card_le_card_of_injOn
      (fun p => if h : (A₁'.segOpen p.1 ∩ A₂'.segOpen p.2).Nonempty then
        (Classical.choose (G.mutual_cross_suffix hne12 p.1 p.2 h).2.2,
         Classical.choose (Classical.choose_spec (G.mutual_cross_suffix hne12 p.1 p.2 h).2.2))
        else (G.i₁, G.i₂)) ?_ ?_
    · intro p hp
      have hne_p : (A₁'.segOpen p.1 ∩ A₂'.segOpen p.2).Nonempty := (Finset.mem_filter.mp hp).2
      dsimp only; rw [dite_eq_left hne_p]
      have hsp := Classical.choose_spec (Classical.choose_spec (G.mutual_cross_suffix hne12 p.1 p.2 hne_p).2.2)
      exact Finset.mem_erase.mpr ⟨hsp.2.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.2.2.1⟩⟩
    · intro a ha b hb heq
      have hna : (A₁'.segOpen a.1 ∩ A₂'.segOpen a.2).Nonempty := (Finset.mem_filter.mp ha).2
      have hnb : (A₁'.segOpen b.1 ∩ A₂'.segOpen b.2).Nonempty := (Finset.mem_filter.mp hb).2
      dsimp only at heq; rw [dite_eq_left hna, dite_eq_left hnb] at heq
      have hsa := G.mutual_cross_suffix hne12 a.1 a.2 hna
      have hsb := G.mutual_cross_suffix hne12 b.1 b.2 hnb
      have hspa := Classical.choose_spec (Classical.choose_spec hsa.2.2)
      have hspb := Classical.choose_spec (Classical.choose_spec hsb.2.2)
      have h1 : (Classical.choose hsa.2.2).1 = (Classical.choose hsb.2.2).1 := congr_arg Fin.val (Prod.mk.inj heq).1
      have h2 : (Classical.choose (Classical.choose_spec hsa.2.2)).1 = (Classical.choose (Classical.choose_spec hsb.2.2)).1 :=
        congr_arg Fin.val (Prod.mk.inj heq).2
      have ha1 := hsa.1; have ha2 := hsa.2.1; have hb1 := hsb.1; have hb2 := hsb.2.1
      have hpa1 := hspa.1; have hpa2 := hspa.2.1; have hpb1 := hspb.1; have hpb2 := hspb.2.1
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · -- Crossings with any 3rd edge e₃ ∉ {e₁, e₂} do not increase!
    intro e₃ h31 h32
    let e3_eq : Fin (D'.arc e₃).k ≃ Fin (D.arc e₃).k :=
      Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) (hD'other e₃ h31 h32))
    have hD'_e1 : D'.segCrossCount e₃ e₁ =
        ∑ s₃ : Fin (D.arc e₃).k, ((Finset.univ : Finset (Fin A₁'.k)).filter fun s => ((D.arc e₃).segOpen s₃ ∩ A₁'.segOpen s).Nonempty).card := by
      have h := D'.segCrossCount_eq_sum_equiv e₃ e₁ A₁' (τ₁.symm.trans (Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) hD'1.symm)))
        (fun i => by
          dsimp only [Equiv.trans_apply]
          rw [hcast_open hD'1.symm (τ₁.symm i), hτ1_open, τ₁.apply_symm_apply])
      rw [h]; refine Finset.sum_bij (fun s₃ _ => e3_eq s₃)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => e3_eq.injective heq)
        (fun s₃ _ => ⟨e3_eq.symm s₃, Finset.mem_univ _, e3_eq.apply_symm_apply _⟩)
        (fun s₃ _ => by
          congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [show (D.arc e₃).segOpen (e3_eq s₃) = (D'.arc e₃).segOpen s₃ from hcast_open (hD'other e₃ h31 h32) s₃])
    have hD'_e2 : D'.segCrossCount e₃ e₂ =
        ∑ s₃ : Fin (D.arc e₃).k, ((Finset.univ : Finset (Fin A₂'.k)).filter fun s => ((D.arc e₃).segOpen s₃ ∩ A₂'.segOpen s).Nonempty).card := by
      have h := D'.segCrossCount_eq_sum_equiv e₃ e₂ A₂' (τ₂.symm.trans (Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) hD'2.symm)))
        (fun i => by
          dsimp only [Equiv.trans_apply]
          rw [hcast_open hD'2.symm (τ₂.symm i), hτ2_open, τ₂.apply_symm_apply])
      rw [h]; refine Finset.sum_bij (fun s₃ _ => e3_eq s₃)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => e3_eq.injective heq)
        (fun s₃ _ => ⟨e3_eq.symm s₃, Finset.mem_univ _, e3_eq.apply_symm_apply _⟩)
        (fun s₃ _ => by
          congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [show (D.arc e₃).segOpen (e3_eq s₃) = (D'.arc e₃).segOpen s₃ from hcast_open (hD'other e₃ h31 h32) s₃])
    rw [hD'_e1, hD'_e2, D.segCrossCount_eq_sum_equiv e₃ e₁ G.A₁ G.σ₁ G.hσ1_open,
      D.segCrossCount_eq_sum_equiv e₃ e₂ G.A₂ G.σ₂ G.hσ2_open, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s₃ _ => G.third_edge_seg_le hne12 e₃ h31 h32 s₃

/-- **Full Crossing Lemma for `GoodDrawing`:**
For any `GoodDrawing V H` with `6 * |V| ≤ |E|`, we have
`|E|³ / (72 * |V|²) ≤ D.ordCrossings / 2`. -/
theorem crossing_lemma {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (hE : 6 * V.card ≤ Fintype.card (CanonEdge H)) :
    ((Fintype.card (CanonEdge H) : ℝ) ^ 3) / (72 * (V.card : ℝ) ^ 2) ≤
      (D.ordCrossings : ℝ) / 2 := by
  have hmin_ex : ∃ Dstar : GoodDrawing V H, Dstar.ordCrossings ≤ D.ordCrossings ∧
      ∀ D' : GoodDrawing V H, Dstar.ordCrossings ≤ D'.ordCrossings := by
    let P : ℕ → Prop := fun m => ∃ D' : GoodDrawing V H, D'.ordCrossings = m
    have hP : ∃ m, P m := ⟨D.ordCrossings, D, rfl⟩
    obtain ⟨Dstar, hDstar⟩ := Nat.find_spec hP
    exact ⟨Dstar, hDstar ▸ Nat.find_min' hP ⟨D, rfl⟩, fun D' => hDstar ▸ Nat.find_min' hP ⟨D', rfl⟩⟩
  obtain ⟨Dstar, hle, hmin⟩ := hmin_ex
  have hno_adj : ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ → 0 < Dstar.segCrossCount e₁ e₂ →
      e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2 := by
    intro e₁ e₂ hne hpos; by_contra hadj
    have hadj' : e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 ∨ e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2 := by tauto
    obtain ⟨D', hlt⟩ := Dstar.exists_smaller_of_adj_crossing e₁ e₂ hne hpos hadj'
    have := hmin D'; omega
  have hcr := Dstar.crossing_lemma_of_no_adj hno_adj hE
  have hleR : (Dstar.ordCrossings : ℝ) ≤ (D.ordCrossings : ℝ) := by exact_mod_cast hle
  linarith

end GoodDrawing


end Erdos652
