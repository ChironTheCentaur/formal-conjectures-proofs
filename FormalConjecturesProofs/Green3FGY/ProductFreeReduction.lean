module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Franchi, W. T. Gowers, Fredy Yip,
   "Product-free subsets of $(0,1)$", arXiv:2607.06073v1, https://arxiv.org/abs/2607.06073v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import FormalConjecturesProofs.Green3FGY.Discrepancy

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Order.Compact

/-!
# Log-Exponential Product-Free Reduction, Regularity Reductions, and Positive-Triple Setup

Formalization of the $-\log$ / $\exp(-\cdot)$ correspondence between product-free subsets of
$(0, 1)$ and sum-free subsets of $(0, \infty)$, Tonelli integration by parts and the $1 / 2$
warm-up bound, the positive lower-bound gap for nonempty open sum-free sets and the exponential
$< 1 / 3$ deduction from the triple cumulative-measure inequality, inner-compact and finite
closed-interval-union regularity reductions for sum-free sets with minimum $1$, and the
positive-triple neighborhood reduction, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06073.negLogImage`,
  `Papers.arxiv_2607_06073.isMulFree_iff_isSumFree_negLogImage`,
  `Papers.arxiv_2607_06073.isOpen_negLogImage`,
  `Papers.arxiv_2607_06073.volume_real_eq_integral_exp_neg_indicator`.
* `Papers.arxiv_2607_06073.integral_Ioi_exp_neg`,
  `Papers.arxiv_2607_06073.integral_Ioi_mul_exp_neg`,
  `Papers.arxiv_2607_06073.integral_exp_neg_indicator_eq_integral_cumMeasure`,
  `Papers.arxiv_2607_06073.integral_exp_neg_cumMeasure_le_half`,
  `Papers.arxiv_2607_06073.volume_real_le_half_of_isMulFree`.
* `Papers.arxiv_2607_06073.exists_pos_forall_ge_of_isOpen_isSumFree`,
  `Papers.arxiv_2607_06073.isSumFree_union_sInf_of_isOpen`,
  `Papers.arxiv_2607_06073.cumMeasure_inv_smul`,
  `Papers.arxiv_2607_06073.isSumFree_and_isLeast_one_inv_smul`,
  `Papers.arxiv_2607_06073.integral_exp_neg_cumMeasure_le_of_triple_le`,
  `Papers.arxiv_2607_06073.integral_exp_neg_cumMeasure_lt_of_triple_le`.
* `Papers.arxiv_2607_06073.exists_isCompact_isSumFree_subset`,
  `Papers.arxiv_2607_06073.exists_isFiniteClosedIntervalUnion_isSumFree_superset`.
* `Papers.arxiv_2607_06073.exists_interval_neighborhood_of_triple_gt`.

## Source correspondence

`product_set_arxiv.tex` (`arXiv:2607.06073`):
* Product-free to sum-free $-\log$ substitution (`lines 365–367`):
  `negLogImage`, `isMulFree_iff_isSumFree_negLogImage`, `isOpen_negLogImage`,
  `volume_real_eq_integral_exp_neg_indicator`.
* Integration by parts and $1 / 2$ sum-free bound (`lines 371–374`):
  `integral_exp_neg_indicator_eq_integral_cumMeasure`, `integral_exp_neg_cumMeasure_le_half`,
  `volume_real_le_half_of_isMulFree`.
* Open sum-free positive minimum, rescaling, and exponential $< 1 / 3$ reduction
  (`lines 369, 385, 389–400`): `exists_pos_forall_ge_of_isOpen_isSumFree`,
  `isSumFree_union_sInf_of_isOpen`, `cumMeasure_inv_smul`, `isSumFree_and_isLeast_one_inv_smul`,
  `integral_exp_neg_cumMeasure_le_of_triple_le`, `integral_exp_neg_cumMeasure_lt_of_triple_le`.
* Measurable-to-compact-to-finite-interval-union reductions (`lines 369, 382, 415, 922`):
  `exists_isCompact_isSumFree_subset`, `exists_isFiniteClosedIntervalUnion_isSumFree_superset`.
* Lemma `\label{positive-triple-reduction}` (`lines 924–965`):
  `exists_interval_neighborhood_of_triple_gt`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2607_06073

private lemma continuous_cumMeasure (A : Set ℝ) : Continuous (cumMeasure A) :=
  Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun v hv ↦ by
    simpa [Real.dist_eq] using (abs_cumMeasure_sub_le A v u).trans_lt hv⟩

/-! ### Product-free to sum-free `-log` / `exp(-·)` correspondence -/

/-- Image $-\log E = \{-\log x : x \in E\}$ of a subset `E : Set ℝ` under `x ↦ -Real.log x`. -/
noncomputable def negLogImage (E : Set ℝ) : Set ℝ :=
  (fun x ↦ -Real.log x) '' E

lemma negLogImage_def (E : Set ℝ) : negLogImage E = (fun x ↦ -Real.log x) '' E := by
  rfl

@[simp, grind =]
lemma mem_negLogImage_iff {E : Set ℝ} {u : ℝ} :
    u ∈ negLogImage E ↔ ∃ x ∈ E, -Real.log x = u :=
  Iff.rfl

@[simp]
lemma negLogImage_empty : negLogImage ∅ = ∅ := by
  simp [negLogImage_def]

lemma negLogImage_mono {E₁ E₂ : Set ℝ} (h : E₁ ⊆ E₂) : negLogImage E₁ ⊆ negLogImage E₂ :=
  image_mono h

/-- If `E ⊆ (0, 1)`, then `negLogImage E ⊆ (0, ∞)`. -/
lemma negLogImage_subset_Ioi {E : Set ℝ} (hE : E ⊆ Ioo (0 : ℝ) 1) :
    negLogImage E ⊆ Ioi 0 := by
  rintro u ⟨x, hx, rfl⟩
  exact neg_pos.mpr (Real.log_neg (hE hx).1 (hE hx).2)

/-- For `E ⊆ (0, 1)`, `negLogImage E` coincides with `{u > 0 | exp(-u) ∈ E}`. -/
lemma negLogImage_eq_inter_preimage_exp_neg {E : Set ℝ} (hE : E ⊆ Ioo (0 : ℝ) 1) :
    negLogImage E = Ioi (0 : ℝ) ∩ (fun u ↦ Real.exp (-u)) ⁻¹' E := by
  ext u
  simp only [mem_negLogImage_iff, mem_inter_iff, mem_Ioi, mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨neg_pos.mpr (Real.log_neg (hE hx).1 (hE hx).2),
      by simpa [Real.exp_log (hE hx).1] using hx⟩
  · rintro ⟨hu, hexp⟩
    exact ⟨Real.exp (-u), hexp, by simp [Real.log_exp]⟩

/-- For `E ⊆ (0, 1)`, applying `u ↦ exp(-u)` to `negLogImage E` recovers `E`. -/
lemma image_exp_neg_negLogImage {E : Set ℝ} (hE : E ⊆ Ioo (0 : ℝ) 1) :
    (fun u ↦ Real.exp (-u)) '' negLogImage E = E := by
  ext x
  simp only [mem_image, mem_negLogImage_iff]
  constructor
  · rintro ⟨u, ⟨y, hy, rfl⟩, rfl⟩
    simpa [Real.exp_log (hE hy).1] using hy
  · intro hx
    exact ⟨-Real.log x, ⟨x, hx, rfl⟩, by simp [Real.exp_log (hE hx).1]⟩

/-- A subset `E ⊆ (0, 1)` is product-free if and only if `negLogImage E` is sum-free. -/
theorem isMulFree_iff_isSumFree_negLogImage {E : Set ℝ} (hE : E ⊆ Ioo (0 : ℝ) 1) :
    Set.IsMulFree E ↔ Set.IsSumFree (negLogImage E) := by
  constructor
  · intro hEmf u₁ hu₁ u₂ hu₂ hsum
    rcases hu₁ with ⟨x₁, hx₁, rfl⟩
    rcases hu₂ with ⟨x₂, hx₂, rfl⟩
    rcases hsum with ⟨x₃, hx₃, hx₃_eq⟩
    have hx₁pos : 0 < x₁ := (hE hx₁).1
    have hx₂pos : 0 < x₂ := (hE hx₂).1
    have hx₃pos : 0 < x₃ := (hE hx₃).1
    have hlog : Real.log (x₁ * x₂) = Real.log x₃ := by
      rw [Real.log_mul hx₁pos.ne' hx₂pos.ne']
      linarith
    have hmul_eq : x₁ * x₂ = x₃ := by
      have := congrArg Real.exp hlog
      rwa [Real.exp_log (mul_pos hx₁pos hx₂pos), Real.exp_log hx₃pos] at this
    exact hEmf hx₁ hx₂ (hmul_eq ▸ hx₃)
  · intro hAsf x₁ hx₁ x₂ hx₂ hprod
    have hx₁pos : 0 < x₁ := (hE hx₁).1
    have hx₂pos : 0 < x₂ := (hE hx₂).1
    have hsum_eq : -Real.log x₁ + -Real.log x₂ = -Real.log (x₁ * x₂) := by
      rw [Real.log_mul hx₁pos.ne' hx₂pos.ne']
      ring
    exact hAsf ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ (hsum_eq ▸ ⟨x₁ * x₂, hprod, rfl⟩)

/-- If `E ⊆ (0, 1)` is open, then `negLogImage E` is open. -/
theorem isOpen_negLogImage {E : Set ℝ} (hE : E ⊆ Ioo (0 : ℝ) 1) (hEo : IsOpen E) :
    IsOpen (negLogImage E) := by
  rw [negLogImage_eq_inter_preimage_exp_neg hE]
  exact isOpen_Ioi.inter (hEo.preimage (Real.continuous_exp.comp continuous_neg))

/-- If `E ⊆ (0, 1)` is measurable, then `negLogImage E` is measurable. -/
theorem measurableSet_negLogImage {E : Set ℝ} (hE : E ⊆ Ioo (0 : ℝ) 1) (hEm : MeasurableSet E) :
    MeasurableSet (negLogImage E) := by
  rw [negLogImage_eq_inter_preimage_exp_neg hE]
  exact measurableSet_Ioi.inter (hEm.preimage (Real.continuous_exp.comp continuous_neg).measurable)

/-- Substitution identity $|E| = \int_0^\infty e^{-u} \mathbf{1}_{-\log E}(u)\,du$ for any
measurable `E ⊆ (0, 1)`. -/
theorem volume_real_eq_integral_exp_neg_indicator {E : Set ℝ} (hEm : MeasurableSet E)
    (hE : E ⊆ Ioo (0 : ℝ) 1) :
    volume.real E =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (negLogImage E).indicator (fun _ ↦ (1 : ℝ)) u := by
  let A := negLogImage E
  have hAm : MeasurableSet A := measurableSet_negLogImage hE hEm
  have hAsub : A ⊆ Ioi (0 : ℝ) := negLogImage_subset_Ioi hE
  have hinj : InjOn (fun u : ℝ ↦ Real.exp (-u)) A := fun u₁ _ u₂ _ h ↦
    neg_injective (Real.exp_injective h)
  have hderiv : ∀ u ∈ A, HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) A u := by
    intro u _
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      convert (hasDerivAt_neg' u).exp using 1
      ring
    exact hd.hasDerivWithinAt
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul hAm hderiv hinj
    (fun _ : ℝ ↦ (1 : ℝ))
  rw [image_exp_neg_negLogImage hE, setIntegral_const, smul_eq_mul, mul_one] at hchg
  rw [hchg]
  have hind : (fun u : ℝ ↦ Real.exp (-u) * A.indicator (fun _ ↦ (1 : ℝ)) u) =
      A.indicator (fun u : ℝ ↦ Real.exp (-u)) := by
    ext u
    by_cases hu : u ∈ A <;> simp [hu]
  rw [hind, setIntegral_indicator hAm, inter_eq_right.mpr hAsub]
  refine setIntegral_congr_fun hAm fun u _ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, mul_one]

/-! ### Integration by parts and the `1 / 2` sum-free bound -/

/-- Evaluation $\int_0^\infty e^{-u}\,du = 1$. -/
theorem integral_Ioi_exp_neg : ∫ u in Ioi (0 : ℝ), Real.exp (-u) = 1 :=
  integral_exp_neg_Ioi_zero

private lemma hasDerivAt_neg_add_one_mul_exp_neg (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(t + 1) * Real.exp (-t)) (u * Real.exp (-u)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) u :=
    ((hasDerivAt_id' u).add_const (1 : ℝ)).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
    convert (hasDerivAt_neg' u).exp using 1
    ring
  convert h1.mul h2 using 1
  ring

private lemma tendsto_neg_add_one_mul_exp_neg_atTop :
    Tendsto (fun t : ℝ ↦ -(t + 1) * Real.exp (-t)) atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ -(t + 1) * Real.exp (-t)) =
      fun t : ℝ ↦ -(t ^ 1 * Real.exp (-t) + Real.exp (-t)) := by
    ext t; ring
  rw [heq]
  simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
    Real.tendsto_exp_neg_atTop_nhds_zero).neg

private lemma integrableOn_mul_exp_neg_Ioi :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-u)) (Ioi (0 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun u _ ↦ hasDerivAt_neg_add_one_mul_exp_neg u)
    (fun u hu ↦ mul_nonneg (mem_Ioi.mp hu).le (Real.exp_nonneg (-u)))
    tendsto_neg_add_one_mul_exp_neg_atTop

/-- Evaluation $\int_0^\infty u e^{-u}\,du = 1$. -/
theorem integral_Ioi_mul_exp_neg : ∫ u in Ioi (0 : ℝ), u * Real.exp (-u) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := (0 : ℝ))
    (fun u _ ↦ hasDerivAt_neg_add_one_mul_exp_neg u)
    (fun u hu ↦ mul_nonneg (mem_Ioi.mp hu).le (Real.exp_nonneg (-u)))
    tendsto_neg_add_one_mul_exp_neg_atTop
  simpa using h

/-- Integrability of `u ↦ exp(-u) * 1_A(u)` on `(0, ∞)` for measurable `A`. -/
theorem integrableOn_exp_neg_indicator {A : Set ℝ} (hAm : MeasurableSet A) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * A.indicator (fun _ ↦ (1 : ℝ)) u) (Ioi (0 : ℝ)) := by
  refine ((integrableOn_exp_neg_Ioi 0).indicator hAm).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  by_cases hu : u ∈ A <;> simp [hu]

/-- Integrability of `u ↦ exp(-u) * cumMeasure A u` on `(0, ∞)`. -/
theorem integrableOn_exp_neg_cumMeasure (A : Set ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * cumMeasure A u) (Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ Real.exp (-u) * cumMeasure A u)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Real.continuous_exp.comp continuous_neg).mul (continuous_cumMeasure A)).aestronglyMeasurable
  refine integrableOn_mul_exp_neg_Ioi.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
  have hle : cumMeasure A u ≤ u := by
    simpa using cumMeasure_sub_le A hu0
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (cumMeasure_nonneg A u))]
  nlinarith [Real.exp_pos (-u)]

/-- Integration-by-parts identity
$\int_0^\infty e^{-u} \mathbf{1}_A(u)\,du = \int_0^\infty e^{-u} |A \cap [0, u]|\,du$
for any measurable set `A : Set ℝ`, proved via Tonelli's theorem on `(0, ∞) × (0, ∞)`. -/
theorem integral_exp_neg_indicator_eq_integral_cumMeasure {A : Set ℝ} (hAm : MeasurableSet A) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * A.indicator (fun _ ↦ (1 : ℝ)) u =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * cumMeasure A u := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1} ∩ (univ ×ˢ A)
  have hSm : MeasurableSet S :=
    (isClosed_le continuous_snd continuous_fst).measurableSet.inter (MeasurableSet.univ.prod hAm)
  let F : ℝ → ℝ → ℝ≥0∞ := fun u t ↦
    S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1))) (u, t)
  have hFm : Measurable (Function.uncurry F) := by
    change Measurable (S.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1)))
    exact (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_neg.comp continuous_fst)).measurable).indicator hSm
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := μ) hFm.aemeasurable
  have hlhs : ∫⁻ u, ∫⁻ t, F u t ∂μ ∂μ =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) * cumMeasure A u) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hF_u : (fun t : ℝ ↦ F u t) =
        (A ∩ Iic u).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-u))) := by
      ext t
      by_cases ht : t ∈ A ∩ Iic u
      · have hmem : (u, t) ∈ S := ⟨ht.2, trivial, ht.1⟩
        simp [F, ht, hmem]
      · have hnot : (u, t) ∉ S := fun h ↦ ht ⟨h.2.2, h.1⟩
        simp [F, ht, hnot]
    rw [hF_u, lintegral_indicator (hAm.inter measurableSet_Iic), setLIntegral_const]
    have hμ_eq : μ (A ∩ Iic u) = ENNReal.ofReal (cumMeasure A u) := by
      rw [Measure.restrict_apply (hAm.inter measurableSet_Iic)]
      have hinter : (A ∩ Iic u) ∩ Ioi (0 : ℝ) = A ∩ Ioc 0 u := by
        ext t; simp [mem_Ioc, mem_Iic, mem_Ioi]; tauto
      rw [hinter, volume_inter_Ioc_eq_Icc, cumMeasure_def, measureReal_def,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp : volume (Icc 0 u) ≠ ⊤)
          (measure_mono inter_subset_right))]
    rw [hμ_eq, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hrhs : ∫⁻ t, ∫⁻ u, F u t ∂μ ∂μ =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t) * A.indicator (fun _ ↦ (1 : ℝ)) t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    by_cases htA : t ∈ A
    · have hF_t : (fun u : ℝ ↦ F u t) =
          (Ici t).indicator (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-u))) := by
        ext u
        by_cases htu : t ≤ u
        · have hmem : (u, t) ∈ S := ⟨htu, trivial, htA⟩
          simp [F, htu, hmem]
        · have hnot : (u, t) ∉ S := fun h ↦ htu h.1
          simp [F, htu, hnot]
      rw [hF_t, lintegral_indicator measurableSet_Ici]
      have hres : μ.restrict (Ici t) = volume.restrict (Ioi t) := by
        rw [Measure.restrict_restrict measurableSet_Ici,
          inter_eq_left.mpr (Ici_subset_Ioi.mpr (mem_Ioi.mp ht))]
        exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
      rw [hres, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi t)
        (Filter.Eventually.of_forall fun u ↦ Real.exp_nonneg _), integral_exp_neg_Ioi]
      simp [htA]
    · have hF_t : ∀ u : ℝ, F u t = 0 := by
        intro u
        have hnot : (u, t) ∉ S := fun h ↦ htA h.2.2
        simp [F, hnot]
      simp [hF_t, htA]
  have hint1 := integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun u ↦ mul_nonneg (Real.exp_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u))
    (integrableOn_exp_neg_indicator hAm).aestronglyMeasurable
  have hint2 := integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun u ↦ mul_nonneg (Real.exp_nonneg _) (cumMeasure_nonneg A u))
    (integrableOn_exp_neg_cumMeasure A).aestronglyMeasurable
  rw [hint1, hint2, ← hrhs, ← hswap, hlhs]

/-- Warm-up upper bound $\int_0^\infty e^{-u} |A \cap [0, u]|\,du \le 1 / 2$ for any measurable
sum-free set `A : Set ℝ`. -/
theorem integral_exp_neg_cumMeasure_le_half {A : Set ℝ} (hAm : MeasurableSet A)
    (hAsf : Set.IsSumFree A) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * cumMeasure A u ≤ 1 / 2 := by
  have hmono : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * cumMeasure A u ≤
      ∫ u in Ioi (0 : ℝ), (1 / 2 : ℝ) * (u * Real.exp (-u)) := by
    refine setIntegral_mono_on (integrableOn_exp_neg_cumMeasure A)
      (integrableOn_mul_exp_neg_Ioi.const_mul (1 / 2)) measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
    have hle : cumMeasure A u ≤ u / 2 := by
      rw [cumMeasure_def]
      exact volume_real_inter_Icc_zero_le_half_of_isSumFree hAm hAsf hu0
    nlinarith [Real.exp_pos (-u)]
  rw [integral_const_mul, integral_Ioi_mul_exp_neg, mul_one] at hmono
  exact hmono

/-- Warm-up upper bound $|E| \le 1 / 2$ for any measurable product-free subset `E ⊆ (0, 1)`. -/
theorem volume_real_le_half_of_isMulFree {E : Set ℝ} (hEm : MeasurableSet E)
    (hE : E ⊆ Ioo (0 : ℝ) 1) (hEmf : Set.IsMulFree E) :
    volume.real E ≤ 1 / 2 := by
  rw [volume_real_eq_integral_exp_neg_indicator hEm hE,
    integral_exp_neg_indicator_eq_integral_cumMeasure (measurableSet_negLogImage hE hEm)]
  exact integral_exp_neg_cumMeasure_le_half (measurableSet_negLogImage hE hEm)
    ((isMulFree_iff_isSumFree_negLogImage hE).mp hEmf)

/-! ### Open sum-free positive lower bound and exponential `< 1 / 3` reduction -/

/-- Every nonempty open sum-free subset `B ⊆ (0, ∞)` is bounded away from `0` by a positive
constant `δ > 0`. -/
theorem exists_pos_forall_ge_of_isOpen_isSumFree {B : Set ℝ} (hBpos : B ⊆ Ioi (0 : ℝ))
    (hBne : B.Nonempty) (hBo : IsOpen B) (hBsf : Set.IsSumFree B) :
    ∃ δ > 0, ∀ y ∈ B, δ ≤ y := by
  obtain ⟨x₀, hx₀⟩ := hBne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hBo x₀ hx₀
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hy0 : 0 < y := hBpos hy
  have hmem : x₀ + y ∈ B := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hy0]
    exact hlt
  exact hBsf hx₀ hy hmem

/-- Adjoining `δ := sInf B` to a nonempty open sum-free subset `B ⊆ (0, ∞)` yields a measurable
sum-free set `B ∪ {sInf B}` with positive minimum `sInf B` and identical cumulative measure. -/
theorem isSumFree_union_sInf_of_isOpen {B : Set ℝ} (hBpos : B ⊆ Ioi (0 : ℝ))
    (hBne : B.Nonempty) (hBo : IsOpen B) (hBsf : Set.IsSumFree B) :
    0 < sInf B ∧ MeasurableSet (B ∪ {sInf B}) ∧ IsLeast (B ∪ {sInf B}) (sInf B) ∧
      Set.IsSumFree (B ∪ {sInf B}) ∧ ∀ u : ℝ, cumMeasure (B ∪ {sInf B}) u = cumMeasure B u := by
  obtain ⟨δ₀, hδ₀, hBge⟩ := exists_pos_forall_ge_of_isOpen_isSumFree hBpos hBne hBo hBsf
  have hbdd : BddBelow B := ⟨δ₀, hBge⟩
  let δ := sInf B
  have hδ_pos : 0 < δ := hδ₀.trans_le (le_csInf hBne hBge)
  have hleast : IsLeast (B ∪ {δ}) δ := by
    refine ⟨Or.inr (mem_singleton δ), fun y hy ↦ ?_⟩
    rcases hy with hyB | rfl
    · exact csInf_le hbdd hyB
    · exact le_rfl
  have hsf : Set.IsSumFree (B ∪ {δ}) := by
    intro x hx y hy hxy
    have hz_gt : δ < x + y := by linarith [hleast.2 hx, hleast.2 hy]
    have hzB : x + y ∈ B := by
      rcases hxy with hz | hz_eq
      · exact hz
      · exfalso; rw [mem_singleton_iff] at hz_eq; linarith
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hBo (x + y) hzB
    rcases hx with hxB | rfl
    · rcases hy with hyB | rfl
      · exact hBsf hxB hyB hzB
      · obtain ⟨y', hy'B, hy'lt⟩ := exists_lt_of_csInf_lt hBne (by linarith : δ < δ + r)
        have hmem : x + y' ∈ B := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show (x + y') - (x + δ) = y' - δ by ring,
            abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd hy'B))]
          linarith)
        exact hBsf hxB hy'B hmem
    · rcases hy with hyB | rfl
      · obtain ⟨x', hx'B, hx'lt⟩ := exists_lt_of_csInf_lt hBne (by linarith : δ < δ + r)
        have hmem : x' + y ∈ B := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show (x' + y) - (δ + y) = x' - δ by ring,
            abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd hx'B))]
          linarith)
        exact hBsf hx'B hyB hmem
      · obtain ⟨x', hx'B, hx'lt⟩ := exists_lt_of_csInf_lt hBne (by linarith : δ < δ + r / 2)
        have hmem : x' + x' ∈ B := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show (x' + x') - (δ + δ) = 2 * (x' - δ) by ring,
            abs_of_nonneg (by linarith [csInf_le hbdd hx'B])]
          linarith)
        exact hBsf hx'B hx'B hmem
  have hcum : ∀ u : ℝ, cumMeasure (B ∪ {δ}) u = cumMeasure B u := by
    intro u
    rw [cumMeasure_def, cumMeasure_def]
    have hsdiff : ((B ∪ {δ}) ∩ Icc 0 u) \ (B ∩ Icc 0 u) ⊆ {δ} := by
      intro x ⟨⟨hxBδ, hxI⟩, hnot⟩
      rcases hxBδ with hxB | hxδ
      · exact False.elim (hnot ⟨hxB, hxI⟩)
      · exact hxδ
    have hle1 : volume (B ∩ Icc 0 u) ≤ volume ((B ∪ {δ}) ∩ Icc 0 u) :=
      measure_mono (inter_subset_inter_left _ subset_union_left)
    have hle2 : volume ((B ∪ {δ}) ∩ Icc 0 u) ≤ volume (B ∩ Icc 0 u) := by
      calc
        volume ((B ∪ {δ}) ∩ Icc 0 u) ≤ volume ((B ∩ Icc 0 u) ∪ {δ}) :=
          measure_mono fun x hx ↦ by
            by_cases h : x ∈ B ∩ Icc 0 u
            · exact Or.inl h
            · exact Or.inr (hsdiff ⟨hx, h⟩)
        _ ≤ volume (B ∩ Icc 0 u) + volume ({δ} : Set ℝ) := measure_union_le _ _
        _ = volume (B ∩ Icc 0 u) := by simp
    simp only [measureReal_def, le_antisymm hle2 hle1]
  exact ⟨hδ_pos, hBo.measurableSet.union (measurableSet_singleton δ), hleast, hsf, hcum⟩

/-- Rescaling identity `cumMeasure (δ⁻¹ • A) v = δ⁻¹ * cumMeasure A (δ * v)` for `δ > 0`. -/
lemma cumMeasure_inv_smul {A : Set ℝ} {δ : ℝ} (hδ : 0 < δ) (v : ℝ) :
    cumMeasure (δ⁻¹ • A) v = δ⁻¹ * cumMeasure A (δ * v) := by
  have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ
  have heq : (δ⁻¹ • A) ∩ Icc 0 v = δ⁻¹ • (A ∩ Icc 0 (δ * v)) := by
    ext y
    simp only [mem_inter_iff, mem_smul_set, smul_eq_mul, mem_Icc]
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hy0, hyv⟩
      refine ⟨x, ⟨hxA, ?_, ?_⟩, rfl⟩
      · exact nonneg_of_mul_nonneg_right hy0 hδinv
      · have := mul_le_mul_of_nonneg_left hyv hδ.le
        rwa [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at this
    · rintro ⟨x, ⟨hxA, hx0, hxv⟩, rfl⟩
      refine ⟨⟨x, hxA, rfl⟩, mul_nonneg hδinv.le hx0, ?_⟩
      have := mul_le_mul_of_nonneg_left hxv hδinv.le
      rwa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at this
  rw [cumMeasure_def, cumMeasure_def, heq, measureReal_def,
    Measure.addHaar_smul_of_nonneg volume hδinv.le, ENNReal.toReal_mul]
  simp [hδinv.le, ← measureReal_def]

/-- Positive rescaling preserves sum-freeness and normalizes minimum `δ > 0` to `1`. -/
lemma isSumFree_and_isLeast_one_inv_smul {A : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A δ) :
    Set.IsSumFree (δ⁻¹ • A) ∧ IsLeast (δ⁻¹ • A) 1 := by
  refine ⟨fun x hx y hy hxy ↦ ?_, ⟨⟨δ, hmin.1, inv_mul_cancel₀ hδ.ne'⟩, ?_⟩⟩
  · rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩
    rcases hxy with ⟨z₀, hz₀, hz_eq⟩
    simp only [smul_eq_mul] at hz_eq ⊢
    have hsum : x₀ + y₀ = z₀ := by
      have := congrArg (δ * ·) hz_eq
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul,
        one_mul, one_mul] at this
      exact this.symm
    exact hAsf hx₀ hy₀ (hsum ▸ hz₀)
  · rintro _ ⟨x, hxA, rfl⟩
    simp only [smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (hmin.2 hxA) (inv_nonneg.mpr hδ.le)
    rwa [inv_mul_cancel₀ hδ.ne'] at this

private lemma image_add_right_Ioi_zero (δ : ℝ) :
    (fun v : ℝ ↦ v + δ) '' Ioi (0 : ℝ) = Ioi δ := by
  ext u
  simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨v, hv, heq⟩ ↦ by linarith, fun hu ↦ ⟨u - δ, by linarith, by ring⟩⟩

private lemma integrableOn_and_integral_exp_neg_cumMeasure_sub (A : Set ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * cumMeasure A (u - δ)) (Ioi (0 : ℝ)) ∧
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * cumMeasure A (u - δ) =
        Real.exp (-δ) * ∫ v in Ioi (0 : ℝ), Real.exp (-v) * cumMeasure A v := by
  have hinj : InjOn (fun v : ℝ ↦ v + δ) (Ioi (0 : ℝ)) := fun v₁ _ v₂ _ h ↦ by linarith
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ t + δ) 1 (Ioi (0 : ℝ)) v :=
    fun v _ ↦ ((hasDerivAt_id' v).add_const δ).hasDerivWithinAt
  have hcomp_eq : (fun v : ℝ ↦ |(1 : ℝ)| • (Real.exp (-(v + δ)) * cumMeasure A (v + δ - δ))) =
      fun v : ℝ ↦ Real.exp (-δ) * (Real.exp (-v) * cumMeasure A v) := by
    ext v
    simp only [abs_one, one_smul, add_sub_cancel_right]
    rw [show -(v + δ) = -δ + -v by ring, Real.exp_add]
    ring
  have hint_Ioi_δ :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * cumMeasure A (u - δ)) (Ioi δ) := by
    rw [← image_add_right_Ioi_zero δ,
      MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv
        hinj, hcomp_eq]
    exact (integrableOn_exp_neg_cumMeasure A).const_mul (Real.exp (-δ))
  have hint_Ioc :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * cumMeasure A (u - δ)) (Ioc 0 δ) := by
    refine (integrableOn_zero (s := Ioc 0 δ)).congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    simp [cumMeasure_of_nonpos A (sub_nonpos.mpr hu.2)]
  have hunion : Ioc (0 : ℝ) δ ∪ Ioi δ = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hδ.le
  have hdisj : Disjoint (Ioc (0 : ℝ) δ) (Ioi δ) :=
    disjoint_left.mpr fun u hu1 hu2 ↦ hu1.2.not_gt hu2
  have hint_all :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * cumMeasure A (u - δ)) (Ioi (0 : ℝ)) := by
    rw [← hunion]
    exact hint_Ioc.union hint_Ioi_δ
  refine ⟨hint_all, ?_⟩
  have hsplit : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * cumMeasure A (u - δ) =
      ∫ u in Ioi δ, Real.exp (-u) * cumMeasure A (u - δ) := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi_δ]
    have hint0 : ∫ u in Ioc (0 : ℝ) δ, Real.exp (-u) * cumMeasure A (u - δ) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      simp [cumMeasure_of_nonpos A (sub_nonpos.mpr hu.2)]
    rw [hint0, zero_add]
  rw [hsplit, ← image_add_right_Ioi_zero δ,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    hcomp_eq, integral_const_mul]

private lemma integrableOn_and_integral_exp_neg_cumMeasure_add {A : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ x ∈ A, δ ≤ x) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * cumMeasure A (u + δ)) (Ioi (0 : ℝ)) ∧
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * cumMeasure A (u + δ) =
        Real.exp δ * ∫ v in Ioi (0 : ℝ), Real.exp (-v) * cumMeasure A v := by
  have hinj : InjOn (fun u : ℝ ↦ u + δ) (Ioi (0 : ℝ)) := fun u₁ _ u₂ _ h ↦ by linarith
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ t + δ) 1 (Ioi (0 : ℝ)) u :=
    fun u _ ↦ ((hasDerivAt_id' u).add_const δ).hasDerivWithinAt
  let g : ℝ → ℝ := fun v ↦ Real.exp δ * (Real.exp (-v) * cumMeasure A v)
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_cumMeasure A).const_mul (Real.exp δ)
  have hg_comp : (fun u : ℝ ↦ |(1 : ℝ)| • g (u + δ)) =
      fun u : ℝ ↦ Real.exp (-u) * cumMeasure A (u + δ) := by
    ext u
    simp only [g, abs_one, one_smul]
    rw [← mul_assoc, ← Real.exp_add, show δ + -(u + δ) = -u by ring]
  have hg_int_δ : IntegrableOn g (Ioi δ) := hg_int.mono_set (Ioi_subset_Ioi hδ.le)
  have hint_all :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * cumMeasure A (u + δ)) (Ioi (0 : ℝ)) := by
    rw [← hg_comp]
    exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv hinj g).mp (by rwa [image_add_right_Ioi_zero δ])
  refine ⟨hint_all, ?_⟩
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    g
  rw [image_add_right_Ioi_zero δ, hg_comp] at hchg
  rw [← hchg]
  have hunion : Ioc (0 : ℝ) δ ∪ Ioi δ = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hδ.le
  have hdisj : Disjoint (Ioc (0 : ℝ) δ) (Ioi δ) :=
    disjoint_left.mpr fun v hv1 hv2 ↦ hv1.2.not_gt hv2
  have hg_int_Ioc : IntegrableOn g (Ioc 0 δ) := hg_int.mono_set Ioc_subset_Ioi_self
  have hg0 : ∫ v in Ioc (0 : ℝ) δ, g v = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
    simp [g, cumMeasure_eq_zero_of_forall_ge hδ.le hmin hv.2]
  have hsplit : ∫ v in Ioi (0 : ℝ), g v = ∫ v in Ioi δ, g v := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hg_int_Ioc hg_int_δ, hg0, zero_add]
  rw [← hsplit]
  exact integral_const_mul (Real.exp δ) _

/-- Exponential triple-sum bound: if `δ > 0`, `∀ x ∈ A, δ ≤ x`, and
`cumMeasure A (u - δ) + cumMeasure A u + cumMeasure A (u + δ) ≤ u` for all `u ≥ 0`, then
`(exp(-δ) + 1 + exp δ) * ∫_{u > 0} exp(-u) * cumMeasure A u ≤ 1`. -/
theorem integral_exp_neg_cumMeasure_le_of_triple_le {A : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ x ∈ A, δ ≤ x)
    (htriple : ∀ u : ℝ, 0 ≤ u →
      cumMeasure A (u - δ) + cumMeasure A u + cumMeasure A (u + δ) ≤ u) :
    (Real.exp (-δ) + 1 + Real.exp δ) *
        (∫ u in Ioi (0 : ℝ), Real.exp (-u) * cumMeasure A u) ≤ 1 := by
  obtain ⟨hint_sub, heq_sub⟩ := integrableOn_and_integral_exp_neg_cumMeasure_sub A hδ
  obtain ⟨hint_add, heq_add⟩ := integrableOn_and_integral_exp_neg_cumMeasure_add hδ hmin
  have hint_mid := integrableOn_exp_neg_cumMeasure A
  have hsum_eq : (Real.exp (-δ) + 1 + Real.exp δ) *
      (∫ u in Ioi (0 : ℝ), Real.exp (-u) * cumMeasure A u) =
      ∫ u in Ioi (0 : ℝ),
        ((Real.exp (-u) * cumMeasure A (u - δ) + Real.exp (-u) * cumMeasure A u) +
          Real.exp (-u) * cumMeasure A (u + δ)) := by
    have hadd1 := integral_add (hint_sub.add hint_mid) hint_add
    have hadd2 := integral_add hint_sub hint_mid
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, heq_sub, heq_add]
    ring
  rw [hsum_eq, ← integral_Ioi_mul_exp_neg]
  refine setIntegral_mono_on ((hint_sub.add hint_mid).add hint_add) integrableOn_mul_exp_neg_Ioi
    measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
  have ht := htriple u hu0
  have hexp : 0 ≤ Real.exp (-u) := Real.exp_nonneg _
  calc
    (Real.exp (-u) * cumMeasure A (u - δ) + Real.exp (-u) * cumMeasure A u) +
        Real.exp (-u) * cumMeasure A (u + δ) =
        Real.exp (-u) * (cumMeasure A (u - δ) + cumMeasure A u + cumMeasure A (u + δ)) := by ring
    _ ≤ Real.exp (-u) * u := mul_le_mul_of_nonneg_left ht hexp
    _ = u * Real.exp (-u) := mul_comm _ _

/-- Strict `< 1 / 3` bound on $\int_0^\infty e^{-u} |A \cap [0, u]|\,du$ from `δ > 0`,
`∀ x ∈ A, δ ≤ x`, and the triple cumulative-measure inequality. -/
theorem integral_exp_neg_cumMeasure_lt_of_triple_le {A : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ x ∈ A, δ ≤ x)
    (htriple : ∀ u : ℝ, 0 ≤ u →
      cumMeasure A (u - δ) + cumMeasure A u + cumMeasure A (u + δ) ≤ u) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * cumMeasure A u < 1 / 3 := by
  let I := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * cumMeasure A u
  have hI_nonneg : 0 ≤ I :=
    setIntegral_nonneg measurableSet_Ioi fun u _ ↦
      mul_nonneg (Real.exp_nonneg _) (cumMeasure_nonneg A u)
  rcases eq_or_lt_of_le hI_nonneg with hI0 | hI_pos
  · change I < 1 / 3
    linarith
  · have hprod_le := integral_exp_neg_cumMeasure_le_of_triple_le hδ hmin htriple
    change (Real.exp (-δ) + 1 + Real.exp δ) * I ≤ 1 at hprod_le
    have hexp_gt_one : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ
    have hcosh : 3 < Real.exp (-δ) + 1 + Real.exp δ := by
      have hsq : 0 < Real.exp (-δ) * (Real.exp δ - 1) ^ 2 :=
        mul_pos (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr hexp_gt_one))
      have hid : Real.exp (-δ) + 1 + Real.exp δ - 3 =
          Real.exp (-δ) * (Real.exp δ - 1) ^ 2 := by
        have hmul : Real.exp (-δ) * Real.exp δ = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc
          Real.exp (-δ) + 1 + Real.exp δ - 3 =
              Real.exp (-δ) + (Real.exp (-δ) * Real.exp δ) * Real.exp δ -
                2 * (Real.exp (-δ) * Real.exp δ) := by
            rw [hmul]; ring
          _ = Real.exp (-δ) * (Real.exp δ - 1) ^ 2 := by ring
      linarith
    have hstrict : 3 * I < (Real.exp (-δ) + 1 + Real.exp δ) * I :=
      mul_lt_mul_of_pos_right hcosh hI_pos
    change I < 1 / 3
    linarith

/-! ### Sum-free regularity reductions -/

/-- Inner compact regularity reduction: any measurable sum-free set `A` with minimum `1` admits,
for any `R : ℝ` and `ε > 0`, a compact sum-free subset `K ⊆ A` with minimum `1` satisfying
`cumMeasure A w - ε ≤ cumMeasure K w` uniformly on `[0, R]`. -/
theorem exists_isCompact_isSumFree_subset {A : Set ℝ} (hAm : MeasurableSet A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set ℝ, K ⊆ A ∧ IsCompact K ∧ Set.IsSumFree K ∧ IsLeast K 1 ∧
      ∀ w ∈ Icc (0 : ℝ) R, cumMeasure A w - ε ≤ cumMeasure K w := by
  let A₀ := A ∩ Icc 0 R
  have hA₀m : MeasurableSet A₀ := hAm.inter measurableSet_Icc
  have hA₀fin : volume A₀ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc (0 : ℝ) R) ≠ ⊤) (measure_mono inter_subset_right)
  obtain ⟨K₀, hK₀sub, hK₀c, hK₀diff⟩ :=
    hA₀m.exists_isCompact_sdiff_lt hA₀fin (ENNReal.ofReal_pos.mpr hε).ne'
  let K : Set ℝ := K₀ ∪ {1}
  have hKsub : K ⊆ A :=
    union_subset (hK₀sub.trans inter_subset_left) (singleton_subset_iff.mpr hmin.1)
  have hKc : IsCompact K := hK₀c.union isCompact_singleton
  have hKsf : Set.IsSumFree K := fun _ hx _ hy hxy ↦ hAsf (hKsub hx) (hKsub hy) (hKsub hxy)
  have hKmin : IsLeast K 1 :=
    ⟨Or.inr (mem_singleton 1), fun x hx ↦ hmin.2 (hKsub hx)⟩
  refine ⟨K, hKsub, hKc, hKsf, hKmin, fun w hw ↦ ?_⟩
  have hcov : A ∩ Icc 0 w ⊆ (K ∩ Icc 0 w) ∪ (A₀ \ K₀) := by
    intro x ⟨hxA, hx0, hxw⟩
    by_cases hxK₀ : x ∈ K₀
    · exact Or.inl ⟨Or.inl hxK₀, hx0, hxw⟩
    · exact Or.inr ⟨⟨hxA, hx0, hxw.trans hw.2⟩, hxK₀⟩
  have hfin1 : volume (K ∩ Icc 0 w) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc 0 w) ≠ ⊤) (measure_mono inter_subset_right)
  have hfin2 : volume (A₀ \ K₀) ≠ ⊤ :=
    ne_top_of_le_ne_top hA₀fin (measure_mono sdiff_subset)
  have hm := (measureReal_mono hcov ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hfin1.lt_top, hfin2.lt_top⟩)).ne).trans (measureReal_union_le _ _)
  have hdiff_lt : volume.real (A₀ \ K₀) < ε := by
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_of_lt_ofReal hK₀diff)
  rw [cumMeasure_def, cumMeasure_def]
  linarith

/-- Outer finite-closed-interval-union regularity reduction: any compact sum-free set `K` with
minimum `1` admits, for any `ε > 0`, a sum-free finite union of closed intervals `F ⊇ K` with
minimum `1` and `volume.real (F \ K) < ε`. -/
theorem exists_isFiniteClosedIntervalUnion_isSumFree_superset {K : Set ℝ} (hKc : IsCompact K)
    (hKsf : Set.IsSumFree K) (hmin : IsLeast K 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set ℝ, K ⊆ F ∧ IsFiniteClosedIntervalUnion F ∧ Set.IsSumFree F ∧ IsLeast F 1 ∧
      volume.real (F \ K) < ε := by
  classical
  let K₃ : Set (ℝ × ℝ × ℝ) := K ×ˢ (K ×ˢ K)
  have hK₃c : IsCompact K₃ := hKc.prod (hKc.prod hKc)
  have hK₃ne : K₃.Nonempty := ⟨(1, 1, 1), hmin.1, hmin.1, hmin.1⟩
  let g : ℝ × ℝ × ℝ → ℝ := fun p ↦ |p.1 + p.2.1 - p.2.2|
  have hg_cont : Continuous g := by fun_prop
  obtain ⟨p₀, hp₀K, hp₀min⟩ := hK₃c.exists_isMinOn hK₃ne hg_cont.continuousOn
  let η : ℝ := g p₀
  have hη_pos : 0 < η := by
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
    exact hKsf hp₀K.1 hp₀K.2.1 (heq ▸ hp₀K.2.2)
  have hη_le : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, η ≤ |a + b - c| :=
    fun a ha b hb c hc ↦ isMinOn_iff.mp hp₀min (a, b, c) ⟨ha, hb, hc⟩
  have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  obtain ⟨U, hKU, hUo, hUlt, hUdiff⟩ :=
    hKc.isClosed.measurableSet.exists_isOpen_sdiff_lt hKfin (ENNReal.ofReal_pos.mpr hε).ne'
  have hex_rad : ∀ y : ℝ, ∃ d : ℝ, 0 < d ∧ d ≤ η / 4 ∧ (y ∈ K → Icc (y - d) (y + d) ⊆ U) := by
    intro y
    by_cases hy : y ∈ K
    · obtain ⟨d₀, hd₀, hball⟩ := Metric.isOpen_iff.mp hUo y (hKU hy)
      let d := min (d₀ / 2) (η / 4)
      refine ⟨d, by positivity, min_le_right _ _, fun _ x hx ↦ hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : |x - y| ≤ d := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      linarith [min_le_left (d₀ / 2) (η / 4)]
    · exact ⟨η / 4, by positivity, le_rfl, fun hyK ↦ False.elim (hy hyK)⟩
  let r : ℝ → ℝ := fun y ↦ (hex_rad y).choose
  have hr_spec : ∀ y : ℝ, 0 < r y ∧ r y ≤ η / 4 ∧ (y ∈ K → Icc (y - r y) (y + r y) ⊆ U) :=
    fun y ↦ (hex_rad y).choose_spec
  have hcov_open : K ⊆ ⋃ y ∈ K, Ioo (y - r y) (y + r y) := by
    intro x hx
    have hrx : 0 < r x := (hr_spec x).1
    exact mem_biUnion hx ⟨by linarith, by linarith⟩
  obtain ⟨t, htK, htfin, htcov⟩ :=
    hKc.elim_finite_subcover_image (fun y _ ↦ isOpen_Ioo) hcov_open
  let S : Finset ℝ := insert 1 htfin.toFinset
  have hSK : ∀ y ∈ S, y ∈ K := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hmin.1
    · exact htK (htfin.mem_toFinset.mp hy')
  let F : Set ℝ := ⋃ y ∈ S, Icc (max 1 (y - r y)) (y + r y)
  have hKF : K ⊆ F := by
    intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (htcov hx)
    have hyS : y ∈ S := Finset.mem_insert_of_mem (htfin.mem_toFinset.mpr hyt)
    exact mem_biUnion hyS ⟨max_le (hmin.2 hx) hxy.1.le, hxy.2.le⟩
  have hFfin : IsFiniteClosedIntervalUnion F := by
    rw [isFiniteClosedIntervalUnion_iff]
    refine ⟨S.image fun y ↦ (max 1 (y - r y), y + r y), ?_, ?_⟩
    · intro p hp
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hp
      have hyK := hSK y hyS
      have hy1 : 1 ≤ y := hmin.2 hyK
      have hry : 0 < r y := (hr_spec y).1
      exact max_le (by linarith) (by linarith)
    · ext x
      simp only [F, mem_iUnion, Finset.mem_image]
      exact ⟨fun ⟨y, hyS, hx⟩ ↦ ⟨(max 1 (y - r y), y + r y), ⟨y, hyS, rfl⟩, hx⟩,
        fun ⟨_, ⟨y, hyS, rfl⟩, hx⟩ ↦ ⟨y, hyS, hx⟩⟩
  have hFsf : Set.IsSumFree F := by
    intro x₁ hx₁ x₂ hx₂ hx₃
    obtain ⟨y₁, hy₁S, hx₁I⟩ := mem_iUnion₂.mp hx₁
    obtain ⟨y₂, hy₂S, hx₂I⟩ := mem_iUnion₂.mp hx₂
    obtain ⟨y₃, hy₃S, hx₃I⟩ := mem_iUnion₂.mp hx₃
    have hb₁ : |x₁ - y₁| ≤ η / 4 := by
      have := (hr_spec y₁).2.1
      exact abs_le.mpr ⟨by linarith [le_max_right 1 (y₁ - r y₁), hx₁I.1], by linarith [hx₁I.2]⟩
    have hb₂ : |x₂ - y₂| ≤ η / 4 := by
      have := (hr_spec y₂).2.1
      exact abs_le.mpr ⟨by linarith [le_max_right 1 (y₂ - r y₂), hx₂I.1], by linarith [hx₂I.2]⟩
    have hb₃ : |(x₁ + x₂) - y₃| ≤ η / 4 := by
      have := (hr_spec y₃).2.1
      exact abs_le.mpr ⟨by linarith [le_max_right 1 (y₃ - r y₃), hx₃I.1], by linarith [hx₃I.2]⟩
    have htri : |y₁ + y₂ - y₃| ≤ |x₁ - y₁| + |x₂ - y₂| + |(x₁ + x₂) - y₃| := by
      have heq : y₁ + y₂ - y₃ = -(x₁ - y₁) + -(x₂ - y₂) + ((x₁ + x₂) - y₃) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by
        have h12 := abs_add_le (-(x₁ - y₁)) (-(x₂ - y₂))
        rw [abs_neg, abs_neg] at h12
        linarith)
    linarith [hη_le y₁ (hSK y₁ hy₁S) y₂ (hSK y₂ hy₂S) y₃ (hSK y₃ hy₃S)]
  have hFmin : IsLeast F 1 := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have h1S : (1 : ℝ) ∈ S := Finset.mem_insert_self 1 _
      have hr1 : 0 < r 1 := (hr_spec 1).1
      exact mem_biUnion h1S ⟨max_le le_rfl (by linarith), by linarith⟩
    · obtain ⟨y, _, hxI⟩ := mem_iUnion₂.mp hx
      exact (le_max_left 1 (y - r y)).trans hxI.1
  have hFU : F ⊆ U := by
    intro x hx
    obtain ⟨y, hyS, hxI⟩ := mem_iUnion₂.mp hx
    exact (hr_spec y).2.2 (hSK y hyS) ⟨(le_max_right 1 (y - r y)).trans hxI.1, hxI.2⟩
  have hvol_lt : volume.real (F \ K) < ε := by
    have hfinU : volume (U \ K) ≠ ⊤ := ne_top_of_le_ne_top hUlt.ne (measure_mono sdiff_subset)
    have hle := measureReal_mono (sdiff_subset_sdiff hFU Subset.rfl) hfinU
    have hlt : volume.real (U \ K) < ε := by
      rw [measureReal_def]
      exact ENNReal.toReal_lt_of_lt_ofReal hUdiff
    exact hle.trans_lt hlt
  exact ⟨F, hKF, hFfin, hFsf, hFmin, hvol_lt⟩

/-! ### Positive-triple neighborhood reduction -/

private lemma exists_Ioo_disjoint_of_lt (F : ℝ → ℝ) (B : Finset ℝ) :
    ∀ {a b : ℝ}, a < b → F a < F b →
      ∃ u₀ u₁ : ℝ, a ≤ u₀ ∧ u₀ < u₁ ∧ u₁ ≤ b ∧ F u₀ < F u₁ ∧ ∀ t ∈ B, t ∉ Ioo u₀ u₁ := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    intro a b hab hFab
    exact ⟨a, b, le_rfl, hab, le_rfl, hFab, by simp⟩
  | insert c B _ ih =>
    intro a b hab hFab
    obtain ⟨u₀, u₁, hau₀, hu₀u₁, hu₁b, hFu, hdisj⟩ := ih hab hFab
    by_cases hc : c ∈ Ioo u₀ u₁
    · by_cases hFc : F u₀ < F c
      · refine ⟨u₀, c, hau₀, hc.1, hc.2.le.trans hu₁b, hFc, fun t ht hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | htB
        · exact hmem.2.false
        · exact hdisj t htB ⟨hmem.1, hmem.2.trans hc.2⟩
      · have hFc' : F c < F u₁ := lt_of_le_of_lt (not_lt.mp hFc) hFu
        refine ⟨c, u₁, hau₀.trans hc.1.le, hc.2, hu₁b, hFc', fun t ht hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | htB
        · exact hmem.1.false
        · exact hdisj t htB ⟨hc.1.trans hmem.1, hmem.2⟩
    · refine ⟨u₀, u₁, hau₀, hu₀u₁, hu₁b, hFu, fun t ht hmem ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | htB
      · exact hc hmem
      · exact hdisj t htB hmem

private lemma subset_or_cumMeasure_sub_eq_zero_of_no_endpoints {A : Set ℝ} {S : Finset (ℝ × ℝ)}
    (hAeq : A = ⋃ p ∈ S, Icc p.1 p.2) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hno : ∀ p ∈ S, p.1 ∉ Ioo a b ∧ p.2 ∉ Ioo a b) :
    Icc a b ⊆ A ∨ cumMeasure A b - cumMeasure A a = 0 := by
  by_cases hex : ∃ p ∈ S, (Ioo a b ∩ Icc p.1 p.2).Nonempty
  · left
    obtain ⟨p, hpS, w, hwab, hwp⟩ := hex
    have hp1 : p.1 ≤ a := by
      by_contra hlt
      exact (hno p hpS).1 ⟨not_le.mp hlt, hwp.1.trans_lt hwab.2⟩
    have hp2 : b ≤ p.2 := by
      by_contra hlt
      exact (hno p hpS).2 ⟨hwab.1.trans_le hwp.2, not_le.mp hlt⟩
    rw [hAeq]
    exact fun x hx ↦ mem_biUnion hpS ⟨hp1.trans hx.1, hx.2.trans hp2⟩
  · right
    push Not at hex
    have hsub : A ∩ Icc a b ⊆ {a} ∪ {b} := by
      intro x ⟨hxA, hxab⟩
      rcases eq_or_lt_of_le hxab.1 with rfl | hax
      · exact Or.inl (mem_singleton _)
      · rcases eq_or_lt_of_le hxab.2 with rfl | hxb
        · exact Or.inr (mem_singleton x)
        · rw [hAeq] at hxA
          obtain ⟨p, hpS, hxp⟩ := mem_iUnion₂.mp hxA
          exact False.elim (notMem_empty x (hex p hpS ▸ ⟨⟨hax, hxb⟩, hxp⟩))
    have hnull : volume (A ∩ Icc a b) = 0 :=
      measure_mono_null hsub (measure_union_null (measure_singleton a) (measure_singleton b))
    rw [cumMeasure_sub_eq_volume_real_inter_Icc A ha hab.le, measureReal_def, hnull,
      ENNReal.toReal_zero]

/-- If `A` is a sum-free finite union of closed intervals with minimum `1` and there exists
`z ≥ 1` with `z < cumMeasure A (z - 1) + cumMeasure A z + cumMeasure A (z + 1)`, then there exist
`x ≥ 1` and `ε > 0` such that the strict inequality persists on `[x - ε, x + ε]` and both
`[x - 1 - ε, x - 1 + ε]` and `[x + 1 - ε, x + 1 + ε]` are contained in `A`. -/
theorem exists_interval_neighborhood_of_triple_gt {A : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1)
    {z : ℝ} (hz : 1 ≤ z)
    (hgt : z < cumMeasure A (z - 1) + cumMeasure A z + cumMeasure A (z + 1)) :
    ∃ x ε : ℝ, 1 ≤ x ∧ 0 < ε ∧
      (∀ y ∈ Icc (x - ε) (x + ε),
        y < cumMeasure A (y - 1) + cumMeasure A y + cumMeasure A (y + 1)) ∧
      Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A := by
  classical
  let H : ℝ → ℝ := fun u ↦ cumMeasure A (u - 1) + cumMeasure A u + cumMeasure A (u + 1) - u
  have hH_cont : Continuous H := by
    have hc := continuous_cumMeasure A
    exact (((hc.comp (continuous_id.sub continuous_const)).add hc).add
      (hc.comp (continuous_id.add continuous_const))).sub continuous_id
  have hH1 : H 1 ≤ 0 := by
    have hf0 : cumMeasure A (1 - 1) = 0 := by simp
    have hf1 : cumMeasure A 1 = 0 :=
      cumMeasure_eq_zero_of_forall_ge zero_le_one (fun t ht ↦ hmin.2 ht) le_rfl
    have hf2 : cumMeasure A (1 + 1) ≤ 1 := by
      have heq := cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one
        (fun t ht ↦ hmin.2 ht) (by norm_num : (1 : ℝ) ≤ 1 + 1)
      have hle := volume_real_inter_Icc_le A (by norm_num : (1 : ℝ) ≤ 1 + 1)
      linarith
    dsimp only [H]
    linarith
  have hHz : 0 < H z := sub_pos.mpr hgt
  let Z : Set ℝ := Icc 1 z ∩ {r : ℝ | H r ≤ 0}
  have hZne : Z.Nonempty := ⟨1, ⟨le_rfl, hz⟩, hH1⟩
  have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_le hH_cont continuous_const)
  have hZbdd : BddAbove Z := ⟨z, fun _ hr ↦ hr.1.2⟩
  let α : ℝ := sSup Z
  have hαZ : α ∈ Z := hZc.csSup_mem hZne hZbdd
  have h1α : 1 ≤ α := hαZ.1.1
  have hαz_le : α ≤ z := hαZ.1.2
  have hHα : H α ≤ 0 := hαZ.2
  have hαz : α < z := lt_of_le_of_ne hαz_le fun heq ↦ by
    rw [heq] at hHα
    linarith
  have hH_pos : ∀ y ∈ Ioc α z, 0 < H y := by
    intro y hy
    by_contra hle
    have hyZ : y ∈ Z := ⟨⟨h1α.trans hy.1.le, hy.2⟩, not_lt.mp hle⟩
    exact hy.1.not_ge (le_csSup hZbdd hyZ)
  obtain ⟨S, _, hAeq⟩ := isFiniteClosedIntervalUnion_iff.mp hA
  let B : Finset ℝ := S.biUnion fun p ↦ {p.1 - 1, p.2 - 1, p.1, p.2, p.1 + 1, p.2 + 1}
  obtain ⟨u₀, u₁, hαu₀, hu₀u₁, hu₁z, hHu, hBdisj⟩ :=
    exists_Ioo_disjoint_of_lt H B hαz (hHα.trans_lt hHz)
  have h1u₀ : 1 ≤ u₀ := h1α.trans hαu₀
  have hno_sub : ∀ p ∈ S, p.1 ∉ Ioo (u₀ - 1) (u₁ - 1) ∧ p.2 ∉ Ioo (u₀ - 1) (u₁ - 1) := by
    intro p hp
    refine ⟨fun h ↦ hBdisj (p.1 + 1) ?_ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ hBdisj (p.2 + 1) ?_ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
  have hno_mid : ∀ p ∈ S, p.1 ∉ Ioo u₀ u₁ ∧ p.2 ∉ Ioo u₀ u₁ := by
    intro p hp
    refine ⟨hBdisj p.1 (Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩),
      hBdisj p.2 (Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩)⟩
  have hno_add : ∀ p ∈ S, p.1 ∉ Ioo (u₀ + 1) (u₁ + 1) ∧ p.2 ∉ Ioo (u₀ + 1) (u₁ + 1) := by
    intro p hp
    refine ⟨fun h ↦ hBdisj (p.1 - 1) ?_ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ hBdisj (p.2 - 1) ?_ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
  have hd_sub := subset_or_cumMeasure_sub_eq_zero_of_no_endpoints hAeq
    (by linarith : 0 ≤ u₀ - 1) (by linarith : u₀ - 1 < u₁ - 1) hno_sub
  have hd_mid := subset_or_cumMeasure_sub_eq_zero_of_no_endpoints hAeq
    (by linarith : 0 ≤ u₀) hu₀u₁ hno_mid
  have hd_add := subset_or_cumMeasure_sub_eq_zero_of_no_endpoints hAeq
    (by linarith : 0 ≤ u₀ + 1) (by linarith : u₀ + 1 < u₁ + 1) hno_add
  let x : ℝ := (u₀ + u₁) / 2
  let ε : ℝ := (u₁ - u₀) / 4
  have hnot_mid : ¬ Icc u₀ u₁ ⊆ A := by
    intro hsub_mid
    have hxA : x ∈ A := hsub_mid ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hnot_sub : ¬ Icc (u₀ - 1) (u₁ - 1) ⊆ A := by
      intro hsub1
      have hxm1 : x - 1 ∈ A := hsub1 ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      exact hAsf hxm1 hmin.1 (by ring_nf; exact hxA)
    have hnot_add : ¬ Icc (u₀ + 1) (u₁ + 1) ⊆ A := by
      intro hsub2
      have hxp1 : x + 1 ∈ A := hsub2 ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      exact hAsf hxA hmin.1 hxp1
    have hz_sub : cumMeasure A (u₁ - 1) - cumMeasure A (u₀ - 1) = 0 :=
      hd_sub.resolve_left hnot_sub
    have hz_add : cumMeasure A (u₁ + 1) - cumMeasure A (u₀ + 1) = 0 :=
      hd_add.resolve_left hnot_add
    have hle_mid : cumMeasure A u₁ - cumMeasure A u₀ ≤ u₁ - u₀ := cumMeasure_sub_le A hu₀u₁.le
    dsimp only [H] at hHu
    linarith
  have hz_mid : cumMeasure A u₁ - cumMeasure A u₀ = 0 := hd_mid.resolve_left hnot_mid
  have hsub_left : Icc (u₀ - 1) (u₁ - 1) ⊆ A := by
    rcases hd_sub with h1 | hz1
    · exact h1
    · exfalso
      have hle_add : cumMeasure A (u₁ + 1) - cumMeasure A (u₀ + 1) ≤ u₁ - u₀ := by
        simpa using cumMeasure_sub_le A (by linarith : u₀ + 1 ≤ u₁ + 1)
      dsimp only [H] at hHu
      linarith
  have hsub_right : Icc (u₀ + 1) (u₁ + 1) ⊆ A := by
    rcases hd_add with h2 | hz2
    · exact h2
    · exfalso
      have hle_sub : cumMeasure A (u₁ - 1) - cumMeasure A (u₀ - 1) ≤ u₁ - u₀ := by
        simpa using cumMeasure_sub_le A (by linarith : u₀ - 1 ≤ u₁ - 1)
      dsimp only [H] at hHu
      linarith
  refine ⟨x, ε, by dsimp [x]; linarith, by dsimp [ε]; linarith, fun y hy ↦ ?_, ?_⟩
  · have hyIoc : y ∈ Ioc α z := ⟨by dsimp [x, ε] at hy; linarith [hy.1],
      by dsimp [x, ε] at hy; linarith [hy.2]⟩
    exact sub_pos.mp (hH_pos y hyIoc)
  · refine union_subset (fun y hy ↦ hsub_left ?_) (fun y hy ↦ hsub_right ?_)
    · exact ⟨by dsimp [x, ε] at hy; linarith [hy.1], by dsimp [x, ε] at hy; linarith [hy.2]⟩
    · exact ⟨by dsimp [x, ε] at hy; linarith [hy.1], by dsimp [x, ε] at hy; linarith [hy.2]⟩

end Papers.arxiv_2607_06073
