module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Ben Green's Open Problem 54, the `K + K` case (PARTIAL)

Upstream: `FormalConjectures/GreensOpenProblems/54.lean` at `5df6107b116f`,
theorem `Green54.green_54_known_case`.

This module **reduces** `green_54_known_case` to one named finite-dimensional statement,
`Green54.FinDimKKCounterexample`: there is a balanced compact `A ⊆ ℝⁿ` with
`γₙ(A) > 0.99` such that `A + A` contains no compact convex set of Gaussian measure `≥ 0.01`.
The reduction is `Green54.green_54_known_case_of_finDimKKCounterexample`.

The lift to `ℝ^ℕ` takes `K = π⁻¹(A) ∩ ∏ₖ [-Mₖ, Mₖ]`, where `π` is the projection on the
first `n` coordinates. Chebyshev's inequality makes the box cost at most `γₙ(A) - 0.99`.
Any convex `C ⊆ K + K` projects to a compact convex `π(C) ⊆ A + A`, and
`γ∞(C) ≤ γₙ(π(C))`.

The finite-dimensional statement is the content of Talagrand's counterexample
(M. Talagrand, *Are all sets of positive measure essentially convex?*, 1995: sets whose
empirical coordinate measure is close to Gaussian; compare Johnston, arXiv 2502.10382,
Thm 1.3, which treats `conv₂(A) = (A + A)/2`). It is **not** proved here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Pointwise ENNReal

namespace Green54

/-- The infinite-dimensional Gaussian measure γ∞ on ℝ^ℕ,
defined as the countable product of standard Gaussian measures. -/
noncomputable def gaussianMeasureInf : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

/-- The standard Gaussian measure γₙ on `ℝⁿ = Fin n → ℝ`. -/
noncomputable def gaussianMeasureFin (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

/-- **Named open input.** A finite-dimensional counterexample for the sumset `A + A`:
a balanced compact `A ⊆ ℝⁿ` with `γₙ(A) > 0.99` such that every compact convex
`C ⊆ A + A` has `γₙ(C) < 0.01`. -/
def FinDimKKCounterexample : Prop :=
  ∃ n : ℕ, ∃ A : Set (Fin n → ℝ), IsCompact A ∧ Balanced ℝ A ∧
    (0.99 : ℝ≥0∞) < gaussianMeasureFin n A ∧
    ∀ C : Set (Fin n → ℝ), IsCompact C → Convex ℝ C → C ⊆ A + A →
      gaussianMeasureFin n C < 0.01

/-- Projection onto the first `n` coordinates. -/
def proj (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi (fun i : Fin n => LinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ) (i : ℕ))

@[simp] lemma proj_apply (n : ℕ) (x : ℕ → ℝ) (i : Fin n) : proj n x i = x i := rfl

lemma continuous_proj (n : ℕ) : Continuous (proj n) :=
  continuous_pi fun i => continuous_apply (i : ℕ)

lemma measurable_proj (n : ℕ) : Measurable (proj n) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)

instance : IsProbabilityMeasure gaussianMeasureInf := by
  unfold gaussianMeasureInf; infer_instance

instance (n : ℕ) : IsProbabilityMeasure (gaussianMeasureFin n) := by
  unfold gaussianMeasureFin; infer_instance

/-- The first `n` coordinates of γ∞ are distributed as γₙ. -/
lemma map_proj (n : ℕ) : gaussianMeasureInf.map (proj n) = gaussianMeasureFin n := by
  unfold gaussianMeasureFin
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_proj n) (MeasurableSet.univ_pi hs)]
  classical
  set t : ℕ → Set ℝ := fun k => if h : k < n then s ⟨k, h⟩ else Set.univ with ht
  have hpre : proj n ⁻¹' Set.univ.pi s = (↑(Finset.range n) : Set ℕ).pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, proj_apply,
      Finset.coe_range, Set.mem_Iio, ht]
    constructor
    · intro hx k hk
      simpa [hk] using hx ⟨k, hk⟩
    · intro hx i
      simpa [i.2] using hx i i.2
  rw [hpre, gaussianMeasureInf, Measure.infinitePi_pi]
  · rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [ht, i.2]
  · intro k _
    by_cases hk : k < n
    · simpa [ht, hk] using hs ⟨k, hk⟩
    · simp [ht, hk]

lemma gaussianMeasureInf_preimage_proj (n : ℕ) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    gaussianMeasureInf (proj n ⁻¹' s) = gaussianMeasureFin n s := by
  rw [← map_proj, Measure.map_apply (measurable_proj n) hs]

/-- Chebyshev for one coordinate of γ∞. -/
lemma gaussianMeasureInf_coord_gt (k : ℕ) {M : ℝ} (hM : 0 < M) :
    gaussianMeasureInf {x | M < |x k|} ≤ ENNReal.ofReal (1 / M ^ 2) := by
  have hmap : gaussianMeasureInf.map (fun x : ℕ → ℝ => x k) = gaussianReal 0 1 := by
    unfold gaussianMeasureInf
    exact Measure.infinitePi_map_eval _ k
  have hmeas : MeasurableSet {y : ℝ | M < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have h1 : gaussianMeasureInf {x | M < |x k|} = gaussianReal 0 1 {y : ℝ | M < |y|} := by
    rw [← hmap, Measure.map_apply (measurable_pi_apply k) hmeas]
    rfl
  rw [h1]
  have hcheb := meas_ge_le_variance_div_sq (μ := gaussianReal 0 1) (X := id)
    (memLp_id_gaussianReal 2) hM
  have hint : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [hint, variance_id_gaussianReal] at hcheb
  calc gaussianReal 0 1 {y : ℝ | M < |y|}
      ≤ gaussianReal 0 1 {ω | M ≤ |id ω - 0|} := by
        apply measure_mono
        intro y hy
        simp only [Set.mem_ofPred_eq, id, sub_zero] at hy ⊢
        exact hy.le
    _ ≤ ENNReal.ofReal ((1 : NNReal) / M ^ 2) := hcheb
    _ = ENNReal.ofReal (1 / M ^ 2) := by simp

/-- **Reduction.** The upstream `green_54_known_case`, from the named finite-dimensional
counterexample `FinDimKKCounterexample`. The conclusion is upstream's statement verbatim. -/
theorem green_54_known_case_of_finDimKKCounterexample (hfin : FinDimKKCounterexample) :
    ¬ (∀ K : Set (ℕ → ℝ), IsCompact K → Balanced ℝ K → (0.99 : ℝ≥0∞) ≤
    gaussianMeasureInf K → ∃ C : Set (ℕ → ℝ), IsCompact C ∧ Convex ℝ C ∧ C ⊆ K + K ∧
    (0.01 : ℝ≥0∞) ≤ gaussianMeasureInf C) := by
  obtain ⟨n, A, hAc, hAb, hAγ, hAC⟩ := hfin
  intro hall
  -- the slack `d = γₙ(A) - 0.99 > 0`, as a real number
  set p : ℝ := (gaussianMeasureFin n A).toReal with hp
  have hAfin : gaussianMeasureFin n A ≠ ∞ := measure_ne_top _ _
  have h99 : (0.99 : ℝ≥0∞) = ENNReal.ofReal 0.99 := by
    rw [show (0.99 : ℝ) = ((0.99 : NNReal) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]; rfl
  have hpA : gaussianMeasureFin n A = ENNReal.ofReal p := (ENNReal.ofReal_toReal hAfin).symm
  have hp99 : 0.99 < p := by
    rw [hpA, h99] at hAγ
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).1 hAγ
  have hp1 : p ≤ 1 := by
    rw [hp]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  set d : ℝ := p - 0.99 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd1 : d ≤ 1 := by rw [hd]; linarith
  -- box radii
  set M : ℕ → ℝ := fun k => 2 ^ (k + 1) / d with hM
  have hMpos : ∀ k, 0 < M k := fun k => div_pos (by positivity) hd0
  set B : Set (ℕ → ℝ) := Set.univ.pi fun k => Set.Icc (-M k) (M k) with hB
  set K : Set (ℕ → ℝ) := proj n ⁻¹' A ∩ B with hK
  have hAclosed : IsClosed A := hAc.isClosed
  have hBcpt : IsCompact B := isCompact_univ_pi fun k => isCompact_Icc
  have hKcpt : IsCompact K := by
    rw [hK, Set.inter_comm]
    exact hBcpt.inter_right (hAclosed.preimage (continuous_proj n))
  have hKbal : Balanced ℝ K := by
    rw [balanced_iff_smul_mem]
    intro a ha x hx
    refine ⟨?_, ?_⟩
    · have : proj n (a • x) = a • proj n x := map_smul _ _ _
      show proj n (a • x) ∈ A
      rw [this]
      exact (balanced_iff_smul_mem.1 hAb) ha hx.1
    · intro k _
      have hxk := hx.2 k (Set.mem_univ k)
      have hxk' : |x k| ≤ M k := abs_le.2 ⟨hxk.1, hxk.2⟩
      have hak : |a * x k| ≤ M k := by
        rw [abs_mul]
        have : |a| ≤ 1 := by simpa [Real.norm_eq_abs] using ha
        calc |a| * |x k| ≤ 1 * |x k| :=
              mul_le_mul_of_nonneg_right this (abs_nonneg _)
          _ = |x k| := one_mul _
          _ ≤ M k := hxk'
      simpa [Pi.smul_apply, smul_eq_mul] using abs_le.1 hak
  -- measure of the complement of the box
  have hBc : gaussianMeasureInf Bᶜ ≤ ENNReal.ofReal d := by
    have hsub : Bᶜ ⊆ ⋃ k, {x : ℕ → ℝ | M k < |x k|} := by
      intro x hx
      by_contra hcon
      apply hx
      intro k _
      have : ¬ M k < |x k| := fun h => hcon (Set.mem_iUnion.2 ⟨k, h⟩)
      exact abs_le.1 (not_lt.1 this)
    have hterm : ∀ k, gaussianMeasureInf {x : ℕ → ℝ | M k < |x k|} ≤
        ENNReal.ofReal (d / 2 / 2 ^ k) := by
      intro k
      refine (gaussianMeasureInf_coord_gt k (hMpos k)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      have hMk : M k = 2 * 2 ^ k / d := by rw [hM]; ring
      rw [hMk, div_pow, one_div_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdd : d ^ 2 ≤ d := by nlinarith
      have hx : (1 : ℝ) ≤ 2 * 2 ^ k := by
        have := one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := k)
        linarith
      have h4 : (2 : ℝ) * 2 ^ k ≤ (2 * 2 ^ k) ^ 2 := by nlinarith
      nlinarith [mul_le_mul hdd h4 (by positivity) hd0.le]
    have hsum : Summable fun k : ℕ => d / 2 / 2 ^ k := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (summable_geometric_two.mul_left (d / 2))
    calc gaussianMeasureInf Bᶜ
        ≤ gaussianMeasureInf (⋃ k, {x : ℕ → ℝ | M k < |x k|}) := measure_mono hsub
      _ ≤ ∑' k, gaussianMeasureInf {x : ℕ → ℝ | M k < |x k|} := measure_iUnion_le _
      _ ≤ ∑' k, ENNReal.ofReal (d / 2 / 2 ^ k) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' k, d / 2 / 2 ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum).symm
      _ = ENNReal.ofReal d := by rw [tsum_geometric_two' d]
  have hAmeas : MeasurableSet A := hAclosed.measurableSet
  have hKmeas : MeasurableSet K := hKcpt.isClosed.measurableSet
  have hAcomp : gaussianMeasureInf (proj n ⁻¹' A)ᶜ = ENNReal.ofReal (1 - p) := by
    rw [← Set.preimage_compl, gaussianMeasureInf_preimage_proj n hAmeas.compl,
      prob_compl_eq_one_sub hAmeas, hpA, ← ENNReal.ofReal_one,
      ENNReal.ofReal_sub _ (ENNReal.toReal_nonneg)]
  have hKc : gaussianMeasureInf Kᶜ ≤ ENNReal.ofReal 0.01 := by
    calc gaussianMeasureInf Kᶜ
        = gaussianMeasureInf ((proj n ⁻¹' A)ᶜ ∪ Bᶜ) := by rw [hK, Set.compl_inter]
      _ ≤ gaussianMeasureInf (proj n ⁻¹' A)ᶜ + gaussianMeasureInf Bᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 - p) + ENNReal.ofReal d := by rw [hAcomp]; gcongr
      _ = ENNReal.ofReal 0.01 := by
        rw [← ENNReal.ofReal_add (by linarith) hd0.le, hd]
        congr 1
        ring
  have hKγ : (0.99 : ℝ≥0∞) ≤ gaussianMeasureInf K := by
    rw [prob_compl_eq_one_sub hKmeas] at hKc
    have hKfin : gaussianMeasureInf K ≠ ∞ := measure_ne_top _ _
    set q : ℝ := (gaussianMeasureInf K).toReal with hq
    have hKq : gaussianMeasureInf K = ENNReal.ofReal q := (ENNReal.ofReal_toReal hKfin).symm
    rw [hKq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hKc
    rw [h99, hKq]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨C, hCc, hCv, hCK, hCγ⟩ := hall K hKcpt hKbal hKγ
  -- project C
  set C' : Set (Fin n → ℝ) := proj n '' C with hC'
  have hC'c : IsCompact C' := hCc.image (continuous_proj n)
  have hC'v : Convex ℝ C' := hCv.linear_image (proj n)
  have hC'A : C' ⊆ A + A := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := hCK hx
    exact ⟨proj n y, hy.1, proj n z, hz.1, (map_add (proj n) y z).symm⟩
  have hlt := hAC C' hC'c hC'v hC'A
  have hle : gaussianMeasureInf C ≤ gaussianMeasureFin n C' := by
    rw [← gaussianMeasureInf_preimage_proj n hC'c.isClosed.measurableSet]
    exact measure_mono (Set.subset_preimage_image _ _)
  exact absurd (hCγ.trans hle) (not_le.2 hlt)

end Green54
