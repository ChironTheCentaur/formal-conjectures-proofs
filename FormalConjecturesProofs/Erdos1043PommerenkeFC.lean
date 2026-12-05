module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Span
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Erdős Problem 1043, weak variant (Pommerenke): reduction to one named Prop

Upstream: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/1043.lean`. `levelSet` and the statement of
`erdos_1043.variants.weak` are copied verbatim.

*References:*
- [Po61] Pommerenke, Ch., On metric properties of complex polynomials. Michigan Math. J. 8
  (1961), 97-115, Theorem 7.
- [Po60] Pommerenke, Ch., Math. Ann. 141 (1960), 143-152, Theorem 2.

**Status: PARTIAL.** [Po61, Thm 7] proves the 3.3 bound in two steps:

1. ([Po60, Thm 2]) a closed bounded set of logarithmic capacity `1` can be enclosed in finitely
   many closed curves of total length `< 10.36`;
2. (Cauchy) the mean over directions of the projection of a closed curve is at most its length
   divided by `π`, and `10.36 / π < 3.30`.

Step 2 is proved here in full (`exists_proj_le_of_curves`), via inscribed polygons and
`∫₀^π |cos (θ - α)| dθ = 2`. Step 1 is the named Prop `PommerenkeEnclosure`, stated for
lemniscates (for monic `f`, `{z | ‖f z‖ ≤ 1}` has capacity `1`). Its statement follows the
transcription of [Po61]'s proof of Thm 7; [Po60] itself was not available to us. "Enclose" is
recorded in the weak form the proof uses: every point of the set lies in the convex hull of one
of the curves (true of any point inside or on a closed curve).

The main theorem is `erdos_1043.variants.weak_of_pommerenkeEnclosure`, whose conclusion is the
upstream statement verbatim.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1043

open MeasureTheory Polynomial Real

/-- The set $\{ z \in \mathbb{C} : \lvert f(z)\rvert\leq 1\}$ -/
def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

/-! ### A closed finite sequence: max − min ≤ half its total variation -/

lemma abs_telescope_le (x : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    |(x b - x 0) - (x a - x 0)| ≤
      (∑ k ∈ Finset.range b, |x (k + 1) - x k|) - ∑ k ∈ Finset.range a, |x (k + 1) - x k| := by
  have h1 : x b - x 0 = ∑ k ∈ Finset.range b, (x (k + 1) - x k) :=
    (Finset.sum_range_sub x b).symm
  have h2 : x a - x 0 = ∑ k ∈ Finset.range a, (x (k + 1) - x k) :=
    (Finset.sum_range_sub x a).symm
  rw [h1, h2, ← Finset.sum_Ico_eq_sub _ hab, ← Finset.sum_Ico_eq_sub _ hab]
  exact Finset.abs_sum_le_sum_abs _ _

lemma closed_seq_diff_le (x : ℕ → ℝ) {N i j : ℕ} (hN : x N = x 0) (hi : i ≤ N) (hj : j ≤ N) :
    x i - x j ≤ (1 / 2) * ∑ k ∈ Finset.range N, |x (k + 1) - x k| := by
  set T : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, |x (k + 1) - x k| with hT
  have hT0 : T 0 = 0 := by simp [hT]
  have key : ∀ a b, a ≤ b → |(x b - x 0) - (x a - x 0)| ≤ T b - T a :=
    fun a b hab => abs_telescope_le x hab
  show x i - x j ≤ 1 / 2 * T N
  rcases le_total j i with hji | hij
  · have e1 := key j i hji
    have e2 := key i N hi
    have e3 := key 0 j (Nat.zero_le _)
    rw [hN, hT0] at *
    have := abs_le.mp e1; have := abs_le.mp e2; have := abs_le.mp e3
    simp only [sub_self] at *
    linarith
  · have e1 := key i j hij
    have e2 := key j N hj
    have e3 := key 0 i (Nat.zero_le _)
    rw [hN, hT0] at *
    have := abs_le.mp e1; have := abs_le.mp e2; have := abs_le.mp e3
    simp only [sub_self] at *
    linarith

/-! ### Cauchy's averaging identity for one vector -/

/-- The unit vector of angle `θ`. -/
noncomputable def dir (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

lemma norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [dir, ← sq, Real.cos_sq_add_sin_sq]

lemma inner_dir (θ : ℝ) (z : ℂ) : inner ℝ (dir θ) z = Real.cos θ * z.re + Real.sin θ * z.im := by
  simp [Complex.inner, dir]; ring

lemma inner_dir_eq (θ : ℝ) (z : ℂ) :
    inner ℝ (dir θ) z = ‖z‖ * Real.cos (θ - Complex.arg z) := by
  rw [inner_dir, Real.cos_sub]
  have h1 : z.re = ‖z‖ * Real.cos (Complex.arg z) := (Complex.norm_mul_cos_arg z).symm
  have h2 : z.im = ‖z‖ * Real.sin (Complex.arg z) := (Complex.norm_mul_sin_arg z).symm
  rw [h1, h2]; ring

lemma integral_abs_cos_shift (α : ℝ) :
    ∫ θ in (0 : ℝ)..π, |Real.cos (θ - α)| = 2 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => |Real.cos x|)]
  have hper : Function.Periodic (fun x => |Real.cos x|) π := by
    intro x; simp [Real.cos_add_pi]
  have := hper.intervalIntegral_add_eq (0 - α) (-(π / 2))
  rw [show π - α = (0 - α) + π by ring, this, show -(π / 2) + π = π / 2 by ring]
  have hcos : ∫ x in -(π / 2)..π / 2, |Real.cos x| = ∫ x in -(π / 2)..π / 2, Real.cos x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx)
  rw [hcos, integral_cos]
  simp; norm_num

lemma integral_abs_inner_dir (z : ℂ) :
    ∫ θ in (0 : ℝ)..π, |inner ℝ (dir θ) z| = 2 * ‖z‖ := by
  simp_rw [inner_dir_eq, abs_mul, abs_norm]
  rw [intervalIntegral.integral_const_mul, integral_abs_cos_shift]; ring

lemma continuous_abs_inner_dir (z : ℂ) : Continuous fun θ => |inner ℝ (dir θ) z| := by
  simp_rw [inner_dir]; fun_prop

/-- Some direction makes a finite family of vectors project, in total, to at most
`2/π` of their total length. -/
lemma exists_dir_sum_le {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    ∃ θ, ∑ i ∈ s, |inner ℝ (dir θ) (v i)| ≤ (2 / π) * ∑ i ∈ s, ‖v i‖ := by
  set F : ℝ → ℝ := fun θ => ∑ i ∈ s, |inner ℝ (dir θ) (v i)|
  have hF : Continuous F := continuous_finsetSum _ fun i _ => continuous_abs_inner_dir (v i)
  have hpi := Real.pi_pos
  have hvol : volume (Set.Ioc (0 : ℝ) π) = ENNReal.ofReal π := by simp
  obtain ⟨θ, -, hθ⟩ := exists_le_setAverage (μ := volume) (s := Set.Ioc (0 : ℝ) π) (f := F)
    (by rw [hvol]; simpa using hpi) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    (hF.integrableOn_Ioc)
  refine ⟨θ, hθ.trans (le_of_eq ?_)⟩
  rw [setAverage_eq, ← intervalIntegral.integral_of_le hpi.le]
  have : ∫ θ in (0 : ℝ)..π, F θ = ∑ i ∈ s, 2 * ‖v i‖ := by
    simp only [F]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => integral_abs_inner_dir (v i)
    · intro i _; exact (continuous_abs_inner_dir (v i)).intervalIntegrable _ _
  rw [this, ← Finset.mul_sum, measureReal_def, hvol, ENNReal.toReal_ofReal hpi.le, smul_eq_mul]
  field_simp


/-! ### Curves: a fine grid, the width of the convex hull, and the variation -/

/-- The `k`-th grid point of a curve parametrised on `[0,1]`, with `N` steps. -/
noncomputable def pt (γ : ℝ → ℂ) (N k : ℕ) : ℂ := γ ((k : ℝ) / N)

lemma eventually_grid (γ : ℝ → ℂ) (hγ : ContinuousOn γ (Set.Icc 0 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k ≤ N, ‖γ t - pt γ N k‖ ≤ δ := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hγ
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / η)
  filter_upwards [Filter.eventually_ge_atTop (N₀ + 1)] with N hN t ht
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNη : 1 / (N : ℝ) < η := by
    have : (N₀ : ℝ) + 1 ≤ N := by exact_mod_cast hN
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hη] at hN₀
    nlinarith
  refine ⟨⌊t * N⌋₊, ?_, ?_⟩
  · have : t * N ≤ N := by nlinarith [ht.2]
    exact_mod_cast (Nat.floor_le_floor this).trans (by simp)
  · have hk0 : (0 : ℝ) ≤ t * N := mul_nonneg ht.1 hNpos.le
    have hfl := Nat.floor_le hk0
    have hfl' := Nat.lt_floor_add_one (t * N)
    have hmem : ((⌊t * N⌋₊ : ℕ) : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hNpos]; nlinarith [ht.2]
    have hd : dist t ((⌊t * N⌋₊ : ℝ) / N) < η := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · rw [neg_lt_sub_iff_lt_add, div_lt_iff₀ hNpos]
        calc (⌊t * N⌋₊ : ℝ) ≤ t * N := hfl
          _ < (1 / N + t) * N := by
            rw [add_mul, div_mul_cancel₀ _ hNpos.ne']; linarith
          _ < (η + t) * N := by nlinarith
      · rw [sub_lt_iff_lt_add]
        have : t * N < (⌊t * N⌋₊ : ℝ) + 1 := hfl'
        calc t = (t * N) / N := by field_simp
          _ < ((⌊t * N⌋₊ : ℝ) + 1) / N := by gcongr
          _ = 1 / N + (⌊t * N⌋₊ : ℝ) / N := by ring
          _ < η + (⌊t * N⌋₊ : ℝ) / N := by linarith
    have := h t ht _ hmem hd
    rw [dist_eq_norm] at this
    exact this.le

lemma hull_proj_mem {γ : ℝ → ℂ} {N : ℕ} (hN : 0 < N) (hcl : γ 0 = γ 1) {δ : ℝ}
    (hgrid : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k ≤ N, ‖γ t - pt γ N k‖ ≤ δ) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ a b : ℝ, b - a ≤ (1 / 2) * ∑ k ∈ Finset.range N,
        |inner ℝ u (pt γ N (k + 1) - pt γ N k)| + 2 * δ ∧
      ∀ z ∈ convexHull ℝ (γ '' Set.Icc 0 1), inner ℝ u z ∈ Set.Icc a b := by
  set x : ℕ → ℝ := fun k => inner ℝ u (pt γ N k) with hx
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image _ x hne
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image _ x hne
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hclosed : x N = x 0 := by
    simp only [hx, pt, div_self hNr, Nat.cast_zero, zero_div]; rw [hcl]
  refine ⟨x j - δ, x i + δ, ?_, ?_⟩
  · have := closed_seq_diff_le x hclosed (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hsum : ∑ k ∈ Finset.range N, |x (k + 1) - x k| =
        ∑ k ∈ Finset.range N, |inner ℝ u (pt γ N (k + 1) - pt γ N k)| := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hx, inner_sub_right]
    linarith
  · intro z hz
    suffices hsub : convexHull ℝ (γ '' Set.Icc 0 1) ⊆
        (fun w => inner ℝ u w) ⁻¹' Set.Icc (x j - δ) (x i + δ) from hsub hz
    refine convexHull_min ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨k, hk, hkd⟩ := hgrid t ht
      have hkm : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have h1 := himax k hkm
      have h2 := hjmin k hkm
      have h3 : |inner ℝ u (γ t) - x k| ≤ δ := by
        rw [hx]; dsimp only
        rw [← inner_sub_right]
        exact (abs_real_inner_le_norm _ _).trans (by rw [hu, one_mul]; exact hkd)
      have := abs_le.mp h3
      exact ⟨by linarith, by linarith⟩
    · exact (convex_Icc _ _).linear_preimage ((innerSL ℝ u).toLinearMap)

lemma grid_sum_le_variation (γ : ℝ → ℂ) {N : ℕ} (hN : 0 < N) :
    ENNReal.ofReal (∑ k ∈ Finset.range N, ‖pt γ N (k + 1) - pt γ N k‖) ≤
      eVariationOn γ (Set.Icc 0 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set v : ℕ → ℝ := fun i => min ((i : ℝ) / N) 1
  have hv : Monotone v := fun a b hab => min_le_min_right _
    (div_le_div_of_nonneg_right (by exact_mod_cast hab) hNr.le)
  have hvs : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  refine le_trans (le_of_eq ?_) (eVariationOn.sum_le (f := γ) (n := N) hv hvs)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have e1 : v k = (k : ℝ) / N := min_eq_left ((div_le_one hNr).mpr (by exact_mod_cast hk'.le))
  have e2 : v (k + 1) = ((k + 1 : ℕ) : ℝ) / N :=
    min_eq_left ((div_le_one hNr).mpr (by exact_mod_cast hk'))
  rw [e1, e2, edist_dist, dist_eq_norm, pt, pt]


lemma ennreal_three_point_three : (3.3 : ENNReal) = ENNReal.ofReal 3.3 := by
  have h1 : (3.3 : ENNReal) = ((33 / 10 : NNReal) : ENNReal) := by
    rw [show (3.3 : ENNReal) = ((3.3 : NNReal) : ENNReal) from rfl]
    norm_num
  rw [h1, ENNReal.ofReal]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (by norm_num)]
  norm_num

/-! ### Projection onto `ℝ ∙ u` and its length -/

lemma proj_eq (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) :
    (ℝ ∙ u).orthogonalProjectionOnto z =
      LinearIsometryEquiv.toSpanUnitSingleton u hu (inner ℝ u z) := by
  ext
  rw [LinearIsometryEquiv.toSpanUnitSingleton_apply]
  exact Submodule.starProjection_unit_singleton ℝ hu z

lemma volume_image_Icc (u : ℂ) (hu : ‖u‖ = 1) (a b : ℝ) :
    volume ((LinearIsometryEquiv.toSpanUnitSingleton u hu : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u)) '' Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
  set g : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u) := LinearIsometryEquiv.toSpanUnitSingleton u hu
  rw [show (g : ℝ → (ℝ ∙ u)) '' Set.Icc a b = g.symm ⁻¹' Set.Icc a b from
      g.toEquiv.image_eq_preimage_symm _,
    (g.symm.measurePreserving).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc]

/-- **Cauchy step.** If a set `E ⊆ ℂ` is covered by the convex hulls of finitely many closed
continuous curves of total length `< 10.36`, then some line receives a projection of `E` of
measure at most `3.3`. -/
theorem exists_proj_le_of_curves (E : Set ℂ) {m : ℕ} (γ : Fin m → ℝ → ℂ)
    (hγ : ∀ μ, ContinuousOn (γ μ) (Set.Icc 0 1) ∧ γ μ 0 = γ μ 1)
    (hlen : ∑ μ, eVariationOn (γ μ) (Set.Icc 0 1) < ENNReal.ofReal 10.36)
    (hcov : E ⊆ ⋃ μ, convexHull ℝ (γ μ '' Set.Icc 0 1)) :
    ∃ (u : ℂ), ‖u‖ = 1 ∧ volume ((ℝ ∙ u).orthogonalProjectionOnto '' E) ≤ 3.3 := by
  set V := ∑ μ, eVariationOn (γ μ) (Set.Icc 0 1) with hVdef
  have hVtop : V ≠ ⊤ := ne_top_of_lt hlen
  set L := V.toReal with hLdef
  have hL : L < 10.36 := by
    rw [hLdef, ← ENNReal.ofReal_lt_ofReal_iff (by norm_num), ENNReal.ofReal_toReal hVtop]
    exact hlen
  have hpi := Real.pi_gt_d4
  have hLpi : L / π < 3.3 := by
    rw [div_lt_iff₀ Real.pi_pos]; nlinarith
  set δ : ℝ := (3.3 - L / π) / (2 * (m + 1)) with hδdef
  have hδ : 0 < δ := by rw [hδdef]; apply div_pos <;> [linarith; positivity]
  -- a common grid for all curves
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 0 < N ∧ ∀ μ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ k ≤ N, ‖γ μ t - pt (γ μ) N k‖ ≤ δ :=
    (Filter.eventually_gt_atTop 0).and
      (Filter.eventually_all.mpr fun μ => eventually_grid (γ μ) (hγ μ).1 hδ)
  obtain ⟨N, hN0, hgrid⟩ := hev.exists
  -- the edge vectors and a good direction
  set s : Finset (Fin m × ℕ) := Finset.univ ×ˢ Finset.range N
  set v : Fin m × ℕ → ℂ := fun p => pt (γ p.1) N (p.2 + 1) - pt (γ p.1) N p.2
  obtain ⟨θ, hθ⟩ := exists_dir_sum_le s v
  set u := dir θ
  have hu : ‖u‖ = 1 := norm_dir θ
  refine ⟨u, hu, ?_⟩
  -- one interval per curve
  have hab : ∀ μ, ∃ a b : ℝ, b - a ≤ (1 / 2) * ∑ k ∈ Finset.range N,
        |inner ℝ u (pt (γ μ) N (k + 1) - pt (γ μ) N k)| + 2 * δ ∧
      ∀ z ∈ convexHull ℝ (γ μ '' Set.Icc 0 1), inner ℝ u z ∈ Set.Icc a b :=
    fun μ => hull_proj_mem hN0 (hγ μ).2 (hgrid μ) u hu
  choose a b hwidth hmem using hab
  set g : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u) := LinearIsometryEquiv.toSpanUnitSingleton u hu
  have hsub : (ℝ ∙ u).orthogonalProjectionOnto '' E ⊆ ⋃ μ, g '' Set.Icc (a μ) (b μ) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp (hcov hz)
    exact Set.mem_iUnion.mpr ⟨μ, inner ℝ u z, hmem μ z hμ, (proj_eq u hu z).symm⟩
  -- the per-curve widths
  set w : Fin m → ℝ := fun μ => (1 / 2) * ∑ k ∈ Finset.range N,
        |inner ℝ u (pt (γ μ) N (k + 1) - pt (γ μ) N k)| + 2 * δ
  have hw0 : ∀ μ, 0 ≤ w μ := fun μ => by
    have : 0 ≤ ∑ k ∈ Finset.range N, |inner ℝ u (pt (γ μ) N (k + 1) - pt (γ μ) N k)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [w]; positivity
  have hvol : volume ((ℝ ∙ u).orthogonalProjectionOnto '' E) ≤ ENNReal.ofReal (∑ μ, w μ) := by
    calc _ ≤ volume (⋃ μ, g '' Set.Icc (a μ) (b μ)) := measure_mono hsub
      _ ≤ ∑ μ, volume (g '' Set.Icc (a μ) (b μ)) := measure_iUnion_fintype_le _ _
      _ = ∑ μ, ENNReal.ofReal (b μ - a μ) := by
          refine Finset.sum_congr rfl fun μ _ => volume_image_Icc u hu _ _
      _ ≤ ∑ μ, ENNReal.ofReal (w μ) :=
          Finset.sum_le_sum fun μ _ => ENNReal.ofReal_le_ofReal (hwidth μ)
      _ = ENNReal.ofReal (∑ μ, w μ) :=
          (ENNReal.ofReal_sum_of_nonneg fun μ _ => hw0 μ).symm
  -- total edge length is at most the total variation
  have hS : ∑ p ∈ s, ‖v p‖ ≤ L := by
    have hsplit : ∑ p ∈ s, ‖v p‖ =
        ∑ μ, ∑ k ∈ Finset.range N, ‖pt (γ μ) N (k + 1) - pt (γ μ) N k‖ := by
      rw [Finset.sum_product]
    rw [hsplit, hLdef, ← ENNReal.ofReal_le_iff_le_toReal hVtop,
      ENNReal.ofReal_sum_of_nonneg (fun μ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact Finset.sum_le_sum fun μ _ => grid_sum_le_variation (γ μ) hN0
  have hsumw : ∑ μ, w μ ≤ 3.3 := by
    have hsplit : ∑ p ∈ s, |inner ℝ u (v p)| =
        ∑ μ, ∑ k ∈ Finset.range N, |inner ℝ u (pt (γ μ) N (k + 1) - pt (γ μ) N k)| := by
      rw [Finset.sum_product]
    have h1 : ∑ μ, w μ = (1 / 2) * ∑ p ∈ s, |inner ℝ u (v p)| + 2 * δ * m := by
      simp only [w]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsplit]
      simp
      ring
    rw [h1]
    have h2 : (1 / 2) * ∑ p ∈ s, |inner ℝ u (v p)| ≤ L / π := by
      have := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 2 / π by positivity)
      have h3 : (1 / 2) * ∑ p ∈ s, |inner ℝ u (v p)| ≤ (1 / 2) * ((2 / π) * L) := by
        linarith [hθ]
      calc _ ≤ (1 / 2) * ((2 / π) * L) := h3
        _ = L / π := by field_simp
    have h4 : 2 * δ * m ≤ 3.3 - L / π := by
      have hδeq : δ * (2 * (m + 1)) = 3.3 - L / π := by
        rw [hδdef]; field_simp
      nlinarith [hδ.le]
    linarith
  calc _ ≤ ENNReal.ofReal (∑ μ, w μ) := hvol
    _ ≤ ENNReal.ofReal 3.3 := ENNReal.ofReal_le_ofReal hsumw
    _ = 3.3 := ennreal_three_point_three.symm


/-- **Pommerenke's enclosure theorem** ([Po60, Thm 2], as used in [Po61, Thm 7]), for
lemniscates: for every monic non-constant `f`, the set `{z | ‖f z‖ ≤ 1}` (capacity `1`) lies in
the union of the convex hulls of finitely many closed continuous curves `γ μ : [0,1] → ℂ` of
total length (variation) `< 10.36`. OPEN here: [Po60] is not formalised. -/
def PommerenkeEnclosure : Prop :=
  ∀ f : ℂ[X], f.Monic → f.degree ≥ 1 →
    ∃ (m : ℕ) (γ : Fin m → ℝ → ℂ),
      (∀ μ, ContinuousOn (γ μ) (Set.Icc 0 1) ∧ γ μ 0 = γ μ 1) ∧
      ∑ μ, eVariationOn (γ μ) (Set.Icc 0 1) < ENNReal.ofReal 10.36 ∧
      levelSet f ⊆ ⋃ μ, convexHull ℝ (γ μ '' Set.Icc 0 1)

/--
On the other hand, Pommerenke also proved there always exists a line such that the projection has
measure at most 3.3.

Here: the upstream statement, proved from the named Prop `PommerenkeEnclosure` ([Po60, Thm 2]).
-/
theorem erdos_1043.variants.weak_of_pommerenkeEnclosure (h : PommerenkeEnclosure) :
    ∀ (f : ℂ[X]), f.Monic → f.degree ≥ 1 →
      ∃ (u : ℂ), ‖u‖ = 1 ∧
      volume ((ℝ ∙ u).orthogonalProjectionOnto '' levelSet f) ≤ 3.3 := by
  intro f hf hdeg
  obtain ⟨m, γ, hγ, hlen, hcov⟩ := h f hf hdeg
  exact exists_proj_le_of_curves (levelSet f) γ hγ hlen hcov

end Erdos1043
