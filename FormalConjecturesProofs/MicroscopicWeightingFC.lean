module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

/-!
# The microscopic weighting on a metric space

Standalone proofs of `hasFiniteConcentration_of_hasMicroscopicWeighting` (Theorem 3.1(3)) and
`hasMicroscopicWeighting_iff_of_isUnit` (Theorem 3.8) from arXiv:2607.05349
(*The microscopic weighting on a metric space*, Emily Roff and Simon Willerton).
-/

@[expose] public section


open Filter Matrix

open scoped Topology

namespace Arxiv.«2607.05349»

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [MetricSpace X]

/-- The similarity matrix $Z(t)_{ij} = e^{-t \cdot d(x_i, x_j)}$ of a finite metric space. -/
noncomputable def similarityMatrix (X : Type*) [Fintype X] [MetricSpace X] (t : ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun i j => Real.exp (-t * dist i j)

/-- The distance matrix $D_{ij} = d(x_i, x_j)$ of a finite metric space. -/
noncomputable def distanceMatrix (X : Type*) [Fintype X] [MetricSpace X] : Matrix X X ℝ :=
  Matrix.of fun i j => dist i j

/-- The weighting $\vec{w}(t) = Z(t)^{-1}\mathbf{1}$ at scale `t`. -/
noncomputable def weighting (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X] (t : ℝ) :
    X → ℝ :=
  (similarityMatrix X t)⁻¹ *ᵥ 1

/-- `X` admits a *microscopic weighting* when $\vec{w}(t)$ converges as $t \to 0^+$. -/
def HasMicroscopicWeighting (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X] : Prop :=
  ∃ w : X → ℝ, Tendsto (weighting X) (𝓝[>] 0) (𝓝 w)

/-- `g` is a *gauging* for `M` with concentration `c`: it sums to `1` and `M g` is the constant
vector `c`. -/
def IsGauging (M : Matrix X X ℝ) (g : X → ℝ) (c : ℝ) : Prop :=
  ∑ i, g i = 1 ∧ M *ᵥ g = Function.const X c

/-- `M` has finite concentration: some gauging for `M` exists. -/
def HasFiniteConcentration (M : Matrix X X ℝ) : Prop :=
  ∃ g c, IsGauging M g c

section Helpers

private def onesMatrix (X : Type*) : Matrix X X ℝ :=
  Matrix.of fun _ _ => (1 : ℝ)

private noncomputable def diffQuotMatrix (X : Type*) [Fintype X] [MetricSpace X] (t : ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun i j => (1 - Real.exp (-t * dist i j)) / t

omit [DecidableEq X] [Nonempty X] [MetricSpace X] in
private lemma onesMatrix_mulVec (v : X → ℝ) :
    onesMatrix X *ᵥ v = Function.const X (∑ j, v j) := by
  ext i
  simp [onesMatrix, Matrix.mulVec, dotProduct]

omit [DecidableEq X] [Nonempty X] in
private lemma similarityMatrix_eq_ones_sub_smul_diffQuot {t : ℝ} (ht : t ≠ 0) :
    similarityMatrix X t = onesMatrix X - t • diffQuotMatrix X t := by
  ext i j
  simp only [similarityMatrix, onesMatrix, diffQuotMatrix, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  rw [mul_div_cancel₀ _ ht]
  ring

omit [DecidableEq X] [Nonempty X] in
private lemma diffQuotMatrix_eq_inv_smul_ones_sub (t : ℝ) :
    diffQuotMatrix X t = t⁻¹ • (onesMatrix X - similarityMatrix X t) := by
  ext i j
  simp [diffQuotMatrix, onesMatrix, similarityMatrix, div_eq_inv_mul]

omit [Fintype X] [DecidableEq X] [Nonempty X] [MetricSpace X] in
private lemma tendsto_matrix_of_entries {α : Type*} {l : Filter α}
    {A : α → Matrix X X ℝ} {A₀ : Matrix X X ℝ}
    (h : ∀ i j, Tendsto (fun t => A t i j) l (𝓝 (A₀ i j))) :
    Tendsto A l (𝓝 A₀) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j

omit [DecidableEq X] [Nonempty X] [MetricSpace X] in
private lemma tendsto_mulVec {α : Type*} {l : Filter α}
    {A : α → Matrix X X ℝ} {A₀ : Matrix X X ℝ}
    {v : α → X → ℝ} {v₀ : X → ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun t => A t *ᵥ v t) l (𝓝 (A₀ *ᵥ v₀)) := by
  rw [tendsto_pi_nhds]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine tendsto_finsetSum Finset.univ fun j _ => ?_
  have hAij : Tendsto (fun t => A t i j) l (𝓝 (A₀ i j)) :=
    ((continuous_apply_apply i j).tendsto A₀).comp hA
  have hvj : Tendsto (fun t => v t j) l (𝓝 (v₀ j)) :=
    ((continuous_apply j).tendsto v₀).comp hv
  exact hAij.mul hvj

omit [Nonempty X] in
private lemma analyticOnNhd_det_similarityMatrix :
    AnalyticOnNhd ℝ (fun t => (similarityMatrix X t).det) Set.univ := by
  intro t _
  have hfun : (fun s : ℝ => (similarityMatrix X s).det) =
      fun s => ∑ σ : Equiv.Perm X,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : X, Real.exp (-s * dist (σ i) i) := by
    funext s
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, similarityMatrix]
  rw [hfun]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ => ?_
  refine analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod Finset.univ fun i _ => ?_
  exact ((analyticAt_id.neg).mul analyticAt_const).rexp'

omit [Nonempty X] in
private lemma tendsto_similarityMatrix_atTop :
    Tendsto (similarityMatrix X) atTop (𝓝 (1 : Matrix X X ℝ)) := by
  refine tendsto_matrix_of_entries fun i j => ?_
  simp only [similarityMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hij]
    have hd : 0 < dist i j := dist_pos.mpr hij
    have h1 : Tendsto (fun t : ℝ => t * dist i j) atTop atTop :=
      tendsto_id.atTop_mul_const hd
    have h2 : Tendsto (fun t : ℝ => -t * dist i j) atTop atBot := by
      have := tendsto_neg_atTop_atBot.comp h1
      simpa [Function.comp_def, neg_mul] using this
    exact Real.tendsto_exp_atBot.comp h2

omit [Nonempty X] in
private lemma eventually_isUnit_det_similarityMatrix :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (similarityMatrix X t).det := by
  set f : ℝ → ℝ := fun t => (similarityMatrix X t).det
  have hf_top : Tendsto f atTop (𝓝 (1 : ℝ)) := by
    have hdet : Continuous (Matrix.det : Matrix X X ℝ → ℝ) := continuous_id.matrix_det
    have hcomp := (hdet.tendsto (1 : Matrix X X ℝ)).comp (tendsto_similarityMatrix_atTop (X := X))
    simpa [f, Function.comp_def, Matrix.det_one] using hcomp
  have hne_exists : ∃ t₀ : ℝ, f t₀ ≠ 0 :=
    (hf_top.eventually_ne one_ne_zero).exists
  have hne_nhdsNE : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≠ 0 := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℝ), f t = 0 :=
      hnot.mono fun _ ht => not_not.mp ht
    have hzero : Set.EqOn f 0 Set.univ :=
      (analyticOnNhd_det_similarityMatrix (X := X)).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ 0) hfreq
    obtain ⟨t₀, ht₀⟩ := hne_exists
    exact ht₀ (hzero (Set.mem_univ t₀))
  have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 fun _ hx => ne_of_gt hx
  exact (hne_nhdsNE.filter_mono hle).mono fun _ ht => isUnit_iff_ne_zero.mpr ht

omit [DecidableEq X] [Nonempty X] in
private lemma tendsto_similarityMatrix_nhdsGT :
    Tendsto (similarityMatrix X) (𝓝[>] (0 : ℝ)) (𝓝 (onesMatrix X)) := by
  have hcont : Continuous (similarityMatrix X) := by
    refine continuous_matrix fun i j => ?_
    exact Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
  have h0 : similarityMatrix X 0 = onesMatrix X := by
    ext i j
    simp [similarityMatrix, onesMatrix]
  rw [← h0]
  exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

omit [DecidableEq X] [Nonempty X] in
private lemma tendsto_diffQuotMatrix_nhdsGT :
    Tendsto (diffQuotMatrix X) (𝓝[>] (0 : ℝ)) (𝓝 (distanceMatrix X)) := by
  refine tendsto_matrix_of_entries fun i j => ?_
  simp only [diffQuotMatrix, distanceMatrix, Matrix.of_apply]
  have hderiv : HasDerivAt (fun t : ℝ => Real.exp (-t * dist i j)) (-dist i j) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => -t * dist i j) (-1 * dist i j) 0 :=
      ((hasDerivAt_id (0 : ℝ)).neg).mul_const (dist i j)
    simpa using hlin.exp
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (Real.exp (-(0 + t) * dist i j) - Real.exp (-0 * dist i j)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-dist i j)) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hneg : Tendsto (fun t : ℝ => -(t⁻¹ • (Real.exp (-(0 + t) * dist i j) - Real.exp (-0 * dist i j))))
      (𝓝[≠] (0 : ℝ)) (𝓝 (dist i j)) := by
    simpa [neg_neg] using hslope.neg
  have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 fun _ hx => ne_of_gt hx
  refine (hneg.mono_left hle).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [zero_add, neg_zero, zero_mul, Real.exp_zero, smul_eq_mul]
  ring

end Helpers

/--
One direction is known: a microscopic weighting implies finite concentration (Theorem 3.1(3)).
-/
theorem hasFiniteConcentration_of_hasMicroscopicWeighting
    (h : HasMicroscopicWeighting X) : HasFiniteConcentration (distanceMatrix X) := by
  obtain ⟨g, hg⟩ := h
  have hZw : ∀ᶠ t in 𝓝[>] (0 : ℝ), similarityMatrix X t *ᵥ weighting X t = 1 := by
    filter_upwards [eventually_isUnit_det_similarityMatrix (X := X)] with t ht
    rw [weighting, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ht, Matrix.one_mulVec]
  have hlim1 : Tendsto (fun t => similarityMatrix X t *ᵥ weighting X t) (𝓝[>] (0 : ℝ))
      (𝓝 (onesMatrix X *ᵥ g)) :=
    tendsto_mulVec tendsto_similarityMatrix_nhdsGT hg
  let i₀ : X := Classical.arbitrary X
  have hsum : ∑ j, g j = 1 := by
    have hlim1_i₀ : Tendsto (fun t => (similarityMatrix X t *ᵥ weighting X t) i₀) (𝓝[>] (0 : ℝ))
        (𝓝 ((onesMatrix X *ᵥ g) i₀)) :=
      ((continuous_apply i₀).tendsto _).comp hlim1
    have hlim1_const : Tendsto (fun t => (similarityMatrix X t *ᵥ weighting X t) i₀) (𝓝[>] (0 : ℝ))
        (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hZw] with t ht
      simp [ht]
    have heq_i₀ : (onesMatrix X *ᵥ g) i₀ = 1 := tendsto_nhds_unique hlim1_i₀ hlim1_const
    simpa [onesMatrix_mulVec] using heq_i₀
  have hlimB : Tendsto (fun t => diffQuotMatrix X t *ᵥ weighting X t) (𝓝[>] (0 : ℝ))
      (𝓝 (distanceMatrix X *ᵥ g)) :=
    tendsto_mulVec tendsto_diffQuotMatrix_nhdsGT hg
  refine ⟨g, (distanceMatrix X *ᵥ g) i₀, hsum, ?_⟩
  ext i
  simp only [Function.const_apply]
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (diffQuotMatrix X t *ᵥ weighting X t) i = (diffQuotMatrix X t *ᵥ weighting X t) i₀ := by
    filter_upwards [hZw] with t hZwt
    rw [diffQuotMatrix_eq_inv_smul_ones_sub t, Matrix.smul_mulVec, Matrix.sub_mulVec,
      onesMatrix_mulVec, hZwt]
    simp
  have hi : Tendsto (fun t => (diffQuotMatrix X t *ᵥ weighting X t) i) (𝓝[>] (0 : ℝ))
      (𝓝 ((distanceMatrix X *ᵥ g) i)) :=
    ((continuous_apply i).tendsto _).comp hlimB
  have hi₀ : Tendsto (fun t => (diffQuotMatrix X t *ᵥ weighting X t) i₀) (𝓝[>] (0 : ℝ))
      (𝓝 ((distanceMatrix X *ᵥ g) i₀)) :=
    ((continuous_apply i₀).tendsto _).comp hlimB
  exact tendsto_nhds_unique hi (hi₀.congr' (heq.mono fun _ h => h.symm))

/--
Theorem 3.8: the conjecture is known when the distance matrix is invertible, and the microscopic
weighting is then the unique gauging.
-/
theorem hasMicroscopicWeighting_iff_of_isUnit (h : IsUnit (distanceMatrix X).det) :
    HasMicroscopicWeighting X ↔ HasFiniteConcentration (distanceMatrix X) := by
  refine ⟨hasFiniteConcentration_of_hasMicroscopicWeighting, ?_⟩
  rintro ⟨g, c, hsum, hDg⟩
  set D : Matrix X X ℝ := distanceMatrix X
  have hD_ne : D.det ≠ 0 := h.ne_zero
  have hc : c ≠ 0 := by
    intro hc0
    have hDg0 : D *ᵥ g = 0 := by
      rw [hDg, hc0]
      rfl
    have hg0 : g = 0 := by
      calc
        g = (1 : Matrix X X ℝ) *ᵥ g := (Matrix.one_mulVec g).symm
        _ = (D⁻¹ * D) *ᵥ g := by rw [Matrix.nonsing_inv_mul _ h]
        _ = D⁻¹ *ᵥ (D *ᵥ g) := (Matrix.mulVec_mulVec g D⁻¹ D).symm
        _ = D⁻¹ *ᵥ 0 := by rw [hDg0]
        _ = 0 := Matrix.mulVec_zero D⁻¹
    rw [hg0] at hsum
    simp at hsum
  have hDinv1 : D⁻¹ *ᵥ 1 = c⁻¹ • g := by
    have hDg_smul : D *ᵥ g = c • (1 : X → ℝ) := by
      rw [hDg]
      ext i
      simp
    have hD_cg : D *ᵥ (c⁻¹ • g) = 1 := by
      rw [Matrix.mulVec_smul, hDg_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    calc
      D⁻¹ *ᵥ 1 = D⁻¹ *ᵥ (D *ᵥ (c⁻¹ • g)) := by rw [hD_cg]
      _ = (D⁻¹ * D) *ᵥ (c⁻¹ • g) := Matrix.mulVec_mulVec (c⁻¹ • g) D⁻¹ D
      _ = (1 : Matrix X X ℝ) *ᵥ (c⁻¹ • g) := by rw [Matrix.nonsing_inv_mul _ h]
      _ = c⁻¹ • g := Matrix.one_mulVec (c⁻¹ • g)
  have hcont_inv : ContinuousAt Inv.inv D := by
    refine continuousAt_matrix_inv D ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hD_ne
  have hBinv : Tendsto (fun t => (diffQuotMatrix X t)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 D⁻¹) :=
    hcont_inv.tendsto.comp tendsto_diffQuotMatrix_nhdsGT
  have hBdet_lim : Tendsto (fun t => (diffQuotMatrix X t).det) (𝓝[>] (0 : ℝ)) (𝓝 D.det) :=
    ((continuous_id.matrix_det : Continuous (Matrix.det : Matrix X X ℝ → ℝ)).tendsto D).comp
      tendsto_diffQuotMatrix_nhdsGT
  have hBdet : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (diffQuotMatrix X t).det :=
    (hBdet_lim.eventually_ne hD_ne).mono fun _ ht => isUnit_iff_ne_zero.mpr ht
  set v : ℝ → X → ℝ := fun t => (diffQuotMatrix X t)⁻¹ *ᵥ 1
  set s : ℝ → ℝ := fun t => ∑ i, v t i
  have hv : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (c⁻¹ • g)) := by
    rw [← hDinv1]
    exact tendsto_mulVec hBinv tendsto_const_nhds
  have hs : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 c⁻¹) := by
    have hsum_cg : ∑ i, (c⁻¹ • g) i = c⁻¹ := by
      simp [← Finset.mul_sum, hsum]
    rw [← hsum_cg]
    exact tendsto_finsetSum Finset.univ fun i _ => ((continuous_apply i).tendsto _).comp hv
  have hst : Tendsto (fun t => s t - t) (𝓝[>] (0 : ℝ)) (𝓝 c⁻¹) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [sub_zero] using hs.sub hid
  have hst_ne : ∀ᶠ t in 𝓝[>] (0 : ℝ), s t - t ≠ 0 :=
    hst.eventually_ne (inv_ne_zero hc)
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), weighting X t = (s t - t)⁻¹ • v t := by
    filter_upwards [self_mem_nhdsWithin, eventually_isUnit_det_similarityMatrix (X := X), hBdet,
      hst_ne] with t (ht : 0 < t) hZ hB hs_ne
    have hBv : diffQuotMatrix X t *ᵥ v t = 1 := by
      simp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
    have hones_v : onesMatrix X *ᵥ v t = s t • (1 : X → ℝ) := by
      rw [onesMatrix_mulVec]
      ext i
      simp [s]
    have hZv : similarityMatrix X t *ᵥ v t = (s t - t) • (1 : X → ℝ) := by
      rw [similarityMatrix_eq_ones_sub_smul_diffQuot (ne_of_gt ht), Matrix.sub_mulVec,
        Matrix.smul_mulVec, hones_v, hBv, sub_smul]
    have hv_eq : v t = (s t - t) • weighting X t := by
      calc
        v t = (1 : Matrix X X ℝ) *ᵥ v t := (Matrix.one_mulVec (v t)).symm
        _ = ((similarityMatrix X t)⁻¹ * similarityMatrix X t) *ᵥ v t := by
            rw [Matrix.nonsing_inv_mul _ hZ]
        _ = (similarityMatrix X t)⁻¹ *ᵥ (similarityMatrix X t *ᵥ v t) :=
            (Matrix.mulVec_mulVec (v t) (similarityMatrix X t)⁻¹ (similarityMatrix X t)).symm
        _ = (similarityMatrix X t)⁻¹ *ᵥ ((s t - t) • (1 : X → ℝ)) := by rw [hZv]
        _ = (s t - t) • weighting X t := by rw [Matrix.mulVec_smul]; rfl
    rw [hv_eq, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
  refine ⟨g, ?_⟩
  have hinv_st : Tendsto (fun t => (s t - t)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    simpa [inv_inv] using hst.inv₀ (inv_ne_zero hc)
  have hprod : Tendsto (fun t => (s t - t)⁻¹ • v t) (𝓝[>] (0 : ℝ)) (𝓝 g) := by
    have hsmul := hinv_st.smul hv
    simpa [smul_smul, mul_inv_cancel₀ hc] using hsmul
  exact hprod.congr' (heq.mono fun _ h => h.symm)

end Arxiv.«2607.05349»
