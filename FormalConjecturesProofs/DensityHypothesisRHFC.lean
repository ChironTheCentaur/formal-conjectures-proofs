module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.PSeries

/-!
# The density hypothesis for `ζ` under the Riemann hypothesis

Definitions copied verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`
(`FormalConjecturesForMathlib/NumberTheory/RiemannZetaZeros.lean` for `Complex.zeroCountOn`,
`FormalConjectures/Wikipedia/DensityHypothesis.lean` for `DensityHypothesis.zetaZeroCount`).
The upstream theorem `DensityHypothesis.density_hypothesis_zeta_zeros` is `research open`; this
module proves its conclusion verbatim under Mathlib's `RiemannHypothesis`:

* `DensityHypothesis.density_hypothesis_zeta_zeros_of_riemannHypothesis`.

## Proof outline

Under RH, `zetaZeroCount σ T = 0` for `σ > 1/2`, so everything rests on the unconditional bound
`N(1/2, T) ≤ C_ε T^{1+ε}` for `T ≥ 2` (`DensityHypothesisRH.zetaZeroCount_half_le_rpow`), a weak
form of the Riemann–von Mangoldt bound `N(T) ≪ T log T`. It is proved here from scratch:

1. *Growth.* `ζ(s) - 1/(s-1) = ∑_{m ≥ 1} (m^{-s} - ∫_m^{m+1} x^{-s} dx)` on `Re s > 1`, written with
   closed-form telescoping terms; each term is entire and at most `‖s‖ m^{-Re s - 1}` (two mean
   value estimates), so the series is analytic on `Re s > 0` and equals Mathlib's `riemannZeta₀`
   there by the identity theorem. Hence `‖(s-1)ζ(s)‖ ≤ 1 + ‖s-1‖ ‖s‖ S(δ)` on `Re s ≥ δ`.
2. *Centre.* `‖ζ(s)‖ ≥ 2 - π²/6` on `Re s = 2`.
3. *Jensen.* Mathlib's `AnalyticOnNhd.sum_divisor_le` applied to the entire function
   `riemannZeta₁ = (s-1)ζ(s)` on discs of radii `8/5 < 19/10` centred at `2 + (k + 1/2) i` bounds
   the zeros with `k < Im s ≤ k + 1`, `1/2 ≤ Re s ≤ 1` by `O(log T)` each; summing `⌈T⌉` strips
   gives `N(1/2, T) ≤ (T + 1) log(M(T)/L)/log(19/16)`, and `log x ≤ x^ε/ε` finishes.

The orders of `ζ` and `riemannZeta₁` agree off `s = 1`, so the Jensen divisor counts exactly the
multiplicities used by `zeroCountOn`.
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace DensityHypothesisRH

/-! ## Step 1. A polynomial bound for `ζ` on `Re s > 0` -/

/-- The telescoping difference `(m+2)^w - (m+1)^w`. -/
def tele (m : ℕ) (w : ℂ) : ℂ := ((m : ℂ) + 2) ^ w - ((m : ℂ) + 1) ^ w

/-- `b_m(s) = ((m+2)^{1-s} - (m+1)^{1-s})/(1-s)`, completed at `s = 1`. -/
def bterm (m : ℕ) (s : ℂ) : ℂ := dslope (tele m) 0 (1 - s)

/-- `a_m(s) = (m+1)^{-s} - b_m(s)`. -/
def aterm (m : ℕ) (s : ℂ) : ℂ := ((m : ℂ) + 1) ^ (-s) - bterm m s

lemma tele_zero (m : ℕ) : tele m 0 = 0 := by simp [tele]

lemma differentiable_tele (m : ℕ) : Differentiable ℂ (tele m) := by
  intro w
  have h2 : ((m : ℂ) + 2) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    exact_mod_cast this.ne'
  have h1 : ((m : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  unfold tele
  exact ((differentiableAt_id.const_cpow (Or.inl h2))).sub
    (differentiableAt_id.const_cpow (Or.inl h1))

lemma differentiable_bterm (m : ℕ) : Differentiable ℂ (bterm m) := by
  have hd : DifferentiableOn ℂ (dslope (tele m) 0) univ :=
    (differentiableOn_dslope univ_mem).2 (differentiable_tele m).differentiableOn
  have hd' : Differentiable ℂ (dslope (tele m) 0) := fun z => (hd z trivial).differentiableAt
    univ_mem
  intro s
  exact (hd' (1 - s)).comp s ((differentiableAt_const _).sub differentiableAt_id)

lemma differentiable_aterm (m : ℕ) : Differentiable ℂ (aterm m) := by
  have h1 : ((m : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  intro s
  exact ((differentiableAt_id.neg).const_cpow (Or.inl h1)).sub (differentiable_bterm m s)

lemma bterm_eq {m : ℕ} {s : ℂ} (hs : s ≠ 1) :
    bterm m s = (((m : ℂ) + 2) ^ (-s + 1) / (-s + 1) - ((m : ℂ) + 1) ^ (-s + 1) / (-s + 1)) := by
  have h : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  unfold bterm
  rw [dslope_of_ne _ h, slope_def_field, tele_zero, tele]
  have e : -s + 1 = 1 - s := by ring
  rw [e]
  field_simp
  ring

/-- The key bound: `‖a_m(s)‖ ≤ ‖s‖ (m+1)^{-Re s - 1}` for `Re s > 0`, `s ≠ 1`. -/
lemma norm_aterm_le_of_ne {m : ℕ} {s : ℂ} (hσ : 0 < s.re) (hs : s ≠ 1) :
    ‖aterm m s‖ ≤ ‖s‖ * ((m : ℝ) + 1) ^ (-s.re - 1) := by
  set x0 : ℝ := (m : ℝ) + 1 with hx0
  have hx0pos : 0 < x0 := by positivity
  have hr : -s ≠ -1 := by intro h; exact hs (neg_inj.1 h)
  have hs0 : -s ≠ 0 := neg_ne_zero.2 (by rintro rfl; simp at hσ)
  -- `ψ y = y^{-s}` has derivative `-s y^{-s-1}`.
  have hψ : ∀ y ∈ Icc x0 (x0 + 1), HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s))
      ((-s) * (y : ℂ) ^ (-s - 1)) (Icc x0 (x0 + 1)) y := fun y hy =>
    (hasDerivAt_ofReal_cpow_const (by linarith [hy.1]) hs0).hasDerivWithinAt
  have hψb : ∀ y ∈ Ico x0 (x0 + 1), ‖(-s) * (y : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x0 ^ (-s.re - 1) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hx0pos hy.1
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hy0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx0pos hy.1 (by linarith)) (norm_nonneg s)
  have hψmv := norm_image_sub_le_of_norm_deriv_le_segment' hψ hψb
  -- `φ y = y^{1-s}/(1-s) - y x0^{-s}` has derivative `y^{-s} - x0^{-s}`.
  set c0 : ℂ := (x0 : ℂ) ^ (-s)
  have hφ : ∀ y ∈ Icc x0 (x0 + 1), HasDerivWithinAt
      (fun y : ℝ => (y : ℂ) ^ (-s + 1) / (-s + 1) - (y : ℂ) * c0)
      ((y : ℂ) ^ (-s) - c0) (Icc x0 (x0 + 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have h1 := hasDerivAt_ofReal_cpow_const' hy0 hr
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * c0) (1 * c0) y :=
      (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const c0
    have h3 := (h1.fun_sub h2).hasDerivWithinAt (s := Icc x0 (x0 + 1))
    rwa [one_mul] at h3
  have hφb : ∀ y ∈ Ico x0 (x0 + 1), ‖(y : ℂ) ^ (-s) - c0‖ ≤ ‖s‖ * x0 ^ (-s.re - 1) := by
    intro y hy
    have := hψmv y (Ico_subset_Icc_self hy)
    calc ‖(y : ℂ) ^ (-s) - c0‖ ≤ ‖s‖ * x0 ^ (-s.re - 1) * (y - x0) := this
      _ ≤ ‖s‖ * x0 ^ (-s.re - 1) * 1 := by
          gcongr
          linarith [hy.2]
      _ = _ := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hφ hφb (x0 + 1)
    ⟨by linarith, le_rfl⟩
  have e : aterm m s = -(((((x0 + 1 : ℝ) : ℂ) ^ (-s + 1) / (-s + 1) - ((x0 + 1 : ℝ) : ℂ) * c0)
      - (((x0 : ℝ) : ℂ) ^ (-s + 1) / (-s + 1) - ((x0 : ℝ) : ℂ) * c0))) := by
    rw [aterm, bterm_eq hs]
    simp only [c0, hx0]
    push_cast
    ring_nf
  rw [e, norm_neg]
  simpa using hmv

lemma norm_aterm_le {m : ℕ} {s : ℂ} (hσ : 0 < s.re) :
    ‖aterm m s‖ ≤ ‖s‖ * ((m : ℝ) + 1) ^ (-s.re - 1) := by
  rcases ne_or_eq s 1 with hs | rfl
  · exact norm_aterm_le_of_ne hσ hs
  set x0 : ℝ := (m : ℝ) + 1
  have hx0 : 0 < x0 := by positivity
  let F : ℂ → ℝ := fun z => ‖aterm m z‖ - ‖z‖ * x0 ^ (-z.re - 1)
  have hF : Continuous F := by
    have h1 : Continuous fun z : ℂ => x0 ^ (-z.re - 1) :=
      Continuous.rpow continuous_const (by fun_prop) (fun _ => Or.inl hx0.ne')
    exact ((differentiable_aterm m).continuous.norm).sub (continuous_norm.mul h1)
  have hlim : Tendsto F (𝓝[≠] (1 : ℂ)) (𝓝 (F 1)) := hF.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds
  have hev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), F z ≤ 0 := by
    have hre : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < z.re :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hre, self_mem_nhdsWithin] with z hz hz1
    simp only [F, sub_nonpos]
    exact norm_aterm_le_of_ne hz hz1
  have := le_of_tendsto hlim hev
  simp only [F, sub_nonpos] at this
  exact this

lemma summable_shift {p : ℝ} (hp : 1 < p) : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ (-p)) := by
  have h := (Real.summable_nat_rpow (p := -p)).2 (by linarith)
  have h' := (summable_nat_add_iff 1).2 h
  simpa [Nat.cast_add, Nat.cast_one] using h'

/-- `S δ = ∑ (m+1)^{-δ-1}`. -/
def S (δ : ℝ) : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ (-δ - 1)

lemma summable_S {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) ^ (-δ - 1)) := by
  have := summable_shift (p := δ + 1) (by linarith)
  have e : -(δ + 1) = -δ - 1 := by ring
  rwa [e] at this

lemma norm_aterm_le' {δ : ℝ} (hδ : 0 < δ) {m : ℕ} {s : ℂ} (hσ : δ ≤ s.re) :
    ‖aterm m s‖ ≤ ‖s‖ * ((m : ℝ) + 1) ^ (-δ - 1) := by
  refine (norm_aterm_le (by linarith)).trans ?_
  gcongr
  · have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

/-- `Z0 s = ∑ a_m(s)`, the continuation of `ζ(s) - 1/(s-1)` to `Re s > 0`. -/
def Z0 (s : ℂ) : ℂ := ∑' m : ℕ, aterm m s

lemma summable_aterm {s : ℂ} (hσ : 0 < s.re) : Summable fun m => aterm m s := by
  refine Summable.of_norm_bounded ((summable_S hσ).mul_left ‖s‖) fun m => ?_
  exact norm_aterm_le' hσ le_rfl

lemma norm_Z0_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hσ : δ ≤ s.re) : ‖Z0 s‖ ≤ ‖s‖ * S δ := by
  have hs : Summable fun m : ℕ => ‖s‖ * ((m : ℝ) + 1) ^ (-δ - 1) := (summable_S hδ).mul_left ‖s‖
  unfold Z0 S
  rw [← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum (fun m => ?_) ?_ hs)
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_aterm_le' hδ hσ) hs
  · exact norm_aterm_le' hδ hσ
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_aterm_le' hδ hσ) hs

lemma differentiableOn_Z0 : DifferentiableOn ℂ Z0 {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  have hs0' : 0 < s0.re := hs0
  set δ := s0.re / 2
  have hδ : 0 < δ := by positivity
  set K := ‖s0‖ + 1
  set U : Set ℂ := {s | δ < s.re} ∩ ball 0 K
  have hU : IsOpen U := ((continuous_re.isOpen_preimage _ isOpen_Ioi)).inter isOpen_ball
  have hmem : s0 ∈ U := ⟨by simp only [mem_ofPred_eq, δ]; linarith, by simp [K]⟩
  have hd : DifferentiableOn ℂ Z0 U := by
    refine differentiableOn_tsum_of_summable_norm ((summable_S hδ).mul_left K)
      (fun m => (differentiable_aterm m).differentiableOn) hU (fun m w hw => ?_)
    refine (norm_aterm_le' hδ hw.1.le).trans ?_
    gcongr
    have := hw.2
    simp only [mem_ball, dist_zero_right] at this
    exact this.le
  exact (hd.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

lemma norm_natAdd_cpow (m : ℕ) (s : ℂ) : ‖((m : ℂ) + 1) ^ s‖ = ((m : ℝ) + 1) ^ s.re := by
  have h : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, norm_cpow_eq_rpow_re_of_pos (by positivity)]

lemma sum_bterm {s : ℂ} (hs : s ≠ 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, bterm m s =
      (((N : ℂ) + 1) ^ (-s + 1) - 1) / (-s + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, bterm_eq hs]
    push_cast
    ring_nf

lemma Z0_eq_of_one_lt {s : ℂ} (hs : 1 < s.re) : Z0 s = riemannZeta s - (s - 1)⁻¹ := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hs0 : 0 < s.re := by linarith
  -- the Dirichlet series
  have hsumx : Summable fun m : ℕ => ((m : ℂ) + 1) ^ (-s) := by
    refine Summable.of_norm ?_
    simp_rw [norm_natAdd_cpow]
    simpa using summable_shift (p := s.re) hs
  have hz : HasSum (fun m : ℕ => ((m : ℂ) + 1) ^ (-s)) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simp_rw [cpow_neg, one_div]
    exact (by simpa [cpow_neg] using hsumx.hasSum)
  have hsa := summable_aterm hs0
  have hsb : Summable fun m => bterm m s := by
    have := hsumx.sub hsa
    simpa [aterm] using this
  -- the telescoping series
  have hb : HasSum (fun m => bterm m s) (s - 1)⁻¹ := by
    rw [hsb.hasSum_iff_tendsto_nat]
    simp_rw [sum_bterm hs1]
    have h0 : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (-s + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_natAdd_cpow]
      have hre : (-s + 1).re = -(s.re - 1) := by simp; ring
      rw [hre]
      have := (tendsto_rpow_neg_atTop (y := s.re - 1) (by linarith)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      exact this
    have hne : (-s + 1) ≠ 0 := by
      intro h; apply hs1; linear_combination -h
    have := (h0.sub_const 1).div_const (-s + 1)
    convert this using 2
    field_simp
    ring
  have := hz.sub hb
  rw [Z0]
  refine (HasSum.tsum_eq ?_)
  convert this using 1
  funext m
  simp [aterm]

lemma Z0_eq_riemannZeta₀ {s : ℂ} (hs : 0 < s.re) : Z0 s = riemannZeta₀ s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have h1 : AnalyticOnNhd ℂ Z0 {s : ℂ | 0 < s.re} := differentiableOn_Z0.analyticOnNhd hU
  have h2 : AnalyticOnNhd ℂ riemannZeta₀ {s : ℂ | 0 < s.re} :=
    fun z _ => differentiable_riemannZeta₀.analyticAt z
  have hconn : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hev : Z0 =ᶠ[𝓝 (2 : ℂ)] riemannZeta₀ := by
    have hre : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
    filter_upwards [hre] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    rw [Z0_eq_of_one_lt hz, riemannZeta_eq_inv_sub_add hz1]
    ring
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hconn (by norm_num) hev hs

/-- **Polynomial growth of `(s-1) ζ(s)`** on `Re s ≥ δ > 0`. -/
lemma norm_riemannZeta₁_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hσ : δ ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ 1 + ‖s - 1‖ * (‖s‖ * S δ) := by
  rw [riemannZeta₁, ← Z0_eq_riemannZeta₀ (by linarith)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul]
  gcongr
  exact norm_Z0_le hδ hσ

/-! ## Step 2. A lower bound at `Re s = 2` -/

lemma pi_sq_div_six_lt_two : Real.pi ^ 2 / 6 < 2 := by
  have := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

lemma one_lt_pi_sq_div_six : 1 < Real.pi ^ 2 / 6 := by
  have := Real.pi_gt_three
  nlinarith

/-- `L = 2 - π²/6 ∈ (0, 1)`. -/
def L : ℝ := 2 - Real.pi ^ 2 / 6

lemma L_pos : 0 < L := by have := pi_sq_div_six_lt_two; unfold L; linarith

lemma L_lt_one : L < 1 := by have := one_lt_pi_sq_div_six; unfold L; linarith

lemma norm_riemannZeta_ge {c : ℂ} (hc : c.re = 2) : L ≤ ‖riemannZeta c‖ := by
  have hc1 : 1 < c.re := by rw [hc]; norm_num
  have hsumx : Summable fun m : ℕ => ((m : ℂ) + 1) ^ (-c) := by
    refine Summable.of_norm ?_
    simp_rw [norm_natAdd_cpow]
    simpa using summable_shift (p := c.re) hc1
  have hz : HasSum (fun m : ℕ => ((m : ℂ) + 1) ^ (-c)) (riemannZeta c) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hc1]
    exact (by simpa [cpow_neg] using hsumx.hasSum)
  have hz1 : HasSum (fun m : ℕ => (((m + 1 : ℕ) : ℂ) + 1) ^ (-c)) (riemannZeta c - 1) := by
    have := (hasSum_nat_add_iff' 1).2 hz
    simpa using this
  have hr : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
    simpa [Finset.sum_range_succ] using this
  have hb := hz1.norm_le_of_bounded hr (fun n => by
    rw [norm_natAdd_cpow]
    simp only [neg_re, hc]
    push_cast
    rw [show ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 by ring, Real.rpow_neg (by positivity)]
    norm_num)
  have h3 := norm_sub_norm_le (1 : ℂ) (riemannZeta c)
  rw [norm_sub_rev, norm_one] at h3
  unfold L
  linarith

/-- The centre of the `k`-th disc. -/
def ctr (k : ℕ) : ℂ := 2 + (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * I

lemma ctr_re (k : ℕ) : (ctr k).re = 2 := by simp [ctr]

lemma ctr_im (k : ℕ) : (ctr k).im = (k : ℝ) + 1 / 2 := by simp [ctr]

lemma norm_riemannZeta₁_ctr (k : ℕ) : L ≤ ‖riemannZeta₁ (ctr k)‖ := by
  have hc1 : ctr k ≠ 1 := by intro h; have := congrArg re h; simp [ctr_re] at this
  have e : riemannZeta₁ (ctr k) = (ctr k - 1) * riemannZeta (ctr k) := by
    rw [riemannZeta_eq_inv_sub_mul hc1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hc1), one_mul]
  rw [e, norm_mul]
  have h1 : 1 ≤ ‖ctr k - 1‖ := by
    have := abs_re_le_norm (ctr k - 1)
    simp [ctr_re] at this
    norm_num at this
    linarith
  have h2 := norm_riemannZeta_ge (ctr_re k)
  nlinarith [L_pos]

/-! ## Step 3. Jensen's inequality on each unit strip -/

/-- The bound for `‖(s-1)ζ(s)‖` on every circle used below, at height `T`. -/
def M (T : ℝ) : ℝ := 1 + (T + 7) * ((T + 6) * S (1 / 10))

lemma S_nonneg (δ : ℝ) : 0 ≤ S δ := tsum_nonneg fun m => by positivity

lemma one_le_M {T : ℝ} (hT : 0 ≤ T) : 1 ≤ M T := by
  unfold M
  have := S_nonneg (1 / 10)
  have : 0 ≤ (T + 7) * ((T + 6) * S (1 / 10)) := by positivity
  linarith

lemma divisor_sum_le {T : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : (k : ℝ) < T + 1) :
    ((∑ᶠ u, MeromorphicOn.divisor riemannZeta₁ (closedBall (ctr k) |(8 / 5 : ℝ)|) u : ℤ) : ℝ)
      ≤ Real.log (M T / L) / Real.log ((19 / 10) / (8 / 5)) := by
  have han : AnalyticOnNhd ℂ riemannZeta₁ (closedBall (ctr k) |(19 / 10 : ℝ)|) :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have hc0 : riemannZeta₁ (ctr k) ≠ 0 := by
    intro h; have := norm_riemannZeta₁_ctr k; rw [h, norm_zero] at this; linarith [L_pos]
  have hM := one_le_M hT
  have hbound : ∀ z ∈ sphere (ctr k) |(19 / 10 : ℝ)|, ‖riemannZeta₁ z‖ ≤ M T := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    have habs : |(19 / 10 : ℝ)| = 19 / 10 := abs_of_pos (by norm_num)
    rw [habs] at hz
    have hre : (1 / 10 : ℝ) ≤ z.re := by
      have := abs_re_le_norm (z - ctr k)
      rw [hz, sub_re, ctr_re] at this
      have := (abs_le.1 this).1
      linarith
    have hctr : ‖ctr k‖ ≤ (k : ℝ) + 5 / 2 := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [ctr_re, ctr_im, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity)]
      linarith
    have hz' : ‖z‖ ≤ T + 6 := by
      have := norm_le_norm_add_norm_sub' z (ctr k)
      have h2 : ‖z‖ ≤ ‖ctr k‖ + ‖z - ctr k‖ := by
        calc ‖z‖ = ‖ctr k + (z - ctr k)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    have hz1 : ‖z - 1‖ ≤ T + 7 := by
      have := norm_sub_le z 1
      rw [norm_one] at this
      linarith
    refine (norm_riemannZeta₁_le (by norm_num) hre).trans ?_
    unfold M
    have hS := S_nonneg (1 / 10)
    gcongr
  have hJ := AnalyticOnNhd.sum_divisor_le (c := ctr k) (r := 8 / 5) (R := 19 / 10)
    (by norm_num) (by norm_num [abs_of_pos]) hM han hc0 hbound
  refine hJ.trans ?_
  have hlog : 0 < Real.log ((19 / 10) / (8 / 5) : ℝ) := Real.log_pos (by norm_num)
  have hc' := norm_riemannZeta₁_ctr k
  refine div_le_div_of_nonneg_right ?_ hlog.le
  refine Real.log_le_log (div_pos (by linarith) (L_pos.trans_le hc')) ?_
  exact div_le_div_of_nonneg_left (by linarith) L_pos hc'

/-! ## Step 4. Orders of `ζ` and of `(s-1)ζ(s)` agree off `s = 1` -/

lemma analyticOrderAt_riemannZeta_eq {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s = analyticOrderAt riemannZeta₁ s := by
  have hev : riemannZeta =ᶠ[𝓝 s] (fun z => (z - 1)⁻¹) * riemannZeta₁ := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact riemannZeta_eq_inv_sub_mul hz
  have ha : AnalyticAt ℂ (fun z : ℂ => (z - 1)⁻¹) s :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 hs)
  have h0 : analyticOrderAt (fun z : ℂ => (z - 1)⁻¹) s = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (inv_ne_zero (sub_ne_zero.2 hs)))
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul ha (differentiable_riemannZeta₁.analyticAt s),
    h0, zero_add]

lemma analyticOrderAt_riemannZeta₁_ne_top (s : ℂ) : analyticOrderAt riemannZeta₁ s ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ riemannZeta₁ univ :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have h2 : analyticOrderAt riemannZeta₁ (ctr 0) ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.2 (Or.inr ?_)]
    · simp
    · intro h; have := norm_riemannZeta₁_ctr 0; rw [h, norm_zero] at this; linarith [L_pos]
  exact han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial trivial h2

lemma divisor_eq_order {s : ℂ} (hs : s ≠ 1) {U : Set ℂ} (hU : s ∈ U) :
    MeromorphicOn.divisor riemannZeta₁ U s = (analyticOrderNatAt riemannZeta s : ℤ) := by
  have han : AnalyticOnNhd ℂ riemannZeta₁ U := fun z _ => differentiable_riemannZeta₁.analyticAt z
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han hU, analyticOrderNatAt,
    analyticOrderAt_riemannZeta_eq hs]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (analyticOrderAt_riemannZeta₁_ne_top s)
  rw [← hn]
  simp

end DensityHypothesisRH

/-! ## The `formal-conjectures` definitions (verbatim) -/

namespace Complex

/-- The multiplicity-weighted count of zeros of `f : ℂ → ℂ` in `S : Set ℂ`, summing
`analyticOrderNatAt f s` over `s ∈ S`. Points where `f s ≠ 0` or `f` is not analytic contribute
`0`. -/
noncomputable def zeroCountOn (f : ℂ → ℂ) (S : Set ℂ) : ℕ :=
  ∑ᶠ s ∈ S, analyticOrderNatAt f s

theorem analyticOrderNatAt_eq_zero_of_ne_zero {f : ℂ → ℂ} {s : ℂ} (h : f s ≠ 0) :
    analyticOrderNatAt f s = 0 := by
  simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr h)]

theorem zeroCountOn_eq_zero_of_forall_ne_zero {f : ℂ → ℂ} {S : Set ℂ}
    (h : ∀ s ∈ S, f s ≠ 0) : zeroCountOn f S = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun _ hs =>
    analyticOrderNatAt_eq_zero_of_ne_zero (h _ hs)

theorem zeroCountOn_sep_eq_zero (f : ℂ → ℂ) (S : Set ℂ) :
    zeroCountOn f {s ∈ S | f s = 0} = zeroCountOn f S := by
  refine finsum_mem_inter_support_eq' _ _ _ fun s hs => ⟨And.left, fun hsS => ⟨hsS, ?_⟩⟩
  by_contra hnz
  exact Function.mem_support.mp hs (analyticOrderNatAt_eq_zero_of_ne_zero hnz)

end Complex

namespace DensityHypothesis

/-- Multiplicity-weighted count $N(\sigma, T)$ of zeros of $\zeta(s)$ inside
$\{s \in \mathbb{C} \mid \sigma \le \operatorname{Re}(s) \le 1 \text{ and } 0 <
\operatorname{Im}(s) \le T\}$ (half the symmetric count $|\operatorname{Im}(s)| \le T$). -/
noncomputable abbrev zetaZeroCount (σ T : ℝ) : ℕ :=
  Complex.zeroCountOn riemannZeta
    {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}

end DensityHypothesis

namespace DensityHypothesisRH

open DensityHypothesis

/-! ## Step 5. `N(1/2, T) ≤ (T + 1) log(M T / L) / log(19/16)` (unconditional) -/

theorem zetaZeroCount_half_le {T : ℝ} (hT : 0 ≤ T) :
    (zetaZeroCount (1 / 2) T : ℝ) ≤
      (T + 1) * (Real.log (M T / L) / Real.log ((19 / 10) / (8 / 5))) := by
  set J := Real.log (M T / L) / Real.log ((19 / 10) / (8 / 5)) with hJdef
  have hJ : 0 ≤ J := by
    have h1 : 1 ≤ M T / L := by
      rw [le_div_iff₀ L_pos]; linarith [one_le_M hT, L_lt_one]
    exact div_nonneg (Real.log_nonneg h1) (Real.log_nonneg (by norm_num))
  set Sset : Set ℂ := {s : ℂ | 1 / 2 ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}
  set A : Set ℂ := {s ∈ Sset | riemannZeta s = 0}
  have hA : A.Finite := by
    refine ((isCompact_closedBall (0 : ℂ) (T + 1)).inter_riemannZetaZeros_finite).subset ?_
    rintro s ⟨⟨h1, h2, h3, h4⟩, h5⟩
    refine ⟨?_, h5⟩
    rw [mem_closedBall, dist_zero_right]
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_nonneg (by linarith), abs_of_pos h3]
    linarith
  have hcount : (zetaZeroCount (1 / 2) T : ℝ) =
      ∑ s ∈ hA.toFinset, (analyticOrderNatAt riemannZeta s : ℝ) := by
    simp only [zetaZeroCount]
    rw [← Complex.zeroCountOn_sep_eq_zero, Complex.zeroCountOn,
      finsum_mem_eq_finite_toFinset_sum _ hA]
    push_cast
    rfl
  rw [hcount]
  set K := ⌈T⌉₊
  set g : ℂ → ℕ := fun s => ⌈s.im⌉₊ - 1
  have hmaps : ∀ s ∈ hA.toFinset, g s ∈ Finset.range K := by
    intro s hs
    rw [Set.Finite.mem_toFinset] at hs
    rw [Finset.mem_range]
    have h1 : 1 ≤ ⌈s.im⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      rw [ne_eq, Nat.ceil_eq_zero, not_le]; exact hs.1.2.2.1)
    have h2 : ⌈s.im⌉₊ ≤ K := Nat.ceil_le_ceil hs.1.2.2.2
    simp only [g]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hK : (K : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT).le
  calc ∑ k ∈ Finset.range K, ∑ s ∈ hA.toFinset with g s = k,
        (analyticOrderNatAt riemannZeta s : ℝ)
      ≤ ∑ _k ∈ Finset.range K, J := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hkT : (k : ℝ) < T + 1 := by
          have : (k : ℝ) < K := by exact_mod_cast hk
          linarith
        set B := closedBall (ctr k) |(8 / 5 : ℝ)|
        set D := MeromorphicOn.divisor riemannZeta₁ B
        set F := hA.toFinset.filter fun s => g s = k
        have hFB : ∀ s ∈ F, s ∈ B ∧ s ≠ 1 := by
          intro s hs
          rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hs
          obtain ⟨⟨⟨h1, h2, h3, h4⟩, -⟩, hg⟩ := hs
          have hceil : ⌈s.im⌉₊ = k + 1 := by
            have h1' : 1 ≤ ⌈s.im⌉₊ := Nat.one_le_iff_ne_zero.2 (by
              rw [ne_eq, Nat.ceil_eq_zero, not_le]; exact h3)
            simp only [g] at hg
            omega
          rw [Nat.ceil_eq_iff (by omega)] at hceil
          simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one] at hceil
          refine ⟨?_, ?_⟩
          · rw [mem_closedBall, dist_eq_norm, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 5)]
            have hsq : ‖s - ctr k‖ ^ 2 ≤ (8 / 5) ^ 2 := by
              rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, ctr_re, ctr_im]
              nlinarith [hceil.1, hceil.2]
            nlinarith [norm_nonneg (s - ctr k)]
          · rintro rfl; simp at h3
        have hsupp : (Function.support D).Finite :=
          D.finiteSupport (isCompact_closedBall _ _)
        have hle : ∑ s ∈ F, (analyticOrderNatAt riemannZeta s : ℤ) ≤ ∑ᶠ u, D u := by
          rw [finsum_eq_sum_of_support_subset D (s := F ∪ hsupp.toFinset)
            (by intro u hu; simp [hu])]
          calc ∑ s ∈ F, (analyticOrderNatAt riemannZeta s : ℤ) = ∑ s ∈ F, D s :=
                Finset.sum_congr rfl fun s hs =>
                  (divisor_eq_order (hFB s hs).2 (hFB s hs).1).symm
            _ ≤ ∑ u ∈ F ∪ hsupp.toFinset, D u :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
                  fun u _ _ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg
                    (fun z _ => differentiable_riemannZeta₁.analyticAt z) u
        have hle' : (∑ s ∈ F, (analyticOrderNatAt riemannZeta s : ℝ)) ≤
            ((∑ᶠ u, D u : ℤ) : ℝ) := by
          have := (Int.cast_le (R := ℝ)).2 hle
          push_cast at this
          exact this
        exact hle'.trans (divisor_sum_le hT hkT)
    _ = K * J := by simp
    _ ≤ (T + 1) * J := by gcongr

/-! ## Step 6. `N(1/2, T) ≤ C T^{1+ε}` for `T ≥ 2` (unconditional) -/

theorem zetaZeroCount_half_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaZeroCount (1 / 2) T : ℝ) ≤ C * T ^ (1 + ε) := by
  set S0 := S (1 / 10)
  have hS0 : 0 ≤ S0 := S_nonneg _
  set Q := 1 + 18 * S0
  set lam := Real.log ((19 / 10) / (8 / 5) : ℝ)
  have hlam : 0 < lam := Real.log_pos (by norm_num)
  set A := Real.log Q - Real.log L
  have hA : 0 ≤ A := by
    have h1 : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
    have h2 : Real.log L < 0 := Real.log_neg L_pos L_lt_one
    linarith
  refine ⟨2 * (A + 2 / ε) / lam, by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hTe : 1 ≤ T ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hMQ : M T ≤ Q * T ^ 2 := by
    have h1 : (T + 7) * (T + 6) ≤ 18 * T ^ 2 := by nlinarith
    have h2 : 1 ≤ T ^ 2 := by nlinarith
    have : M T = 1 + (T + 7) * (T + 6) * S0 := by unfold M; ring
    rw [this]
    nlinarith
  have hMpos : 0 < M T := by linarith [one_le_M hT0.le]
  have hlogT : Real.log T ≤ T ^ ε / ε := Real.log_le_rpow_div hT0.le hε
  have hlogM : Real.log (M T / L) ≤ (A + 2 / ε) * T ^ ε := by
    rw [Real.log_div hMpos.ne' L_pos.ne']
    have h1 : Real.log (M T) ≤ Real.log Q + 2 * Real.log T := by
      have hQ : 0 < Q := by linarith
      calc Real.log (M T) ≤ Real.log (Q * T ^ 2) := Real.log_le_log hMpos hMQ
        _ = Real.log Q + 2 * Real.log T := by
          rw [Real.log_mul hQ.ne' (by positivity), Real.log_pow]; push_cast; ring
    have h2 : 2 * Real.log T ≤ 2 / ε * T ^ ε := by
      have := mul_le_mul_of_nonneg_left hlogT (by norm_num : (0 : ℝ) ≤ 2)
      calc 2 * Real.log T ≤ 2 * (T ^ ε / ε) := this
        _ = 2 / ε * T ^ ε := by ring
    have h3 : A ≤ A * T ^ ε := le_mul_of_one_le_right hA hTe
    nlinarith
  have hmain := zetaZeroCount_half_le hT0.le
  refine hmain.trans ?_
  rw [Real.rpow_add hT0, Real.rpow_one]
  have hJ : Real.log (M T / L) / lam ≤ (A + 2 / ε) * T ^ ε / lam :=
    div_le_div_of_nonneg_right hlogM hlam.le
  have hJ0 : 0 ≤ Real.log (M T / L) / lam := by
    refine div_nonneg (Real.log_nonneg ?_) hlam.le
    rw [le_div_iff₀ L_pos]; linarith [one_le_M hT0.le, L_lt_one]
  calc (T + 1) * (Real.log (M T / L) / lam) ≤ (2 * T) * ((A + 2 / ε) * T ^ ε / lam) := by
        gcongr; linarith
    _ = 2 * (A + 2 / ε) / lam * (T * T ^ ε) := by ring

end DensityHypothesisRH

namespace DensityHypothesis

/-- **RH ⇒ the density hypothesis**, with the conclusion of `density_hypothesis_zeta_zeros`
verbatim: under `RiemannHypothesis`, for every `ε > 0` there is `C > 0` with
`N(σ, T) ≤ C T^{2(1-σ)+ε}` for all `1/2 ≤ σ ≤ 1` and `T ≥ 2`. -/
theorem density_hypothesis_zeta_zeros_of_riemannHypothesis (hRH : RiemannHypothesis) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε) := by
  obtain ⟨C, hC, hbound⟩ := DensityHypothesisRH.zetaZeroCount_half_le_rpow hε
  refine ⟨C, hC, fun σ T hσ _ hT => ?_⟩
  rcases hσ.lt_or_eq with hσ | rfl
  · -- under RH there are no zeros with `Re s > 1/2`
    have h0 : zetaZeroCount σ T = 0 := by
      refine Complex.zeroCountOn_eq_zero_of_forall_ne_zero fun s hs hz => ?_
      have hs1 : s ≠ 1 := by rintro rfl; simp at hs
      have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
        rintro ⟨n, rfl⟩
        have := hs.1
        simp at this
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have := hRH s hz htriv hs1
      linarith [hs.1]
    rw [h0, Nat.cast_zero]
    have : 0 < T := by linarith
    positivity
  · have e : (2 * (1 - 1 / 2) + ε : ℝ) = 1 + ε := by ring
    rw [e]
    exact hbound T hT

end DensityHypothesis
