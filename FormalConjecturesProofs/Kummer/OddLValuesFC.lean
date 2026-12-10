module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries

/-!
# Odd Dirichlet L-values at `0` and `1` (FC-P42, Kummer rung K3)

For a prime `p` and an odd Dirichlet character `χ` mod `p` (`χ (-1) = -1`), with the generalised
Bernoulli number `B₁χ = (1/p) ∑_{a=1}^{p-1} a χ(a)`:

* `KummerOddLValues.LFunction_zero_eq_neg_B1`: `L(0, χ) = -B₁χ`;
* `KummerOddLValues.norm_LFunction_one`: `‖L(1, χ)‖ = π ‖B₁χ‖ / √p`.

(No oddness hypothesis on `p` is needed: there is no odd character mod `2`.)

## Route (own)

1. **Hurwitz zeta at `0`** (`hurwitzZeta_zero_of_mem_Ioo`): `ζ(0, x) = 1/2 - x` for `0 < x < 1`.
   On `re s > 1`, `ζ(s, x) = ζ(s) + (1 - x) s ζ(s + 1) + R(s)` with
   `R(s) = ∑ₙ [(n+x)^{-s} - (n+1)^{-s} - (1-x) s (n+1)^{-s-1}]`, a sum of second-order Taylor
   remainders of `t ↦ t^{-s}` at `n + 1`; two mean-value steps bound its terms by
   `C (n + x)^{-7/4}` uniformly on a bounded box around `0`, so `R` is holomorphic there and
   `R(0) = 0`. The identity theorem on a convex open set avoiding `0` and `1` (with `0` on its
   boundary) carries the equation down to `0`, where `s ζ(s+1) → 1` (residue of `ζ`) and
   `ζ(0) = -1/2`.
2. `L(0, χ) = ∑_{j} χ(j) ζ(0, j/p)` (Mathlib's definition of `LFunction`), so
   `L(0,χ) = (1/2)∑χ - (1/p)∑ j χ(j) = -B₁χ` since `χ ≠ 1`.
3. **Value at `1`**: `χ⁻¹` is primitive (prime modulus, nontrivial), so Mathlib's functional
   equation `IsPrimitive.completedLFunction_one_sub` at `s = 1` reads
   `L(0, χ⁻¹) Γℝ(1) = p^{1/2} w(χ⁻¹) L(1, χ) Γℝ(2)`; `Γℝ(1) = 1`, `Γℝ(2) = 1/π`, and
   `‖w‖ = ‖τ(χ⁻¹)‖/√p = 1` from `τ(χ) τ(χ⁻¹) = p` (Mathlib `gaussSum_mul_gaussSum_eq_card`,
   `star_gaussSum_eq`). Finally `B₁(χ⁻¹) = conj B₁χ`.
-/

set_option autoImplicit false

@[expose] public section

open Complex Filter Topology Set HurwitzZeta

namespace KummerOddLValues

lemma hasDerivAt_ofReal_cpow {u : ℝ} (hu : 0 < u) (c : ℂ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ c) (c * (u : ℂ) ^ (c - 1)) u :=
  (hasStrictDerivAt_cpow_const (ofReal_mem_slitPlane.2 hu)).hasDerivAt.comp_ofReal

/-- `u ^ (-σ - 2) ≤ x⁻⁶ (n + x)^(-7/4)` for `u ≥ n + x`, `0 < x ≤ 1`, `-1/4 < σ < 4`. -/
lemma rpow_bound {x u σ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (n : ℕ) (hu : (n : ℝ) + x ≤ u)
    (hσ : -1 / 4 < σ) (hσ' : σ < 4) :
    u ^ (-σ - 2) ≤ x ^ (-6 : ℝ) * ((n : ℝ) + x) ^ (-(7 / 4) : ℝ) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnx : 0 < (n : ℝ) + x := by positivity
  have hu0 : 0 < u := hnx.trans_le hu
  have hx6 : 1 ≤ x ^ (-6 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by norm_num)
  rcases le_or_gt 1 u with h1 | h1
  · calc u ^ (-σ - 2) ≤ u ^ (-(7 / 4) : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ ≤ ((n : ℝ) + x) ^ (-(7 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos hnx hu (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hx6
  · have hnx1 : (n : ℝ) + x < 1 := hu.trans_lt h1
    have hxu : x ≤ u := by linarith
    calc u ^ (-σ - 2) ≤ u ^ (-6 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hu0 h1.le (by linarith)
      _ ≤ x ^ (-6 : ℝ) := Real.rpow_le_rpow_of_nonpos hx hxu (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
            (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hnx hnx1.le (by norm_num))

/-- The Taylor-remainder term. -/
noncomputable def term (x : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + x) ^ (-s) - ((n : ℂ) + 1) ^ (-s) - (1 - x) * s * ((n : ℂ) + 1) ^ (-s - 1)

lemma norm_term_le {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {s : ℂ} (hs : -1 / 4 < s.re)
    (hs' : ‖s‖ < 4) (n : ℕ) :
    ‖term x s n‖ ≤ 20 * (x ^ (-6 : ℝ) * ((n : ℝ) + x) ^ (-(7 / 4) : ℝ)) := by
  set B := x ^ (-6 : ℝ) * ((n : ℝ) + x) ^ (-(7 / 4) : ℝ)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnx : 0 < (n : ℝ) + x := by positivity
  have hσ4 : s.re < 4 := (re_le_norm s).trans_lt hs'
  have hs1 : ‖s + 1‖ ≤ 5 := (norm_add_le _ _).trans (by simp; linarith)
  -- inner step: ‖(n+1)^(-s-1) - t^(-s-1)‖ ≤ ‖s+1‖ B for t ∈ [n+x, n+1]
  have inner : ∀ t ∈ Icc ((n : ℝ) + x) (n + 1),
      ‖((n : ℂ) + 1) ^ (-s - 1) - (t : ℂ) ^ (-s - 1)‖ ≤ ‖s + 1‖ * B := by
    intro t ht
    have hderiv : ∀ u ∈ Icc t ((n : ℝ) + 1), HasDerivWithinAt (fun y : ℝ ↦ (y : ℂ) ^ (-s - 1))
        ((-s - 1) * (u : ℂ) ^ (-s - 1 - 1)) (Icc t (n + 1)) u := fun u hu ↦
      (hasDerivAt_ofReal_cpow (hnx.trans_le (ht.1.trans hu.1)) _).hasDerivWithinAt
    have hbd : ∀ u ∈ Ico t ((n : ℝ) + 1), ‖(-s - 1) * (u : ℂ) ^ (-s - 1 - 1)‖ ≤ ‖s + 1‖ * B := by
      intro u hu
      have hu0 : 0 < u := hnx.trans_le (ht.1.trans hu.1)
      rw [norm_mul, show -s - 1 = -(s + 1) by ring, norm_neg,
        norm_cpow_eq_rpow_re_of_pos hu0]
      gcongr
      have := rpow_bound hx hx1.le n (ht.1.trans hu.1) hs hσ4
      convert this using 2
      simp; ring
    have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbd (n + 1) ⟨ht.2, le_rfl⟩
    calc _ = ‖((((n : ℝ) + 1 : ℝ) : ℂ)) ^ (-s - 1) - (t : ℂ) ^ (-s - 1)‖ := by push_cast; rfl
      _ ≤ ‖s + 1‖ * B * ((n : ℝ) + 1 - t) := this
      _ ≤ ‖s + 1‖ * B * 1 := by gcongr; linarith [ht.1]
      _ = _ := mul_one _
  -- outer step
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-s) + s * ((n : ℂ) + 1) ^ (-s - 1) * t
  have hg : ∀ t ∈ Icc ((n : ℝ) + x) (n + 1), HasDerivWithinAt g
      (s * (((n : ℂ) + 1) ^ (-s - 1) - (t : ℂ) ^ (-s - 1))) (Icc ((n : ℝ) + x) (n + 1)) t := by
    intro t ht
    have h1 := hasDerivAt_ofReal_cpow (hnx.trans_le ht.1) (-s)
    have h2 := ((hasDerivAt_id t).ofReal_comp).const_mul (s * ((n : ℂ) + 1) ^ (-s - 1))
    exact ((h1.add h2).congr_deriv (by simp; ring)).hasDerivWithinAt
  have hgb : ∀ t ∈ Ico ((n : ℝ) + x) (n + 1),
      ‖s * (((n : ℂ) + 1) ^ (-s - 1) - (t : ℂ) ^ (-s - 1))‖ ≤ 20 * B := by
    intro t ht
    rw [norm_mul]
    have hB : 0 ≤ B := by positivity
    calc ‖s‖ * ‖((n : ℂ) + 1) ^ (-s - 1) - (t : ℂ) ^ (-s - 1)‖ ≤ 4 * (5 * B) := by
          gcongr
          exact (inner t (Ico_subset_Icc_self ht)).trans (by gcongr)
      _ = 20 * B := by ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' hg hgb (n + 1) ⟨by linarith, le_rfl⟩
  have heq : term x s n = -(g ((n : ℝ) + 1) - g ((n : ℝ) + x)) := by
    simp only [term, g]; push_cast
    ring
  rw [heq, norm_neg]
  calc _ ≤ 20 * B * ((n : ℝ) + 1 - (n + x)) := this
    _ ≤ 20 * B * 1 := by gcongr; linarith
    _ = _ := mul_one _


lemma summable_bound {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ 20 * (x ^ (-6 : ℝ) * ((n : ℝ) + x) ^ (-(7 / 4) : ℝ))) := by
  refine (Summable.mul_left _ (Summable.mul_left _ ?_))
  have := (Real.summable_one_div_nat_add_rpow x (7 / 4)).2 (by norm_num)
  refine this.congr fun n ↦ ?_
  have hnx : 0 < (n : ℝ) + x := by positivity
  rw [abs_of_pos hnx, Real.rpow_neg hnx.le, one_div]

/-- The series identity on `re s > 1`. -/
lemma hurwitz_eq_of_one_lt_re {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {s : ℂ} (hs : 1 < s.re) :
    hurwitzZeta (x : UnitAddCircle) s =
      riemannZeta s + (1 - x) * (s * riemannZeta (s + 1)) + ∑' n, term x s n := by
  have h1 : (((1 : ℝ) : UnitAddCircle)) = 0 := by
    rw [show ((1 : ℝ) : UnitAddCircle) = ((1 : ℝ) : AddCircle (1 : ℝ)) from rfl,
      AddCircle.coe_period]
  have hz := hasSum_hurwitzZeta_of_one_lt_re ⟨hx.le, hx1.le⟩ hs
  have hζ : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + ((1 : ℝ) : ℂ)) ^ s) (riemannZeta s) := by
    have := hasSum_hurwitzZeta_of_one_lt_re (a := 1) ⟨zero_le_one, le_rfl⟩ hs
    rwa [h1, hurwitzZeta_zero] at this
  have hs1 : 1 < (s + 1).re := by simp; linarith
  have hζ1 : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + ((1 : ℝ) : ℂ)) ^ (s + 1)) (riemannZeta (s + 1)) := by
    have := hasSum_hurwitzZeta_of_one_lt_re (a := 1) ⟨zero_le_one, le_rfl⟩ hs1
    rwa [h1, hurwitzZeta_zero] at this
  have hT : HasSum (term x s) (hurwitzZeta (x : UnitAddCircle) s - riemannZeta s -
      (1 - x) * s * riemannZeta (s + 1)) := by
    refine ((hz.sub hζ).sub (hζ1.mul_left ((1 - x) * s))).congr_fun fun n ↦ ?_
    simp only [term, ofReal_one, one_div, ← cpow_neg, neg_add']
  rw [hT.tsum_eq]; ring


lemma differentiableAt_term (x : ℝ) (hx : 0 < x) (n : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (fun s ↦ term x s n) s := by
  have h1 : ((n : ℂ) + x) ≠ 0 := by norm_cast; positivity
  have h2 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  exact ((differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2))).sub
    (((differentiableAt_const _).mul differentiableAt_id).mul
      ((differentiableAt_id.neg.sub_const 1).const_cpow (Or.inl h2)))

/-- **Hurwitz zeta at `0`**: `ζ(0, x) = 1/2 - x` for `0 < x < 1`. -/
theorem hurwitzZeta_zero_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hurwitzZeta (x : UnitAddCircle) 0 = 1 / 2 - x := by
  obtain ⟨hx0, hx1⟩ := hx
  set U : Set ℂ := {s | -1 / 4 < s.re} ∩ Metric.ball 0 4 with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  set R : ℂ → ℂ := fun s ↦ ∑' n, term x s n with hRdef
  have hR : DifferentiableOn ℂ R U :=
    differentiableOn_tsum_of_summable_norm (summable_bound hx0)
      (fun n ↦ fun s _ ↦ (differentiableAt_term x hx0 n s).differentiableWithinAt) hUo
      (fun n s hs ↦ norm_term_le hx0 hx1 hs.1 (by simpa using hs.2) n)
  set V : Set ℂ := U ∩ {s | 0 < s.im} with hV
  have hVo : IsOpen V := hUo.inter (isOpen_lt continuous_const continuous_im)
  have hVc : Convex ℝ V :=
    ((convex_halfSpace_re_gt _).inter (convex_ball _ _)).inter (convex_halfSpace_im_gt _)
  set G : ℂ → ℂ := fun s ↦ riemannZeta s + (1 - x) * (s * riemannZeta (s + 1)) + R s with hG
  have hne1 : ∀ s ∈ V, s ≠ 1 := fun s hs h ↦ by
    have := hs.2; simp [h] at this
  have hF : AnalyticOnNhd ℂ (hurwitzZeta (x : UnitAddCircle)) V := by
    refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) hVo
    exact (differentiableAt_hurwitzZeta _ (hne1 s hs)).differentiableWithinAt
  have hGa : AnalyticOnNhd ℂ G V := by
    refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) hVo
    have hs0 : s + 1 ≠ 1 := fun h ↦ by
      have : s = 0 := by linear_combination h
      have := hs.2; simp [*] at this
    refine DifferentiableWithinAt.add (DifferentiableWithinAt.add ?_ ?_) ((hR s hs.1).mono inter_subset_left)
    · exact (differentiableAt_riemannZeta (hne1 s hs)).differentiableWithinAt
    · exact ((differentiableAt_id.mul ((differentiableAt_riemannZeta hs0).comp s
        (differentiableAt_id.add_const 1))).const_mul _).differentiableWithinAt
  have hz0 : (2 + I : ℂ) ∈ V := by
    refine ⟨⟨by simp; norm_num, ?_⟩, by simp⟩
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖(2 + I : ℂ)‖ ≤ ‖(2 : ℂ)‖ + ‖I‖ := norm_add_le _ _
      _ < 4 := by simp; norm_num
  have hEq : EqOn (hurwitzZeta (x : UnitAddCircle)) G V := by
    refine hF.eqOn_of_preconnected_of_eventuallyEq hGa hVc.isPreconnected hz0 ?_
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 + I) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [this] with s hs using hurwitz_eq_of_one_lt_re hx0 hx1 hs
  -- approach `0` along the positive imaginary axis
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) * I
  have hf : Tendsto f (𝓝[>] 0) (𝓝 0) :=
    ((continuous_ofReal.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hf' : Tendsto f (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hf, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      simp [f, ht.ne']⟩
  have hfV : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ V := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    refine ⟨⟨by simp [f]; norm_num, ?_⟩, by simpa [f] using ht.1⟩
    rw [Metric.mem_ball, dist_zero_right]
    simp [f, abs_of_pos ht.1]; linarith [ht.2]
  have hlimF : Tendsto (fun t ↦ hurwitzZeta (x : UnitAddCircle) (f t)) (𝓝[>] 0)
      (𝓝 (hurwitzZeta (x : UnitAddCircle) 0)) :=
    (differentiableAt_hurwitzZeta _ (by norm_num : (0 : ℂ) ≠ 1)).continuousAt.tendsto.comp hf
  have hres : Tendsto (fun s ↦ s * riemannZeta (s + 1)) (𝓝[≠] 0) (𝓝 1) := by
    have hshift : Tendsto (fun s : ℂ ↦ s + 1) (𝓝[≠] 0) (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const : Continuous fun s : ℂ ↦ s + 1).tendsto' 0 1 (by simp)).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s (hs : s ≠ 0) ↦ by simpa using hs⟩
    refine (riemannZeta_residue_one.comp hshift).congr fun s ↦ ?_
    simp
  have h0U : (0 : ℂ) ∈ U := ⟨by simp; norm_num, by simp⟩
  have hR0 : R 0 = 0 := by simp [hRdef, term]
  have hlimG : Tendsto (fun t ↦ G (f t)) (𝓝[>] 0)
      (𝓝 (riemannZeta 0 + (1 - x) * 1 + R 0)) := by
    refine ((((differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).continuousAt.tendsto.comp
      hf).add ((hres.comp hf').const_mul _)).add ?_)
    exact ((hR.continuousOn.continuousAt (hUo.mem_nhds h0U)).tendsto.comp hf)
  have hlimG' : Tendsto (fun t ↦ hurwitzZeta (x : UnitAddCircle) (f t)) (𝓝[>] 0)
      (𝓝 (riemannZeta 0 + (1 - x) * 1 + R 0)) :=
    hlimG.congr' (by filter_upwards [hfV] with t ht using (hEq ht).symm)
  rw [tendsto_nhds_unique hlimF hlimG', hR0, riemannZeta_zero]
  ring


/-- The first generalised Bernoulli number `B₁χ = (1/p) ∑_{a=1}^{p-1} a χ(a)`. -/
noncomputable def B1 {p : ℕ} (χ : DirichletCharacter ℂ p) : ℂ :=
  (1 / (p : ℂ)) * ∑ a ∈ Finset.Ico 1 p, (a : ℂ) * χ (a : ZMod p)

lemma ne_one_of_odd {p : ℕ} {χ : DirichletCharacter ℂ p} (hχ : χ.Odd) : χ ≠ 1 := by
  rintro rfl
  have h := hχ
  rw [DirichletCharacter.Odd, MulChar.one_apply (isUnit_one.neg)] at h
  norm_num at h

lemma sum_val_mul_eq {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p) :
    ∑ j : ZMod p, ((j.val : ℕ) : ℂ) * χ j = ∑ a ∈ Finset.Ico 1 p, (a : ℂ) * χ (a : ZMod p) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h0 := Finset.sum_range_eq_add_Ico (fun a : ℕ ↦ (a : ℂ) * χ (a : ZMod p)) hp
  simp only [Nat.cast_zero, zero_mul, zero_add] at h0
  rw [← h0]
  symm
  refine Finset.sum_nbij' (fun a ↦ (a : ZMod p)) (fun j ↦ j.val) (by simp) (by simp [ZMod.val_lt])
    (fun a ha ↦ ?_) (fun j _ ↦ by simp) (fun a ha ↦ ?_)
  · simpa using ZMod.val_cast_of_lt (Finset.mem_range.1 ha)
  · simp [ZMod.val_cast_of_lt (Finset.mem_range.1 ha)]

/-- **K3 (i)**: `L(0, χ) = -B₁χ` for an odd character `χ` mod a prime `p`. -/
theorem LFunction_zero_eq_neg_B1 {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ.Odd) : χ.LFunction 0 = -B1 χ := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hterm : ∀ j : ZMod p, χ j * hurwitzZeta (ZMod.toAddCircle j) 0 =
      (1 / 2) * χ j - (1 / (p : ℂ)) * (((j.val : ℕ) : ℂ) * χ j) := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · simp [χ.map_zero' hp1]
    · have hv : 0 < j.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero j).2 hj)
      have hvp : j.val < p := ZMod.val_lt j
      have hx : ((j.val : ℝ) / p) ∈ Ioo (0 : ℝ) 1 := by
        have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
        refine ⟨by positivity, (div_lt_one this).2 (by exact_mod_cast hvp)⟩
      rw [ZMod.toAddCircle_apply, hurwitzZeta_zero_of_mem_Ioo hx]
      push_cast; field_simp
  rw [DirichletCharacter.LFunction, ZMod.LFunction, neg_zero, cpow_zero, one_mul,
    Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, MulChar.sum_eq_zero_of_ne_one (ne_one_of_odd hχ), sum_val_mul_eq, B1]
  ring


lemma odd_inv {p : ℕ} {χ : DirichletCharacter ℂ p} (hχ : χ.Odd) : (χ⁻¹).Odd := by
  rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hχ]; norm_num

lemma isPrimitive_of_prime {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    χ.IsPrimitive := by
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h | h
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h) hχ
  · exact h

lemma norm_gaussSum {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    ‖gaussSum χ (ZMod.stdAddChar (N := p))‖ = Real.sqrt p := by
  have h := gaussSum_mul_gaussSum_eq_card hχ (ZMod.isPrimitive_stdAddChar p)
  rw [← star_gaussSum_eq, ZMod.card] at h
  have h2 : (‖gaussSum χ (ZMod.stdAddChar (N := p))‖ : ℂ) ^ 2 = (p : ℂ) := by
    rw [← h, RCLike.star_def, RCLike.mul_conj]; norm_cast
  rw [← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  exact_mod_cast h2

lemma norm_rootNumber {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    ‖DirichletCharacter.rootNumber χ‖ = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp)
  rw [DirichletCharacter.rootNumber, norm_div, norm_div, norm_gaussSum hχ, norm_pow, norm_I,
    one_pow, div_one, norm_natCast_cpow_of_pos hp]
  simp only [one_div, inv_re, re_ofNat, normSq_ofNat]
  rw [show (2 : ℝ) / (2 * 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, div_self hsp.ne']

lemma B1_inv {p : ℕ} (χ : DirichletCharacter ℂ p) : B1 χ⁻¹ = starRingEnd ℂ (B1 χ) := by
  simp [B1, map_sum, ← MulChar.star_apply']

/-- **K3 (ii)**: `‖L(1, χ)‖ = π ‖B₁χ‖ / √p` for an odd character `χ` mod a prime `p`. -/
theorem norm_LFunction_one {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ.Odd) : ‖χ.LFunction 1‖ = Real.pi * ‖B1 χ‖ / Real.sqrt p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have hχi := odd_inv hχ
  have hFE := (isPrimitive_of_prime (ne_one_of_odd hχi)).completedLFunction_one_sub 1
  rw [inv_inv, sub_self] at hFE
  have h0 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ 0 (Or.inr hp1)
  have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 1 (Or.inl one_ne_zero)
  rw [hχi.gammaFactor_def, zero_add, Gammaℝ_one, div_one] at h0
  have hG2 : Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
    rw [Gammaℝ_def, show -(2 : ℂ) / 2 = -1 by norm_num, show (2 : ℂ) / 2 = 1 by norm_num,
      Gamma_one, mul_one, cpow_neg_one]
  rw [hχ.gammaFactor_def, show (1 : ℂ) + 1 = 2 by norm_num, hG2, div_inv_eq_mul] at h1
  -- L(χ⁻¹, 0) = p^{1/2} w L(χ,1) / π
  have key : DirichletCharacter.LFunction χ⁻¹ 0 = (p : ℂ) ^ ((1 : ℂ) - 1 / 2) *
      DirichletCharacter.rootNumber χ⁻¹ * (DirichletCharacter.LFunction χ 1 / Real.pi) := by
    rw [h0, hFE, h1, mul_div_cancel_right₀ _ (by exact_mod_cast Real.pi_ne_zero)]
  rw [LFunction_zero_eq_neg_B1 hχi, B1_inv] at key
  have hn := congrArg norm key
  rw [norm_neg, RCLike.norm_conj, norm_mul, norm_mul, norm_rootNumber (ne_one_of_odd hχi),
    norm_natCast_cpow_of_pos hp, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hn
  have hre : ((1 : ℂ) - 1 / 2).re = 1 / 2 := by norm_num
  rw [hre, ← Real.sqrt_eq_rpow, mul_one] at hn
  rw [hn]
  field_simp

end KummerOddLValues
