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

public import FormalConjecturesProofs.Cramer1936Variance.ZetaReg
public import FormalConjecturesProofs.Artin.DedekindExplicitFormula

/-!
# Cramér (1936) prime gaps, Layer B: zeros of `zetaR` near a height `T`

Put `c = 2 + T i` and `ℓ = log (|T| + 5)`. `local_decomp` is Landau's local form of the partial
fraction expansion: there are a finite set `S` of zeros of `zetaR` (all zeros in the closed
disk of radius `19/10` about `c`), multiplicities `d` with `∑ d ≤ 200 ℓ`, and a holomorphic `H`
on the open disk of radius `19/10` with

  `zetaR'/zetaR (z) = ∑_{ρ ∈ S} d ρ / (z - ρ) + H z`   and   `‖H z‖ ≤ 10⁷ ℓ` for `‖z - c‖ ≤ 37/20`.

Proof. Mathlib's `MeromorphicOn.extract_zeros_poles` on the disk `‖z - c‖ ≤ 39/20` writes
`zetaR = (∏ (z - u)^{m_u}) g_U` with `g_U` zero-free. Split off the factors with `‖u - c‖ ≤ 19/10`:
`zetaR = P g`. On the circle of radius `39/20`, `|P| ≥ 20^{-n}`, so by the maximum principle
`|g| ≤ 20^n · 21 (|T| + 5)²` on the disk (`norm_zetaR_le`), while `|g(c)| ≥ 1/(3 · 2^n)`
(`one_third_le_norm_zetaR`). Jensen's inequality (`AnalyticOnNhd.sum_divisor_le`) bounds `n`.
Borel–Carathéodory for `log g` and the Cauchy estimate bound `H = g'/g`.
-/

@[expose] public section

set_option autoImplicit false

open Complex Filter Metric Set
open scoped Topology

namespace Cramer1936.LayerB

noncomputable section

/-- The center `2 + T i` of the local disk at height `T`. -/
def ctr (T : ℝ) : ℂ := 2 + T * I

/-- `ℓ(T) = log (|T| + 5)`. -/
def ell (T : ℝ) : ℝ := Real.log (|T| + 5)

lemma one_le_ell (T : ℝ) : 1 ≤ ell T := by
  unfold ell
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith [abs_nonneg T]

lemma ctr_re (T : ℝ) : (ctr T).re = 2 := by simp [ctr]

lemma ctr_im (T : ℝ) : (ctr T).im = T := by simp [ctr]

lemma norm_ctr_le (T : ℝ) : ‖ctr T‖ ≤ |T| + 2 := by
  unfold ctr
  calc ‖(2 : ℂ) + T * I‖ ≤ ‖(2 : ℂ)‖ + ‖(T : ℂ) * I‖ := norm_add_le _ _
    _ = |T| + 2 := by simp; ring

lemma re_ge_of_mem_closedBall {T : ℝ} {z : ℂ} {R : ℝ} (hz : z ∈ closedBall (ctr T) R) :
    2 - R ≤ z.re := by
  have h1 : ‖z - ctr T‖ ≤ R := by simpa [dist_eq_norm] using hz
  have h2 := Complex.abs_re_le_norm (z - ctr T)
  have h3 : (z - ctr T).re = z.re - 2 := by simp [ctr]
  rw [h3] at h2
  linarith [(abs_le.mp (h2.trans h1)).1]

lemma norm_zetaR_le_on_ball {T : ℝ} {z : ℂ} (hz : z ∈ closedBall (ctr T) (39 / 20)) :
    ‖zetaR z‖ ≤ 21 * (|T| + 5) ^ 2 := by
  have hre : 1 / 20 ≤ z.re := by have := re_ge_of_mem_closedBall hz; linarith
  have hd : ‖z - ctr T‖ ≤ 39 / 20 := by simpa [dist_eq_norm] using hz
  have hT : 0 ≤ |T| := abs_nonneg T
  have hz1 : ‖z‖ ≤ |T| + 5 := by
    have : ‖z‖ ≤ ‖z - ctr T‖ + ‖ctr T‖ := by
      have := norm_add_le (z - ctr T) (ctr T); simpa using this
    linarith [norm_ctr_le T]
  have hz2 : ‖z - 1‖ ≤ |T| + 5 := by
    have h1 : ‖z - 1‖ ≤ ‖z - ctr T‖ + ‖ctr T - 1‖ := by
      have := norm_add_le (z - ctr T) (ctr T - 1); simpa using this
    have h2 : ‖ctr T - 1‖ ≤ |T| + 1 := by
      unfold ctr
      calc ‖(2 : ℂ) + T * I - 1‖ = ‖(1 : ℂ) + T * I‖ := by ring_nf
        _ ≤ ‖(1 : ℂ)‖ + ‖(T : ℂ) * I‖ := norm_add_le _ _
        _ = |T| + 1 := by simp; ring
    linarith
  have h := norm_zetaR_le (s := z) (by linarith)
  have hq : ‖z‖ * ‖z - 1‖ / z.re ≤ 20 * (‖z‖ * ‖z - 1‖) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ ‖z‖ * ‖z - 1‖ := by positivity
    nlinarith
  have hp : ‖z‖ * ‖z - 1‖ ≤ (|T| + 5) * (|T| + 5) :=
    mul_le_mul hz1 hz2 (norm_nonneg _) (by linarith)
  nlinarith [norm_nonneg z]

/-- **Landau's local decomposition** of `zetaR'/zetaR` near `2 + T i`. -/
theorem local_decomp (T : ℝ) :
    ∃ (S : Finset ℂ) (d : ℂ → ℕ) (H : ℂ → ℂ),
      (∀ ρ ∈ S, zetaR ρ = 0 ∧ ρ ∈ closedBall (ctr T) (19 / 10)) ∧
      (∀ z ∈ closedBall (ctr T) (19 / 10), zetaR z = 0 → z ∈ S) ∧
      (∀ ρ ∈ S, 1 ≤ d ρ) ∧
      (∑ ρ ∈ S, (d ρ : ℝ)) ≤ 200 * ell T ∧
      DifferentiableOn ℂ H (ball (ctr T) (19 / 10)) ∧
      (∀ z ∈ ball (ctr T) (19 / 10), z ∉ S →
        logDeriv zetaR z = (∑ ρ ∈ S, (d ρ : ℂ) / (z - ρ)) + H z) ∧
      (∀ z ∈ closedBall (ctr T) (37 / 20), ‖H z‖ ≤ 10 ^ 7 * ell T) := by
  classical
  set c : ℂ := ctr T with hc_def
  set U : Set ℂ := closedBall c (39 / 20) with hU_def
  have hAU : AnalyticOnNhd ℂ zetaR U := fun z _ => analyticAt_zetaR z
  have hcU : c ∈ U := mem_closedBall_self (by norm_num)
  have hord : ∀ u : U, meromorphicOrderAt zetaR u ≠ ⊤ := by
    intro u
    rw [(analyticAt_zetaR u).meromorphicOrderAt_eq]
    rw [← ENat.natCast_toNat (analyticOrderAt_zetaR_ne_top u)]
    simp
  set D := MeromorphicOn.divisor zetaR U with hD_def
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c _)
  obtain ⟨gU, hgU_an, hgU_ne, hgU_eq⟩ := hAU.meromorphicOn.extract_zeros_poles hord hfin
  -- divisor values
  set k : ℂ → ℕ := fun u => (analyticOrderAt zetaR u).toNat with hk_def
  have hD_apply : ∀ u ∈ U, D u = (k u : ℤ) := by
    intro u hu
    rw [hD_def, MeromorphicOn.AnalyticOnNhd.divisor_apply hAU hu]
    rw [← ENat.natCast_toNat (analyticOrderAt_zetaR_ne_top u)]
    simp [k]
  have hk_ne_iff : ∀ u, k u ≠ 0 ↔ zetaR u = 0 := by
    intro u
    have h1 := (analyticAt_zetaR u).analyticOrderAt_eq_zero (f := zetaR)
    have h2 := ENat.natCast_toNat (analyticOrderAt_zetaR_ne_top u)
    constructor
    · intro hk
      by_contra hz
      apply hk
      simp [k, h1.mpr hz]
    · intro hz hk
      have : analyticOrderAt zetaR u = 0 := by rw [← h2]; simp [k] at hk ⊢; exact hk
      exact (h1.mp this) hz
  set Sfin : Finset ℂ := hfin.toFinset with hSfin_def
  have hmem_Sfin : ∀ u, u ∈ Sfin ↔ u ∈ U ∧ zetaR u = 0 := by
    intro u
    rw [hSfin_def, Set.Finite.mem_toFinset, Function.mem_support]
    by_cases hu : u ∈ U
    · rw [hD_apply u hu]
      simp only [ne_eq, Nat.cast_eq_zero, hu, true_and]
      exact hk_ne_iff u
    · rw [D.apply_eq_zero_of_notMem hu]
      simp [hu]
  set S : Finset ℂ := Sfin.filter (· ∈ closedBall c (19 / 10)) with hS_def
  set Sout : Finset ℂ := Sfin.filter (· ∉ closedBall c (19 / 10)) with hSout_def
  have hmem_S : ∀ u, u ∈ S ↔ u ∈ closedBall c (19 / 10) ∧ zetaR u = 0 := by
    intro u
    rw [hS_def, Finset.mem_filter, hmem_Sfin]
    constructor
    · rintro ⟨⟨_, hz⟩, hb⟩; exact ⟨hb, hz⟩
    · rintro ⟨hb, hz⟩
      refine ⟨⟨closedBall_subset_closedBall (by norm_num) hb, hz⟩, hb⟩
  set Pin : ℂ → ℂ := fun z => ∏ u ∈ S, (z - u) ^ k u with hPin_def
  set Pout : ℂ → ℂ := fun z => ∏ u ∈ Sout, (z - u) ^ k u with hPout_def
  set g : ℂ → ℂ := fun z => Pout z * gU z with hg_def
  have hPin_diff : Differentiable ℂ Pin := by rw [hPin_def]; fun_prop
  have hPout_diff : Differentiable ℂ Pout := by rw [hPout_def]; fun_prop
  -- the finite product
  have hprod : ∀ z, ((∏ᶠ u, (fun x : ℂ => x - u) ^ D u) • gU) z = Pin z * g z := by
    intro z
    have hsub : Function.mulSupport (fun u => (fun x : ℂ => x - u) ^ D u) ⊆ ↑Sfin := by
      intro u hu
      rw [Function.mem_mulSupport] at hu
      rw [Finset.mem_coe, hSfin_def, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hu
      rw [h0, zpow_zero]
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Pi.smul_apply', smul_eq_mul,
      Finset.prod_apply]
    have hzp : ∀ u ∈ Sfin, ((fun x : ℂ => x - u) ^ D u) z = (z - u) ^ k u := by
      intro u hu
      rw [Pi.pow_apply, hD_apply u ((hmem_Sfin u).mp hu).1, zpow_natCast]
    rw [Finset.prod_congr rfl hzp, ← Finset.prod_filter_mul_prod_filter_not Sfin
      (· ∈ closedBall c (19 / 10))]
    simp only [hPin_def, hg_def, hPout_def, hS_def, hSout_def]
    ring
  -- `zetaR = Pin * g` on `U`
  have hB : AnalyticOnNhd ℂ (fun z => Pin z * g z) U := by
    intro z hz
    exact (hPin_diff.analyticAt z).mul ((hPout_diff.analyticAt z).mul (hgU_an z hz))
  have hfreq : ∃ᶠ z in 𝓝[≠] c, zetaR z = Pin z * g z := by
    have h1 := mem_codiscreteWithin.mp hgU_eq c hcU
    rw [Filter.disjoint_principal_right] at h1
    have hUn : U ∈ 𝓝[≠] c := mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds c (by norm_num))
    have hev : ∀ᶠ z in 𝓝[≠] c, zetaR z = Pin z * g z := by
      filter_upwards [h1, hUn] with z hz1 hz2
      rw [← hprod z]
      by_contra hne
      exact hz1 ⟨hz2, hne⟩
    exact hev.frequently
  have hEq : EqOn zetaR (fun z => Pin z * g z) U :=
    hAU.eqOn_of_preconnected_of_frequently_eq hB (convex_closedBall c _).isPreconnected hcU hfreq
  -- properties of `g`
  have hg_an : AnalyticOnNhd ℂ g U := fun z hz => (hPout_diff.analyticAt z).mul (hgU_an z hz)
  have hg_diffU : DifferentiableOn ℂ g U := fun z hz =>
    (hg_an z hz).differentiableAt.differentiableWithinAt
  have hg_ne : ∀ z ∈ closedBall c (19 / 10), g z ≠ 0 := by
    intro z hz
    have hzU : z ∈ U := closedBall_subset_closedBall (by norm_num) hz
    refine mul_ne_zero ?_ (hgU_ne ⟨z, hzU⟩)
    rw [hPout_def, Finset.prod_ne_zero_iff]
    intro u hu
    refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
    rintro rfl
    exact (Finset.mem_filter.mp hu).2 hz
  set n : ℕ := ∑ u ∈ S, k u with hn_def
  have hn_real : (n : ℝ) = ∑ u ∈ S, (k u : ℝ) := by rw [hn_def]; push_cast; rfl
  -- the zero count (Jensen)
  have hc_ne : zetaR c ≠ 0 := zetaR_ne_zero_of_one_lt_re (by rw [ctr_re]; norm_num)
  have hc_lb : 1 / 3 ≤ ‖zetaR c‖ := one_third_le_norm_zetaR T
  set M : ℝ := 21 * (|T| + 5) ^ 2 with hM_def
  have hM1 : 1 ≤ M := by
    have : (25 : ℝ) ≤ (|T| + 5) ^ 2 := by nlinarith [abs_nonneg T]
    linarith
  have hlogM : Real.log (3 * M) ≤ 5 * ell T := by
    have h1 : Real.log (3 * M) = Real.log 63 + 2 * ell T := by
      rw [hM_def, show (3 : ℝ) * (21 * (|T| + 5) ^ 2) = 63 * (|T| + 5) ^ 2 by ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, ell]
      push_cast; ring
    have h2 : Real.log 63 ≤ 3 * ell T := by
      have h3 : Real.log 63 ≤ Real.log 125 := Real.log_le_log (by norm_num) (by norm_num)
      have h4 : Real.log 125 = 3 * Real.log 5 := by
        rw [show (125 : ℝ) = 5 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
      have h5 : Real.log 5 ≤ ell T := Real.log_le_log (by norm_num) (by linarith [abs_nonneg T])
      linarith
    linarith
  have hn_le : (n : ℝ) ≤ 200 * ell T := by
    have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := 19 / 10) (R := 39 / 20) (M := M)
      (by norm_num) (by norm_num) hM1
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 39 / 20)]; exact hAU) hc_ne
      (fun z hz => by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 39 / 20)] at hz
        exact norm_zetaR_le_on_ball (sphere_subset_closedBall hz))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 19 / 10)] at hJ
    have hfs : (∑ᶠ u, MeromorphicOn.divisor zetaR (closedBall c (19 / 10)) u) =
        ∑ u ∈ S, (k u : ℤ) := by
      have hA' : AnalyticOnNhd ℂ zetaR (closedBall c (19 / 10)) := fun z _ => analyticAt_zetaR z
      have hval : ∀ u ∈ closedBall c (19 / 10),
          MeromorphicOn.divisor zetaR (closedBall c (19 / 10)) u = (k u : ℤ) := by
        intro u hu
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA' hu]
        rw [← ENat.natCast_toNat (analyticOrderAt_zetaR_ne_top u)]
        simp [k]
      rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
      · refine Finset.sum_congr rfl fun u hu => ?_
        exact hval u ((hmem_S u).mp hu).1
      · intro u hu
        rw [Function.mem_support] at hu
        have hub : u ∈ closedBall c (19 / 10) := by
          by_contra hnot
          exact hu (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot)
        rw [hval u hub, ne_eq, Nat.cast_eq_zero] at hu
        exact (hmem_S u).mpr ⟨hub, (hk_ne_iff u).mp hu⟩
    rw [hfs] at hJ
    push_cast at hJ
    have hlogR : 1 / 39 ≤ Real.log ((39 / 20) / (19 / 10)) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (39 / 20) / (19 / 10) by norm_num)
      norm_num at this ⊢
      linarith
    have hratio : Real.log (M / ‖zetaR c‖) ≤ Real.log (3 * M) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hpos : 0 < Real.log ((39 / 20) / (19 / 10)) := by linarith
    rw [hn_real]
    calc ∑ u ∈ S, (k u : ℝ) ≤ Real.log (M / ‖zetaR c‖) / Real.log ((39 / 20) / (19 / 10)) := hJ
      _ ≤ (5 * ell T) / (1 / 39) := by
          refine div_le_div₀ (by linarith [one_le_ell T]) (hratio.trans hlogM) (by norm_num) hlogR
      _ = 195 * ell T := by ring
      _ ≤ 200 * ell T := by linarith [one_le_ell T]
  -- bounds on `g`
  have hPin_sphere : ∀ z ∈ sphere c (39 / 20), (1 / 20 : ℝ) ^ n ≤ ‖Pin z‖ := by
    intro z hz
    rw [hPin_def, norm_prod, hn_def, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun u hu => ?_
    rw [norm_pow]
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    have hu' := ((hmem_S u).mp hu).1
    have h1 : ‖z - c‖ = 39 / 20 := by simpa [dist_eq_norm] using hz
    have h2 : ‖u - c‖ ≤ 19 / 10 := by simpa [dist_eq_norm] using hu'
    have h3 : ‖z - c‖ ≤ ‖z - u‖ + ‖u - c‖ := by
      have := norm_add_le (z - u) (u - c); simpa using this
    linarith
  have hg_sphere : ∀ z ∈ sphere c (39 / 20), ‖g z‖ ≤ M * 20 ^ n := by
    intro z hz
    have hzU : z ∈ U := sphere_subset_closedBall hz
    have h1 := hEq hzU
    have hP := hPin_sphere z hz
    have hPpos : 0 < ‖Pin z‖ := lt_of_lt_of_le (by positivity) hP
    have h2 : ‖zetaR z‖ = ‖Pin z‖ * ‖g z‖ := by rw [h1]; exact norm_mul _ _
    have h3 := norm_zetaR_le_on_ball (T := T) hzU
    have h4 : ‖g z‖ ≤ M / ‖Pin z‖ := by
      rw [le_div_iff₀ hPpos]; nlinarith
    calc ‖g z‖ ≤ M / ‖Pin z‖ := h4
      _ ≤ M / (1 / 20) ^ n := div_le_div_of_nonneg_left (by linarith) (by positivity) hP
      _ = M * 20 ^ n := by rw [one_div, inv_pow, div_inv_eq_mul]
  have hg_le : ∀ z ∈ closedBall c (39 / 20), ‖g z‖ ≤ M * 20 ^ n := by
    intro z hz
    have hd : DiffContOnCl ℂ g (ball c (39 / 20)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball c (by norm_num)]
      exact hg_diffU
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ ?_
    · intro w hw
      rw [frontier_ball c (by norm_num)] at hw
      exact hg_sphere w hw
    · rwa [closure_ball c (by norm_num)]
  have hgc_lb : 1 / (3 * 2 ^ n) ≤ ‖g c‖ := by
    have h1 := hEq hcU
    have hPc : ‖Pin c‖ ≤ 2 ^ n := by
      rw [hPin_def, norm_prod, hn_def, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun u hu => ?_
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have hu' := ((hmem_S u).mp hu).1
      have : ‖u - c‖ ≤ 19 / 10 := by simpa [dist_eq_norm] using hu'
      rw [norm_sub_rev]; linarith
    have h2 : ‖zetaR c‖ = ‖Pin c‖ * ‖g c‖ := by rw [h1]; exact norm_mul _ _
    have hPc0 : 0 < ‖Pin c‖ := by
      rcases (norm_nonneg (Pin c)).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at h2; rw [h2] at hc_lb; norm_num at hc_lb
    rw [div_le_iff₀ (by positivity)]
    have : 1 / 3 ≤ ‖Pin c‖ * ‖g c‖ := h2 ▸ hc_lb
    nlinarith [norm_nonneg (g c)]
  -- the holomorphic logarithm of `g`
  have hg_diff' : DifferentiableOn ℂ g (ball c (19 / 10)) :=
    hg_diffU.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  obtain ⟨L, hLc, hLd, hLre⟩ := ArtinLayerB.exists_holomorphic_log_on_ball
    (by norm_num : (0 : ℝ) < 19 / 10) hg_diff' (fun z hz => hg_ne z (ball_subset_closedBall hz))
  set A : ℝ := 805 * ell T with hA_def
  have hA_pos : 0 < A := by have := one_le_ell T; positivity
  have hL_re_le : ∀ w ∈ ball c (19 / 10), (L w).re ≤ A := by
    intro w hw
    rw [hLre w hw]
    have hgw := hg_le w (closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hw))
    have hgw0 : 0 < ‖g w‖ := norm_pos_iff.mpr (hg_ne w (ball_subset_closedBall hw))
    have hgc0 : 0 < ‖g c‖ := lt_of_lt_of_le (by positivity) hgc_lb
    have h1 : Real.log ‖g w‖ - Real.log ‖g c‖ ≤
        Real.log (M * 20 ^ n) - Real.log (1 / (3 * 2 ^ n)) :=
      sub_le_sub (Real.log_le_log hgw0 hgw) (Real.log_le_log (by positivity) hgc_lb)
    have hM0 : M ≠ 0 := by linarith
    have h2 : Real.log (M * 20 ^ n) - Real.log (1 / (3 * 2 ^ n)) =
        Real.log (3 * M) + n * Real.log 40 := by
      have e1 : Real.log (M * 20 ^ n) = Real.log M + n * Real.log 20 := by
        rw [Real.log_mul hM0 (by positivity), Real.log_pow]
      have e2 : Real.log (1 / (3 * 2 ^ n)) = -(Real.log 3 + n * Real.log 2) := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have e3 : Real.log (3 * M) = Real.log 3 + Real.log M := Real.log_mul (by norm_num) hM0
      have e4 : Real.log 40 = Real.log 20 + Real.log 2 := by
        rw [show (40 : ℝ) = 20 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      rw [e1, e2, e3, e4]
      ring
    have h3 : Real.log 40 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have h7 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      norm_num at h7
      linarith
    have h5 : (n : ℝ) * Real.log 40 ≤ 800 * ell T := by
      have := hn_le
      have h6 : 0 ≤ Real.log 40 := Real.log_nonneg (by norm_num)
      nlinarith
    linarith
  -- Borel–Carathéodory
  have hBC : ∀ w ∈ ball c (19 / 10), ‖L w‖ ≤ 2 * A * ‖w - c‖ / (19 / 10 - ‖w - c‖) := by
    intro w hw
    have hdiff_shift : DifferentiableOn ℂ (fun z => L (c + z)) (ball 0 (19 / 10)) := by
      intro z hz
      have hmem : c + z ∈ ball c (19 / 10) := by simpa [mem_ball, dist_eq_norm] using hz
      exact ((hLd (c + z) hmem).comp z
        ((hasDerivAt_id z).const_add c)).differentiableAt.differentiableWithinAt
    have hmaps : Set.MapsTo (fun z => L (c + z)) (ball 0 (19 / 10)) {z : ℂ | z.re ≤ A} := by
      intro z hz
      exact hL_re_le (c + z) (by simpa [mem_ball, dist_eq_norm] using hz)
    have hzw : w - c ∈ ball (0 : ℂ) (19 / 10) := by simpa [mem_ball, dist_eq_norm] using hw
    have h := Complex.borelCaratheodory_zero hA_pos hdiff_shift hmaps (by norm_num) hzw
      (by simpa using hLc)
    simpa [add_sub_cancel] using h
  -- the decomposition
  have hH_diff : DifferentiableOn ℂ (logDeriv g) (ball c (19 / 10)) := by
    intro z hz
    have hgz := hg_ne z (ball_subset_closedBall hz)
    have hdg : DifferentiableOn ℂ (deriv g) (ball c (19 / 10)) := hg_diff'.deriv isOpen_ball
    have h1 := (hdg z hz).div (hg_diff' z hz) hgz
    exact h1.congr (fun w _ => logDeriv_apply g w) (logDeriv_apply g z)
  refine ⟨S, k, logDeriv g, fun ρ hρ => ⟨((hmem_S ρ).mp hρ).2, ((hmem_S ρ).mp hρ).1⟩,
    fun z hz hz0 => (hmem_S z).mpr ⟨hz, hz0⟩,
    fun ρ hρ => Nat.one_le_iff_ne_zero.mpr ((hk_ne_iff ρ).mpr ((hmem_S ρ).mp hρ).2),
    ?_, hH_diff, ?_, ?_⟩
  · rw [← hn_real]; exact hn_le
  · intro z hz hzS
    have hzU : z ∈ U := closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hz)
    have hUn : U ∈ 𝓝 z := by
      refine closedBall_mem_nhds_of_mem ?_
      have : dist z c < 19 / 10 := hz
      show dist z c < 39 / 20
      linarith
    have hev : zetaR =ᶠ[𝓝 z] fun w => Pin w * g w := by
      filter_upwards [hUn] with w hw
      exact hEq hw
    have hPz : Pin z ≠ 0 := by
      rw [hPin_def, Finset.prod_ne_zero_iff]
      intro u hu
      refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
      rintro rfl
      exact hzS hu
    have hgz := hg_ne z (ball_subset_closedBall hz)
    have hfm : (fun w => Pin w * g w) = Pin * g := rfl
    rw [(logDeriv_congr_nhds hev).eq_of_nhds, hfm, logDeriv_mul (f := Pin) (g := g) z hPz hgz
      (hPin_diff z) (hg_diff'.differentiableAt (isOpen_ball.mem_nhds hz))]
    congr 1
    have hfun : Pin = ∏ u ∈ S, fun w : ℂ => (w - u) ^ k u := by
      rw [hPin_def, Finset.prod_fn]
    rw [hfun, logDeriv_prod]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hzu : z - u ≠ 0 := sub_ne_zero.mpr (fun h => hzS (h ▸ hu))
      rw [logDeriv_fun_pow (f := fun w : ℂ => w - u) (differentiableAt_id.sub_const u) (k u),
        logDeriv_apply]
      simp only [deriv_sub_const, deriv_id'']
      field_simp
    · intro u hu
      have hzu : z - u ≠ 0 := sub_ne_zero.mpr (fun h => hzS (h ▸ hu))
      exact pow_ne_zero _ hzu
    · intro u _
      exact (differentiableAt_id.sub_const u).pow _
  · intro z₀ hz₀
    have hz₀c : ‖z₀ - c‖ ≤ 37 / 20 := by simpa [dist_eq_norm] using hz₀
    have hsub : ball z₀ (1 / 40) ⊆ ball c (19 / 10) := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have : ‖w - c‖ ≤ ‖w - z₀‖ + ‖z₀ - c‖ := by
        have := norm_add_le (w - z₀) (z₀ - c); simpa using this
      linarith
    have hL_on : ∀ w ∈ ball z₀ (1 / 40), ‖L w‖ ≤ 150 * A := by
      intro w hw
      have hwc : ‖w - c‖ < 15 / 8 := by
        rw [mem_ball, dist_eq_norm] at hw
        have : ‖w - c‖ ≤ ‖w - z₀‖ + ‖z₀ - c‖ := by
          have := norm_add_le (w - z₀) (z₀ - c); simpa using this
        linarith
      have h1 := hBC w (hsub hw)
      have hden : (1 : ℝ) / 40 < 19 / 10 - ‖w - c‖ := by linarith
      calc ‖L w‖ ≤ 2 * A * ‖w - c‖ / (19 / 10 - ‖w - c‖) := h1
        _ ≤ 2 * A * (15 / 8) / (1 / 40) := by
            refine div_le_div₀ (by positivity) ?_ (by norm_num) hden.le
            exact mul_le_mul_of_nonneg_left hwc.le (by positivity)
        _ = 150 * A := by ring
    have hmaps : Set.MapsTo L (ball z₀ (1 / 40)) (closedBall (L z₀) (300 * A)) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      have h1 := hL_on w hw
      have h2 := hL_on z₀ (mem_ball_self (by norm_num))
      calc ‖L w - L z₀‖ ≤ ‖L w‖ + ‖L z₀‖ := norm_sub_le _ _
        _ ≤ 150 * A + 150 * A := add_le_add h1 h2
        _ = 300 * A := by ring
    have hdiffL : DifferentiableOn ℂ L (ball z₀ (1 / 40)) := fun w hw =>
      (hLd w (hsub hw)).differentiableAt.differentiableWithinAt
    have hs := Complex.norm_deriv_le_div_of_mapsTo_ball hdiffL hmaps (by norm_num)
    have hder : deriv L z₀ = logDeriv g z₀ := (hLd z₀ (hsub (mem_ball_self (by norm_num)))).deriv
    rw [hder] at hs
    calc ‖logDeriv g z₀‖ ≤ 300 * A / (1 / 40) := hs
      _ = 9660000 * ell T := by rw [hA_def]; ring
      _ ≤ 10 ^ 7 * ell T := by nlinarith [one_le_ell T]

end

end Cramer1936.LayerB
