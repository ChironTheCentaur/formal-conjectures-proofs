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
# Cramér (1936) prime gaps, Layer B: Selberg's mean-square lemma

In logarithmic coordinates `u = log x`, a window of length one is dominated by the triangle
kernel `[0, 2] * [0, 2]` (`box_le`):
`∫_{L+1/2}^{L+3/2} G ≤ 2 ∫_0^2 ∫_0^2 G(L + s + t) ds dt` for `G ≥ 0`. The triangle kernel has
the nonnegative Fourier transform `|∫_0^2 e^{ws} ds|²`, which decays like `1 / |Im w|²`. Hence:

* `selberg_discrete`:
  `∫ |∑ b_i e^{(1 + i γ_i) u}|² ≤ C e^{2L} ∑_{i,j} |b_i| |b_j| / (4 + (γ_i - γ_j)²)`;
* `selberg_continuous`: `∫ |∫_a^b ψ(t) e^{(3/4 + i t) u} dt|² ≤ C e^{3L/2} π ∫_a^b |ψ|²`.

The decay `1 / (4 + v²)` in place of the `1 / |v|` of a sharp window is what saves a logarithm
(Selberg 1943).
-/

@[expose] public section

set_option autoImplicit false

open Complex MeasureTheory Set intervalIntegral

namespace Cramer1936.LayerB

noncomputable section

/-- `∫_0^2 e^{w s} ds`. -/
def boxE (w : ℂ) : ℂ := ∫ s : ℝ in (0 : ℝ)..2, cexp (w * s)

lemma norm_boxE_le {w : ℂ} (hw : w ≠ 0) {A : ℝ} (hre : w.re ≤ A) :
    ‖boxE w‖ ≤ (Real.exp (2 * A) + 1) / ‖w‖ := by
  unfold boxE
  rw [integral_exp_mul_complex hw, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have h1 : (w * ((2 : ℝ) : ℂ)).re = w.re * 2 := by simp
  have h0 : (w * ((0 : ℝ) : ℂ)).re = 0 := by simp
  rw [h1, h0, Real.exp_zero]
  have : w.re * 2 ≤ 2 * A := by linarith
  linarith [Real.exp_le_exp.mpr this]

lemma integral_exp_shift (w : ℂ) (a : ℝ) :
    ∫ t : ℝ in (0 : ℝ)..2, cexp (w * (a + t)) = cexp (w * a) * boxE w := by
  unfold boxE
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  ext t
  rw [← Complex.exp_add]
  congr 1
  ring

lemma double_integral_exp (w : ℂ) (L : ℝ) :
    ∫ s : ℝ in (0 : ℝ)..2, ∫ t : ℝ in (0 : ℝ)..2, cexp (w * (L + s + t)) =
      cexp (w * L) * boxE w ^ 2 := by
  have h1 : ∀ s : ℝ, ∫ t : ℝ in (0 : ℝ)..2, cexp (w * (L + s + t)) =
      cexp (w * (L + s)) * boxE w := by
    intro s
    have h := integral_exp_shift w (L + s)
    push_cast at h
    exact h
  simp_rw [h1]
  rw [intervalIntegral.integral_mul_const, integral_exp_shift]
  ring

/-- **The box inequality.** -/
theorem box_le {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ u, 0 ≤ G u) (L : ℝ) :
    ∫ u in (L + 1 / 2)..(L + 3 / 2), G u ≤
      2 * ∫ s in (0 : ℝ)..2, ∫ t in (0 : ℝ)..2, G (L + s + t) := by
  set c := ∫ u in (L + 1 / 2)..(L + 3 / 2), G u
  set inner : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..2, G (L + s + t)
  have hinner_cont : Continuous inner := by
    have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := (volume : Measure ℝ)) (f := fun s t => G (L + s + t)) (a₀ := 0)
      (s := fun _ => (2 : ℝ)) (by fun_prop) continuous_const
    simpa only [inner] using this
  have hshift : ∀ s, inner s = ∫ u in (L + s)..(L + s + 2), G u := by
    intro s
    simp only [inner]
    have := intervalIntegral.integral_comp_add_left (fun u => G u) (L + s) (a := 0) (b := 2)
    simpa [add_assoc] using this
  have hge : ∀ s ∈ Icc (0 : ℝ) (1 / 2), c ≤ inner s := by
    intro s hs
    rw [hshift]
    refine intervalIntegral.integral_mono_interval (by linarith [hs.2]) (by linarith)
      (by linarith [hs.1]) (Filter.Eventually.of_forall fun u => hG0 u)
      (hG.intervalIntegrable _ _)
  have hnn : ∀ s, 0 ≤ inner s := fun s =>
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => hG0 _
  have hsplit : ∫ s in (0 : ℝ)..2, inner s =
      (∫ s in (0 : ℝ)..(1 / 2), inner s) + ∫ s in (1 / 2 : ℝ)..2, inner s :=
    (intervalIntegral.integral_add_adjacent_intervals (hinner_cont.intervalIntegrable _ _)
      (hinner_cont.intervalIntegrable _ _)).symm
  have h1 : (1 / 2) * c ≤ ∫ s in (0 : ℝ)..(1 / 2), inner s := by
    have h1a : ∫ _s in (0 : ℝ)..(1 / 2), c ≤ ∫ s in (0 : ℝ)..(1 / 2), inner s :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hinner_cont.intervalIntegrable _ _) hge
    have h1b : ∫ _s in (0 : ℝ)..(1 / 2), c = (1 / 2) * c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have h2 : 0 ≤ ∫ s in (1 / 2 : ℝ)..2, inner s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => hnn s
  show c ≤ 2 * ∫ s in (0 : ℝ)..2, inner s
  linarith

/-! ### The discrete mean-square lemma -/

lemma conj_exp_mul_real (w : ℂ) (u : ℝ) : (starRingEnd ℂ) (cexp (w * u)) =
    cexp ((starRingEnd ℂ) w * u) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]

lemma norm_sq_sum_exp {ι : Type*} (S : Finset ι) (γ : ι → ℝ) (b : ι → ℂ) (u : ℝ) :
    ((‖∑ i ∈ S, b i * cexp ((1 + γ i * I) * u)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S ×ˢ S, b p.1 * (starRingEnd ℂ) (b p.2) *
        cexp ((2 + ((γ p.1 - γ p.2 : ℝ) : ℂ) * I) * u) := by
  set z := ∑ i ∈ S, b i * cexp ((1 + γ i * I) * u)
  have hz : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hz, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, conj_exp_mul_real]
  have : (2 + ((γ i - γ j : ℝ) : ℂ) * I) * u =
      (1 + γ i * I) * u + (starRingEnd ℂ) (1 + γ j * I) * u := by
    simp only [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [this, Complex.exp_add]
  ring

/-- **Selberg's lemma, discrete form.** -/
theorem selberg_discrete {ι : Type*} (S : Finset ι) (γ : ι → ℝ) (b : ι → ℂ) (L : ℝ) :
    ∫ u in (L + 1 / 2)..(L + 3 / 2), ‖∑ i ∈ S, b i * cexp ((1 + γ i * I) * u)‖ ^ 2 ≤
      2 * (Real.exp 4 + 1) ^ 2 * Real.exp (2 * L) *
        ∑ p ∈ S ×ˢ S, ‖b p.1‖ * ‖b p.2‖ / (4 + (γ p.1 - γ p.2) ^ 2) := by
  set G : ℝ → ℝ := fun u => ‖∑ i ∈ S, b i * cexp ((1 + γ i * I) * u)‖ ^ 2
  have hG : Continuous G := by fun_prop
  refine (box_le hG (fun u => by positivity) L).trans ?_
  set w : ι × ι → ℂ := fun p => 2 + ((γ p.1 - γ p.2 : ℝ) : ℂ) * I
  have hw0 : ∀ p, w p ≠ 0 := by
    intro p h; have := congr_arg Complex.re h; simp [w] at this
  have hwre : ∀ p, (w p).re = 2 := fun p => by simp [w]
  have hwn : ∀ p, ‖w p‖ ^ 2 = 4 + (γ p.1 - γ p.2) ^ 2 := by
    intro p
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [w]; ring
  -- the double integral as a complex number
  have hc : ((∫ s in (0 : ℝ)..2, ∫ t in (0 : ℝ)..2, G (L + s + t) : ℝ) : ℂ) =
      ∑ p ∈ S ×ˢ S, b p.1 * (starRingEnd ℂ) (b p.2) * (cexp (w p * L) * boxE (w p) ^ 2) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ s t : ℝ, ((G (L + s + t) : ℝ) : ℂ) =
        ∑ p ∈ S ×ˢ S, b p.1 * (starRingEnd ℂ) (b p.2) * cexp (w p * ((L + s + t : ℝ) : ℂ)) := by
      intro s t
      simp only [G]
      rw [norm_sq_sum_exp]
    simp_rw [hpt]
    have hin : ∀ s : ℝ, ∫ t in (0 : ℝ)..2, ∑ p ∈ S ×ˢ S,
        b p.1 * (starRingEnd ℂ) (b p.2) * cexp (w p * ((L + s + t : ℝ) : ℂ)) =
        ∑ p ∈ S ×ˢ S, b p.1 * (starRingEnd ℂ) (b p.2) * (cexp (w p * (L + s)) * boxE (w p)) := by
      intro s
      rw [intervalIntegral.integral_finsetSum (fun p _ => by
        exact (Continuous.intervalIntegrable (by fun_prop) _ _))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have h := integral_exp_shift (w p) (L + s)
      push_cast at h ⊢
      exact h
    simp_rw [hin]
    rw [intervalIntegral.integral_finsetSum (fun p _ => by
      exact (Continuous.intervalIntegrable (by fun_prop) _ _))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      integral_exp_shift]
    ring
  have hbound : ‖∑ p ∈ S ×ˢ S, b p.1 * (starRingEnd ℂ) (b p.2) *
      (cexp (w p * L) * boxE (w p) ^ 2)‖ ≤
      (Real.exp 4 + 1) ^ 2 * Real.exp (2 * L) *
        ∑ p ∈ S ×ˢ S, ‖b p.1‖ * ‖b p.2‖ / (4 + (γ p.1 - γ p.2) ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_pow, Complex.norm_exp]
    have he : (w p * L).re = 2 * L := by simp [w]
    rw [he]
    have hb := norm_boxE_le (hw0 p) (A := 2) (hwre p).le
    have hwpos : 0 < ‖w p‖ := norm_pos_iff.mpr (hw0 p)
    have hb2 : ‖boxE (w p)‖ ^ 2 ≤ (Real.exp 4 + 1) ^ 2 / (4 + (γ p.1 - γ p.2) ^ 2) := by
      rw [← hwn p, ← div_pow]
      have : Real.exp (2 * 2) = Real.exp 4 := by norm_num
      rw [this] at hb
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hpos : 0 < 4 + (γ p.1 - γ p.2) ^ 2 := by positivity
    calc ‖b p.1‖ * ‖b p.2‖ * (Real.exp (2 * L) * ‖boxE (w p)‖ ^ 2)
        ≤ ‖b p.1‖ * ‖b p.2‖ * (Real.exp (2 * L) *
            ((Real.exp 4 + 1) ^ 2 / (4 + (γ p.1 - γ p.2) ^ 2))) := by gcongr
      _ = (Real.exp 4 + 1) ^ 2 * Real.exp (2 * L) *
            (‖b p.1‖ * ‖b p.2‖ / (4 + (γ p.1 - γ p.2) ^ 2)) := by ring
  have hreal : (∫ s in (0 : ℝ)..2, ∫ t in (0 : ℝ)..2, G (L + s + t)) ≤
      (Real.exp 4 + 1) ^ 2 * Real.exp (2 * L) *
        ∑ p ∈ S ×ˢ S, ‖b p.1‖ * ‖b p.2‖ / (4 + (γ p.1 - γ p.2) ^ 2) := by
    refine le_trans ?_ (hc ▸ hbound)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  linarith

/-! ### The continuous mean-square lemma -/

private lemma ae_mem_prod_Ioc (a b c d : ℝ) :
    ∀ᵐ p ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      p ∈ Icc a b ×ˢ Icc c d := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  exact ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩

private lemma integrable_of_continuous_ae_mem {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Continuous f) {K : Set X}
    (hK : IsCompact K) (hae : ∀ᵐ x ∂μ, x ∈ K) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (hae.mono fun x hx => hC x hx)

private lemma integrable_of_continuous_ae_mem_real {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) {K : Set X}
    (hK : IsCompact K) (hae : ∀ᵐ x ∂μ, x ∈ K) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (hae.mono fun x hx => hC x hx)

private lemma integral_kernel_le (t : ℝ) (a b : ℝ) :
    ∫ y in Ioc a b, (1 + (t - y) ^ 2)⁻¹ ≤ Real.pi := by
  have hint : Integrable (fun y : ℝ => (1 + (t - y) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_sub_left t
  calc ∫ y in Ioc a b, (1 + (t - y) ^ 2)⁻¹ ≤ ∫ y, (1 + (t - y) ^ 2)⁻¹ :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun y => by positivity)
    _ = Real.pi := by
        rw [integral_sub_left_eq_self (fun y : ℝ => (1 + y ^ 2)⁻¹) volume t,
          integral_univ_inv_one_add_sq]

/-- **Selberg's lemma, continuous form.** -/
theorem selberg_continuous {ψ : ℝ → ℂ} (hψ : Continuous ψ) {a b : ℝ} (hab : a ≤ b) (L : ℝ) :
    ∫ u in (L + 1 / 2)..(L + 3 / 2),
        ‖∫ t in a..b, ψ t * cexp ((3 / 4 + t * I) * u)‖ ^ 2 ≤
      2 * (Real.exp 3 + 1) ^ 2 * Real.exp (3 / 2 * L) * Real.pi * ∫ t in a..b, ‖ψ t‖ ^ 2 := by
  set μ2 : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 2)
  set ν : Measure ℝ := volume.restrict (Ioc a b)
  have hEh : Continuous fun u : ℝ => ∫ t in a..b, ψ t * cexp ((3 / 4 + t * I) * u) := by
    have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := (volume : Measure ℝ))
      (f := fun (u : ℝ) (t : ℝ) => ψ t * cexp ((3 / 4 + t * I) * (u : ℂ)))
      (a₀ := a)
      (s := fun _ => b) (by fun_prop) continuous_const
    simpa only using this
  set Eh : ℝ → ℂ := fun u => ∫ t in a..b, ψ t * cexp ((3 / 4 + t * I) * u) with hEh_def
  set G : ℝ → ℝ := fun u => ‖Eh u‖ ^ 2
  have hG : Continuous G := by fun_prop
  refine (box_le hG (fun u => by positivity) L).trans ?_
  set w : ℝ × ℝ → ℂ := fun q => 3 / 2 + ((q.1 - q.2 : ℝ) : ℂ) * I
  set kk : ℝ × ℝ → ℝ × ℝ → ℂ := fun p q =>
    ψ q.1 * (starRingEnd ℂ) (ψ q.2) * cexp (w q * ((L + p.1 + p.2 : ℝ) : ℂ))
  have hkk : Continuous (Function.uncurry kk) := by
    simp only [kk, w, Function.uncurry_def]
    fun_prop
  -- `G u` as a double integral
  have hGq : ∀ u : ℝ, ((G u : ℝ) : ℂ) = ∫ q, ψ q.1 * (starRingEnd ℂ) (ψ q.2) *
      cexp (w q * u) ∂(ν.prod ν) := by
    intro u
    have h1 : ((G u : ℝ) : ℂ) = Eh u * (starRingEnd ℂ) (Eh u) := by
      simp only [G]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    have h2 : Eh u = ∫ t, ψ t * cexp ((3 / 4 + t * I) * u) ∂ν := by
      simp only [Eh, ν]; rw [intervalIntegral.integral_of_le hab]
    rw [h2, ← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [map_mul, conj_exp_mul_real, w]
    have : (3 / 2 + ((q.1 - q.2 : ℝ) : ℂ) * I) * u =
        (3 / 4 + q.1 * I) * u + (starRingEnd ℂ) (3 / 4 + q.2 * I) * u := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_ofNat]
      push_cast; ring
    rw [this, Complex.exp_add]
    ring
  -- the outer double integral as a product integral
  have hμint : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → Integrable f (μ2.prod μ2) := fun hf =>
    integrable_of_continuous_ae_mem_real hf (isCompact_Icc.prod isCompact_Icc)
      (ae_mem_prod_Ioc 0 2 0 2)
  have hcνint : ∀ {f : ℝ × ℝ → ℂ}, Continuous f → Integrable f (ν.prod ν) := fun hf =>
    integrable_of_continuous_ae_mem hf (isCompact_Icc.prod isCompact_Icc)
      (ae_mem_prod_Ioc a b a b)
  have hνint : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → Integrable f (ν.prod ν) := fun hf =>
    integrable_of_continuous_ae_mem_real hf (isCompact_Icc.prod isCompact_Icc)
      (ae_mem_prod_Ioc a b a b)
  have hiter : (∫ s in (0 : ℝ)..2, ∫ t in (0 : ℝ)..2, G (L + s + t)) =
      ∫ p, G (L + p.1 + p.2) ∂(μ2.prod μ2) := by
    rw [integral_prod _ (hμint (by fun_prop)), intervalIntegral.integral_of_le (by norm_num)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only []
    rw [intervalIntegral.integral_of_le (by norm_num)]
  -- swap
  have hswap : (∫ p, ((G (L + p.1 + p.2) : ℝ) : ℂ) ∂(μ2.prod μ2)) =
      ∫ q, ψ q.1 * (starRingEnd ℂ) (ψ q.2) * (cexp (w q * L) * boxE (w q) ^ 2) ∂(ν.prod ν) := by
    have e1 : (fun p : ℝ × ℝ => ((G (L + p.1 + p.2) : ℝ) : ℂ)) =
        fun p => ∫ q, kk p q ∂(ν.prod ν) := by
      ext p; rw [hGq]
    rw [e1]
    have hint4 : Integrable (Function.uncurry kk) ((μ2.prod μ2).prod (ν.prod ν)) := by
      refine integrable_of_continuous_ae_mem hkk
        (K := (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) ×ˢ (Icc a b ×ˢ Icc a b))
        ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)) ?_
      have h1 := ae_mem_prod_Ioc 0 2 0 2
      have h2 := ae_mem_prod_Ioc a b a b
      have h3 := (Measure.quasiMeasurePreserving_fst (μ := μ2.prod μ2) (ν := ν.prod ν)).ae h1
      have h4 := (Measure.quasiMeasurePreserving_snd (μ := μ2.prod μ2) (ν := ν.prod ν)).ae h2
      filter_upwards [h3, h4] with z hz1 hz2
      exact ⟨hz1, hz2⟩
    rw [integral_integral_swap hint4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [kk]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have e2 : (fun p : ℝ × ℝ => cexp (w q * ((L + p.1 + p.2 : ℝ) : ℂ))) =
        fun p => cexp (w q * L) * (cexp (w q * p.1) * cexp (w q * p.2)) := by
      ext p
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [e2, MeasureTheory.integral_const_mul,
      integral_prod_mul (fun s : ℝ => cexp (w q * s)) (fun s : ℝ => cexp (w q * s))]
    have e3 : ∫ s, cexp (w q * s) ∂μ2 = boxE (w q) := by
      simp only [μ2, boxE]; rw [intervalIntegral.integral_of_le (by norm_num)]
    rw [e3]
    ring
  -- the pointwise bound
  set C0 : ℝ := (Real.exp 3 + 1) ^ 2 * Real.exp (3 / 2 * L)
  have hpt : ∀ q : ℝ × ℝ, ‖ψ q.1 * (starRingEnd ℂ) (ψ q.2) * (cexp (w q * L) * boxE (w q) ^ 2)‖
      ≤ C0 * ((‖ψ q.1‖ ^ 2 * (1 + (q.1 - q.2) ^ 2)⁻¹ +
        ‖ψ q.2‖ ^ 2 * (1 + (q.2 - q.1) ^ 2)⁻¹) / 2) := by
    intro q
    have hw0 : w q ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp [w] at this
    have hb := norm_boxE_le hw0 (A := 3 / 2) (by simp [w])
    have hwn : 1 + (q.1 - q.2) ^ 2 ≤ ‖w q‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; nlinarith
    have hb2 : ‖boxE (w q)‖ ^ 2 ≤ (Real.exp 3 + 1) ^ 2 * (1 + (q.1 - q.2) ^ 2)⁻¹ := by
      have h3 : Real.exp (2 * (3 / 2)) = Real.exp 3 := by norm_num
      rw [h3] at hb
      have hwpos : 0 < ‖w q‖ := norm_pos_iff.mpr hw0
      calc ‖boxE (w q)‖ ^ 2 ≤ ((Real.exp 3 + 1) / ‖w q‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = (Real.exp 3 + 1) ^ 2 / ‖w q‖ ^ 2 := by rw [div_pow]
        _ ≤ (Real.exp 3 + 1) ^ 2 / (1 + (q.1 - q.2) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hwn
        _ = _ := by rw [div_eq_mul_inv]
    have hsym : (1 + (q.2 - q.1) ^ 2)⁻¹ = (1 + (q.1 - q.2) ^ 2)⁻¹ := by ring_nf
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_pow, Complex.norm_exp, hsym]
    have he : (w q * L).re = 3 / 2 * L := by simp [w]
    rw [he]
    have hamgm : ‖ψ q.1‖ * ‖ψ q.2‖ ≤ (‖ψ q.1‖ ^ 2 + ‖ψ q.2‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖ψ q.1‖ - ‖ψ q.2‖)]
    have hk : 0 ≤ (1 + (q.1 - q.2) ^ 2)⁻¹ := by positivity
    calc ‖ψ q.1‖ * ‖ψ q.2‖ * (Real.exp (3 / 2 * L) * ‖boxE (w q)‖ ^ 2)
        ≤ ((‖ψ q.1‖ ^ 2 + ‖ψ q.2‖ ^ 2) / 2) *
            (Real.exp (3 / 2 * L) * ((Real.exp 3 + 1) ^ 2 * (1 + (q.1 - q.2) ^ 2)⁻¹)) := by
          gcongr
      _ = C0 * ((‖ψ q.1‖ ^ 2 * (1 + (q.1 - q.2) ^ 2)⁻¹ +
            ‖ψ q.2‖ ^ 2 * (1 + (q.1 - q.2) ^ 2)⁻¹) / 2) := by ring
  -- integrate the pointwise bound
  set K1 : ℝ × ℝ → ℝ := fun q => ‖ψ q.1‖ ^ 2 * (1 + (q.1 - q.2) ^ 2)⁻¹
  have hK1 : Continuous K1 := by
    simp only [K1]
    exact (by fun_prop : Continuous fun q : ℝ × ℝ => ‖ψ q.1‖ ^ 2).mul
      (Continuous.inv₀ (by fun_prop) fun q => by positivity)
  have hK1int : ∫ q, K1 q ∂(ν.prod ν) ≤ Real.pi * ∫ t in a..b, ‖ψ t‖ ^ 2 := by
    rw [integral_prod _ (hνint hK1), intervalIntegral.integral_of_le hab,
      ← MeasureTheory.integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => ?_) ?_ ?_
    · exact integral_nonneg fun y => by simp only [K1]; positivity
    · refine Integrable.const_mul ?_ _
      refine integrable_of_continuous_ae_mem_real (μ := ν) (by fun_prop) (K := Icc a b)
        isCompact_Icc ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Ioc_subset_Icc_self ht
    · refine Filter.Eventually.of_forall fun t => ?_
      simp only [K1]
      rw [MeasureTheory.integral_const_mul, mul_comm Real.pi]
      exact mul_le_mul_of_nonneg_left (integral_kernel_le t a b) (by positivity)
  have hK2 : ∫ q, ‖ψ q.2‖ ^ 2 * (1 + (q.2 - q.1) ^ 2)⁻¹ ∂(ν.prod ν) = ∫ q, K1 q ∂(ν.prod ν) := by
    rw [← integral_prod_swap]
    rfl
  have hbound : ‖∫ q, ψ q.1 * (starRingEnd ℂ) (ψ q.2) * (cexp (w q * L) * boxE (w q) ^ 2)
      ∂(ν.prod ν)‖ ≤ C0 * (Real.pi * ∫ t in a..b, ‖ψ t‖ ^ 2) := by
    refine (norm_integral_le_of_norm_le ?_ (Filter.Eventually.of_forall hpt)).trans ?_
    · have hc2 : Continuous fun q : ℝ × ℝ => ‖ψ q.2‖ ^ 2 * (1 + (q.2 - q.1) ^ 2)⁻¹ :=
        (by fun_prop : Continuous fun q : ℝ × ℝ => ‖ψ q.2‖ ^ 2).mul
          (Continuous.inv₀ (by fun_prop) fun q => by positivity)
      exact ((hνint (hK1.add hc2)).div_const 2).const_mul C0
    · rw [MeasureTheory.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hc2 : Continuous fun q : ℝ × ℝ => ‖ψ q.2‖ ^ 2 * (1 + (q.2 - q.1) ^ 2)⁻¹ :=
        (by fun_prop : Continuous fun q : ℝ × ℝ => ‖ψ q.2‖ ^ 2).mul
          (Continuous.inv₀ (by fun_prop) fun q => by positivity)
      rw [MeasureTheory.integral_div, integral_add (hνint hK1) (hνint hc2), hK2]
      linarith
  have hreal : (∫ s in (0 : ℝ)..2, ∫ t in (0 : ℝ)..2, G (L + s + t)) ≤
      C0 * (Real.pi * ∫ t in a..b, ‖ψ t‖ ^ 2) := by
    rw [hiter]
    have hc : ((∫ p, G (L + p.1 + p.2) ∂(μ2.prod μ2) : ℝ) : ℂ) =
        ∫ q, ψ q.1 * (starRingEnd ℂ) (ψ q.2) * (cexp (w q * L) * boxE (w q) ^ 2) ∂(ν.prod ν) := by
      rw [← hswap]
      exact (integral_ofReal (𝕜 := ℂ)).symm
    refine le_trans ?_ (hc ▸ hbound)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  calc 2 * ∫ s in (0 : ℝ)..2, ∫ t in (0 : ℝ)..2, G (L + s + t)
      ≤ 2 * (C0 * (Real.pi * ∫ t in a..b, ‖ψ t‖ ^ 2)) := by linarith
    _ = _ := by simp only [C0]; ring

end

end Cramer1936.LayerB
