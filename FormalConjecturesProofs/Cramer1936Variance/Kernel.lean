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

public import FormalConjecturesProofs.Cramer1936Variance.Perron

/-!
# Cramér (1936) prime gaps, Layer B: the kernel `w(s) = ((1 + h)^s - 1) κ_δ(s)`

For `0 < δ ≤ 1/4`, `0 ≤ h ≤ 1/2` and `0 ≤ Re s ≤ 2`, `s ≠ 0`:

* `‖w(s)‖ ≤ 4 h` and `‖w(s)‖ ≤ 8 / ‖s‖` (`norm_wK_le_h`, `norm_wK_le_inv`);
* `‖w(s)‖ ≤ 70 / (δ² ‖s‖³)` (`norm_wK_le_cube`);
* `w(1) = h (1 + δ)` (`wK_one`).

The bounds come from the mean value inequality: `(1 + h)^s - 1` is a first difference and the
numerator of `κ_δ` a second difference of `t ↦ (1 + t)^{s + 2}`.
-/

@[expose] public section

set_option autoImplicit false

open Complex Set

namespace Cramer1936.LayerB

noncomputable section

/-- The kernel `w(s) = ((1 + h)^s - 1) κ_δ(s)`. -/
def wK (δ h : ℝ) (s : ℂ) : ℂ := ((((1 + h : ℝ) : ℂ) ^ s) - 1) * kap δ s

private lemma one_add_ofReal_slit {t : ℝ} (ht : -1 < t) : (1 + (t : ℂ)) ∈ slitPlane := by
  refine Or.inl ?_
  simp only [add_re, one_re, ofReal_re]
  linarith

private lemma hasDerivAt_one_add_cpow (w : ℂ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun u : ℝ => (1 + (u : ℂ)) ^ w) (w * (1 + (t : ℂ)) ^ (w - 1)) t := by
  have h1 : HasDerivAt (fun z : ℂ => 1 + z) 1 (t : ℂ) := (hasDerivAt_id (t : ℂ)).const_add 1
  have h2 := (h1.cpow_const (c := w) (one_add_ofReal_slit ht)).comp_ofReal
  simpa using h2

private lemma norm_one_add_cpow {t : ℝ} (ht : -1 < t) (w : ℂ) :
    ‖(1 + (t : ℂ)) ^ w‖ = (1 + t) ^ w.re := by
  have : (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]

private lemma rpow_le_of_le {b e B E : ℝ} (hb : 1 ≤ b) (hbB : b ≤ B) (he : e ≤ E) (hE : 0 ≤ E) :
    b ^ e ≤ B ^ E :=
  (Real.rpow_le_rpow_of_exponent_le hb he).trans
    (Real.rpow_le_rpow (by linarith) hbB hE)

/-- `‖(1 + h)^s - 1‖ ≤ (3/2) h ‖s‖`. -/
lemma norm_cpow_sub_one_le {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2) {s : ℂ}
    (hs2 : s.re ≤ 2) : ‖(((1 + h : ℝ) : ℂ) ^ s) - 1‖ ≤ 3 / 2 * h * ‖s‖ := by
  have hderiv : ∀ t ∈ Icc (0 : ℝ) h, HasDerivWithinAt (fun u : ℝ => (1 + (u : ℂ)) ^ s)
      (s * (1 + (t : ℂ)) ^ (s - 1)) (Icc 0 h) t :=
    fun t ht => (hasDerivAt_one_add_cpow s (by linarith [ht.1])).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) h, ‖s * (1 + (t : ℂ)) ^ (s - 1)‖ ≤ 3 / 2 * ‖s‖ := by
    intro t ht
    rw [norm_mul, norm_one_add_cpow (by linarith [ht.1])]
    have : (1 + t) ^ (s - 1).re ≤ 3 / 2 := by
      have h1 := rpow_le_of_le (b := 1 + t) (e := (s - 1).re) (B := 3 / 2) (E := 1)
        (by linarith [ht.1]) (by linarith [ht.2]) (by simp; linarith) zero_le_one
      simpa using h1
    nlinarith [norm_nonneg s]
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound h ⟨hh0, le_rfl⟩
  have e1 : (1 + ((h : ℝ) : ℂ)) ^ s = (((1 + h : ℝ) : ℂ) ^ s) := by push_cast; ring_nf
  have e0 : (1 + ((0 : ℝ) : ℂ)) ^ s = 1 := by simp
  rw [e1, e0, sub_zero] at hm
  linarith

/-- `‖(1 + h)^s - 1‖ ≤ 13/4`. -/
lemma norm_cpow_sub_one_le' {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2) {s : ℂ}
    (hs2 : s.re ≤ 2) : ‖(((1 + h : ℝ) : ℂ) ^ s) - 1‖ ≤ 13 / 4 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), norm_one]
  have : (1 + h) ^ s.re ≤ (3 / 2) ^ (2 : ℝ) :=
    rpow_le_of_le (by linarith) (by linarith) hs2 (by norm_num)
  have h2 : (3 / 2 : ℝ) ^ (2 : ℝ) = 9 / 4 := by norm_num
  linarith

/-- The numerator of `κ_δ` is a second difference: its norm is at most
`δ² ‖s + 1‖ ‖s + 2‖ (9/4)`. -/
lemma norm_second_diff_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) {s : ℂ}
    (hs2 : s.re ≤ 2) :
    ‖((1 + 2 * δ : ℝ) : ℂ) ^ (s + 2) - 2 * (((1 + δ : ℝ) : ℂ) ^ (s + 2)) + 1‖ ≤
      δ ^ 2 * (9 / 4 * (‖s + 1‖ * ‖s + 2‖)) := by
  set φ : ℝ → ℂ := fun u => (1 + (u : ℂ)) ^ (s + 2) with hφ
  set φ' : ℝ → ℂ := fun u => (s + 2) * (1 + (u : ℂ)) ^ (s + 2 - 1) with hφ'
  have hφd : ∀ t : ℝ, -1 < t → HasDerivAt φ (φ' t) t :=
    fun t ht => hasDerivAt_one_add_cpow (s + 2) ht
  have hφ'd : ∀ t : ℝ, -1 < t →
      HasDerivAt φ' ((s + 2) * ((s + 2 - 1) * (1 + (t : ℂ)) ^ (s + 2 - 1 - 1))) t :=
    fun t ht => (hasDerivAt_one_add_cpow (s + 2 - 1) ht).const_mul (s + 2)
  set C : ℝ := 9 / 4 * (‖s + 1‖ * ‖s + 2‖) with hC
  have hφ''_le : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * δ →
      ‖(s + 2) * ((s + 2 - 1) * (1 + (u : ℂ)) ^ (s + 2 - 1 - 1))‖ ≤ C := by
    intro u hu0 hu1
    rw [norm_mul, norm_mul, norm_one_add_cpow (by linarith)]
    have e1 : s + 2 - 1 = s + 1 := by ring
    have e2 : (s + 2 - 1 - 1).re = s.re := by simp; ring
    rw [e2, e1]
    have : (1 + u) ^ s.re ≤ 9 / 4 := by
      have h1 := rpow_le_of_le (b := 1 + u) (e := s.re) (B := 3 / 2) (E := 2)
        (by linarith) (by linarith) hs2 (by norm_num)
      have h2 : (3 / 2 : ℝ) ^ (2 : ℝ) = 9 / 4 := by norm_num
      linarith
    rw [hC]
    have hn : 0 ≤ ‖s + 2‖ * ‖s + 1‖ := by positivity
    nlinarith [norm_nonneg (s + 1), norm_nonneg (s + 2)]
  -- `g t = φ (t + δ) - φ t` on `[0, δ]`
  set g : ℝ → ℂ := fun t => φ (t + δ) - φ t with hg
  set g' : ℝ → ℂ := fun t => φ' (t + δ) - φ' t with hg'
  have hgd : ∀ t ∈ Icc (0 : ℝ) δ, HasDerivWithinAt g (g' t) (Icc 0 δ) t := by
    intro t ht
    have h1 : HasDerivAt (fun u => φ (u + δ)) (φ' (t + δ)) t :=
      (hφd (t + δ) (by linarith [ht.1])).comp_add_const t δ
    have h2 := hφd t (by linarith [ht.1])
    exact (h1.sub h2).hasDerivWithinAt
  have hg'b : ∀ t ∈ Ico (0 : ℝ) δ, ‖g' t‖ ≤ C * δ := by
    intro t ht
    have hd : ∀ u ∈ Icc t (t + δ), HasDerivWithinAt φ'
        ((s + 2) * ((s + 2 - 1) * (1 + (u : ℂ)) ^ (s + 2 - 1 - 1))) (Icc t (t + δ)) u :=
      fun u hu => (hφ'd u (by linarith [hu.1, ht.1])).hasDerivWithinAt
    have hb : ∀ u ∈ Ico t (t + δ),
        ‖(s + 2) * ((s + 2 - 1) * (1 + (u : ℂ)) ^ (s + 2 - 1 - 1))‖ ≤ C :=
      fun u hu => hφ''_le u (by linarith [hu.1, ht.1]) (by linarith [hu.2, ht.2])
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (t + δ)
      ⟨by linarith, le_rfl⟩
    simpa [hg'] using h
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hgd hg'b δ ⟨hδ0.le, le_rfl⟩
  have e : g δ - g 0 = ((1 + 2 * δ : ℝ) : ℂ) ^ (s + 2) - 2 * (((1 + δ : ℝ) : ℂ) ^ (s + 2)) + 1 := by
    simp only [hg, hφ]
    push_cast
    simp only [zero_add, add_zero, Complex.one_cpow]
    ring_nf
  rw [e] at h
  calc _ ≤ C * δ * (δ - 0) := h
    _ = δ ^ 2 * C := by ring

lemma norm_add_nat_ge {s : ℂ} (hs : 0 ≤ s.re) (k : ℝ) (hk : 0 ≤ k) : ‖s‖ ≤ ‖s + k‖ := by
  rw [← Real.sqrt_sq (norm_nonneg s), ← Real.sqrt_sq (norm_nonneg (s + k))]
  refine Real.sqrt_le_sqrt ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith

lemma ker3_ne {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    s * (s + 1) * (s + 2) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero hs0 ?_) ?_ <;>
  · intro h; have := congr_arg Complex.re h; simp at this; linarith

/-- `‖κ_δ(s)‖ ≤ (9/4) / ‖s‖`. -/
lemma norm_kap_le_inv {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) {s : ℂ} (hs0 : 0 ≤ s.re)
    (hs2 : s.re ≤ 2) (hs : s ≠ 0) : ‖kap δ s‖ ≤ 9 / 4 / ‖s‖ := by
  unfold kap ArtinLayerB.ker3
  have hN := norm_second_diff_le hδ0 hδ hs2
  have hs1 : s + 1 ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hs2' : s + 2 ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
  rw [norm_mul, norm_div, norm_inv, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hδ0.le]
  have hp1 : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hp2 : 0 < ‖s + 1‖ := norm_pos_iff.mpr hs1
  have hp3 : 0 < ‖s + 2‖ := norm_pos_iff.mpr hs2'
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hp1]
  calc ‖((1 + 2 * δ : ℝ) : ℂ) ^ (s + 2) - 2 * (((1 + δ : ℝ) : ℂ) ^ (s + 2)) + 1‖ *
        (‖s‖ * ‖s + 1‖ * ‖s + 2‖)⁻¹ * ‖s‖
      ≤ δ ^ 2 * (9 / 4 * (‖s + 1‖ * ‖s + 2‖)) * (‖s‖ * ‖s + 1‖ * ‖s + 2‖)⁻¹ * ‖s‖ := by
        gcongr
    _ = 9 / 4 * δ ^ 2 := by field_simp

/-- `‖κ_δ(s)‖ ≤ 21 / (δ² ‖s‖³)`. -/
lemma norm_kap_le_cube {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) {s : ℂ} (hs0 : 0 ≤ s.re)
    (hs2 : s.re ≤ 2) (hs : s ≠ 0) : ‖kap δ s‖ ≤ 21 / (δ ^ 2 * ‖s‖ ^ 3) := by
  unfold kap ArtinLayerB.ker3
  have hN : ‖((1 + 2 * δ : ℝ) : ℂ) ^ (s + 2) - 2 * (((1 + δ : ℝ) : ℂ) ^ (s + 2)) + 1‖ ≤ 21 := by
    have h1 : ‖((1 + 2 * δ : ℝ) : ℂ) ^ (s + 2)‖ ≤ 81 / 16 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have := rpow_le_of_le (b := 1 + 2 * δ) (e := (s + 2).re) (B := 3 / 2) (E := 4)
        (by linarith) (by linarith) (by simp; linarith) (by norm_num)
      have h2 : (3 / 2 : ℝ) ^ (4 : ℝ) = 81 / 16 := by norm_num
      linarith
    have h2 : ‖((1 + δ : ℝ) : ℂ) ^ (s + 2)‖ ≤ 81 / 16 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have := rpow_le_of_le (b := 1 + δ) (e := (s + 2).re) (B := 3 / 2) (E := 4)
        (by linarith) (by linarith) (by simp; linarith) (by norm_num)
      have h2 : (3 / 2 : ℝ) ^ (4 : ℝ) = 81 / 16 := by norm_num
      linarith
    calc _ ≤ ‖((1 + 2 * δ : ℝ) : ℂ) ^ (s + 2) - 2 * (((1 + δ : ℝ) : ℂ) ^ (s + 2))‖ + ‖(1 : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ ‖((1 + 2 * δ : ℝ) : ℂ) ^ (s + 2)‖ + ‖2 * (((1 + δ : ℝ) : ℂ) ^ (s + 2))‖ + 1 := by
          rw [norm_one]; linarith [norm_sub_le (((1 + 2 * δ : ℝ) : ℂ) ^ (s + 2))
            (2 * (((1 + δ : ℝ) : ℂ) ^ (s + 2)))]
      _ ≤ 21 := by
          rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
          linarith
  have hp1 : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hk1 := norm_add_nat_ge hs0 1 zero_le_one
  have hk2 := norm_add_nat_ge hs0 2 zero_le_two
  push_cast at hk1 hk2
  rw [norm_mul, norm_div, norm_inv, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hδ0.le]
  have hden : ‖s‖ ^ 3 ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by
    have : ‖s‖ * ‖s‖ ≤ ‖s + 1‖ * ‖s + 2‖ := mul_le_mul hk1 hk2 (norm_nonneg _) (by positivity)
    nlinarith
  calc ‖((1 + 2 * δ : ℝ) : ℂ) ^ (s + 2) - 2 * (((1 + δ : ℝ) : ℂ) ^ (s + 2)) + 1‖ / δ ^ 2 *
        (‖s‖ * ‖s + 1‖ * ‖s + 2‖)⁻¹
      ≤ 21 / δ ^ 2 * (‖s‖ ^ 3)⁻¹ := by
        gcongr
    _ = 21 / (δ ^ 2 * ‖s‖ ^ 3) := by field_simp

lemma norm_wK_le_h {δ h : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2)
    {s : ℂ} (hs0 : 0 ≤ s.re) (hs2 : s.re ≤ 2) (hs : s ≠ 0) : ‖wK δ h s‖ ≤ 4 * h := by
  unfold wK
  rw [norm_mul]
  have h1 := norm_cpow_sub_one_le hh0 hh hs2
  have h2 := norm_kap_le_inv hδ0 hδ hs0 hs2 hs
  have hp : 0 < ‖s‖ := norm_pos_iff.mpr hs
  calc _ ≤ 3 / 2 * h * ‖s‖ * (9 / 4 / ‖s‖) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 27 / 8 * h := by field_simp; ring
    _ ≤ 4 * h := by linarith

lemma norm_wK_le_inv {δ h : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2)
    {s : ℂ} (hs0 : 0 ≤ s.re) (hs2 : s.re ≤ 2) (hs : s ≠ 0) : ‖wK δ h s‖ ≤ 8 / ‖s‖ := by
  unfold wK
  rw [norm_mul]
  have h1 := norm_cpow_sub_one_le' hh0 hh hs2
  have h2 := norm_kap_le_inv hδ0 hδ hs0 hs2 hs
  have hp : 0 < ‖s‖ := norm_pos_iff.mpr hs
  calc _ ≤ 13 / 4 * (9 / 4 / ‖s‖) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ ≤ 8 / ‖s‖ := by rw [← mul_div_assoc]; gcongr; norm_num

lemma norm_wK_le_cube {δ h : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2)
    {s : ℂ} (hs0 : 0 ≤ s.re) (hs2 : s.re ≤ 2) (hs : s ≠ 0) :
    ‖wK δ h s‖ ≤ 70 / (δ ^ 2 * ‖s‖ ^ 3) := by
  unfold wK
  rw [norm_mul]
  have h1 := norm_cpow_sub_one_le' hh0 hh hs2
  have h2 := norm_kap_le_cube hδ0 hδ hs0 hs2 hs
  have hp : 0 < ‖s‖ := norm_pos_iff.mpr hs
  calc _ ≤ 13 / 4 * (21 / (δ ^ 2 * ‖s‖ ^ 3)) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ ≤ 70 / (δ ^ 2 * ‖s‖ ^ 3) := by rw [← mul_div_assoc]; gcongr; norm_num

lemma wK_one {δ : ℝ} (h : ℝ) (hδ0 : 0 < δ) : wK δ h 1 = h * (1 + δ) := by
  unfold wK kap ArtinLayerB.ker3
  have e3 : (1 : ℂ) + 2 = ((3 : ℕ) : ℂ) := by norm_num
  rw [Complex.cpow_one, e3, Complex.cpow_natCast, Complex.cpow_natCast]
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  push_cast
  field_simp
  ring

lemma differentiableAt_kap (δ : ℝ) {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (kap δ) s := by
  unfold kap ArtinLayerB.ker3
  have hne := ker3_ne hs.le (by intro h; rw [h] at hs; simp at hs)
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((1 + 2 * δ : ℝ) : ℂ) ^ (s + 2)) s := by
    by_cases h0 : ((1 + 2 * δ : ℝ) : ℂ) = 0
    · rw [h0]
      have : (fun s : ℂ => (0 : ℂ) ^ (s + 2)) =ᶠ[nhds s] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (-2 : ℝ) < s.re by linarith)] with z hz
        refine Complex.zero_cpow ?_
        intro h; have := congr_arg Complex.re h; simp at this hz; linarith
      exact (differentiableAt_const _).congr_of_eventuallyEq this
    · exact (differentiableAt_id.add_const 2).const_cpow (Or.inl h0)
  have h2 : DifferentiableAt ℂ (fun s : ℂ => ((1 + δ : ℝ) : ℂ) ^ (s + 2)) s := by
    by_cases h0 : ((1 + δ : ℝ) : ℂ) = 0
    · rw [h0]
      have : (fun s : ℂ => (0 : ℂ) ^ (s + 2)) =ᶠ[nhds s] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (-2 : ℝ) < s.re by linarith)] with z hz
        refine Complex.zero_cpow ?_
        intro h; have := congr_arg Complex.re h; simp at this hz; linarith
      exact (differentiableAt_const _).congr_of_eventuallyEq this
    · exact (differentiableAt_id.add_const 2).const_cpow (Or.inl h0)
  refine (((h1.sub (h2.const_mul 2)).add_const 1).div_const _).mul ?_
  refine DifferentiableAt.inv ?_ hne
  fun_prop

lemma differentiableAt_wK (δ h : ℝ) (hh : 0 ≤ h) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (wK δ h) s := by
  unfold wK
  have h0 : ((1 + h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  exact ((differentiableAt_id.const_cpow (Or.inl h0)).sub_const 1).mul
    (differentiableAt_kap δ hs)

end

end Cramer1936.LayerB
