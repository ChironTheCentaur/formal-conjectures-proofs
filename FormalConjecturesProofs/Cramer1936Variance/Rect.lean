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
# Cramér (1936) prime gaps, Layer B: rectangle contour integrals

`rectInt f z w` is the boundary integral of `f` over the axis-parallel rectangle with opposite
corners `z` and `w`, in the convention of Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`.

* `rectInt_inv_sub`: for `p` strictly inside, `rectInt (fun s => (s - p)⁻¹) z w = 2 π i`. The
  primitive `log (s - p)` is used on the bottom, right and top sides, and `log (p - s)` on the
  left side; the two differ by `± π i` at the two left corners.
* `rectInt_eq_zero`: Cauchy's theorem (Mathlib).
* Linearity (`rectInt_add`, `rectInt_const_mul`, `rectInt_finset_sum`), `rectInt_congr`
  (only boundary values matter), and `sum_rectInt_stack` (a vertical stack of rectangles).
-/

@[expose] public section

set_option autoImplicit false

open Complex MeasureTheory Set intervalIntegral

namespace Cramer1936.LayerB

noncomputable section

/-- The boundary integral of `f` over the rectangle with corners `z` and `w`. -/
def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I * (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I * (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

/-- The four sides of the rectangle are interval integrable. -/
def RectEdgeIntegrable (f : ℂ → ℂ) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im

/-- The boundary of the rectangle with corners `z` and `w`. -/
def rectBdry (z w : ℂ) : Set ℂ :=
  {s | (s.re ∈ uIcc z.re w.re ∧ (s.im = z.im ∨ s.im = w.im)) ∨
    (s.im ∈ uIcc z.im w.im ∧ (s.re = z.re ∨ s.re = w.re))}

lemma rectEdgeIntegrable_of_continuousOn {f : ℂ → ℂ} {z w : ℂ}
    (hf : ContinuousOn f (rectBdry z w)) : RectEdgeIntegrable f z w := by
  have hh : ∀ c : ℝ, (c = z.im ∨ c = w.im) →
      IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume z.re w.re := by
    intro c hc
    refine ContinuousOn.intervalIntegrable ?_
    refine hf.comp (by fun_prop) fun x hx => ?_
    left; simpa using ⟨hx, hc⟩
  have hv : ∀ c : ℝ, (c = z.re ∨ c = w.re) →
      IntervalIntegrable (fun y : ℝ => f (c + y * I)) volume z.im w.im := by
    intro c hc
    refine ContinuousOn.intervalIntegrable ?_
    refine hf.comp (by fun_prop) fun y hy => ?_
    right; simpa using ⟨hy, hc⟩
  exact ⟨hh _ (Or.inl rfl), hh _ (Or.inr rfl), hv _ (Or.inr rfl), hv _ (Or.inl rfl)⟩

lemma rectInt_congr {f g : ℂ → ℂ} {z w : ℂ} (h : EqOn f g (rectBdry z w)) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  have hh : ∀ c : ℝ, (c = z.im ∨ c = w.im) →
      (∫ x : ℝ in z.re..w.re, f (x + c * I)) = ∫ x : ℝ in z.re..w.re, g (x + c * I) := by
    intro c hc
    refine integral_congr fun x hx => h ?_
    left; simpa using ⟨hx, hc⟩
  have hv : ∀ c : ℝ, (c = z.re ∨ c = w.re) →
      (∫ y : ℝ in z.im..w.im, f (c + y * I)) = ∫ y : ℝ in z.im..w.im, g (c + y * I) := by
    intro c hc
    refine integral_congr fun y hy => h ?_
    right; simpa using ⟨hy, hc⟩
  rw [hh _ (Or.inl rfl), hh _ (Or.inr rfl), hv _ (Or.inr rfl), hv _ (Or.inl rfl)]

lemma rectInt_add {f g : ℂ → ℂ} {z w : ℂ} (hf : RectEdgeIntegrable f z w)
    (hg : RectEdgeIntegrable g z w) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  unfold rectInt
  rw [integral_add hf.1 hg.1, integral_add hf.2.1 hg.2.1, integral_add hf.2.2.1 hg.2.2.1,
    integral_add hf.2.2.2 hg.2.2.2]
  ring

lemma rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectInt (fun s => c * f s) z w = c * rectInt f z w := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma RectEdgeIntegrable.add {f g : ℂ → ℂ} {z w : ℂ} (hf : RectEdgeIntegrable f z w)
    (hg : RectEdgeIntegrable g z w) : RectEdgeIntegrable (fun s => f s + g s) z w :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

lemma RectEdgeIntegrable.const_mul {f : ℂ → ℂ} {z w : ℂ} (hf : RectEdgeIntegrable f z w)
    (c : ℂ) : RectEdgeIntegrable (fun s => c * f s) z w :=
  ⟨hf.1.const_mul c, hf.2.1.const_mul c, hf.2.2.1.const_mul c, hf.2.2.2.const_mul c⟩

lemma rectEdgeIntegrable_zero (z w : ℂ) : RectEdgeIntegrable (fun _ => 0) z w :=
  ⟨intervalIntegrable_const, intervalIntegrable_const, intervalIntegrable_const,
    intervalIntegrable_const⟩

lemma RectEdgeIntegrable.finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {z w : ℂ}
    (hf : ∀ i ∈ S, RectEdgeIntegrable (f i) z w) :
    RectEdgeIntegrable (fun s => ∑ i ∈ S, f i s) z w := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using rectEdgeIntegrable_zero z w
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma rectInt_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) {z w : ℂ}
    (hf : ∀ i ∈ S, RectEdgeIntegrable (f i) z w) :
    rectInt (fun s => ∑ i ∈ S, f i s) z w = ∑ i ∈ S, rectInt (f i) z w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold rectInt
    simp
  | insert a S ha ih =>
    have hS : ∀ i ∈ S, RectEdgeIntegrable (f i) z w :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [rectInt_add (hf a (Finset.mem_insert_self a S)) (RectEdgeIntegrable.finset_sum S hS),
      ih hS]

/-- Cauchy's theorem for rectangles (Mathlib). -/
lemma rectInt_eq_zero {f : ℂ → ℂ} {z w : ℂ}
    (hf : DifferentiableOn ℂ f (uIcc z.re w.re ×ℂ uIcc z.im w.im)) : rectInt f z w = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hf
  simpa [rectInt, smul_eq_mul] using h

/-! ### `∮ (s - p)⁻¹ ds = 2 π i` -/

private lemma log_sub_log_neg_of_im_pos {u : ℂ} (hu : 0 < u.im) :
    Complex.log u - Complex.log (-u) = Real.pi * I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu]
  push_cast
  ring

private lemma log_sub_log_neg_of_im_neg {u : ℂ} (hu : u.im < 0) :
    Complex.log u - Complex.log (-u) = -(Real.pi * I) := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg hu]
  push_cast
  ring

/-- Horizontal side: `∫_a^b (x + c i - p)⁻¹ dx = log (b + c i - p) - log (a + c i - p)` when the
side stays off the slit, i.e. `c ≠ Im p`. -/
private lemma integral_horiz {p : ℂ} {a b c : ℝ} (hc : c ≠ p.im) :
    (∫ x : ℝ in a..b, ((x : ℂ) + c * I - p)⁻¹) =
      Complex.log (b + c * I - p) - Complex.log (a + c * I - p) := by
  have hslit : ∀ x : ℝ, ((x : ℂ) + c * I - p) ∈ slitPlane := by
    intro x
    refine Or.inr ?_
    simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      zero_add, add_zero]
    exact sub_ne_zero.mpr hc
  have hne : ∀ x : ℝ, ((x : ℂ) + c * I - p) ≠ 0 := fun x => slitPlane_ne_zero (hslit x)
  refine integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Complex.log ((x : ℂ) + c * I - p))
    (fun x _ => ?_) ?_
  · have h1 : HasDerivAt (fun v : ℂ => v + (c * I - p)) 1 (x : ℂ) :=
      (hasDerivAt_id (x : ℂ)).add_const _
    have h2 := (Complex.hasDerivAt_log (by simpa [add_sub_assoc] using hslit x)).comp
      (x : ℂ) h1
    have h3 := h2.comp_ofReal
    simpa [add_sub_assoc, Function.comp_def] using h3
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (by fun_prop) fun x _ => hne x

/-- Vertical side with the primitive `log (s - p)`, valid when `c > Re p`. -/
private lemma integral_vert_right {p : ℂ} {a b c : ℝ} (hc : p.re < c) :
    I * (∫ y : ℝ in a..b, ((c : ℂ) + y * I - p)⁻¹) =
      Complex.log (c + b * I - p) - Complex.log (c + a * I - p) := by
  have hslit : ∀ y : ℝ, ((c : ℂ) + y * I - p) ∈ slitPlane := by
    intro y
    refine Or.inl ?_
    simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero]
    linarith
  have hne : ∀ y : ℝ, ((c : ℂ) + y * I - p) ≠ 0 := fun y => slitPlane_ne_zero (hslit y)
  rw [← intervalIntegral.integral_const_mul]
  refine integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log ((c : ℂ) + y * I - p))
    (fun y _ => ?_) ?_
  · have h1 : HasDerivAt (fun v : ℂ => (c : ℂ) + v * I - p) I (y : ℂ) := by
      have := (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (c : ℂ)).sub_const p
      simpa only [id, one_mul] using this
    have h3 := ((Complex.hasDerivAt_log (hslit y)).comp (y : ℂ) h1).comp_ofReal
    exact h3.congr_deriv (mul_comm _ _)
  · refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y _ => hne y)

/-- Vertical side with the primitive `log (p - s)`, valid when `c < Re p`. -/
private lemma integral_vert_left {p : ℂ} {a b c : ℝ} (hc : c < p.re) :
    I * (∫ y : ℝ in a..b, ((c : ℂ) + y * I - p)⁻¹) =
      Complex.log (p - (c + b * I)) - Complex.log (p - (c + a * I)) := by
  have hslit : ∀ y : ℝ, (p - ((c : ℂ) + y * I)) ∈ slitPlane := by
    intro y
    refine Or.inl ?_
    simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero]
    linarith
  have hne : ∀ y : ℝ, ((c : ℂ) + y * I - p) ≠ 0 := by
    intro y h
    apply slitPlane_ne_zero (hslit y)
    linear_combination -h
  rw [← intervalIntegral.integral_const_mul]
  refine integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log (p - ((c : ℂ) + y * I)))
    (fun y _ => ?_) ?_
  · have h1 : HasDerivAt (fun v : ℂ => p - ((c : ℂ) + v * I)) (-I) (y : ℂ) := by
      have := (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (c : ℂ)).const_sub p
      simpa only [id, one_mul] using this
    have h3 := ((Complex.hasDerivAt_log (hslit y)).comp (y : ℂ) h1).comp_ofReal
    refine h3.congr_deriv ?_
    have h5 : ((c : ℂ) + (y : ℂ) * I - p) = -(p - ((c : ℂ) + (y : ℂ) * I)) := by ring
    rw [h5, inv_neg]
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y _ => hne y)

/-- **Residue of `(s - p)⁻¹`**: for `p` strictly inside the rectangle, the boundary integral is
`2 π i`. -/
theorem rectInt_inv_sub {p z w : ℂ} (h1 : z.re < p.re) (h2 : p.re < w.re) (h3 : z.im < p.im)
    (h4 : p.im < w.im) : rectInt (fun s => (s - p)⁻¹) z w = 2 * Real.pi * I := by
  unfold rectInt
  rw [integral_horiz h3.ne, integral_horiz h4.ne', integral_vert_right h2,
    integral_vert_left h1]
  have hc4 : 0 < ((z.re : ℂ) + w.im * I - p).im := by simp; linarith
  have hc1 : ((z.re : ℂ) + z.im * I - p).im < 0 := by simp; linarith
  have e4 := log_sub_log_neg_of_im_pos hc4
  have e1 := log_sub_log_neg_of_im_neg hc1
  have n4 : -((z.re : ℂ) + w.im * I - p) = p - (z.re + w.im * I) := by ring
  have n1 : -((z.re : ℂ) + z.im * I - p) = p - (z.re + z.im * I) := by ring
  rw [n4] at e4
  rw [n1] at e1
  linear_combination e4 - e1

/-- For `p` outside the closed rectangle, the boundary integral of `(s - p)⁻¹` vanishes. -/
theorem rectInt_inv_sub_of_notMem {p z w : ℂ} (hp : p ∉ uIcc z.re w.re ×ℂ uIcc z.im w.im) :
    rectInt (fun s => (s - p)⁻¹) z w = 0 := by
  refine rectInt_eq_zero fun s hs => ?_
  have hsp : s - p ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hs; exact hp hs
  exact ((differentiableAt_id.sub_const p).inv hsp).differentiableWithinAt

/-! ### Stacking rectangles vertically -/

/-- A vertical stack of rectangles `[σ₁, σ₂] × [a_j, a_{j+1}]`: the horizontal sides telescope
and the vertical sides add up. -/
theorem sum_rectInt_stack (f : ℂ → ℂ) (σ₁ σ₂ : ℝ) (a : ℕ → ℝ) (n : ℕ)
    (hR : ∀ j < n, IntervalIntegrable (fun y : ℝ => f (σ₂ + y * I)) volume (a j) (a (j + 1)))
    (hL : ∀ j < n, IntervalIntegrable (fun y : ℝ => f (σ₁ + y * I)) volume (a j) (a (j + 1))) :
    ∑ j ∈ Finset.range n, rectInt f (σ₁ + a j * I) (σ₂ + a (j + 1) * I) =
      (∫ x : ℝ in σ₁..σ₂, f (x + a 0 * I)) - (∫ x : ℝ in σ₁..σ₂, f (x + a n * I)) +
        I * (∫ y : ℝ in a 0..a n, f (σ₂ + y * I)) - I * (∫ y : ℝ in a 0..a n, f (σ₁ + y * I)) := by
  unfold rectInt
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rw [← sum_integral_adjacent_intervals hR, ← sum_integral_adjacent_intervals hL,
    Finset.mul_sum, Finset.mul_sum]
  have htel := Finset.sum_range_sub' (fun j => ∫ x : ℝ in σ₁..σ₂, f (x + a j * I)) n
  rw [← htel, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end

end Cramer1936.LayerB
