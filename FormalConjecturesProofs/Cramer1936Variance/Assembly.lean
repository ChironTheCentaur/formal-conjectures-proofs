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

public import FormalConjecturesProofs.Cramer1936Variance.Explicit
public import FormalConjecturesProofs.Cramer1936Variance.Selberg

/-!
# Cramér (1936) prime gaps, Layer B: assembling the mean-square bound

Fix `X ≥ 4`, `1/X ≤ h ≤ 1/2`, `δ = 1/X` and `K = ⌈X⁴⌉ + 1`. For `x ∈ [X, 2X]`
(`decomp_pointwise`)

  `|ψ(x + h x) - ψ(x) - h x| ≤ 42 log X + ‖Z(x)‖ + ‖E(x)‖ + C`,

where `Z(x) = ∑ m_ρ w(ρ) x^ρ` is the zero sum of `explicit_formula` and `E(x)` the integral
over `Re s = 1/4`. The `42 log X` is the smoothing error (`abs_psi_sub_Sd_le`); the constant
collects `x w(1) - h x`, the Perron tails beyond height `K`, and the two horizontal edges.

Selberg's lemmas, after `x = e^u`, give `∫_X^{2X} ‖Z‖² ≪ h X² (log X)²` (`integral_Z_le`,
using the zero counts `∑ m_ρ ≤ 200 log (K + 7)` per tile) and `∫_X^{2X} ‖E‖² ≪ h X² (log X)²`
(`integral_E_le`, using `‖G(1/4 + it)‖ ≪ log (K + 7)`).
-/

@[expose] public section

set_option autoImplicit false

open Complex MeasureTheory Metric Set

namespace Cramer1936.LayerB

noncomputable section

/-! ### Real-variable lemmas -/

lemma cpow_exp_real (u : ℝ) (w : ℂ) : ((Real.exp u : ℝ) : ℂ) ^ w = cexp (w * u) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]

lemma integral_subst_exp {f : ℝ → ℝ} {X : ℝ} (hX : 0 < X) (hf : ContinuousOn f (Icc X (2 * X))) :
    ∫ x in X..(2 * X), f x =
      ∫ u in (Real.log X)..(Real.log (2 * X)), f (Real.exp u) * Real.exp u := by
  have hX2 : (0 : ℝ) < 2 * X := by linarith
  have hle : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX (by linarith)
  have hmaps : Real.exp '' uIcc (Real.log X) (Real.log (2 * X)) ⊆ Icc X (2 * X) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [uIcc_of_le hle] at hu
    exact ⟨by rw [← Real.exp_log hX]; exact Real.exp_le_exp.mpr hu.1,
      by rw [← Real.exp_log hX2]; exact Real.exp_le_exp.mpr hu.2⟩
  have h := intervalIntegral.integral_comp_mul_deriv' (a := Real.log X) (b := Real.log (2 * X))
    (f := Real.exp) (f' := Real.exp) (g := f) (fun u _ => Real.hasDerivAt_exp u)
    Real.continuous_exp.continuousOn (hf.mono hmaps)
  rw [Real.exp_log hX, Real.exp_log hX2] at h
  rw [← h]
  rfl

lemma integral_window_le {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ u, 0 ≤ G u) {X : ℝ}
    (hX : 0 < X) :
    ∫ u in (Real.log X)..(Real.log (2 * X)), G u ≤
      ∫ u in (Real.log X - 1 / 2 + 1 / 2)..(Real.log X - 1 / 2 + 3 / 2), G u := by
  have hl2 : Real.log (2 * X) = Real.log X + Real.log 2 := by
    rw [Real.log_mul (by norm_num) hX.ne']; ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have h2' : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  refine intervalIntegral.integral_mono_interval (by linarith) (by rw [hl2]; linarith)
    (by rw [hl2]; linarith) (Filter.Eventually.of_forall fun u => hG0 u)
    (hG.intervalIntegrable _ _)

/-- A sum of values dominated on consecutive unit intervals is at most the integral. -/
lemma sum_le_integral_of_le {g : ℝ → ℝ} (hg : Integrable g) (hgc : Continuous g)
    (hg0 : ∀ t, 0 ≤ g t) (A : ℝ) (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j < n, ∀ t ∈ Icc (A + j) (A + j + 1), f j ≤ g t) :
    ∑ j ∈ Finset.range n, f j ≤ ∫ t, g t := by
  have h1 : ∀ j < n, f j ≤ ∫ t in (A + j)..(A + (j + 1 : ℕ)), g t := by
    intro j hj
    have hint := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => f j) (g := g)
      (a := A + j) (b := A + (j + 1 : ℕ)) (by push_cast; linarith) intervalIntegrable_const
      (hgc.intervalIntegrable _ _) (fun t ht => hf j hj t
        ⟨by push_cast at ht; linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have e : (A + ((j + 1 : ℕ) : ℝ) - (A + j)) = 1 := by push_cast; ring
    rw [e, one_mul] at hint
    exact hint
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
    (a := fun j : ℕ => A + j) (n := n) (fun j _ => hgc.intervalIntegrable _ _)
  calc ∑ j ∈ Finset.range n, f j
      ≤ ∑ j ∈ Finset.range n, ∫ t in (A + j)..(A + (j + 1 : ℕ)), g t :=
        Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.mp hj)
    _ = ∫ t in (A + (0 : ℕ))..(A + n), g t := h2
    _ ≤ ∫ t, g t := by
        rw [intervalIntegral.integral_of_le (by simp)]
        exact setIntegral_le_integral hg (Filter.Eventually.of_forall hg0)

lemma inv_one_add_sq_le_nine {h a b : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1) (hab : |a - b| ≤ 2) :
    (1 + (h * a) ^ 2)⁻¹ ≤ 9 * (1 + (h * b) ^ 2)⁻¹ := by
  suffices key : 1 + (h * b) ^ 2 ≤ 9 * (1 + (h * a) ^ 2) by
    have hpa : 0 < 1 + (h * a) ^ 2 := by positivity
    have hpb : 0 < 1 + (h * b) ^ 2 := by positivity
    calc (1 + (h * a) ^ 2)⁻¹ = 9 * (9 * (1 + (h * a) ^ 2))⁻¹ := by field_simp
      _ ≤ 9 * (1 + (h * b) ^ 2)⁻¹ := by gcongr
  have h1 : (a - b) ^ 2 ≤ 4 := by
    have := abs_le.mp hab; nlinarith
  have h2 : (h * b) ^ 2 ≤ 2 * (h * a) ^ 2 + 2 * (h * (a - b)) ^ 2 := by
    nlinarith [sq_nonneg (h * a + h * (a - b)), sq_nonneg (h * b - 2 * h * a)]
  have h3 : (h * (a - b)) ^ 2 ≤ 4 := by
    rw [mul_pow]; nlinarith
  nlinarith

lemma pair_kernel_le {γ γ' k k' : ℝ} (h1 : k - 1 / 2 ≤ γ) (h2 : γ ≤ k + 5 / 8)
    (h3 : k' - 1 / 2 ≤ γ') (h4 : γ' ≤ k' + 5 / 8) :
    1 / (4 + (γ - γ') ^ 2) ≤ 4 * (1 + (k - k') ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  set D := k - k'
  set e := (γ - γ') - D
  have he1 : -(9 / 8) ≤ e := by simp only [e, D]; linarith
  have he2 : e ≤ 9 / 8 := by simp only [e, D]; linarith
  have he : e ^ 2 ≤ (9 / 8) ^ 2 := by nlinarith
  have hd : γ - γ' = D + e := by simp only [e]; ring
  rw [hd]
  nlinarith [sq_nonneg (D + 4 / 3 * e)]

lemma integral_inv_one_add_sq_mul {h : ℝ} (hh : 0 < h) :
    ∫ t, (1 + (h * t) ^ 2)⁻¹ = Real.pi / h := by
  have := Measure.integral_comp_mul_left (fun t : ℝ => (1 + t ^ 2)⁻¹) h
  simp only [integral_univ_inv_one_add_sq, smul_eq_mul] at this
  rw [this, abs_inv, abs_of_pos hh]
  ring

lemma integrable_inv_one_add_sq_mul {h : ℝ} (hh : 0 < h) :
    Integrable fun t : ℝ => (1 + (h * t) ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.comp_mul_left' hh.ne'

/-! ### Elementary bounds -/

/-- The smoothing error: `|ψ(z) - Sd (1/X) z| ≤ 21 log X` for `X ≤ z ≤ 3X`. -/
lemma abs_psi_sub_Sd_le {X z : ℝ} (hX : 4 ≤ X) (hz1 : X ≤ z) (hz2 : z ≤ 3 * X) :
    |Chebyshev.psi z - Sd (1 / X) z| ≤ 21 * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hz0 : 0 < z := by linarith
  have hδ : 0 < 1 / X := by positivity
  have h1 := psi_le_Sd hδ hz0
  have h2 := Sd_le_psi hδ hz0
  have ha : 0 ≤ 2 * (1 / X * z) := by positivity
  have h3 := psi_add_sub_le (z := z) (a := 2 * (1 / X * z)) (by linarith) ha
  have h4 : 2 * (1 / X * z) ≤ 6 := by
    rw [show 2 * (1 / X * z) = 2 * z / X by ring, div_le_iff₀ hX0]; linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have h5 : Real.log (z + 2 * (1 / X * z)) ≤ 3 * Real.log X := by
    have e : 3 * Real.log X = Real.log (X ^ 3) := by rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have hXX : 16 ≤ X ^ 2 := by nlinarith
    have hX3 : 16 * X ≤ X ^ 3 := by nlinarith
    linarith
  have h6 : Chebyshev.psi (z + 2 * (1 / X * z)) - Chebyshev.psi z ≤ 21 * Real.log X := by
    have h7 : (2 * (1 / X * z) + 1) * Real.log (z + 2 * (1 / X * z)) ≤
        7 * (3 * Real.log X) := by
      have h8 : 0 ≤ Real.log (z + 2 * (1 / X * z)) := Real.log_nonneg (by linarith)
      exact mul_le_mul (by linarith) h5 h8 (by norm_num)
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- `‖w(s)‖² ≤ 128 h² / (1 + (h Im s)²)`. -/
lemma norm_wK_sq_le {δ h : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2)
    {s : ℂ} (hs0 : 0 ≤ s.re) (hs2 : s.re ≤ 2) (hs : s ≠ 0) :
    ‖wK δ h s‖ ^ 2 ≤ 128 * h ^ 2 * (1 + (h * s.im) ^ 2)⁻¹ := by
  have h1 := norm_wK_le_h hδ0 hδ hh0 hh hs0 hs2 hs
  have h2 := norm_wK_le_inv hδ0 hδ hh0 hh hs0 hs2 hs
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have him : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hw0 := norm_nonneg (wK δ h s)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_or_gt (h * |s.im|) 1 with hc | hc
  · have : (h * s.im) ^ 2 ≤ 1 := by
      rw [mul_pow, ← sq_abs s.im, ← mul_pow]
      have : 0 ≤ h * |s.im| := by positivity
      nlinarith
    have h3 : ‖wK δ h s‖ ^ 2 ≤ 16 * h ^ 2 := by nlinarith
    nlinarith
  · have hh' : 0 < h := by
      rcases hh0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hc; simp at hc; linarith
    have h3 : ‖wK δ h s‖ * ‖s‖ ≤ 8 := by
      rw [le_div_iff₀ hn] at h2; exact h2
    have h4 : ‖wK δ h s‖ * |s.im| ≤ 8 := by
      calc ‖wK δ h s‖ * |s.im| ≤ ‖wK δ h s‖ * ‖s‖ := mul_le_mul_of_nonneg_left him hw0
        _ ≤ 8 := h3
    have h5 : (‖wK δ h s‖ * |s.im|) ^ 2 ≤ 64 := by
      have : 0 ≤ ‖wK δ h s‖ * |s.im| := by positivity
      nlinarith
    have h6 : (h * s.im) ^ 2 = (h * |s.im|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [h6]
    have h7 : ‖wK δ h s‖ ^ 2 * (h * |s.im|) ^ 2 ≤ 64 * h ^ 2 := by
      have : ‖wK δ h s‖ ^ 2 * (h * |s.im|) ^ 2 = h ^ 2 * (‖wK δ h s‖ * |s.im|) ^ 2 := by ring
      rw [this]; nlinarith
    have h8 : ‖wK δ h s‖ ^ 2 ≤ 64 * h ^ 2 := by
      have : 1 ≤ (h * |s.im|) ^ 2 := by nlinarith
      nlinarith
    nlinarith

/-! ### Parameters -/

/-- `K = ⌈X⁴⌉ + 1`. -/
def KX (X : ℝ) : ℕ := ⌈X ^ 4⌉₊ + 1

/-- `log (K + 7)`. -/
def LK (X : ℝ) : ℝ := Real.log ((KX X : ℝ) + 7)

lemma KX_ge (X : ℝ) : X ^ 4 ≤ (KX X : ℝ) := by
  unfold KX; push_cast; linarith [Nat.le_ceil (X ^ 4)]

lemma one_le_KX (X : ℝ) : 1 ≤ KX X := by unfold KX; omega

lemma KX_le {X : ℝ} (hX : 4 ≤ X) : (KX X : ℝ) ≤ X ^ 4 + 2 := by
  unfold KX; push_cast
  have := Nat.ceil_lt_add_one (show 0 ≤ X ^ 4 by positivity)
  linarith

lemma one_le_LK (X : ℝ) : 1 ≤ LK X := by
  unfold LK
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (0 : ℝ) ≤ KX X := by positivity
  linarith

lemma LK_le {X : ℝ} (hX : 4 ≤ X) : LK X ≤ 5 * Real.log X := by
  unfold LK
  have hX0 : 0 < X := by linarith
  have e : 5 * Real.log X = Real.log (X ^ 5) := by rw [Real.log_pow]; norm_num
  rw [e]
  refine Real.log_le_log (by positivity) ?_
  have h1 := KX_le hX
  have h2 : X ^ 4 * 4 ≤ X ^ 4 * X := mul_le_mul_of_nonneg_left hX (by positivity)
  have h3 : (256 : ℝ) ≤ X ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hX 4]
  nlinarith

lemma LK_sq_le (X : ℝ) : LK X ^ 2 ≤ 32 * (KX X : ℝ) := by
  have hK : (1 : ℝ) ≤ KX X := by exact_mod_cast one_le_KX X
  have hpos : (0 : ℝ) < (KX X : ℝ) + 7 := by positivity
  have h1 := Real.log_le_rpow_div hpos.le (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 : ((KX X : ℝ) + 7) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * Real.sqrt ((KX X : ℝ) + 7) := by
    rw [Real.sqrt_eq_rpow]; ring
  rw [h2] at h1
  have h3 : 0 ≤ LK X := by linarith [one_le_LK X]
  have h4 : LK X ^ 2 ≤ 4 * ((KX X : ℝ) + 7) := by
    have := Real.sq_sqrt hpos.le
    unfold LK at h3 ⊢
    nlinarith [Real.sqrt_nonneg ((KX X : ℝ) + 7)]
  linarith

lemma ell_tc_le {K : ℕ} {k : ℤ} (hk : |(k : ℝ)| ≤ K + 1) :
    ell (tc k) ≤ Real.log ((K : ℝ) + 7) := by
  unfold ell tc
  refine Real.log_le_log (by positivity) ?_
  have : |(k : ℝ) + 1 / 16| ≤ |(k : ℝ)| + 1 / 16 := by
    have := abs_add_le (k : ℝ) (1 / 16); simpa using this
  linarith

/-! ### The pointwise decomposition -/

variable (TD : TileData)

/-- The integral over `Re s = 1/4`, divided by `2π`. -/
def Ex (X h x : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ y in (ht TD (-(KX X : ℤ)))..(ht TD (KX X : ℤ)),
    Fint x (1 / X) h (((1 / 4 : ℝ) : ℂ) + y * I)

/-- The zero sum. -/
def Zx (X h x : ℝ) : ℂ := Zsum TD x (1 / X) h (KX X)

/-- The constant of the pointwise decomposition. -/
def Cerr : ℝ := 280 * BL + 1 + 15 * 10 ^ 11

lemma Phi_one {x δ h : ℝ} (hδ : 0 < δ) : Phi x δ h 1 = x * (h * (1 + δ)) := by
  unfold Phi
  rw [Complex.cpow_one, wK_one h hδ]

lemma norm_ofReal_cpow_le {x σ : ℝ} (hx : 1 ≤ x) (hσ : σ ≤ 2) (y : ℝ) :
    ‖(x : ℂ) ^ ((σ : ℂ) + y * I)‖ ≤ x ^ 2 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  have : ((σ : ℂ) + y * I).re = σ := by simp
  rw [this]
  calc x ^ σ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hσ
    _ = x ^ 2 := by norm_num

/-- `F` on the two horizontal edges at heights `ht (± K)`. -/
lemma norm_Fint_edge {X h x σ : ℝ} (hX : 4 ≤ X) (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2)
    (hx1 : X ≤ x) (hx2 : x ≤ 2 * X) (hσ1 : 1 / 4 ≤ σ) (hσ2 : σ ≤ 2) {k : ℤ}
    (hk : k = (KX X : ℤ) ∨ k = -(KX X : ℤ)) :
    ‖Fint x (1 / X) h (σ + ht TD k * I)‖ ≤ 15 * 10 ^ 11 := by
  set K := KX X with hK_def
  have hX0 : 0 < X := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast one_le_KX X
  have hKX := KX_ge X
  have hδ0 : 0 < 1 / X := by positivity
  have hδ : 1 / X ≤ 1 / 4 := by rw [div_le_div_iff₀ hX0 (by norm_num)]; linarith
  set s : ℂ := σ + ht TD k * I with hs_def
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = ht TD k := by simp [s]
  -- `|ht k| ≥ K / 2`
  have hht : (K : ℝ) / 2 ≤ |ht TD k| := by
    rcases hk with rfl | rfl
    · have := ht_ge TD (K : ℤ); push_cast at this
      rw [abs_of_pos (by linarith)]; linarith
    · have := ht_le TD (-(K : ℤ)); push_cast at this
      rw [abs_of_neg (by linarith)]; linarith
  have hs0 : s ≠ 0 := by
    intro h0; have := congr_arg Complex.im h0; rw [hsim] at this
    simp at this; rw [this] at hht; simp at hht; linarith
  have hsn : (K : ℝ) / 2 ≤ ‖s‖ := by
    have := Complex.abs_im_le_norm s; rw [hsim] at this; linarith
  -- the bound on `G`
  have hell : ∀ j : ℤ, |(j : ℝ)| ≤ K + 1 → ell (tc j) ≤ LK X := fun j hj => ell_tc_le hj
  have hkabs : |(k : ℝ)| ≤ K + 1 := by
    rcases hk with rfl | rfl <;> simp
  have hkabs' : |((k - 1 : ℤ) : ℝ)| ≤ K + 1 := by
    rcases hk with rfl | rfl
    · push_cast; rw [abs_of_nonneg (by linarith)]; linarith
    · push_cast; rw [abs_of_nonpos (by linarith)]; linarith
  have hG := norm_Gz_on_ht TD (k := k) hσ1 hσ2
  have hL1 := one_le_LK X
  have hGb : ‖Gz s‖ ≤ 2 * 10 ^ 7 * LK X ^ 2 := by
    have e1 := hell k hkabs
    have e2 := hell (k - 1) hkabs'
    have e0 : 0 ≤ ell (tc k) := by linarith [one_le_ell (tc k)]
    have e0' : 0 ≤ ell (tc (k - 1)) := by linarith [one_le_ell (tc (k - 1))]
    have h1 : 3200 * ell (tc k) * (200 * ell (tc (k - 1)) + 200 * ell (tc k) + 1) ≤
        3200 * LK X * (400 * LK X + 1) := by
      gcongr
      linarith
    nlinarith
  -- the bound on `Φ`
  have hPhi : ‖Phi x (1 / X) h s‖ ≤ 2240 / (K : ℝ) ^ 2 := by
    unfold Phi
    rw [norm_mul]
    have hc := norm_ofReal_cpow_le (x := x) (σ := σ) (by linarith) hσ2 (ht TD k)
    have hw := norm_wK_le_cube hδ0 hδ hh0 hh (by rw [hsre]; linarith) (by rw [hsre]; exact hσ2) hs0
    have hx2' : x ^ 2 ≤ 4 * X ^ 2 := by nlinarith
    have hn3 : ((K : ℝ) / 2) ^ 3 ≤ ‖s‖ ^ 3 := pow_le_pow_left₀ (by positivity) hsn 3
    have hw' : ‖wK (1 / X) h s‖ ≤ 560 * X ^ 2 / (K : ℝ) ^ 3 := by
      refine hw.trans ?_
      have hsn0 : 0 < ‖s‖ := norm_pos_iff.mpr hs0
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e : 560 * X ^ 2 * ((1 / X) ^ 2 * ‖s‖ ^ 3) = 560 * ‖s‖ ^ 3 := by field_simp
      rw [e]
      nlinarith [hn3]
    calc ‖(x : ℂ) ^ s‖ * ‖wK (1 / X) h s‖ ≤ (4 * X ^ 2) * (560 * X ^ 2 / (K : ℝ) ^ 3) :=
          mul_le_mul (hc.trans hx2') hw' (norm_nonneg _) (by positivity)
      _ = 2240 * X ^ 4 / (K : ℝ) ^ 3 := by ring
      _ ≤ 2240 * (K : ℝ) / (K : ℝ) ^ 3 := by gcongr
      _ = 2240 / (K : ℝ) ^ 2 := by field_simp
  have hLK := LK_sq_le X
  unfold Fint
  rw [norm_mul]
  calc ‖Gz s‖ * ‖Phi x (1 / X) h s‖ ≤ (2 * 10 ^ 7 * LK X ^ 2) * (2240 / (K : ℝ) ^ 2) :=
        mul_le_mul hGb hPhi (norm_nonneg _) (by positivity)
    _ ≤ (2 * 10 ^ 7 * (32 * K)) * (2240 / (K : ℝ) ^ 2) := by gcongr
    _ = 1433600000000 / K := by field_simp; ring
    _ ≤ 15 * 10 ^ 11 := by rw [div_le_iff₀ (by linarith)]; nlinarith

/-- The Perron tails beyond height `K`. -/
lemma tail_bound {X h x : ℝ} (hX : 4 ≤ X) (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2)
    (hx1 : X ≤ x) (hx2 : x ≤ 2 * X) :
    Integrable (fun y : ℝ => Fint x (1 / X) h (((2 : ℝ) : ℂ) + y * I)) ∧
    ‖(∫ y : ℝ, Fint x (1 / X) h (((2 : ℝ) : ℂ) + y * I)) -
      ∫ y in (ht TD (-(KX X : ℤ)))..(ht TD (KX X : ℤ)),
        Fint x (1 / X) h (((2 : ℝ) : ℂ) + y * I)‖ ≤ 560 * BL * Real.pi := by
  set K := KX X with hK_def
  have hX0 : 0 < X := by linarith
  have hx0 : 0 < x := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast one_le_KX X
  have hKX := KX_ge X
  have hδ0 : 0 < 1 / X := by positivity
  have hδ : 1 / X ≤ 1 / 4 := by rw [div_le_div_iff₀ hX0 (by norm_num)]; linarith
  set f : ℝ → ℂ := fun y => Fint x (1 / X) h (((2 : ℝ) : ℂ) + y * I) with hf_def
  have hBL := BL_nonneg
  -- pointwise bound
  have hpt : ∀ y : ℝ, ‖f y‖ ≤ BL * (280 * X ^ 4) / ‖(((2 : ℝ) : ℂ) + y * I)‖ ^ 3 := by
    intro y
    set s : ℂ := ((2 : ℝ) : ℂ) + y * I
    have hsre : s.re = 2 := by simp [s]
    have hs0 : s ≠ 0 := by
      intro h0; have := congr_arg Complex.re h0; rw [hsre] at this; simp at this
    have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    simp only [hf_def, Fint, Phi]
    rw [norm_mul, norm_mul]
    have hG : ‖Gz s‖ ≤ BL := by
      have := norm_Gz_two_le y; simpa [s] using this
    have hc := norm_ofReal_cpow_le (x := x) (σ := 2) (by linarith) le_rfl y
    have hw := norm_wK_le_cube hδ0 hδ hh0 hh (by rw [hsre]; norm_num) (by rw [hsre]) hs0
    have hx2' : x ^ 2 ≤ 4 * X ^ 2 := by nlinarith
    have hw' : ‖wK (1 / X) h s‖ ≤ 70 * X ^ 2 / ‖s‖ ^ 3 := by
      refine hw.trans (le_of_eq ?_); field_simp
    calc ‖Gz s‖ * (‖(x : ℂ) ^ s‖ * ‖wK (1 / X) h s‖)
        ≤ BL * ((4 * X ^ 2) * (70 * X ^ 2 / ‖s‖ ^ 3)) := by
          gcongr
          · exact hc.trans hx2'
      _ = BL * (280 * X ^ 4) / ‖s‖ ^ 3 := by ring
  have hns : ∀ y : ℝ, 1 + y ^ 2 ≤ ‖(((2 : ℝ) : ℂ) + y * I)‖ ^ 2 := by
    intro y; rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hns1 : ∀ y : ℝ, 1 ≤ ‖(((2 : ℝ) : ℂ) + y * I)‖ := by
    intro y
    have := Complex.abs_re_le_norm (((2 : ℝ) : ℂ) + y * I)
    have hre : (((2 : ℝ) : ℂ) + y * I).re = 2 := by simp
    rw [hre, abs_of_pos two_pos] at this; linarith
  have hcont : Continuous f := by
    have h1 : Continuous fun y : ℝ => Gz (2 + y * I) := continuous_Gz_two
    have h2 : Continuous fun y : ℝ => Phi x (1 / X) h (((2 : ℝ) : ℂ) + y * I) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      exact (differentiableAt_Phi (δ := 1 / X) hx0 hh0 (s := ((2 : ℝ) : ℂ) + y * I)
        (by simp)).continuousAt.comp (f := fun t : ℝ => ((2 : ℝ) : ℂ) + t * I) (by fun_prop)
    have e : f = fun y : ℝ => Gz (2 + y * I) * Phi x (1 / X) h (((2 : ℝ) : ℂ) + y * I) := by
      ext y; simp only [hf_def, Fint]; push_cast; rfl
    rw [e]
    exact h1.mul h2
  have hmaj : ∀ y : ℝ, ‖f y‖ ≤ BL * (280 * X ^ 4) * (1 + y ^ 2)⁻¹ := by
    intro y
    refine (hpt y).trans ?_
    rw [← div_eq_mul_inv]
    have h3 : 1 + y ^ 2 ≤ ‖(((2 : ℝ) : ℂ) + y * I)‖ ^ 3 := by
      have := hns y; have := hns1 y
      calc 1 + y ^ 2 ≤ ‖(((2 : ℝ) : ℂ) + y * I)‖ ^ 2 := hns y
        _ ≤ ‖(((2 : ℝ) : ℂ) + y * I)‖ ^ 3 := by
            rw [pow_succ]; nlinarith [norm_nonneg (((2 : ℝ) : ℂ) + y * I)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h3
  have hgint : Integrable fun y : ℝ => BL * (280 * X ^ 4) * (1 + y ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul _
  have hint : Integrable f :=
    hgint.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => hmaj y)
  refine ⟨hint, ?_⟩
  set a := ht TD (-(K : ℤ))
  set b := ht TD (K : ℤ)
  have ha : a ≤ -(K : ℝ) - 3 / 8 := by have := ht_le TD (-(K : ℤ)); push_cast at this; linarith
  have hb : (K : ℝ) - 1 / 2 ≤ b := by have := ht_ge TD (K : ℤ); push_cast at this; linarith
  have hab : a ≤ b := by linarith
  rw [intervalIntegral.integral_of_le hab, ← integral_add_compl measurableSet_Ioc hint,
    add_sub_cancel_left]
  have hcompl : ∀ y ∈ (Ioc a b)ᶜ, ‖f y‖ ≤ 560 * BL * (1 + y ^ 2)⁻¹ := by
    intro y hy
    have hy' : (K : ℝ) / 2 ≤ |y| := by
      simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hy
      rcases hy with hy | hy
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hsn : (K : ℝ) / 2 ≤ ‖(((2 : ℝ) : ℂ) + y * I)‖ := by
      have := Complex.abs_im_le_norm (((2 : ℝ) : ℂ) + y * I)
      have him : (((2 : ℝ) : ℂ) + y * I).im = y := by simp
      rw [him] at this; linarith
    have h3 : (K : ℝ) / 2 * (1 + y ^ 2) ≤ ‖(((2 : ℝ) : ℂ) + y * I)‖ ^ 3 := by
      rw [pow_succ]
      nlinarith [hns y, norm_nonneg (((2 : ℝ) : ℂ) + y * I)]
    refine (hpt y).trans ?_
    have hn3 : 0 < ‖(((2 : ℝ) : ℂ) + y * I)‖ ^ 3 :=
      pow_pos (lt_of_lt_of_le one_pos (hns1 y)) 3
    rw [← div_eq_mul_inv, div_le_div_iff₀ hn3 (by positivity)]
    have hKX4 : X ^ 4 ≤ (K : ℝ) := hKX
    have e1 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 560 * BL)
    have e2 := mul_le_mul_of_nonneg_left hKX4 (by positivity : (0 : ℝ) ≤ 280 * BL * (1 + y ^ 2))
    nlinarith [e1, e2]
  calc ‖∫ y in (Ioc a b)ᶜ, f y‖ ≤ ∫ y in (Ioc a b)ᶜ, 560 * BL * (1 + y ^ 2)⁻¹ := by
        refine norm_integral_le_of_norm_le ((integrable_inv_one_add_sq.const_mul _).integrableOn)
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with y hy
        exact hcompl y hy
    _ ≤ ∫ y, 560 * BL * (1 + y ^ 2)⁻¹ :=
        setIntegral_le_integral (integrable_inv_one_add_sq.const_mul _)
          (Filter.Eventually.of_forall fun y => by positivity)
    _ = 560 * BL * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

/-- **The pointwise decomposition.** -/
theorem decomp_pointwise (hRH : RiemannHypothesis) {X h x : ℝ} (hX : 4 ≤ X) (hh1 : 1 / X ≤ h)
    (hh2 : h ≤ 1 / 2) (hx1 : X ≤ x) (hx2 : x ≤ 2 * X) :
    |Chebyshev.psi (x + h * x) - Chebyshev.psi x - h * x| ≤
      42 * Real.log X + ‖Zx TD X h x‖ + ‖Ex TD X h x‖ + Cerr := by
  set K := KX X with hK_def
  set δ : ℝ := 1 / X with hδ_def
  have hX0 : 0 < X := by linarith
  have hx0 : 0 < x := by linarith
  have hh0 : 0 ≤ h := le_trans (by positivity) hh1
  have hδ0 : 0 < δ := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  -- smoothing error
  have hz : x + h * x = x * (1 + h) := by ring
  have e1 := abs_psi_sub_Sd_le (z := x * (1 + h)) hX (by nlinarith) (by nlinarith)
  have e2 := abs_psi_sub_Sd_le (z := x) hX hx1 (by linarith)
  rw [← hδ_def] at e1 e2
  -- Perron and the explicit formula
  set IR : ℂ := ∫ y : ℝ, Fint x δ h (((2 : ℝ) : ℂ) + y * I) with hIR
  set Iab : ℂ := ∫ y in (ht TD (-(K : ℤ)))..(ht TD (K : ℤ)), Fint x δ h (((2 : ℝ) : ℂ) + y * I)
    with hIab
  set B : ℂ := ∫ σ in (1 / 4 : ℝ)..2, Fint x δ h (σ + ht TD (-(K : ℤ)) * I) with hB
  set T : ℂ := ∫ σ in (1 / 4 : ℝ)..2, Fint x δ h (σ + ht TD (K : ℤ) * I) with hT
  set VL : ℂ := ∫ y in (ht TD (-(K : ℤ)))..(ht TD (K : ℤ)),
    Fint x δ h (((1 / 4 : ℝ) : ℂ) + y * I) with hVL
  have hP : (2 * Real.pi : ℂ) * ((Sd δ (x * (1 + h)) - Sd δ x : ℝ) : ℂ) = IR := by
    rw [Sd_sub_eq_integral hδ0 hh0 hx0, Complex.real_smul]
    have e : (fun y : ℝ => Gz (2 + y * I) * ((x : ℂ) ^ (2 + y * I) *
        ((((1 + h : ℝ) : ℂ) ^ (2 + y * I) - 1) * kap δ (2 + y * I)))) =
        fun y : ℝ => Fint x δ h (((2 : ℝ) : ℂ) + y * I) := by
      ext y; simp only [Fint, Phi, wK]; push_cast; rfl
    rw [e, ← hIR]
    push_cast
    field_simp
  have hE := explicit_formula TD hRH (δ := δ) hx0 hh0 (one_le_KX X)
  rw [← hIab, ← hB, ← hT, ← hVL] at hE
  -- the error terms
  have htail := (tail_bound TD hX hh0 hh2 hx1 hx2).2
  rw [← hδ_def, ← hIR, ← hIab] at htail
  have hedge : ∀ k : ℤ, (k = (K : ℤ) ∨ k = -(K : ℤ)) →
      ‖∫ σ in (1 / 4 : ℝ)..2, Fint x δ h (σ + ht TD k * I)‖ ≤ 7 / 4 * (15 * 10 ^ 11) := by
    intro k hk
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 4 : ℝ)) (b := 2)
      (C := 15 * 10 ^ 11) (f := fun σ : ℝ => Fint x δ h (σ + ht TD k * I)) (fun σ hσ => by
        rw [uIoc_of_le (by norm_num)] at hσ
        exact norm_Fint_edge TD hX hh0 hh2 hx1 hx2 hσ.1.le hσ.2 hk)
    rw [abs_of_pos (by norm_num)] at this
    linarith
  have hBb := hedge (-(K : ℤ)) (Or.inr rfl)
  have hTb := hedge (K : ℤ) (Or.inl rfl)
  rw [← hB] at hBb
  rw [← hT] at hTb
  have hPhi1 : ‖Phi x δ h 1 - ((h * x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Phi_one hδ0]
    have e : (x : ℂ) * ((h : ℂ) * (1 + (δ : ℂ))) - ((h * x : ℝ) : ℂ) = ((x * h * δ : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hδ_def]
    have : x * h * (1 / X) = h * (x / X) := by ring
    rw [this]
    have hxX : x / X ≤ 2 := by rw [div_le_iff₀ hX0]; linarith
    nlinarith
  -- combine
  set Fd : ℝ := Sd δ (x * (1 + h)) - Sd δ x - h * x with hFd
  have hcomb : (2 * Real.pi : ℂ) * (Fd : ℂ) = (IR - Iab) + 2 * Real.pi * (Phi x δ h 1 -
      ((h * x : ℝ) : ℂ)) - 2 * Real.pi * Zx TD X h x + I * (B - T) + VL := by
    have hZ : Zx TD X h x = Zsum TD x δ h K := rfl
    rw [hZ, hFd]
    push_cast
    push_cast at hP
    linear_combination hP + hE
  have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  have hFd_le : |Fd| ≤ ‖Zx TD X h x‖ + ‖Ex TD X h x‖ + Cerr := by
    have hnorm : 2 * Real.pi * |Fd| = ‖(2 * Real.pi : ℂ) * (Fd : ℂ)‖ := by
      rw [norm_mul, h2pi, Complex.norm_real, Real.norm_eq_abs]
    have hExVL : Ex TD X h x = (1 / (2 * Real.pi) : ℂ) * VL := rfl
    have hEx : ‖VL‖ = 2 * Real.pi * ‖Ex TD X h x‖ := by
      rw [hExVL, norm_mul, norm_div, norm_one, h2pi]
      field_simp
    have hb : ‖(IR - Iab) + 2 * Real.pi * (Phi x δ h 1 - ((h * x : ℝ) : ℂ)) -
        2 * Real.pi * Zx TD X h x + I * (B - T) + VL‖ ≤
        ‖IR - Iab‖ + 2 * Real.pi * ‖Phi x δ h 1 - ((h * x : ℝ) : ℂ)‖ +
          2 * Real.pi * ‖Zx TD X h x‖ + (‖B‖ + ‖T‖) + ‖VL‖ := by
      have n1 : ‖(2 * Real.pi : ℂ) * (Phi x δ h 1 - ((h * x : ℝ) : ℂ))‖ =
          2 * Real.pi * ‖Phi x δ h 1 - ((h * x : ℝ) : ℂ)‖ := by
        rw [norm_mul, h2pi]
      have n2 : ‖(2 * Real.pi : ℂ) * Zx TD X h x‖ = 2 * Real.pi * ‖Zx TD X h x‖ := by
        rw [norm_mul, h2pi]
      have n3 : ‖I * (B - T)‖ ≤ ‖B‖ + ‖T‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]; exact norm_sub_le _ _
      calc _ ≤ ‖(IR - Iab) + 2 * Real.pi * (Phi x δ h 1 - ((h * x : ℝ) : ℂ)) -
              2 * Real.pi * Zx TD X h x + I * (B - T)‖ + ‖VL‖ := norm_add_le _ _
        _ ≤ ‖(IR - Iab) + 2 * Real.pi * (Phi x δ h 1 - ((h * x : ℝ) : ℂ)) -
              2 * Real.pi * Zx TD X h x‖ + ‖I * (B - T)‖ + ‖VL‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖(IR - Iab) + 2 * Real.pi * (Phi x δ h 1 - ((h * x : ℝ) : ℂ))‖ +
              ‖(2 * Real.pi : ℂ) * Zx TD X h x‖ + ‖I * (B - T)‖ + ‖VL‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖IR - Iab‖ + ‖(2 * Real.pi : ℂ) * (Phi x δ h 1 - ((h * x : ℝ) : ℂ))‖ +
              ‖(2 * Real.pi : ℂ) * Zx TD X h x‖ + ‖I * (B - T)‖ + ‖VL‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ _ := by rw [n1, n2]; linarith
    have hBL := BL_nonneg
    have key : 2 * Real.pi * |Fd| ≤ 2 * Real.pi * (‖Zx TD X h x‖ + ‖Ex TD X h x‖ + Cerr) := by
      rw [hnorm, hcomb]
      refine hb.trans ?_
      rw [hEx]
      unfold Cerr
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      nlinarith [norm_nonneg (Zx TD X h x), norm_nonneg (Ex TD X h x)]
    exact le_of_mul_le_mul_left key (by positivity)
  -- conclude
  have hsplit : Chebyshev.psi (x + h * x) - Chebyshev.psi x - h * x =
      (Chebyshev.psi (x * (1 + h)) - Sd δ (x * (1 + h))) - (Chebyshev.psi x - Sd δ x) + Fd := by
    rw [hz, hFd]; ring
  rw [hsplit]
  calc |(Chebyshev.psi (x * (1 + h)) - Sd δ (x * (1 + h))) - (Chebyshev.psi x - Sd δ x) + Fd|
      ≤ |Chebyshev.psi (x * (1 + h)) - Sd δ (x * (1 + h))| + |Chebyshev.psi x - Sd δ x| + |Fd| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 21 * Real.log X + 21 * Real.log X + (‖Zx TD X h x‖ + ‖Ex TD X h x‖ + Cerr) := by
        gcongr
    _ = _ := by ring

/-! ### The zero sum in mean square -/

/-- The zeros of all tiles `-K ≤ k < K`, indexed by `(j, ρ)` with `k = j - K`. -/
def Pset (X : ℝ) : Finset (Σ _ : ℕ, ℂ) :=
  (Finset.range (2 * KX X)).sigma fun j => Zt TD ((j : ℤ) - KX X)

/-- The coefficient `m_ρ w(ρ)`. -/
def bco (X h : ℝ) (p : Σ _ : ℕ, ℂ) : ℂ := (TD.d ((p.1 : ℤ) - KX X) p.2 : ℂ) * wK (1 / X) h p.2

lemma mem_Pset {X : ℝ} {p : Σ _ : ℕ, ℂ} (hp : p ∈ Pset TD X) :
    p.1 < 2 * KX X ∧ p.2 ∈ TD.S ((p.1 : ℤ) - KX X) ∧
      ht TD ((p.1 : ℤ) - KX X) < p.2.im ∧ p.2.im < ht TD ((p.1 : ℤ) - KX X + 1) := by
  rcases p with ⟨j, ρ⟩
  simp only [Pset, Finset.mem_sigma, Finset.mem_range, Zt, Finset.mem_filter] at hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩

lemma im_bounds_Pset {X : ℝ} {p : Σ _ : ℕ, ℂ} (hp : p ∈ Pset TD X) :
    ((p.1 : ℝ) - KX X) - 1 / 2 ≤ p.2.im ∧ p.2.im ≤ ((p.1 : ℝ) - KX X) + 5 / 8 := by
  obtain ⟨_, _, h1, h2⟩ := mem_Pset TD hp
  have h3 := ht_ge TD ((p.1 : ℤ) - KX X)
  have h4 := ht_le TD ((p.1 : ℤ) - KX X + 1)
  push_cast at h3 h4
  constructor <;> linarith

lemma Zx_eq (X h x : ℝ) : Zx TD X h x = ∑ p ∈ Pset TD X, bco TD X h p * (x : ℂ) ^ p.2 := by
  unfold Zx Zsum Pset
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ρ _ => ?_
  simp only [bco, Phi]
  ring

/-- Zero counting per tile: `∑_{ρ ∈ Zt k} m_ρ ≤ 200 log (K + 7)`. -/
lemma sum_d_Zt_le {X : ℝ} {k : ℤ} (hk : |(k : ℝ)| ≤ KX X + 1) :
    ∑ ρ ∈ Zt TD k, (TD.d k ρ : ℝ) ≤ 200 * LK X := by
  calc ∑ ρ ∈ Zt TD k, (TD.d k ρ : ℝ) ≤ ∑ ρ ∈ TD.S k, (TD.d k ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ ≤ 200 * ell (tc k) := TD.count k
    _ ≤ 200 * LK X := by have := ell_tc_le (K := KX X) hk; unfold LK; linarith

lemma abs_tile_index_le {X : ℝ} {j : ℕ} (hj : j < 2 * KX X) :
    |((((j : ℤ) - KX X : ℤ)) : ℝ)| ≤ KX X + 1 := by
  push_cast
  have : (j : ℝ) < 2 * KX X := by exact_mod_cast hj
  rw [abs_le]; constructor <;> linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]

/-- **The pair sum.** -/
theorem pair_sum_le (hRH : RiemannHypothesis) {X h : ℝ} (hX : 4 ≤ X) (hh1 : 1 / X ≤ h)
    (hh2 : h ≤ 1 / 2) :
    ∑ q ∈ Pset TD X ×ˢ Pset TD X, ‖bco TD X h q.1‖ * ‖bco TD X h q.2‖ /
        (4 + (q.1.2.im - q.2.2.im) ^ 2) ≤ 2 * 10 ^ 9 * Real.pi ^ 2 * LK X ^ 2 * h := by
  set K := KX X with hK_def
  set P := Pset TD X with hP_def
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh1
  have hδ0 : 0 < 1 / X := by positivity
  have hδ : 1 / X ≤ 1 / 4 := by rw [div_le_div_iff₀ hX0 (by norm_num)]; linarith
  have hL1 := one_le_LK X
  set d : (Σ _ : ℕ, ℂ) → ℝ := fun p => (TD.d ((p.1 : ℤ) - K) p.2 : ℝ) with hd_def
  set W : (Σ _ : ℕ, ℂ) → ℝ := fun p => ‖wK (1 / X) h p.2‖ with hW_def
  set κ : (Σ _ : ℕ, ℂ) → (Σ _ : ℕ, ℂ) → ℝ := fun p q => 1 / (4 + (p.2.im - q.2.im) ^ 2)
    with hκ_def
  have hb : ∀ p, ‖bco TD X h p‖ = d p * W p := by
    intro p; simp only [bco, norm_mul, Complex.norm_natCast, d, W]; rfl
  have hd0 : ∀ p, 0 ≤ d p := fun p => by positivity
  have hW0 : ∀ p, 0 ≤ W p := fun p => norm_nonneg _
  have hκ0 : ∀ p q, 0 ≤ κ p q := fun p q => by positivity
  have hκs : ∀ p q, κ p q = κ q p := fun p q => by simp only [κ]; ring_nf
  -- Step C: the inner sums
  have hinner : ∀ p ∈ P, ∑ q ∈ P, d q * κ p q ≤ 7200 * Real.pi * LK X := by
    intro p hp
    set kp : ℝ := (p.1 : ℝ) - K
    have hpγ := im_bounds_Pset TD hp
    rw [hP_def, Pset, Finset.sum_sigma]
    have hstep : ∀ j ∈ Finset.range (2 * K), ∑ ρ ∈ Zt TD ((j : ℤ) - K),
        d ⟨j, ρ⟩ * κ p ⟨j, ρ⟩ ≤ 800 * LK X * (1 + (kp - ((j : ℝ) - K)) ^ 2)⁻¹ := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hcount := sum_d_Zt_le TD (abs_tile_index_le hj')
      have hk : ∀ ρ ∈ Zt TD ((j : ℤ) - K),
          κ p ⟨j, ρ⟩ ≤ 4 * (1 + (kp - ((j : ℝ) - K)) ^ 2)⁻¹ := by
        intro ρ hρ
        have hq : (⟨j, ρ⟩ : Σ _ : ℕ, ℂ) ∈ P := by
          rw [hP_def, Pset]; exact Finset.mem_sigma.mpr ⟨hj, hρ⟩
        have hqγ := im_bounds_Pset TD hq
        exact pair_kernel_le hpγ.1 hpγ.2 hqγ.1 hqγ.2
      calc ∑ ρ ∈ Zt TD ((j : ℤ) - K), d ⟨j, ρ⟩ * κ p ⟨j, ρ⟩
          ≤ ∑ ρ ∈ Zt TD ((j : ℤ) - K), d ⟨j, ρ⟩ * (4 * (1 + (kp - ((j : ℝ) - K)) ^ 2)⁻¹) :=
            Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hk ρ hρ) (hd0 _)
        _ = (∑ ρ ∈ Zt TD ((j : ℤ) - K), (TD.d ((j : ℤ) - K) ρ : ℝ)) *
              (4 * (1 + (kp - ((j : ℝ) - K)) ^ 2)⁻¹) := by rw [Finset.sum_mul]
        _ ≤ 200 * LK X * (4 * (1 + (kp - ((j : ℝ) - K)) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = 800 * LK X * (1 + (kp - ((j : ℝ) - K)) ^ 2)⁻¹ := by ring
    refine (Finset.sum_le_sum hstep).trans ?_
    have hg : Integrable fun t : ℝ => 7200 * LK X * (1 + (kp - t) ^ 2)⁻¹ :=
      (integrable_inv_one_add_sq.comp_sub_left kp).const_mul _
    have hle := sum_le_integral_of_le hg
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t => by positivity))
      (fun t => by positivity) (-(K : ℝ))
      (2 * K) (fun j => 800 * LK X * (1 + (kp - ((j : ℝ) - K)) ^ 2)⁻¹) (fun j _ t ht => by
        have h9 := inv_one_add_sq_le_nine (h := 1) (a := kp - ((j : ℝ) - K)) (b := kp - t)
          zero_le_one le_rfl (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
        simp only [one_mul] at h9
        nlinarith)
    refine hle.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_sub_left_eq_self (fun t : ℝ => (1 + t ^ 2)⁻¹) volume kp,
      integral_univ_inv_one_add_sq]
    ring
  -- Step D: the weights
  have houter : ∑ p ∈ P, d p * W p ^ 2 ≤ 230400 * Real.pi * LK X * h := by
    rw [hP_def, Pset, Finset.sum_sigma]
    have hstep : ∀ j ∈ Finset.range (2 * K),
        ∀ t ∈ Icc (-(K : ℝ) - 1 + j) (-(K : ℝ) - 1 + j + 1),
        ∑ ρ ∈ Zt TD ((j : ℤ) - K), d ⟨j, ρ⟩ * W ⟨j, ρ⟩ ^ 2 ≤
          230400 * LK X * h ^ 2 * (1 + (h * t) ^ 2)⁻¹ := by
      intro j hj t ht
      have hj' := Finset.mem_range.mp hj
      have hcount := sum_d_Zt_le TD (abs_tile_index_le hj')
      have hw : ∀ ρ ∈ Zt TD ((j : ℤ) - K),
          W ⟨j, ρ⟩ ^ 2 ≤ 1152 * h ^ 2 * (1 + (h * t) ^ 2)⁻¹ := by
        intro ρ hρ
        have hq : (⟨j, ρ⟩ : Σ _ : ℕ, ℂ) ∈ P := by
          rw [hP_def, Pset]; exact Finset.mem_sigma.mpr ⟨hj, hρ⟩
        have hqγ := im_bounds_Pset TD hq
        have hS := (mem_Pset TD hq).2.1
        have hre := re_of_mem_S TD hRH hS
        have hρ0 : ρ ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
        have h1 := norm_wK_sq_le hδ0 hδ hh0.le hh2 (s := ρ) (by rw [hre]; norm_num)
          (by rw [hre]; norm_num) hρ0
        have h2 := inv_one_add_sq_le_nine (h := h) (a := ρ.im) (b := t) hh0.le (by linarith)
          (by simp only at hqγ; rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
        simp only [W]
        nlinarith
      calc ∑ ρ ∈ Zt TD ((j : ℤ) - K), d ⟨j, ρ⟩ * W ⟨j, ρ⟩ ^ 2
          ≤ ∑ ρ ∈ Zt TD ((j : ℤ) - K), d ⟨j, ρ⟩ * (1152 * h ^ 2 * (1 + (h * t) ^ 2)⁻¹) :=
            Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hw ρ hρ) (hd0 _)
        _ = (∑ ρ ∈ Zt TD ((j : ℤ) - K), (TD.d ((j : ℤ) - K) ρ : ℝ)) *
              (1152 * h ^ 2 * (1 + (h * t) ^ 2)⁻¹) := by rw [Finset.sum_mul]
        _ ≤ 200 * LK X * (1152 * h ^ 2 * (1 + (h * t) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = 230400 * LK X * h ^ 2 * (1 + (h * t) ^ 2)⁻¹ := by ring
    have hg : Integrable fun t : ℝ => 230400 * LK X * h ^ 2 * (1 + (h * t) ^ 2)⁻¹ :=
      (integrable_inv_one_add_sq_mul hh0).const_mul _
    refine (sum_le_integral_of_le hg
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t => by positivity))
      (fun t => by positivity) (-(K : ℝ) - 1)
      (2 * K) _ (fun j hj t ht => hstep j (Finset.mem_range.mpr hj) t ht)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_inv_one_add_sq_mul hh0]
    field_simp
  -- Steps A and B
  have hAM : ∀ q ∈ P ×ˢ P,
      ‖bco TD X h q.1‖ * ‖bco TD X h q.2‖ / (4 + (q.1.2.im - q.2.2.im) ^ 2) ≤
      (d q.1 * d q.2 * W q.1 ^ 2 * κ q.1 q.2 + d q.1 * d q.2 * W q.2 ^ 2 * κ q.1 q.2) / 2 := by
    intro q _
    rw [hb, hb]
    have hk : (1 : ℝ) / (4 + (q.1.2.im - q.2.2.im) ^ 2) = κ q.1 q.2 := rfl
    rw [show d q.1 * W q.1 * (d q.2 * W q.2) / (4 + (q.1.2.im - q.2.2.im) ^ 2) =
      d q.1 * d q.2 * (W q.1 * W q.2) * κ q.1 q.2 by rw [← hk]; ring]
    have h1 : W q.1 * W q.2 ≤ (W q.1 ^ 2 + W q.2 ^ 2) / 2 := by
      nlinarith [sq_nonneg (W q.1 - W q.2)]
    have h2 : 0 ≤ d q.1 * d q.2 * κ q.1 q.2 := by
      have := hd0 q.1; have := hd0 q.2; have := hκ0 q.1 q.2; positivity
    nlinarith
  have hsym : ∑ q ∈ P ×ˢ P, d q.1 * d q.2 * W q.2 ^ 2 * κ q.1 q.2 =
      ∑ q ∈ P ×ˢ P, d q.1 * d q.2 * W q.1 ^ 2 * κ q.1 q.2 := by
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hκs]; ring
  calc ∑ q ∈ P ×ˢ P, ‖bco TD X h q.1‖ * ‖bco TD X h q.2‖ / (4 + (q.1.2.im - q.2.2.im) ^ 2)
      ≤ ∑ q ∈ P ×ˢ P, (d q.1 * d q.2 * W q.1 ^ 2 * κ q.1 q.2 +
          d q.1 * d q.2 * W q.2 ^ 2 * κ q.1 q.2) / 2 := Finset.sum_le_sum hAM
    _ = ∑ q ∈ P ×ˢ P, d q.1 * d q.2 * W q.1 ^ 2 * κ q.1 q.2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsym]; ring
    _ = ∑ p ∈ P, d p * W p ^ 2 * ∑ q ∈ P, d q * κ p q := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ ≤ ∑ p ∈ P, d p * W p ^ 2 * (7200 * Real.pi * LK X) :=
        Finset.sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_left (hinner p hp) (by have := hd0 p; positivity)
    _ = (∑ p ∈ P, d p * W p ^ 2) * (7200 * Real.pi * LK X) := by rw [Finset.sum_mul]
    _ ≤ (230400 * Real.pi * LK X * h) * (7200 * Real.pi * LK X) :=
        mul_le_mul_of_nonneg_right houter (by positivity)
    _ ≤ 2 * 10 ^ 9 * Real.pi ^ 2 * LK X ^ 2 * h := by
        have : (0 : ℝ) ≤ Real.pi ^ 2 * LK X ^ 2 * h := by positivity
        nlinarith



lemma continuous_Zx (hRH : RiemannHypothesis) (X h : ℝ) : Continuous fun x : ℝ => Zx TD X h x := by
  have e : (fun x : ℝ => Zx TD X h x) =
      fun x : ℝ => ∑ p ∈ Pset TD X, bco TD X h p * (x : ℂ) ^ p.2 := by
    ext x; exact Zx_eq TD X h x
  rw [e]
  refine continuous_finsetSum _ fun p hp => continuous_const.mul ?_
  have hre : 0 < p.2.re := by rw [re_of_mem_S TD hRH (mem_Pset TD hp).2.1]; norm_num
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have := Complex.continuousAt_ofReal_cpow x p.2 (Or.inl hre)
  exact this.comp (f := fun x : ℝ => (x, p.2)) (by fun_prop)

lemma exp_two_mul_le {X : ℝ} (hX : 1 ≤ X) (c : ℝ) (hc : 0 ≤ c) (hc2 : c ≤ 2) :
    Real.exp (c * (Real.log X - 1 / 2)) ≤ X ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hl : 0 ≤ Real.log X := Real.log_nonneg hX
  have h1 : c * (Real.log X - 1 / 2) ≤ Real.log (X ^ 2) := by
    rw [Real.log_pow]; push_cast; nlinarith
  calc Real.exp (c * (Real.log X - 1 / 2)) ≤ Real.exp (Real.log (X ^ 2)) := Real.exp_le_exp.mpr h1
    _ = X ^ 2 := Real.exp_log (by positivity)

lemma norm_cexp_half_sq (u : ℝ) : ‖cexp ((u : ℂ) / 2)‖ ^ 2 = Real.exp u := by
  rw [Complex.norm_exp]
  have : ((u : ℂ) / 2).re = u / 2 := by simp
  rw [this, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The constant of the zero-sum mean square. -/
def CZ : ℝ := 2 * (Real.exp 4 + 1) ^ 2 * (2 * 10 ^ 9 * Real.pi ^ 2) * 25

/-- **The zero sum in mean square.** -/
theorem integral_Z_le (hRH : RiemannHypothesis) {X h : ℝ} (hX : 4 ≤ X) (hh1 : 1 / X ≤ h)
    (hh2 : h ≤ 1 / 2) :
    ∫ x in X..(2 * X), ‖Zx TD X h x‖ ^ 2 ≤ CZ * h * X ^ 2 * Real.log X ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh1
  set P := Pset TD X with hP_def
  set G : ℝ → ℝ := fun u =>
    ‖∑ p ∈ P, bco TD X h p * cexp ((1 + ((p.2.im : ℝ) : ℂ) * I) * u)‖ ^ 2 with hG_def
  have hG : Continuous G := by simp only [hG_def]; fun_prop
  have hsubst := integral_subst_exp (f := fun x => ‖Zx TD X h x‖ ^ 2) hX0
    ((continuous_Zx TD hRH X h).norm.pow 2).continuousOn
  have hpt : ∀ u : ℝ, ‖Zx TD X h (Real.exp u)‖ ^ 2 * Real.exp u = G u := by
    intro u
    have h1 : Zx TD X h (Real.exp u) * cexp ((u : ℂ) / 2) =
        ∑ p ∈ P, bco TD X h p * cexp ((1 + ((p.2.im : ℝ) : ℂ) * I) * u) := by
      rw [Zx_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hre := re_of_mem_S TD hRH (mem_Pset TD hp).2.1
      have hρ : p.2 = (1 / 2 : ℂ) + ((p.2.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [hre]
      rw [cpow_exp_real, mul_assoc, ← Complex.exp_add]
      congr 2
      conv_lhs => rw [hρ]
      ring
    calc ‖Zx TD X h (Real.exp u)‖ ^ 2 * Real.exp u
        = ‖Zx TD X h (Real.exp u)‖ ^ 2 * ‖cexp ((u : ℂ) / 2)‖ ^ 2 := by
          rw [norm_cexp_half_sq]
      _ = ‖Zx TD X h (Real.exp u) * cexp ((u : ℂ) / 2)‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ = G u := by rw [h1]
  have hwin := integral_window_le hG (fun u => by positivity) hX0
  have hsel := selberg_discrete P (fun p => p.2.im) (bco TD X h) (Real.log X - 1 / 2)
  have hpair := pair_sum_le TD hRH hX hh1 hh2
  have hexp := exp_two_mul_le (X := X) (by linarith) 2 (by norm_num) le_rfl
  have hLK := LK_le hX
  have hL1 := one_le_LK X
  have hLK2 : LK X ^ 2 ≤ 25 * Real.log X ^ 2 := by nlinarith
  calc ∫ x in X..(2 * X), ‖Zx TD X h x‖ ^ 2
      = ∫ u in (Real.log X)..(Real.log (2 * X)), G u := by
        rw [hsubst]
        exact intervalIntegral.integral_congr fun u _ => hpt u
    _ ≤ ∫ u in (Real.log X - 1 / 2 + 1 / 2)..(Real.log X - 1 / 2 + 3 / 2), G u := hwin
    _ ≤ 2 * (Real.exp 4 + 1) ^ 2 * Real.exp (2 * (Real.log X - 1 / 2)) *
          ∑ q ∈ P ×ˢ P, ‖bco TD X h q.1‖ * ‖bco TD X h q.2‖ /
            (4 + (q.1.2.im - q.2.2.im) ^ 2) := hsel
    _ ≤ 2 * (Real.exp 4 + 1) ^ 2 * X ^ 2 * (2 * 10 ^ 9 * Real.pi ^ 2 * LK X ^ 2 * h) := by
        gcongr
    _ ≤ 2 * (Real.exp 4 + 1) ^ 2 * X ^ 2 *
          (2 * 10 ^ 9 * Real.pi ^ 2 * (25 * Real.log X ^ 2) * h) := by gcongr
    _ = CZ * h * X ^ 2 * Real.log X ^ 2 := by unfold CZ; ring

/-! ### The line `Re s = 1/4` in mean square -/

/-- `G(1/4 + iy) w(1/4 + iy)`. -/
def psiL (X h y : ℝ) : ℂ :=
  Gz (((1 / 4 : ℝ) : ℂ) + y * I) * wK (1 / X) h (((1 / 4 : ℝ) : ℂ) + y * I)

lemma continuous_psiL (hRH : RiemannHypothesis) {X h : ℝ} (hh : 0 ≤ h) :
    Continuous (psiL X h) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  set s : ℂ := ((1 / 4 : ℝ) : ℂ) + y * I
  have hsre : s.re = 1 / 4 := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h1; have := congr_arg Complex.re h1; rw [hsre] at this; simp at this
  have hz : zetaR s ≠ 0 := by
    intro h0
    have := re_eq_half_of_zetaR_eq_zero hRH (by rw [hsre]; norm_num) h0
    rw [hsre] at this; norm_num at this
  have hc : ContinuousAt (fun s => Gz s * wK (1 / X) h s) s :=
    (continuousAt_Gz hs1 hz).mul
      (differentiableAt_wK (1 / X) h hh (by rw [hsre]; norm_num)).continuousAt
  exact hc.comp (f := fun t : ℝ => ((1 / 4 : ℝ) : ℂ) + t * I) (by fun_prop)

lemma Ex_eq (X h x : ℝ) :
    Ex TD X h x = (1 / (2 * Real.pi) : ℂ) * ∫ y in (ht TD (-(KX X : ℤ)))..(ht TD (KX X : ℤ)),
      psiL X h y * (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + y * I) := by
  unfold Ex
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [Fint, Phi, psiL]
  ring

lemma continuous_Ex (hRH : RiemannHypothesis) {X h : ℝ} (hh : 0 ≤ h) :
    Continuous fun x : ℝ => Ex TD X h x := by
  have e : (fun x : ℝ => Ex TD X h x) = fun x : ℝ => (1 / (2 * Real.pi) : ℂ) *
      ∫ y in (ht TD (-(KX X : ℤ)))..(ht TD (KX X : ℤ)),
        psiL X h y * (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + y * I) := by
    ext x; exact Ex_eq TD X h x
  rw [e]
  refine continuous_const.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  have hpsi := continuous_psiL (X := X) hRH hh
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have hre : 0 < (((1 / 4 : ℝ) : ℂ) + q.2 * I).re := by simp
  have h1 := Complex.continuousAt_ofReal_cpow q.1 (((1 / 4 : ℝ) : ℂ) + q.2 * I) (Or.inl hre)
  have h2 : ContinuousAt (fun q : ℝ × ℝ => (q.1, ((1 / 4 : ℝ) : ℂ) + q.2 * I)) q := by fun_prop
  exact (hpsi.continuousAt.comp (f := fun q : ℝ × ℝ => q.2) (by fun_prop)).mul
    (ContinuousAt.comp (f := fun q : ℝ × ℝ => (q.1, ((1 / 4 : ℝ) : ℂ) + q.2 * I)) (x := q) h1 h2)

/-- The constant of the mean square on `Re s = 1/4`. -/
def CE : ℝ := 1600 * (Real.exp 3 + 1) ^ 2 * (10 ^ 7 + 802) ^ 2

/-- **The line `Re s = 1/4` in mean square.** -/
theorem integral_E_le (hRH : RiemannHypothesis) {X h : ℝ} (hX : 4 ≤ X) (hh1 : 1 / X ≤ h)
    (hh2 : h ≤ 1 / 2) :
    ∫ x in X..(2 * X), ‖Ex TD X h x‖ ^ 2 ≤ CE * h * X ^ 2 * Real.log X ^ 2 := by
  set K := KX X with hK_def
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh1
  have hpi := Real.pi_pos
  have hδ0 : 0 < 1 / X := by positivity
  have hδ : 1 / X ≤ 1 / 4 := by rw [div_le_div_iff₀ hX0 (by norm_num)]; linarith
  set a := ht TD (-(K : ℤ)) with ha_def
  set b := ht TD (K : ℤ) with hb_def
  have ha : -(K : ℝ) - 1 / 2 ≤ a := by have := ht_ge TD (-(K : ℤ)); push_cast at this; linarith
  have hb : b ≤ (K : ℝ) - 3 / 8 := by have := ht_le TD (K : ℤ); push_cast at this; linarith
  have hab : a ≤ b := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast one_le_KX X
    have ha' : a ≤ -(K : ℝ) - 3 / 8 := by
      have := ht_le TD (-(K : ℤ)); push_cast at this; linarith
    have hb' : (K : ℝ) - 1 / 2 ≤ b := by
      have := ht_ge TD (K : ℤ); push_cast at this; linarith
    linarith
  have hpsi := continuous_psiL (X := X) hRH hh0.le
  set Eu : ℝ → ℂ := fun u => ∫ y in a..b, psiL X h y * cexp ((3 / 4 + y * I) * u) with hEu
  have hEuc : Continuous Eu := by
    have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := (volume : Measure ℝ))
      (f := fun (u : ℝ) (y : ℝ) => psiL X h y * cexp ((3 / 4 + y * I) * (u : ℂ)))
      (by
        refine Continuous.mul (hpsi.comp continuous_snd) ?_
        fun_prop) a b
    simpa only [hEu] using this
  set G : ℝ → ℝ := fun u => (1 / (2 * Real.pi)) ^ 2 * ‖Eu u‖ ^ 2 with hG_def
  have hG : Continuous G := by simp only [hG_def]; fun_prop
  have hsubst := integral_subst_exp (f := fun x => ‖Ex TD X h x‖ ^ 2) hX0
    ((continuous_Ex TD hRH hh0.le).norm.pow 2).continuousOn
  have hpt : ∀ u : ℝ, ‖Ex TD X h (Real.exp u)‖ ^ 2 * Real.exp u = G u := by
    intro u
    have h1 : Ex TD X h (Real.exp u) * cexp ((u : ℂ) / 2) =
        (1 / (2 * Real.pi) : ℂ) * Eu u := by
      rw [Ex_eq, mul_assoc, ← intervalIntegral.integral_mul_const]
      congr 1
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [cpow_exp_real, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have h2 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpi]
    calc ‖Ex TD X h (Real.exp u)‖ ^ 2 * Real.exp u
        = ‖Ex TD X h (Real.exp u)‖ ^ 2 * ‖cexp ((u : ℂ) / 2)‖ ^ 2 := by
          rw [norm_cexp_half_sq]
      _ = ‖Ex TD X h (Real.exp u) * cexp ((u : ℂ) / 2)‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ = G u := by rw [h1, norm_mul, mul_pow, h2]
  have hwin := integral_window_le hG (fun u => by positivity) hX0
  have hsel := selberg_continuous hpsi hab (Real.log X - 1 / 2)
  have hexp := exp_two_mul_le (X := X) (by linarith) (3 / 2) (by norm_num) (by norm_num)
  have hLK := LK_le hX
  have hL1 := one_le_LK X
  have hLK2 : LK X ^ 2 ≤ 25 * Real.log X ^ 2 := by nlinarith
  -- the bound on `∫ ‖ψL‖²`
  set Cq : ℝ := 10 ^ 7 + 802
  have hpsiL : ∀ y ∈ Icc a b, ‖psiL X h y‖ ^ 2 ≤
      (Cq * LK X) ^ 2 * (128 * h ^ 2 * (1 + (h * y) ^ 2)⁻¹) := by
    intro y hy
    unfold psiL
    rw [norm_mul, mul_pow]
    set s : ℂ := ((1 / 4 : ℝ) : ℂ) + y * I
    have hsre : s.re = 1 / 4 := by simp [s]
    have hsim : s.im = y := by simp [s]
    have hs0 : s ≠ 0 := by intro h0; rw [h0] at hsre; simp at hsre
    have hw := norm_wK_sq_le hδ0 hδ hh0.le hh2 (s := s) (by rw [hsre]; norm_num)
      (by rw [hsre]; norm_num) hs0
    rw [hsim] at hw
    have hGq := norm_Gz_quarter hRH y
    have hk : |((⌊y + 1 / 2⌋ : ℤ) : ℝ)| ≤ K + 1 := by
      have h1 : ((⌊y + 1 / 2⌋ : ℤ) : ℝ) ≤ y + 1 / 2 := Int.floor_le _
      have h2 : y + 1 / 2 < ((⌊y + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have hell := ell_tc_le (K := K) hk
    have hG' : ‖Gz s‖ ≤ Cq * LK X := by
      have : ell (tc ⌊y + 1 / 2⌋) ≤ LK X := hell
      simp only [Cq]
      nlinarith
    have hG2 : ‖Gz s‖ ^ 2 ≤ (Cq * LK X) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hG' 2
    exact mul_le_mul hG2 hw (by positivity) (by positivity)
  have hint_psi : ∫ y in a..b, ‖psiL X h y‖ ^ 2 ≤
      (Cq * LK X) ^ 2 * (128 * h ^ 2 * (Real.pi / h)) := by
    have hg : Integrable fun y : ℝ => (Cq * LK X) ^ 2 * (128 * h ^ 2 * (1 + (h * y) ^ 2)⁻¹) :=
      ((integrable_inv_one_add_sq_mul hh0).const_mul _).const_mul _
    have hgc : Continuous fun y : ℝ => (Cq * LK X) ^ 2 * (128 * h ^ 2 * (1 + (h * y) ^ 2)⁻¹) :=
      continuous_const.mul (continuous_const.mul
        (Continuous.inv₀ (by fun_prop) fun t => by positivity))
    calc ∫ y in a..b, ‖psiL X h y‖ ^ 2
        ≤ ∫ y in a..b, (Cq * LK X) ^ 2 * (128 * h ^ 2 * (1 + (h * y) ^ 2)⁻¹) :=
          intervalIntegral.integral_mono_on hab ((hpsi.norm.pow 2).intervalIntegrable _ _)
            (hgc.intervalIntegrable _ _) hpsiL
      _ ≤ ∫ y, (Cq * LK X) ^ 2 * (128 * h ^ 2 * (1 + (h * y) ^ 2)⁻¹) := by
          rw [intervalIntegral.integral_of_le hab]
          exact setIntegral_le_integral hg (Filter.Eventually.of_forall fun y => by positivity)
      _ = (Cq * LK X) ^ 2 * (128 * h ^ 2 * (Real.pi / h)) := by
          rw [integral_const_mul, integral_const_mul, integral_inv_one_add_sq_mul hh0]
  calc ∫ x in X..(2 * X), ‖Ex TD X h x‖ ^ 2
      = ∫ u in (Real.log X)..(Real.log (2 * X)), G u := by
        rw [hsubst]
        exact intervalIntegral.integral_congr fun u _ => hpt u
    _ ≤ ∫ u in (Real.log X - 1 / 2 + 1 / 2)..(Real.log X - 1 / 2 + 3 / 2), G u := hwin
    _ = (1 / (2 * Real.pi)) ^ 2 *
          ∫ u in (Real.log X - 1 / 2 + 1 / 2)..(Real.log X - 1 / 2 + 3 / 2), ‖Eu u‖ ^ 2 := by
        simp only [hG_def]; rw [intervalIntegral.integral_const_mul]
    _ ≤ (1 / (2 * Real.pi)) ^ 2 * (2 * (Real.exp 3 + 1) ^ 2 *
          Real.exp (3 / 2 * (Real.log X - 1 / 2)) * Real.pi * ∫ y in a..b, ‖psiL X h y‖ ^ 2) := by
        gcongr
    _ ≤ (1 / (2 * Real.pi)) ^ 2 * (2 * (Real.exp 3 + 1) ^ 2 * X ^ 2 * Real.pi *
          ((Cq * LK X) ^ 2 * (128 * h ^ 2 * (Real.pi / h)))) := by
        gcongr
        exact intervalIntegral.integral_nonneg hab fun y _ => by positivity
    _ ≤ (1 / (2 * Real.pi)) ^ 2 * (2 * (Real.exp 3 + 1) ^ 2 * X ^ 2 * Real.pi *
          ((Cq ^ 2 * (25 * Real.log X ^ 2)) * (128 * h ^ 2 * (Real.pi / h)))) := by
        rw [mul_pow]
        gcongr
    _ = CE * h * X ^ 2 * Real.log X ^ 2 := by
        unfold CE
        simp only [Cq]
        field_simp
        ring

end

end Cramer1936.LayerB
