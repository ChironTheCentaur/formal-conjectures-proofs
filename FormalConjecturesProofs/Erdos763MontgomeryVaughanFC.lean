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
public import FormalConjecturesProofs.Erdos829CubeSumsFC

set_option autoImplicit false

@[expose] public section

open Filter Asymptotics AdditiveCombinatorics

namespace Erdos763

section Helpers

open Complex Real Finset MeasureTheory intervalIntegral
open scoped Topology

/-! ### Part 1: Elementary complex and real inequalities -/

private lemma exp_I_mul_re (θ : ℝ) : (exp (I * (θ : ℂ))).re = Real.cos θ := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private lemma exp_I_mul_im (θ : ℝ) : (exp (I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

private lemma complex_mul_not_nonpos_real {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    ¬ ((u * v).im = 0 ∧ (u * v).re ≤ 0) := by
  rintro ⟨him, hre⟩
  have h1 : ((u * v) * starRingEnd ℂ v).re = (u * v).re * v.re := by
    simp [Complex.mul_re, him]
  have h2 : ((u * v) * starRingEnd ℂ v).re = u.re * (v.re ^ 2 + v.im ^ 2) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hv2 : 0 < v.re ^ 2 + v.im ^ 2 := by nlinarith
  have hpos : 0 < u.re * (v.re ^ 2 + v.im ^ 2) := mul_pos hu hv2
  have hle : (u * v).re * v.re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hre (le_of_lt hv)
  linarith

private lemma complex_re_ne_zero_of_sq_not_nonpos {z : ℂ}
    (h : ¬ ((z ^ 2).im = 0 ∧ (z ^ 2).re ≤ 0)) : z.re ≠ 0 := by
  intro hre
  apply h
  constructor
  · simp [sq, Complex.mul_im, hre]
  · simp [sq, Complex.mul_re, hre]
    nlinarith

private lemma complex_norm_sub_sq_le_norm_sq_sub {U V : ℂ} (hU : U ≠ 0)
    (hre : 0 < (V / U).re) : ‖U - V‖ ^ 2 ≤ ‖U ^ 2 - V ^ 2‖ := by
  have hU_sq : 0 < Complex.normSq U := Complex.normSq_pos.mpr hU
  have hdot : 0 < V.re * U.re + V.im * U.im := by
    have hdiv : (V / U).re = (V.re * U.re + V.im * U.im) / Complex.normSq U := by
      rw [Complex.div_re]
      ring
    rw [hdiv] at hre
    exact (div_pos_iff_of_pos_right hU_sq).mp hre
  have hle_sq : ‖U - V‖ ^ 2 ≤ ‖U + V‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    nlinarith
  have hle : ‖U - V‖ ≤ ‖U + V‖ := by
    nlinarith [norm_nonneg (U - V), norm_nonneg (U + V)]
  calc
    ‖U - V‖ ^ 2 = ‖U - V‖ * ‖U - V‖ := sq _
    _ ≤ ‖U - V‖ * ‖U + V‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = ‖(U - V) * (U + V)‖ := (norm_mul _ _).symm
    _ = ‖U ^ 2 - V ^ 2‖ := by ring_nf

private lemma one_sub_mul_exp_ne_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (θ : ℝ) :
    (1 : ℂ) - (t : ℂ) * exp (I * θ) ≠ 0 := by
  intro h
  have hnorm : ‖(t : ℂ) * exp (I * θ)‖ = 1 := by
    have h1 : (t : ℂ) * exp (I * θ) = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
    Complex.norm_exp_I_mul_ofReal, mul_one] at hnorm
  linarith

private lemma complex_re_div_one_sub_exp_pos {t r θ : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < (((t : ℂ) * exp (I * θ) / (1 - (t : ℂ) * exp (I * θ))) /
         ((r : ℂ) * exp (I * θ) / (1 - (r : ℂ) * exp (I * θ)))).re := by
  have hexp : exp (I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
  have h1t : (1 : ℂ) - (t : ℂ) * exp (I * θ) ≠ 0 := one_sub_mul_exp_ne_zero (le_of_lt ht0) ht1 θ
  have h1r : (1 : ℂ) - (r : ℂ) * exp (I * θ) ≠ 0 := one_sub_mul_exp_ne_zero (le_of_lt hr0) hr1 θ
  have hEq :
      ((t : ℂ) * exp (I * θ) / (1 - (t : ℂ) * exp (I * θ))) /
      ((r : ℂ) * exp (I * θ) / (1 - (r : ℂ) * exp (I * θ))) =
      ((t / r : ℝ) : ℂ) * ((1 - (r : ℂ) * exp (I * θ)) / (1 - (t : ℂ) * exp (I * θ))) := by
    push_cast
    field_simp [hexp, hrC, h1t, h1r]
  rw [hEq, Complex.re_ofReal_mul]
  apply mul_pos (div_pos ht0 hr0)
  rw [Complex.div_re]
  have hden : 0 < Complex.normSq (1 - (t : ℂ) * exp (I * θ)) := Complex.normSq_pos.mpr h1t
  have hnum : 0 < (1 - (r : ℂ) * exp (I * θ)).re * (1 - (t : ℂ) * exp (I * θ)).re +
      (1 - (r : ℂ) * exp (I * θ)).im * (1 - (t : ℂ) * exp (I * θ)).im := by
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, exp_I_mul_re, exp_I_mul_im]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcle : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hident :
        (1 - r * Real.cos θ) * (1 - t * Real.cos θ) + (0 - r * Real.sin θ) * (0 - t * Real.sin θ) =
        (1 - r) * (1 - t) + (r + t) * (1 - Real.cos θ) := by
      calc
        (1 - r * Real.cos θ) * (1 - t * Real.cos θ) + (0 - r * Real.sin θ) * (0 - t * Real.sin θ)
            = 1 - (r + t) * Real.cos θ + r * t * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = 1 - (r + t) * Real.cos θ + r * t * 1 := by rw [hcs]
        _ = (1 - r) * (1 - t) + (r + t) * (1 - Real.cos θ) := by ring
    rw [hident]
    nlinarith
  have hsum :
      (1 - (r : ℂ) * exp (I * θ)).re * (1 - (t : ℂ) * exp (I * θ)).re /
        Complex.normSq (1 - (t : ℂ) * exp (I * θ)) +
      (1 - (r : ℂ) * exp (I * θ)).im * (1 - (t : ℂ) * exp (I * θ)).im /
        Complex.normSq (1 - (t : ℂ) * exp (I * θ)) =
      ((1 - (r : ℂ) * exp (I * θ)).re * (1 - (t : ℂ) * exp (I * θ)).re +
        (1 - (r : ℂ) * exp (I * θ)).im * (1 - (t : ℂ) * exp (I * θ)).im) /
        Complex.normSq (1 - (t : ℂ) * exp (I * θ)) := by ring
  rw [hsum]
  exact div_pos hnum hden

private lemma complex_re_div_of_near_one {a b : ℂ}
    (ha : ‖a - 1‖ ≤ 1 / 4) (hb : ‖b - 1‖ ≤ 1 / 4) : 0 < (a / b).re := by
  have hb_ne : b ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hb
    linarith
  have hb_sq : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb_ne
  rw [Complex.div_re]
  have hsum :
      a.re * b.re / Complex.normSq b + a.im * b.im / Complex.normSq b =
      (a.re * b.re + a.im * b.im) / Complex.normSq b := by ring
  rw [hsum]
  apply div_pos _ hb_sq
  set da := a - 1
  set db := b - 1
  have ha_eq : a = 1 + da := by simp [da]
  have hb_eq : b = 1 + db := by simp [db]
  have h1 : |da.re| ≤ 1 / 4 := (Complex.abs_re_le_norm da).trans ha
  have h2 : |db.re| ≤ 1 / 4 := (Complex.abs_re_le_norm db).trans hb
  have h3 : |(da * starRingEnd ℂ db).re| ≤ 1 / 16 := by
    calc
      |(da * starRingEnd ℂ db).re| ≤ ‖da * starRingEnd ℂ db‖ := Complex.abs_re_le_norm _
      _ = ‖da‖ * ‖starRingEnd ℂ db‖ := norm_mul _ _
      _ = ‖da‖ * ‖db‖ := by rw [Complex.norm_conj]
      _ ≤ (1 / 4) * (1 / 4) := mul_le_mul ha hb (norm_nonneg _) (by norm_num)
      _ = 1 / 16 := by norm_num
  have hda : -(1 / 4 : ℝ) ≤ da.re := (abs_le.mp h1).1
  have hdb : -(1 / 4 : ℝ) ≤ db.re := (abs_le.mp h2).1
  have hdab : -(1 / 16 : ℝ) ≤ da.re * db.re + da.im * db.im := by
    have := (abs_le.mp h3).1
    simpa [Complex.mul_re] using this
  rw [ha_eq, hb_eq]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
  linarith

private lemma norm_one_sub_mul_exp_sq (t θ : ℝ) :
    ‖(1 : ℂ) - (t : ℂ) * exp (I * θ)‖ ^ 2 =
      (1 - t) ^ 2 + 4 * t * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, exp_I_mul_re, exp_I_mul_im]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hcs2 := Real.cos_sq_add_sin_sq (θ / 2)
    have : 2 * (θ / 2) = θ := by ring
    rw [this] at h2
    linarith
  calc
    (1 - t * Real.cos θ) * (1 - t * Real.cos θ) + (0 - t * Real.sin θ) * (0 - t * Real.sin θ)
        = 1 - 2 * t * Real.cos θ + t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = 1 - 2 * t * Real.cos θ + t ^ 2 * 1 := by rw [hcs]
    _ = (1 - t) ^ 2 + 2 * t * (1 - Real.cos θ) := by ring
    _ = (1 - t) ^ 2 + 4 * t * Real.sin (θ / 2) ^ 2 := by rw [hcos]; ring

private lemma norm_one_sub_le_two_mul_sq {r t : ℝ} (θ : ℝ)
    (hr : 3 / 4 ≤ r) (ht1 : t ≤ r) (ht0 : r ^ 2 ≤ t) :
    ‖(1 : ℂ) - (t : ℂ) * exp (I * θ)‖ ^ 2 ≤ 2 * ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * exp (I * θ)‖ ^ 2 := by
  rw [norm_one_sub_mul_exp_sq, norm_one_sub_mul_exp_sq]
  have h1 : 1 - t ≤ 1 - r ^ 2 := by linarith
  have h2 : 0 ≤ 1 - t := by nlinarith
  have hsq : (1 - t) ^ 2 ≤ (1 - r ^ 2) ^ 2 := by nlinarith
  have ht2 : t ≤ 2 * r ^ 2 := by nlinarith
  nlinarith [sq_nonneg (Real.sin (θ / 2))]

private lemma quarter_norm_sq_le_norm_one_sub {r t : ℝ} (θ : ℝ)
    (hr1 : r < 1) (ht0 : r ^ 2 ≤ t) (ht1 : t ≤ r) :
    ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * exp (I * θ)‖ ^ 2 / 4 ≤ ‖(1 : ℂ) - (t : ℂ) * exp (I * θ)‖ ^ 2 := by
  rw [norm_one_sub_mul_exp_sq, norm_one_sub_mul_exp_sq]
  have h1 : 1 - r ^ 2 ≤ 2 * (1 - t) := by nlinarith
  have h2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hsq : (1 - r ^ 2) ^ 2 ≤ 4 * (1 - t) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (Real.sin (θ / 2))]

private lemma norm_one_sub_prod_ge {r θ : ℝ} (hr : 3 / 4 ≤ r) (hr1 : r < 1)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    ((1 - r) ^ 2 + θ ^ 2) / 5 ≤
      ‖(1 : ℂ) - (r : ℂ) * exp (I * θ)‖ * ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * exp (I * θ)‖ := by
  have hsin : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h := Real.mul_le_sin (by linarith) (by linarith : θ / 2 ≤ Real.pi / 2)
    have hEq : 2 / Real.pi * (θ / 2) = θ / Real.pi := by ring
    linarith
  have hsin_sq : θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have hnonneg : 0 ≤ θ / Real.pi := div_nonneg hθ0 (le_of_lt Real.pi_pos)
    have hsq := mul_self_le_mul_self hnonneg hsin
    simpa [sq, div_mul_div_comm] using hsq
  have hpi2 : Real.pi ^ 2 < 10 := by
    have hpi := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have h1 : ((1 - r) ^ 2 + θ ^ 2) / 5 ≤ ‖(1 : ℂ) - (r : ℂ) * exp (I * θ)‖ ^ 2 := by
    rw [norm_one_sub_mul_exp_sq]
    have hθ_bound : θ ^ 2 / 5 ≤ 4 * r * Real.sin (θ / 2) ^ 2 := by
      have h10 : θ ^ 2 / 10 ≤ θ ^ 2 / Real.pi ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg θ) (sq_pos_of_pos Real.pi_pos) (le_of_lt hpi2)
      nlinarith
    nlinarith
  have h2 : ((1 - r) ^ 2 + θ ^ 2) / 5 ≤ ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * exp (I * θ)‖ ^ 2 := by
    rw [norm_one_sub_mul_exp_sq]
    have h1r : (1 - r) ^ 2 ≤ (1 - r ^ 2) ^ 2 := by nlinarith
    have hθ_bound : θ ^ 2 / 5 ≤ 4 * r ^ 2 * Real.sin (θ / 2) ^ 2 := by
      have h10 : θ ^ 2 / 10 ≤ θ ^ 2 / Real.pi ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg θ) (sq_pos_of_pos Real.pi_pos) (le_of_lt hpi2)
      nlinarith
    nlinarith
  have hA_nn : 0 ≤ ((1 - r) ^ 2 + θ ^ 2) / 5 := by positivity
  have hB_nn : 0 ≤ ‖(1 : ℂ) - (r : ℂ) * exp (I * θ)‖ * ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * exp (I * θ)‖ :=
    by positivity
  have hsq : (((1 - r) ^ 2 + θ ^ 2) / 5) ^ 2 ≤
      (‖(1 : ℂ) - (r : ℂ) * exp (I * θ)‖ * ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * exp (I * θ)‖) ^ 2 := by
    rw [sq, mul_pow]
    exact mul_le_mul h1 h2 hA_nn (by positivity)
  nlinarith

private lemma norm_one_sub_sq_le_quad {r : ℝ} (θ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * exp (I * θ)‖ ^ 2 ≤ 4 * (1 - r) ^ 2 + θ ^ 2 := by
  rw [norm_one_sub_mul_exp_sq]
  have h1a : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
  have h1b : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h1 : (1 - r ^ 2) ^ 2 ≤ 4 * (1 - r) ^ 2 := by nlinarith
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h : |Real.sin (θ / 2)| ≤ |θ / 2| := by
      simpa using Real.abs_sin_sub_sin_le (θ / 2) 0
    exact sq_le_sq.mpr h
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (Real.sin (θ / 2)), sq_nonneg (θ / 2)]

/-! ### Part 2: Power series identities and Cauchy–Schwarz tail bounds -/

private lemma tendsto_tsum_nat_add_zero {u : ℕ → ℝ} (hu : Summable u) :
    Tendsto (fun M : ℕ ↦ ∑' k : ℕ, u (k + M)) atTop (𝓝 0) := by
  have heq : (fun M : ℕ ↦ ∑' k : ℕ, u (k + M)) =
      fun M ↦ (∑' n : ℕ, u n) - ∑ n ∈ range M, u n := by
    ext M
    have hsp := hu.sum_add_tsum_nat_add M
    linarith
  rw [heq]
  have hlim := tendsto_const_nhds (x := ∑' n : ℕ, u n) |>.sub hu.hasSum.tendsto_sum_nat
  simpa using hlim

private lemma summable_norm_nat_succ_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(((n + 1 : ℕ) : ℂ) * z ^ n)‖) ∧
    ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * z ^ n = (1 - z)⁻¹ ^ 2 := by
  have hg : Summable (fun n : ℕ ↦ ‖z ^ n‖) := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hg hg
  have hsum_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm hg hg
  have hanti : ∀ n : ℕ, ∑ p ∈ antidiagonal n, z ^ p.1 * z ^ p.2 = ((n + 1 : ℕ) : ℂ) * z ^ n := by
    intro n
    have h1 : ∀ p ∈ antidiagonal n, z ^ p.1 * z ^ p.2 = z ^ n := by
      intro p hp
      rw [← pow_add, mem_antidiagonal.mp hp]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  simp_rw [hanti] at hprod hsum_norm
  refine ⟨hsum_norm, ?_⟩
  rw [← hprod, tsum_geometric_of_norm_lt_one hz, sq]

private lemma tsum_nat_mul_pow_complex {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(n : ℂ) * z ^ n‖) ∧
    ∑' n : ℕ, (n : ℂ) * z ^ n = z / (1 - z) ^ 2 := by
  have ⟨hs1, hval1⟩ := summable_norm_nat_succ_mul_pow hz
  have hgn : Summable (fun n : ℕ ↦ ‖z ^ n‖) := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
  have hs0 : Summable (fun n : ℕ ↦ ‖(n : ℂ) * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs1
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (norm_nonneg _)
  refine ⟨hs0, ?_⟩
  have hdiff : ∀ n : ℕ, (n : ℂ) * z ^ n = ((n + 1 : ℕ) : ℂ) * z ^ n - z ^ n := by
    intro n; push_cast; ring
  simp_rw [hdiff]
  rw [Summable.tsum_sub hs1.of_norm hgn.of_norm, hval1, tsum_geometric_of_norm_lt_one hz]
  have h1z : (1 : ℂ) - z ≠ 0 := by
    intro h
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    rw [hz1, norm_one] at hz
    exact lt_irrefl 1 hz
  field_simp [h1z]
  ring

private lemma summable_real_nat_succ_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ n) ∧
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n = 1 / (1 - x) ^ 2 := by
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hx0] using hx1
  have ⟨hs, hval⟩ := summable_norm_nat_succ_mul_pow hxC
  have hsR : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ n) := by
    have heq : (fun n : ℕ ↦ ‖(((n + 1 : ℕ) : ℂ) * (x : ℂ) ^ n)‖) =
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ n) := by
      ext n
      rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hx0]
    rwa [heq] at hs
  refine ⟨hsR, ?_⟩
  have hcast : (((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n : ℝ) : ℂ)) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (x : ℂ) ^ n := by
    rw [Complex.ofReal_tsum]
    congr 1; ext n; push_cast; ring
  have hval' : ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n : ℝ) : ℂ) = ((1 / (1 - x) ^ 2 : ℝ) : ℂ) := by
    rw [hcast, hval]
    have h1x : (1 : ℂ) - (x : ℂ) ≠ 0 := by
      intro h
      have : x = 1 := Complex.ofReal_injective (sub_eq_zero.mp h).symm
      linarith
    push_cast
    field_simp [h1x]
  exact Complex.ofReal_injective hval'

private lemma nat_sq_le_two_mul_sum_succ (n : ℕ) :
    (n : ℝ) ^ 2 ≤ 2 * ∑ k ∈ range (n + 1), ((k + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    nlinarith

private lemma summable_real_nat_sq_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * x ^ n) ∧
    ∑' n : ℕ, (n : ℝ) ^ 2 * x ^ n ≤ 2 / (1 - x) ^ 3 := by
  have ⟨hs1, hval1⟩ := summable_real_nat_succ_mul_pow hx0 hx1
  have hg : Summable (fun n : ℕ ↦ ‖x ^ n‖) := by
    have heq : (fun n : ℕ ↦ ‖x ^ n‖) = fun n ↦ x ^ n := by
      ext n; exact Real.norm_of_nonneg (pow_nonneg hx0 n)
    rw [heq]; exact summable_geometric_of_lt_one hx0 hx1
  have hf : Summable (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℝ) * x ^ n‖) := by
    have heq : (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℝ) * x ^ n‖) = fun n ↦ ((n + 1 : ℕ) : ℝ) * x ^ n := by
      ext n; exact Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 n))
    rw [heq]; exact hs1
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  have hsum_anti := (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm
  have hle_tri : ∀ n : ℕ,
      (n : ℝ) ^ 2 * x ^ n ≤
        2 * ∑ p ∈ antidiagonal n, (((p.1 + 1 : ℕ) : ℝ) * x ^ p.1) * x ^ p.2 := by
    intro n
    have hfact : ∑ p ∈ antidiagonal n, (((p.1 + 1 : ℕ) : ℝ) * x ^ p.1) * x ^ p.2 =
        (∑ p ∈ antidiagonal n, ((p.1 + 1 : ℕ) : ℝ)) * x ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [mul_assoc, ← pow_add, mem_antidiagonal.mp hp]
    rw [hfact, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 n)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ ↦ ((a + 1 : ℕ) : ℝ))]
    exact nat_sq_le_two_mul_sum_succ n
  have hs2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * x ^ n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx0 n))
      hle_tri (hsum_anti.mul_left 2)
  have h1x : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx1)
  refine ⟨hs2, ?_⟩
  calc
    ∑' n : ℕ, (n : ℝ) ^ 2 * x ^ n
        ≤ ∑' n : ℕ, 2 * ∑ p ∈ antidiagonal n, (((p.1 + 1 : ℕ) : ℝ) * x ^ p.1) * x ^ p.2 :=
          Summable.tsum_le_tsum hle_tri hs2 (hsum_anti.mul_left 2)
    _ = 2 * ∑' n : ℕ, ∑ p ∈ antidiagonal n, (((p.1 + 1 : ℕ) : ℝ) * x ^ p.1) * x ^ p.2 :=
          tsum_mul_left
    _ = 2 * ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n) * ∑' n : ℕ, x ^ n) := by rw [← hprod]
    _ = 2 * ((1 / (1 - x) ^ 2) * (1 - x)⁻¹) := by
          rw [hval1, tsum_geometric_of_lt_one hx0 hx1]
    _ = 2 / (1 - x) ^ 3 := by field_simp [h1x]

private lemma tsum_le_of_sum_range_le_nonneg {f : ℕ → ℝ} (hf : Summable f) {C : ℝ}
    (h : ∀ N : ℕ, ∑ n ∈ range N, f n ≤ C) : ∑' n : ℕ, f n ≤ C :=
  le_of_tendsto hf.hasSum.tendsto_sum_nat (Eventually.of_forall h)

private lemma tsum_sqrt_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ ↦ √(n : ℝ) * x ^ n) ∧
    ∑' n : ℕ, √(n : ℝ) * x ^ n ≤ 1 / ((1 - x) * √(1 - x)) := by
  have ⟨hs1, hval1⟩ := summable_real_nat_succ_mul_pow hx0 hx1
  have hg := summable_geometric_of_lt_one hx0 hx1
  have hdom : ∀ n : ℕ, √(n : ℝ) * x ^ n ≤ ((n + 1 : ℕ) : ℝ) * x ^ n := by
    intro n
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 n)
    have hsq : √(n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]; push_cast; nlinarith
    nlinarith [Real.sqrt_nonneg (n : ℝ), (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ (n + 1 : ℕ))]
  have hs : Summable (fun n : ℕ ↦ √(n : ℝ) * x ^ n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hx0 n)) hdom hs1
  refine ⟨hs, tsum_le_of_sum_range_le_nonneg hs fun N ↦ ?_⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hcs : (∑ n ∈ range N, √(n : ℝ) * x ^ n) ^ 2 ≤
      (∑ n ∈ range N, (n : ℝ) * x ^ n) * (∑ n ∈ range N, x ^ n) := by
    have hrew : ∀ n : ℕ, √(n : ℝ) * x ^ n = (√(n : ℝ) * (√x) ^ n) * (√x) ^ n := by
      intro n
      rw [mul_assoc, ← mul_pow, Real.mul_self_sqrt hx0]
    simp_rw [hrew]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (range N)
      (fun n ↦ √(n : ℝ) * (√x) ^ n) (fun n ↦ (√x) ^ n)
    have hleft : ∑ n ∈ range N, (√(n : ℝ) * (√x) ^ n) ^ 2 = ∑ n ∈ range N, (n : ℝ) * x ^ n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← pow_mul, mul_comm n 2, pow_mul,
        Real.sq_sqrt hx0]
    have hright : ∑ n ∈ range N, ((√x) ^ n) ^ 2 = ∑ n ∈ range N, x ^ n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hx0]
    rwa [hleft, hright] at h
  have hA : ∑ n ∈ range N, (n : ℝ) * x ^ n ≤ 1 / (1 - x) ^ 2 := by
    calc
      ∑ n ∈ range N, (n : ℝ) * x ^ n ≤ ∑ n ∈ range N, ((n + 1 : ℕ) : ℝ) * x ^ n := by
        refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 n)
        exact_mod_cast Nat.le_succ n
      _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n :=
        hs1.sum_le_tsum (range N) (fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 n))
      _ = 1 / (1 - x) ^ 2 := hval1
  have hB : ∑ n ∈ range N, x ^ n ≤ 1 / (1 - x) := by
    calc
      ∑ n ∈ range N, x ^ n ≤ ∑' n : ℕ, x ^ n :=
        hg.sum_le_tsum (range N) (fun n _ ↦ pow_nonneg hx0 n)
      _ = 1 / (1 - x) := by rw [tsum_geometric_of_lt_one hx0 hx1, one_div]
  have hsq : (∑ n ∈ range N, √(n : ℝ) * x ^ n) ^ 2 ≤ (1 / ((1 - x) * √(1 - x))) ^ 2 := by
    calc
      (∑ n ∈ range N, √(n : ℝ) * x ^ n) ^ 2
          ≤ (1 / (1 - x) ^ 2) * (1 / (1 - x)) :=
            hcs.trans (mul_le_mul hA hB
              (Finset.sum_nonneg fun n _ ↦ pow_nonneg hx0 n) (by positivity))
      _ = (1 / ((1 - x) * √(1 - x))) ^ 2 := by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt h1x)]
            field_simp [ne_of_gt h1x]
  have hS_nonneg : 0 ≤ ∑ n ∈ range N, √(n : ℝ) * x ^ n :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hx0 n)
  have hR_nonneg : 0 ≤ 1 / ((1 - x) * √(1 - x)) := by positivity
  nlinarith

private lemma tsum_nat_mul_sqrt_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) * √(n : ℝ) * x ^ n) ∧
    ∑' n : ℕ, (n : ℝ) * √(n : ℝ) * x ^ n ≤ √2 / ((1 - x) ^ 2 * √(1 - x)) := by
  have ⟨hs1, hval1⟩ := summable_real_nat_succ_mul_pow hx0 hx1
  have ⟨hs2, hval2⟩ := summable_real_nat_sq_mul_pow hx0 hx1
  have hdom : ∀ n : ℕ, (n : ℝ) * √(n : ℝ) * x ^ n ≤ (n : ℝ) ^ 2 * x ^ n := by
    intro n
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 n)
    have hsq : √(n : ℝ) ≤ (n : ℝ) := by
      cases n with
      | zero => simp
      | succ k =>
        have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have : √((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]; nlinarith
        nlinarith [Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) * √(n : ℝ) * x ^ n) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg hx0 n))
      hdom hs2
  refine ⟨hs, tsum_le_of_sum_range_le_nonneg hs fun N ↦ ?_⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hcs : (∑ n ∈ range N, (n : ℝ) * √(n : ℝ) * x ^ n) ^ 2 ≤
      (∑ n ∈ range N, (n : ℝ) ^ 2 * x ^ n) * (∑ n ∈ range N, (n : ℝ) * x ^ n) := by
    have hrew : ∀ n : ℕ,
        (n : ℝ) * √(n : ℝ) * x ^ n = ((n : ℝ) * (√x) ^ n) * (√(n : ℝ) * (√x) ^ n) := by
      intro n
      have hsqx : (√x) ^ n * (√x) ^ n = x ^ n := by rw [← mul_pow, Real.mul_self_sqrt hx0]
      calc
        (n : ℝ) * √(n : ℝ) * x ^ n = (n : ℝ) * √(n : ℝ) * ((√x) ^ n * (√x) ^ n) := by rw [hsqx]
        _ = ((n : ℝ) * (√x) ^ n) * (√(n : ℝ) * (√x) ^ n) := by ring
    simp_rw [hrew]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (range N)
      (fun n ↦ (n : ℝ) * (√x) ^ n) (fun n ↦ √(n : ℝ) * (√x) ^ n)
    have hleft : ∑ n ∈ range N, ((n : ℝ) * (√x) ^ n) ^ 2 = ∑ n ∈ range N, (n : ℝ) ^ 2 * x ^ n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hx0]
    have hright : ∑ n ∈ range N, (√(n : ℝ) * (√x) ^ n) ^ 2 = ∑ n ∈ range N, (n : ℝ) * x ^ n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← pow_mul, mul_comm n 2, pow_mul,
        Real.sq_sqrt hx0]
    rwa [hleft, hright] at h
  have hA : ∑ n ∈ range N, (n : ℝ) ^ 2 * x ^ n ≤ 2 / (1 - x) ^ 3 :=
    (hs2.sum_le_tsum (range N) (fun n _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx0 n))).trans hval2
  have hB : ∑ n ∈ range N, (n : ℝ) * x ^ n ≤ 1 / (1 - x) ^ 2 := by
    calc
      ∑ n ∈ range N, (n : ℝ) * x ^ n ≤ ∑ n ∈ range N, ((n + 1 : ℕ) : ℝ) * x ^ n := by
        refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 n)
        exact_mod_cast Nat.le_succ n
      _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n :=
        hs1.sum_le_tsum (range N) (fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 n))
      _ = 1 / (1 - x) ^ 2 := hval1
  have hsq : (∑ n ∈ range N, (n : ℝ) * √(n : ℝ) * x ^ n) ^ 2 ≤
      (√2 / ((1 - x) ^ 2 * √(1 - x))) ^ 2 := by
    calc
      (∑ n ∈ range N, (n : ℝ) * √(n : ℝ) * x ^ n) ^ 2
          ≤ (2 / (1 - x) ^ 3) * (1 / (1 - x) ^ 2) :=
            hcs.trans (mul_le_mul hA hB
              (Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 n))
              (by positivity))
      _ = (√2 / ((1 - x) ^ 2 * √(1 - x))) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (le_of_lt h1x)]
            field_simp [ne_of_gt h1x]
  have hS_nonneg : 0 ≤ ∑ n ∈ range N, (n : ℝ) * √(n : ℝ) * x ^ n :=
    Finset.sum_nonneg fun n _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg hx0 n)
  have hR_nonneg : 0 ≤ √2 / ((1 - x) ^ 2 * √(1 - x)) := by positivity
  nlinarith

/-! ### Part 3: Elementary interval integrals, Parseval, and Fejér triangle kernel -/

private lemma intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert j t, f i x) = fun x ↦ f j x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hj
    rw [hfun]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    have hf_j : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j t)
    have hf_t : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hf_sum : IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b :=
      intervalIntegrable_finset_sum t f hf_t
    have hfun : (fun x ↦ ∑ i ∈ insert j t, f i x) = fun x ↦ f j x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hj
    rw [hfun, intervalIntegral.integral_add hf_j hf_sum, ih hf_t]

private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  set A := ∫ x in a..b, f x ^ 2
  set B := ∫ x in a..b, f x * g x
  set C := ∫ x in a..b, g x ^ 2
  have hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have h0 : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * f x + g x) ^ 2) =
        fun x ↦ t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x) + g x ^ 2 := by
      ext x; ring
    rw [hexp, intervalIntegral.integral_add ((hf2.const_mul _).add (hfg.const_mul _)) hg2,
      intervalIntegral.integral_add (hf2.const_mul _) (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    exact h0
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [← hA_eq] at h1
      have h2 : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hB]
      linarith
    rw [← hA_eq, hB0]; norm_num
  · have h1 := hquad (-B / A)
    have h2 : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [ne_of_gt hA_pos]; ring
    rw [h2] at h1
    have h3 : 0 ≤ A * C - B ^ 2 := by
      have := (div_nonneg_iff.mp h1).resolve_right (by rintro ⟨_, h⟩; linarith)
      exact this.1
    linarith

private lemma norm_finset_sum_exp_sq (M : ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    ‖∑ n ∈ range M, (c n : ℂ) * exp (I * (n : ℂ) * θ)‖ ^ 2 =
      ∑ m ∈ range M, ∑ n ∈ range M, c m * c n * Real.cos ((((m : ℤ) - (n : ℤ)) : ℤ) * θ) := by
  set S : ℂ := ∑ n ∈ range M, (c n : ℂ) * exp (I * (n : ℂ) * θ)
  rw [Complex.sq_norm]
  have hS_conj : starRingEnd ℂ S = ∑ n ∈ range M, (c n : ℂ) * exp (-(I * (n : ℂ) * θ)) := by
    simp only [S, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 2
    simp [Complex.conj_I]
  have hnormSq : Complex.normSq S = (S * starRingEnd ℂ S).re := by
    simp [Complex.mul_conj, Complex.normSq_apply]
  rw [hnormSq, hS_conj]
  have hmul : S * (∑ n ∈ range M, (c n : ℂ) * exp (-(I * (n : ℂ) * θ))) =
      ∑ m ∈ range M, ∑ n ∈ range M,
        ((c m * c n : ℝ) : ℂ) * exp (I * (((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ)) := by
    simp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp : exp (I * (m : ℂ) * θ) * exp (-(I * (n : ℂ) * θ)) =
        exp (I * (((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (c m : ℂ) * exp (I * (m : ℂ) * θ) * ((c n : ℂ) * exp (-(I * (n : ℂ) * θ)))
          = ((c m * c n : ℝ) : ℂ) * (exp (I * (m : ℂ) * θ) * exp (-(I * (n : ℂ) * θ))) := by
              push_cast; ring
      _ = ((c m * c n : ℝ) : ℂ) * exp (I * (((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ)) := by
              rw [hexp]
  rw [hmul, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.re_ofReal_mul, exp_I_mul_re]

private lemma integral_cos_neg_pi_pi (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * θ) =
      if k = 0 then 2 * Real.pi else 0 := by
  split_ifs with hk
  · subst hk
    simp [two_mul]
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x ↦ Real.sin ((k : ℝ) * x) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x ↦ (k : ℝ) * x) (k : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
      have h2 := (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ h1
      have h3 := h2.div_const (k : ℝ)
      have hEq : Real.cos ((k : ℝ) * θ) * (k : ℝ) / (k : ℝ) = Real.cos ((k : ℝ) * θ) :=
        mul_div_cancel_right₀ _ hkR
      rwa [hEq] at h3
    have hint : IntervalIntegrable (fun θ ↦ Real.cos ((k : ℝ) * θ)) volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi k
    have h2 : Real.sin ((k : ℝ) * (-Real.pi)) = 0 := by
      rw [mul_neg, Real.sin_neg, h1, neg_zero]
    rw [h1, h2]; simp

private lemma integral_cos_triangle {α : ℝ} (hα : 0 < α) (k : ℤ) :
    ∫ θ in (0 : ℝ)..α, (1 - θ / α) * Real.cos ((k : ℝ) * θ) =
      if k = 0 then α / 2 else (1 - Real.cos ((k : ℝ) * α)) / (α * (k : ℝ) ^ 2) := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) α,
        HasDerivAt (fun x ↦ x - x ^ 2 / (2 * α)) (1 - θ / α) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 θ := hasDerivAt_id θ
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * α)) (2 * θ / (2 * α)) θ := by
        simpa using (hasDerivAt_pow 2 θ).div_const (2 * α)
      have hEq : 2 * θ / (2 * α) = θ / α := by field_simp [hα_ne]
      rw [hEq] at h2
      exact h1.sub h2
    have hint : IntervalIntegrable (fun θ ↦ 1 - θ / α) volume 0 α :=
      (continuous_const.sub (continuous_id.div_const α)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    field_simp [hα_ne]; ring
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    set F : ℝ → ℝ := fun x ↦
      (1 - x / α) * Real.sin ((k : ℝ) * x) / (k : ℝ) -
        Real.cos ((k : ℝ) * x) / (α * (k : ℝ) ^ 2)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) α,
        HasDerivAt F ((1 - θ / α) * Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have ha : HasDerivAt (fun x : ℝ ↦ 1 - x / α) (-(1 / α)) θ := by
        have hsub := (hasDerivAt_const θ (1 : ℝ)).sub ((hasDerivAt_id θ).div_const α)
        have h0 : (0 : ℝ) - 1 / α = -(1 / α) := by ring
        rw [h0] at hsub
        exact hsub
      have hkx : HasDerivAt (fun x ↦ (k : ℝ) * x) (k : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
      have hb : HasDerivAt (fun x ↦ Real.sin ((k : ℝ) * x)) (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ :=
        (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ hkx
      have hc : HasDerivAt (fun x ↦ Real.cos ((k : ℝ) * x))
          (-Real.sin ((k : ℝ) * θ) * (k : ℝ)) θ :=
        (Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ hkx
      have hF := ((ha.mul hb).div_const (k : ℝ)).sub (hc.div_const (α * (k : ℝ) ^ 2))
      have hEq :
          (-(1 / α) * Real.sin ((k : ℝ) * θ) + (1 - θ / α) * (Real.cos ((k : ℝ) * θ) * (k : ℝ))) /
              (k : ℝ) -
            -Real.sin ((k : ℝ) * θ) * (k : ℝ) / (α * (k : ℝ) ^ 2) =
          (1 - θ / α) * Real.cos ((k : ℝ) * θ) := by
        field_simp [hα_ne, hkR]; ring
      rwa [hEq] at hF
    have hint : IntervalIntegrable (fun θ ↦ (1 - θ / α) * Real.cos ((k : ℝ) * θ)) volume 0 α :=
      ((continuous_const.sub (continuous_id.div_const α)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, div_self hα_ne, sub_self, zero_mul, zero_div, zero_sub, mul_zero,
      Real.sin_zero, Real.cos_zero]
    ring

private lemma integral_cos_triangle_nonneg {α : ℝ} (hα : 0 < α) (k : ℤ) :
    0 ≤ ∫ θ in (0 : ℝ)..α, (1 - θ / α) * Real.cos ((k : ℝ) * θ) := by
  rw [integral_cos_triangle hα k]
  split_ifs with hk
  · linarith
  · exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)

private lemma norm_exp_I_nat_mul (n : ℕ) (θ : ℝ) :
    ‖exp (I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
  have h1 : I * (n : ℂ) * (θ : ℂ) = I * (((n : ℝ) * θ : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_exp_I_mul_ofReal]

private lemma continuous_tsum_exp {c : ℕ → ℝ} (hc : Summable (fun n ↦ |c n|)) :
    Continuous (fun θ : ℝ ↦ ∑' n : ℕ, (c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))) := by
  refine continuous_tsum (fun n ↦ ?_) hc (fun n θ ↦ ?_)
  · exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_nat_mul, mul_one]

private lemma integral_tsum_norm_sq_tendsto {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ} (hw : Continuous w)
    {c : ℕ → ℝ} (hc : Summable (fun n ↦ |c n|)) :
    Tendsto
      (fun M : ℕ ↦ ∫ θ in a..b, w θ * ‖∑ n ∈ range M, (c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))‖ ^ 2)
      atTop
      (𝓝 (∫ θ in a..b, w θ * ‖∑' n : ℕ, (c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))‖ ^ 2)) := by
  set C : ℝ := ∑' n : ℕ, |c n|
  have hC0 : 0 ≤ C := tsum_nonneg fun n ↦ abs_nonneg _
  set S : ℝ → ℂ := fun θ ↦ ∑' n : ℕ, (c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))
  set Sm : ℕ → ℝ → ℂ := fun M θ ↦ ∑ n ∈ range M, (c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))
  have hterm : ∀ (n : ℕ) (θ : ℝ), ‖(c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))‖ = |c n| := by
    intro n θ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_nat_mul, mul_one]
  have hS_norm_sum : ∀ θ : ℝ, Summable (fun n : ℕ ↦ ‖(c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))‖) := by
    intro θ
    have heq : (fun n : ℕ ↦ ‖(c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))‖) = fun n ↦ |c n| := by
      ext n; exact hterm n θ
    rwa [heq]
  have hS_sum : ∀ θ : ℝ, Summable (fun n : ℕ ↦ (c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))) :=
    fun θ ↦ (hS_norm_sum θ).of_norm
  have hS_bound : ∀ θ : ℝ, ‖S θ‖ ≤ C := fun θ ↦ by
    have h1 := norm_tsum_le_tsum_norm (hS_norm_sum θ)
    have h2 : ∑' n : ℕ, ‖(c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))‖ = C := by
      simp_rw [hterm]; rfl
    exact h1.trans (le_of_eq h2)
  have hSm_bound : ∀ (M : ℕ) (θ : ℝ), ‖Sm M θ‖ ≤ C := fun M θ ↦ by
    calc
      ‖Sm M θ‖ ≤ ∑ n ∈ range M, ‖(c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))‖ := norm_sum_le _ _
      _ = ∑ n ∈ range M, |c n| := Finset.sum_congr rfl fun n _ ↦ hterm n θ
      _ ≤ C := hc.sum_le_tsum (range M) (fun n _ ↦ abs_nonneg _)
  have hdiff_bound : ∀ (M : ℕ) (θ : ℝ), ‖S θ - Sm M θ‖ ≤ ∑' k : ℕ, |c (k + M)| := by
    intro M θ
    have hsplit := (hS_sum θ).sum_add_tsum_nat_add M
    have heq : S θ - Sm M θ = ∑' k : ℕ, (c (k + M) : ℂ) * exp (I * ((k + M : ℕ) : ℂ) * (θ : ℂ)) :=
      sub_eq_of_eq_add' hsplit.symm
    rw [heq]
    have htail : Summable (fun k : ℕ ↦ ‖(c (k + M) : ℂ) * exp (I * ((k + M : ℕ) : ℂ) * (θ : ℂ))‖) :=
      (summable_nat_add_iff M).mpr (hS_norm_sum θ)
    have h1 := norm_tsum_le_tsum_norm htail
    have h2 : ∑' k : ℕ, ‖(c (k + M) : ℂ) * exp (I * ((k + M : ℕ) : ℂ) * (θ : ℂ))‖ =
        ∑' k : ℕ, |c (k + M)| := by
      congr 1; ext k; exact hterm (k + M) θ
    exact h1.trans (le_of_eq h2)
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.continuousOn (s := Set.Icc a b))
  have hW0 : 0 ≤ W := (norm_nonneg (w a)).trans (hW a ⟨le_refl a, hab⟩)
  have hS_cont : Continuous S := continuous_tsum_exp hc
  have hSm_cont : ∀ M, Continuous (Sm M) := fun M ↦
    continuous_finsetSum _ fun n _ ↦
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
  have htail_zero : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, |c (k + M)|) atTop (𝓝 0) :=
    tendsto_tsum_nat_add_zero hc
  have hscale_zero : Tendsto (fun M : ℕ ↦ (b - a) * (W * (2 * C * ∑' k : ℕ, |c (k + M)|)))
      atTop (𝓝 0) := by
    simpa using htail_zero.const_mul (2 * C) |>.const_mul W |>.const_mul (b - a)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hscale_zero
  have hint1 : IntervalIntegrable (fun θ ↦ w θ * ‖Sm M θ‖ ^ 2) volume a b :=
    (hw.mul ((hSm_cont M).norm.pow 2)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ ↦ w θ * ‖S θ‖ ^ 2) volume a b :=
    (hw.mul (hS_cont.norm.pow 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hconst : ∀ θ ∈ Set.uIoc a b,
      ‖w θ * ‖Sm M θ‖ ^ 2 - w θ * ‖S θ‖ ^ 2‖ ≤ W * (2 * C * ∑' k : ℕ, |c (k + M)|) := by
    intro θ hθ
    rw [Set.uIoc_of_le hab] at hθ
    have hθ_icc : θ ∈ Set.Icc a b := ⟨le_of_lt hθ.1, hθ.2⟩
    have hw_le : |w θ| ≤ W := by simpa [Real.norm_eq_abs] using hW θ hθ_icc
    have hsq_diff : |‖Sm M θ‖ ^ 2 - ‖S θ‖ ^ 2| ≤ 2 * C * ∑' k : ℕ, |c (k + M)| := by
      have hfac : ‖Sm M θ‖ ^ 2 - ‖S θ‖ ^ 2 = (‖Sm M θ‖ - ‖S θ‖) * (‖Sm M θ‖ + ‖S θ‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have h1 : |‖Sm M θ‖ - ‖S θ‖| ≤ ∑' k : ℕ, |c (k + M)| := by
        calc
          |‖Sm M θ‖ - ‖S θ‖| = |‖S θ‖ - ‖Sm M θ‖| := abs_sub_comm _ _
          _ ≤ ‖S θ - Sm M θ‖ := abs_norm_sub_norm_le _ _
          _ ≤ ∑' k : ℕ, |c (k + M)| := hdiff_bound M θ
      have h2 : ‖Sm M θ‖ + ‖S θ‖ ≤ 2 * C := by linarith [hSm_bound M θ, hS_bound θ]
      calc
        |‖Sm M θ‖ - ‖S θ‖| * (‖Sm M θ‖ + ‖S θ‖)
            ≤ (∑' k : ℕ, |c (k + M)|) * (2 * C) :=
              mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _))
                (tsum_nonneg fun _ ↦ abs_nonneg _)
        _ = 2 * C * ∑' k : ℕ, |c (k + M)| := mul_comm _ _
    have hrew : w θ * ‖Sm M θ‖ ^ 2 - w θ * ‖S θ‖ ^ 2 = w θ * (‖Sm M θ‖ ^ 2 - ‖S θ‖ ^ 2) := by ring
    rw [hrew, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hw_le hsq_diff (abs_nonneg _) hW0
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hconst
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hbound
  linarith

private lemma parseval_tsum_exp {c : ℕ → ℝ} (hc : Summable (fun n ↦ |c n|)) :
    ∫ θ in (-Real.pi)..Real.pi, ‖∑' n : ℕ, (c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))‖ ^ 2 =
      2 * Real.pi * ∑' n : ℕ, (c n) ^ 2 := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have ht1 := integral_tsum_norm_sq_tendsto hpi continuous_const (w := fun _ ↦ (1 : ℝ)) hc
  simp only [one_mul] at ht1
  have hfin : ∀ M : ℕ,
      ∫ θ in (-Real.pi)..Real.pi, ‖∑ n ∈ range M, (c n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))‖ ^ 2 =
        2 * Real.pi * ∑ n ∈ range M, (c n) ^ 2 := by
    intro M
    simp_rw [norm_finset_sum_exp_sq]
    rw [intervalIntegral_finset_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [intervalIntegral_finset_sum]
      · have hinner : ∀ n ∈ range M,
            ∫ θ in (-Real.pi)..Real.pi,
              c m * c n * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) =
            if n = m then 2 * Real.pi * (c m) ^ 2 else 0 := by
          intro n _
          rw [intervalIntegral.integral_const_mul, integral_cos_neg_pi_pi ((m : ℤ) - (n : ℤ))]
          split_ifs with h1 h2 h2
          · subst h2; ring
          · exfalso; apply h2; omega
          · exfalso; apply h1; omega
          · simp
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (range M) m]
        simp [hm]
      · intro n _
        exact (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
    · intro m _
      exact (continuous_finsetSum _ fun n _ ↦ continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hc2 : Summable (fun n : ℕ ↦ (c n) ^ 2) := by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n, |c n| ≤ B :=
      ⟨∑' k, |c k|, fun n ↦ hc.le_tsum n (fun _ _ ↦ abs_nonneg _)⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hc.mul_left B)
    calc
      (c n) ^ 2 = |c n| * |c n| := by rw [← sq_abs, sq]
      _ ≤ B * |c n| := mul_le_mul_of_nonneg_right (hB n) (abs_nonneg _)
  have ht2 : Tendsto (fun M : ℕ ↦ 2 * Real.pi * ∑ n ∈ range M, (c n) ^ 2)
      atTop (𝓝 (2 * Real.pi * ∑' n : ℕ, (c n) ^ 2)) :=
    hc2.hasSum.tendsto_sum_nat.const_mul (2 * Real.pi)
  simp_rw [hfin] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma integral_triangle_norm_sq_ge {d : ℕ → ℝ} (hd_nonneg : ∀ n, 0 ≤ d n)
    (hd_sum : Summable d) {α : ℝ} (hα : 0 < α) :
    (α / 2) * (∑' n : ℕ, (d n) ^ 2) ≤
      ∫ θ in (0 : ℝ)..α, (1 - θ / α) * ‖∑' n : ℕ, (d n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))‖ ^ 2 := by
  have hd_abs : Summable (fun n ↦ |d n|) := by
    simpa [abs_of_nonneg (hd_nonneg _)] using hd_sum
  have hw : Continuous (fun θ : ℝ ↦ 1 - θ / α) :=
    continuous_const.sub (continuous_id.div_const α)
  have htR := integral_tsum_norm_sq_tendsto (le_of_lt hα) hw hd_abs
  have hfin : ∀ M : ℕ,
      (α / 2) * ∑ n ∈ range M, (d n) ^ 2 ≤
        ∫ θ in (0 : ℝ)..α, (1 - θ / α) * ‖∑ n ∈ range M, (d n : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))‖ ^ 2 := by
    intro M
    simp_rw [norm_finset_sum_exp_sq, Finset.mul_sum]
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [intervalIntegral_finset_sum]
      · have hdiag : (α / 2) * (d m) ^ 2 =
            ∫ θ in (0 : ℝ)..α, (1 - θ / α) *
              (d m * d m * Real.cos ((((m : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ)) := by
          have hrew : (fun θ : ℝ ↦ (1 - θ / α) *
              (d m * d m * Real.cos ((((m : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ))) =
              fun θ ↦ (d m * d m) * ((1 - θ / α) * Real.cos (((0 : ℤ) : ℝ) * θ)) := by
            ext θ; simp; ring
          rw [hrew, intervalIntegral.integral_const_mul, integral_cos_triangle hα 0]
          simp [sq]; ring
        rw [hdiag]
        refine Finset.single_le_sum (f := fun n ↦
          ∫ θ in (0 : ℝ)..α, (1 - θ / α) *
            (d m * d n * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)))
          (fun n _ ↦ ?_) hm
        have hrew : (fun θ : ℝ ↦ (1 - θ / α) *
            (d m * d n * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ))) =
            fun θ ↦ (d m * d n) * ((1 - θ / α) * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) := by
          ext θ; ring
        rw [hrew, intervalIntegral.integral_const_mul]
        exact mul_nonneg (mul_nonneg (hd_nonneg m) (hd_nonneg n))
          (integral_cos_triangle_nonneg hα ((m : ℤ) - (n : ℤ)))
      · intro n _
        exact (hw.mul (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    · intro m _
      exact (continuous_finsetSum _ fun n _ ↦ hw.mul (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hd2 : Summable (fun n : ℕ ↦ (d n) ^ 2) := by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n, d n ≤ B :=
      ⟨∑' k, d k, fun n ↦ hd_sum.le_tsum n (fun _ _ ↦ hd_nonneg _)⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hd_sum.mul_left B)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hB n) (hd_nonneg n)
  have htL : Tendsto (fun M : ℕ ↦ (α / 2) * ∑ n ∈ range M, (d n) ^ 2)
      atTop (𝓝 ((α / 2) * ∑' n : ℕ, (d n) ^ 2)) :=
    hd2.hasSum.tendsto_sum_nat.const_mul (α / 2)
  exact le_of_tendsto_of_tendsto htL htR (Eventually.of_forall hfin)

private lemma integral_delta_div_sq_add_sq {δ : ℝ} (hδ : 0 < δ) (α : ℝ) :
    ∫ θ in (0 : ℝ)..α, δ / (δ ^ 2 + θ ^ 2) ≤ Real.pi / 2 := by
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) α,
      HasDerivAt (fun x ↦ Real.arctan (x / δ)) (δ / (δ ^ 2 + θ ^ 2)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x ↦ x / δ) (1 / δ) θ := by
      simpa using (hasDerivAt_id θ).div_const δ
    have h2 := (Real.hasDerivAt_arctan (θ / δ)).comp θ h1
    have hEq : 1 / (1 + (θ / δ) ^ 2) * (1 / δ) = δ / (δ ^ 2 + θ ^ 2) := by
      have hpos : 0 < δ ^ 2 + θ ^ 2 := by positivity
      field_simp [hδ_ne, ne_of_gt hpos]
    rwa [hEq] at h2
  have hint : IntervalIntegrable (fun θ ↦ δ / (δ ^ 2 + θ ^ 2)) volume 0 α := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.div (continuous_const.add (continuous_pow 2)) fun θ ↦ ?_
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, zero_div, Real.arctan_zero,
    sub_zero]
  exact le_of_lt (Real.arctan_lt_pi_div_two _)

/-! ### Part 4: Generating functions, real asymptotics, and L² bound on `boundB` -/

private noncomputable def aInd (A : Set ℕ) (n : ℕ) : ℝ := by
  classical exact if n ∈ A then 1 else 0

private lemma aInd_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ aInd A n := by
  classical unfold aInd; split_ifs <;> norm_num

private lemma aInd_le_one (A : Set ℕ) (n : ℕ) : aInd A n ≤ 1 := by
  classical unfold aInd; split_ifs <;> norm_num

private lemma aInd_sq (A : Set ℕ) (n : ℕ) : (aInd A n) ^ 2 = aInd A n := by
  classical unfold aInd; split_ifs <;> norm_num

private lemma sumRep_cast (A : Set ℕ) (n : ℕ) :
    (sumRep A n : ℂ) = ∑ p ∈ antidiagonal n, (aInd A p.1 : ℂ) * (aInd A p.2 : ℂ) := by
  classical
  unfold sumRep sumConv Set.indicatorOne
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold aInd
  simp only [Set.indicator]
  split_ifs <;> simp

private noncomputable def repSum (A : Set ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ range (N + 1), (sumRep A n : ℝ)

private noncomputable def errFun (A : Set ℕ) (c : ℝ) (N : ℕ) : ℝ :=
  repSum A N - c * N

private noncomputable def genF (A : Set ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (aInd A n : ℂ) * z ^ n

private noncomputable def genFReal (A : Set ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, aInd A n * r ^ n

private noncomputable def genG (A : Set ℕ) (c : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (errFun A c n : ℂ) * z ^ n

private noncomputable def genH (A : Set ℕ) (c : ℝ) (s θ : ℝ) : ℂ :=
  ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) : ℂ) * (s : ℂ) ^ n *
    exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))

private noncomputable def genHFin (A : Set ℕ) (c : ℝ) (M : ℕ) (s θ : ℝ) : ℂ :=
  ∑ n ∈ range M, (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) : ℂ) * (s : ℂ) ^ n *
    exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))

private noncomputable def polyP (A : Set ℕ) (c : ℝ) (r θ : ℝ) : ℝ :=
  ∫ s in (r ^ 2)..r, ‖genH A c s θ‖ ^ 2

private noncomputable def polyPFin (A : Set ℕ) (c : ℝ) (r : ℝ) (M : ℕ) (θ : ℝ) : ℝ :=
  ∫ s in (r ^ 2)..r, ‖genHFin A c M s θ‖ ^ 2

private noncomputable def boundB (A : Set ℕ) (c : ℝ) (r θ : ℝ) : ℝ :=
  ‖genG A c ((r : ℂ) * exp (I * (θ : ℂ)))‖ + √(r - r ^ 2) * √(polyP A c r θ)

private lemma errFun_sq_le_eps_sqrt {A : Set ℕ} {c : ℝ}
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (errFun A c N) ^ 2 ≤ ε * √(N : ℝ) := by
  have h1 := hE.def (Real.sqrt_pos.mpr hε)
  rw [Filter.eventually_atTop] at h1
  obtain ⟨N₀, hN₀⟩ := h1
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hle := hN₀ N hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hle
  have hsq := mul_self_le_mul_self (abs_nonneg _) hle
  rw [← sq, sq_abs] at hsq
  have hrhs : (√ε * (N : ℝ) ^ (1 / 4 : ℝ)) * (√ε * (N : ℝ) ^ (1 / 4 : ℝ)) = ε * √(N : ℝ) := by
    have hpow : ((N : ℝ) ^ (1 / 4 : ℝ)) * ((N : ℝ) ^ (1 / 4 : ℝ)) = √(N : ℝ) := by
      rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
      rw [Real.sqrt_eq_rpow]
    calc
      (√ε * (N : ℝ) ^ (1 / 4 : ℝ)) * (√ε * (N : ℝ) ^ (1 / 4 : ℝ))
          = (√ε * √ε) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = ε * √(N : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hε), hpow]
  linarith

private lemma sqrt_nat_le_succ_sq (N : ℕ) : √(N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
  have h1 : √(N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    have hsq : √(N : ℝ) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg N)]; push_cast; nlinarith
    nlinarith [Real.sqrt_nonneg (N : ℝ), (Nat.cast_nonneg (N + 1) : (0 : ℝ) ≤ (N + 1 : ℕ))]
  have h2 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  nlinarith [Real.sqrt_nonneg (N : ℝ)]

private lemma errFun_abs_le_const {A : Set ℕ} {c : ℝ}
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, |errFun A c N| ≤ C * ((N + 1 : ℕ) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := errFun_sq_le_eps_sqrt hE zero_lt_one
  refine ⟨1 + ∑ n ∈ range N₀, |errFun A c n|, by positivity, fun N ↦ ?_⟩
  by_cases hN : N₀ ≤ N
  · have hsq := hN₀ N hN
    have hsqrt_le := sqrt_nat_le_succ_sq N
    have habs : |errFun A c N| ≤ ((N + 1 : ℕ) : ℝ) := by
      have : |errFun A c N| ^ 2 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (errFun A c N), (Nat.cast_nonneg (N + 1) : (0 : ℝ) ≤ (N + 1 : ℕ))]
    have hC1 : 1 ≤ 1 + ∑ n ∈ range N₀, |errFun A c n| :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    nlinarith [abs_nonneg (errFun A c N), (Nat.cast_nonneg (N + 1) : (0 : ℝ) ≤ (N + 1 : ℕ))]
  · push Not at hN
    have h1 : |errFun A c N| ≤ ∑ n ∈ range N₀, |errFun A c n| :=
      Finset.single_le_sum (f := fun n ↦ |errFun A c n|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hN)
    have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hS0 : 0 ≤ ∑ n ∈ range N₀, |errFun A c n| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith

private lemma summable_errFun_mul_pow {A : Set ℕ} {c : ℝ}
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ ↦ |errFun A c n| * x ^ n) := by
  obtain ⟨C, _, hC⟩ := errFun_abs_le_const hE
  have ⟨hs1, _⟩ := summable_real_nat_succ_mul_pow hx0 hx1
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hx0 n))
    (fun n ↦ ?_) (hs1.mul_left C)
  calc
    |errFun A c n| * x ^ n ≤ (C * ((n + 1 : ℕ) : ℝ)) * x ^ n :=
      mul_le_mul_of_nonneg_right (hC n) (pow_nonneg hx0 n)
    _ = C * (((n + 1 : ℕ) : ℝ) * x ^ n) := mul_assoc _ _ _

private lemma summable_genH_coeff {A : Set ℕ} {c : ℝ}
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * |errFun A c (n + 1)| * r ^ n) := by
  obtain ⟨C, hC0, hC⟩ := errFun_abs_le_const hE
  have ⟨hs2, _⟩ := summable_real_nat_sq_mul_pow hr0 hr1
  have ⟨hs1, _⟩ := summable_real_nat_succ_mul_pow hr0 hr1
  have hg := summable_geometric_of_lt_one hr0 hr1
  have hcomb : Summable (fun n : ℕ ↦ C * ((n : ℝ) ^ 2 * r ^ n + 3 * (((n + 1 : ℕ) : ℝ) * r ^ n) + 2 * r ^ n)) :=
    ((hs2.add (hs1.mul_left 3)).add (hg.mul_left 2)).mul_left C
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (pow_nonneg hr0 n))
    (fun n ↦ ?_) hcomb
  have h1 := hC (n + 1)
  have h2 : ((n + 1 : ℕ) : ℝ) * |errFun A c (n + 1)| ≤
      C * ((n : ℝ) ^ 2 + 3 * ((n + 1 : ℕ) : ℝ) + 2) := by
    have hpoly : ((n + 1 : ℕ) : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) ≤
        (n : ℝ) ^ 2 + 3 * ((n + 1 : ℕ) : ℝ) + 2 := by
      push_cast; nlinarith
    calc
      ((n + 1 : ℕ) : ℝ) * |errFun A c (n + 1)|
          ≤ ((n + 1 : ℕ) : ℝ) * (C * ((n + 1 + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = C * (((n + 1 : ℕ) : ℝ) * ((n + 1 + 1 : ℕ) : ℝ)) := by ring
      _ ≤ C * ((n : ℝ) ^ 2 + 3 * ((n + 1 : ℕ) : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left hpoly (le_of_lt hC0)
  calc
    ((n + 1 : ℕ) : ℝ) * |errFun A c (n + 1)| * r ^ n
        ≤ C * ((n : ℝ) ^ 2 + 3 * ((n + 1 : ℕ) : ℝ) + 2) * r ^ n :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hr0 n)
    _ = C * ((n : ℝ) ^ 2 * r ^ n + 3 * (((n + 1 : ℕ) : ℝ) * r ^ n) + 2 * r ^ n) := by ring

private lemma genF_sq_eq {A : Set ℕ} {c : ℝ}
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ))
    {z : ℂ} (hz : ‖z‖ < 1) :
    (genF A z) ^ 2 = (c : ℂ) * z / (1 - z) + (1 - z) * genG A c z := by
  have hg_norm : Summable (fun n : ℕ ↦ ‖z ^ n‖) := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
  have hf_norm : Summable (fun n : ℕ ↦ ‖(aInd A n : ℂ) * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hg_norm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (aInd_nonneg A n)]
    exact mul_le_of_le_one_left (norm_nonneg _) (aInd_le_one A n)
  have hF2_anti := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hf_norm
  have hF2_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hf_norm
  have hanti_F : ∀ n : ℕ,
      ∑ p ∈ antidiagonal n, ((aInd A p.1 : ℂ) * z ^ p.1) * ((aInd A p.2 : ℂ) * z ^ p.2) =
        (sumRep A n : ℂ) * z ^ n := by
    intro n
    rw [sumRep_cast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    calc
      ((aInd A p.1 : ℂ) * z ^ p.1) * ((aInd A p.2 : ℂ) * z ^ p.2)
          = (aInd A p.1 : ℂ) * (aInd A p.2 : ℂ) * (z ^ p.1 * z ^ p.2) := by ring
      _ = (aInd A p.1 : ℂ) * (aInd A p.2 : ℂ) * z ^ n := by
            rw [← pow_add, mem_antidiagonal.mp hp]
  simp_rw [hanti_F] at hF2_anti hF2_norm
  have hF2_eq : (genF A z) ^ 2 = ∑' n : ℕ, (sumRep A n : ℂ) * z ^ n := by
    rw [sq]; exact hF2_anti
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF2_norm hg_norm
  have hanti_R : ∀ N : ℕ,
      ∑ p ∈ antidiagonal N, ((sumRep A p.1 : ℂ) * z ^ p.1) * z ^ p.2 =
        (repSum A N : ℂ) * z ^ N := by
    intro N
    unfold repSum
    push_cast
    rw [Finset.sum_mul,
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ ↦ (sumRep A a : ℂ) * z ^ N)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mul_assoc, ← pow_add, mem_antidiagonal.mp hp]
  simp_rw [hanti_R] at hprod
  have hR_eq : (genF A z) ^ 2 * (1 - z)⁻¹ = ∑' N : ℕ, (repSum A N : ℂ) * z ^ N := by
    rw [hF2_eq, ← tsum_geometric_of_norm_lt_one hz, hprod]
  have ⟨hnat_norm, hnat_val⟩ := tsum_nat_mul_pow_complex hz
  have hG_norm : Summable (fun N : ℕ ↦ ‖(errFun A c N : ℂ) * z ^ N‖) := by
    have hs := summable_errFun_mul_pow hE (norm_nonneg z) hz
    have heq : (fun N : ℕ ↦ ‖(errFun A c N : ℂ) * z ^ N‖) =
        fun N ↦ |errFun A c N| * ‖z‖ ^ N := by
      ext N; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rwa [heq]
  have hsplit : ∀ N : ℕ,
      (repSum A N : ℂ) * z ^ N = (c : ℂ) * ((N : ℂ) * z ^ N) + (errFun A c N : ℂ) * z ^ N := by
    intro N; unfold errFun; push_cast; ring
  simp_rw [hsplit] at hR_eq
  rw [Summable.tsum_add (hnat_norm.of_norm.mul_left (c : ℂ)) hG_norm.of_norm,
    tsum_mul_left, hnat_val] at hR_eq
  have h1z : (1 : ℂ) - z ≠ 0 := by
    intro h
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    rw [hz1, norm_one] at hz
    exact lt_irrefl 1 hz
  have hmul : (genF A z) ^ 2 * (1 - z)⁻¹ * (1 - z) =
      ((c : ℂ) * (z / (1 - z) ^ 2) + ∑' b : ℕ, (errFun A c b : ℂ) * z ^ b) * (1 - z) :=
    congr_arg (· * (1 - z)) hR_eq
  rw [mul_assoc, inv_mul_cancel₀ h1z, mul_one] at hmul
  rw [hmul]
  unfold genG
  field_simp [h1z]

private lemma genFReal_sq_near_c {A : Set ℕ} {c : ℝ} (hc : 0 < c)
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ)) :
    ∃ r₀ : ℝ, 999 / 1000 ≤ r₀ ∧ r₀ < 1 ∧
      ∀ x : ℝ, r₀ ≤ x → x < 1 →
        (995 / 1000) * √c ≤ √(1 - x) * genFReal A x ∧
        √(1 - x) * genFReal A x ≤ (1005 / 1000) * √c := by
  have hε_pos : 0 < (c / 400) ^ 2 := by positivity
  obtain ⟨N₀, hN₀⟩ := errFun_sq_le_eps_sqrt hE hε_pos
  set M₀ : ℝ := ∑ n ∈ range N₀, |errFun A c n|
  have hM₀ : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set δ₀ : ℝ := min (1 / 1000) (min (1 / 800) (c / (400 * (M₀ + 1))))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le1 : δ₀ ≤ 1 / 1000 := min_le_left _ _
  refine ⟨1 - δ₀, by linarith, by linarith, fun x hx0 hx1 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have h1x_le : 1 - x ≤ δ₀ := by linarith
  have hxC : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx_pos)]; exact hx1
  have hF_eq := genF_sq_eq hE hxC
  have hF_cast : genF A (x : ℂ) = (genFReal A x : ℂ) := by
    unfold genF genFReal
    rw [Complex.ofReal_tsum]
    congr 1; ext n; push_cast; ring
  have hG_cast : genG A c (x : ℂ) = ((∑' n : ℕ, errFun A c n * x ^ n : ℝ) : ℂ) := by
    unfold genG
    rw [Complex.ofReal_tsum]
    congr 1; ext n; push_cast; ring
  rw [hF_cast, hG_cast] at hF_eq
  have hreal : (genFReal A x) ^ 2 =
      c * x / (1 - x) + (1 - x) * (∑' n : ℕ, errFun A c n * x ^ n) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    exact hF_eq
  have hmul : (1 - x) * (genFReal A x) ^ 2 - c =
      -c * (1 - x) + (1 - x) ^ 2 * (∑' n : ℕ, errFun A c n * x ^ n) := by
    rw [hreal]
    field_simp [ne_of_gt h1x_pos]
    ring
  have hG_sum : Summable (fun n : ℕ ↦ |errFun A c n| * x ^ n) :=
    summable_errFun_mul_pow hE (le_of_lt hx_pos) hx1
  have hG_bound : |∑' n : ℕ, errFun A c n * x ^ n| ≤ M₀ + (c / 400) / (1 - x) ^ 2 := by
    have hnorm : Summable (fun n : ℕ ↦ ‖errFun A c n * x ^ n‖) := by
      have heq : (fun n : ℕ ↦ ‖errFun A c n * x ^ n‖) = fun n ↦ |errFun A c n| * x ^ n := by
        ext n; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hx_pos) n)]
      rwa [heq]
    have h1 : |∑' n : ℕ, errFun A c n * x ^ n| ≤ ∑' n : ℕ, |errFun A c n| * x ^ n := by
      have hle := norm_tsum_le_tsum_norm hnorm
      have heq : (∑' n : ℕ, ‖errFun A c n * x ^ n‖) = ∑' n : ℕ, |errFun A c n| * x ^ n := by
        congr 1; ext n; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hx_pos) n)]
      rw [Real.norm_eq_abs, heq] at hle
      exact hle
    have ⟨hs1, hval1⟩ := summable_real_nat_succ_mul_pow (le_of_lt hx_pos) hx1
    have hsplit := hG_sum.sum_add_tsum_nat_add N₀
    have hhead : ∑ n ∈ range N₀, |errFun A c n| * x ^ n ≤ M₀ := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (le_of_lt hx_pos) (le_of_lt hx1))
    have htail : ∑' k : ℕ, |errFun A c (k + N₀)| * x ^ (k + N₀) ≤ (c / 400) / (1 - x) ^ 2 := by
      have hterm : ∀ k : ℕ, |errFun A c (k + N₀)| * x ^ (k + N₀) ≤
          (c / 400) * (((k + N₀ + 1 : ℕ) : ℝ) * x ^ (k + N₀)) := by
        intro k
        have hsq := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
        have hsqrt := sqrt_nat_le_succ_sq (k + N₀)
        have habs : |errFun A c (k + N₀)| ≤ (c / 400) * ((k + N₀ + 1 : ℕ) : ℝ) := by
          have hsq2 : |errFun A c (k + N₀)| ^ 2 ≤ ((c / 400) * ((k + N₀ + 1 : ℕ) : ℝ)) ^ 2 := by
            rw [sq_abs, mul_pow]
            exact hsq.trans (mul_le_mul_of_nonneg_left hsqrt (sq_nonneg _))
          have hR_nn : 0 ≤ (c / 400) * ((k + N₀ + 1 : ℕ) : ℝ) :=
            mul_nonneg (by positivity) (Nat.cast_nonneg _)
          exact (sq_le_sq₀ (abs_nonneg _) hR_nn).mp hsq2
        calc
          |errFun A c (k + N₀)| * x ^ (k + N₀)
              ≤ (c / 400) * ((k + N₀ + 1 : ℕ) : ℝ) * x ^ (k + N₀) :=
                mul_le_mul_of_nonneg_right habs (pow_nonneg (le_of_lt hx_pos) _)
          _ = (c / 400) * (((k + N₀ + 1 : ℕ) : ℝ) * x ^ (k + N₀)) := mul_assoc _ _ _
      have hs_tail : Summable (fun k : ℕ ↦ ((k + N₀ + 1 : ℕ) : ℝ) * x ^ (k + N₀)) :=
        (summable_nat_add_iff N₀).mpr hs1
      calc
        ∑' k : ℕ, |errFun A c (k + N₀)| * x ^ (k + N₀)
            ≤ ∑' k : ℕ, (c / 400) * (((k + N₀ + 1 : ℕ) : ℝ) * x ^ (k + N₀)) :=
              Summable.tsum_le_tsum hterm ((summable_nat_add_iff N₀).mpr hG_sum)
                (hs_tail.mul_left _)
        _ = (c / 400) * ∑' k : ℕ, ((k + N₀ + 1 : ℕ) : ℝ) * x ^ (k + N₀) := tsum_mul_left
        _ ≤ (c / 400) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hsp := hs1.sum_add_tsum_nat_add N₀
              have hnn : 0 ≤ ∑ n ∈ range N₀, ((n + 1 : ℕ) : ℝ) * x ^ n :=
                Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hx_pos) n)
              linarith
        _ = (c / 400) / (1 - x) ^ 2 := by rw [hval1]; ring
    linarith
  have h1x_le2 : 1 - x ≤ 1 / 800 := h1x_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h1x_le3 : 1 - x ≤ c / (400 * (M₀ + 1)) :=
    h1x_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hM_term : (1 - x) ^ 2 * M₀ ≤ c / 400 := by
    have h1 : (1 - x) * (M₀ + 1) ≤ c / 400 := by
      have hpos : 0 < 400 * (M₀ + 1) := by positivity
      have hle := (le_div_iff₀ hpos).mp h1x_le3
      linarith
    have h2 : (1 - x) ^ 2 ≤ 1 - x := by
      have : 1 - x ≤ 1 := by linarith
      calc
        (1 - x) ^ 2 = (1 - x) * (1 - x) := sq _
        _ ≤ (1 - x) * 1 := mul_le_mul_of_nonneg_left this (le_of_lt h1x_pos)
        _ = 1 - x := mul_one _
    calc
      (1 - x) ^ 2 * M₀ ≤ (1 - x) * M₀ := mul_le_mul_of_nonneg_right h2 hM₀
      _ ≤ (1 - x) * (M₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1x_pos)
      _ ≤ c / 400 := h1
  have herr_abs : |(1 - x) * (genFReal A x) ^ 2 - c| ≤ c / 150 := by
    rw [hmul]
    have hmul_G : (1 - x) ^ 2 * |∑' n : ℕ, errFun A c n * x ^ n| ≤
        (1 - x) ^ 2 * (M₀ + (c / 400) / (1 - x) ^ 2) :=
      mul_le_mul_of_nonneg_left hG_bound (sq_nonneg (1 - x))
    have hmul_c : c * (1 - x) ≤ c * (1 / 800) := mul_le_mul_of_nonneg_left h1x_le2 (le_of_lt hc)
    calc
      |-c * (1 - x) + (1 - x) ^ 2 * (∑' n : ℕ, errFun A c n * x ^ n)|
          ≤ |-c * (1 - x)| + |(1 - x) ^ 2 * (∑' n : ℕ, errFun A c n * x ^ n)| := abs_add_le _ _
      _ = c * (1 - x) + (1 - x) ^ 2 * |∑' n : ℕ, errFun A c n * x ^ n| := by
            rw [abs_mul, abs_neg, abs_of_pos hc, abs_of_pos h1x_pos, abs_mul,
              abs_of_nonneg (sq_nonneg _)]
      _ ≤ c * (1 / 800) + (1 - x) ^ 2 * (M₀ + (c / 400) / (1 - x) ^ 2) := add_le_add hmul_c hmul_G
      _ = c / 800 + (1 - x) ^ 2 * M₀ + c / 400 := by field_simp [ne_of_gt h1x_pos]; ring
      _ ≤ c / 800 + c / 400 + c / 400 := by linarith
      _ ≤ c / 150 := by linarith
  have hF_nonneg : 0 ≤ genFReal A x :=
    tsum_nonneg fun n ↦ mul_nonneg (aInd_nonneg A n) (pow_nonneg (le_of_lt hx_pos) n)
  have hsq_eq : (√(1 - x) * genFReal A x) ^ 2 = (1 - x) * (genFReal A x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt h1x_pos)]
  have hlow : ((995 / 1000) * √c) ^ 2 ≤ (√(1 - x) * genFReal A x) ^ 2 := by
    rw [hsq_eq, mul_pow, Real.sq_sqrt (le_of_lt hc)]
    have := (abs_le.mp herr_abs).1
    linarith
  have hhigh : (√(1 - x) * genFReal A x) ^ 2 ≤ ((1005 / 1000) * √c) ^ 2 := by
    rw [hsq_eq, mul_pow, Real.sq_sqrt (le_of_lt hc)]
    have := (abs_le.mp herr_abs).2
    linarith
  have hprod_nn : 0 ≤ √(1 - x) * genFReal A x := mul_nonneg (Real.sqrt_nonneg _) hF_nonneg
  exact ⟨(sq_le_sq₀ (by positivity) hprod_nn).mp hlow,
    (sq_le_sq₀ hprod_nn (by positivity)).mp hhigh⟩

private lemma delta_r_lower_bound {A : Set ℕ} {c : ℝ} (hc : 0 < c)
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ)) :
    ∃ r₁ : ℝ, 999 / 1000 ≤ r₁ ∧ r₁ < 1 ∧
      ∀ r : ℝ, r₁ ≤ r → r < 1 →
        √c / (30 * √(1 - r)) ≤ ∑' n : ℕ, (aInd A n * (r ^ n - r ^ (2 * n))) ^ 2 := by
  obtain ⟨r₀, hr₀_ge, hr₀_lt, hr₀⟩ := genFReal_sq_near_c hc hE
  set r₁ : ℝ := max (999 / 1000) (1 - (1 - r₀) / 4)
  have hr₁_ge : 999 / 1000 ≤ r₁ := le_max_left _ _
  have hr₁_lt : r₁ < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨r₁, hr₁_ge, hr₁_lt, fun r hr1 hr_lt ↦ ?_⟩
  have hr_ge : 999 / 1000 ≤ r := hr₁_ge.trans hr1
  have hr_pos : 0 < r := by linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have hstep : 1 - r ≤ (1 - r₀) / 4 := by
    have : 1 - (1 - r₀) / 4 ≤ r := (le_max_right _ _).trans hr1
    linarith
  have hr4_ge : r₀ ≤ r ^ 4 := by
    have h1 : 1 - r ^ 4 = (1 - r) * (1 + r + r ^ 2 + r ^ 3) := by ring
    have h2 : 1 + r + r ^ 2 + r ^ 3 ≤ 4 := by
      have : r ^ 2 ≤ 1 := by nlinarith
      have : r ^ 3 ≤ 1 := by nlinarith
      linarith
    have h3 : 1 - r ^ 4 ≤ 4 * (1 - r) := by
      rw [h1]; nlinarith
    linarith
  have hr2_le_r : r ^ 2 ≤ r := by nlinarith
  have hr3_le_r2 : r ^ 3 ≤ r ^ 2 := by nlinarith
  have hr4_le_r3 : r ^ 4 ≤ r ^ 3 := by
    calc r ^ 4 = r ^ 3 * r := by ring
      _ ≤ r ^ 3 * 1 := mul_le_mul_of_nonneg_left (le_of_lt hr_lt) (by positivity)
      _ = r ^ 3 := mul_one _
  have hr2_ge : r₀ ≤ r ^ 2 := hr4_ge.trans (hr4_le_r3.trans hr3_le_r2)
  have hr3_ge : r₀ ≤ r ^ 3 := hr4_ge.trans hr4_le_r3
  have hr2_lt : r ^ 2 < 1 := lt_of_le_of_lt hr2_le_r hr_lt
  have hr3_lt : r ^ 3 < 1 := lt_of_le_of_lt hr3_le_r2 hr2_lt
  have hr4_lt : r ^ 4 < 1 := lt_of_le_of_lt hr4_le_r3 hr3_lt
  have h2 := hr₀ (r ^ 2) hr2_ge hr2_lt
  have h3 := hr₀ (r ^ 3) hr3_ge hr3_lt
  have h4 := hr₀ (r ^ 4) hr4_ge hr4_lt
  have hsum_id : ∑' n : ℕ, (aInd A n * (r ^ n - r ^ (2 * n))) ^ 2 =
      genFReal A (r ^ 2) - 2 * genFReal A (r ^ 3) + genFReal A (r ^ 4) := by
    have hsumm : ∀ k : ℕ, 1 ≤ k → Summable (fun n : ℕ ↦ aInd A n * (r ^ k) ^ n) := by
      intro k hk
      have hrk0 : 0 ≤ r ^ k := pow_nonneg (le_of_lt hr_pos) k
      have hrk1 : r ^ k < 1 := pow_lt_one₀ (le_of_lt hr_pos) hr_lt (by omega)
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (aInd_nonneg A n) (pow_nonneg hrk0 n))
        (fun n ↦ mul_le_of_le_one_left (pow_nonneg hrk0 n) (aInd_le_one A n))
        (summable_geometric_of_lt_one hrk0 hrk1)
    have hs2 := hsumm 2 (by omega)
    have hs3 := hsumm 3 (by omega)
    have hs4 := hsumm 4 (by omega)
    have hpt : ∀ n : ℕ,
        (aInd A n * (r ^ n - r ^ (2 * n))) ^ 2 =
          aInd A n * (r ^ 2) ^ n - 2 * (aInd A n * (r ^ 3) ^ n) + aInd A n * (r ^ 4) ^ n := by
      intro n
      rw [mul_pow, aInd_sq]
      have hp2 : (r ^ n) ^ 2 = (r ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
      have hp3 : r ^ n * r ^ (2 * n) = (r ^ 3) ^ n := by
        rw [← pow_add, show n + 2 * n = 3 * n by omega, pow_mul]
      have hp4 : (r ^ (2 * n)) ^ 2 = (r ^ 4) ^ n := by
        rw [← pow_mul, show 2 * n * 2 = 4 * n by omega, pow_mul]
      calc
        aInd A n * (r ^ n - r ^ (2 * n)) ^ 2
            = aInd A n * ((r ^ n) ^ 2 - 2 * (r ^ n * r ^ (2 * n)) + (r ^ (2 * n)) ^ 2) := by ring
        _ = aInd A n * ((r ^ 2) ^ n - 2 * (r ^ 3) ^ n + (r ^ 4) ^ n) := by rw [hp2, hp3, hp4]
        _ = aInd A n * (r ^ 2) ^ n - 2 * (aInd A n * (r ^ 3) ^ n) + aInd A n * (r ^ 4) ^ n := by ring
    simp_rw [hpt]
    rw [Summable.tsum_add (hs2.sub (hs3.mul_left 2)) hs4,
      Summable.tsum_sub hs2 (hs3.mul_left 2), tsum_mul_left]
    rfl
  rw [hsum_id]
  have hF2 : (703 / 1000) * √c / √(1 - r) ≤ genFReal A (r ^ 2) := by
    have hden : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
    have hsqrt_le : √(1 - r ^ 2) ≤ √2 * √(1 - r) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hden
    have hnum : (703 / 1000 : ℝ) * √2 ≤ 995 / 1000 := by
      have hsq : ((703 / 1000 : ℝ) * √2) ^ 2 ≤ (995 / 1000 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
    have hF2_nn : 0 ≤ genFReal A (r ^ 2) :=
      tsum_nonneg fun n ↦ mul_nonneg (aInd_nonneg A n) (pow_nonneg (sq_nonneg r) n)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr h1r)]
    have hstep1 : √(1 - r ^ 2) * genFReal A (r ^ 2) ≤ √2 * (√(1 - r) * genFReal A (r ^ 2)) := by
      calc
        √(1 - r ^ 2) * genFReal A (r ^ 2)
            ≤ (√2 * √(1 - r)) * genFReal A (r ^ 2) := mul_le_mul_of_nonneg_right hsqrt_le hF2_nn
        _ = √2 * (√(1 - r) * genFReal A (r ^ 2)) := mul_assoc _ _ _
    have hstep2 : √2 * ((703 / 1000) * √c) ≤ √2 * (√(1 - r) * genFReal A (r ^ 2)) := by
      calc
        √2 * ((703 / 1000) * √c) = ((703 / 1000) * √2) * √c := by ring
        _ ≤ (995 / 1000) * √c := mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg c)
        _ ≤ √(1 - r ^ 2) * genFReal A (r ^ 2) := h2.1
        _ ≤ √2 * (√(1 - r) * genFReal A (r ^ 2)) := hstep1
    have hle := le_of_mul_le_mul_left hstep2 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    linarith
  have hF4 : (4975 / 10000) * √c / √(1 - r) ≤ genFReal A (r ^ 4) := by
    have hden : 1 - r ^ 4 ≤ 4 * (1 - r) := by
      have : 1 - r ^ 4 = (1 - r) * (1 + r + r ^ 2 + r ^ 3) := by ring
      have : 1 + r + r ^ 2 + r ^ 3 ≤ 4 := by
        have : r ^ 2 ≤ 1 := by nlinarith
        have : r ^ 3 ≤ 1 := by nlinarith
        linarith
      nlinarith
    have hsqrt_le : √(1 - r ^ 4) ≤ 2 * √(1 - r) := by
      have h4eq : (4 : ℝ) * (1 - r) = (2 * √(1 - r)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt h1r)]; ring
      have : √(1 - r ^ 4) ≤ √((2 * √(1 - r)) ^ 2) := by
        rw [← h4eq]; exact Real.sqrt_le_sqrt hden
      rwa [Real.sqrt_sq (by positivity)] at this
    have hF4_nn : 0 ≤ genFReal A (r ^ 4) :=
      tsum_nonneg fun n ↦ mul_nonneg (aInd_nonneg A n) (pow_nonneg (by positivity) n)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr h1r)]
    have hstep1 : √(1 - r ^ 4) * genFReal A (r ^ 4) ≤ 2 * (√(1 - r) * genFReal A (r ^ 4)) := by
      calc
        √(1 - r ^ 4) * genFReal A (r ^ 4)
            ≤ (2 * √(1 - r)) * genFReal A (r ^ 4) := mul_le_mul_of_nonneg_right hsqrt_le hF4_nn
        _ = 2 * (√(1 - r) * genFReal A (r ^ 4)) := mul_assoc _ _ _
    linarith [h4.1]
  have hF3 : 2 * genFReal A (r ^ 3) ≤ (1163 / 1000) * √c / √(1 - r) := by
    have hden : (299 / 100) * (1 - r) ≤ 1 - r ^ 3 := by
      have h1 : 1 - r ^ 3 = (1 - r) * (1 + r + r ^ 2) := by ring
      have h2 : 299 / 100 ≤ 1 + r + r ^ 2 := by nlinarith
      rw [h1]; exact mul_le_mul_of_nonneg_left h2 (le_of_lt h1r) |> fun h ↦ by linarith
    have hsqrt_ge : √(299 / 100) * √(1 - r) ≤ √(1 - r ^ 3) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hden
    have hnum : 2 * (1005 / 1000 : ℝ) ≤ (1163 / 1000) * √(299 / 100) := by
      have hsq : (2 * (1005 / 1000 : ℝ)) ^ 2 ≤ ((1163 / 1000 : ℝ) * √(299 / 100)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact (sq_le_sq₀ (by norm_num) (by positivity)).mp hsq
    have hF3_nn : 0 ≤ genFReal A (r ^ 3) :=
      tsum_nonneg fun n ↦ mul_nonneg (aInd_nonneg A n) (pow_nonneg (by positivity) n)
    rw [le_div_iff₀ (Real.sqrt_pos.mpr h1r)]
    have hstep1 : √(299 / 100) * (2 * genFReal A (r ^ 3) * √(1 - r)) ≤
        2 * (√(1 - r ^ 3) * genFReal A (r ^ 3)) := by
      calc
        √(299 / 100) * (2 * genFReal A (r ^ 3) * √(1 - r))
            = 2 * ((√(299 / 100) * √(1 - r)) * genFReal A (r ^ 3)) := by ring
        _ ≤ 2 * (√(1 - r ^ 3) * genFReal A (r ^ 3)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_ge hF3_nn) (by norm_num)
    have hstep2 : √(299 / 100) * (2 * genFReal A (r ^ 3) * √(1 - r)) ≤
        √(299 / 100) * ((1163 / 1000) * √c) := by
      calc
        √(299 / 100) * (2 * genFReal A (r ^ 3) * √(1 - r))
            ≤ 2 * ((1005 / 1000) * √c) := hstep1.trans (mul_le_mul_of_nonneg_left h3.2 (by norm_num))
        _ = (2 * (1005 / 1000)) * √c := by ring
        _ ≤ ((1163 / 1000) * √(299 / 100)) * √c := mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg c)
        _ = √(299 / 100) * ((1163 / 1000) * √c) := by ring
    exact le_of_mul_le_mul_left hstep2 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 299 / 100))
  have hcomb : √c / (30 * √(1 - r)) ≤
      (703 / 1000) * √c / √(1 - r) - (1163 / 1000) * √c / √(1 - r) +
        (4975 / 10000) * √c / √(1 - r) := by
    have h0 : 0 ≤ √c / √(1 - r) := div_nonneg (Real.sqrt_nonneg c) (Real.sqrt_nonneg _)
    have hrew : √c / (30 * √(1 - r)) = (1 / 30) * (√c / √(1 - r)) := by ring
    have hrew2 : (703 / 1000) * √c / √(1 - r) - (1163 / 1000) * √c / √(1 - r) +
        (4975 / 10000) * √c / √(1 - r) = (375 / 10000) * (√c / √(1 - r)) := by ring
    rw [hrew, hrew2]
    linarith
  linarith

private lemma polyPFin_formula {A : Set ℕ} {c : ℝ} {r : ℝ} (M : ℕ) (θ : ℝ) :
    polyPFin A c r M θ =
      ∑ m ∈ range M, ∑ n ∈ range M,
        (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1)) * (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1)) *
          ((r ^ (m + n + 1) - (r ^ 2) ^ (m + n + 1)) / ((m + n + 1 : ℕ) : ℝ)) *
          Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) := by
  unfold polyPFin
  have hnorm : ∀ s : ℝ,
      ‖genHFin A c M s θ‖ ^ 2 =
        ∑ m ∈ range M, ∑ n ∈ range M,
          (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1) * s ^ m) *
          (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) * s ^ n) *
          Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) := by
    intro s
    have hfactor : genHFin A c M s θ =
        exp (I * (θ : ℂ)) * ∑ n ∈ range M,
          ((((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) * s ^ n : ℝ) : ℂ) * exp (I * (n : ℂ) * (θ : ℂ)) := by
      unfold genHFin
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hexp : exp (I * (θ : ℂ)) * exp (I * (n : ℂ) * (θ : ℂ)) =
          exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) : ℂ) * (s : ℂ) ^ n *
            exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))
            = (((((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) * s ^ n : ℝ) : ℂ)) *
                (exp (I * (θ : ℂ)) * exp (I * (n : ℂ) * (θ : ℂ))) := by rw [hexp]; push_cast; ring
        _ = exp (I * (θ : ℂ)) *
              (((((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) * s ^ n : ℝ) : ℂ) *
                exp (I * (n : ℂ) * (θ : ℂ))) := by ring
    rw [hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact norm_finset_sum_exp_sq M (fun n ↦ ((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) * s ^ n) θ
  simp_rw [hnorm]
  rw [intervalIntegral_finset_sum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hrew : (fun s : ℝ ↦
          (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1) * s ^ m) *
          (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) * s ^ n) *
          Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) =
          fun s ↦ ((((m + 1 : ℕ) : ℝ) * errFun A c (m + 1)) *
            (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1)) *
            Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) * s ^ (m + n) := by
        ext s; rw [pow_add]; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
      push_cast; ring
    · intro n _
      exact (((continuous_const.mul (continuous_pow m)).mul
        (continuous_const.mul (continuous_pow n))).mul continuous_const).intervalIntegrable _ _
  · intro m _
    exact (continuous_finsetSum _ fun n _ ↦
      ((continuous_const.mul (continuous_pow m)).mul
        (continuous_const.mul (continuous_pow n))).mul continuous_const).intervalIntegrable _ _

private lemma tendstoUniformly_polyPFin {A : Set ℕ} {c : ℝ}
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformly (polyPFin A c r) (polyP A c r) atTop := by
  have hsH := summable_genH_coeff hE hr0 hr1
  set u : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * |errFun A c (n + 1)| * r ^ n
  set C : ℝ := ∑' n : ℕ, u n
  have hC0 : 0 ≤ C := tsum_nonneg fun n ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (pow_nonneg hr0 n)
  have hr2_le : r ^ 2 ≤ r := by nlinarith
  have hterm_le : ∀ (n : ℕ) (s θ : ℝ), s ∈ Set.Icc (r ^ 2) r →
      ‖(((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) : ℂ) * (s : ℂ) ^ n *
        exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))‖ ≤ u n := by
    intro n s θ hs
    have hs0 : 0 ≤ s := (sq_nonneg r).trans hs.1
    rw [norm_mul, norm_mul, norm_exp_I_nat_mul (n + 1) θ, mul_one, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hs0]
    have hcoeff : ‖(((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) : ℂ)‖ =
        ((n + 1 : ℕ) : ℝ) * |errFun A c (n + 1)| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs.2 n)
      (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  have hH_cont : ∀ θ : ℝ, ContinuousOn (fun s ↦ genH A c s θ) (Set.Icc (r ^ 2) r) := by
    intro θ
    refine continuousOn_tsum (fun n ↦ ?_) hsH (fun n s hs ↦ hterm_le n s θ hs)
    exact ((continuous_const.mul ((Complex.continuous_ofReal.pow n))).mul
      continuous_const).continuousOn
  have hHfin_cont : ∀ M θ, ContinuousOn (fun s ↦ genHFin A c M s θ) (Set.Icc (r ^ 2) r) := by
    intro M θ
    refine continuousOn_finsetSum _ fun n _ ↦ ?_
    exact ((continuous_const.mul ((Complex.continuous_ofReal.pow n))).mul
      continuous_const).continuousOn
  have htail_zero : Tendsto (fun M : ℕ ↦ (r - r ^ 2) * (2 * C * ∑' k : ℕ, u (k + M)))
      atTop (𝓝 0) := by
    simpa using (tendsto_tsum_nat_add_zero hsH).const_mul (2 * C) |>.const_mul (r - r ^ 2)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [htail_zero.eventually (gt_mem_nhds hε)] with M hM θ
  rw [Real.dist_eq, abs_sub_comm]
  unfold polyP polyPFin
  have hi1 : IntervalIntegrable (fun s ↦ ‖genHFin A c M s θ‖ ^ 2) volume (r ^ 2) r :=
    ((hHfin_cont M θ).norm.pow 2).intervalIntegrable_of_Icc hr2_le
  have hi2 : IntervalIntegrable (fun s ↦ ‖genH A c s θ‖ ^ 2) volume (r ^ 2) r :=
    ((hH_cont θ).norm.pow 2).intervalIntegrable_of_Icc hr2_le
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hpt : ∀ s ∈ Set.uIoc (r ^ 2) r,
      ‖‖genHFin A c M s θ‖ ^ 2 - ‖genH A c s θ‖ ^ 2‖ ≤ 2 * C * ∑' k : ℕ, u (k + M) := by
    intro s hs
    rw [Set.uIoc_of_le hr2_le] at hs
    have hs_icc : s ∈ Set.Icc (r ^ 2) r := ⟨le_of_lt hs.1, hs.2⟩
    have hnorm_sum : Summable (fun n : ℕ ↦
        ‖(((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) : ℂ) * (s : ℂ) ^ n *
          exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hterm_le n s θ hs_icc) hsH
    have hsum_s : Summable (fun n : ℕ ↦
        (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) : ℂ) * (s : ℂ) ^ n *
          exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))) := hnorm_sum.of_norm
    have hH_le : ‖genH A c s θ‖ ≤ C :=
      (norm_tsum_le_tsum_norm hnorm_sum).trans
        (Summable.tsum_le_tsum (fun n ↦ hterm_le n s θ hs_icc) hnorm_sum hsH)
    have hHfin_le : ‖genHFin A c M s θ‖ ≤ C :=
      (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun n _ ↦ hterm_le n s θ hs_icc).trans
          (hsH.sum_le_tsum (range M) fun n _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (pow_nonneg hr0 n))
    have hdiff : ‖genH A c s θ - genHFin A c M s θ‖ ≤ ∑' k : ℕ, u (k + M) := by
      have hsp := hsum_s.sum_add_tsum_nat_add M
      have heq : genH A c s θ - genHFin A c M s θ =
          ∑' k : ℕ, (((k + M + 1 : ℕ) : ℝ) * errFun A c (k + M + 1) : ℂ) * (s : ℂ) ^ (k + M) *
            exp (I * ((k + M + 1 : ℕ) : ℂ) * (θ : ℂ)) :=
        sub_eq_of_eq_add' hsp.symm
      rw [heq]
      have ht_norm : Summable (fun k : ℕ ↦
          ‖(((k + M + 1 : ℕ) : ℝ) * errFun A c (k + M + 1) : ℂ) * (s : ℂ) ^ (k + M) *
            exp (I * ((k + M + 1 : ℕ) : ℂ) * (θ : ℂ))‖) :=
        (summable_nat_add_iff M).mpr hnorm_sum
      exact (norm_tsum_le_tsum_norm ht_norm).trans
        (Summable.tsum_le_tsum (fun k ↦ hterm_le (k + M) s θ hs_icc) ht_norm
          ((summable_nat_add_iff M).mpr hsH))
    rw [Real.norm_eq_abs]
    have hfac : ‖genHFin A c M s θ‖ ^ 2 - ‖genH A c s θ‖ ^ 2 =
        (‖genHFin A c M s θ‖ - ‖genH A c s θ‖) * (‖genHFin A c M s θ‖ + ‖genH A c s θ‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : |‖genHFin A c M s θ‖ - ‖genH A c s θ‖| ≤ ∑' k : ℕ, u (k + M) := by
      calc
        |‖genHFin A c M s θ‖ - ‖genH A c s θ‖| = |‖genH A c s θ‖ - ‖genHFin A c M s θ‖| :=
          abs_sub_comm _ _
        _ ≤ ‖genH A c s θ - genHFin A c M s θ‖ := abs_norm_sub_norm_le _ _
        _ ≤ ∑' k : ℕ, u (k + M) := hdiff
    have h2 : ‖genHFin A c M s θ‖ + ‖genH A c s θ‖ ≤ 2 * C := by linarith
    have hu_nn : 0 ≤ ∑' k : ℕ, u (k + M) :=
      tsum_nonneg fun k ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (pow_nonneg hr0 _)
    calc
      |‖genHFin A c M s θ‖ - ‖genH A c s θ‖| * (‖genHFin A c M s θ‖ + ‖genH A c s θ‖)
          ≤ (∑' k : ℕ, u (k + M)) * (2 * C) :=
            mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) hu_nn
      _ = 2 * C * ∑' k : ℕ, u (k + M) := mul_comm _ _
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr2_le)] at hbound
  linarith

private lemma continuous_polyP {A : Set ℕ} {c : ℝ}
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (polyP A c r) := by
  have hunif := tendstoUniformly_polyPFin hE hr0 hr1
  have hcont : ∀ M : ℕ, Continuous (polyPFin A c r M) := fun M ↦ by
    have hfun : polyPFin A c r M = fun θ : ℝ ↦
        ∑ m ∈ range M, ∑ n ∈ range M,
          (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1)) * (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1)) *
            ((r ^ (m + n + 1) - (r ^ 2) ^ (m + n + 1)) / ((m + n + 1 : ℕ) : ℝ)) *
            Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) := by
      ext θ; exact polyPFin_formula M θ
    rw [hfun]
    exact continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun n _ ↦
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  exact hunif.continuous (Eventually.of_forall hcont).frequently

private lemma genG_mul_exp_eq (A : Set ℕ) (c r θ : ℝ) :
    genG A c ((r : ℂ) * exp (I * (θ : ℂ))) =
      ∑' n : ℕ, ((errFun A c n * r ^ n : ℝ) : ℂ) * exp (I * (n : ℂ) * (θ : ℂ)) := by
  unfold genG
  congr 1; ext n
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast; ring_nf

private lemma continuous_boundB {A : Set ℕ} {c : ℝ}
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (boundB A c r) := by
  unfold boundB
  have hG_cont : Continuous (fun θ : ℝ ↦ genG A c ((r : ℂ) * exp (I * (θ : ℂ)))) := by
    have heq : (fun θ : ℝ ↦ genG A c ((r : ℂ) * exp (I * (θ : ℂ)))) =
        fun θ : ℝ ↦ ∑' n : ℕ, ((errFun A c n * r ^ n : ℝ) : ℂ) * exp (I * (n : ℂ) * (θ : ℂ)) := by
      ext θ; exact genG_mul_exp_eq A c r θ
    rw [heq]
    have hs : Summable (fun n : ℕ ↦ |errFun A c n * r ^ n|) := by
      have := summable_errFun_mul_pow hE hr0 hr1
      simpa [abs_mul, abs_of_nonneg (pow_nonneg hr0 _)] using this
    exact continuous_tsum_exp hs
  exact hG_cont.norm.add (continuous_const.mul (continuous_polyP hE hr0 hr1).sqrt)

private lemma norm_genG_le_boundB {A : Set ℕ} {c : ℝ}
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ))
    {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ht0 : r ^ 2 ≤ t) (ht1 : t ≤ r) (θ : ℝ) :
    ‖genG A c ((t : ℂ) * exp (I * (θ : ℂ)))‖ ≤ boundB A c r θ := by
  unfold boundB
  have htri : ‖genG A c ((t : ℂ) * exp (I * (θ : ℂ)))‖ ≤
      ‖genG A c ((r : ℂ) * exp (I * (θ : ℂ)))‖ +
        ‖genG A c ((r : ℂ) * exp (I * (θ : ℂ))) - genG A c ((t : ℂ) * exp (I * (θ : ℂ)))‖ := by
    have h1 := norm_sub_le (genG A c ((r : ℂ) * exp (I * (θ : ℂ))))
      (genG A c ((r : ℂ) * exp (I * (θ : ℂ))) - genG A c ((t : ℂ) * exp (I * (θ : ℂ))))
    simpa [sub_sub_cancel] using h1
  refine htri.trans (add_le_add le_rfl ?_)
  have ht_nn : 0 ≤ t := (sq_nonneg r).trans ht0
  have ht_lt : t < 1 := lt_of_le_of_lt ht1 hr1
  have hr2_le : r ^ 2 ≤ r := by nlinarith
  set Gfin : ℕ → ℝ → ℂ := fun M s ↦
    ∑ n ∈ range (M + 1), (errFun A c n : ℂ) * ((s : ℂ) * exp (I * (θ : ℂ))) ^ n
  have hfin_le : ∀ M : ℕ,
      ‖Gfin M r - Gfin M t‖ ≤ √(r - r ^ 2) * √(polyPFin A c r M θ) := by
    intro M
    have hsub : Gfin M r - Gfin M t = ∫ s in t..r, genHFin A c M s θ := by
      have h1 : Gfin M r - Gfin M t =
          ∑ n ∈ range M,
            (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) : ℂ) * exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) *
              (((∫ s in t..r, s ^ n : ℝ) : ℂ)) := by
        simp only [Gfin, Finset.sum_range_succ', pow_zero, mul_one, add_sub_add_right_eq_sub]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul]
        have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        push_cast
        field_simp [hn1]
      rw [h1]
      unfold genHFin
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hrew : (fun s : ℝ ↦
            (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) : ℂ) * (s : ℂ) ^ n *
              exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))) =
            fun s ↦ ((((n + 1 : ℕ) : ℝ) * errFun A c (n + 1) : ℂ) *
              exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))) * ((s ^ n : ℝ) : ℂ) := by
          ext s; push_cast; ring
        rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      · intro n _
        exact ((continuous_const.mul (Complex.continuous_ofReal.pow n)).mul
          continuous_const).intervalIntegrable _ _
    rw [hsub]
    have hnorm_le : ‖∫ s in t..r, genHFin A c M s θ‖ ≤ ∫ s in (r ^ 2)..r, ‖genHFin A c M s θ‖ := by
      have h1 : ‖∫ s in t..r, genHFin A c M s θ‖ ≤ ∫ s in t..r, ‖genHFin A c M s θ‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht1
      have hcont : Continuous (fun s ↦ ‖genHFin A c M s θ‖) :=
        (continuous_finsetSum _ fun n _ ↦
          (continuous_const.mul (Complex.continuous_ofReal.pow n)).mul continuous_const).norm
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (r ^ 2) t)
        (hcont.intervalIntegrable (μ := volume) t r)
      have hnn : 0 ≤ ∫ s in (r ^ 2)..t, ‖genHFin A c M s θ‖ :=
        intervalIntegral.integral_nonneg ht0 fun _ _ ↦ norm_nonneg _
      linarith
    have hcs : (∫ s in (r ^ 2)..r, ‖genHFin A c M s θ‖) ^ 2 ≤
        (r - r ^ 2) * polyPFin A c r M θ := by
      have hcont : ContinuousOn (fun s ↦ ‖genHFin A c M s θ‖) (Set.Icc (r ^ 2) r) :=
        (continuous_finsetSum _ fun n _ ↦
          (continuous_const.mul (Complex.continuous_ofReal.pow n)).mul
            continuous_const).norm.continuousOn
      have h := intervalIntegral_cauchy_schwarz hr2_le continuousOn_const (f := fun _ ↦ (1 : ℝ)) hcont
      simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
      exact h
    have hI_nn : 0 ≤ ∫ s in (r ^ 2)..r, ‖genHFin A c M s θ‖ :=
      intervalIntegral.integral_nonneg hr2_le fun _ _ ↦ norm_nonneg _
    have hP_nn : 0 ≤ polyPFin A c r M θ :=
      intervalIntegral.integral_nonneg hr2_le fun _ _ ↦ sq_nonneg _
    have hsq_rhs : (√(r - r ^ 2) * √(polyPFin A c r M θ)) ^ 2 =
        (r - r ^ 2) * polyPFin A c r M θ := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr2_le), Real.sq_sqrt hP_nn]
    have hle_sqrt : ∫ s in (r ^ 2)..r, ‖genHFin A c M s θ‖ ≤
        √(r - r ^ 2) * √(polyPFin A c r M θ) :=
      (sq_le_sq₀ hI_nn (by positivity)).mp (hcs.trans (le_of_eq hsq_rhs.symm))
    exact hnorm_le.trans hle_sqrt
  have hsum_G : ∀ s : ℝ, 0 ≤ s → s < 1 →
      Summable (fun n : ℕ ↦ (errFun A c n : ℂ) * ((s : ℂ) * exp (I * (θ : ℂ))) ^ n) := by
    intro s hs0 hs1
    refine Summable.of_norm ?_
    have heq : (fun n : ℕ ↦ ‖(errFun A c n : ℂ) * ((s : ℂ) * exp (I * (θ : ℂ))) ^ n‖) =
        fun n ↦ |errFun A c n| * s ^ n := by
      ext n
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hs0, Complex.norm_exp_I_mul_ofReal, mul_one]
    rw [heq]
    exact summable_errFun_mul_pow hE hs0 hs1
  have htL : Tendsto (fun M : ℕ ↦ ‖Gfin M r - Gfin M t‖) atTop
      (𝓝 ‖genG A c ((r : ℂ) * exp (I * (θ : ℂ))) - genG A c ((t : ℂ) * exp (I * (θ : ℂ)))‖) := by
    have h1 : Tendsto (fun M ↦ Gfin M r) atTop (𝓝 (genG A c ((r : ℂ) * exp (I * (θ : ℂ))))) :=
      ((hsum_G r hr0 hr1).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun M ↦ Gfin M t) atTop (𝓝 (genG A c ((t : ℂ) * exp (I * (θ : ℂ))))) :=
      ((hsum_G t ht_nn ht_lt).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    exact (h1.sub h2).norm
  have htR : Tendsto (fun M : ℕ ↦ √(r - r ^ 2) * √(polyPFin A c r M θ)) atTop
      (𝓝 (√(r - r ^ 2) * √(polyP A c r θ))) := by
    have hP := (tendstoUniformly_polyPFin hE hr0 hr1).tendsto_at θ
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp hP).const_mul _
  exact le_of_tendsto_of_tendsto htL htR (Eventually.of_forall hfin_le)

private lemma integral_boundB_sq_le {A : Set ℕ} {c : ℝ}
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (errFun A c n) ^ 2 * r ^ (2 * n)) ∧
    Summable (fun n : ℕ ↦ (n : ℝ) * (errFun A c n) ^ 2 * r ^ (2 * n)) ∧
    ∫ θ in (-Real.pi)..Real.pi, (boundB A c r θ) ^ 2 ≤
      4 * Real.pi * ((∑' n : ℕ, (errFun A c n) ^ 2 * r ^ (2 * n)) +
        (1 - r) * (∑' n : ℕ, (n : ℝ) * (errFun A c n) ^ 2 * r ^ (2 * n))) := by
  have hr_nn : 0 ≤ r := le_of_lt hr0
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have ⟨hs_sqrt, _⟩ := tsum_sqrt_mul_pow_le hr2_nn hr2_lt
  have ⟨hs_nsqrt, _⟩ := tsum_nat_mul_sqrt_mul_pow_le hr2_nn hr2_lt
  obtain ⟨N₀, hN₀⟩ := errFun_sq_le_eps_sqrt hE zero_lt_one
  have hsE2 : Summable (fun n : ℕ ↦ (errFun A c n) ^ 2 * r ^ (2 * n)) := by
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_nat_add_iff N₀).mpr hs_sqrt)
    have h1 := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have hp : r ^ (2 * (k + N₀)) = (r ^ 2) ^ (k + N₀) := pow_mul r 2 (k + N₀)
    rw [hp]; nlinarith [pow_nonneg hr2_nn (k + N₀)]
  have hsNE2 : Summable (fun n : ℕ ↦ (n : ℝ) * (errFun A c n) ^ 2 * r ^ (2 * n)) := by
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_nat_add_iff N₀).mpr hs_nsqrt)
    have h1 := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have hp : r ^ (2 * (k + N₀)) = (r ^ 2) ^ (k + N₀) := pow_mul r 2 (k + N₀)
    rw [hp]
    have hnn : 0 ≤ ((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr2_nn _)
    nlinarith
  refine ⟨hsE2, hsNE2, ?_⟩
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hr2_le : r ^ 2 ≤ r := by nlinarith
  have hG_parseval : ∫ θ in (-Real.pi)..Real.pi, ‖genG A c ((r : ℂ) * exp (I * (θ : ℂ)))‖ ^ 2 =
      2 * Real.pi * ∑' n : ℕ, (errFun A c n) ^ 2 * r ^ (2 * n) := by
    simp_rw [genG_mul_exp_eq]
    have hsum_abs : Summable (fun n : ℕ ↦ |errFun A c n * r ^ n|) := by
      simpa [abs_mul, abs_of_nonneg (pow_nonneg hr_nn _)] using summable_errFun_mul_pow hE hr_nn hr1
    rw [parseval_tsum_exp hsum_abs]
    congr 1; congr 1; ext n
    rw [mul_pow, ← pow_mul, mul_comm n 2]
  have hP_int : ∫ θ in (-Real.pi)..Real.pi, polyP A c r θ ≤
      (2 * Real.pi / r) * ∑' n : ℕ, (n : ℝ) * (errFun A c n) ^ 2 * r ^ (2 * n) := by
    have hfin_int : ∀ M : ℕ,
        ∫ θ in (-Real.pi)..Real.pi, polyPFin A c r M θ ≤
          (2 * Real.pi / r) * ∑' n : ℕ, (n : ℝ) * (errFun A c n) ^ 2 * r ^ (2 * n) := by
      intro M
      simp_rw [polyPFin_formula]
      rw [intervalIntegral_finset_sum]
      · have hdiag_sum :
            ∑ m ∈ range M, ∫ θ in (-Real.pi)..Real.pi, ∑ n ∈ range M,
              (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1)) *
                (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1)) *
                ((r ^ (m + n + 1) - (r ^ 2) ^ (m + n + 1)) / ((m + n + 1 : ℕ) : ℝ)) *
                Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) =
            ∑ m ∈ range M,
              2 * Real.pi * (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1)) ^ 2 *
                ((r ^ (2 * m + 1) - (r ^ 2) ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [intervalIntegral_finset_sum]
          · have hinner : ∀ n ∈ range M,
                ∫ θ in (-Real.pi)..Real.pi,
                  (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1)) *
                    (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1)) *
                    ((r ^ (m + n + 1) - (r ^ 2) ^ (m + n + 1)) / ((m + n + 1 : ℕ) : ℝ)) *
                    Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) =
                if n = m then
                  2 * Real.pi * (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1)) ^ 2 *
                    ((r ^ (2 * m + 1) - (r ^ 2) ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ))
                else 0 := by
              intro n _
              rw [intervalIntegral.integral_const_mul, integral_cos_neg_pi_pi ((m : ℤ) - (n : ℤ))]
              split_ifs with h1 h2 h2
              · rw [h2]; have h2m : m + m + 1 = 2 * m + 1 := by omega
                rw [h2m]; ring
              · exfalso; apply h2; omega
              · exfalso; apply h1; omega
              · simp
            rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (range M) m]
            simp [hm]
          · intro n _
            exact (continuous_const.mul (Real.continuous_cos.comp
              (continuous_const.mul continuous_id))).intervalIntegrable _ _
        rw [hdiag_sum]
        have hterm_le : ∀ m : ℕ,
            2 * Real.pi * (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1)) ^ 2 *
              ((r ^ (2 * m + 1) - (r ^ 2) ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ)) ≤
            (2 * Real.pi / r) * (((m + 1 : ℕ) : ℝ) * (errFun A c (m + 1)) ^ 2 *
              r ^ (2 * (m + 1))) := by
          intro m
          have hnum : r ^ (2 * m + 1) - (r ^ 2) ^ (2 * m + 1) ≤ r ^ (2 * m + 1) := by
            linarith [pow_nonneg hr2_nn (2 * m + 1)]
          have hden : ((m + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m + 1 ≤ 2 * m + 1)
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
          have hfrac : (r ^ (2 * m + 1) - (r ^ 2) ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ) ≤
              r ^ (2 * m + 1) / ((m + 1 : ℕ) : ℝ) := by
            calc
              (r ^ (2 * m + 1) - (r ^ 2) ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ)
                  ≤ r ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) :=
                    div_le_div_of_nonneg_right hnum (by positivity)
              _ ≤ r ^ (2 * m + 1) / ((m + 1 : ℕ) : ℝ) :=
                    div_le_div_of_nonneg_left (pow_nonneg hr_nn _) hm1_pos hden
          have hpow_r : r ^ (2 * (m + 1)) = r ^ (2 * m + 1) * r := by
            rw [← pow_succ]; congr 1
          calc
            2 * Real.pi * (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1)) ^ 2 *
                ((r ^ (2 * m + 1) - (r ^ 2) ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ))
                ≤ 2 * Real.pi * (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1)) ^ 2 *
                    (r ^ (2 * m + 1) / ((m + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hfrac (by positivity)
            _ = (2 * Real.pi / r) * (((m + 1 : ℕ) : ℝ) * (errFun A c (m + 1)) ^ 2 *
                  r ^ (2 * (m + 1))) := by
                  rw [hpow_r]; field_simp [ne_of_gt hr0, ne_of_gt hm1_pos]
        calc
          ∑ m ∈ range M, 2 * Real.pi * (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1)) ^ 2 *
              ((r ^ (2 * m + 1) - (r ^ 2) ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ))
              ≤ ∑ m ∈ range M, (2 * Real.pi / r) * (((m + 1 : ℕ) : ℝ) *
                  (errFun A c (m + 1)) ^ 2 * r ^ (2 * (m + 1))) :=
                Finset.sum_le_sum fun m _ ↦ hterm_le m
          _ = (2 * Real.pi / r) * ∑ m ∈ range M,
                (((m + 1 : ℕ) : ℝ) * (errFun A c (m + 1)) ^ 2 * r ^ (2 * (m + 1))) := by
                rw [← Finset.mul_sum]
          _ = (2 * Real.pi / r) * ∑ n ∈ range (M + 1),
                ((n : ℝ) * (errFun A c n) ^ 2 * r ^ (2 * n)) := by
                rw [Finset.sum_range_succ']; simp
          _ ≤ (2 * Real.pi / r) * ∑' n : ℕ, (n : ℝ) * (errFun A c n) ^ 2 * r ^ (2 * n) :=
                mul_le_mul_of_nonneg_left
                  (hsNE2.sum_le_tsum (range (M + 1)) fun _ _ ↦ by positivity) (by positivity)
      · intro m _
        exact (continuous_finsetSum _ fun n _ ↦ continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have ht_int : Tendsto (fun M : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, polyPFin A c r M θ)
        atTop (𝓝 (∫ θ in (-Real.pi)..Real.pi, polyP A c r θ)) := by
      have hunif := tendstoUniformly_polyPFin hE hr_nn hr1
      rw [Metric.tendsto_atTop]
      intro ε hε
      rw [Metric.tendstoUniformly_iff] at hunif
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hunif (ε / (4 * Real.pi)) (by positivity))
      refine ⟨M₀, fun M hM ↦ ?_⟩
      have hi1 : IntervalIntegrable (polyPFin A c r M) volume (-Real.pi) Real.pi := by
        have hfun : polyPFin A c r M = fun θ : ℝ ↦
            ∑ m ∈ range M, ∑ n ∈ range M,
              (((m + 1 : ℕ) : ℝ) * errFun A c (m + 1)) * (((n + 1 : ℕ) : ℝ) * errFun A c (n + 1)) *
                ((r ^ (m + n + 1) - (r ^ 2) ^ (m + n + 1)) / ((m + n + 1 : ℕ) : ℝ)) *
                Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) := by
          ext θ; exact polyPFin_formula M θ
        rw [hfun]
        exact (continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun n _ ↦
          continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (polyP A c r) volume (-Real.pi) Real.pi :=
        (continuous_polyP hE hr_nn hr1).intervalIntegrable _ _
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
      have hpt : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi,
          ‖polyPFin A c r M θ - polyP A c r θ‖ ≤ ε / (4 * Real.pi) := by
        intro θ _
        have := hM₀ M hM θ
        rw [Real.dist_eq, abs_sub_comm] at this
        exact le_of_lt this
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs] at hb
      have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
        rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hb
      have hlt : ε / (4 * Real.pi) * (2 * Real.pi) = ε / 2 := by
        field_simp [ne_of_gt Real.pi_pos]; ring
      linarith
    exact le_of_tendsto ht_int (Eventually.of_forall hfin_int)
  have hpt_B : ∀ θ : ℝ,
      (boundB A c r θ) ^ 2 ≤
        2 * ‖genG A c ((r : ℂ) * exp (I * (θ : ℂ)))‖ ^ 2 + 2 * (r - r ^ 2) * polyP A c r θ := by
    intro θ
    unfold boundB
    have hP_nn : 0 ≤ polyP A c r θ :=
      intervalIntegral.integral_nonneg hr2_le fun _ _ ↦ sq_nonneg _
    have hsq : (√(r - r ^ 2) * √(polyP A c r θ)) ^ 2 = (r - r ^ 2) * polyP A c r θ := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr2_le), Real.sq_sqrt hP_nn]
    nlinarith [sq_nonneg (‖genG A c ((r : ℂ) * exp (I * (θ : ℂ)))‖ - √(r - r ^ 2) * √(polyP A c r θ))]
  have hi_B : IntervalIntegrable (fun θ ↦ (boundB A c r θ) ^ 2) volume (-Real.pi) Real.pi :=
    ((continuous_boundB hE hr_nn hr1).pow 2).intervalIntegrable _ _
  have hG_cont : Continuous (fun θ : ℝ ↦ ‖genG A c ((r : ℂ) * exp (I * (θ : ℂ)))‖ ^ 2) := by
    have hs : Summable (fun n : ℕ ↦ |errFun A c n * r ^ n|) := by
      simpa [abs_mul, abs_of_nonneg (pow_nonneg hr_nn _)] using summable_errFun_mul_pow hE hr_nn hr1
    have heq : (fun θ : ℝ ↦ ‖genG A c ((r : ℂ) * exp (I * (θ : ℂ)))‖ ^ 2) =
        fun θ : ℝ ↦ ‖∑' n : ℕ, ((errFun A c n * r ^ n : ℝ) : ℂ) * exp (I * (n : ℂ) * (θ : ℂ))‖ ^ 2 := by
      ext θ; rw [genG_mul_exp_eq]
    rw [heq]
    exact (continuous_tsum_exp hs).norm.pow 2
  have hi_G : IntervalIntegrable (fun θ ↦ 2 * ‖genG A c ((r : ℂ) * exp (I * (θ : ℂ)))‖ ^ 2)
      volume (-Real.pi) Real.pi := (hG_cont.const_mul 2).intervalIntegrable _ _
  have hi_P : IntervalIntegrable (fun θ ↦ 2 * (r - r ^ 2) * polyP A c r θ)
      volume (-Real.pi) Real.pi :=
    ((continuous_polyP hE hr_nn hr1).const_mul _).intervalIntegrable _ _
  calc
    ∫ θ in (-Real.pi)..Real.pi, (boundB A c r θ) ^ 2
        ≤ ∫ θ in (-Real.pi)..Real.pi,
            (2 * ‖genG A c ((r : ℂ) * exp (I * (θ : ℂ)))‖ ^ 2 + 2 * (r - r ^ 2) * polyP A c r θ) :=
          intervalIntegral.integral_mono_on hpi hi_B (hi_G.add hi_P) fun θ _ ↦ hpt_B θ
    _ = 2 * (∫ θ in (-Real.pi)..Real.pi, ‖genG A c ((r : ℂ) * exp (I * (θ : ℂ)))‖ ^ 2) +
          (2 * (r - r ^ 2)) * (∫ θ in (-Real.pi)..Real.pi, polyP A c r θ) := by
          rw [intervalIntegral.integral_add hi_G hi_P, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
    _ ≤ 2 * (2 * Real.pi * ∑' n : ℕ, (errFun A c n) ^ 2 * r ^ (2 * n)) +
          (2 * (r - r ^ 2)) *
            ((2 * Real.pi / r) * ∑' n : ℕ, (n : ℝ) * (errFun A c n) ^ 2 * r ^ (2 * n)) := by
          rw [hG_parseval]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hP_int (by nlinarith))
    _ = 4 * Real.pi * ((∑' n : ℕ, (errFun A c n) ^ 2 * r ^ (2 * n)) +
          (1 - r) * (∑' n : ℕ, (n : ℝ) * (errFun A c n) ^ 2 * r ^ (2 * n))) := by
          field_simp [ne_of_gt hr0]; ring

private lemma tail_sum_sq_le {e : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {N₀ : ℕ} (hN₀ : ∀ N ≥ N₀, (e N) ^ 2 ≤ ε * √(N : ℝ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsE2 : Summable (fun n : ℕ ↦ (e n) ^ 2 * r ^ (2 * n))) :
    ∑' n : ℕ, (e n) ^ 2 * r ^ (2 * n) ≤
      (∑ n ∈ range N₀, (e n) ^ 2) + ε / ((1 - r) * √(1 - r)) := by
  have hδ_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1r2_ge : 1 - r ≤ 1 - r ^ 2 := by nlinarith
  have h1r2_pos : 0 < 1 - r ^ 2 := lt_of_lt_of_le hδ_pos h1r2_ge
  have hr2_lt : r ^ 2 < 1 := sub_pos.mp h1r2_pos
  have hsp := hsE2.sum_add_tsum_nat_add N₀
  have hhead : ∑ n ∈ range N₀, (e n) ^ 2 * r ^ (2 * n) ≤ ∑ n ∈ range N₀, (e n) ^ 2 :=
    Finset.sum_le_sum fun n _ ↦
      mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1))
  have ⟨hs_sq, hval_sq⟩ := tsum_sqrt_mul_pow_le (sq_nonneg r) hr2_lt
  have htail : ∑' k : ℕ, (e (k + N₀)) ^ 2 * r ^ (2 * (k + N₀)) ≤ ε / ((1 - r) * √(1 - r)) := by
    have hterm : ∀ k : ℕ, (e (k + N₀)) ^ 2 * r ^ (2 * (k + N₀)) ≤
        ε * (√((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀)) := by
      intro k
      have h1 := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      rw [pow_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (sq_nonneg r) _)
    have hs_t : Summable (fun k : ℕ ↦ √((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀)) :=
      (summable_nat_add_iff N₀).mpr hs_sq
    calc
      ∑' k : ℕ, (e (k + N₀)) ^ 2 * r ^ (2 * (k + N₀))
          ≤ ∑' k : ℕ, ε * (√((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀)) :=
            Summable.tsum_le_tsum hterm ((summable_nat_add_iff N₀).mpr hsE2) (hs_t.mul_left ε)
      _ = ε * ∑' k : ℕ, √((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀) := tsum_mul_left
      _ ≤ ε * ∑' n : ℕ, √(n : ℝ) * (r ^ 2) ^ n := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hε)
            have hsp2 := hs_sq.sum_add_tsum_nat_add N₀
            have hnn : 0 ≤ ∑ n ∈ range N₀, √(n : ℝ) * (r ^ 2) ^ n :=
              Finset.sum_nonneg fun n _ ↦ mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (sq_nonneg r) n)
            rw [← hsp2]
            exact le_add_of_nonneg_left hnn
      _ ≤ ε * (1 / ((1 - r ^ 2) * √(1 - r ^ 2))) :=
            mul_le_mul_of_nonneg_left hval_sq (le_of_lt hε)
      _ ≤ ε * (1 / ((1 - r) * √(1 - r))) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hε)
            refine div_le_div_of_nonneg_left zero_le_one (mul_pos hδ_pos (Real.sqrt_pos.mpr hδ_pos)) ?_
            exact mul_le_mul h1r2_ge (Real.sqrt_le_sqrt h1r2_ge)
              (Real.sqrt_nonneg _) (le_of_lt h1r2_pos)
      _ = ε / ((1 - r) * √(1 - r)) := by ring
  rw [← hsp]
  exact add_le_add hhead htail

private lemma tail_sum_nat_sq_le {e : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {N₀ : ℕ} (hN₀ : ∀ N ≥ N₀, (e N) ^ 2 ≤ ε * √(N : ℝ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsNE2 : Summable (fun n : ℕ ↦ (n : ℝ) * (e n) ^ 2 * r ^ (2 * n))) :
    (1 - r) * (∑' n : ℕ, (n : ℝ) * (e n) ^ 2 * r ^ (2 * n)) ≤
      (∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2) + √2 * ε / ((1 - r) * √(1 - r)) := by
  have hδ_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1r2_ge : 1 - r ≤ 1 - r ^ 2 := by nlinarith
  have h1r2_pos : 0 < 1 - r ^ 2 := lt_of_lt_of_le hδ_pos h1r2_ge
  have hr2_lt : r ^ 2 < 1 := sub_pos.mp h1r2_pos
  have hsp := hsNE2.sum_add_tsum_nat_add N₀
  have hhead : (1 - r) * ∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2 * r ^ (2 * n) ≤
      ∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2 := by
    have h1 : ∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2 * r ^ (2 * n) ≤
        ∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2 :=
      Finset.sum_le_sum fun n _ ↦
        mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1))
    have hnn : 0 ≤ ∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hδ_le1 : 1 - r ≤ 1 := by linarith
    calc
      (1 - r) * ∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2 * r ^ (2 * n)
          ≤ (1 - r) * ∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_pos)
      _ ≤ 1 * ∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2 :=
            mul_le_mul_of_nonneg_right hδ_le1 hnn
      _ = ∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2 := one_mul _
  have ⟨hs_nsq, hval_nsq⟩ := tsum_nat_mul_sqrt_mul_pow_le (sq_nonneg r) hr2_lt
  have htail : (1 - r) * ∑' k : ℕ, ((k + N₀ : ℕ) : ℝ) * (e (k + N₀)) ^ 2 * r ^ (2 * (k + N₀)) ≤
      √2 * ε / ((1 - r) * √(1 - r)) := by
    have hterm : ∀ k : ℕ,
        ((k + N₀ : ℕ) : ℝ) * (e (k + N₀)) ^ 2 * r ^ (2 * (k + N₀)) ≤
        ε * (((k + N₀ : ℕ) : ℝ) * √((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀)) := by
      intro k
      have h1 := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      rw [pow_mul]
      have hnn : 0 ≤ ((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀) :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sq_nonneg r) _)
      calc
        ((k + N₀ : ℕ) : ℝ) * (e (k + N₀)) ^ 2 * (r ^ 2) ^ (k + N₀)
            = (e (k + N₀)) ^ 2 * (((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀)) := by ring
        _ ≤ (ε * √((k + N₀ : ℕ) : ℝ)) * (((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀)) :=
              mul_le_mul_of_nonneg_right h1 hnn
        _ = ε * (((k + N₀ : ℕ) : ℝ) * √((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀)) := by ring
    have hs_t : Summable (fun k : ℕ ↦ ((k + N₀ : ℕ) : ℝ) * √((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀)) :=
      (summable_nat_add_iff N₀).mpr hs_nsq
    have hsum_le : ∑' k : ℕ, ((k + N₀ : ℕ) : ℝ) * (e (k + N₀)) ^ 2 * r ^ (2 * (k + N₀)) ≤
        ∑' k : ℕ, ε * (((k + N₀ : ℕ) : ℝ) * √((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀)) :=
      Summable.tsum_le_tsum hterm ((summable_nat_add_iff N₀).mpr hsNE2) (hs_t.mul_left ε)
    calc
      (1 - r) * ∑' k : ℕ, ((k + N₀ : ℕ) : ℝ) * (e (k + N₀)) ^ 2 * r ^ (2 * (k + N₀))
          ≤ (1 - r) * ∑' k : ℕ, ε * (((k + N₀ : ℕ) : ℝ) * √((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀)) :=
            mul_le_mul_of_nonneg_left hsum_le (le_of_lt hδ_pos)
      _ = (1 - r) * (ε * ∑' k : ℕ, ((k + N₀ : ℕ) : ℝ) * √((k + N₀ : ℕ) : ℝ) * (r ^ 2) ^ (k + N₀)) := by
            rw [tsum_mul_left]
      _ ≤ (1 - r) * (ε * ∑' n : ℕ, (n : ℝ) * √(n : ℝ) * (r ^ 2) ^ n) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (le_of_lt hε))
              (le_of_lt hδ_pos)
            have hsp2 := hs_nsq.sum_add_tsum_nat_add N₀
            have hnn : 0 ≤ ∑ n ∈ range N₀, (n : ℝ) * √(n : ℝ) * (r ^ 2) ^ n :=
              Finset.sum_nonneg fun n _ ↦
                mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _))
                  (pow_nonneg (sq_nonneg r) n)
            rw [← hsp2]
            exact le_add_of_nonneg_left hnn
      _ ≤ (1 - r) * (ε * (√2 / ((1 - r ^ 2) ^ 2 * √(1 - r ^ 2)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hval_nsq (le_of_lt hε))
              (le_of_lt hδ_pos)
      _ ≤ (1 - r) * (ε * (√2 / ((1 - r) ^ 2 * √(1 - r)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (le_of_lt hε))
              (le_of_lt hδ_pos)
            refine div_le_div_of_nonneg_left (Real.sqrt_nonneg 2)
              (mul_pos (sq_pos_of_pos hδ_pos) (Real.sqrt_pos.mpr hδ_pos)) ?_
            have hsq : (1 - r) ^ 2 ≤ (1 - r ^ 2) ^ 2 :=
              (sq_le_sq₀ (le_of_lt hδ_pos) (le_of_lt h1r2_pos)).mpr h1r2_ge
            exact mul_le_mul hsq (Real.sqrt_le_sqrt h1r2_ge)
              (Real.sqrt_nonneg _) (sq_nonneg _)
      _ = √2 * ε / ((1 - r) * √(1 - r)) := by
            have hδ_ne : 1 - r ≠ 0 := ne_of_gt hδ_pos
            calc
              (1 - r) * (ε * (√2 / ((1 - r) ^ 2 * √(1 - r))))
                  = ((1 - r) * (√2 * ε)) / ((1 - r) * ((1 - r) * √(1 - r))) := by ring
              _ = √2 * ε / ((1 - r) * √(1 - r)) := mul_div_mul_left _ _ hδ_ne
  rw [← hsp, mul_add]
  exact add_le_add hhead htail

private lemma err_tail_sum_bound {e : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {N₀ : ℕ} (hN₀ : ∀ N ≥ N₀, (e N) ^ 2 ≤ ε * √(N : ℝ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsE2 : Summable (fun n : ℕ ↦ (e n) ^ 2 * r ^ (2 * n)))
    (hsNE2 : Summable (fun n : ℕ ↦ (n : ℝ) * (e n) ^ 2 * r ^ (2 * n))) :
    (∑' n : ℕ, (e n) ^ 2 * r ^ (2 * n)) +
      (1 - r) * (∑' n : ℕ, (n : ℝ) * (e n) ^ 2 * r ^ (2 * n)) ≤
    (∑ n ∈ range N₀, (e n) ^ 2) + (∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2) +
      (1 + √2) * ε / ((1 - r) * √(1 - r)) := by
  have h1 := tail_sum_sq_le hε hN₀ hr0 hr1 hsE2
  have h2 := tail_sum_nat_sq_le hε hN₀ hr0 hr1 hsNE2
  calc
    (∑' n : ℕ, (e n) ^ 2 * r ^ (2 * n)) +
        (1 - r) * (∑' n : ℕ, (n : ℝ) * (e n) ^ 2 * r ^ (2 * n))
        ≤ ((∑ n ∈ range N₀, (e n) ^ 2) + ε / ((1 - r) * √(1 - r))) +
            ((∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2) + √2 * ε / ((1 - r) * √(1 - r))) :=
          add_le_add h1 h2
    _ = (∑ n ∈ range N₀, (e n) ^ 2) + (∑ n ∈ range N₀, (n : ℝ) * (e n) ^ 2) +
          (1 + √2) * ε / ((1 - r) * √(1 - r)) := by ring

/-! ### Part 5: Pointwise IVT bound and main theorems -/

private lemma norm_genF_sub_sq_le {A : Set ℕ} {c : ℝ} (hc : 0 < c)
    (hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ))
    {r : ℝ} (hr : 3 / 4 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    ‖genF A ((r : ℂ) * exp (I * (θ : ℂ))) - genF A (((r ^ 2 : ℝ) : ℂ) * exp (I * (θ : ℂ)))‖ ^ 2 ≤
      c * r * (1 - r) /
        (‖(1 : ℂ) - (r : ℂ) * exp (I * (θ : ℂ))‖ * ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * exp (I * (θ : ℂ))‖) +
      102 * ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * exp (I * (θ : ℂ))‖ * boundB A c r θ := by
  have hr0 : 0 ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  have hr2_pos : 0 < r ^ 2 := by positivity
  have hr2_le : r ^ 2 ≤ r := by nlinarith
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  set z : ℝ → ℂ := fun t ↦ (t : ℂ) * exp (I * (θ : ℂ))
  have hz_norm : ∀ t : ℝ, 0 ≤ t → ‖z t‖ = t := by
    intro t ht
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have h1r_ne : (1 : ℂ) - z r ≠ 0 := one_sub_mul_exp_ne_zero hr0 hr1 θ
  have h1r2_ne : (1 : ℂ) - z (r ^ 2) ≠ 0 := one_sub_mul_exp_ne_zero (sq_nonneg r) hr2_lt θ
  have h1r_pos : 0 < ‖(1 : ℂ) - z r‖ := norm_pos_iff.mpr h1r_ne
  have h1r2_pos : 0 < ‖(1 : ℂ) - z (r ^ 2)‖ := norm_pos_iff.mpr h1r2_ne
  have hB_nn : 0 ≤ boundB A c r θ := by
    unfold boundB; positivity
  have hnorm_r_le : ‖(1 : ℂ) - z r‖ ≤ 2 * ‖(1 : ℂ) - z (r ^ 2)‖ := by
    have hsq := norm_one_sub_le_two_mul_sq θ hr (le_refl r) hr2_le
    nlinarith [norm_nonneg ((1 : ℂ) - z r), norm_nonneg ((1 : ℂ) - z (r ^ 2))]
  have hnorm_r_ge : ‖(1 : ℂ) - z (r ^ 2)‖ / 2 ≤ ‖(1 : ℂ) - z r‖ := by
    have hsq := quarter_norm_sq_le_norm_one_sub θ hr1 hr2_le (le_refl r)
    nlinarith [norm_nonneg ((1 : ℂ) - z r), norm_nonneg ((1 : ℂ) - z (r ^ 2))]
  by_cases hgood : ‖(1 : ℂ) - z (r ^ 2)‖ ^ 2 * boundB A c r θ ≤ c / 16
  · -- Case 1: Error is small relative to main term; IVT forces same square-root branch
    set w : ℝ → ℂ := fun t ↦ z t / (1 - z t)
    set q : ℝ → ℂ := fun t ↦ (genF A (z t)) ^ 2 / ((c : ℂ) * w t)
    have hq_near : ∀ t ∈ Set.Icc (r ^ 2) r, ‖q t - 1‖ ≤ 1 / 4 := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hr2_pos ht.1
      have ht_lt : t < 1 := lt_of_le_of_lt ht.2 hr1
      have hzt_lt : ‖z t‖ < 1 := by rw [hz_norm t (le_of_lt ht_pos)]; exact ht_lt
      have h1t_ne : (1 : ℂ) - z t ≠ 0 := one_sub_mul_exp_ne_zero (le_of_lt ht_pos) ht_lt θ
      have hzt_ne : z t ≠ 0 := by
        intro h; have := hz_norm t (le_of_lt ht_pos); rw [h, norm_zero] at this; linarith
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
      have hqt_sub : q t - 1 = (1 - z t) ^ 2 * genG A c (z t) / ((c : ℂ) * z t) := by
        have hF2 := genF_sq_eq hE hzt_lt
        simp only [q, w]
        rw [hF2]
        field_simp [hcC, hzt_ne, h1t_ne]
        ring
      rw [hqt_sub, norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hc), hz_norm t (le_of_lt ht_pos)]
      have h1t_le : ‖(1 : ℂ) - z t‖ ^ 2 ≤ 2 * ‖(1 : ℂ) - z (r ^ 2)‖ ^ 2 :=
        norm_one_sub_le_two_mul_sq θ hr ht.2 ht.1
      have hG_le : ‖genG A c (z t)‖ ≤ boundB A c r θ :=
        norm_genG_le_boundB hE hr0 hr1 ht.1 ht.2 θ
      have ht_ge_half : (1 / 2 : ℝ) ≤ t := by nlinarith [ht.1]
      rw [div_le_iff₀ (mul_pos hc ht_pos)]
      calc
        ‖(1 : ℂ) - z t‖ ^ 2 * ‖genG A c (z t)‖
            ≤ (2 * ‖(1 : ℂ) - z (r ^ 2)‖ ^ 2) * boundB A c r θ :=
              mul_le_mul h1t_le hG_le (norm_nonneg _) (by positivity)
        _ = 2 * (‖(1 : ℂ) - z (r ^ 2)‖ ^ 2 * boundB A c r θ) := by ring
        _ ≤ 2 * (c / 16) := mul_le_mul_of_nonneg_left hgood (by norm_num)
        _ ≤ 1 / 4 * (c * t) := by nlinarith
    have hFr_ne : genF A (z r) ≠ 0 := by
      intro h0
      have hqr := hq_near r ⟨hr2_le, le_refl r⟩
      simp only [q, h0, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_sub, norm_neg,
        norm_one] at hqr
      linarith
    set h : ℝ → ℂ := fun t ↦ genF A (z t) / genF A (z r)
    have hh_cont : ContinuousOn (fun t ↦ (h t).re) (Set.Icc (r ^ 2) r) := by
      have hF_cont : ContinuousOn (fun t ↦ genF A (z t)) (Set.Icc (r ^ 2) r) := by
        refine continuousOn_tsum (fun n ↦ ?_) (summable_geometric_of_lt_one hr0 hr1) (fun n t ht ↦ ?_)
        · exact (continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).pow n)).continuousOn
        · have ht_nn : 0 ≤ t := (sq_nonneg r).trans ht.1
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (aInd_nonneg A n),
            norm_pow, hz_norm t ht_nn]
          exact (mul_le_of_le_one_left (pow_nonneg ht_nn n) (aInd_le_one A n)).trans
            (pow_le_pow_left₀ ht_nn ht.2 n)
      exact Complex.continuous_re.comp_continuousOn (hF_cont.div_const _)
    have hh_ne_zero : ∀ t ∈ Set.Icc (r ^ 2) r, (h t).re ≠ 0 := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hr2_pos ht.1
      have ht_lt : t < 1 := lt_of_le_of_lt ht.2 hr1
      have h1t_ne : (1 : ℂ) - z t ≠ 0 := one_sub_mul_exp_ne_zero (le_of_lt ht_pos) ht_lt θ
      have hzt_ne : z t ≠ 0 := by
        intro h; have := hz_norm t (le_of_lt ht_pos); rw [h, norm_zero] at this; linarith
      have hzr_ne : z r ≠ 0 := by
        intro h; have := hz_norm r hr0; rw [h, norm_zero] at this; linarith
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
      have hwr_ne : w r ≠ 0 := div_ne_zero hzr_ne h1r_ne
      have hwt_ne : w t ≠ 0 := div_ne_zero hzt_ne h1t_ne
      have hh2 : (h t) ^ 2 = (w t / w r) * (q t / q r) := by
        simp only [h, q]
        rw [div_pow]
        field_simp [hcC, hwr_ne, hwt_ne, hFr_ne]
      apply complex_re_ne_zero_of_sq_not_nonpos
      rw [hh2]
      exact complex_mul_not_nonpos_real
        (complex_re_div_one_sub_exp_pos ht_pos ht_lt hr_pos hr1)
        (complex_re_div_of_near_one (hq_near t ht) (hq_near r ⟨hr2_le, le_refl r⟩))
    have hh_r2_pos : 0 < (h (r ^ 2)).re := by
      by_contra hle
      push Not at hle
      have hh_r : (h r).re = 1 := by simp [h, div_self hFr_ne]
      have hmem : (0 : ℝ) ∈ Set.Icc ((h (r ^ 2)).re) ((h r).re) := ⟨hle, by linarith⟩
      obtain ⟨t, ht_icc, ht_zero⟩ := intermediate_value_Icc hr2_le hh_cont hmem
      exact hh_ne_zero t ht_icc ht_zero
    have hmain := complex_norm_sub_sq_le_norm_sq_sub hFr_ne hh_r2_pos
    have hzr_lt : ‖z r‖ < 1 := by rw [hz_norm r hr0]; exact hr1
    have hzr2_lt : ‖z (r ^ 2)‖ < 1 := by rw [hz_norm (r ^ 2) (sq_nonneg r)]; exact hr2_lt
    have hdiff_sq : (genF A (z r)) ^ 2 - (genF A (z (r ^ 2))) ^ 2 =
        (c : ℂ) * (z r - z (r ^ 2)) / ((1 - z r) * (1 - z (r ^ 2))) +
          (1 - z r) * genG A c (z r) - (1 - z (r ^ 2)) * genG A c (z (r ^ 2)) := by
      rw [genF_sq_eq hE hzr_lt, genF_sq_eq hE hzr2_lt]
      field_simp [h1r_ne, h1r2_ne]
      ring
    have hz_sub_norm : ‖z r - z (r ^ 2)‖ = r * (1 - r) := by
      have h1 : z r - z (r ^ 2) = (((r * (1 - r) : ℝ) : ℂ)) * exp (I * (θ : ℂ)) := by
        simp only [z]; push_cast; ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith),
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have hG_r := norm_genG_le_boundB hE hr0 hr1 hr2_le (le_refl r) θ
    have hG_r2 := norm_genG_le_boundB hE hr0 hr1 (le_refl (r ^ 2)) hr2_le θ
    calc
      ‖genF A (z r) - genF A (z (r ^ 2))‖ ^ 2
          ≤ ‖(genF A (z r)) ^ 2 - (genF A (z (r ^ 2))) ^ 2‖ := hmain
      _ = ‖(c : ℂ) * (z r - z (r ^ 2)) / ((1 - z r) * (1 - z (r ^ 2))) +
            (1 - z r) * genG A c (z r) - (1 - z (r ^ 2)) * genG A c (z (r ^ 2))‖ := by
            rw [hdiff_sq]
      _ ≤ ‖(c : ℂ) * (z r - z (r ^ 2)) / ((1 - z r) * (1 - z (r ^ 2)))‖ +
            ‖(1 - z r) * genG A c (z r)‖ + ‖(1 - z (r ^ 2)) * genG A c (z (r ^ 2))‖ := by
            calc
              _ ≤ ‖(c : ℂ) * (z r - z (r ^ 2)) / ((1 - z r) * (1 - z (r ^ 2))) +
                    (1 - z r) * genG A c (z r)‖ +
                  ‖(1 - z (r ^ 2)) * genG A c (z (r ^ 2))‖ := norm_sub_le _ _
              _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
      _ = c * r * (1 - r) / (‖(1 : ℂ) - z r‖ * ‖(1 : ℂ) - z (r ^ 2)‖) +
            ‖(1 : ℂ) - z r‖ * ‖genG A c (z r)‖ +
            ‖(1 : ℂ) - z (r ^ 2)‖ * ‖genG A c (z (r ^ 2))‖ := by
            rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc), hz_sub_norm, mul_assoc]
      _ ≤ c * r * (1 - r) / (‖(1 : ℂ) - z r‖ * ‖(1 : ℂ) - z (r ^ 2)‖) +
            (2 * ‖(1 : ℂ) - z (r ^ 2)‖) * boundB A c r θ +
            ‖(1 : ℂ) - z (r ^ 2)‖ * boundB A c r θ := by
            gcongr
      _ ≤ c * r * (1 - r) / (‖(1 : ℂ) - z r‖ * ‖(1 : ℂ) - z (r ^ 2)‖) +
            102 * ‖(1 : ℂ) - z (r ^ 2)‖ * boundB A c r θ := by
            nlinarith [mul_nonneg (le_of_lt h1r2_pos) hB_nn]
  · -- Case 2: Error dominates main term directly
    push Not at hgood
    have hc_le : c / ‖(1 : ℂ) - z (r ^ 2)‖ ≤ 16 * ‖(1 : ℂ) - z (r ^ 2)‖ * boundB A c r θ := by
      rw [div_le_iff₀ h1r2_pos]
      nlinarith
    have hzr_lt : ‖z r‖ < 1 := by rw [hz_norm r hr0]; exact hr1
    have hzr2_lt : ‖z (r ^ 2)‖ < 1 := by rw [hz_norm (r ^ 2) (sq_nonneg r)]; exact hr2_lt
    have hG_r := norm_genG_le_boundB hE hr0 hr1 hr2_le (le_refl r) θ
    have hG_r2 := norm_genG_le_boundB hE hr0 hr1 (le_refl (r ^ 2)) hr2_le θ
    have hFr_sq : ‖genF A (z r)‖ ^ 2 ≤ 34 * ‖(1 : ℂ) - z (r ^ 2)‖ * boundB A c r θ := by
      rw [← norm_pow, genF_sq_eq hE hzr_lt]
      calc
        ‖(c : ℂ) * z r / (1 - z r) + (1 - z r) * genG A c (z r)‖
            ≤ ‖(c : ℂ) * z r / (1 - z r)‖ + ‖(1 - z r) * genG A c (z r)‖ := norm_add_le _ _
        _ = c * r / ‖(1 : ℂ) - z r‖ + ‖(1 : ℂ) - z r‖ * ‖genG A c (z r)‖ := by
              rw [norm_div, norm_mul, hz_norm r hr0, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (le_of_lt hc)]
        _ ≤ 2 * (c / ‖(1 : ℂ) - z (r ^ 2)‖) + (2 * ‖(1 : ℂ) - z (r ^ 2)‖) * boundB A c r θ := by
              have h1 : c * r / ‖(1 : ℂ) - z r‖ ≤ 2 * (c / ‖(1 : ℂ) - z (r ^ 2)‖) := by
                have hcr : c * r ≤ c := by nlinarith
                calc
                  c * r / ‖(1 : ℂ) - z r‖ ≤ c / ‖(1 : ℂ) - z r‖ :=
                    div_le_div_of_nonneg_right hcr (le_of_lt h1r_pos)
                  _ ≤ c / (‖(1 : ℂ) - z (r ^ 2)‖ / 2) :=
                    div_le_div_of_nonneg_left (le_of_lt hc) (by positivity) hnorm_r_ge
                  _ = 2 * (c / ‖(1 : ℂ) - z (r ^ 2)‖) := by ring
              have h2 : ‖(1 : ℂ) - z r‖ * ‖genG A c (z r)‖ ≤
                  (2 * ‖(1 : ℂ) - z (r ^ 2)‖) * boundB A c r θ :=
                mul_le_mul hnorm_r_le hG_r (norm_nonneg _) (by positivity)
              linarith
        _ ≤ 34 * ‖(1 : ℂ) - z (r ^ 2)‖ * boundB A c r θ := by linarith
    have hFr2_sq : ‖genF A (z (r ^ 2))‖ ^ 2 ≤ 17 * ‖(1 : ℂ) - z (r ^ 2)‖ * boundB A c r θ := by
      rw [← norm_pow, genF_sq_eq hE hzr2_lt]
      calc
        ‖(c : ℂ) * z (r ^ 2) / (1 - z (r ^ 2)) + (1 - z (r ^ 2)) * genG A c (z (r ^ 2))‖
            ≤ ‖(c : ℂ) * z (r ^ 2) / (1 - z (r ^ 2))‖ +
                ‖(1 - z (r ^ 2)) * genG A c (z (r ^ 2))‖ := norm_add_le _ _
        _ = c * r ^ 2 / ‖(1 : ℂ) - z (r ^ 2)‖ +
              ‖(1 : ℂ) - z (r ^ 2)‖ * ‖genG A c (z (r ^ 2))‖ := by
              rw [norm_div, norm_mul, hz_norm (r ^ 2) (sq_nonneg r), norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (le_of_lt hc)]
        _ ≤ c / ‖(1 : ℂ) - z (r ^ 2)‖ + ‖(1 : ℂ) - z (r ^ 2)‖ * boundB A c r θ := by
              have h1 : c * r ^ 2 / ‖(1 : ℂ) - z (r ^ 2)‖ ≤ c / ‖(1 : ℂ) - z (r ^ 2)‖ :=
                div_le_div_of_nonneg_right (by nlinarith) (le_of_lt h1r2_pos)
              have h2 : ‖(1 : ℂ) - z (r ^ 2)‖ * ‖genG A c (z (r ^ 2))‖ ≤
                  ‖(1 : ℂ) - z (r ^ 2)‖ * boundB A c r θ :=
                mul_le_mul_of_nonneg_left hG_r2 (le_of_lt h1r2_pos)
              linarith
        _ ≤ 17 * ‖(1 : ℂ) - z (r ^ 2)‖ * boundB A c r θ := by linarith
    have htri : ‖genF A (z r) - genF A (z (r ^ 2))‖ ^ 2 ≤
        2 * ‖genF A (z r)‖ ^ 2 + 2 * ‖genF A (z (r ^ 2))‖ ^ 2 := by
      have h1 : ‖genF A (z r) - genF A (z (r ^ 2))‖ ≤ ‖genF A (z r)‖ + ‖genF A (z (r ^ 2))‖ :=
        norm_sub_le _ _
      have h2 := mul_self_le_mul_self (norm_nonneg _) h1
      nlinarith [sq_nonneg (‖genF A (z r)‖ - ‖genF A (z (r ^ 2))‖)]
    have hpos_term : 0 ≤ c * r * (1 - r) / (‖(1 : ℂ) - z r‖ * ‖(1 : ℂ) - z (r ^ 2)‖) := by
      have : 0 ≤ 1 - r := by linarith
      positivity
    linarith

private lemma integral_norm_one_sub_sq_bound {r K : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hK1 : 1 ≤ K) :
    ∫ θ in (0 : ℝ)..(K * √(1 - r)),
      ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * exp (I * (θ : ℂ))‖ ^ 2 ≤
      5 * K ^ 3 * ((1 - r) * √(1 - r)) := by
  set δ : ℝ := 1 - r
  have hδ_pos : 0 < δ := sub_pos.mpr hr1
  have hδ_le1 : δ ≤ 1 := by linarith
  set α : ℝ := K * √δ
  have hα_pos : 0 < α := mul_pos (by linarith) (Real.sqrt_pos.mpr hδ_pos)
  have hδ_le_α : δ ≤ α := by
    have h1 : δ ≤ √δ := by
      have hsq : δ ^ 2 ≤ √δ ^ 2 := by rw [Real.sq_sqrt (le_of_lt hδ_pos)]; nlinarith
      exact (sq_le_sq₀ (le_of_lt hδ_pos) (Real.sqrt_nonneg δ)).mp hsq
    calc δ ≤ √δ := h1
      _ = 1 * √δ := (one_mul _).symm
      _ ≤ K * √δ := mul_le_mul_of_nonneg_right hK1 (Real.sqrt_nonneg δ)
  have hcont_1r2 : Continuous (fun θ : ℝ ↦ ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * exp (I * (θ : ℂ))‖) :=
    (continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))).norm
  have hquad : Continuous (fun θ : ℝ ↦ 4 * δ ^ 2 + θ ^ 2) :=
    continuous_const.add (continuous_pow 2)
  have h1 : ∫ θ in (0 : ℝ)..α, ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * exp (I * (θ : ℂ))‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..α, (4 * δ ^ 2 + θ ^ 2) :=
    intervalIntegral.integral_mono_on (le_of_lt hα_pos)
      ((hcont_1r2.pow 2).intervalIntegrable _ _) (hquad.intervalIntegrable _ _)
      fun θ _ ↦ norm_one_sub_sq_le_quad θ hr0 (le_of_lt hr1)
  have h2 : ∫ θ in (0 : ℝ)..α, (4 * δ ^ 2 + θ ^ 2) = 4 * δ ^ 2 * α + α ^ 3 / 3 := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((continuous_pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    simp only [sub_zero, smul_eq_mul, zero_pow (by norm_num : 2 + 1 ≠ 0)]
    norm_num; ring
  have h3 : 4 * δ ^ 2 * α + α ^ 3 / 3 ≤ 5 * α ^ 3 := by
    have hsq : δ ^ 2 ≤ α ^ 2 := (sq_le_sq₀ (le_of_lt hδ_pos) (le_of_lt hα_pos)).mpr hδ_le_α
    have hmul : 4 * δ ^ 2 * α ≤ 4 * α ^ 3 := by
      calc 4 * δ ^ 2 * α = 4 * α * δ ^ 2 := by ring
        _ ≤ 4 * α * α ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 * α ^ 3 := by ring
    linarith [pow_nonneg (le_of_lt hα_pos) 3]
  have hα3 : α ^ 3 = K ^ 3 * (δ * √δ) := by
    simp only [α, mul_pow]
    have hsq3 : √δ ^ 3 = δ * √δ := by
      rw [pow_succ, sq, Real.mul_self_sqrt (le_of_lt hδ_pos)]
    rw [hsq3]
  linarith

private lemma integral_subinterval_le_neg_pi_pi {f : ℝ → ℝ} (hf : Continuous f)
    (hf_nn : ∀ θ, 0 ≤ f θ) {α : ℝ} (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) :
    ∫ θ in (0 : ℝ)..α, f θ ≤ ∫ θ in (-Real.pi)..Real.pi, f θ := by
  have hi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v ↦ hf.intervalIntegrable u v
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) 0) (hi 0 α)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) α) (hi α Real.pi)
  have hnn1 : 0 ≤ ∫ θ in (-Real.pi)..0, f θ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ hf_nn θ
  have hnn2 : 0 ≤ ∫ θ in α..Real.pi, f θ :=
    intervalIntegral.integral_nonneg hαpi fun θ _ ↦ hf_nn θ
  have _ := hα0
  linarith

private lemma montgomery_vaughan_aux : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), sumRep A n : ℝ) - c * N) =o[atTop]
      fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) := by
  rintro ⟨A, c, hc, hE_raw⟩
  have hE : errFun A c =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have heq : errFun A c = fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), sumRep A n : ℝ) - c * N := by
      ext N; unfold errFun repSum; simp
    rwa [heq]
  obtain ⟨r₁, hr₁_ge, hr₁_lt, hr₁⟩ := delta_r_lower_bound hc hE
  set K : ℝ := max 1 ((300 * Real.pi * c + 60) / √c)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hK_big : 5 * Real.pi * c + 1 ≤ K * √c / 60 := by
    have hsqrt_c : 0 < √c := Real.sqrt_pos.mpr hc
    have h1 : (300 * Real.pi * c + 60) / √c ≤ K := le_max_right _ _
    have h2 : 300 * Real.pi * c + 60 ≤ K * √c := (div_le_iff₀ hsqrt_c).mp h1
    linarith
  set ε : ℝ := 1 / (102 ^ 2 * 60 * Real.pi * K ^ 3 + 1)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := errFun_sq_le_eps_sqrt hE hε_pos
  set C₁ : ℝ := ∑ n ∈ Finset.range N₀, (errFun A c n) ^ 2
  set C₂ : ℝ := ∑ n ∈ Finset.range N₀, (n : ℝ) * (errFun A c n) ^ 2
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  set δ : ℝ := min (1 - r₁) (min ((Real.pi / K) ^ 2) (min (1 / 4) (ε / (2 * (C₁ + C₂ + 1)))))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < 1 - r₁ := sub_pos.mpr hr₁_lt
    positivity
  have hδ_le_r1 : δ ≤ 1 - r₁ := min_le_left _ _
  have hδ_le_pi : δ ≤ (Real.pi / K) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_quarter : δ ≤ 1 / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_C : δ ≤ ε / (2 * (C₁ + C₂ + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set r : ℝ := 1 - δ
  have hr_ge_r1 : r₁ ≤ r := by linarith
  have hr_ge : 3 / 4 ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 1 := by linarith
  have h1r : 1 - r = δ := by ring
  set α : ℝ := K * √δ
  have hα_pos : 0 < α := mul_pos hK_pos (Real.sqrt_pos.mpr hδ_pos)
  have hα_le_pi : α ≤ Real.pi := by
    have h1 : √δ ≤ Real.pi / K := by
      have hsq : √δ ^ 2 ≤ (Real.pi / K) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hδ_pos)]; exact hδ_le_pi
      exact (sq_le_sq₀ (Real.sqrt_nonneg δ) (div_nonneg (le_of_lt Real.pi_pos) (le_of_lt hK_pos))).mp hsq
    exact (le_div_iff₀' hK_pos).mp h1
  -- Step 1: Lower bound via Fejér triangle kernel on [0, α]
  set d : ℕ → ℝ := fun n ↦ aInd A n * (r ^ n - r ^ (2 * n))
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦ by
    refine mul_nonneg (aInd_nonneg A n) ?_
    have h1 : r ^ (2 * n) ≤ r ^ n := by
      have : r ^ (2 * n) = (r ^ n) * (r ^ n) := by rw [← pow_add, show n + n = 2 * n by omega]
      rw [this]
      exact mul_le_of_le_one_right (pow_nonneg (le_of_lt hr_pos) n)
        (pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr_lt))
    linarith
  have hd_sum : Summable d := by
    refine Summable.of_nonneg_of_le hd_nn (fun n ↦ ?_)
      (summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt)
    have h1 : r ^ n - r ^ (2 * n) ≤ r ^ n := by linarith [pow_nonneg (le_of_lt hr_pos) (2 * n)]
    exact (mul_le_mul_of_nonneg_left h1 (aInd_nonneg A n)).trans
      (mul_le_of_le_one_left (pow_nonneg (le_of_lt hr_pos) n) (aInd_le_one A n))
  have hdiff_eq : ∀ θ : ℝ,
      genF A ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          genF A (((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        ∑' n : ℕ, (d n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
    intro θ
    have hs1 : Summable (fun n : ℕ ↦ (aInd A n : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt))
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (aInd_nonneg A n), Real.norm_of_nonneg (le_of_lt hr_pos),
        Complex.norm_exp_I_mul_ofReal, mul_one]
      exact mul_le_of_le_one_left (pow_nonneg (le_of_lt hr_pos) n) (aInd_le_one A n)
    have hs2 : Summable (fun n : ℕ ↦ (aInd A n : ℂ) * (((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)))
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (aInd_nonneg A n), Real.norm_of_nonneg (sq_nonneg r),
        Complex.norm_exp_I_mul_ofReal, mul_one]
      exact mul_le_of_le_one_left (pow_nonneg (sq_nonneg r) n) (aInd_le_one A n)
    unfold genF
    rw [← Summable.tsum_sub hs1 hs2]
    congr 1; ext n
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul]
    have hp2 : (((r ^ 2 : ℝ) : ℂ)) ^ n = ((r ^ (2 * n) : ℝ) : ℂ) := by
      push_cast; rw [← pow_mul]
    rw [hp2]
    unfold d
    push_cast; ring_nf
  have hlower : 5 * Real.pi * c + 1 ≤
      ∫ θ in (0 : ℝ)..α,
        ‖genF A ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          genF A (((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
    have htri := integral_triangle_norm_sq_ge hd_nn hd_sum hα_pos
    have hΔ := hr₁ r hr_ge_r1 hr_lt
    rw [h1r] at hΔ
    have hstep1 : 5 * Real.pi * c + 1 ≤ (α / 2) * ∑' n : ℕ, (d n) ^ 2 := by
      have hα_prod : (α / 2) * (√c / (30 * √δ)) = K * √c / 60 := by
        simp only [α]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hδ_pos)]
        ring
      calc
        5 * Real.pi * c + 1 ≤ K * √c / 60 := hK_big
        _ = (α / 2) * (√c / (30 * √δ)) := hα_prod.symm
        _ ≤ (α / 2) * ∑' n : ℕ, (d n) ^ 2 := mul_le_mul_of_nonneg_left hΔ (by positivity)
    have hcont_d : Continuous (fun θ : ℝ ↦
        ‖∑' n : ℕ, (d n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ ^ 2) := by
      have hd_abs : Summable (fun n ↦ |d n|) := by simpa [abs_of_nonneg (hd_nn _)] using hd_sum
      exact (continuous_tsum_exp hd_abs).norm.pow 2
    have hmono :
        ∫ θ in (0 : ℝ)..α,
          (1 - θ / α) * ‖∑' n : ℕ, (d n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ ^ 2 ≤
        ∫ θ in (0 : ℝ)..α,
          ‖∑' n : ℕ, (d n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on (le_of_lt hα_pos)
        (((continuous_const.sub (continuous_id.div_const α)).mul hcont_d).intervalIntegrable _ _)
        (hcont_d.intervalIntegrable _ _) fun θ hθ ↦ ?_
      have h1 : 1 - θ / α ≤ 1 := by
        have : 0 ≤ θ / α := div_nonneg hθ.1 (le_of_lt hα_pos)
        linarith
      exact mul_le_of_le_one_left (sq_nonneg _) h1
    simp_rw [hdiff_eq]
    exact hstep1.trans (htri.trans hmono)
  -- Step 2: Upper bound via pointwise IVT inequality + Term 1 (arctan) + Term 2 (Cauchy–Schwarz)
  have hcont_lhs : Continuous (fun θ : ℝ ↦
      ‖genF A ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
        genF A (((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) := by
    simp_rw [hdiff_eq]
    have hd_abs : Summable (fun n ↦ |d n|) := by simpa [abs_of_nonneg (hd_nn _)] using hd_sum
    exact (continuous_tsum_exp hd_abs).norm.pow 2
  have hcont_1r : Continuous (fun θ : ℝ ↦ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖) :=
    (continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))).norm
  have hcont_1r2 : Continuous (fun θ : ℝ ↦ ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖) :=
    (continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))).norm
  have hcont_B : Continuous (boundB A c r) := continuous_boundB hE (le_of_lt hr_pos) hr_lt
  have hcont_t1 : Continuous (fun θ : ℝ ↦
      c * r * (1 - r) /
        (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ *
          ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖)) := by
    refine continuous_const.div (hcont_1r.mul hcont_1r2) fun θ ↦ ?_
    exact mul_ne_zero (norm_ne_zero_iff.mpr (one_sub_mul_exp_ne_zero (le_of_lt hr_pos) hr_lt θ))
      (norm_ne_zero_iff.mpr (one_sub_mul_exp_ne_zero (sq_nonneg r) (by nlinarith) θ))
  have hcont_t2 : Continuous (fun θ : ℝ ↦
      102 * ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ * boundB A c r θ) :=
    (continuous_const.mul hcont_1r2).mul hcont_B
  have hupper_split :
      ∫ θ in (0 : ℝ)..α,
        ‖genF A ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          genF A (((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 ≤
      (∫ θ in (0 : ℝ)..α,
        c * r * (1 - r) /
          (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ *
            ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖)) +
      102 * (∫ θ in (0 : ℝ)..α,
        ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ * boundB A c r θ) := by
    have h1 := intervalIntegral.integral_mono_on (le_of_lt hα_pos)
      (hcont_lhs.intervalIntegrable (μ := volume) 0 α)
      ((hcont_t1.add hcont_t2).intervalIntegrable (μ := volume) 0 α)
      fun θ _ ↦ norm_genF_sub_sq_le hc hE hr_ge hr_lt θ
    dsimp only [Pi.add_apply] at h1
    rw [intervalIntegral.integral_add (hcont_t1.intervalIntegrable (μ := volume) 0 α)
      (hcont_t2.intervalIntegrable (μ := volume) 0 α)] at h1
    have hrew : (fun θ : ℝ ↦
        102 * ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ * boundB A c r θ) =
        fun θ : ℝ ↦ 102 * (‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ * boundB A c r θ) := by
      ext θ; ring
    rw [hrew, intervalIntegral.integral_const_mul] at h1
    exact h1
  -- Bound Term 1 by (5 / 2) * π * c
  have hterm1 :
      ∫ θ in (0 : ℝ)..α,
        c * r * (1 - r) /
          (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ *
            ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖) ≤
      (5 / 2) * Real.pi * c := by
    have hcont_atan : Continuous (fun θ : ℝ ↦ (5 * c) * (δ / (δ ^ 2 + θ ^ 2))) :=
      continuous_const.mul (continuous_const.div (continuous_const.add (continuous_pow 2))
        fun _ ↦ by positivity)
    have hmono :
        ∫ θ in (0 : ℝ)..α,
          c * r * (1 - r) /
            (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ *
              ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖) ≤
        ∫ θ in (0 : ℝ)..α, (5 * c) * (δ / (δ ^ 2 + θ ^ 2)) := by
      refine intervalIntegral.integral_mono_on (le_of_lt hα_pos)
        (hcont_t1.intervalIntegrable _ _) (hcont_atan.intervalIntegrable _ _) fun θ hθ ↦ ?_
      have hprod := norm_one_sub_prod_ge hr_ge hr_lt hθ.1 (hθ.2.trans hα_le_pi)
      rw [h1r] at hprod ⊢
      have hden_pos : 0 < (δ ^ 2 + θ ^ 2) / 5 := by positivity
      have hnum : c * r * δ ≤ c * δ := by nlinarith
      calc
        c * r * δ / (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ *
            ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖)
            ≤ c * δ / ((δ ^ 2 + θ ^ 2) / 5) := by
              calc
                _ ≤ c * δ / (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ *
                    ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖) :=
                      div_le_div_of_nonneg_right hnum (by positivity)
                _ ≤ c * δ / ((δ ^ 2 + θ ^ 2) / 5) :=
                      div_le_div_of_nonneg_left (by positivity) hden_pos hprod
        _ = (5 * c) * (δ / (δ ^ 2 + θ ^ 2)) := by
              have hne : δ ^ 2 + θ ^ 2 ≠ 0 := ne_of_gt (by positivity)
              field_simp [hne]
    calc
      _ ≤ ∫ θ in (0 : ℝ)..α, (5 * c) * (δ / (δ ^ 2 + θ ^ 2)) := hmono
      _ = (5 * c) * ∫ θ in (0 : ℝ)..α, δ / (δ ^ 2 + θ ^ 2) :=
            intervalIntegral.integral_const_mul _ _
      _ ≤ (5 * c) * (Real.pi / 2) :=
            mul_le_mul_of_nonneg_left (integral_delta_div_sq_add_sq hδ_pos α) (by positivity)
      _ = (5 / 2) * Real.pi * c := by ring
  -- Bound Term 2 by 1 via Cauchy–Schwarz + Parseval/L² bound on boundB
  have hterm2 :
      102 * (∫ θ in (0 : ℝ)..α,
        ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ * boundB A c r θ) ≤ 1 := by
    have hcs := intervalIntegral_cauchy_schwarz (le_of_lt hα_pos)
      hcont_1r2.continuousOn hcont_B.continuousOn
    have hI1 : ∫ θ in (0 : ℝ)..α, ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤
        5 * K ^ 3 * (δ * √δ) := by
      have h := integral_norm_one_sub_sq_bound (le_of_lt hr_pos) hr_lt hK1
      simpa only [h1r] using h
    have ⟨hsE2, hsNE2, hB_pi⟩ := integral_boundB_sq_le hE hr_pos hr_lt
    have hI2_sub : ∫ θ in (0 : ℝ)..α, (boundB A c r θ) ^ 2 ≤
        ∫ θ in (-Real.pi)..Real.pi, (boundB A c r θ) ^ 2 :=
      integral_subinterval_le_neg_pi_pi (hcont_B.pow 2) (fun _ ↦ sq_nonneg _)
        (le_of_lt hα_pos) hα_le_pi
    have htail := err_tail_sum_bound hε_pos hN₀ hr_pos hr_lt hsE2 hsNE2
    rw [h1r] at htail hB_pi
    have hC_tail : C₁ + C₂ ≤ (1 / 2) * ε / (δ * √δ) := by
      have h1 : δ * (C₁ + C₂ + 1) ≤ ε / 2 := by
        have hpos : 0 < 2 * (C₁ + C₂ + 1) := by positivity
        have hle := (le_div_iff₀ hpos).mp hδ_le_C
        linarith
      have hsqrt_le : √δ ≤ 1 := by
        have hsq : √δ ^ 2 ≤ 1 ^ 2 := by rw [Real.sq_sqrt (le_of_lt hδ_pos)]; linarith
        exact (sq_le_sq₀ (Real.sqrt_nonneg δ) zero_le_one).mp hsq
      rw [le_div_iff₀ (mul_pos hδ_pos (Real.sqrt_pos.mpr hδ_pos))]
      have h2 : (C₁ + C₂) * (δ * √δ) ≤ (C₁ + C₂) * δ := by
        have hprod : δ * √δ ≤ δ := by
          calc δ * √δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hδ_pos)
            _ = δ := mul_one _
        exact mul_le_mul_of_nonneg_left hprod (add_nonneg hC₁ hC₂)
      linarith
    have hsqrt2_lt : √2 ≤ 3 / 2 := by
      have hsq : √2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact (sq_le_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp hsq
    have hI2 : ∫ θ in (0 : ℝ)..α, (boundB A c r θ) ^ 2 ≤ 12 * Real.pi * ε / (δ * √δ) := by
      have hsum_comb :
          (∑' n : ℕ, (errFun A c n) ^ 2 * r ^ (2 * n)) +
            δ * (∑' n : ℕ, (n : ℝ) * (errFun A c n) ^ 2 * r ^ (2 * n)) ≤
          3 * ε / (δ * √δ) := by
        have hpos_div : 0 ≤ ε / (δ * √δ) := div_nonneg (le_of_lt hε_pos) (by positivity)
        have h1 : (1 + √2 + 1 / 2) * (ε / (δ * √δ)) ≤ 3 * (ε / (δ * √δ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos_div
        have h2 : (1 / 2) * ε / (δ * √δ) + (1 + √2) * ε / (δ * √δ) =
            (1 + √2 + 1 / 2) * (ε / (δ * √δ)) := by ring
        have h3 : 3 * (ε / (δ * √δ)) = 3 * ε / (δ * √δ) := by ring
        linarith
      calc
        ∫ θ in (0 : ℝ)..α, (boundB A c r θ) ^ 2
            ≤ ∫ θ in (-Real.pi)..Real.pi, (boundB A c r θ) ^ 2 := hI2_sub
        _ ≤ 4 * Real.pi * ((∑' n : ℕ, (errFun A c n) ^ 2 * r ^ (2 * n)) +
              δ * (∑' n : ℕ, (n : ℝ) * (errFun A c n) ^ 2 * r ^ (2 * n))) := hB_pi
        _ ≤ 4 * Real.pi * (3 * ε / (δ * √δ)) :=
              mul_le_mul_of_nonneg_left hsum_comb (by positivity)
        _ = 12 * Real.pi * ε / (δ * √δ) := by ring
    have hI2_nn : 0 ≤ ∫ θ in (0 : ℝ)..α, (boundB A c r θ) ^ 2 :=
      intervalIntegral.integral_nonneg (le_of_lt hα_pos) fun _ _ ↦ sq_nonneg _
    have hprod_sq :
        (102 * ∫ θ in (0 : ℝ)..α,
          ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ * boundB A c r θ) ^ 2 ≤ 1 := by
      rw [mul_pow]
      have hmul : (∫ θ in (0 : ℝ)..α,
          ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2) *
          (∫ θ in (0 : ℝ)..α, (boundB A c r θ) ^ 2) ≤
          60 * Real.pi * K ^ 3 * ε := by
        calc
          _ ≤ (5 * K ^ 3 * (δ * √δ)) * (12 * Real.pi * ε / (δ * √δ)) :=
                mul_le_mul hI1 hI2 hI2_nn (by positivity)
          _ = 60 * Real.pi * K ^ 3 * ε := by
                field_simp [ne_of_gt hδ_pos, ne_of_gt (Real.sqrt_pos.mpr hδ_pos)]
                ring
      have hfinal : 102 ^ 2 * (60 * Real.pi * K ^ 3 * ε) ≤ 1 := by
        simp only [ε]
        have hden : 0 < 102 ^ 2 * 60 * Real.pi * K ^ 3 + 1 := by positivity
        rw [show 102 ^ 2 * (60 * Real.pi * K ^ 3 * (1 / (102 ^ 2 * 60 * Real.pi * K ^ 3 + 1))) =
          (102 ^ 2 * 60 * Real.pi * K ^ 3) / (102 ^ 2 * 60 * Real.pi * K ^ 3 + 1) by ring]
        exact (div_le_one hden).mpr (by linarith)
      have hstep := mul_le_mul_of_nonneg_left (hcs.trans hmul) (by norm_num : (0 : ℝ) ≤ 102 ^ 2)
      exact hstep.trans hfinal
    have hterm2_nn : 0 ≤ 102 * ∫ θ in (0 : ℝ)..α,
        ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ * boundB A c r θ := by
      refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (le_of_lt hα_pos) fun θ _ ↦ ?_)
      exact mul_nonneg (norm_nonneg _) (by unfold boundB; positivity)
    exact (sq_le_sq₀ hterm2_nn zero_le_one).mp (by simpa only [one_pow] using hprod_sq)
  -- Step 3: Contradiction!
  have hpi_c : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  linarith

end Helpers

/--
Jurkat (unpublished) and Montgomery and Vaughan [MoVa90] proved that even
$\sum_{n\leq N} 1_A\ast 1_A(n) = cN+o(N^{1/4})$ is impossible.
-/
theorem erdos_763.variants.montgomery_vaughan : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), sumRep A n : ℝ) - c * N) =o[atTop]
      fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) :=
  montgomery_vaughan_aux

/--
Erdős and Fuchs [ErFu56] proved that
$\sum_{n\leq N} 1_A\ast 1_A(n) = cN+o\left(\frac{N^{1/4}}{(\log N)^{1/2}}\right)$ is impossible.
-/
theorem erdos_763.variants.erdos_fuchs : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), sumRep A n : ℝ) - c * N) =o[atTop]
      fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N) := by
  rintro ⟨A, c, hc, hEF⟩
  apply erdos_763.variants.montgomery_vaughan
  refine ⟨A, c, hc, hEF.trans_isBigO ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩⟩
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog1 : 1 < Real.log (N : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hsqrt1 : 1 ≤ √(Real.log (N : ℝ)) := by
    have : (1 : ℝ) ^ 2 ≤ √(Real.log (N : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg (Real.log (N : ℝ))]
  have hrpow_nn : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (div_nonneg hrpow_nn (Real.sqrt_nonneg _)), abs_of_nonneg hrpow_nn]
  exact div_le_self hrpow_nn hsqrt1

end Erdos763
