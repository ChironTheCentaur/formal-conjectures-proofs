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
# Cramér (1936) prime gaps, Layer B: the smoothed Perron formula

`psi2 x = (1/2) ∑_{n < x} Λ(n) (x - n)²` has the absolutely convergent Perron representation
`psi2 x = (1/2π) ∫ G(2 + iy) x^{4 + iy} / ((2 + iy)(3 + iy)(4 + iy)) dy` (`psi2_eq_integral`),
with `G = -ζ'/ζ = 1/(s - 1) - zetaR'/zetaR` (`Gz`). The kernel is `ker3` of
`ArtinLayerB` and its Mellin inversion `ArtinLayerB.mellinInv_ker3`.

`Sd δ z` is the second difference of `psi2` with relative step `δ z`, divided by `(δ z)²`. It is
sandwiched between `ψ(z)` and `ψ(z + 2 δ z)` (`psi_le_Sd`, `Sd_le_psi`), and
`Sd δ z = (1/2π) ∫ G(2 + iy) z^{2 + iy} κ_δ(2 + iy) dy` (`Sd_eq_integral`) with
`κ_δ(s) = ((1 + 2δ)^{s+2} - 2 (1 + δ)^{s+2} + 1) / (δ² s (s + 1) (s + 2))` (`kap`).
-/

@[expose] public section

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Cramer1936.LayerB

noncomputable section

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- `ψ₂(x) = (1/2) ∑_{n < x} Λ(n) (x - n)²`. -/
def psi2 (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n ∈ Finset.range ⌈x⌉₊, Λ n * (x - n) ^ 2

/-- `G(s) = -ζ'(s)/ζ(s) = 1/(s - 1) - zetaR'(s)/zetaR(s)`. -/
def Gz (s : ℂ) : ℂ := 1 / (s - 1) - logDeriv zetaR s

lemma Gz_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    Gz s = LSeries (fun n => (Λ n : ℂ)) s :=
  (LSeries_vonMangoldt_eq_zetaR hs).symm

/-- `∑ Λ(n) n^{-2}`. -/
def BL : ℝ := ∑' n : ℕ, ‖LSeries.term (fun m => (Λ m : ℂ)) (2 : ℂ) n‖

lemma norm_Gz_two_le (y : ℝ) : ‖Gz (2 + y * I)‖ ≤ BL := by
  rw [Gz_eq_LSeries (by simp)]
  unfold LSeries
  have hS := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 + y * I)) (by simp)
  refine (norm_tsum_le_tsum_norm hS.norm).trans ?_
  refine le_of_eq (tsum_congr fun n => ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp [LSeries.term_of_ne_zero hn, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]

lemma BL_nonneg : 0 ≤ BL := tsum_nonneg fun _ => norm_nonneg _

lemma continuous_deriv_zetaR : Continuous (deriv zetaR) :=
  (differentiable_zetaR.contDiff (n := 1)).continuous_deriv le_rfl

lemma continuousAt_Gz {s : ℂ} (hs1 : s ≠ 1) (hz : zetaR s ≠ 0) : ContinuousAt Gz s := by
  unfold Gz
  have h1 : ContinuousAt (fun s : ℂ => 1 / (s - 1)) s :=
    continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hs1)
  have h2 : ContinuousAt (logDeriv zetaR) s := by
    have : logDeriv zetaR = fun s => deriv zetaR s / zetaR s := by
      ext w; exact logDeriv_apply zetaR w
    rw [this]
    exact continuous_deriv_zetaR.continuousAt.div differentiable_zetaR.continuous.continuousAt hz
  exact h1.sub h2

lemma continuous_Gz_two : Continuous fun y : ℝ => Gz (2 + y * I) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hs1 : (2 + y * I : ℂ) ≠ 1 := by
    intro h; have := congr_arg Complex.re h; norm_num at this
  have hz := zetaR_ne_zero_of_one_lt_re (s := 2 + y * I) (by simp)
  exact (continuousAt_Gz hs1 hz).comp (f := fun t : ℝ => (2 : ℂ) + t * I) (by fun_prop)

lemma continuous_ker3_two : Continuous fun y : ℝ => ArtinLayerB.ker3 (2 + y * I) := by
  unfold ArtinLayerB.ker3
  refine Continuous.inv₀ (by fun_prop) fun t => ?_
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
    (intro h; have := congr_arg Complex.re h; simp at this; try norm_num at this)

lemma integrable_norm_ker3_two : Integrable fun y : ℝ => ‖ArtinLayerB.ker3 (2 + y * I)‖ := by
  have hdom : Integrable (fun y : ℝ => (1 / ((1 / 2 : ℝ) * (1 + y ^ 2)))) := by
    simpa [div_eq_mul_inv, mul_inv, mul_comm] using
      (integrable_inv_one_add_sq.const_mul (2 : ℝ))
  refine hdom.mono' continuous_ker3_two.norm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  simpa using ArtinLayerB.norm_ker3_le (s := 2 + y * I) (by simp; norm_num)

lemma integrable_perron {u : ℝ} (hu : 0 < u) :
    Integrable fun y : ℝ =>
      Gz (2 + y * I) * (u : ℂ) ^ ((2 + y * I) + 2) * ArtinLayerB.ker3 (2 + y * I) := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  refine (integrable_norm_ker3_two.const_mul (BL * u ^ (4 : ℝ))).mono' ?_
    (Filter.Eventually.of_forall fun y => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    exact (continuous_Gz_two.mul (Continuous.const_cpow (by fun_prop) (Or.inl hu0))).mul
      continuous_ker3_two
  · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu]
    have hre : ((2 : ℂ) + y * I + 2).re = 4 := by simp; norm_num
    rw [hre]
    have h1 := norm_Gz_two_le y
    have h2 : 0 ≤ u ^ (4 : ℝ) := by positivity
    calc ‖Gz (2 + y * I)‖ * u ^ (4 : ℝ) * ‖ArtinLayerB.ker3 (2 + y * I)‖
        ≤ BL * u ^ (4 : ℝ) * ‖ArtinLayerB.ker3 (2 + y * I)‖ := by gcongr
      _ = BL * u ^ (4 : ℝ) * ‖ArtinLayerB.ker3 (2 + y * I)‖ := rfl

/-- **Perron's formula for `ψ₂`.** -/
theorem psi2_eq_integral {x : ℝ} (hx : 0 < x) :
    ((psi2 x : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, Gz (2 + y * I) * (x : ℂ) ^ ((2 + y * I) + 2) * ArtinLayerB.ker3 (2 + y * I) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hld : ∀ y : ℝ, Gz (2 + y * I) =
      ∑' n : ℕ, LSeries.term (fun m => (Λ m : ℂ)) (2 + y * I) n := by
    intro y
    rw [Gz_eq_LSeries (by simp)]
    rfl
  let F : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term (fun m => (Λ m : ℂ)) (2 + y * I) n *
      (x : ℂ) ^ ((2 + y * I) + 2) * ArtinLayerB.ker3 (2 + y * I)
  have hF_norm : ∀ n y, ‖F n y‖ =
      (if n = 0 then 0 else Λ n * (n : ℝ) ^ (-2 : ℝ)) *
        x ^ (4 : ℝ) * ‖ArtinLayerB.ker3 (2 + y * I)‖ := by
    intro n y
    simp only [F, norm_mul]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      norm_num
  have hF_int : ∀ n : ℕ, Integrable (F n) := by
    intro n
    have hcont : Continuous (F n) := by
      by_cases hn : n = 0
      · simp [F, hn]; exact continuous_const
      · have h1 : Continuous (fun y : ℝ =>
            LSeries.term (fun m => (Λ m : ℂ)) (2 + y * I) n) := by
          simp only [LSeries.term_of_ne_zero hn]
          refine continuous_const.div ?_ (fun y => Complex.cpow_ne_zero_iff.mpr
            (Or.inl (Nat.cast_ne_zero.mpr hn)))
          exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn))
        have h2 : Continuous (fun y : ℝ => (x : ℂ) ^ ((2 + y * I) + 2)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hx0)
        exact (h1.mul h2).mul continuous_ker3_two
    refine (integrable_norm_ker3_two.const_mul
      ((if n = 0 then 0 else Λ n * (n : ℝ) ^ (-2 : ℝ)) * x ^ (4 : ℝ))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [hF_norm n y, mul_assoc]
  have hF_sum : Summable (fun n : ℕ => ∫ y : ℝ, ‖F n y‖) := by
    have hS2 : Summable (fun n : ℕ =>
        if n = 0 then (0 : ℝ) else Λ n * (n : ℝ) ^ (-2 : ℝ)) := by
      have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by simp)).norm
      refine hL.congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.re_ofNat,
          Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    have hconst := (hS2.mul_right (x ^ (4 : ℝ))).mul_right
      (∫ y : ℝ, ‖ArtinLayerB.ker3 (2 + y * I)‖)
    refine hconst.congr fun n => ?_
    simp_rw [hF_norm n, integral_const_mul]
  have hswap : ∫ y : ℝ, Gz (2 + y * I) * (x : ℂ) ^ ((2 + y * I) + 2) *
      ArtinLayerB.ker3 (2 + y * I) = ∑' n : ℕ, ∫ y : ℝ, F n y := by
    have hpt : (fun y : ℝ => Gz (2 + y * I) * (x : ℂ) ^ ((2 + y * I) + 2) *
        ArtinLayerB.ker3 (2 + y * I)) = fun y : ℝ => ∑' n : ℕ, F n y := by
      ext y
      rw [hld y, ← tsum_mul_right, ← tsum_mul_right]
    rw [hpt, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  rw [hswap, Complex.real_smul, ← tsum_mul_left]
  simp_rw [← Complex.real_smul]
  have hterm_eval : ∀ n : ℕ,
      (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ, F n y) =
      if (n : ℝ) < x then (((1 / 2 : ℝ) * (Λ n * (x - n) ^ 2) : ℝ) : ℂ) else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [F, LSeries.term_zero, zero_mul, integral_zero, smul_zero, Nat.cast_zero, hx,
        ↓reduceIte, ArithmeticFunction.map_zero, zero_mul, mul_zero, Complex.ofReal_zero]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnx_pos : 0 < (n : ℝ) / x := div_pos hn_pos hx
      have hterm_eq : (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ, F n y) =
          (Λ n : ℂ) * (x : ℂ) ^ 2 * mellinInv 2 ArtinLayerB.ker3 ((n : ℝ) / x) := by
        unfold mellinInv
        rw [Complex.real_smul, Complex.real_smul]
        conv_rhs =>
          rw [← mul_assoc, mul_comm ((Λ n : ℂ) * (x : ℂ) ^ 2),
            mul_assoc, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [F, LSeries.term_of_ne_zero hn, smul_eq_mul]
        set s : ℂ := 2 + y * I
        have hcpow : (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s / (n : ℂ) ^ s := by
          have hn0 : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
          have hnx0 : (((n : ℝ) / x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnx_pos.ne'
          rw [Complex.cpow_def_of_ne_zero hnx0, Complex.cpow_def_of_ne_zero hx0,
            Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast n,
            ← Complex.ofReal_log hnx_pos.le, ← Complex.ofReal_log hx.le,
            ← Complex.ofReal_log hn_pos.le, Real.log_div hn_pos.ne' hx.ne',
            ← Complex.exp_sub]
          congr 1; push_cast; ring
        have hx2 : (x : ℂ) ^ (s + 2) = (x : ℂ) ^ 2 * (x : ℂ) ^ s := by
          rw [Complex.cpow_add _ _ hx0, Complex.cpow_two, mul_comm]
        simp only [Complex.ofReal_ofNat]
        rw [hcpow, hx2]
        ring
      rw [hterm_eq, ArtinLayerB.mellinInv_ker3 hnx_pos]
      have hlt_iff : (n : ℝ) / x < 1 ↔ (n : ℝ) < x := div_lt_one hx
      simp only [hlt_iff]
      split_ifs with hlt
      · push_cast
        field_simp
      · simp
  simp_rw [hterm_eval]
  rw [tsum_eq_sum (s := Finset.range ⌈x⌉₊) (fun n hn => by
    have hge : x ≤ (n : ℝ) := by
      have : ⌈x⌉₊ ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
      exact (Nat.le_ceil x).trans (by exact_mod_cast this)
    simp [not_lt.mpr hge])]
  unfold psi2
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hlt : (n : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
  simp [hlt]

/-! ### The relative second difference -/

/-- The second difference of `psi2` with step `δ z`, divided by `(δ z)²`. -/
def Sd (δ z : ℝ) : ℝ :=
  (psi2 (z + 2 * (δ * z)) - 2 * psi2 (z + δ * z) + psi2 z) / (δ * z) ^ 2

/-- `κ_δ(s) = ((1 + 2δ)^{s+2} - 2 (1 + δ)^{s+2} + 1) / δ² · ker3 s`. -/
def kap (δ : ℝ) (s : ℂ) : ℂ :=
  ((((1 + 2 * δ : ℝ) : ℂ) ^ (s + 2) - 2 * (((1 + δ : ℝ) : ℂ) ^ (s + 2)) + 1) / (δ : ℂ) ^ 2) *
    ArtinLayerB.ker3 s

lemma cpow_mul_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℂ) :
    (((a * b : ℝ)) : ℂ) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ w := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha hb]

/-- **Perron's formula for `Sd`.** -/
theorem Sd_eq_integral {δ z : ℝ} (hδ : 0 < δ) (hz : 0 < z) :
    ((Sd δ z : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ y : ℝ, Gz (2 + y * I) * (z : ℂ) ^ (2 + y * I) * kap δ (2 + y * I) := by
  set a : ℝ := z + 2 * (δ * z)
  set b : ℝ := z + δ * z
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have ha' : a = z * (1 + 2 * δ) := by ring
  have hb' : b = z * (1 + δ) := by ring
  let F : ℝ → ℝ → ℂ := fun u y => Gz (2 + y * I) * (u : ℂ) ^ ((2 + y * I) + 2) *
    ArtinLayerB.ker3 (2 + y * I)
  have hS : ((Sd δ z : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℝ) • (((∫ y, F a y) - 2 * (∫ y, F b y) +
      ∫ y, F z y) / ((δ : ℂ) * z) ^ 2) := by
    unfold Sd
    push_cast
    rw [psi2_eq_integral ha, psi2_eq_integral hb, psi2_eq_integral hz]
    simp only [Complex.real_smul, F]
    push_cast
    ring
  rw [hS]
  congr 1
  have hcomb : (∫ y, (F a y - 2 * F b y + F z y)) = (∫ y, F a y) - 2 * (∫ y, F b y) +
      ∫ y, F z y := by
    have i1 : Integrable fun y => F a y - 2 * F b y :=
      (integrable_perron ha).sub ((integrable_perron hb).const_mul 2)
    rw [integral_add (f := fun y => F a y - 2 * F b y) (g := fun y => F z y) i1
      (integrable_perron hz), integral_sub (f := fun y => F a y) (g := fun y => 2 * F b y)
      (integrable_perron ha) ((integrable_perron hb).const_mul 2), integral_const_mul]
  rw [← hcomb, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  set s : ℂ := 2 + y * I
  simp only [F]
  rw [ha', hb', cpow_mul_ofReal hz.le (by positivity), cpow_mul_ofReal hz.le (by positivity)]
  have hzs : (z : ℂ) ^ (s + 2) = (z : ℂ) ^ s * (z : ℂ) ^ 2 := by
    rw [Complex.cpow_add _ _ hz0, Complex.cpow_two]
  unfold kap
  rw [hzs]
  field_simp
  ring

/-- `Sd` of `x (1 + h)` minus `Sd` of `x`, as one Perron integral. -/
theorem Sd_sub_eq_integral {δ h x : ℝ} (hδ : 0 < δ) (hh : 0 ≤ h) (hx : 0 < x) :
    ((Sd δ (x * (1 + h)) - Sd δ x : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, Gz (2 + y * I) * ((x : ℂ) ^ (2 + y * I) *
        ((((1 + h : ℝ) : ℂ) ^ (2 + y * I) - 1) * kap δ (2 + y * I))) := by
  have hxh : 0 < x * (1 + h) := by positivity
  have hint : ∀ u : ℝ, 0 < u → Integrable fun y : ℝ =>
      Gz (2 + y * I) * (u : ℂ) ^ (2 + y * I) * kap δ (2 + y * I) := by
    intro u hu
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    set a : ℝ := 1 + 2 * δ
    set b : ℝ := 1 + δ
    have h1 := ((integrable_perron (u := u * a) (by positivity)).sub
      ((integrable_perron (u := u * b) (by positivity)).const_mul 2)).add
      (integrable_perron hu)
    refine (h1.div_const (((δ : ℂ) * u) ^ 2)).congr
      (Filter.Eventually.of_forall fun y => ?_)
    set s : ℂ := 2 + y * I
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [cpow_mul_ofReal hu.le (by positivity), cpow_mul_ofReal hu.le (by positivity)]
    have hus : (u : ℂ) ^ (s + 2) = (u : ℂ) ^ s * (u : ℂ) ^ 2 := by
      rw [Complex.cpow_add _ _ hu0, Complex.cpow_two]
    have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    unfold kap
    rw [hus]
    field_simp
    ring
  rw [Complex.ofReal_sub, Sd_eq_integral hδ hxh, Sd_eq_integral hδ hx, ← smul_sub,
    ← integral_sub (hint _ hxh) (hint _ hx)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only []
  rw [cpow_mul_ofReal hx.le (by positivity)]
  ring

/-! ### The sandwich `ψ(z) ≤ Sd δ z ≤ ψ(z + 2 δ z)` -/

/-- The weight of `n` in `Sd`: the normalized second difference of `max (t - n) 0 ^ 2 / 2`. -/
private lemma second_diff_bounds {a y : ℝ} (hy : 0 < y) :
    let m : ℝ → ℝ := fun t => max t 0 ^ 2
    0 ≤ (m (a + 2 * y) - 2 * m (a + y) + m a) / (2 * y ^ 2) ∧
      (m (a + 2 * y) - 2 * m (a + y) + m a) / (2 * y ^ 2) ≤ 1 ∧
      (0 ≤ a → (m (a + 2 * y) - 2 * m (a + y) + m a) / (2 * y ^ 2) = 1) ∧
      (a + 2 * y ≤ 0 → (m (a + 2 * y) - 2 * m (a + y) + m a) / (2 * y ^ 2) = 0) := by
  intro m
  have hy2 : 0 < 2 * y ^ 2 := by positivity
  have hm : ∀ t, 0 ≤ t → m t = t ^ 2 := fun t ht => by simp [m, max_eq_left ht]
  have hm0 : ∀ t, t ≤ 0 → m t = 0 := fun t ht => by simp [m, max_eq_right ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hy2, zero_mul]
    rcases le_total 0 a with h | h
    · rw [hm _ (by linarith), hm _ (by linarith), hm _ h]; nlinarith
    rcases le_total 0 (a + y) with h' | h'
    · rw [hm _ (by linarith), hm _ h', hm0 _ h]; nlinarith
    rcases le_total 0 (a + 2 * y) with h'' | h''
    · rw [hm _ h'', hm0 _ h', hm0 _ h]; nlinarith
    · rw [hm0 _ h'', hm0 _ h', hm0 _ h]; norm_num
  · rw [div_le_iff₀ hy2, one_mul]
    rcases le_total 0 a with h | h
    · rw [hm _ (by linarith), hm _ (by linarith), hm _ h]; nlinarith
    rcases le_total 0 (a + y) with h' | h'
    · rw [hm _ (by linarith), hm _ h', hm0 _ h]; nlinarith
    rcases le_total 0 (a + 2 * y) with h'' | h''
    · rw [hm _ h'', hm0 _ h', hm0 _ h]; nlinarith
    · rw [hm0 _ h'', hm0 _ h', hm0 _ h]; nlinarith
  · intro h
    rw [hm _ (by linarith), hm _ (by linarith), hm _ h, div_eq_one_iff_eq hy2.ne']
    ring
  · intro h
    rw [hm0 _ h, hm0 _ (by linarith), hm0 _ (by linarith)]
    simp

/-- `psi2 u` as a sum over any range containing all `n < u`. -/
private lemma psi2_eq_sum {u : ℝ} {N : ℕ} (hN : ⌈u⌉₊ ≤ N) :
    psi2 u = (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, Λ n * max (u - n) 0 ^ 2 := by
  unfold psi2
  congr 1
  rw [← Finset.sum_range_add_sum_Ico _ hN]
  have h2 : ∑ n ∈ Finset.Ico ⌈u⌉₊ N, Λ n * max (u - n) 0 ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have : u ≤ n := (Nat.le_ceil u).trans (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
    rw [max_eq_right (by linarith)]; ring
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  have : (n : ℝ) < u := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
  rw [max_eq_left (by linarith)]

/-- `ψ(x)` as a sum of `Λ n` over `n ∈ range N` with `n ≤ x`. -/
private lemma psi_eq_sum_filter {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊x⌋₊ < N) :
    Chebyshev.psi x = ∑ n ∈ Finset.range N, if (n : ℝ) ≤ x then Λ n else 0 := by
  unfold Chebyshev.psi
  rw [← Finset.sum_filter]
  have hset : (Finset.range N).filter (fun n : ℕ => (n : ℝ) ≤ x) =
      insert 0 (Finset.Ioc 0 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨_, h⟩
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, Nat.le_floor h⟩
    · rintro (rfl | ⟨_, h⟩)
      · exact ⟨by omega, by simpa using hx⟩
      · exact ⟨by omega, (Nat.le_floor_iff hx).mp h⟩
  rw [hset, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]

theorem psi_le_Sd {δ z : ℝ} (hδ : 0 < δ) (hz : 0 < z) : Chebyshev.psi z ≤ Sd δ z := by
  set y : ℝ := δ * z with hy_def
  have hy : 0 < y := by positivity
  set N : ℕ := ⌈z + 2 * y⌉₊ + 1
  have hN1 : ⌈z + 2 * y⌉₊ ≤ N := by omega
  have hN2 : ⌈z + y⌉₊ ≤ N := (Nat.ceil_mono (by linarith)).trans hN1
  have hN3 : ⌈z⌉₊ ≤ N := (Nat.ceil_mono (by linarith)).trans hN1
  have hc2 : ⌈z⌉₊ ≤ ⌈z + 2 * y⌉₊ := Nat.ceil_mono (by linarith)
  have hNf : ⌊z⌋₊ < N := (Nat.floor_le_ceil z).trans_lt (by omega)
  unfold Sd
  rw [← hy_def, psi2_eq_sum hN1, psi2_eq_sum hN2, psi2_eq_sum hN3, psi_eq_sum_filter hz.le hNf]
  rw [le_div_iff₀ (by positivity)]
  have key : ∀ n ∈ Finset.range N, (if (n : ℝ) ≤ z then Λ n else 0) * y ^ 2 ≤
      (1 / 2) * (Λ n * max (z + 2 * y - n) 0 ^ 2) - 2 * ((1 / 2) * (Λ n * max (z + y - n) 0 ^ 2))
        + (1 / 2) * (Λ n * max (z - n) 0 ^ 2) := by
    intro n _
    have hb := second_diff_bounds (a := z - n) hy
    simp only at hb
    have e1 : z + 2 * y - n = (z - n) + 2 * y := by ring
    have e2 : z + y - n = (z - n) + y := by ring
    rw [e1, e2]
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    split_ifs with hn
    · have h1 := hb.2.2.1 (by linarith)
      rw [div_eq_one_iff_eq (by positivity)] at h1
      nlinarith
    · have h0 := hb.1
      rw [le_div_iff₀ (by positivity), zero_mul] at h0
      nlinarith
  calc (∑ n ∈ Finset.range N, (if (n : ℝ) ≤ z then Λ n else 0)) * y ^ 2
      = ∑ n ∈ Finset.range N, (if (n : ℝ) ≤ z then Λ n else 0) * y ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ n ∈ Finset.range N, ((1 / 2) * (Λ n * max (z + 2 * y - n) 0 ^ 2) -
          2 * ((1 / 2) * (Λ n * max (z + y - n) 0 ^ 2)) + (1 / 2) * (Λ n * max (z - n) 0 ^ 2)) :=
        Finset.sum_le_sum key
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]

theorem Sd_le_psi {δ z : ℝ} (hδ : 0 < δ) (hz : 0 < z) :
    Sd δ z ≤ Chebyshev.psi (z + 2 * (δ * z)) := by
  set y : ℝ := δ * z with hy_def
  have hy : 0 < y := by positivity
  set N : ℕ := ⌈z + 2 * y⌉₊ + 1
  have hN1 : ⌈z + 2 * y⌉₊ ≤ N := by omega
  have hN2 : ⌈z + y⌉₊ ≤ N := (Nat.ceil_mono (by linarith)).trans hN1
  have hN3 : ⌈z⌉₊ ≤ N := (Nat.ceil_mono (by linarith)).trans hN1
  have hNf : ⌊z + 2 * y⌋₊ < N := (Nat.floor_le_ceil _).trans_lt (by omega)
  unfold Sd
  rw [← hy_def, psi2_eq_sum hN1, psi2_eq_sum hN2, psi2_eq_sum hN3,
    psi_eq_sum_filter (by linarith) hNf]
  rw [div_le_iff₀ (by positivity)]
  have key : ∀ n ∈ Finset.range N,
      (1 / 2) * (Λ n * max (z + 2 * y - n) 0 ^ 2) - 2 * ((1 / 2) * (Λ n * max (z + y - n) 0 ^ 2))
        + (1 / 2) * (Λ n * max (z - n) 0 ^ 2) ≤
      (if (n : ℝ) ≤ z + 2 * y then Λ n else 0) * y ^ 2 := by
    intro n _
    have hb := second_diff_bounds (a := z - n) hy
    simp only at hb
    have e1 : z + 2 * y - n = (z - n) + 2 * y := by ring
    have e2 : z + y - n = (z - n) + y := by ring
    rw [e1, e2]
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    split_ifs with hn
    · have h1 := hb.2.1
      rw [div_le_iff₀ (by positivity), one_mul] at h1
      nlinarith
    · have h1 := hb.2.2.2 (by linarith [not_le.mp hn])
      rw [div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · nlinarith
      · nlinarith
  calc (1 / 2) * ∑ n ∈ Finset.range N, Λ n * max (z + 2 * y - n) 0 ^ 2 -
        2 * ((1 / 2) * ∑ n ∈ Finset.range N, Λ n * max (z + y - n) 0 ^ 2) +
        (1 / 2) * ∑ n ∈ Finset.range N, Λ n * max (z - n) 0 ^ 2
      = ∑ n ∈ Finset.range N, ((1 / 2) * (Λ n * max (z + 2 * y - n) 0 ^ 2) -
          2 * ((1 / 2) * (Λ n * max (z + y - n) 0 ^ 2)) + (1 / 2) * (Λ n * max (z - n) 0 ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ n ∈ Finset.range N, (if (n : ℝ) ≤ z + 2 * y then Λ n else 0) * y ^ 2 :=
        Finset.sum_le_sum key
    _ = (∑ n ∈ Finset.range N, (if (n : ℝ) ≤ z + 2 * y then Λ n else 0)) * y ^ 2 :=
        (Finset.sum_mul _ _ _).symm

/-- Short sums of `Λ`: `ψ(z + a) - ψ(z) ≤ (a + 1) log (z + a)`. -/
theorem psi_add_sub_le {z a : ℝ} (hz : 1 ≤ z) (ha : 0 ≤ a) :
    Chebyshev.psi (z + a) - Chebyshev.psi z ≤ (a + 1) * Real.log (z + a) := by
  unfold Chebyshev.psi
  have hle : ⌊z⌋₊ ≤ ⌊z + a⌋₊ := Nat.floor_mono (by linarith)
  have hsplit : Finset.Ioc 0 ⌊z + a⌋₊ = Finset.Ioc 0 ⌊z⌋₊ ∪ Finset.Ioc ⌊z⌋₊ ⌊z + a⌋₊ := by
    rw [Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hle]
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 => by
    simp only [Finset.mem_Ioc] at h1 h2; omega), add_sub_cancel_left]
  have hcard : ((Finset.Ioc ⌊z⌋₊ ⌊z + a⌋₊).card : ℝ) ≤ a + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub hle]
    have h1 : (⌊z + a⌋₊ : ℝ) ≤ z + a := Nat.floor_le (by linarith)
    have h2 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
    linarith
  have hterm : ∀ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + a⌋₊, Λ n ≤ Real.log (z + a) := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by linarith) ?_)
    exact (Nat.cast_le.mpr hn'.2).trans (Nat.floor_le (by linarith))
  calc ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + a⌋₊, Λ n
      ≤ ∑ _n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + a⌋₊, Real.log (z + a) := Finset.sum_le_sum hterm
    _ = (Finset.Ioc ⌊z⌋₊ ⌊z + a⌋₊).card * Real.log (z + a) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (a + 1) * Real.log (z + a) :=
        mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by linarith))

end

end Cramer1936.LayerB
