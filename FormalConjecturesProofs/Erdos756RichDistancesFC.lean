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
public import FormalConjecturesProofs.Geometry2dDefs

/-!
# Erdős Problem 756: Rich Distances in the Plane

Clean-room formalization of Bhowmick's construction (arXiv:2407.01174) solving Erdős Problem 756
and its generalized variant `erdos_756.variants.bhowmick_general`.

For any `m ≥ 1` and sufficiently large `n`, we chain `m + 1` unit-radius regular `k`-gons sharing
consecutive edges (with `k = ⌊(n + 2m) / (m + 1)⌋`), plus `s = n - ((m + 1) k - 2 m)` additional
consecutive vertices along an `(m + 2)`-th regular `k`-gon. All `⌊(k - 1) / 2⌋ ≥ ⌊n / (2(m + 1))⌋`
distinct chord lengths occur with multiplicity at least `n + m`.
-/

@[expose] public section

open scoped Finset

section MetricDefs

variable {X : Type*} [MetricSpace X]

/-- The set of distances determined by a finite set of points in a metric space. -/
noncomputable def distanceSet (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

/-- The multiplicity of the distance `d` determined by `points`, that is, the number of unordered
pairs of distinct points at distance `d` apart. -/
noncomputable def distanceMultiplicity (points : Finset X) (d : ℝ) : ℕ :=
  #(points.offDiag.filter fun (pair : X × X) => dist pair.1 pair.2 = d) / 2

end MetricDefs

open Filter
open scoped EuclideanGeometry Asymptotics

namespace Erdos756

/-- The distances determined by `A` which occur for at least `k` many pairs of points of `A`. -/
noncomputable def richDistances (A : Finset ℝ²) (k : ℕ) : Finset ℝ :=
  (distanceSet A).filter fun d => k ≤ distanceMultiplicity A d

/-- The largest number of distinct distances that a set of `n` points in $\mathbb{R}^2$ can
determine, each of which occurs for more than `n` many pairs of points of the set. -/
noncomputable def maxRichDistances (n : ℕ) : ℕ :=
  sSup {(richDistances A (n + 1)).card | (A : Finset ℝ²) (_ : A.card = n)}

section PrivateConstruction

open scoped Classical

private noncomputable def toR2 (z : ℂ) : ℝ² :=
  WithLp.toLp 2 ![z.re, z.im]

private lemma dist_toR2 (z w : ℂ) : dist (toR2 z) (toR2 w) = ‖z - w‖ := by
  rw [EuclideanSpace.dist_eq, Complex.norm_def]
  congr 1
  simp [toR2, Fin.sum_univ_two, Real.dist_eq, Complex.normSq_apply]
  ring

private lemma toR2_injective : Function.Injective toR2 := by
  intro z w h
  have hd : dist (toR2 z) (toR2 w) = 0 := by rw [h, dist_self]
  rw [dist_toR2, norm_eq_zero, sub_eq_zero] at hd
  exact hd

private lemma norm_exp_sub_exp_mul_I (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((x - y) / 2)| := by
  have h1 : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((((x + y) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.sin ((x - y) / 2) : ℝ) : ℂ) * Complex.I) := by
    have hx : ((x : ℂ) * Complex.I) =
        (((x + y) / 2 : ℝ) : ℂ) * Complex.I + (((x - y) / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hy : ((y : ℂ) * Complex.I) =
        (((x + y) / 2 : ℝ) : ℂ) * Complex.I + (((-((x - y) / 2) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hx, hy, Complex.exp_add, Complex.exp_add, ← mul_sub]
    congr 1
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_sin, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_mul, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma exp_add_exp_eq_two_cos (x y : ℝ) :
    Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) +
    Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.cos y : ℝ) : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
  have h1 : (((x - y : ℝ) : ℂ) * Complex.I) =
      (x : ℂ) * Complex.I + (((-y : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have h2 : (((x + y : ℝ) : ℂ) * Complex.I) =
      (x : ℂ) * Complex.I + ((y : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_add, mul_comm (Complex.exp _)]
  congr 1
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma exp_add_two_pi_mul_I (x : ℝ) :
    Complex.exp (((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) := by
  have h : (((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      (x : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private noncomputable def polyAngle (k j : ℕ) : ℝ :=
  (2 * (j : ℝ) + 1) * Real.pi / (k : ℝ)

private noncomputable def unitVert (k j : ℕ) : ℂ :=
  Complex.exp ((polyAngle k j : ℂ) * Complex.I)

private noncomputable def chordDist (k δ : ℕ) : ℝ :=
  2 * Real.sin ((δ : ℝ) * Real.pi / (k : ℝ))

private noncomputable def apothem (k : ℕ) : ℝ :=
  Real.cos (Real.pi / (k : ℝ))

private noncomputable def oddAngle (k : ℕ) : ℝ :=
  if Even k then 0 else Real.pi / (k : ℝ)

private noncomputable def stepDir (k t : ℕ) : ℂ :=
  if Even t then 1 else Complex.exp ((oddAngle k : ℂ) * Complex.I)

private noncomputable def stepVec (k t : ℕ) : ℂ :=
  ((2 * apothem k : ℝ) : ℂ) * stepDir k t

private noncomputable def center (k : ℕ) : ℕ → ℂ
  | 0 => 0
  | t + 1 => center k t + stepVec k t

private noncomputable def vert (k t j : ℕ) : ℂ :=
  center k t + (-1 : ℂ) ^ t * unitVert k j

private def sharedIdx (k t : ℕ) : ℕ :=
  if Even t then k - 1
  else if Even k then k / 2 - 1
  else k / 2

private noncomputable def poly (k t : ℕ) : Finset ℝ² :=
  (Finset.range k).image fun j => toR2 (vert k t j)

private noncomputable def chain (k r : ℕ) : Finset ℝ² :=
  (Finset.range r).biUnion (poly k)

private noncomputable def tailVerts (k m s : ℕ) : Finset ℝ² :=
  (Finset.Icc 1 s).image fun i =>
    toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k))

private noncomputable def bhowmickSet (k m s : ℕ) : Finset ℝ² :=
  chain k (m + 1) ∪ tailVerts k m s

private lemma norm_unitVert (k j : ℕ) : ‖unitVert k j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma norm_stepDir (k t : ℕ) : ‖stepDir k t‖ = 1 := by
  unfold stepDir
  split_ifs
  · simp
  · exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_vert_sub_center (k t j : ℕ) : ‖vert k t j - center k t‖ = 1 := by
  rw [vert, add_sub_cancel_left, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_unitVert]

private lemma unitVert_add_period {k : ℕ} (hk : 0 < k) (j : ℕ) :
    unitVert k (j + k) = unitVert k j := by
  unfold unitVert polyAngle
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h : (2 * ((j + k : ℕ) : ℝ) + 1) * Real.pi / (k : ℝ) =
      (2 * (j : ℝ) + 1) * Real.pi / (k : ℝ) + 2 * Real.pi := by
    push_cast
    field_simp [hk0]
    ring
  rw [h, exp_add_two_pi_mul_I]

private lemma unitVert_mod {k : ℕ} (hk : 0 < k) (j : ℕ) :
    unitVert k (j % k) = unitVert k j := by
  have haux : ∀ q r : ℕ, unitVert k (r + q * k) = unitVert k r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * k = (r + q * k) + k by ring, unitVert_add_period hk, ih]
  have hdiv := Nat.mod_add_div j k
  conv_rhs => rw [← hdiv, mul_comm k]
  exact (haux (j / k) (j % k)).symm

private lemma norm_unitVert_sub (k j₁ j₂ : ℕ) :
    ‖unitVert k j₁ - unitVert k j₂‖ =
      2 * |Real.sin (((j₁ : ℝ) - (j₂ : ℝ)) * Real.pi / (k : ℝ))| := by
  unfold unitVert polyAngle
  rw [norm_exp_sub_exp_mul_I]
  congr 3
  ring

private lemma norm_vert_sub (k t j₁ j₂ : ℕ) :
    ‖vert k t j₁ - vert k t j₂‖ = ‖unitVert k j₁ - unitVert k j₂‖ := by
  have h : vert k t j₁ - vert k t j₂ = (-1 : ℂ) ^ t * (unitVert k j₁ - unitVert k j₂) := by
    unfold vert; ring
  rw [h, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

private lemma dist_toR2_vert_step {k : ℕ} (hk : 0 < k) (t j δ : ℕ) (hδ : δ ≤ (k - 1) / 2) :
    dist (toR2 (vert k t j)) (toR2 (vert k t ((j + δ) % k))) = chordDist k δ := by
  rw [dist_toR2, norm_vert_sub, unitVert_mod hk, norm_unitVert_sub, chordDist]
  have hsub : ((j : ℝ) - ((j + δ : ℕ) : ℝ)) * Real.pi / (k : ℝ) =
      -((δ : ℝ) * Real.pi / (k : ℝ)) := by
    push_cast; ring
  rw [hsub, Real.sin_neg, abs_neg]
  have hnonneg : 0 ≤ Real.sin ((δ : ℝ) * Real.pi / (k : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      rw [div_le_iff₀ hkpos]
      have hδk : (δ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : δ ≤ k)
      nlinarith [Real.pi_pos]
  rw [abs_of_nonneg hnonneg]

private lemma unitVert_inj_on_range {k : ℕ} (hk : 0 < k) :
    Set.InjOn (unitVert k) (Finset.range k : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  by_contra hne
  have h0 : ‖unitVert k j₁ - unitVert k j₂‖ = 0 := by rw [heq, sub_self, norm_zero]
  rw [norm_unitVert_sub] at h0
  have hsin : Real.sin (((j₁ : ℝ) - (j₂ : ℝ)) * Real.pi / (k : ℝ)) = 0 := by
    have : |Real.sin (((j₁ : ℝ) - (j₂ : ℝ)) * Real.pi / (k : ℝ))| = 0 := by linarith
    exact abs_eq_zero.mp this
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < ((j₂ : ℝ) - (j₁ : ℝ)) * Real.pi / (k : ℝ) := by
      have : (j₁ : ℝ) < (j₂ : ℝ) := Nat.cast_lt.mpr hlt
      exact div_pos (mul_pos (sub_pos.mpr this) Real.pi_pos) hkpos
    have hltpi : ((j₂ : ℝ) - (j₁ : ℝ)) * Real.pi / (k : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hkpos]
      have : (j₂ : ℝ) - (j₁ : ℝ) < (k : ℝ) := by
        have h1 : (j₂ : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hj₂
        have h2 : (0 : ℝ) ≤ (j₁ : ℝ) := Nat.cast_nonneg j₁
        linarith
      nlinarith [Real.pi_pos]
    have hgt0 := Real.sin_pos_of_pos_of_lt_pi hpos hltpi
    have hneg : ((j₁ : ℝ) - (j₂ : ℝ)) * Real.pi / (k : ℝ) =
        -(((j₂ : ℝ) - (j₁ : ℝ)) * Real.pi / (k : ℝ)) := by ring
    rw [hneg, Real.sin_neg] at hsin
    linarith
  · have hpos : 0 < ((j₁ : ℝ) - (j₂ : ℝ)) * Real.pi / (k : ℝ) := by
      have : (j₂ : ℝ) < (j₁ : ℝ) := Nat.cast_lt.mpr hgt
      exact div_pos (mul_pos (sub_pos.mpr this) Real.pi_pos) hkpos
    have hltpi : ((j₁ : ℝ) - (j₂ : ℝ)) * Real.pi / (k : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hkpos]
      have : (j₁ : ℝ) - (j₂ : ℝ) < (k : ℝ) := by
        have h1 : (j₁ : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hj₁
        have h2 : (0 : ℝ) ≤ (j₂ : ℝ) := Nat.cast_nonneg j₂
        linarith
      nlinarith [Real.pi_pos]
    have hgt0 := Real.sin_pos_of_pos_of_lt_pi hpos hltpi
    linarith

private lemma toR2_vert_inj_on_range {k : ℕ} (hk : 0 < k) (t : ℕ) :
    Set.InjOn (fun j => toR2 (vert k t j)) (Finset.range k : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ heq
  have hv : vert k t j₁ = vert k t j₂ := toR2_injective heq
  have h0 : ‖unitVert k j₁ - unitVert k j₂‖ = 0 := by
    rw [← norm_vert_sub k t j₁ j₂, hv, sub_self, norm_zero]
  rw [norm_eq_zero, sub_eq_zero] at h0
  exact unitVert_inj_on_range hk hj₁ hj₂ h0

private lemma card_poly {k : ℕ} (hk : 0 < k) (t : ℕ) : (poly k t).card = k := by
  rw [poly, Finset.card_image_of_injOn (toR2_vert_inj_on_range hk t), Finset.card_range]

private lemma chordDist_strictMonoOn {k : ℕ} (hk : 3 ≤ k) :
    StrictMonoOn (chordDist k) (Finset.Icc 1 ((k - 1) / 2) : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  unfold chordDist
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (a : ℝ) * Real.pi / (k : ℝ) < (b : ℝ) * Real.pi / (k : ℝ) := by
    apply div_lt_div_of_pos_right _ hkpos
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) Real.pi_pos
  have ha_mem : (a : ℝ) * Real.pi / (k : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · have : (0 : ℝ) ≤ (a : ℝ) * Real.pi / (k : ℝ) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 2)]
      have h2a : (2 * a : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * a ≤ k)
      nlinarith [Real.pi_pos]
  have hb_mem : (b : ℝ) * Real.pi / (k : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · have : (0 : ℝ) ≤ (b : ℝ) * Real.pi / (k : ℝ) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 2)]
      have h2b : (2 * b : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ k)
      nlinarith [Real.pi_pos]
  have hsin := Real.strictMonoOn_sin ha_mem hb_mem hlt
  linarith

private lemma apothem_gt_sqrt_two_div_two {k : ℕ} (hk : 5 ≤ k) :
    Real.sqrt 2 / 2 < apothem k := by
  unfold apothem
  rw [← Real.cos_pi_div_four]
  apply Real.strictAntiOn_cos
  · constructor
    · positivity
    · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hkpos]
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith [Real.pi_pos]
  · constructor <;> linarith [Real.pi_pos]
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h4k : (4 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 4 < k)
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) h4k

private lemma apothem_pos {k : ℕ} (hk : 5 ≤ k) : 0 < apothem k := by
  have h := apothem_gt_sqrt_two_div_two hk
  have hs : 0 < Real.sqrt 2 / 2 := by positivity
  linarith

private lemma two_mul_apothem_sq_gt_one {k : ℕ} (hk : 5 ≤ k) :
    1 < 2 * (apothem k) ^ 2 := by
  have h := apothem_gt_sqrt_two_div_two hk
  have hs : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hsq : (Real.sqrt 2 / 2) ^ 2 < (apothem k) ^ 2 := by nlinarith
  have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith

private lemma stepVec_re_gt_one {k : ℕ} (hk : 5 ≤ k) (t : ℕ) :
    1 < (stepVec k t).re := by
  have hdir : apothem k ≤ (stepDir k t).re := by
    unfold stepDir oddAngle
    split_ifs with ht hke
    · simp only [Complex.one_re]
      exact Real.cos_le_one _
    · simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.one_re]
      exact Real.cos_le_one _
    · rw [Complex.exp_ofReal_mul_I_re]
      rfl
  have hre : (stepVec k t).re = 2 * apothem k * (stepDir k t).re := by
    unfold stepVec
    simp [Complex.mul_re]
  rw [hre]
  have hpos := apothem_pos hk
  have hgt := two_mul_apothem_sq_gt_one hk
  nlinarith

private lemma center_re_gap {k : ℕ} (hk : 5 ≤ k) {t₁ t₂ : ℕ} (h : t₁ + 2 ≤ t₂) :
    (center k t₁).re + 2 < (center k t₂).re := by
  induction t₂ with
  | zero => omega
  | succ t₂ ih =>
    have hstep := stepVec_re_gt_one hk t₂
    have hre : (center k (t₂ + 1)).re = (center k t₂).re + (stepVec k t₂).re := by
      simp [center]
    rcases eq_or_lt_of_le (show t₁ + 1 ≤ t₂ by omega) with rfl | hlt
    · have hstep0 := stepVec_re_gt_one hk t₁
      have hre0 : (center k (t₁ + 1)).re = (center k t₁).re + (stepVec k t₁).re := by
        simp [center]
      linarith
    · have := ih (by omega)
      linarith

private lemma poly_disjoint_of_gap {k : ℕ} (hk : 5 ≤ k) {t₁ t₂ : ℕ} (h : t₁ + 2 ≤ t₂) :
    Disjoint (poly k t₁) (poly k t₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [poly, Finset.mem_image] at hx₁ hx₂
  rcases hx₁ with ⟨j₁, -, rfl⟩
  rcases hx₂ with ⟨j₂, -, hEq⟩
  have hv : vert k t₁ j₁ = vert k t₂ j₂ := toR2_injective hEq.symm
  have hb₁ : |(vert k t₁ j₁ - center k t₁).re| ≤ 1 := by
    calc |(vert k t₁ j₁ - center k t₁).re|
        ≤ ‖vert k t₁ j₁ - center k t₁‖ := Complex.abs_re_le_norm _
      _ = 1 := norm_vert_sub_center k t₁ j₁
  have hb₂ : |(vert k t₂ j₂ - center k t₂).re| ≤ 1 := by
    calc |(vert k t₂ j₂ - center k t₂).re|
        ≤ ‖vert k t₂ j₂ - center k t₂‖ := Complex.abs_re_le_norm _
      _ = 1 := norm_vert_sub_center k t₂ j₂
  have h1 : (vert k t₁ j₁).re ≤ (center k t₁).re + 1 := by
    have := (abs_le.mp hb₁).2
    simp only [Complex.sub_re] at this
    linarith
  have h2 : (center k t₂).re - 1 ≤ (vert k t₂ j₂).re := by
    have := (abs_le.mp hb₂).1
    simp only [Complex.sub_re] at this
    linarith
  have hgap := center_re_gap hk h
  have hreq : (vert k t₁ j₁).re = (vert k t₂ j₂).re := congrArg Complex.re hv
  linarith

private lemma unit_circle_inter_eq_or {e z₁ z₂ z : ℂ} {r : ℝ}
    (hr : 0 < r) (he : ‖e‖ = 1)
    (hz₁ : ‖z₁‖ = 1) (hz₁' : ‖z₁ - ((2 * r : ℝ) : ℂ) * e‖ = 1)
    (hz₂ : ‖z₂‖ = 1) (hz₂' : ‖z₂ - ((2 * r : ℝ) : ℂ) * e‖ = 1)
    (hz : ‖z‖ = 1) (hz' : ‖z - ((2 * r : ℝ) : ℂ) * e‖ = 1)
    (hne : z₁ ≠ z₂) :
    z = z₁ ∨ z = z₂ := by
  have he_mul : e * starRingEnd ℂ e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
    norm_num
  have he_mul' : starRingEnd ℂ e * e = 1 := by rw [mul_comm, he_mul]
  have hcoord : ∀ w : ℂ, ‖w‖ = 1 → ‖w - ((2 * r : ℝ) : ℂ) * e‖ = 1 →
      (w * starRingEnd ℂ e).re = r ∧ (w * starRingEnd ℂ e).im ^ 2 = 1 - r ^ 2 := by
    intro w hw hw'
    set v := w * starRingEnd ℂ e
    have hv1 : ‖v‖ = 1 := by
      rw [norm_mul, hw, Complex.norm_conj, he, mul_one]
    have hvsub : v - ((2 * r : ℝ) : ℂ) = (w - ((2 * r : ℝ) : ℂ) * e) * starRingEnd ℂ e := by
      dsimp only [v]
      rw [sub_mul, mul_assoc, he_mul, mul_one]
    have hv2 : ‖v - ((2 * r : ℝ) : ℂ)‖ = 1 := by
      rw [hvsub, norm_mul, hw', Complex.norm_conj, he, mul_one]
    have hsq1 : v.re ^ 2 + v.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq v
      rw [Complex.normSq_apply, hv1] at h
      nlinarith
    have hsq2 : (v.re - 2 * r) ^ 2 + v.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (v - ((2 * r : ℝ) : ℂ))
      rw [Complex.normSq_apply, hv2] at h
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h
      nlinarith
    have hv_re : v.re = r := by nlinarith
    exact ⟨hv_re, by nlinarith⟩
  obtain ⟨hr₁, hi₁⟩ := hcoord z₁ hz₁ hz₁'
  obtain ⟨hr₂, hi₂⟩ := hcoord z₂ hz₂ hz₂'
  obtain ⟨hrz, hiz⟩ := hcoord z hz hz'
  have hvne : z₁ * starRingEnd ℂ e ≠ z₂ * starRingEnd ℂ e := by
    intro h
    apply hne
    have := congrArg (· * e) h
    simpa only [mul_assoc, he_mul', mul_one] using this
  have him_ne : (z₁ * starRingEnd ℂ e).im ≠ (z₂ * starRingEnd ℂ e).im := by
    intro h
    apply hvne
    exact Complex.ext (by linarith) h
  have hneg : (z₂ * starRingEnd ℂ e).im = -(z₁ * starRingEnd ℂ e).im := by
    have hsq : (z₂ * starRingEnd ℂ e).im ^ 2 = (z₁ * starRingEnd ℂ e).im ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact absurd h.symm him_ne
    · exact h
  have hzsq : (z * starRingEnd ℂ e).im ^ 2 = (z₁ * starRingEnd ℂ e).im ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzsq with h | h
  · left
    have hv : z * starRingEnd ℂ e = z₁ * starRingEnd ℂ e := Complex.ext (by linarith) h
    have := congrArg (· * e) hv
    simpa only [mul_assoc, he_mul', mul_one] using this
  · right
    have hv : z * starRingEnd ℂ e = z₂ * starRingEnd ℂ e := Complex.ext (by linarith) (by linarith)
    have := congrArg (· * e) hv
    simpa only [mul_assoc, he_mul', mul_one] using this

private lemma sharedIdx_lt {k : ℕ} (hk : 5 ≤ k) (t : ℕ) : sharedIdx k t < k := by
  unfold sharedIdx
  split_ifs <;> omega

private lemma sharedIdx_succ_mod_ne {k : ℕ} (hk : 5 ≤ k) (t : ℕ) :
    sharedIdx k t ≠ (sharedIdx k t + 1) % k := by
  unfold sharedIdx
  split_ifs
  · have hmod : (k - 1 + 1) % k = 0 := by
      rw [show k - 1 + 1 = k by omega, Nat.mod_self]
    rw [hmod]; omega
  · have hmod : (k / 2 - 1 + 1) % k = k / 2 := by
      rw [show k / 2 - 1 + 1 = k / 2 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma vert_shared_eq {k : ℕ} (hk : 5 ≤ k) (t : ℕ) :
    vert k t (sharedIdx k t) = vert k (t + 1) ((sharedIdx k t + 1) % k) ∧
    vert k t ((sharedIdx k t + 1) % k) = vert k (t + 1) (sharedIdx k t) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases ht : Even t
  · have ha : sharedIdx k t = k - 1 := by simp [sharedIdx, ht]
    have hb : (sharedIdx k t + 1) % k = 0 := by
      rw [ha, show k - 1 + 1 = k by omega, Nat.mod_self]
    rw [hb, ha]
    have hpow : (-1 : ℂ) ^ t = 1 := ht.neg_one_pow
    have hpow1 : (-1 : ℂ) ^ (t + 1) = -1 := by rw [pow_succ, hpow]; ring
    have hstep : stepVec k t = ((2 * apothem k : ℝ) : ℂ) := by
      simp [stepVec, stepDir, ht]
    have hsum : unitVert k (k - 1) + unitVert k 0 = ((2 * apothem k : ℝ) : ℂ) := by
      have h1 : unitVert k (k - 1) =
          Complex.exp (((0 - Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
        unfold unitVert polyAngle
        have hangle : (2 * ((k - 1 : ℕ) : ℝ) + 1) * Real.pi / (k : ℝ) =
            (0 - Real.pi / (k : ℝ)) + 2 * Real.pi := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          field_simp [hk0]
          ring
        rw [hangle, exp_add_two_pi_mul_I]
      have h2 : unitVert k 0 =
          Complex.exp (((0 + Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
        unfold unitVert polyAngle
        apply congrArg (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
        push_cast; ring
      rw [h1, h2, exp_add_exp_eq_two_cos]
      simp [apothem]
    have h1 : vert k t (k - 1) = vert k (t + 1) 0 := by
      simp only [vert, center]
      rw [hpow, hpow1, hstep, ← hsum]
      ring
    have h2 : vert k t 0 = vert k (t + 1) (k - 1) := by
      simp only [vert, center]
      rw [hpow, hpow1, hstep, ← hsum]
      ring
    exact ⟨h1, h2⟩
  · have hodd : Odd t := Nat.not_even_iff_odd.mp ht
    have hpow : (-1 : ℂ) ^ t = -1 := hodd.neg_one_pow
    have hpow1 : (-1 : ℂ) ^ (t + 1) = 1 := by rw [pow_succ, hpow]; ring
    by_cases hke : Even k
    · have ha : sharedIdx k t = k / 2 - 1 := by simp [sharedIdx, ht, hke]
      have hb : (sharedIdx k t + 1) % k = k / 2 := by
        rw [ha, show k / 2 - 1 + 1 = k / 2 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hb, ha]
      have hstep : stepVec k t = ((2 * apothem k : ℝ) : ℂ) := by
        simp [stepVec, stepDir, oddAngle, ht, hke]
      have hk2 : 2 * (k / 2) = k := by
        rcases hke with ⟨r, rfl⟩; omega
      have hsum : unitVert k (k / 2 - 1) + unitVert k (k / 2) = -((2 * apothem k : ℝ) : ℂ) := by
        have h1 : unitVert k (k / 2 - 1) =
            Complex.exp (((Real.pi - Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
          unfold unitVert polyAngle
          apply congrArg (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
          have hcast : ((k / 2 - 1 : ℕ) : ℝ) = (k : ℝ) / 2 - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k / 2), Nat.cast_one]
            have : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hk2
            linarith
          rw [hcast]
          field_simp [hk0]
          ring
        have h2 : unitVert k (k / 2) =
            Complex.exp (((Real.pi + Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
          unfold unitVert polyAngle
          apply congrArg (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
          have hcast : ((k / 2 : ℕ) : ℝ) = (k : ℝ) / 2 := by
            have : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hk2
            linarith
          rw [hcast]
          field_simp [hk0]
        rw [h1, h2, exp_add_exp_eq_two_cos, Complex.exp_pi_mul_I]
        simp [apothem]
      have h1 : vert k t (k / 2 - 1) = vert k (t + 1) (k / 2) := by
        simp only [vert, center]
        rw [hpow, hpow1, hstep]
        have hsub : ((2 * apothem k : ℝ) : ℂ) = -(unitVert k (k / 2 - 1) + unitVert k (k / 2)) := by
          rw [hsum, neg_neg]
        rw [hsub]; ring
      have h2 : vert k t (k / 2) = vert k (t + 1) (k / 2 - 1) := by
        simp only [vert, center]
        rw [hpow, hpow1, hstep]
        have hsub : ((2 * apothem k : ℝ) : ℂ) = -(unitVert k (k / 2 - 1) + unitVert k (k / 2)) := by
          rw [hsum, neg_neg]
        rw [hsub]; ring
      exact ⟨h1, h2⟩
    · have ha : sharedIdx k t = k / 2 := by simp [sharedIdx, ht, hke]
      have hb : (sharedIdx k t + 1) % k = k / 2 + 1 := by
        rw [ha, Nat.mod_eq_of_lt (by omega)]
      rw [hb, ha]
      have hstep : stepVec k t =
          ((2 * apothem k : ℝ) : ℂ) * Complex.exp (((Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
        simp [stepVec, stepDir, oddAngle, ht, hke]
      have hk2 : 2 * (k / 2) + 1 = k := by
        rcases Nat.not_even_iff_odd.mp hke with ⟨r, rfl⟩; omega
      have hsum : unitVert k (k / 2) + unitVert k (k / 2 + 1) = -stepVec k t := by
        have h1 : unitVert k (k / 2) =
            Complex.exp ((((Real.pi + Real.pi / (k : ℝ)) - Real.pi / (k : ℝ) : ℝ) : ℂ) *
              Complex.I) := by
          unfold unitVert polyAngle
          apply congrArg (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
          have hcast : 2 * ((k / 2 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk2
          rw [hcast]
          field_simp [hk0]
          ring
        have h2 : unitVert k (k / 2 + 1) =
            Complex.exp ((((Real.pi + Real.pi / (k : ℝ)) + Real.pi / (k : ℝ) : ℝ) : ℂ) *
              Complex.I) := by
          unfold unitVert polyAngle
          apply congrArg (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
          have hcast : ((k / 2 : ℕ) : ℝ) = ((k : ℝ) - 1) / 2 := by
            have : 2 * ((k / 2 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk2
            linarith
          push_cast
          rw [hcast]
          field_simp [hk0]
          ring
        rw [h1, h2, exp_add_exp_eq_two_cos, hstep]
        have hexp : Complex.exp (((Real.pi + Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) =
            -Complex.exp (((Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
          have : (((Real.pi + Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) =
              (Real.pi : ℂ) * Complex.I + ((Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
          ring
        rw [hexp, apothem]
        ring
      have h1 : vert k t (k / 2) = vert k (t + 1) (k / 2 + 1) := by
        simp only [vert, center]
        rw [hpow, hpow1]
        have hsub : stepVec k t = -(unitVert k (k / 2) + unitVert k (k / 2 + 1)) := by
          rw [hsum, neg_neg]
        rw [hsub]; ring
      have h2 : vert k t (k / 2 + 1) = vert k (t + 1) (k / 2) := by
        simp only [vert, center]
        rw [hpow, hpow1]
        have hsub : stepVec k t = -(unitVert k (k / 2) + unitVert k (k / 2 + 1)) := by
          rw [hsum, neg_neg]
        rw [hsub]; ring
      exact ⟨h1, h2⟩

private lemma poly_inter_succ {k : ℕ} (hk : 5 ≤ k) (t : ℕ) :
    poly k t ∩ poly k (t + 1) =
      {toR2 (vert k t (sharedIdx k t)), toR2 (vert k t ((sharedIdx k t + 1) % k))} := by
  set a := sharedIdx k t
  set b := (sharedIdx k t + 1) % k
  have ha : a < k := sharedIdx_lt hk t
  have hb : b < k := Nat.mod_lt _ (by omega)
  have hab : a ≠ b := sharedIdx_succ_mod_ne hk t
  obtain ⟨hsa, hsb⟩ := vert_shared_eq hk t
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx₁, hx₂⟩
    rw [poly, Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨j₁, -, rfl⟩
    rcases hx₂ with ⟨j₂, -, hEq⟩
    have hv : vert k t j₁ = vert k (t + 1) j₂ := toR2_injective hEq.symm
    have hcenter : center k (t + 1) - center k t =
        ((2 * apothem k : ℝ) : ℂ) * stepDir k t := by
      simp [center, stepVec]
    have hsub_eq : ∀ w : ℂ, w - center k (t + 1) =
        (w - center k t) - ((2 * apothem k : ℝ) : ℂ) * stepDir k t := by
      intro w; rw [← hcenter]; ring
    have hz₁ : ‖vert k t a - center k t‖ = 1 := norm_vert_sub_center k t a
    have hz₁' : ‖(vert k t a - center k t) - ((2 * apothem k : ℝ) : ℂ) * stepDir k t‖ = 1 := by
      rw [← hsub_eq, hsa]; exact norm_vert_sub_center k (t + 1) b
    have hz₂ : ‖vert k t b - center k t‖ = 1 := norm_vert_sub_center k t b
    have hz₂' : ‖(vert k t b - center k t) - ((2 * apothem k : ℝ) : ℂ) * stepDir k t‖ = 1 := by
      rw [← hsub_eq, hsb]; exact norm_vert_sub_center k (t + 1) a
    have hz : ‖vert k t j₁ - center k t‖ = 1 := norm_vert_sub_center k t j₁
    have hz' : ‖(vert k t j₁ - center k t) - ((2 * apothem k : ℝ) : ℂ) * stepDir k t‖ = 1 := by
      rw [← hsub_eq, hv]; exact norm_vert_sub_center k (t + 1) j₂
    have hne : vert k t a - center k t ≠ vert k t b - center k t := by
      intro h
      have h' : toR2 (vert k t a) = toR2 (vert k t b) := by
        congr 1; exact sub_left_inj.mp h
      exact hab (toR2_vert_inj_on_range (by omega) t
        (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb) h')
    rcases unit_circle_inter_eq_or (apothem_pos hk) (norm_stepDir k t)
        hz₁ hz₁' hz₂ hz₂' hz hz' hne with h | h
    · left; congr 1; exact sub_left_inj.mp h
    · right; congr 1; exact sub_left_inj.mp h
  · rintro (rfl | rfl)
    · refine ⟨Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩,
        Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, by rw [hsa]⟩⟩
    · refine ⟨Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩,
        Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, by rw [hsb]⟩⟩

private lemma chain_inter_poly {k : ℕ} (hk : 5 ≤ k) (t : ℕ) :
    chain k (t + 1) ∩ poly k (t + 1) =
      {toR2 (vert k t (sharedIdx k t)), toR2 (vert k t ((sharedIdx k t + 1) % k))} := by
  rw [← poly_inter_succ hk t]
  ext x
  simp only [chain, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, hxi⟩, hxt⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
    · exact ⟨hxi, hxt⟩
    · exfalso
      exact Finset.disjoint_left.mp (poly_disjoint_of_gap hk (by omega : i + 2 ≤ t + 1)) hxi hxt
  · rintro ⟨hxt, hxt1⟩
    exact ⟨⟨t, Nat.lt_succ_self t, hxt⟩, hxt1⟩

private lemma card_chain {k : ℕ} (hk : 5 ≤ k) (m : ℕ) :
    (chain k (m + 1)).card = (m + 1) * k - 2 * m := by
  induction m with
  | zero =>
    simp [chain, card_poly (by omega : 0 < k)]
  | succ m ih =>
    have hunion : chain k (m + 2) = chain k (m + 1) ∪ poly k (m + 1) := by
      unfold chain
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    have hinter := chain_inter_poly hk m
    have hcard_inter : (chain k (m + 1) ∩ poly k (m + 1)).card = 2 := by
      rw [hinter, Finset.card_pair]
      intro h
      exact sharedIdx_succ_mod_ne hk m
        (toR2_vert_inj_on_range (by omega) m
          (Finset.mem_range.mpr (sharedIdx_lt hk m))
          (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) h)
    have hadd := Finset.card_union_add_card_inter (chain k (m + 1)) (poly k (m + 1))
    rw [← hunion, hcard_inter, ih, card_poly (by omega : 0 < k)] at hadd
    have hge : 2 * m ≤ (m + 1) * k := by nlinarith
    have hmul : (m + 2) * k = (m + 1) * k + k := by ring
    change (chain k (m + 2)).card = (m + 2) * k - 2 * (m + 1)
    omega

private lemma add_mod_ne_self {a d k : ℕ} (hd1 : 0 < d) (hd2 : d < k) :
    (a + d) % k ≠ a % k := by
  intro h
  have hmod : (a % k + d) % k = a % k := by
    rw [Nat.mod_add_mod, h]
  have ha : a % k < k := Nat.mod_lt a (by omega)
  by_cases hlt : a % k + d < k
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · have hsub : a % k + d - k < k := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hmod
    omega

private lemma card_tailVerts {k m s : ℕ} (hk : 5 ≤ k) (hs : s + 2 ≤ k) :
    (tailVerts k m s).card = s := by
  unfold tailVerts
  rw [Finset.card_image_of_injOn]
  · simp
  · intro i₁ hi₁ i₂ hi₂ hEq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi₁ hi₂
    have hmod : (sharedIdx k m + 1 + i₁) % k = (sharedIdx k m + 1 + i₂) % k :=
      toR2_vert_inj_on_range (by omega) (m + 1)
        (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
        (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hadd : sharedIdx k m + 1 + i₂ = (sharedIdx k m + 1 + i₁) + (i₂ - i₁) := by omega
      exact add_mod_ne_self (a := sharedIdx k m + 1 + i₁) (d := i₂ - i₁) (k := k)
        (by omega) (by omega) (by rw [← hadd, hmod])
    · have hadd : sharedIdx k m + 1 + i₁ = (sharedIdx k m + 1 + i₂) + (i₁ - i₂) := by omega
      exact add_mod_ne_self (a := sharedIdx k m + 1 + i₂) (d := i₁ - i₂) (k := k)
        (by omega) (by omega) (by rw [← hadd, hmod])

private lemma disjoint_chain_tailVerts {k m s : ℕ} (hk : 5 ≤ k) (hs : s + 2 ≤ k) :
    Disjoint (chain k (m + 1)) (tailVerts k m s) := by
  rw [Finset.disjoint_left]
  intro x hxc hxt
  rw [tailVerts, Finset.mem_image] at hxt
  rcases hxt with ⟨i, hi, rfl⟩
  rw [Finset.mem_Icc] at hi
  have hxpoly : toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k)) ∈ poly k (m + 1) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
  have hxinter : toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k)) ∈
      chain k (m + 1) ∩ poly k (m + 1) := Finset.mem_inter.mpr ⟨hxc, hxpoly⟩
  rw [chain_inter_poly hk m, Finset.mem_insert, Finset.mem_singleton] at hxinter
  obtain ⟨hsa, hsb⟩ := vert_shared_eq hk m
  rcases hxinter with h | h
  · rw [hsa] at h
    have hmod : (sharedIdx k m + 1 + i) % k = (sharedIdx k m + 1) % k :=
      toR2_vert_inj_on_range (by omega) (m + 1)
        (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
        (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) h
    exact add_mod_ne_self (a := sharedIdx k m + 1) (d := i) (k := k) (by omega) (by omega) hmod
  · rw [hsb] at h
    have hmod : (sharedIdx k m + 1 + i) % k = sharedIdx k m :=
      toR2_vert_inj_on_range (by omega) (m + 1)
        (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
        (Finset.mem_range.mpr (sharedIdx_lt hk m)) h
    have hmod' : (sharedIdx k m + (i + 1)) % k = sharedIdx k m % k := by
      rw [show sharedIdx k m + (i + 1) = sharedIdx k m + 1 + i by omega, hmod,
        Nat.mod_eq_of_lt (sharedIdx_lt hk m)]
    exact add_mod_ne_self (a := sharedIdx k m) (d := i + 1) (k := k) (by omega) (by omega) hmod'

private lemma card_bhowmickSet {k m s : ℕ} (hk : 5 ≤ k) (hs : s + 2 ≤ k) :
    (bhowmickSet k m s).card = (m + 1) * k - 2 * m + s := by
  rw [bhowmickSet, Finset.card_union_of_disjoint (disjoint_chain_tailVerts hk hs),
    card_chain hk m, card_tailVerts hk hs]

private noncomputable def polyPairs (k t δ : ℕ) : Finset (ℝ² × ℝ²) :=
  ((Finset.range k).image fun j => (toR2 (vert k t j), toR2 (vert k t ((j + δ) % k)))) ∪
  ((Finset.range k).image fun j => (toR2 (vert k t ((j + δ) % k)), toR2 (vert k t j)))

private lemma card_polyPairs {k : ℕ} (hk : 5 ≤ k) (t : ℕ) {δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδ2 : δ ≤ (k - 1) / 2) :
    (polyPairs k t δ).card = 2 * k := by
  unfold polyPairs
  have hinj1 : Set.InjOn (fun j => (toR2 (vert k t j), toR2 (vert k t ((j + δ) % k))))
      (Finset.range k : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    exact toR2_vert_inj_on_range (by omega) t hj₁ hj₂ (Prod.mk.inj h).1
  have hinj2 : Set.InjOn (fun j => (toR2 (vert k t ((j + δ) % k)), toR2 (vert k t j)))
      (Finset.range k : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    exact toR2_vert_inj_on_range (by omega) t hj₁ hj₂ (Prod.mk.inj h).2
  have hdisj : Disjoint
      ((Finset.range k).image fun j => (toR2 (vert k t j), toR2 (vert k t ((j + δ) % k))))
      ((Finset.range k).image fun j => (toR2 (vert k t ((j + δ) % k)), toR2 (vert k t j))) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, hj₁, rfl⟩
    rcases hp₂ with ⟨j₂, hj₂, hEq⟩
    have h1 : j₁ = (j₂ + δ) % k :=
      toR2_vert_inj_on_range (by omega) t hj₁ (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
        (Prod.mk.inj hEq).1.symm
    have h2 : (j₁ + δ) % k = j₂ :=
      toR2_vert_inj_on_range (by omega) t (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) hj₂
        (Prod.mk.inj hEq).2.symm
    have hj₂lt : j₂ < k := Finset.mem_range.mp hj₂
    have hstep : (j₂ + 2 * δ) % k = j₂ % k := by
      have : (j₂ + 2 * δ) % k = ((j₂ + δ) % k + δ) % k := by
        rw [show j₂ + 2 * δ = (j₂ + δ) + δ by omega, Nat.mod_add_mod]
      rw [this, ← h1, h2, Nat.mod_eq_of_lt hj₂lt]
    exact add_mod_ne_self (a := j₂) (d := 2 * δ) (k := k) (by omega) (by omega) hstep
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2, Finset.card_range]
  omega

private lemma mem_polyPairs_spec {k : ℕ} (hk : 5 ≤ k) (t : ℕ) {δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδ2 : δ ≤ (k - 1) / 2) {p : ℝ² × ℝ²} (hp : p ∈ polyPairs k t δ) :
    p.1 ∈ poly k t ∧ p.2 ∈ poly k t ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 = chordDist k δ := by
  unfold polyPairs at hp
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
  have hjne : ∀ j < k, j ≠ (j + δ) % k := by
    intro j hj heq
    exact add_mod_ne_self (a := j) (d := δ) (k := k) (by omega) (by omega)
      (by rw [← heq, Nat.mod_eq_of_lt hj])
  rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have hjlt : j < k := Finset.mem_range.mp hj
    refine ⟨Finset.mem_image.mpr ⟨j, hj, rfl⟩,
      Finset.mem_image.mpr ⟨(j + δ) % k, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩,
      ?_, dist_toR2_vert_step (by omega) t j δ hδ2⟩
    intro h
    exact hjne j hjlt (toR2_vert_inj_on_range (by omega) t hj
      (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) h)
  · have hjlt : j < k := Finset.mem_range.mp hj
    refine ⟨Finset.mem_image.mpr ⟨(j + δ) % k, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩,
      Finset.mem_image.mpr ⟨j, hj, rfl⟩, ?_, ?_⟩
    · intro h
      exact hjne j hjlt (toR2_vert_inj_on_range (by omega) t hj
        (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) h.symm)
    · rw [dist_comm]
      exact dist_toR2_vert_step (by omega) t j δ hδ2

private lemma polyPairs_subset_filter {k m s : ℕ} (hk : 5 ≤ k) {t : ℕ} (ht : t ≤ m)
    {δ : ℕ} (hδ1 : 1 ≤ δ) (hδ2 : δ ≤ (k - 1) / 2) :
    polyPairs k t δ ⊆ (bhowmickSet k m s).offDiag.filter
      (fun pair => dist pair.1 pair.2 = chordDist k δ) := by
  intro p hp
  obtain ⟨h1, h2, hne, hdist⟩ := mem_polyPairs_spec hk t hδ1 hδ2 hp
  have hsub : poly k t ⊆ bhowmickSet k m s := by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (by omega), hx⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hsub h1, hsub h2, hne⟩, hdist⟩

private lemma polyPairs_disjoint_ge_two {k : ℕ} (hk : 5 ≤ k) {δ : ℕ}
    (hδ1 : 2 ≤ δ) (hδ2 : δ ≤ (k - 1) / 2) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint (polyPairs k t₁ δ) (polyPairs k t₂ δ) := by
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact (this hne.symm (by omega)).symm
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨h11, h12, hpne, hpdist⟩ := mem_polyPairs_spec hk t₁ (by omega) hδ2 hp₁
  obtain ⟨h21, h22, -, -⟩ := mem_polyPairs_spec hk t₂ (by omega) hδ2 hp₂
  by_cases hgap : t₁ + 2 ≤ t₂
  · exact Finset.disjoint_left.mp (poly_disjoint_of_gap hk hgap) h11 h21
  · have ht2 : t₂ = t₁ + 1 := by omega
    subst ht2
    have hmem1 : p.1 ∈ poly k t₁ ∩ poly k (t₁ + 1) := Finset.mem_inter.mpr ⟨h11, h21⟩
    have hmem2 : p.2 ∈ poly k t₁ ∩ poly k (t₁ + 1) := Finset.mem_inter.mpr ⟨h12, h22⟩
    rw [poly_inter_succ hk t₁, Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hd1 : dist p.1 p.2 = chordDist k 1 := by
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hpne
      · rw [h1, h2]
        exact dist_toR2_vert_step (by omega) t₁ (sharedIdx k t₁) 1 (by omega)
      · rw [h1, h2, dist_comm]
        exact dist_toR2_vert_step (by omega) t₁ (sharedIdx k t₁) 1 (by omega)
      · exact absurd (h1.trans h2.symm) hpne
    have hlt_d : chordDist k 1 < chordDist k δ :=
      chordDist_strictMonoOn (by omega)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, hδ2⟩)
        (by omega)
    linarith

private noncomputable def trimmedPairs (k : ℕ) : ℕ → Finset (ℝ² × ℝ²)
  | 0 => polyPairs k 0 1
  | t + 1 =>
    polyPairs k (t + 1) 1 \
      {(toR2 (vert k t (sharedIdx k t)), toR2 (vert k t ((sharedIdx k t + 1) % k))),
       (toR2 (vert k t ((sharedIdx k t + 1) % k)), toR2 (vert k t (sharedIdx k t)))}

private lemma card_trimmedPairs_ge {k : ℕ} (hk : 5 ≤ k) (t : ℕ) :
    (if t = 0 then 2 * k else 2 * k - 2) ≤ (trimmedPairs k t).card := by
  cases t with
  | zero =>
    simp only [↓reduceIte, trimmedPairs]
    exact le_of_eq (card_polyPairs hk 0 le_rfl (by omega)).symm
  | succ t =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, trimmedPairs]
    have hcard := card_polyPairs hk (t + 1) le_rfl (by omega)
    have hpair : ({(toR2 (vert k t (sharedIdx k t)), toR2 (vert k t ((sharedIdx k t + 1) % k))),
        (toR2 (vert k t ((sharedIdx k t + 1) % k)), toR2 (vert k t (sharedIdx k t)))} :
        Finset (ℝ² × ℝ²)).card ≤ 2 := by
      exact Finset.card_le_two
    have hsdiff := Finset.le_card_sdiff
      ({(toR2 (vert k t (sharedIdx k t)), toR2 (vert k t ((sharedIdx k t + 1) % k))),
        (toR2 (vert k t ((sharedIdx k t + 1) % k)), toR2 (vert k t (sharedIdx k t)))} :
        Finset (ℝ² × ℝ²))
      (polyPairs k (t + 1) 1)
    omega

private lemma trimmedPairs_disjoint {k : ℕ} (hk : 5 ≤ k) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint (trimmedPairs k t₁) (trimmedPairs k t₂) := by
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact (this hne.symm (by omega)).symm
  cases t₂ with
  | zero => omega
  | succ t =>
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hp₁' : p ∈ polyPairs k t₁ 1 := by
      cases t₁ with
      | zero => exact hp₁
      | succ u => exact (Finset.mem_sdiff.mp hp₁).1
    obtain ⟨hp₂', hp₂not⟩ := Finset.mem_sdiff.mp hp₂
    obtain ⟨h11, h12, hpne, -⟩ := mem_polyPairs_spec hk t₁ le_rfl (by omega) hp₁'
    obtain ⟨h21, h22, -, -⟩ := mem_polyPairs_spec hk (t + 1) le_rfl (by omega) hp₂'
    by_cases hgap : t₁ + 2 ≤ t + 1
    · exact Finset.disjoint_left.mp (poly_disjoint_of_gap hk hgap) h11 h21
    · have ht1 : t₁ = t := by omega
      rw [ht1] at h11 h12
      have hmem1 : p.1 ∈ poly k t ∩ poly k (t + 1) := Finset.mem_inter.mpr ⟨h11, h21⟩
      have hmem2 : p.2 ∈ poly k t ∩ poly k (t + 1) := Finset.mem_inter.mpr ⟨h12, h22⟩
      rw [poly_inter_succ hk t, Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      apply hp₂not
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases p with ⟨x, y⟩
      simp only at hmem1 hmem2 hpne
      rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
      · exact absurd rfl hpne
      · left; rfl
      · right; rfl
      · exact absurd rfl hpne

private noncomputable def tailPairs (k m s : ℕ) : Finset (ℝ² × ℝ²) :=
  ((Finset.range s).image fun i =>
    (toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k)),
     toR2 (vert k (m + 1) ((sharedIdx k m + 1 + (i + 1)) % k)))) ∪
  ((Finset.range s).image fun i =>
    (toR2 (vert k (m + 1) ((sharedIdx k m + 1 + (i + 1)) % k)),
     toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k))))

private lemma tailIdx_inj {k m s : ℕ} (hs : s + 1 < k) :
    Set.InjOn (fun i => (sharedIdx k m + 1 + i) % k) (Finset.range (s + 1) : Set ℕ) := by
  intro i₁ hi₁ i₂ hi₂ hmod
  simp only [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
  dsimp only at hmod
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hadd : sharedIdx k m + 1 + i₂ = (sharedIdx k m + 1 + i₁) + (i₂ - i₁) := by omega
    exact add_mod_ne_self (a := sharedIdx k m + 1 + i₁) (d := i₂ - i₁) (k := k)
      (by omega) (by omega) (by rw [← hadd, hmod])
  · have hadd : sharedIdx k m + 1 + i₁ = (sharedIdx k m + 1 + i₂) + (i₁ - i₂) := by omega
    exact add_mod_ne_self (a := sharedIdx k m + 1 + i₂) (d := i₁ - i₂) (k := k)
      (by omega) (by omega) (by rw [← hadd, hmod])

private lemma card_tailPairs {k m s : ℕ} (hk : 5 ≤ k) (hs : s + 2 ≤ k) :
    (tailPairs k m s).card = 2 * s := by
  unfold tailPairs
  have hidx := tailIdx_inj (m := m) (by omega : s + 1 < k)
  have hpt : Set.InjOn (fun i => toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k)))
      (Finset.range (s + 1) : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ h
    exact hidx hi₁ hi₂ (toR2_vert_inj_on_range (by omega) (m + 1)
      (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
      (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) h)
  have hinj1 : Set.InjOn (fun i =>
      (toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k)),
       toR2 (vert k (m + 1) ((sharedIdx k m + 1 + (i + 1)) % k))))
      (Finset.range s : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
    exact hpt (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (Prod.mk.inj h).1
  have hinj2 : Set.InjOn (fun i =>
      (toR2 (vert k (m + 1) ((sharedIdx k m + 1 + (i + 1)) % k)),
       toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k))))
      (Finset.range s : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
    exact hpt (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (Prod.mk.inj h).2
  have hdisj : Disjoint
      ((Finset.range s).image fun i =>
        (toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k)),
         toR2 (vert k (m + 1) ((sharedIdx k m + 1 + (i + 1)) % k))))
      ((Finset.range s).image fun i =>
        (toR2 (vert k (m + 1) ((sharedIdx k m + 1 + (i + 1)) % k)),
         toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k)))) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨i₁, hi₁, rfl⟩
    rcases hp₂ with ⟨i₂, hi₂, hEq⟩
    have hi₁lt : i₁ < s := Finset.mem_range.mp hi₁
    have hi₂lt : i₂ < s := Finset.mem_range.mp hi₂
    have e1 : i₁ = i₂ + 1 :=
      hpt (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (Prod.mk.inj hEq).1.symm
    have e2 : i₁ + 1 = i₂ :=
      hpt (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (Prod.mk.inj hEq).2.symm
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2, Finset.card_range]
  omega

private lemma tailPairs_subset_filter {k m s : ℕ} (hk : 5 ≤ k) (hs : s + 2 ≤ k) :
    tailPairs k m s ⊆ (bhowmickSet k m s).offDiag.filter
      (fun pair => dist pair.1 pair.2 = chordDist k 1) := by
  intro p hp
  unfold tailPairs at hp
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
  have hmemA : ∀ i ≤ s,
      toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k)) ∈ bhowmickSet k m s := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [add_zero]
      obtain ⟨hsa, -⟩ := vert_shared_eq hk m
      rw [← hsa]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m),
          Finset.mem_image.mpr ⟨sharedIdx k m, Finset.mem_range.mpr (sharedIdx_lt hk m), rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_Icc.mpr ⟨hpos, hi⟩, rfl⟩)
  have hdist_step : ∀ i : ℕ,
      dist (toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k)))
           (toR2 (vert k (m + 1) ((sharedIdx k m + 1 + (i + 1)) % k))) = chordDist k 1 := by
    intro i
    have hmod : (sharedIdx k m + 1 + (i + 1)) % k =
        ((sharedIdx k m + 1 + i) % k + 1) % k := by
      rw [show sharedIdx k m + 1 + (i + 1) = (sharedIdx k m + 1 + i) + 1 by omega, Nat.mod_add_mod]
    rw [hmod]
    exact dist_toR2_vert_step (by omega) (m + 1) ((sharedIdx k m + 1 + i) % k) 1 (by omega)
  have hne_step : ∀ i < s,
      toR2 (vert k (m + 1) ((sharedIdx k m + 1 + i) % k)) ≠
      toR2 (vert k (m + 1) ((sharedIdx k m + 1 + (i + 1)) % k)) := by
    intro i hi heq
    have hidx := tailIdx_inj (k := k) (m := m) (s := s) (by omega)
      (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega))
      (toR2_vert_inj_on_range (by omega) (m + 1)
        (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
        (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) heq)
    omega
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have hilt : i < s := Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨hmemA i (by omega), hmemA (i + 1) (by omega), hne_step i hilt⟩,
       hdist_step i⟩
  · have hilt : i < s := Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr
        ⟨hmemA (i + 1) (by omega), hmemA i (by omega), (hne_step i hilt).symm⟩,
       by rw [dist_comm]; exact hdist_step i⟩

private lemma disjoint_trimmedPairs_tailPairs {k m s : ℕ} (hk : 5 ≤ k) (hs : s + 2 ≤ k)
    {t : ℕ} (ht : t ≤ m) :
    Disjoint (trimmedPairs k t) (tailPairs k m s) := by
  rw [Finset.disjoint_left]
  intro p hpt hptail
  have hp' : p ∈ polyPairs k t 1 := by
    cases t with
    | zero => exact hpt
    | succ u => exact (Finset.mem_sdiff.mp hpt).1
  obtain ⟨h1, h2, -, -⟩ := mem_polyPairs_spec hk t le_rfl (by omega) hp'
  have h1c : p.1 ∈ chain k (m + 1) :=
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (by omega), h1⟩
  have h2c : p.2 ∈ chain k (m + 1) :=
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (by omega), h2⟩
  have hdisj := disjoint_chain_tailVerts (k := k) (m := m) (s := s) hk hs
  unfold tailPairs at hptail
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hptail
  rcases hptail with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
  · have hilt : i < s := Finset.mem_range.mp hi
    have hmemt : p.2 ∈ tailVerts k m s := by
      rw [← heq]
      exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    exact Finset.disjoint_left.mp hdisj h2c hmemt
  · have hilt : i < s := Finset.mem_range.mp hi
    have hmemt : p.1 ∈ tailVerts k m s := by
      rw [← heq]
      exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    exact Finset.disjoint_left.mp hdisj h1c hmemt

private lemma chordDist_mem_richDistances {k m s : ℕ} (hk : 5 ≤ k) (hs : s + 2 ≤ k)
    (hsm : s ≤ m) {δ : ℕ} (hδ1 : 1 ≤ δ) (hδ2 : δ ≤ (k - 1) / 2) :
    chordDist k δ ∈ richDistances (bhowmickSet k m s) ((m + 1) * k - m + s) := by
  set A := bhowmickSet k m s
  set F := A.offDiag.filter fun pair : ℝ² × ℝ² => dist pair.1 pair.2 = chordDist k δ
  have hmem_dist : chordDist k δ ∈ distanceSet A := by
    have hsub : polyPairs k 0 δ ⊆ F := polyPairs_subset_filter hk (Nat.zero_le m) hδ1 hδ2
    have hne : (polyPairs k 0 δ).Nonempty := by
      rw [← Finset.card_pos, card_polyPairs hk 0 hδ1 hδ2]
      omega
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hpoff, hpdist⟩ := Finset.mem_filter.mp (hsub hp)
    exact Finset.mem_image.mpr ⟨p, hpoff, hpdist⟩
  have hmult : (m + 1) * k - m + s ≤ distanceMultiplicity A (chordDist k δ) := by
    unfold distanceMultiplicity
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    change ((m + 1) * k - m + s) * 2 ≤ F.card
    by_cases hδeq : δ = 1
    · subst hδeq
      set U := (Finset.range (m + 1)).biUnion (trimmedPairs k)
      have hUsub : U ⊆ F := by
        intro p hp
        rw [Finset.mem_biUnion] at hp
        rcases hp with ⟨t, ht, hpt⟩
        have hp' : p ∈ polyPairs k t 1 := by
          cases t with
          | zero => exact hpt
          | succ u => exact (Finset.mem_sdiff.mp hpt).1
        exact polyPairs_subset_filter hk (by have := Finset.mem_range.mp ht; omega) le_rfl hδ2 hp'
      have hTsub : tailPairs k m s ⊆ F := tailPairs_subset_filter hk hs
      have hUTdisj : Disjoint U (tailPairs k m s) := by
        rw [Finset.disjoint_left]
        intro p hpU hpT
        rw [Finset.mem_biUnion] at hpU
        rcases hpU with ⟨t, ht, hpt⟩
        exact Finset.disjoint_left.mp
          (disjoint_trimmedPairs_tailPairs hk hs (by have := Finset.mem_range.mp ht; omega))
          hpt hpT
      have hUcard : 2 * k + m * (2 * k - 2) ≤ U.card := by
        rw [Finset.card_biUnion]
        · calc 2 * k + m * (2 * k - 2)
              = ∑ t ∈ Finset.range (m + 1), (if t = 0 then 2 * k else 2 * k - 2) := by
                rw [Finset.sum_range_succ']
                simp [Finset.sum_const, smul_eq_mul]
                omega
            _ ≤ ∑ t ∈ Finset.range (m + 1), (trimmedPairs k t).card := by
                exact Finset.sum_le_sum fun t _ => card_trimmedPairs_ge hk t
        · intro t₁ _ t₂ _ hne
          exact trimmedPairs_disjoint hk hne
      have hFge : U.card + (tailPairs k m s).card ≤ F.card := by
        rw [← Finset.card_union_of_disjoint hUTdisj]
        exact Finset.card_le_card (Finset.union_subset hUsub hTsub)
      rw [card_tailPairs hk hs] at hFge
      have hmk : (m + 1) * k = m * k + k := by ring
      have hge1 : m ≤ (m + 1) * k := by nlinarith
      have harith : ((m + 1) * k - m + s) * 2 = 2 * k + m * (2 * k - 2) + 2 * s := by
        have h1 : m * (2 * k - 2) = 2 * (m * k) - 2 * m := by
          rw [Nat.mul_sub_left_distrib]
          congr 1 <;> ring
        have h2 : 2 * m ≤ 2 * (m * k) := by nlinarith
        omega
      omega
    · have hδge2 : 2 ≤ δ := by omega
      set U := (Finset.range (m + 1)).biUnion (fun t => polyPairs k t δ)
      have hUsub : U ⊆ F := by
        intro p hp
        rw [Finset.mem_biUnion] at hp
        rcases hp with ⟨t, ht, hpt⟩
        exact polyPairs_subset_filter hk (by have := Finset.mem_range.mp ht; omega) hδ1 hδ2 hpt
      have hUcard : U.card = (m + 1) * (2 * k) := by
        rw [Finset.card_biUnion]
        · simp [card_polyPairs hk _ hδ1 hδ2]
        · intro t₁ _ t₂ _ hne
          exact polyPairs_disjoint_ge_two hk hδge2 hδ2 hne
      have hFge : U.card ≤ F.card := Finset.card_le_card hUsub
      rw [hUcard] at hFge
      have hmul2 : (m + 1) * (2 * k) = 2 * ((m + 1) * k) := by ring
      have hge1 : m ≤ (m + 1) * k := by nlinarith
      omega
  exact Finset.mem_filter.mpr ⟨hmem_dist, hmult⟩

private lemma bddAbove_richDistances_card (n : ℕ) :
    BddAbove {(richDistances A (n + 1)).card | (A : Finset ℝ²) (_ : A.card = n)} := by
  refine ⟨n * n, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  calc (richDistances A (n + 1)).card
      ≤ (distanceSet A).card := Finset.card_filter_le _ _
    _ ≤ A.offDiag.card := Finset.card_image_le
    _ = A.card * A.card - A.card := Finset.offDiag_card A
    _ ≤ n * n := by rw [hA]; exact Nat.sub_le _ _

end PrivateConstruction

/--
More generally, they construct, for any positive integer $m$ and large $n$, a set of $n$ points
such that
$\lfloor \frac{n}{2(m+1)}\rfloor$ distances occur at least $n+m$ times.
-/
theorem erdos_756.variants.bhowmick_general (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℝ², A.card = n ∧
      n / (2 * (m + 1)) ≤ (richDistances A (n + m)).card := by
  rw [Filter.eventually_atTop]
  refine ⟨(m + 10) * (m + 1), fun n hn => ?_⟩
  set k := (n + 2 * m) / (m + 1)
  have hk_ge : m + 10 ≤ k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < m + 1)]
    omega
  have hk5 : 5 ≤ k := by omega
  have hmul_le : (m + 1) * k ≤ n + 2 * m := by
    rw [mul_comm]
    exact Nat.div_mul_le_self (n + 2 * m) (m + 1)
  have hlt_succ : n + 2 * m < (m + 1) * k + (m + 1) := by
    have hdiv : (m + 1) * k + (n + 2 * m) % (m + 1) = n + 2 * m :=
      Nat.div_add_mod (n + 2 * m) (m + 1)
    have hmod := Nat.mod_lt (n + 2 * m) (by omega : 0 < m + 1)
    omega
  have hge2m : 2 * m ≤ (m + 1) * k := by nlinarith
  set s := n - ((m + 1) * k - 2 * m)
  have hsm : s ≤ m := by omega
  have hs2 : s + 2 ≤ k := by omega
  have hcard_eq : (m + 1) * k - 2 * m + s = n := by omega
  have hmult_eq : (m + 1) * k - m + s = n + m := by omega
  refine ⟨bhowmickSet k m s, ?_, ?_⟩
  · rw [card_bhowmickSet hk5 hs2, hcard_eq]
  · set I := Finset.Icc 1 ((k - 1) / 2)
    have hsub : I.image (chordDist k) ⊆ richDistances (bhowmickSet k m s) (n + m) := by
      intro d hd
      rw [Finset.mem_image] at hd
      rcases hd with ⟨δ, hδ, rfl⟩
      rw [Finset.mem_Icc] at hδ
      rw [← hmult_eq]
      exact chordDist_mem_richDistances hk5 hs2 hsm hδ.1 hδ.2
    have hinj : Set.InjOn (chordDist k) (I : Set ℕ) :=
      (chordDist_strictMonoOn (by omega)).injOn
    have hcard_img : (I.image (chordDist k)).card = (k - 1) / 2 := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      omega
    have hq_le : n / (2 * (m + 1)) ≤ (k - 1) / 2 := by
      set q := n / (2 * (m + 1))
      have hqm : 2 * (m + 1) * q ≤ n := by
        rw [mul_comm]
        exact Nat.div_mul_le_self n (2 * (m + 1))
      have hk_q : 2 * q + 1 ≤ k := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < m + 1)]
        nlinarith
      omega
    calc n / (2 * (m + 1))
        ≤ (k - 1) / 2 := hq_le
      _ = (I.image (chordDist k)).card := hcard_img.symm
      _ ≤ (richDistances (bhowmickSet k m s) (n + m)).card := Finset.card_le_card hsub

/--
Let $A\subset \mathbb{R}^2$ be a set of $n$ points. Can there be $\gg n$ many distinct distances
each of which occurs for more than $n$ many pairs from $A$?

The answer is yes: Bhowmick [Bh24] constructs a set of $n$ points in $\mathbb{R}^2$ such that
$\lfloor\frac{n}{4}\rfloor$ distances occur at least $n+1$ times.
-/
theorem erdos_756 :
    (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (maxRichDistances n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨7, ?_⟩
  have h1 := erdos_756.variants.bhowmick_general 1 le_rfl
  filter_upwards [h1, Filter.eventually_ge_atTop 4] with n ⟨A, hA, hrich⟩ hn4
  have hle : n / 4 ≤ maxRichDistances n := by
    calc n / 4
        ≤ (richDistances A (n + 1)).card := hrich
      _ ≤ maxRichDistances n :=
          le_csSup (bddAbove_richDistances_card n) ⟨A, hA, rfl⟩
  have hnat : n ≤ 7 * maxRichDistances n := by omega
  have hreal : (n : ℝ) ≤ 7 * (maxRichDistances n : ℝ) := by exact_mod_cast hnat
  simpa only [Real.norm_eq_abs, Nat.abs_cast] using hreal

end Erdos756
