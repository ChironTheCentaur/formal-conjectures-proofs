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

@[expose] public section

open MeasureTheory Real
open scoped EuclideanGeometry Pointwise

namespace Arxiv.«2607.03582»

noncomputable def supportFunction (K : Set ℝ²) (u : ℝ²) : ℝ := ⨆ x : K, inner ℝ (x : ℝ²) u

noncomputable def lpSum (p : ℝ) (K L : Set ℝ²) : Set ℝ² :=
  {x | ∀ u : ℝ², inner ℝ x u ≤ (supportFunction K u ^ p + supportFunction L u ^ p) ^ (1 / p)}

def HasCentreOfSymmetry (K : Set ℝ²) : Prop := ∃ c : ℝ², ∀ x, x ∈ K ↔ (2 • c - x) ∈ K

noncomputable def rsConstant (q : ℝ) : ℝ :=
  2 * Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q) + 2

def IsParallelogramAtOrigin (K : Set ℝ²) : Prop :=
  ∃ a b : ℝ², LinearIndependent ℝ ![a, b] ∧ K = convexHull ℝ {0, a, b, a + b}

/-! ### Section 1: Basic 2D Euclidean, Determinant, Measure, and Hölder Utilities -/

private lemma holderConj_of_one_lt {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    p.HolderConjugate q := by
  rw [Real.holderConjugate_iff]
  exact ⟨hp, by simpa [one_div] using hq⟩

private lemma holder_mul_sub_one {p q : ℝ} (hpq : p.HolderConjugate q) :
    (p - 1) * (q - 1) = 1 := by
  have hp0 : p ≠ 0 := hpq.pos.ne'
  have hq0 : q ≠ 0 := hpq.symm.pos.ne'
  have h := hpq.inv_add_inv_eq_one
  have hpq_eq : p + q = p * q := by
    field_simp [hp0, hq0] at h
    linarith
  nlinarith

private lemma holder_sub_one_mul_symm {p q : ℝ} (hpq : p.HolderConjugate q) :
    (p - 1) * q = p := by
  have h := holder_mul_sub_one hpq
  linarith

private lemma holder_symm_sub_one_mul {p q : ℝ} (hpq : p.HolderConjugate q) :
    (q - 1) * p = q := by
  have h := holder_mul_sub_one hpq
  linarith

private def mk2 (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

@[simp] private lemma mk2_zero (x y : ℝ) : mk2 x y 0 = x := rfl
@[simp] private lemma mk2_one (x y : ℝ) : mk2 x y 1 = y := rfl

private lemma ext2 {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
  · exact h0
  · exact h1

private lemma inner_eq_coords (u v : ℝ²) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private def det2 (a b : ℝ²) : ℝ := a 0 * b 1 - a 1 * b 0

private lemma det2_self (a : ℝ²) : det2 a a = 0 := by simp [det2]; ring
private lemma det2_anticomm (a b : ℝ²) : det2 a b = -det2 b a := by simp [det2]; ring
private lemma det2_add_left (a b c : ℝ²) : det2 (a + b) c = det2 a c + det2 b c := by
  simp [det2]; ring
private lemma det2_add_right (a b c : ℝ²) : det2 a (b + c) = det2 a b + det2 a c := by
  simp [det2]; ring
private lemma det2_sub_left (a b c : ℝ²) : det2 (a - b) c = det2 a c - det2 b c := by
  simp [det2]; ring
private lemma det2_sub_right (a b c : ℝ²) : det2 a (b - c) = det2 a b - det2 a c := by
  simp [det2]; ring
private lemma det2_smul_left (t : ℝ) (a b : ℝ²) : det2 (t • a) b = t * det2 a b := by
  simp [det2]; ring
private lemma det2_smul_right (t : ℝ) (a b : ℝ²) : det2 a (t • b) = t * det2 a b := by
  simp [det2]; ring
private lemma det2_neg_left (a b : ℝ²) : det2 (-a) b = -det2 a b := by
  simp [det2]; ring
private lemma det2_neg_right (a b : ℝ²) : det2 a (-b) = -det2 a b := by
  simp [det2]; ring
private lemma det2_zero_left (b : ℝ²) : det2 0 b = 0 := by simp [det2]
private lemma det2_zero_right (a : ℝ²) : det2 a 0 = 0 := by simp [det2]

private lemma det2_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ²) (b : ℝ²) :
    det2 (∑ i ∈ s, f i) b = ∑ i ∈ s, det2 (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det2_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, det2_add_left, ih]

private lemma det2_sum_right {ι : Type*} (s : Finset ι) (a : ℝ²) (f : ι → ℝ²) :
    det2 a (∑ i ∈ s, f i) = ∑ i ∈ s, det2 a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det2_zero_right]
  | insert b s hb ih => simp [Finset.sum_insert hb, det2_add_right, ih]

private lemma det2_plucker (a b c d : ℝ²) :
    det2 a d * det2 c b - det2 a c * det2 d b = det2 a b * det2 c d := by
  simp [det2]; ring

private def rot90 (v : ℝ²) : ℝ² := mk2 (-v 1) (v 0)

private lemma inner_rot90 (w v : ℝ²) : inner ℝ w (rot90 v) = det2 v w := by
  rw [inner_eq_coords]
  simp [rot90, det2]
  ring

private def e0 : ℝ² := mk2 1 0
private def e1 : ℝ² := mk2 0 1

private def equivProd : ℝ² ≃ᵐ ℝ × ℝ where
  toFun x := (x 0, x 1)
  invFun p := mk2 p.1 p.2
  left_inv _ := ext2 rfl rfl
  right_inv _ := rfl
  measurable_toFun :=
    (MeasurableEquiv.finTwoArrow.measurable).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).measurable
  measurable_invFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      MeasurableEquiv.finTwoArrow.symm.measurable

private lemma equivProd_apply (x : ℝ²) : equivProd x = (x 0, x 1) := rfl

private lemma equivProd_symm_apply (p : ℝ × ℝ) : equivProd.symm p = mk2 p.1 p.2 := rfl

private lemma measurePreserving_equivProd :
    MeasurePreserving equivProd (volume : Measure ℝ²) (volume : Measure (ℝ × ℝ)) := by
  have h : (equivProd : ℝ² → ℝ × ℝ) = (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) → ℝ × ℝ) ∘ WithLp.ofLp := rfl
  rw [h]
  exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma volume_eq_prod_image (S : Set ℝ²) :
    volume S = volume (equivProd '' S) := by
  have h := measurePreserving_equivProd.measure_preimage_equiv (equivProd '' S)
  rw [Set.preimage_image_eq S equivProd.injective] at h
  exact h

private lemma volume_preimage_equivProd (T : Set (ℝ × ℝ)) :
    volume (equivProd ⁻¹' T) = volume T :=
  measurePreserving_equivProd.measure_preimage_equiv T

private lemma volume_regionBetween_cc_eq_integral {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (f_int : IntegrableOn f s volume) (g_int : IntegrableOn g s volume)
    (hs : MeasurableSet s) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} =
      ENNReal.ofReal (∫ x in s, (g x - f x)) := by
  classical
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} :=
    measurableSet_region_between_cc hf hg hs
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hslice : (fun x : ℝ => volume (Prod.mk x ⁻¹'
      {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)})) =
      s.indicator (fun x => ENNReal.ofReal (g x - f x)) := by
    funext x
    rw [Set.indicator_apply]
    split_ifs with hx
    · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} =
          Set.Icc (f x) (g x) := by ext y; simp [hx]
      rw [this, Real.volume_Icc]
    · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} = ∅ := by
        ext y; simp [hx]
      rw [this, measure_empty]
  rw [hslice, lintegral_indicator hs]
  have hint : IntegrableOn (fun x => g x - f x) s volume := g_int.sub f_int
  have hnn : 0 ≤ᵐ[volume.restrict s] (fun x => g x - f x) :=
    (ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall fun x hx => sub_nonneg.mpr (hfg x hx))
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]

private lemma volume_regionBetween_oo_eq_integral {f g : ℝ → ℝ} {s : Set ℝ}
    (f_int : IntegrableOn f s volume) (g_int : IntegrableOn g s volume)
    (hs : MeasurableSet s) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (volume : Measure (ℝ × ℝ)) (regionBetween f g s) =
      ENNReal.ofReal (∫ x in s, (g x - f x)) := by
  rw [Measure.volume_eq_prod]
  exact volume_regionBetween_eq_integral f_int g_int hs hfg

private def linearMapOfVecs (a b : ℝ²) : ℝ² →ₗ[ℝ] ℝ² where
  toFun x := x 0 • a + x 1 • b
  map_add' x y := by
    apply ext2 <;> simp <;> ring
  map_smul' r x := by
    apply ext2 <;> simp <;> ring

private lemma linearMapOfVecs_apply (a b x : ℝ²) :
    linearMapOfVecs a b x = x 0 • a + x 1 • b := rfl

private lemma det_linearMapOfVecs (a b : ℝ²) :
    LinearMap.det (linearMapOfVecs a b) = det2 a b := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix B B (linearMapOfVecs a b) 0 0 = a 0 := by
    simp [B, LinearMap.toMatrix_apply, linearMapOfVecs]
  have h10 : LinearMap.toMatrix B B (linearMapOfVecs a b) 1 0 = a 1 := by
    simp [B, LinearMap.toMatrix_apply, linearMapOfVecs]
  have h01 : LinearMap.toMatrix B B (linearMapOfVecs a b) 0 1 = b 0 := by
    simp [B, LinearMap.toMatrix_apply, linearMapOfVecs]
  have h11 : LinearMap.toMatrix B B (linearMapOfVecs a b) 1 1 = b 1 := by
    simp [B, LinearMap.toMatrix_apply, linearMapOfVecs]
  rw [h00, h10, h01, h11, det2]
  ring

private noncomputable def linearEquivOfDetNeZero (a b : ℝ²) (h : det2 a b ≠ 0) : ℝ² ≃ₗ[ℝ] ℝ² :=
  let g : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun y => mk2 (det2 y b / det2 a b) (det2 a y / det2 a b)
      map_add' := fun x y => by
        apply ext2 <;> simp [det2_add_left, det2_add_right, add_div]
      map_smul' := fun r x => by
        apply ext2 <;> simp [det2_smul_left, det2_smul_right, mul_div_assoc] }
  LinearEquiv.ofLinearMap (linearMapOfVecs a b) g
    (LinearMap.ext fun y => by
      apply ext2 <;>
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, linearMapOfVecs_apply, g,
          LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          mk2_zero, mk2_one]
        field_simp [h]
        simp only [det2]
        ring)
    (LinearMap.ext fun x => by
      apply ext2 <;>
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, linearMapOfVecs_apply, g,
          LinearMap.coe_mk, AddHom.coe_mk, mk2_zero, mk2_one]
        field_simp [h]
        simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring)

private lemma linearEquivOfDetNeZero_apply (a b : ℝ²) (h : det2 a b ≠ 0) (x : ℝ²) :
    linearEquivOfDetNeZero a b h x = x 0 • a + x 1 • b := rfl

private lemma det2_ne_zero_of_linearIndependent {a b : ℝ²} (h : LinearIndependent ℝ ![a, b]) :
    det2 a b ≠ 0 := by
  intro hdet
  have hli := Fintype.linearIndependent_iff.mp h
  by_cases ha0 : a 0 = 0
  · by_cases ha1 : a 1 = 0
    · have ha : a = 0 := ext2 ha0 ha1
      have h0 : ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i • (![a, b] i) = 0 := by
        rw [Fin.sum_univ_two]; simp [ha]
      have := hli ![1, 0] h0 0
      norm_num at this
    · have hb0 : b 0 = 0 := by
        simp only [det2, ha0, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left ha1
      have h0 : ∑ i : Fin 2, (![b 1, -a 1] : Fin 2 → ℝ) i • (![a, b] i) = 0 := by
        rw [Fin.sum_univ_two]
        apply ext2
        · simp [ha0, hb0]
        · simp; ring
      have := hli ![b 1, -a 1] h0 1
      simp only [Matrix.cons_val_one] at this
      exact ha1 (neg_eq_zero.mp this)
  · have h0 : ∑ i : Fin 2, (![b 0, -a 0] : Fin 2 → ℝ) i • (![a, b] i) = 0 := by
      rw [Fin.sum_univ_two]
      apply ext2
      · simp; ring
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.zero_apply]
        simp only [det2] at hdet
        linarith
    have := hli ![b 0, -a 0] h0 1
    simp only [Matrix.cons_val_one] at this
    exact ha0 (neg_eq_zero.mp this)

private noncomputable def smulLinearEquiv (t : ℝ) (ht : t ≠ 0) : ℝ² ≃ₗ[ℝ] ℝ² :=
  LinearEquiv.ofLinearMap
    { toFun := fun x => t • x
      map_add' := fun x y => smul_add t x y
      map_smul' := fun r x => smul_comm t r x }
    { toFun := fun x => t⁻¹ • x
      map_add' := fun x y => smul_add t⁻¹ x y
      map_smul' := fun r x => smul_comm t⁻¹ r x }
    (LinearMap.ext fun x => by simp [smul_smul, mul_inv_cancel₀ ht])
    (LinearMap.ext fun x => by simp [smul_smul, inv_mul_cancel₀ ht])

private def transposeLinearEquiv (e : ℝ² ≃ₗ[ℝ] ℝ²) : ℝ² ≃ₗ[ℝ] ℝ² :=
  let m00 := e e0 0
  let m10 := e e0 1
  let m01 := e e1 0
  let m11 := e e1 1
  let f : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun u => mk2 (m00 * u 0 + m10 * u 1) (m01 * u 0 + m11 * u 1)
      map_add' := fun u v => by apply ext2 <;> simp <;> ring
      map_smul' := fun r u => by apply ext2 <;> simp <;> ring }
  let g : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun u =>
        mk2 (e.symm e0 0 * u 0 + e.symm e0 1 * u 1) (e.symm e1 0 * u 0 + e.symm e1 1 * u 1)
      map_add' := fun u v => by apply ext2 <;> simp <;> ring
      map_smul' := fun r u => by apply ext2 <;> simp <;> ring }
  have hinner_f : ∀ x u : ℝ², inner ℝ (e x) u = inner ℝ x (f u) := by
    intro x u
    have hx : x = x 0 • e0 + x 1 • e1 := by apply ext2 <;> simp [e0, e1]
    conv_lhs => rw [hx, map_add, map_smul, map_smul]
    rw [inner_eq_coords, inner_eq_coords]
    simp [f, m00, m10, m01, m11]
    ring
  have hinner_g : ∀ x u : ℝ², inner ℝ (e.symm x) u = inner ℝ x (g u) := by
    intro x u
    have hx : x = x 0 • e0 + x 1 • e1 := by apply ext2 <;> simp [e0, e1]
    conv_lhs => rw [hx, map_add, map_smul, map_smul]
    rw [inner_eq_coords, inner_eq_coords]
    simp [g]
    ring
  LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun u => by
      have h0 : inner ℝ e0 (f (g u)) = inner ℝ e0 u := by
        rw [← hinner_f, ← hinner_g, e.symm_apply_apply]
      have h1 : inner ℝ e1 (f (g u)) = inner ℝ e1 u := by
        rw [← hinner_f, ← hinner_g, e.symm_apply_apply]
      rw [inner_eq_coords, inner_eq_coords] at h0 h1
      simp [e0, e1] at h0 h1
      exact ext2 h0 h1)
    (LinearMap.ext fun u => by
      have h0 : inner ℝ e0 (g (f u)) = inner ℝ e0 u := by
        rw [← hinner_g, ← hinner_f, e.apply_symm_apply]
      have h1 : inner ℝ e1 (g (f u)) = inner ℝ e1 u := by
        rw [← hinner_g, ← hinner_f, e.apply_symm_apply]
      rw [inner_eq_coords, inner_eq_coords] at h0 h1
      simp [e0, e1] at h0 h1
      exact ext2 h0 h1)

private lemma inner_linearEquiv_eq (e : ℝ² ≃ₗ[ℝ] ℝ²) (x u : ℝ²) :
    inner ℝ (e x) u = inner ℝ x (transposeLinearEquiv e u) := by
  have hx : x = x 0 • e0 + x 1 • e1 := by apply ext2 <;> simp [e0, e1]
  conv_lhs => rw [hx, map_add, map_smul, map_smul]
  rw [inner_eq_coords, inner_eq_coords]
  simp [transposeLinearEquiv, e0, e1]
  ring

/-! ### Section 2: Beta/Lp-Ball Integral Identity & Equivariance of `lpSum` -/

private lemma integral_one_sub_rpow_eq_gamma {q : ℝ} (hq : 1 < q) :
    ∫ x in (0 : ℝ)..1, (1 - x ^ q) ^ (1 / q) =
      Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q) := by
  have hq0 : 0 < q := by linarith
  have hvol_ball := MeasureTheory.volume_sum_rpow_lt_one (Fin 2) (le_of_lt hq)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hvol_ball
  let f : ℝ → ℝ := fun x => -((1 - |x| ^ q) ^ (1 / q))
  let g : ℝ → ℝ := fun x => (1 - |x| ^ q) ^ (1 / q)
  have hset : MeasurableEquiv.finTwoArrow ⁻¹' regionBetween f g (Set.Ioo (-1) 1) =
      {x : Fin 2 → ℝ | ∑ i, |x i| ^ q < 1} := by
    ext x
    simp only [Set.mem_preimage, regionBetween, Set.mem_ofPred_eq, MeasurableEquiv.finTwoArrow_apply,
      Set.mem_Ioo, Fin.sum_univ_two, f, g]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hy1, hy2⟩
      have habs : |x 0| < 1 := abs_lt.mpr ⟨hx1, hx2⟩
      have h0lt : 0 < 1 - |x 0| ^ q := by
        have : |x 0| ^ q < 1 := by
          calc |x 0| ^ q < 1 ^ q := Real.rpow_lt_rpow (abs_nonneg _) habs hq0
            _ = 1 := Real.one_rpow q
        linarith
      have hyabs : |x 1| < (1 - |x 0| ^ q) ^ (1 / q) := abs_lt.mpr ⟨hy1, hy2⟩
      have hyq : |x 1| ^ q < 1 - |x 0| ^ q := by
        calc |x 1| ^ q < ((1 - |x 0| ^ q) ^ (1 / q)) ^ q :=
              Real.rpow_lt_rpow (abs_nonneg _) hyabs hq0
          _ = 1 - |x 0| ^ q := by
              rw [← Real.rpow_mul h0lt.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
      linarith
    · intro hsum
      have hx0q : |x 0| ^ q < 1 := by
        have : 0 ≤ |x 1| ^ q := Real.rpow_nonneg (abs_nonneg _) q
        linarith
      have habs : |x 0| < 1 := by
        by_contra hge
        push Not at hge
        have : 1 ≤ |x 0| ^ q := by
          calc (1 : ℝ) = 1 ^ q := (Real.one_rpow q).symm
            _ ≤ |x 0| ^ q := Real.rpow_le_rpow zero_le_one hge hq0.le
        linarith
      have hyq : |x 1| ^ q < 1 - |x 0| ^ q := by linarith
      have hyabs : |x 1| < (1 - |x 0| ^ q) ^ (1 / q) := by
        calc |x 1| = (|x 1| ^ q) ^ (1 / q) := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
          _ < (1 - |x 0| ^ q) ^ (1 / q) :=
              Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg _) q) hyq (one_div_pos.mpr hq0)
      exact ⟨abs_lt.mp habs, abs_lt.mp hyabs⟩
  have hmp := (MeasureTheory.volume_preserving_finTwoArrow ℝ).measure_preimage_equiv
    (regionBetween f g (Set.Ioo (-1) 1))
  rw [hset, hvol_ball] at hmp
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun x : ℝ => 1 - |x| ^ q) :=
      continuous_const.sub ((continuous_abs.rpow_const (fun _ => Or.inr hq0.le)))
    exact h1.rpow_const (fun _ => Or.inr (one_div_nonneg.mpr hq0.le))
  have hf_cont : Continuous f := hg_cont.neg
  have hg_int : IntegrableOn g (Set.Ioo (-1) 1) volume :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hf_int : IntegrableOn f (Set.Ioo (-1) 1) volume :=
    hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hfg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, f x ≤ g x := by
    intro x hx
    have habs : |x| < 1 := abs_lt.mpr hx
    have hxq : |x| ^ q ≤ 1 := by
      calc |x| ^ q ≤ 1 ^ q := Real.rpow_le_rpow (abs_nonneg _) habs.le hq0.le
        _ = 1 := Real.one_rpow q
    have hnn : 0 ≤ g x := Real.rpow_nonneg (by linarith) _
    change -g x ≤ g x
    linarith
  rw [volume_regionBetween_oo_eq_integral hf_int hg_int measurableSet_Ioo hfg] at hmp
  have hint_eq : ∫ x in Set.Ioo (-1 : ℝ) 1, (g x - f x) =
      4 * ∫ x in (0 : ℝ)..1, (1 - x ^ q) ^ (1 / q) := by
    have hsub : (fun x => g x - f x) = (fun x => 2 * g x) := by ext x; simp [f, g]; ring
    rw [hsub, integral_const_mul,
      MeasureTheory.setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (-1 : ℝ)) (b := 0) (c := 1)
      (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1)
    rw [← hsplit]
    have hneg : ∫ x in (-1 : ℝ)..0, g x = ∫ x in (0 : ℝ)..1, g x := by
      have := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at this
      have heven : ∀ x : ℝ, g (-x) = g x := fun x => by simp [g]
      simp_rw [heven] at this
      exact this.symm
    rw [hneg]
    have hpos : ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, (1 - x ^ q) ^ (1 / q) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp [g, abs_of_nonneg hx.1]
    rw [hpos]
    ring
  rw [hint_eq] at hmp
  have hrhs_nn : 0 ≤ (2 * Real.Gamma (1 / q + 1)) ^ 2 / Real.Gamma (2 / q + 1) := by
    have hg1 : 0 < Real.Gamma (1 / q + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hg2 : 0 < Real.Gamma (2 / q + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hlhs_nn : 0 ≤ 4 * ∫ x in (0 : ℝ)..1, (1 - x ^ q) ^ (1 / q) := by
    have : 0 ≤ ∫ x in (0 : ℝ)..1, (1 - x ^ q) ^ (1 / q) := by
      refine intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_
      exact Real.rpow_nonneg (by
        have : x ^ q ≤ 1 := by
          calc x ^ q ≤ 1 ^ q := Real.rpow_le_rpow hx.1 hx.2 hq0.le
            _ = 1 := Real.one_rpow q
        linarith) _
    linarith
  have heq := (ENNReal.ofReal_eq_ofReal_iff hrhs_nn hlhs_nn).mp hmp
  have hcomm1 : (1 : ℝ) / q + 1 = 1 + 1 / q := by ring
  have hcomm2 : (2 : ℝ) / q + 1 = 1 + 2 / q := by ring
  rw [hcomm1, hcomm2] at heq
  have h4 : (2 * Real.Gamma (1 + 1 / q)) ^ 2 / Real.Gamma (1 + 2 / q) =
      4 * (Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q)) := by ring
  linarith

private lemma rsConstant_eq_integral {q : ℝ} (hq : 1 < q) :
    rsConstant q = 2 + 2 * ∫ x in (0 : ℝ)..1, (1 - x ^ q) ^ (1 / q) := by
  rw [rsConstant, integral_one_sub_rpow_eq_gamma hq]
  ring

private lemma rsConstant_pos {q : ℝ} (hq : 1 < q) : 0 < rsConstant q := by
  have hq0 : 0 < q := by linarith
  have hg1 : 0 < Real.Gamma (1 + 1 / q) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (1 + 2 / q) := Real.Gamma_pos_of_pos (by positivity)
  rw [rsConstant]
  positivity

private lemma bddAbove_inner_of_isBounded {K : Set ℝ²} (hK : Bornology.IsBounded K) (u : ℝ²) :
    BddAbove (Set.range fun x : K => inner ℝ (x : ℝ²) u) := by
  rcases hK.subset_closedBall (0 : ℝ²) with ⟨R, hR⟩
  refine ⟨max R 0 * ‖u‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc inner ℝ (x : ℝ²) u ≤ ‖(x : ℝ²)‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ max R 0 * ‖u‖ := by
        have hx : ‖(x : ℝ²)‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR x.2
        exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left R 0)) (norm_nonneg u)

private lemma le_supportFunction {K : Set ℝ²} (hK : Bornology.IsBounded K) {x : ℝ²} (hx : x ∈ K)
    (u : ℝ²) : inner ℝ x u ≤ supportFunction K u :=
  le_ciSup (bddAbove_inner_of_isBounded hK u) ⟨x, hx⟩

private lemma supportFunction_nonneg {K : Set ℝ²} (hK : Bornology.IsBounded K) (h0 : (0 : ℝ²) ∈ K)
    (u : ℝ²) : 0 ≤ supportFunction K u := by
  simpa using le_supportFunction hK h0 u

private lemma supportFunction_le {K : Set ℝ²} (hKn : K.Nonempty) (u : ℝ²) {c : ℝ}
    (hc : ∀ x ∈ K, inner ℝ x u ≤ c) : supportFunction K u ≤ c := by
  have : Nonempty K := hKn.to_subtype
  exact ciSup_le fun x => hc x.1 x.2

private lemma supportFunction_mono {K L : Set ℝ²} (hKn : K.Nonempty)
    (hLb : Bornology.IsBounded L) (hKL : K ⊆ L) (u : ℝ²) :
    supportFunction K u ≤ supportFunction L u :=
  supportFunction_le hKn u fun _ hx => le_supportFunction hLb (hKL hx) u

private lemma supportFunction_neg (K : Set ℝ²) (u : ℝ²) :
    supportFunction (-K) u = supportFunction K (-u) := by
  unfold supportFunction
  let e : (-K : Set ℝ²) ≃ K :=
    { toFun := fun x => ⟨-x.1, Set.mem_neg.mp x.2⟩
      invFun := fun x => ⟨-x.1, by simp [Set.mem_neg, x.2]⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp }
  rw [← e.iSup_comp]
  congr 1
  ext x
  simp [e, inner_neg_left, inner_neg_right]

private lemma isBounded_vadd {K : Set ℝ²} (hKb : Bornology.IsBounded K) (c : ℝ²) :
    Bornology.IsBounded (c +ᵥ K) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ²)] at hKb ⊢
  rcases hKb with ⟨R, hR⟩
  refine ⟨‖c‖ + R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  simp only [vadd_eq_add]
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  linarith [norm_add_le c x]

private lemma supportFunction_vadd {K : Set ℝ²} (hKn : K.Nonempty) (hKb : Bornology.IsBounded K)
    (c u : ℝ²) : supportFunction (c +ᵥ K) u = supportFunction K u + inner ℝ c u := by
  apply le_antisymm
  · refine supportFunction_le (hKn.vadd_set) u ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [vadd_eq_add, inner_add_left]
    linarith [le_supportFunction hKb hx u]
  · rw [← le_sub_iff_add_le]
    refine supportFunction_le hKn u fun x hx => ?_
    rw [le_sub_iff_add_le]
    have hmem : c + x ∈ c +ᵥ K := ⟨x, hx, rfl⟩
    have hle := le_supportFunction (isBounded_vadd hKb c) hmem u
    rw [inner_add_left] at hle
    linarith

private lemma supportFunction_linearEquiv (e : ℝ² ≃ₗ[ℝ] ℝ²) (K : Set ℝ²) (u : ℝ²) :
    supportFunction (e '' K) u = supportFunction K (transposeLinearEquiv e u) := by
  unfold supportFunction
  let eqv : K ≃ (e '' K : Set ℝ²) :=
    { toFun := fun x => ⟨e x.1, x.1, x.2, rfl⟩
      invFun := fun y => ⟨e.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        simpa [← hxy] using hx⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  rw [← eqv.iSup_comp]
  congr 1
  ext x
  exact inner_linearEquiv_eq e x.1 u

private lemma lpSum_linearEquiv (p : ℝ) (e : ℝ² ≃ₗ[ℝ] ℝ²) (K L : Set ℝ²) :
    lpSum p (e '' K) (e '' L) = e '' lpSum p K L := by
  ext y
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    intro v
    have h := hy ((transposeLinearEquiv e).symm v)
    rw [supportFunction_linearEquiv, supportFunction_linearEquiv,
      LinearEquiv.apply_symm_apply] at h
    have hinner : inner ℝ (e.symm y) v = inner ℝ y ((transposeLinearEquiv e).symm v) := by
      calc inner ℝ (e.symm y) v
          = inner ℝ (e.symm y) (transposeLinearEquiv e ((transposeLinearEquiv e).symm v)) := by
              rw [LinearEquiv.apply_symm_apply]
        _ = inner ℝ (e (e.symm y)) ((transposeLinearEquiv e).symm v) :=
              (inner_linearEquiv_eq e _ _).symm
        _ = inner ℝ y ((transposeLinearEquiv e).symm v) := by rw [e.apply_symm_apply]
    rwa [hinner]
  · rintro ⟨x, hx, rfl⟩ u
    rw [supportFunction_linearEquiv, supportFunction_linearEquiv, inner_linearEquiv_eq]
    exact hx (transposeLinearEquiv e u)

private lemma neg_image_linearEquiv (e : ℝ² ≃ₗ[ℝ] ℝ²) (K : Set ℝ²) :
    -(e '' K) = e '' (-K) := by
  ext y
  simp only [Set.mem_neg, Set.mem_image]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨-x, by simpa using hx, by rw [map_neg, hxy, neg_neg]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, by simpa using hx, by rw [map_neg]⟩

private lemma lpSum_smul_pos {p t : ℝ} (ht : 0 < t) (K : Set ℝ²) :
    lpSum p (t • K) (-(t • K)) = t • lpSum p K (-K) := by
  let e : ℝ² ≃ₗ[ℝ] ℝ² := smulLinearEquiv t ht.ne'
  have himg : ∀ S : Set ℝ², t • S = e '' S := fun _ => rfl
  rw [himg K, neg_image_linearEquiv, lpSum_linearEquiv, ← himg]

private lemma lpSum_mono {p : ℝ} (hp : 0 < p) {K L : Set ℝ²}
    (hKb : Bornology.IsBounded K) (hLb : Bornology.IsBounded L)
    (h0 : (0 : ℝ²) ∈ K) (hKL : K ⊆ L) :
    lpSum p K (-K) ⊆ lpSum p L (-L) := by
  intro x hx u
  have hKn : K.Nonempty := ⟨0, h0⟩
  have h1 : 0 ≤ supportFunction K u := supportFunction_nonneg hKb h0 u
  have h2 : 0 ≤ supportFunction (-K) u := supportFunction_nonneg hKb.neg (by simpa using h0) u
  have hle1 : supportFunction K u ≤ supportFunction L u := supportFunction_mono hKn hLb hKL u
  have hle2 : supportFunction (-K) u ≤ supportFunction (-L) u :=
    supportFunction_mono hKn.neg hLb.neg (Set.neg_subset_neg.mpr hKL) u
  calc inner ℝ x u ≤ (supportFunction K u ^ p + supportFunction (-K) u ^ p) ^ (1 / p) := hx u
    _ ≤ (supportFunction L u ^ p + supportFunction (-L) u ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg h1 p) (Real.rpow_nonneg h2 p)) ?_
          (one_div_nonneg.mpr hp.le)
        exact add_le_add (Real.rpow_le_rpow h1 hle1 hp.le) (Real.rpow_le_rpow h2 hle2 hp.le)

private lemma lpSum_vadd_mono_ray {p θ : ℝ} (hp : 1 < p) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {K₀ : Set ℝ²} (hKb : Bornology.IsBounded K₀) (hsym : -K₀ = K₀)
    {v : ℝ²} (hv : v ∈ K₀) :
    lpSum p ((θ • v) +ᵥ K₀) (-((θ • v) +ᵥ K₀)) ⊆ lpSum p (v +ᵥ K₀) (-(v +ᵥ K₀)) := by
  have hKn : K₀.Nonempty := ⟨v, hv⟩
  have hneg_vadd : ∀ c : ℝ², -(c +ᵥ K₀) = (-c) +ᵥ K₀ := by
    intro c
    ext x
    simp only [Set.mem_neg, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
    have hmem : ∀ y, y ∈ K₀ ↔ -y ∈ K₀ := fun y => by
      constructor
      · intro hy; rw [← hsym]; simpa using hy
      · intro hy; rw [← hsym] at hy; simpa using hy
    rw [hmem]
    have : -(-c + -x) = c + x := by rw [neg_add, neg_neg, neg_neg]
    rw [this]
  intro x hx u
  have hxu := hx u
  rw [hneg_vadd (θ • v), supportFunction_vadd hKn hKb, supportFunction_vadd hKn hKb] at hxu
  rw [hneg_vadd v, supportFunction_vadd hKn hKb, supportFunction_vadd hKn hKb]
  set A := supportFunction K₀ u
  set B := inner ℝ v u
  have hnv : -v ∈ K₀ := by rw [← hsym]; simpa using hv
  have hBA : B ≤ A := le_supportFunction hKb hv u
  have hnBA : -B ≤ A := by
    have := le_supportFunction hKb hnv u
    rwa [inner_neg_left] at this
  have hAB_nn : 0 ≤ A + B := by linarith
  have hAmB_nn : 0 ≤ A - B := by linarith
  have hconv := convexOn_rpow (le_of_lt hp)
  have h1 : (A + θ * B) ^ p ≤ ((1 + θ) / 2) * (A + B) ^ p + ((1 - θ) / 2) * (A - B) ^ p := by
    have heq : A + θ * B = ((1 + θ) / 2) • (A + B) + ((1 - θ) / 2) • (A - B) := by
      simp only [smul_eq_mul]; ring
    rw [heq]
    simpa [smul_eq_mul] using hconv.2 hAB_nn hAmB_nn (by linarith) (by linarith) (by ring)
  have h2 : (A - θ * B) ^ p ≤ ((1 - θ) / 2) * (A + B) ^ p + ((1 + θ) / 2) * (A - B) ^ p := by
    have heq : A - θ * B = ((1 - θ) / 2) • (A + B) + ((1 + θ) / 2) • (A - B) := by
      simp only [smul_eq_mul]; ring
    rw [heq]
    simpa [smul_eq_mul] using hconv.2 hAB_nn hAmB_nn (by linarith) (by linarith) (by ring)
  have hsum_le : (A + θ * B) ^ p + (A - θ * B) ^ p ≤ (A + B) ^ p + (A - B) ^ p := by linarith
  have hAθ_nn : 0 ≤ A + θ * B := by nlinarith
  have hAmθ_nn : 0 ≤ A - θ * B := by nlinarith
  simp only [inner_neg_left, real_inner_smul_left] at hxu ⊢
  calc inner ℝ x u ≤ ((A + θ * B) ^ p + (A + -(θ * B)) ^ p) ^ (1 / p) := hxu
    _ = ((A + θ * B) ^ p + (A - θ * B) ^ p) ^ (1 / p) := by ring_nf
    _ ≤ ((A + B) ^ p + (A - B) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hAθ_nn p) (Real.rpow_nonneg hAmθ_nn p))
          hsum_le (one_div_nonneg.mpr (by linarith))
    _ = ((A + B) ^ p + (A + -B) ^ p) ^ (1 / p) := by ring_nf

/-! ### Section 3: Exact Proof of `volume_lpSum_eq_of_isParallelogramAtOrigin` -/

private def unitSquare : Set ℝ² := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

private lemma unitSquare_eq_convexHull :
    convexHull ℝ ({0, e0, e1, e0 + e1} : Set ℝ²) = unitSquare := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · intro x hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [unitSquare, e0, e1]
    · intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
  · intro x hx
    rcases hx with ⟨hx0, hx01, hx1, hx11⟩
    have hconv := convex_convexHull ℝ ({0, e0, e1, e0 + e1} : Set ℝ²)
    have h0 : (0 : ℝ²) ∈ convexHull ℝ ({0, e0, e1, e0 + e1} : Set ℝ²) :=
      subset_convexHull _ _ (by simp)
    have h1 : e0 ∈ convexHull ℝ ({0, e0, e1, e0 + e1} : Set ℝ²) :=
      subset_convexHull _ _ (by simp)
    have h2 : e1 ∈ convexHull ℝ ({0, e0, e1, e0 + e1} : Set ℝ²) :=
      subset_convexHull _ _ (by simp)
    have h3 : e0 + e1 ∈ convexHull ℝ ({0, e0, e1, e0 + e1} : Set ℝ²) :=
      subset_convexHull _ _ (by simp)
    have ha : (1 - x 0) • (0 : ℝ²) + x 0 • e0 ∈ convexHull ℝ ({0, e0, e1, e0 + e1} : Set ℝ²) :=
      hconv h0 h1 (by linarith) hx0 (by linarith)
    have hb : (1 - x 0) • e1 + x 0 • (e0 + e1) ∈ convexHull ℝ ({0, e0, e1, e0 + e1} : Set ℝ²) :=
      hconv h2 h3 (by linarith) hx0 (by linarith)
    have hab := hconv ha hb (by linarith : 0 ≤ 1 - x 1) hx1 (by linarith)
    convert hab using 1
    apply ext2 <;> simp [e0, e1] <;> ring

private lemma volume_unitSquare : volume unitSquare = 1 := by
  have hpre : unitSquare = equivProd ⁻¹'
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1} := by
    ext x
    simp [unitSquare, equivProd_apply, Set.mem_Icc, and_assoc]
  rw [hpre, volume_preimage_equivProd]
  have hvol := volume_regionBetween_cc_eq_integral (f := fun _ => (0 : ℝ)) (g := fun _ => (1 : ℝ))
    (s := Set.Icc 0 1) measurable_const measurable_const
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    measurableSet_Icc (fun _ _ => zero_le_one)
  simpa [MeasureTheory.integral_const, Real.volume_Icc] using hvol

private lemma supportFunction_unitSquare (u : ℝ²) :
    supportFunction unitSquare u = max (u 0) 0 + max (u 1) 0 := by
  have hbd : Bornology.IsBounded unitSquare := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ²)]
    refine ⟨2, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖x i‖ ^ 2 ≤ 4 := by
      rw [Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    calc Real.sqrt (∑ i : Fin 2, ‖x i‖ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsum
      _ = 2 := by norm_num
  have hne : unitSquare.Nonempty := ⟨0, by simp [unitSquare]⟩
  apply le_antisymm
  · refine supportFunction_le hne u fun x hx => ?_
    rw [inner_eq_coords]
    have h0 : x 0 * u 0 ≤ max (u 0) 0 := by
      rcases le_total (u 0) 0 with hu | hu
      · rw [max_eq_right hu]; nlinarith [hx.1]
      · rw [max_eq_left hu]; nlinarith [hx.2.1]
    have h1 : x 1 * u 1 ≤ max (u 1) 0 := by
      rcases le_total (u 1) 0 with hu | hu
      · rw [max_eq_right hu]; nlinarith [hx.2.2.1]
      · rw [max_eq_left hu]; nlinarith [hx.2.2.2]
    linarith
  · let x : ℝ² := mk2 (if 0 ≤ u 0 then 1 else 0) (if 0 ≤ u 1 then 1 else 0)
    have hx : x ∈ unitSquare := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [x] <;> split_ifs <;> norm_num
    have hle := le_supportFunction hbd hx u
    rw [inner_eq_coords] at hle
    have h0 : x 0 * u 0 = max (u 0) 0 := by
      simp only [x, mk2_zero]
      split_ifs with h
      · rw [one_mul, max_eq_left h]
      · rw [zero_mul, max_eq_right (le_of_not_ge h)]
    have h1 : x 1 * u 1 = max (u 1) 0 := by
      simp only [x, mk2_one]
      split_ifs with h
      · rw [one_mul, max_eq_left h]
      · rw [zero_mul, max_eq_right (le_of_not_ge h)]
    linarith

private lemma supportFunction_neg_unitSquare (u : ℝ²) :
    supportFunction (-unitSquare) u = max (-u 0) 0 + max (-u 1) 0 := by
  rw [supportFunction_neg, supportFunction_unitSquare]
  rfl

private def unitSquareLpSum (q : ℝ) : Set ℝ² :=
  {x | max (x 0) 0 ^ q + max (-x 1) 0 ^ q ≤ 1 ∧ max (-x 0) 0 ^ q + max (x 1) 0 ^ q ≤ 1}

private lemma lpSum_unitSquare_eq {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    lpSum p unitSquare (-unitSquare) = unitSquareLpSum q := by
  have hpq := holderConj_of_one_lt hp hq
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  ext x
  constructor
  · intro hx
    have hstep : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        a ^ q + b ^ q ≤ (a ^ q + b ^ q) ^ (1 / p) → a ^ q + b ^ q ≤ 1 := by
      intro a b ha hb hle
      set S := a ^ q + b ^ q
      have hS_nn : 0 ≤ S := add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q)
      rcases hS_nn.eq_or_lt with hS0 | hS_pos
      · linarith
      · have h1 : S ^ (1 / q) ≤ 1 := by
          have hmul : S ^ (1 / q) * S ^ (1 / p) = S := by
            rw [← Real.rpow_add hS_pos, add_comm, hq, Real.rpow_one]
          have hSp : 0 < S ^ (1 / p) := Real.rpow_pos_of_pos hS_pos _
          nlinarith
        calc S = (S ^ (1 / q)) ^ q := by
              rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
          _ ≤ 1 ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) h1 hq0.le
          _ = 1 := Real.one_rpow q
    have hmul_max : ∀ t : ℝ, t * max t 0 ^ (q - 1) = max t 0 ^ q := by
      intro t
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht, Real.zero_rpow (by linarith : q - 1 ≠ 0), Real.zero_rpow hq0.ne', mul_zero]
      · rw [max_eq_left ht]
        rcases ht.eq_or_lt with rfl | ht_pos
        · rw [Real.zero_rpow hq0.ne', zero_mul]
        · calc t * t ^ (q - 1) = t ^ (1 : ℝ) * t ^ (q - 1) := by rw [Real.rpow_one]
            _ = t ^ (1 + (q - 1)) := (Real.rpow_add ht_pos 1 (q - 1)).symm
            _ = t ^ q := by congr 1; ring
    constructor
    · let a := max (x 0) 0
      let b := max (-x 1) 0
      have ha : 0 ≤ a := le_max_right _ _
      have hb : 0 ≤ b := le_max_right _ _
      let u : ℝ² := mk2 (a ^ (q - 1)) (-(b ^ (q - 1)))
      have hu := hx u
      have hu0 : 0 ≤ a ^ (q - 1) := Real.rpow_nonneg ha _
      have hu1 : 0 ≤ b ^ (q - 1) := Real.rpow_nonneg hb _
      have hs1 : supportFunction unitSquare u = a ^ (q - 1) := by
        rw [supportFunction_unitSquare]
        simp [u, max_eq_left hu0, max_eq_right (neg_nonpos.mpr hu1)]
      have hs2 : supportFunction (-unitSquare) u = b ^ (q - 1) := by
        rw [supportFunction_neg_unitSquare]
        simp [u, max_eq_right (neg_nonpos.mpr hu0), max_eq_left hu1]
      have hin : inner ℝ x u = a ^ q + b ^ q := by
        rw [inner_eq_coords]
        simp only [u, mk2_zero, mk2_one]
        have h1 := hmul_max (x 0)
        have h2 := hmul_max (-x 1)
        linarith
      rw [hin, hs1, hs2, ← Real.rpow_mul ha, ← Real.rpow_mul hb, holder_symm_sub_one_mul hpq] at hu
      exact hstep a b ha hb hu
    · let a := max (-x 0) 0
      let b := max (x 1) 0
      have ha : 0 ≤ a := le_max_right _ _
      have hb : 0 ≤ b := le_max_right _ _
      let u : ℝ² := mk2 (-(a ^ (q - 1))) (b ^ (q - 1))
      have hu := hx u
      have hu0 : 0 ≤ a ^ (q - 1) := Real.rpow_nonneg ha _
      have hu1 : 0 ≤ b ^ (q - 1) := Real.rpow_nonneg hb _
      have hs1 : supportFunction unitSquare u = b ^ (q - 1) := by
        rw [supportFunction_unitSquare]
        simp [u, max_eq_right (neg_nonpos.mpr hu0), max_eq_left hu1]
      have hs2 : supportFunction (-unitSquare) u = a ^ (q - 1) := by
        rw [supportFunction_neg_unitSquare]
        simp [u, max_eq_left hu0, max_eq_right (neg_nonpos.mpr hu1)]
      have hin : inner ℝ x u = a ^ q + b ^ q := by
        rw [inner_eq_coords]
        simp only [u, mk2_zero, mk2_one]
        have h1 := hmul_max (-x 0)
        have h2 := hmul_max (x 1)
        linarith
      rw [hin, hs1, hs2, ← Real.rpow_mul ha, ← Real.rpow_mul hb, holder_symm_sub_one_mul hpq,
        add_comm (b ^ q)] at hu
      exact hstep a b ha hb hu
  · rintro ⟨hA, hB⟩ u
    rw [inner_eq_coords, supportFunction_unitSquare, supportFunction_neg_unitSquare]
    have hbound : ∀ t s : ℝ, max t 0 ^ q + max s 0 ^ q ≤ 1 → t ≤ 1 := by
      intro t s hts
      have h1 : max t 0 ^ q ≤ 1 := by
        have : 0 ≤ max s 0 ^ q := Real.rpow_nonneg (le_max_right _ _) q
        linarith
      have h2 : max t 0 ≤ 1 := by
        calc max t 0 = (max t 0 ^ q) ^ (1 / q) := by
              rw [← Real.rpow_mul (le_max_right _ _), mul_one_div_cancel hq0.ne', Real.rpow_one]
          _ ≤ 1 ^ (1 / q) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
          _ = 1 := Real.one_rpow _
      exact (le_max_left _ _).trans h2
    have hx0_le : x 0 ≤ 1 := hbound (x 0) (-x 1) hA
    have hnx1_le : -x 1 ≤ 1 := hbound (-x 1) (x 0) (by linarith)
    have hnx0_le : -x 0 ≤ 1 := hbound (-x 0) (x 1) hB
    have hx1_le : x 1 ≤ 1 := hbound (x 1) (-x 0) (by linarith)
    have hholder2 : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
        a ^ q + b ^ q ≤ 1 → a * c + b * d ≤ (c ^ p + d ^ p) ^ (1 / p) := by
      intro a b c d ha hb hc hd hab
      have h := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin 2)) ![c, d] ![a, b] hpq
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc, abs_of_nonneg hd] at h
      have h1 : (a ^ q + b ^ q) ^ (1 / q) ≤ 1 := by
        calc (a ^ q + b ^ q) ^ (1 / q) ≤ 1 ^ (1 / q) :=
              Real.rpow_le_rpow (by positivity) hab (by positivity)
          _ = 1 := Real.one_rpow _
      have hnn : 0 ≤ (c ^ p + d ^ p) ^ (1 / p) := Real.rpow_nonneg (by positivity) _
      calc a * c + b * d = c * a + d * b := by ring
        _ ≤ (c ^ p + d ^ p) ^ (1 / p) * (a ^ q + b ^ q) ^ (1 / q) := h
        _ ≤ (c ^ p + d ^ p) ^ (1 / p) * 1 := mul_le_mul_of_nonneg_left h1 hnn
        _ = (c ^ p + d ^ p) ^ (1 / p) := mul_one _
    rcases le_total 0 (u 0) with hu0 | hu0 <;> rcases le_total 0 (u 1) with hu1 | hu1
    · rw [max_eq_left hu0, max_eq_left hu1, max_eq_right (neg_nonpos.mpr hu0),
        max_eq_right (neg_nonpos.mpr hu1), add_zero, Real.zero_rpow hp0.ne', add_zero,
        ← Real.rpow_mul (by linarith), mul_one_div_cancel hp0.ne', Real.rpow_one]
      nlinarith
    · rw [max_eq_left hu0, max_eq_right hu1, max_eq_right (neg_nonpos.mpr hu0),
        max_eq_left (neg_nonneg.mpr hu1), add_zero, zero_add]
      calc x 0 * u 0 + x 1 * u 1 = x 0 * u 0 + (-x 1) * (-u 1) := by ring
        _ ≤ max (x 0) 0 * u 0 + max (-x 1) 0 * (-u 1) :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0)
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (neg_nonneg.mpr hu1))
        _ ≤ (u 0 ^ p + (-u 1) ^ p) ^ (1 / p) :=
            hholder2 _ _ _ _ (le_max_right _ _) (le_max_right _ _) hu0 (neg_nonneg.mpr hu1) hA
    · rw [max_eq_right hu0, max_eq_left hu1, max_eq_left (neg_nonneg.mpr hu0),
        max_eq_right (neg_nonpos.mpr hu1), zero_add, add_zero]
      calc x 0 * u 0 + x 1 * u 1 = x 1 * u 1 + (-x 0) * (-u 0) := by ring
        _ ≤ max (x 1) 0 * u 1 + max (-x 0) 0 * (-u 0) :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hu1)
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (neg_nonneg.mpr hu0))
        _ ≤ (u 1 ^ p + (-u 0) ^ p) ^ (1 / p) :=
            hholder2 _ _ _ _ (le_max_right _ _) (le_max_right _ _) hu1 (neg_nonneg.mpr hu0)
              (by linarith [hB])
    · rw [max_eq_right hu0, max_eq_right hu1, max_eq_left (neg_nonneg.mpr hu0),
        max_eq_left (neg_nonneg.mpr hu1), add_zero, Real.zero_rpow hp0.ne', zero_add,
        ← Real.rpow_mul (by linarith), mul_one_div_cancel hp0.ne', Real.rpow_one]
      nlinarith

private lemma volume_unitSquareLpSum {q : ℝ} (hq : 1 < q) :
    volume (unitSquareLpSum q) = ENNReal.ofReal (rsConstant q) := by
  have hq0 : 0 < q := by linarith
  let f : ℝ → ℝ := fun x => if 0 ≤ x then -((1 - x ^ q) ^ (1 / q)) else -1
  let g : ℝ → ℝ := fun x => if 0 ≤ x then 1 else (1 - (-x) ^ q) ^ (1 / q)
  have hpre : unitSquareLpSum q =
      equivProd ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} := by
    ext x
    simp only [unitSquareLpSum, Set.mem_ofPred_eq, Set.mem_preimage, equivProd_apply, Set.mem_Icc,
      f, g]
    constructor
    · rintro ⟨hA, hB⟩
      have hbound : ∀ t s : ℝ, max t 0 ^ q + max s 0 ^ q ≤ 1 → t ≤ 1 := by
        intro t s hts
        have h1 : max t 0 ^ q ≤ 1 := by
          have : 0 ≤ max s 0 ^ q := Real.rpow_nonneg (le_max_right _ _) q
          linarith
        have h2 : max t 0 ≤ 1 := by
          calc max t 0 = (max t 0 ^ q) ^ (1 / q) := by
                rw [← Real.rpow_mul (le_max_right _ _), mul_one_div_cancel hq0.ne', Real.rpow_one]
            _ ≤ 1 ^ (1 / q) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
            _ = 1 := Real.one_rpow _
        exact (le_max_left _ _).trans h2
      have hx0_le : x 0 ≤ 1 := hbound (x 0) (-x 1) hA
      have hnx0_le : -x 0 ≤ 1 := hbound (-x 0) (x 1) hB
      refine ⟨⟨by linarith, hx0_le⟩, ?_, ?_⟩
      · split_ifs with h0
        · rw [max_eq_left h0] at hA
          have h1 : max (-x 1) 0 ^ q ≤ 1 - x 0 ^ q := by linarith
          have h2 : max (-x 1) 0 ≤ (1 - x 0 ^ q) ^ (1 / q) := by
            calc max (-x 1) 0 = (max (-x 1) 0 ^ q) ^ (1 / q) := by
                  rw [← Real.rpow_mul (le_max_right _ _), mul_one_div_cancel hq0.ne', Real.rpow_one]
              _ ≤ (1 - x 0 ^ q) ^ (1 / q) :=
                  Real.rpow_le_rpow (by positivity) h1 (by positivity)
          linarith [le_max_left (-x 1) 0]
        · linarith [hbound (-x 1) (x 0) (by linarith)]
      · split_ifs with h0
        · exact hbound (x 1) (-x 0) (by linarith)
        · push Not at h0
          rw [max_eq_left (by linarith : 0 ≤ -x 0)] at hB
          have h1 : max (x 1) 0 ^ q ≤ 1 - (-x 0) ^ q := by linarith
          have h2 : max (x 1) 0 ≤ (1 - (-x 0) ^ q) ^ (1 / q) := by
            calc max (x 1) 0 = (max (x 1) 0 ^ q) ^ (1 / q) := by
                  rw [← Real.rpow_mul (le_max_right _ _), mul_one_div_cancel hq0.ne', Real.rpow_one]
              _ ≤ (1 - (-x 0) ^ q) ^ (1 / q) :=
                  Real.rpow_le_rpow (by positivity) h1 (by positivity)
          exact (le_max_left _ _).trans h2
    · rintro ⟨⟨hx1, hx2⟩, hy1, hy2⟩
      split_ifs at hy1 hy2 with h0
      · have h0q : x 0 ^ q ≤ 1 := by
          calc x 0 ^ q ≤ 1 ^ q := Real.rpow_le_rpow h0 hx2 hq0.le
            _ = 1 := Real.one_rpow q
        constructor
        · rw [max_eq_left h0]
          have hny : max (-x 1) 0 ≤ (1 - x 0 ^ q) ^ (1 / q) :=
            max_le (by linarith) (Real.rpow_nonneg (by linarith) _)
          have hnyq : max (-x 1) 0 ^ q ≤ 1 - x 0 ^ q := by
            calc max (-x 1) 0 ^ q ≤ ((1 - x 0 ^ q) ^ (1 / q)) ^ q :=
                  Real.rpow_le_rpow (le_max_right _ _) hny hq0.le
              _ = 1 - x 0 ^ q := by
                  rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hq0.ne', Real.rpow_one]
          linarith
        · rw [max_eq_right (neg_nonpos.mpr h0), Real.zero_rpow hq0.ne', zero_add]
          have hy : max (x 1) 0 ≤ 1 := max_le hy2 zero_le_one
          calc max (x 1) 0 ^ q ≤ 1 ^ q := Real.rpow_le_rpow (le_max_right _ _) hy hq0.le
            _ = 1 := Real.one_rpow q
      · push Not at h0
        have h0q : (-x 0) ^ q ≤ 1 := by
          calc (-x 0) ^ q ≤ 1 ^ q := Real.rpow_le_rpow (by linarith) (by linarith) hq0.le
            _ = 1 := Real.one_rpow q
        constructor
        · rw [max_eq_right h0.le, Real.zero_rpow hq0.ne', zero_add]
          have hny : max (-x 1) 0 ≤ 1 := max_le (by linarith) zero_le_one
          calc max (-x 1) 0 ^ q ≤ 1 ^ q := Real.rpow_le_rpow (le_max_right _ _) hny hq0.le
            _ = 1 := Real.one_rpow q
        · rw [max_eq_left (by linarith : 0 ≤ -x 0)]
          have hy : max (x 1) 0 ≤ (1 - (-x 0) ^ q) ^ (1 / q) :=
            max_le hy2 (Real.rpow_nonneg (by linarith) _)
          have hyq : max (x 1) 0 ^ q ≤ 1 - (-x 0) ^ q := by
            calc max (x 1) 0 ^ q ≤ ((1 - (-x 0) ^ q) ^ (1 / q)) ^ q :=
                  Real.rpow_le_rpow (le_max_right _ _) hy hq0.le
              _ = 1 - (-x 0) ^ q := by
                  rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hq0.ne', Real.rpow_one]
          linarith
  rw [hpre, volume_preimage_equivProd]
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ici
      (((measurable_const.sub (measurable_id.pow_const q)).pow_const (1 / q)).neg)
      measurable_const
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ici measurable_const
      ((measurable_const.sub (measurable_id.neg.pow_const q)).pow_const (1 / q))
  have hphi_cont : Continuous (fun x : ℝ => (1 - |x| ^ q) ^ (1 / q)) :=
    (continuous_const.sub (continuous_abs.rpow_const (fun _ => Or.inr hq0.le))).rpow_const
      (fun _ => Or.inr (one_div_nonneg.mpr hq0.le))
  have hf_int : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume := by
    refine Integrable.mono' (g := fun _ : ℝ => (2 : ℝ))
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) hf_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    simp only [Real.norm_eq_abs, f]
    split_ifs with h0
    · have hxq : x ^ q ≤ 1 := by
        calc x ^ q ≤ 1 ^ q := Real.rpow_le_rpow h0 hx.2 hq0.le
          _ = 1 := Real.one_rpow q
      rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      have hle1 : (1 - x ^ q) ^ (1 / q) ≤ 1 := by
        calc (1 - x ^ q) ^ (1 / q) ≤ 1 ^ (1 / q) :=
              Real.rpow_le_rpow (by linarith) (by linarith [Real.rpow_nonneg h0 q]) (by positivity)
          _ = 1 := Real.one_rpow _
      linarith
    · norm_num
  have hg_int : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume := by
    refine Integrable.mono' (g := fun _ : ℝ => (2 : ℝ))
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) hg_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    simp only [Real.norm_eq_abs, g]
    split_ifs with h0
    · norm_num
    · push Not at h0
      have hxq : (-x) ^ q ≤ 1 := by
        calc (-x) ^ q ≤ 1 ^ q := Real.rpow_le_rpow (by linarith) (by linarith [hx.1]) hq0.le
          _ = 1 := Real.one_rpow q
      rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      have hle1 : (1 - (-x) ^ q) ^ (1 / q) ≤ 1 := by
        calc (1 - (-x) ^ q) ^ (1 / q) ≤ 1 ^ (1 / q) :=
              Real.rpow_le_rpow (by linarith)
                (by linarith [Real.rpow_nonneg (by linarith : 0 ≤ -x) q]) (by positivity)
          _ = 1 := Real.one_rpow _
      linarith
  have hfg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x ≤ g x := by
    intro x hx
    simp only [f, g]
    split_ifs with h0
    · have hxq : x ^ q ≤ 1 := by
        calc x ^ q ≤ 1 ^ q := Real.rpow_le_rpow h0 hx.2 hq0.le
          _ = 1 := Real.one_rpow q
      linarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 - x ^ q) (1 / q)]
    · push Not at h0
      have hxq : (-x) ^ q ≤ 1 := by
        calc (-x) ^ q ≤ 1 ^ q := Real.rpow_le_rpow (by linarith) (by linarith [hx.1]) hq0.le
          _ = 1 := Real.one_rpow q
      linarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 - (-x) ^ q) (1 / q)]
  rw [volume_regionBetween_cc_eq_integral hf_meas hg_meas hf_int hg_int measurableSet_Icc hfg]
  congr 1
  rw [MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcongr : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, g x - f x = 1 + (1 - |x| ^ q) ^ (1 / q) := by
    intro x _
    simp only [f, g]
    split_ifs with h0
    · rw [abs_of_nonneg h0]; ring
    · push Not at h0; rw [abs_of_neg h0]; ring
  rw [intervalIntegral.integral_congr hcongr]
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-1) 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ => (1 - |x| ^ q) ^ (1 / q)) volume (-1) 1 :=
    hphi_cont.intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (-1 : ℝ)) (b := 0) (c := 1)
    (hphi_cont.intervalIntegrable (-1) 0) (hphi_cont.intervalIntegrable 0 1)
  rw [← hsplit]
  have hneg : ∫ x in (-1 : ℝ)..0, (1 - |x| ^ q) ^ (1 / q) =
      ∫ x in (0 : ℝ)..1, (1 - |x| ^ q) ^ (1 / q) := by
    have := intervalIntegral.integral_comp_neg (fun x : ℝ => (1 - |x| ^ q) ^ (1 / q))
      (a := (0 : ℝ)) (b := 1)
    simpa only [neg_zero, abs_neg] using this.symm
  rw [hneg]
  have hpos : ∫ x in (0 : ℝ)..1, (1 - |x| ^ q) ^ (1 / q) =
      ∫ x in (0 : ℝ)..1, (1 - x ^ q) ^ (1 / q) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp [abs_of_nonneg hx.1]
  rw [hpos, rsConstant_eq_integral hq]
  ring

theorem volume_lpSum_eq_of_isParallelogramAtOrigin (K : Set ℝ²)
    (hpar : IsParallelogramAtOrigin K) (p q : ℝ) (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p K (-K)) = ENNReal.ofReal (rsConstant q) * volume K := by
  rcases hpar with ⟨a, b, hli, rfl⟩
  have hpq := holderConj_of_one_lt hp hq
  have hdet : det2 a b ≠ 0 := det2_ne_zero_of_linearIndependent hli
  let e : ℝ² ≃ₗ[ℝ] ℝ² := linearEquivOfDetNeZero a b hdet
  have hcoe : (e : ℝ² → ℝ²) = ⇑e.toLinearMap := rfl
  have hK : convexHull ℝ ({0, a, b, a + b} : Set ℝ²) = e '' unitSquare := by
    rw [← unitSquare_eq_convexHull, hcoe, LinearMap.image_convexHull e.toLinearMap]
    congr 1
    ext y
    have he0 : e.toLinearMap e0 = a := by
      apply ext2 <;> simp [e, linearEquivOfDetNeZero_apply, e0]
    have he1 : e.toLinearMap e1 = b := by
      apply ext2 <;> simp [e, linearEquivOfDetNeZero_apply, e1]
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, map_zero _⟩
      · exact ⟨e0, Or.inr (Or.inl rfl), he0⟩
      · exact ⟨e1, Or.inr (Or.inr (Or.inl rfl)), he1⟩
      · exact ⟨e0 + e1, Or.inr (Or.inr (Or.inr rfl)), by rw [map_add, he0, he1]⟩
    · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl (map_zero _)
      · exact Or.inr (Or.inl he0)
      · exact Or.inr (Or.inr (Or.inl he1))
      · exact Or.inr (Or.inr (Or.inr (by rw [map_add, he0, he1])))
  rw [hK, neg_image_linearEquiv, lpSum_linearEquiv, hcoe,
    Measure.addHaar_image_linearMap volume e.toLinearMap (lpSum p unitSquare (-unitSquare)),
    Measure.addHaar_image_linearMap volume e.toLinearMap unitSquare,
    lpSum_unitSquare_eq hp hq, volume_unitSquareLpSum hpq.symm.lt, volume_unitSquare, mul_one,
    mul_comm]

/-! ### Section 4: Triangles, Quarter-$\ell_q$-Ball Sector Area, and the Convexity Inequality -/

private def stdTriClosed : Set ℝ² := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}
private def stdTriOpen : Set ℝ² := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}

private def closedTriangle (a b : ℝ²) : Set ℝ² :=
  {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ x = s • a + t • b}

private def openTriangle (a b : ℝ²) : Set ℝ² :=
  {x | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ x = s • a + t • b}

private lemma volume_stdTriClosed : volume stdTriClosed = ENNReal.ofReal (1 / 2) := by
  have hpre : stdTriClosed = equivProd ⁻¹'
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) (1 - p.1)} := by
    ext x
    simp only [stdTriClosed, Set.mem_ofPred_eq, Set.mem_preimage, equivProd_apply, Set.mem_Icc]
    constructor
    · rintro ⟨h0, h1, h01⟩; exact ⟨⟨h0, by linarith⟩, h1, by linarith⟩
    · rintro ⟨⟨h0, _⟩, h1, h01⟩; exact ⟨h0, h1, by linarith⟩
  rw [hpre, volume_preimage_equivProd]
  have hf_int : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc 0 1) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hg_int : IntegrableOn (fun x : ℝ => 1 - x) (Set.Icc 0 1) volume :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  have hg_meas : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
  rw [volume_regionBetween_cc_eq_integral (f := fun _ : ℝ => (0 : ℝ)) (g := fun x : ℝ => 1 - x)
    measurable_const hg_meas hf_int hg_int measurableSet_Icc (fun x hx => by linarith [hx.2])]
  congr 1
  rw [MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [sub_zero]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
    intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num

private lemma volume_stdTriOpen : volume stdTriOpen = ENNReal.ofReal (1 / 2) := by
  have hpre : stdTriOpen = equivProd ⁻¹' regionBetween (fun _ => (0 : ℝ)) (fun x => 1 - x) (Set.Ioo 0 1) := by
    ext x
    simp only [stdTriOpen, Set.mem_ofPred_eq, Set.mem_preimage, equivProd_apply, regionBetween,
      Set.mem_Ioo]
    constructor
    · rintro ⟨h0, h1, h01⟩; exact ⟨⟨h0, by linarith⟩, h1, by linarith⟩
    · rintro ⟨⟨h0, _⟩, h1, h01⟩; exact ⟨h0, h1, by linarith⟩
  rw [hpre, volume_preimage_equivProd]
  have hf_int : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioo 0 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hg_int : IntegrableOn (fun x : ℝ => 1 - x) (Set.Ioo 0 1) volume :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [volume_regionBetween_oo_eq_integral hf_int hg_int measurableSet_Ioo
    (fun x hx => by linarith [hx.2])]
  congr 1
  rw [MeasureTheory.setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [sub_zero]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
    intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num

private lemma volume_closedTriangle_eq {a b : ℝ²} (hdet : 0 ≤ det2 a b) :
    volume (closedTriangle a b) = ENNReal.ofReal (det2 a b / 2) := by
  have himg : closedTriangle a b = (linearMapOfVecs a b) '' stdTriClosed := by
    ext y
    simp only [closedTriangle, Set.mem_ofPred_eq, Set.mem_image, stdTriClosed, linearMapOfVecs_apply]
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨mk2 s t, ⟨hs, ht, hst⟩, by simp⟩
    · rintro ⟨x, ⟨h0, h1, h01⟩, rfl⟩
      exact ⟨x 0, x 1, h0, h1, h01, rfl⟩
  rw [himg, Measure.addHaar_image_linearMap, det_linearMapOfVecs, abs_of_nonneg hdet,
    volume_stdTriClosed, ← ENNReal.ofReal_mul hdet]
  congr 1; ring

private lemma volume_openTriangle_eq {a b : ℝ²} (hdet : 0 ≤ det2 a b) :
    volume (openTriangle a b) = ENNReal.ofReal (det2 a b / 2) := by
  have himg : openTriangle a b = (linearMapOfVecs a b) '' stdTriOpen := by
    ext y
    simp only [openTriangle, Set.mem_ofPred_eq, Set.mem_image, stdTriOpen, linearMapOfVecs_apply]
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨mk2 s t, ⟨hs, ht, hst⟩, by simp⟩
    · rintro ⟨x, ⟨h0, h1, h01⟩, rfl⟩
      exact ⟨x 0, x 1, h0, h1, h01, rfl⟩
  rw [himg, Measure.addHaar_image_linearMap, det_linearMapOfVecs, abs_of_nonneg hdet,
    volume_stdTriOpen, ← ENNReal.ofReal_mul hdet]
  congr 1; ring

private noncomputable def lqCurve (q x : ℝ) : ℝ := (1 - |x| ^ q) ^ (1 / q)

private lemma continuous_lqCurve {q : ℝ} (hq0 : 0 < q) : Continuous (lqCurve q) :=
  (continuous_const.sub (continuous_abs.rpow_const fun _ => Or.inr hq0.le)).rpow_const
    fun _ => Or.inr (one_div_nonneg.mpr hq0.le)

private noncomputable def sectorAreaFn (q u : ℝ) : ℝ :=
  (1 / 2) * u ^ (1 / q) * (1 - u) ^ (1 / q) + ∫ x in (1 - u) ^ (1 / q)..1, lqCurve q x

private lemma sectorAreaFn_zero {q : ℝ} (hq0 : 0 < q) : sectorAreaFn q 0 = 0 := by
  rw [sectorAreaFn, Real.zero_rpow (one_div_pos.mpr hq0).ne']
  simp

private lemma sectorAreaFn_one {q : ℝ} (hq : 1 < q) :
    sectorAreaFn q 1 = (rsConstant q - 2) / 2 := by
  have hq0 : 0 < q := by linarith
  simp only [sectorAreaFn, sub_self, Real.zero_rpow (one_div_pos.mpr hq0).ne', mul_zero, zero_add]
  have hcongr : ∫ x in (0 : ℝ)..1, lqCurve q x = ∫ x in (0 : ℝ)..1, (1 - x ^ q) ^ (1 / q) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp [lqCurve, abs_of_nonneg hx.1]
  rw [hcongr, rsConstant_eq_integral hq]
  ring

private lemma continuous_sectorAreaFn {q : ℝ} (hq0 : 0 < q) : Continuous (sectorAreaFn q) := by
  have h1 : Continuous (fun u : ℝ => (1 / 2) * u ^ (1 / q) * (1 - u) ^ (1 / q)) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (one_div_nonneg.mpr hq0.le))).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (one_div_nonneg.mpr hq0.le))
  have h_int : Continuous (fun a : ℝ => ∫ x in a..1, lqCurve q x) := by
    have hcont := continuous_lqCurve hq0
    have hright : Continuous (fun a : ℝ => ∫ x in (1 : ℝ)..a, lqCurve q x) :=
      intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 1
    have hneg : (fun a : ℝ => ∫ x in a..1, lqCurve q x) = fun a => -(∫ x in (1 : ℝ)..a, lqCurve q x) := by
      ext a; exact intervalIntegral.integral_symm 1 a
    rw [hneg]
    exact hright.neg
  exact h1.add (h_int.comp ((continuous_const.sub continuous_id).rpow_const
    fun _ => Or.inr (one_div_nonneg.mpr hq0.le)))

private lemma hasDerivAt_sectorAreaFn {q u : ℝ} (hq : 1 < q) (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (sectorAreaFn q) ((1 / (2 * q)) * u ^ (1 / q - 1) * (1 - u) ^ (1 / q - 1)) u := by
  have hq0 : 0 < q := by linarith
  have h1u : 0 < 1 - u := by linarith
  have ha : HasDerivAt (fun x : ℝ => x ^ (1 / q)) ((1 / q) * u ^ (1 / q - 1)) u := by
    simpa using (hasDerivAt_id u).rpow_const (p := 1 / q) (Or.inl hu0.ne')
  have hb : HasDerivAt (fun x : ℝ => (1 - x) ^ (1 / q)) (-(1 / q) * (1 - u) ^ (1 / q - 1)) u := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hr := hsub.rpow_const (p := 1 / q) (Or.inl h1u.ne')
    convert hr using 1; ring
  have hprod : HasDerivAt (fun x : ℝ => (1 / 2) * x ^ (1 / q) * (1 - x) ^ (1 / q))
      ((1 / 2) * ((1 / q) * u ^ (1 / q - 1) * (1 - u) ^ (1 / q) +
        u ^ (1 / q) * (-(1 / q) * (1 - u) ^ (1 / q - 1)))) u := by
    have hmul := (ha.const_mul (1 / 2 : ℝ)).mul hb
    convert hmul using 1; ring
  have hint_deriv : HasDerivAt (fun a : ℝ => ∫ x in a..1, lqCurve q x) (-lqCurve q ((1 - u) ^ (1 / q)))
      ((1 - u) ^ (1 / q)) := by
    have hcont := continuous_lqCurve hq0
    have hright := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 1 ((1 - u) ^ (1 / q)))
      (hcont.stronglyMeasurableAtFilter volume (nhds ((1 - u) ^ (1 / q))))
      hcont.continuousAt
    have hneg : (fun a : ℝ => ∫ x in a..1, lqCurve q x) = fun a => -(∫ x in (1 : ℝ)..a, lqCurve q x) := by
      ext a; exact intervalIntegral.integral_symm 1 a
    rw [hneg]
    exact hright.neg
  have hcomp : HasDerivAt (fun x : ℝ => ∫ y in (1 - x) ^ (1 / q)..1, lqCurve q y)
      (-lqCurve q ((1 - u) ^ (1 / q)) * (-(1 / q) * (1 - u) ^ (1 / q - 1))) u := by
    simpa [Function.comp_def] using hint_deriv.comp u hb
  have hlq_val : lqCurve q ((1 - u) ^ (1 / q)) = u ^ (1 / q) := by
    unfold lqCurve
    rw [abs_of_pos (Real.rpow_pos_of_pos h1u _), ← Real.rpow_mul h1u.le,
      one_div_mul_cancel hq0.ne', Real.rpow_one]
    ring_nf
  have htot : HasDerivAt (sectorAreaFn q)
      ((1 / 2) * ((1 / q) * u ^ (1 / q - 1) * (1 - u) ^ (1 / q) +
        u ^ (1 / q) * (-(1 / q) * (1 - u) ^ (1 / q - 1))) +
        -lqCurve q ((1 - u) ^ (1 / q)) * (-(1 / q) * (1 - u) ^ (1 / q - 1))) u :=
    hprod.add hcomp
  refine htot.congr_deriv ?_
  rw [hlq_val]
  have hu_split : u ^ (1 / q) = u * u ^ (1 / q - 1) := by
    conv_lhs => rw [show (1 / q : ℝ) = 1 + (1 / q - 1) by ring]
    rw [Real.rpow_add hu0, Real.rpow_one]
  have h1u_split : (1 - u) ^ (1 / q) = (1 - u) * (1 - u) ^ (1 / q - 1) := by
    conv_lhs => rw [show (1 / q : ℝ) = 1 + (1 / q - 1) by ring]
    rw [Real.rpow_add h1u, Real.rpow_one]
  rw [hu_split, h1u_split]
  ring

private def lqSector (q u₁ u₂ : ℝ) : Set ℝ² :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ^ q + x 1 ^ q ≤ 1 ∧
       u₁ * (x 0 ^ q + x 1 ^ q) ≤ x 1 ^ q ∧ x 1 ^ q ≤ u₂ * (x 0 ^ q + x 1 ^ q)}

private lemma volume_lqSector_eq {q u₁ u₂ : ℝ} (hq : 1 < q)
    (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ ≤ 1) :
    volume (lqSector q u₁ u₂) = ENNReal.ofReal (sectorAreaFn q u₂ - sectorAreaFn q u₁) := by
  have hq0 : 0 < q := by linarith
  have h1q : 0 < 1 / q := one_div_pos.mpr hq0
  by_cases h1 : u₁ = 1
  · have h2 : u₂ = 1 := le_antisymm hu₂ (h1 ▸ hu₁₂)
    subst h1 h2
    simp only [sub_self, ENNReal.ofReal_zero]
    have hsub : lqSector q 1 1 ⊆ equivProd ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 0 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1} := by
      intro x hx
      rcases hx with ⟨hx0, hx1, hsum, hlo, _⟩
      have hx0q : x 0 ^ q ≤ 0 := by linarith
      have hx0_eq : x 0 = 0 := by
        by_contra hne
        have hpos : 0 < x 0 := lt_of_le_of_ne hx0 (Ne.symm hne)
        linarith [Real.rpow_pos_of_pos hpos q]
      have hx1_le : x 1 ≤ 1 := by
        have hx1q : x 1 ^ q ≤ 1 := by linarith [Real.rpow_nonneg hx0 q]
        calc x 1 = (x 1 ^ q) ^ (1 / q) := by
              rw [← Real.rpow_mul hx1, mul_one_div_cancel hq0.ne', Real.rpow_one]
          _ ≤ 1 ^ (1 / q) := Real.rpow_le_rpow (Real.rpow_nonneg hx1 q) hx1q h1q.le
          _ = 1 := Real.one_rpow _
      simp [equivProd_apply, hx0_eq, hx1, hx1_le]
    have hvol0 : volume (equivProd ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 0 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1}) = 0 := by
      rw [volume_preimage_equivProd,
        volume_regionBetween_cc_eq_integral measurable_const measurable_const
          (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc (fun _ _ => zero_le_one)]
      simp [MeasureTheory.integral_const]
    exact le_antisymm ((measure_mono hsub).trans hvol0.le) bot_le
  · have hu₁_lt : u₁ < 1 := lt_of_le_of_ne (hu₁₂.trans hu₂) h1
    have h1u₁ : 0 < 1 - u₁ := by linarith
    set m₁ : ℝ := (u₁ / (1 - u₁)) ^ (1 / q)
    set α₁ : ℝ := (1 - u₁) ^ (1 / q)
    have hm₁_nn : 0 ≤ m₁ := Real.rpow_nonneg (div_nonneg hu₁ h1u₁.le) _
    have hα₁_pos : 0 < α₁ := Real.rpow_pos_of_pos h1u₁ _
    have hα₁_le1 : α₁ ≤ 1 := by
      calc α₁ ≤ 1 ^ (1 / q) := Real.rpow_le_rpow h1u₁.le (by linarith) h1q.le
        _ = 1 := Real.one_rpow _
    have hm₁_pow : m₁ ^ q = u₁ / (1 - u₁) := by
      rw [← Real.rpow_mul (div_nonneg hu₁ h1u₁.le), one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hα₁_pow : α₁ ^ q = 1 - u₁ := by
      rw [← Real.rpow_mul h1u₁.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hm₁_mul_α₁ : m₁ * α₁ ^ 2 = u₁ ^ (1 / q) * (1 - u₁) ^ (1 / q) := by
      have hm₁_eq : m₁ = u₁ ^ (1 / q) / (1 - u₁) ^ (1 / q) := Real.div_rpow hu₁ h1u₁.le (1 / q)
      rw [hm₁_eq]
      change u₁ ^ (1 / q) / α₁ * α₁ ^ 2 = u₁ ^ (1 / q) * α₁
      field_simp [hα₁_pos.ne']
    have hlo_iff : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        (u₁ * (x ^ q + y ^ q) ≤ y ^ q ↔ m₁ * x ≤ y) := by
      intro x y hx hy
      have h1 : u₁ * (x ^ q + y ^ q) ≤ y ^ q ↔ (u₁ / (1 - u₁)) * x ^ q ≤ y ^ q := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1u₁]
        constructor <;> intro h <;> nlinarith
      rw [h1, ← hm₁_pow, ← Real.mul_rpow hm₁_nn hx]
      constructor
      · intro h
        calc m₁ * x = ((m₁ * x) ^ q) ^ (1 / q) := by
              rw [← Real.rpow_mul (mul_nonneg hm₁_nn hx), mul_one_div_cancel hq0.ne', Real.rpow_one]
          _ ≤ (y ^ q) ^ (1 / q) := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hm₁_nn hx) q) h h1q.le
          _ = y := by rw [← Real.rpow_mul hy, mul_one_div_cancel hq0.ne', Real.rpow_one]
      · intro h
        exact Real.rpow_le_rpow (mul_nonneg hm₁_nn hx) h hq0.le
    by_cases h2 : u₂ = 1
    · subst h2
      let f : ℝ → ℝ := fun x => m₁ * x
      let g : ℝ → ℝ := fun x => lqCurve q x
      have hpre : lqSector q u₁ 1 =
          equivProd ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) α₁ ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} := by
        ext x
        simp only [lqSector, Set.mem_ofPred_eq, Set.mem_preimage, equivProd_apply, Set.mem_Icc,
          one_mul, f, g, lqCurve]
        constructor
        · rintro ⟨hx0, hx1, hsum, hlo, _⟩
          have hmx : m₁ * x 0 ≤ x 1 := (hlo_iff (x 0) (x 1) hx0 hx1).mp hlo
          have hx0q : x 0 ^ q ≤ 1 - u₁ := by nlinarith
          have hx0_le : x 0 ≤ α₁ := by
            calc x 0 = (x 0 ^ q) ^ (1 / q) := by
                  rw [← Real.rpow_mul hx0, mul_one_div_cancel hq0.ne', Real.rpow_one]
              _ ≤ (1 - u₁) ^ (1 / q) := Real.rpow_le_rpow (Real.rpow_nonneg hx0 q) hx0q h1q.le
          have hy_le : x 1 ≤ (1 - |x 0| ^ q) ^ (1 / q) := by
            rw [abs_of_nonneg hx0]
            calc x 1 = (x 1 ^ q) ^ (1 / q) := by
                  rw [← Real.rpow_mul hx1, mul_one_div_cancel hq0.ne', Real.rpow_one]
              _ ≤ (1 - x 0 ^ q) ^ (1 / q) :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hx1 q) (by linarith) h1q.le
          exact ⟨⟨hx0, hx0_le⟩, hmx, hy_le⟩
        · rintro ⟨⟨hx0, hx0_le⟩, hmx, hy_le⟩
          have hx1 : 0 ≤ x 1 := (mul_nonneg hm₁_nn hx0).trans hmx
          have hx0q : x 0 ^ q ≤ 1 - u₁ := by
            calc x 0 ^ q ≤ α₁ ^ q := Real.rpow_le_rpow hx0 hx0_le hq0.le
              _ = 1 - u₁ := hα₁_pow
          rw [abs_of_nonneg hx0] at hy_le
          have hyq : x 1 ^ q ≤ 1 - x 0 ^ q := by
            calc x 1 ^ q ≤ ((1 - x 0 ^ q) ^ (1 / q)) ^ q := Real.rpow_le_rpow hx1 hy_le hq0.le
              _ = 1 - x 0 ^ q := by
                  rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hq0.ne', Real.rpow_one]
          refine ⟨hx0, hx1, by linarith, (hlo_iff (x 0) (x 1) hx0 hx1).mpr hmx,
            by linarith [Real.rpow_nonneg hx0 q]⟩
      rw [hpre, volume_preimage_equivProd]
      have hf_cont : Continuous f := continuous_const.mul continuous_id
      have hg_cont : Continuous g := continuous_lqCurve hq0
      have hfg : ∀ x ∈ Set.Icc (0 : ℝ) α₁, f x ≤ g x := by
        intro x hx
        have hx0q : x ^ q ≤ 1 - u₁ := by
          calc x ^ q ≤ α₁ ^ q := Real.rpow_le_rpow hx.1 hx.2 hq0.le
            _ = 1 - u₁ := hα₁_pow
        have hm_pow : (m₁ * x) ^ q ≤ 1 - x ^ q := by
          rw [Real.mul_rpow hm₁_nn hx.1, hm₁_pow, div_mul_eq_mul_div, div_le_iff₀ h1u₁]
          nlinarith
        simp only [f, g, lqCurve, abs_of_nonneg hx.1]
        calc m₁ * x = ((m₁ * x) ^ q) ^ (1 / q) := by
              rw [← Real.rpow_mul (mul_nonneg hm₁_nn hx.1), mul_one_div_cancel hq0.ne', Real.rpow_one]
          _ ≤ (1 - x ^ q) ^ (1 / q) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hm₁_nn hx.1) q) hm_pow h1q.le
      rw [volume_regionBetween_cc_eq_integral hf_cont.measurable hg_cont.measurable
        hf_cont.continuousOn.integrableOn_Icc hg_cont.continuousOn.integrableOn_Icc
        measurableSet_Icc hfg]
      congr 1
      rw [MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm,
        ← intervalIntegral.integral_of_le hα₁_pos.le,
        intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 α₁)
          (hf_cont.intervalIntegrable 0 α₁)]
      have hint_f : ∫ x in (0 : ℝ)..α₁, f x = m₁ * α₁ ^ 2 / 2 := by
        simp only [f]
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := α₁) (c := 1)
        (hg_cont.intervalIntegrable 0 α₁) (hg_cont.intervalIntegrable α₁ 1)
      rw [hint_f, hm₁_mul_α₁]
      unfold sectorAreaFn
      simp only [sub_self, Real.zero_rpow h1q.ne', mul_zero, zero_add]
      change (∫ x in (0 : ℝ)..α₁, g x) - u₁ ^ (1 / q) * (1 - u₁) ^ (1 / q) / 2 =
        (∫ x in (0 : ℝ)..1, g x) - (1 / 2 * u₁ ^ (1 / q) * (1 - u₁) ^ (1 / q) + ∫ x in α₁..1, g x)
      linarith [hsplit]
    · have hu₂_lt : u₂ < 1 := lt_of_le_of_ne hu₂ h2
      have h1u₂ : 0 < 1 - u₂ := by linarith
      set m₂ : ℝ := (u₂ / (1 - u₂)) ^ (1 / q)
      set α₂ : ℝ := (1 - u₂) ^ (1 / q)
      have hm₂_nn : 0 ≤ m₂ := Real.rpow_nonneg (div_nonneg (hu₁.trans hu₁₂) h1u₂.le) _
      have hα₂_pos : 0 < α₂ := Real.rpow_pos_of_pos h1u₂ _
      have hα₂_le_α₁ : α₂ ≤ α₁ := Real.rpow_le_rpow h1u₂.le (by linarith) h1q.le
      have hm₂_pow : m₂ ^ q = u₂ / (1 - u₂) := by
        rw [← Real.rpow_mul (div_nonneg (hu₁.trans hu₁₂) h1u₂.le), one_div_mul_cancel hq0.ne',
          Real.rpow_one]
      have hα₂_pow : α₂ ^ q = 1 - u₂ := by
        rw [← Real.rpow_mul h1u₂.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
      have hm₂_mul_α₂ : m₂ * α₂ ^ 2 = u₂ ^ (1 / q) * (1 - u₂) ^ (1 / q) := by
        have hm₂_eq : m₂ = u₂ ^ (1 / q) / (1 - u₂) ^ (1 / q) :=
          Real.div_rpow (hu₁.trans hu₁₂) h1u₂.le (1 / q)
        rw [hm₂_eq]
        change u₂ ^ (1 / q) / α₂ * α₂ ^ 2 = u₂ ^ (1 / q) * α₂
        field_simp [hα₂_pos.ne']
      have hm₁_le_m₂ : m₁ ≤ m₂ := by
        refine Real.rpow_le_rpow (div_nonneg hu₁ h1u₁.le) ?_ h1q.le
        rw [div_le_div_iff₀ h1u₁ h1u₂]
        nlinarith
      have hhi_iff : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
          (y ^ q ≤ u₂ * (x ^ q + y ^ q) ↔ y ≤ m₂ * x) := by
        intro x y hx hy
        have h1 : y ^ q ≤ u₂ * (x ^ q + y ^ q) ↔ y ^ q ≤ (u₂ / (1 - u₂)) * x ^ q := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h1u₂]
          constructor <;> intro h <;> nlinarith
        rw [h1, ← hm₂_pow, ← Real.mul_rpow hm₂_nn hx]
        constructor
        · intro h
          calc y = (y ^ q) ^ (1 / q) := by
                rw [← Real.rpow_mul hy, mul_one_div_cancel hq0.ne', Real.rpow_one]
            _ ≤ ((m₂ * x) ^ q) ^ (1 / q) := Real.rpow_le_rpow (Real.rpow_nonneg hy q) h h1q.le
            _ = m₂ * x := by
                rw [← Real.rpow_mul (mul_nonneg hm₂_nn hx), mul_one_div_cancel hq0.ne', Real.rpow_one]
        · intro h
          exact Real.rpow_le_rpow hy h hq0.le
      let f : ℝ → ℝ := fun x => m₁ * x
      let g : ℝ → ℝ := fun x => min (m₂ * x) (lqCurve q x)
      have hpre : lqSector q u₁ u₂ =
          equivProd ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) α₁ ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} := by
        ext x
        simp only [lqSector, Set.mem_ofPred_eq, Set.mem_preimage, equivProd_apply, Set.mem_Icc,
          f, g, le_min_iff, lqCurve]
        constructor
        · rintro ⟨hx0, hx1, hsum, hlo, hhi⟩
          have hmx1 : m₁ * x 0 ≤ x 1 := (hlo_iff (x 0) (x 1) hx0 hx1).mp hlo
          have hmx2 : x 1 ≤ m₂ * x 0 := (hhi_iff (x 0) (x 1) hx0 hx1).mp hhi
          have hx0q : x 0 ^ q ≤ 1 - u₁ := by nlinarith
          have hx0_le : x 0 ≤ α₁ := by
            calc x 0 = (x 0 ^ q) ^ (1 / q) := by
                  rw [← Real.rpow_mul hx0, mul_one_div_cancel hq0.ne', Real.rpow_one]
              _ ≤ (1 - u₁) ^ (1 / q) := Real.rpow_le_rpow (Real.rpow_nonneg hx0 q) hx0q h1q.le
          have hy_le : x 1 ≤ (1 - |x 0| ^ q) ^ (1 / q) := by
            rw [abs_of_nonneg hx0]
            calc x 1 = (x 1 ^ q) ^ (1 / q) := by
                  rw [← Real.rpow_mul hx1, mul_one_div_cancel hq0.ne', Real.rpow_one]
              _ ≤ (1 - x 0 ^ q) ^ (1 / q) :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hx1 q) (by linarith) h1q.le
          exact ⟨⟨hx0, hx0_le⟩, hmx1, hmx2, hy_le⟩
        · rintro ⟨⟨hx0, hx0_le⟩, hmx1, hmx2, hy_le⟩
          have hx1 : 0 ≤ x 1 := (mul_nonneg hm₁_nn hx0).trans hmx1
          have hx0q : x 0 ^ q ≤ 1 - u₁ := by
            calc x 0 ^ q ≤ α₁ ^ q := Real.rpow_le_rpow hx0 hx0_le hq0.le
              _ = 1 - u₁ := hα₁_pow
          rw [abs_of_nonneg hx0] at hy_le
          have hyq : x 1 ^ q ≤ 1 - x 0 ^ q := by
            calc x 1 ^ q ≤ ((1 - x 0 ^ q) ^ (1 / q)) ^ q := Real.rpow_le_rpow hx1 hy_le hq0.le
              _ = 1 - x 0 ^ q := by
                  rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hq0.ne', Real.rpow_one]
          exact ⟨hx0, hx1, by linarith, (hlo_iff (x 0) (x 1) hx0 hx1).mpr hmx1,
            (hhi_iff (x 0) (x 1) hx0 hx1).mpr hmx2⟩
      rw [hpre, volume_preimage_equivProd]
      have hf_cont : Continuous f := continuous_const.mul continuous_id
      have hg_cont : Continuous g := (continuous_const.mul continuous_id).min (continuous_lqCurve hq0)
      have hfg : ∀ x ∈ Set.Icc (0 : ℝ) α₁, f x ≤ g x := by
        intro x hx
        refine le_min (mul_le_mul_of_nonneg_right hm₁_le_m₂ hx.1) ?_
        have hx0q : x ^ q ≤ 1 - u₁ := by
          calc x ^ q ≤ α₁ ^ q := Real.rpow_le_rpow hx.1 hx.2 hq0.le
            _ = 1 - u₁ := hα₁_pow
        have hm_pow : (m₁ * x) ^ q ≤ 1 - x ^ q := by
          rw [Real.mul_rpow hm₁_nn hx.1, hm₁_pow, div_mul_eq_mul_div, div_le_iff₀ h1u₁]
          nlinarith
        simp only [f, lqCurve, abs_of_nonneg hx.1]
        calc m₁ * x = ((m₁ * x) ^ q) ^ (1 / q) := by
              rw [← Real.rpow_mul (mul_nonneg hm₁_nn hx.1), mul_one_div_cancel hq0.ne', Real.rpow_one]
          _ ≤ (1 - x ^ q) ^ (1 / q) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hm₁_nn hx.1) q) hm_pow h1q.le
      rw [volume_regionBetween_cc_eq_integral hf_cont.measurable hg_cont.measurable
        hf_cont.continuousOn.integrableOn_Icc hg_cont.continuousOn.integrableOn_Icc
        measurableSet_Icc hfg]
      congr 1
      rw [MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm,
        ← intervalIntegral.integral_of_le hα₁_pos.le,
        intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 α₁)
          (hf_cont.intervalIntegrable 0 α₁)]
      have hint_f : ∫ x in (0 : ℝ)..α₁, f x = m₁ * α₁ ^ 2 / 2 := by
        simp only [f]
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      have hsplit_g := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := α₂) (c := α₁)
        (hg_cont.intervalIntegrable 0 α₂) (hg_cont.intervalIntegrable α₂ α₁)
      have hg_left : ∫ x in (0 : ℝ)..α₂, g x = m₂ * α₂ ^ 2 / 2 := by
        have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) α₂, g x = m₂ * x := by
          intro x hx
          rw [Set.uIcc_of_le hα₂_pos.le] at hx
          refine min_eq_left ?_
          have hxq : x ^ q ≤ 1 - u₂ := by
            calc x ^ q ≤ α₂ ^ q := Real.rpow_le_rpow hx.1 hx.2 hq0.le
              _ = 1 - u₂ := hα₂_pow
          have hm_pow : (m₂ * x) ^ q ≤ 1 - x ^ q := by
            rw [Real.mul_rpow hm₂_nn hx.1, hm₂_pow, div_mul_eq_mul_div, div_le_iff₀ h1u₂]
            nlinarith
          simp only [lqCurve, abs_of_nonneg hx.1]
          calc m₂ * x = ((m₂ * x) ^ q) ^ (1 / q) := by
                rw [← Real.rpow_mul (mul_nonneg hm₂_nn hx.1), mul_one_div_cancel hq0.ne', Real.rpow_one]
            _ ≤ (1 - x ^ q) ^ (1 / q) :=
                Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hm₂_nn hx.1) q) hm_pow h1q.le
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
        ring
      have hg_right : ∫ x in α₂..α₁, g x = ∫ x in α₂..α₁, lqCurve q x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hα₂_le_α₁] at hx
        have hx0 : 0 ≤ x := hα₂_pos.le.trans hx.1
        have hx1 : x ≤ 1 := hx.2.trans hα₁_le1
        have hxq_lo : 1 - u₂ ≤ x ^ q := by
          calc 1 - u₂ = α₂ ^ q := hα₂_pow.symm
            _ ≤ x ^ q := Real.rpow_le_rpow hα₂_pos.le hx.1 hq0.le
        have hxq_hi : x ^ q ≤ 1 := by
          calc x ^ q ≤ 1 ^ q := Real.rpow_le_rpow hx0 hx1 hq0.le
            _ = 1 := Real.one_rpow q
        refine min_eq_right ?_
        have hm_pow : 1 - x ^ q ≤ (m₂ * x) ^ q := by
          rw [Real.mul_rpow hm₂_nn hx0, hm₂_pow, div_mul_eq_mul_div, le_div_iff₀ h1u₂]
          nlinarith
        simp only [lqCurve, abs_of_nonneg hx0]
        calc (1 - x ^ q) ^ (1 / q) ≤ ((m₂ * x) ^ q) ^ (1 / q) :=
              Real.rpow_le_rpow (by linarith) hm_pow h1q.le
          _ = m₂ * x := by
              rw [← Real.rpow_mul (mul_nonneg hm₂_nn hx0), mul_one_div_cancel hq0.ne', Real.rpow_one]
      have hsplit_lq := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := α₂) (b := α₁) (c := 1)
        ((continuous_lqCurve hq0).intervalIntegrable α₂ α₁)
        ((continuous_lqCurve hq0).intervalIntegrable α₁ 1)
      rw [← hsplit_g, hg_left, hg_right, hint_f, hm₁_mul_α₁, hm₂_mul_α₂]
      unfold sectorAreaFn
      change u₂ ^ (1 / q) * (1 - u₂) ^ (1 / q) / 2 + (∫ x in α₂..α₁, lqCurve q x) -
          u₁ ^ (1 / q) * (1 - u₁) ^ (1 / q) / 2 =
        (1 / 2 * u₂ ^ (1 / q) * (1 - u₂) ^ (1 / q) + ∫ x in α₂..1, lqCurve q x) -
        (1 / 2 * u₁ ^ (1 / q) * (1 - u₁) ^ (1 / q) + ∫ x in α₁..1, lqCurve q x)
      linarith [hsplit_lq]

private noncomputable def phiFn (q u : ℝ) : ℝ := 2 * sectorAreaFn q u

private noncomputable def psiFn (q u : ℝ) : ℝ := phiFn q u - (rsConstant q - 2) / 2

private lemma phiFn_zero {q : ℝ} (hq0 : 0 < q) : phiFn q 0 = 0 := by
  simp [phiFn, sectorAreaFn_zero hq0]

private lemma phiFn_one {q : ℝ} (hq : 1 < q) : phiFn q 1 = rsConstant q - 2 := by
  simp only [phiFn, sectorAreaFn_one hq]; ring

private lemma psiFn_zero {q : ℝ} (hq0 : 0 < q) : psiFn q 0 = -(rsConstant q - 2) / 2 := by
  simp only [psiFn, phiFn_zero hq0]; ring

private lemma psiFn_one {q : ℝ} (hq : 1 < q) : psiFn q 1 = (rsConstant q - 2) / 2 := by
  simp only [psiFn, phiFn_one hq]; ring

private lemma continuous_psiFn {q : ℝ} (hq0 : 0 < q) : Continuous (psiFn q) :=
  (continuous_const.mul (continuous_sectorAreaFn hq0)).sub continuous_const

private lemma hasDerivAt_psiFn {q u : ℝ} (hq : 1 < q) (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (psiFn q) ((1 / q) * u ^ (1 / q - 1) * (1 - u) ^ (1 / q - 1)) u := by
  unfold psiFn phiFn
  have h := ((hasDerivAt_sectorAreaFn hq hu0 hu1).const_mul 2).sub_const ((rsConstant q - 2) / 2)
  convert h using 1; ring

private noncomputable def F_aux (p q t : ℝ) : ℝ :=
  (1 + t ^ p) ^ (2 / p - 1) * (1 + t ^ (p - 1)) + (t - 1) * psiFn q (t ^ p / (1 + t ^ p))

private noncomputable def F_aux' (p q t : ℝ) : ℝ :=
  psiFn q (t ^ p / (1 + t ^ p)) + (t ^ (p - 1) + t ^ (2 * p - 2)) * (1 + t ^ p) ^ (2 / p - 2)

private lemma hasDerivAt_psi_ratio {p q t : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => psiFn q (s ^ p / (1 + s ^ p)))
      ((p - 1) * t ^ (p - 2) * (1 + t ^ p) ^ (2 / p - 2)) t := by
  have hpq := holderConj_of_one_lt hp hq
  have hp0 : 0 < p := hpq.pos
  have hq1 : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := hpq.symm.pos
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hden : 0 < 1 + t ^ p := by linarith
  have hu0 : 0 < t ^ p / (1 + t ^ p) := div_pos htp hden
  have hu1 : t ^ p / (1 + t ^ p) < 1 := (div_lt_one hden).mpr (by linarith)
  have h1u : 1 - t ^ p / (1 + t ^ p) = 1 / (1 + t ^ p) := by
    field_simp [hden.ne']; ring
  have hr_deriv : HasDerivAt (fun s : ℝ => s ^ p / (1 + s ^ p))
      (p * t ^ (p - 1) / (1 + t ^ p) ^ 2) t := by
    have hsp : HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.ne')
    have h1sp : HasDerivAt (fun s : ℝ => 1 + s ^ p) (p * t ^ (p - 1)) t :=
      hsp.const_add (1 : ℝ)
    have hdiv := hsp.div h1sp hden.ne'
    convert hdiv using 1; ring
  have hcomp : HasDerivAt (fun s : ℝ => psiFn q (s ^ p / (1 + s ^ p)))
      (1 / q * (t ^ p / (1 + t ^ p)) ^ (1 / q - 1) * (1 - t ^ p / (1 + t ^ p)) ^ (1 / q - 1) *
        (p * t ^ (p - 1) / (1 + t ^ p) ^ 2)) t := by
    simpa [Function.comp_def] using (hasDerivAt_psiFn hq1 hu0 hu1).comp t hr_deriv
  refine hcomp.congr_deriv ?_
  rw [h1u]
  have h1q : 1 / q = 1 - 1 / p := by linarith
  have h1q1 : 1 / q - 1 = -(1 / p) := by linarith
  rw [h1q1]
  have hdiv1 : (t ^ p / (1 + t ^ p)) ^ (-(1 / p)) = t ^ (-1 : ℝ) * (1 + t ^ p) ^ (1 / p) := by
    rw [Real.div_rpow htp.le hden.le, ← Real.rpow_mul ht.le,
      mul_neg, mul_one_div_cancel hp0.ne', Real.rpow_neg hden.le, div_inv_eq_mul]
  have hdiv2 : (1 / (1 + t ^ p)) ^ (-(1 / p)) = (1 + t ^ p) ^ (1 / p) := by
    rw [one_div, Real.inv_rpow hden.le, Real.rpow_neg hden.le, inv_inv]
  rw [hdiv1, hdiv2]
  have htm : t ^ (-1 : ℝ) * t ^ (p - 1) = t ^ (p - 2) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hden_pow : (1 + t ^ p) ^ (1 / p) * (1 + t ^ p) ^ (1 / p) / (1 + t ^ p) ^ 2 =
      (1 + t ^ p) ^ (2 / p - 2) := by
    rw [← Real.rpow_add hden, ← Real.rpow_natCast (1 + t ^ p) 2, ← Real.rpow_sub hden]
    congr 1; norm_num; ring
  have hpq_coeff : (1 / q) * p = p - 1 := by
    have : 1 / q = (p - 1) / p := by
      rw [h1q]; field_simp [hp0.ne']
    rw [this]; field_simp [hp0.ne']
  symm
  calc (p - 1) * t ^ (p - 2) * (1 + t ^ p) ^ (2 / p - 2)
      = ((1 / q) * p) * (t ^ (-1 : ℝ) * t ^ (p - 1)) *
          ((1 + t ^ p) ^ (1 / p) * (1 + t ^ p) ^ (1 / p) / (1 + t ^ p) ^ 2) := by
            rw [hpq_coeff, htm, hden_pow]
    _ = 1 / q * (t ^ (-1 : ℝ) * (1 + t ^ p) ^ (1 / p)) * (1 + t ^ p) ^ (1 / p) *
          (p * t ^ (p - 1) / (1 + t ^ p) ^ 2) := by ring

private lemma hasDerivAt_F_aux {p q t : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1) (ht : 0 < t) :
    HasDerivAt (F_aux p q) (F_aux' p q t) t := by
  have hp0 : 0 < p := by linarith
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hden : 0 < 1 + t ^ p := by linarith
  have hsp : HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.ne')
  have h1sp : HasDerivAt (fun s : ℝ => 1 + s ^ p) (p * t ^ (p - 1)) t :=
    hsp.const_add (1 : ℝ)
  have hA : HasDerivAt (fun s : ℝ => (1 + s ^ p) ^ (2 / p - 1))
      ((2 - p) * t ^ (p - 1) * (1 + t ^ p) ^ (2 / p - 2)) t := by
    have hr := h1sp.rpow_const (p := 2 / p - 1) (Or.inl hden.ne')
    refine hr.congr_deriv ?_
    have hexp : (2 / p - 1) - 1 = 2 / p - 2 := by ring
    rw [hexp]
    have hcoeff : (2 / p - 1) * p = 2 - p := by field_simp [hp0.ne']
    calc p * t ^ (p - 1) * (2 / p - 1) * (1 + t ^ p) ^ (2 / p - 2)
        = ((2 / p - 1) * p) * t ^ (p - 1) * (1 + t ^ p) ^ (2 / p - 2) := by ring
      _ = (2 - p) * t ^ (p - 1) * (1 + t ^ p) ^ (2 / p - 2) := by rw [hcoeff]
  have hB : HasDerivAt (fun s : ℝ => 1 + s ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t := by
    have hr : HasDerivAt (fun s : ℝ => s ^ (p - 1)) ((p - 1) * t ^ ((p - 1) - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl ht.ne')
    refine (hr.const_add (1 : ℝ)).congr_deriv ?_
    ring_nf
  have hAB := hA.mul hB
  have hpsi := hasDerivAt_psi_ratio hp hq ht
  have ht1 : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const (1 : ℝ)
  have hCD := ht1.mul hpsi
  have htot : HasDerivAt (F_aux p q)
      (((2 - p) * t ^ (p - 1) * (1 + t ^ p) ^ (2 / p - 2) * (1 + t ^ (p - 1)) +
        (1 + t ^ p) ^ (2 / p - 1) * ((p - 1) * t ^ (p - 2))) +
        (1 * psiFn q (t ^ p / (1 + t ^ p)) +
          (t - 1) * ((p - 1) * t ^ (p - 2) * (1 + t ^ p) ^ (2 / p - 2)))) t :=
    hAB.add hCD
  refine htot.congr_deriv ?_
  unfold F_aux'
  have hden_split : (1 + t ^ p) ^ (2 / p - 1) = (1 + t ^ p) * (1 + t ^ p) ^ (2 / p - 2) := by
    conv_lhs => rw [show (2 / p - 1 : ℝ) = 1 + (2 / p - 2) by ring]
    rw [Real.rpow_add hden, Real.rpow_one]
  have ht_mul1 : t ^ (p - 1) * t ^ (p - 1) = t ^ (2 * p - 2) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have ht_mul2 : t ^ (p - 2) * t ^ p = t ^ (2 * p - 2) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have ht_mul3 : t * t ^ (p - 2) = t ^ (p - 1) := by
    calc t * t ^ (p - 2) = t ^ (1 : ℝ) * t ^ (p - 2) := by rw [Real.rpow_one]
      _ = t ^ (1 + (p - 2)) := (Real.rpow_add ht 1 (p - 2)).symm
      _ = t ^ (p - 1) := by congr 1; ring
  rw [hden_split]
  have hcomb :
      (2 - p) * t ^ (p - 1) * (1 + t ^ p) ^ (2 / p - 2) * (1 + t ^ (p - 1)) +
      (1 + t ^ p) * (1 + t ^ p) ^ (2 / p - 2) * ((p - 1) * t ^ (p - 2)) +
      (t - 1) * ((p - 1) * t ^ (p - 2) * (1 + t ^ p) ^ (2 / p - 2)) =
      (t ^ (p - 1) + t ^ (2 * p - 2)) * (1 + t ^ p) ^ (2 / p - 2) := by
    calc (2 - p) * t ^ (p - 1) * (1 + t ^ p) ^ (2 / p - 2) * (1 + t ^ (p - 1)) +
          (1 + t ^ p) * (1 + t ^ p) ^ (2 / p - 2) * ((p - 1) * t ^ (p - 2)) +
          (t - 1) * ((p - 1) * t ^ (p - 2) * (1 + t ^ p) ^ (2 / p - 2))
        = ((2 - p) * t ^ (p - 1) + (2 - p) * (t ^ (p - 1) * t ^ (p - 1)) +
            (p - 1) * t ^ (p - 2) + (p - 1) * (t ^ (p - 2) * t ^ p) +
            (p - 1) * (t * t ^ (p - 2)) - (p - 1) * t ^ (p - 2)) *
            (1 + t ^ p) ^ (2 / p - 2) := by ring
      _ = ((2 - p) * t ^ (p - 1) + (2 - p) * t ^ (2 * p - 2) +
            (p - 1) * t ^ (p - 2) + (p - 1) * t ^ (2 * p - 2) +
            (p - 1) * t ^ (p - 1) - (p - 1) * t ^ (p - 2)) *
            (1 + t ^ p) ^ (2 / p - 2) := by rw [ht_mul1, ht_mul2, ht_mul3]
      _ = (t ^ (p - 1) + t ^ (2 * p - 2)) * (1 + t ^ p) ^ (2 / p - 2) := by ring
  linarith

private lemma hasDerivAt_F_aux' {p q t : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1) (ht : 0 < t) :
    HasDerivAt (F_aux' p q)
      (2 * (p - 1) * t ^ (p - 2) * (1 + t ^ (p - 1)) * (1 + t ^ p) ^ (2 / p - 3)) t := by
  have hp0 : 0 < p := by linarith
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hden : 0 < 1 + t ^ p := by linarith
  have hpsi := hasDerivAt_psi_ratio hp hq ht
  have h1 : HasDerivAt (fun s : ℝ => s ^ (p - 1) + s ^ (2 * p - 2))
      ((p - 1) * t ^ (p - 2) + (2 * p - 2) * t ^ (2 * p - 3)) t := by
    have ha : HasDerivAt (fun s : ℝ => s ^ (p - 1)) ((p - 1) * t ^ ((p - 1) - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl ht.ne')
    have hb : HasDerivAt (fun s : ℝ => s ^ (2 * p - 2)) ((2 * p - 2) * t ^ ((2 * p - 2) - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := 2 * p - 2) (Or.inl ht.ne')
    convert ha.add hb using 1; ring_nf
  have hsp : HasDerivAt (fun s : ℝ => 1 + s ^ p) (p * t ^ (p - 1)) t := by
    have hr : HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.ne')
    exact hr.const_add (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => (1 + s ^ p) ^ (2 / p - 2))
      ((-2 * (p - 1)) * t ^ (p - 1) * (1 + t ^ p) ^ (2 / p - 3)) t := by
    have hr := hsp.rpow_const (p := 2 / p - 2) (Or.inl hden.ne')
    refine hr.congr_deriv ?_
    have hexp : (2 / p - 2) - 1 = 2 / p - 3 := by ring
    rw [hexp]
    have hcoeff : (2 / p - 2) * p = -2 * (p - 1) := by field_simp [hp0.ne']; ring
    calc p * t ^ (p - 1) * (2 / p - 2) * (1 + t ^ p) ^ (2 / p - 3)
        = ((2 / p - 2) * p) * t ^ (p - 1) * (1 + t ^ p) ^ (2 / p - 3) := by ring
      _ = (-2 * (p - 1)) * t ^ (p - 1) * (1 + t ^ p) ^ (2 / p - 3) := by rw [hcoeff]
  have htot : HasDerivAt (F_aux' p q)
      ((p - 1) * t ^ (p - 2) * (1 + t ^ p) ^ (2 / p - 2) +
        (((p - 1) * t ^ (p - 2) + (2 * p - 2) * t ^ (2 * p - 3)) * (1 + t ^ p) ^ (2 / p - 2) +
          (t ^ (p - 1) + t ^ (2 * p - 2)) *
            ((-2 * (p - 1)) * t ^ (p - 1) * (1 + t ^ p) ^ (2 / p - 3)))) t :=
    hpsi.add (h1.mul h2)
  refine htot.congr_deriv ?_
  have hden_split : (1 + t ^ p) ^ (2 / p - 2) = (1 + t ^ p) * (1 + t ^ p) ^ (2 / p - 3) := by
    conv_lhs => rw [show (2 / p - 2 : ℝ) = 1 + (2 / p - 3) by ring]
    rw [Real.rpow_add hden, Real.rpow_one]
  have hm1 : t ^ (p - 2) * t ^ p = t ^ (2 * p - 2) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hm2 : t ^ (2 * p - 3) * t ^ p = t ^ (3 * p - 3) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hm3 : t ^ (p - 1) * t ^ (p - 1) = t ^ (2 * p - 2) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hm4 : t ^ (2 * p - 2) * t ^ (p - 1) = t ^ (3 * p - 3) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hm5 : t ^ (p - 2) * t ^ (p - 1) = t ^ (2 * p - 3) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [hden_split]
  symm
  calc 2 * (p - 1) * t ^ (p - 2) * (1 + t ^ (p - 1)) * (1 + t ^ p) ^ (2 / p - 3)
      = (2 * (p - 1) * t ^ (p - 2) + 2 * (p - 1) * (t ^ (p - 2) * t ^ (p - 1))) *
          (1 + t ^ p) ^ (2 / p - 3) := by ring
    _ = (2 * (p - 1) * t ^ (p - 2) + 2 * (p - 1) * t ^ (2 * p - 3)) *
          (1 + t ^ p) ^ (2 / p - 3) := by rw [hm5]
    _ = ((p - 1) * t ^ (p - 2) + (p - 1) * t ^ (2 * p - 2) +
          (p - 1) * t ^ (p - 2) + (2 * p - 2) * t ^ (2 * p - 3) +
          (p - 1) * t ^ (2 * p - 2) + (2 * p - 2) * t ^ (3 * p - 3) -
          2 * (p - 1) * t ^ (2 * p - 2) - 2 * (p - 1) * t ^ (3 * p - 3)) *
          (1 + t ^ p) ^ (2 / p - 3) := by ring
    _ = ((p - 1) * t ^ (p - 2) + (p - 1) * (t ^ (p - 2) * t ^ p) +
          (p - 1) * t ^ (p - 2) + (2 * p - 2) * t ^ (2 * p - 3) +
          (p - 1) * (t ^ (p - 2) * t ^ p) + (2 * p - 2) * (t ^ (2 * p - 3) * t ^ p) -
          2 * (p - 1) * (t ^ (p - 1) * t ^ (p - 1)) -
          2 * (p - 1) * (t ^ (2 * p - 2) * t ^ (p - 1))) *
          (1 + t ^ p) ^ (2 / p - 3) := by rw [hm1, hm2, hm3, hm4]
    _ = (p - 1) * t ^ (p - 2) * ((1 + t ^ p) * (1 + t ^ p) ^ (2 / p - 3)) +
          (((p - 1) * t ^ (p - 2) + (2 * p - 2) * t ^ (2 * p - 3)) *
            ((1 + t ^ p) * (1 + t ^ p) ^ (2 / p - 3)) +
          (t ^ (p - 1) + t ^ (2 * p - 2)) *
            (-2 * (p - 1) * t ^ (p - 1) * (1 + t ^ p) ^ (2 / p - 3))) := by ring

private lemma tendsto_F_aux'_atTop {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    Filter.Tendsto (F_aux' p q) Filter.atTop (nhds (rsConstant q / 2)) := by
  have hpq := holderConj_of_one_lt hp hq
  have hp0 : 0 < p := hpq.pos
  have hq1 : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := hpq.symm.pos
  have htp_neg : Filter.Tendsto (fun t : ℝ => t ^ (-p)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hp0
  have ht1p_neg : Filter.Tendsto (fun t : ℝ => t ^ (1 - p)) Filter.atTop (nhds 0) := by
    have : (fun t : ℝ => t ^ (1 - p)) = (fun t : ℝ => t ^ (-(p - 1))) := by
      ext t; congr 1; ring
    rw [this]
    exact tendsto_rpow_neg_atTop (by linarith)
  have hratio : Filter.Tendsto (fun t : ℝ => t ^ p / (1 + t ^ p)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun t : ℝ => 1 / (t ^ (-p) + 1)) Filter.atTop (nhds (1 / (0 + 1))) :=
      tendsto_const_nhds.div (htp_neg.add tendsto_const_nhds) (by norm_num)
    simp only [zero_add, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
    rw [Real.rpow_neg ht.le]
    field_simp [htp.ne']
  have hpart1 : Filter.Tendsto (fun t : ℝ => psiFn q (t ^ p / (1 + t ^ p))) Filter.atTop
      (nhds ((rsConstant q - 2) / 2)) := by
    rw [← psiFn_one hq1]
    exact ((continuous_psiFn hq0).continuousAt.tendsto).comp hratio
  have hpart2 : Filter.Tendsto
      (fun t : ℝ => (t ^ (p - 1) + t ^ (2 * p - 2)) * (1 + t ^ p) ^ (2 / p - 2))
      Filter.atTop (nhds 1) := by
    have hlim : Filter.Tendsto
        (fun t : ℝ => (t ^ (1 - p) + 1) * (t ^ (-p) + 1) ^ (2 / p - 2))
        Filter.atTop (nhds ((0 + 1) * (0 + 1) ^ (2 / p - 2))) := by
      refine (ht1p_neg.add tendsto_const_nhds).mul ?_
      exact (htp_neg.add tendsto_const_nhds).rpow_const (Or.inl (by norm_num))
    simp only [zero_add, Real.one_rpow, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
    have hden : 1 + t ^ p = t ^ p * (t ^ (-p) + 1) := by
      rw [mul_add, mul_one, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    have hnum : t ^ (p - 1) + t ^ (2 * p - 2) = t ^ (2 * p - 2) * (t ^ (1 - p) + 1) := by
      rw [mul_add, mul_one, ← Real.rpow_add ht]
      congr 2; ring
    rw [hden, hnum, Real.mul_rpow htp.le (by positivity), ← Real.rpow_mul ht.le]
    have hexp : p * (2 / p - 2) = 2 - 2 * p := by field_simp [hp0.ne']
    rw [hexp]
    have hcancel : t ^ (2 * p - 2) * t ^ (2 - 2 * p) = 1 := by
      rw [← Real.rpow_add ht, show (2 * p - 2) + (2 - 2 * p) = 0 by ring, Real.rpow_zero]
    calc (t ^ (1 - p) + 1) * (t ^ (-p) + 1) ^ (2 / p - 2)
        = (t ^ (2 * p - 2) * t ^ (2 - 2 * p)) * ((t ^ (1 - p) + 1) * (t ^ (-p) + 1) ^ (2 / p - 2)) := by
            rw [hcancel, one_mul]
      _ = t ^ (2 * p - 2) * (t ^ (1 - p) + 1) * (t ^ (2 - 2 * p) * (t ^ (-p) + 1) ^ (2 / p - 2)) := by ring
  rw [show rsConstant q / 2 = (rsConstant q - 2) / 2 + 1 by ring]
  exact hpart1.add hpart2

private lemma F_aux_le {p q t : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1) (ht : 0 ≤ t) :
    F_aux p q t ≤ (rsConstant q / 2) * (1 + t) := by
  have hpq := holderConj_of_one_lt hp hq
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hmono' : MonotoneOn (F_aux' p q) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun s hs => (hasDerivAt_F_aux' hp hq hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hasDerivAt_F_aux' hp hq (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 < s := interior_subset hs
      rw [(hasDerivAt_F_aux' hp hq hs0).deriv]
      have h1 : 0 < 2 * (p - 1) := by linarith
      have h2 : 0 < s ^ (p - 2) := Real.rpow_pos_of_pos hs0 _
      have h3 : 0 < 1 + s ^ (p - 1) := by linarith [Real.rpow_pos_of_pos hs0 (p - 1)]
      have h4 : 0 < (1 + s ^ p) ^ (2 / p - 3) :=
        Real.rpow_pos_of_pos (by linarith [Real.rpow_pos_of_pos hs0 p]) _
      positivity
  have hderiv_le : ∀ s : ℝ, 0 < s → F_aux' p q s ≤ rsConstant q / 2 := by
    intro s hs
    refine ge_of_tendsto (tendsto_F_aux'_atTop hp hq) ?_
    filter_upwards [Filter.eventually_ge_atTop s] with y hy
    exact hmono' hs (hs.trans_le hy) hy
  let G : ℝ → ℝ := fun s => F_aux p q s - (rsConstant q / 2) * (1 + s)
  have hG_cont : ContinuousOn G (Set.Ici 0) := by
    have hsp : ContinuousOn (fun s : ℝ => s ^ p) (Set.Ici 0) :=
      continuousOn_id.rpow_const fun _ _ => Or.inr hp0.le
    have hsp1 : ContinuousOn (fun s : ℝ => s ^ (p - 1)) (Set.Ici 0) :=
      continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)
    have hden_ne : ∀ s ∈ Set.Ici (0 : ℝ), 1 + s ^ p ≠ 0 := fun s hs => by
      linarith [Real.rpow_nonneg hs p]
    have hF_cont : ContinuousOn (F_aux p q) (Set.Ici 0) := by
      unfold F_aux
      refine (((continuousOn_const.add hsp).rpow_const fun s hs => Or.inl (hden_ne s hs)).mul
        (continuousOn_const.add hsp1)).add ?_
      refine (continuousOn_id.sub continuousOn_const).mul ?_
      exact (continuous_psiFn hq0).continuousOn.comp (hsp.div (continuousOn_const.add hsp) hden_ne)
        (fun _ _ => Set.mem_univ _)
    exact hF_cont.sub (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
  have hG_anti : AntitoneOn G (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hG_cont ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      have h1 := hasDerivAt_F_aux hp hq hs
      have h2 : HasDerivAt (fun x : ℝ => (rsConstant q / 2) * (1 + x)) (rsConstant q / 2) s := by
        simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).const_mul (rsConstant q / 2)
      have hG' : HasDerivAt G (F_aux' p q s - rsConstant q / 2) s := h1.sub h2
      exact hG'.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have h1 := hasDerivAt_F_aux hp hq hs
      have h2 : HasDerivAt (fun x : ℝ => (rsConstant q / 2) * (1 + x)) (rsConstant q / 2) s := by
        simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).const_mul (rsConstant q / 2)
      have hG' : HasDerivAt G (F_aux' p q s - rsConstant q / 2) s := h1.sub h2
      rw [hG'.deriv]
      linarith [hderiv_le s hs]
  have hG0 : G 0 = 0 := by
    simp only [G, F_aux, Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith : p - 1 ≠ 0),
      add_zero, Real.one_rpow, mul_one, zero_sub, zero_div, psiFn_zero hq0]
    ring
  have hle : G t ≤ G 0 := hG_anti Set.self_mem_Ici ht ht
  rw [hG0] at hle
  simp only [G] at hle
  linarith

private lemma homog_key_ineq {p q x y : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    (x ^ p + y ^ p) ^ (2 / p - 1) * (x ^ (p - 1) + y ^ (p - 1)) +
      (y - x) * psiFn q (y ^ p / (x ^ p + y ^ p)) ≤ (rsConstant q / 2) * (x + y) := by
  have hpq := holderConj_of_one_lt hp hq
  have hp0 : 0 < p := hpq.pos
  have hq1 : 1 < q := hpq.symm.lt
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hy_pos : 0 < y := by linarith
    have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy_pos p
    rw [Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_add, zero_add,
      sub_zero, div_self hyp.ne', psiFn_one hq1, ← Real.rpow_mul hy_pos.le]
    have hexp : p * (2 / p - 1) = 2 - p := by field_simp [hp0.ne']
    rw [hexp, ← Real.rpow_add hy_pos, show (2 - p) + (p - 1) = 1 by ring, Real.rpow_one]
    linarith
  · set t := y / x
    have ht : 0 ≤ t := div_nonneg hy hx_pos.le
    have hF := F_aux_le hp hq ht
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx_pos p
    have hy_eq : y = x * t := (mul_div_cancel₀ y hx_pos.ne').symm
    have hsum_p : x ^ p + y ^ p = x ^ p * (1 + t ^ p) := by
      rw [hy_eq, Real.mul_rpow hx_pos.le ht]; ring
    have hsum_p1 : x ^ (p - 1) + y ^ (p - 1) = x ^ (p - 1) * (1 + t ^ (p - 1)) := by
      rw [hy_eq, Real.mul_rpow hx_pos.le ht]; ring
    have hrat : y ^ p / (x ^ p + y ^ p) = t ^ p / (1 + t ^ p) := by
      rw [hy_eq, Real.mul_rpow hx_pos.le ht, ← mul_one_add (x ^ p),
        mul_div_mul_left _ _ hxp.ne']
    have hpow_fac : (x ^ p + y ^ p) ^ (2 / p - 1) * (x ^ (p - 1) + y ^ (p - 1)) =
        x * ((1 + t ^ p) ^ (2 / p - 1) * (1 + t ^ (p - 1))) := by
      rw [hsum_p, hsum_p1, Real.mul_rpow hxp.le (by positivity), ← Real.rpow_mul hx_pos.le]
      have hexp : p * (2 / p - 1) = 2 - p := by field_simp [hp0.ne']
      rw [hexp]
      have hx1 : x ^ (2 - p) * x ^ (p - 1) = x := by
        rw [← Real.rpow_add hx_pos, show (2 - p) + (p - 1) = 1 by ring, Real.rpow_one]
      calc x ^ (2 - p) * (1 + t ^ p) ^ (2 / p - 1) * (x ^ (p - 1) * (1 + t ^ (p - 1)))
          = (x ^ (2 - p) * x ^ (p - 1)) * ((1 + t ^ p) ^ (2 / p - 1) * (1 + t ^ (p - 1))) := by ring
        _ = x * ((1 + t ^ p) ^ (2 / p - 1) * (1 + t ^ (p - 1))) := by rw [hx1]
    have hsub : y - x = x * (t - 1) := by rw [hy_eq]; ring
    have hadd : x + y = x * (1 + t) := by rw [hy_eq]; ring
    rw [hpow_fac, hrat, hsub, hadd]
    have hscaled := mul_le_mul_of_nonneg_left hF hx_pos.le
    unfold F_aux at hscaled
    linarith

/-! ### Section 5: The Planar Zonotope $L_p$-Sum Bound -/

private def zonotope {m : ℕ} (w : Fin m → ℝ²) : Set ℝ² :=
  {x | ∃ c : Fin m → ℝ, (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ i, c i • w i}

private lemma zero_mem_zonotope {m : ℕ} (w : Fin m → ℝ²) : (0 : ℝ²) ∈ zonotope w :=
  ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simp⟩

private lemma convex_zonotope {m : ℕ} (w : Fin m → ℝ²) : Convex ℝ (zonotope w) := by
  rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ a b ha hb hab
  refine ⟨fun i => a * c₁ i + b * c₂ i, fun i => ?_, ?_⟩
  · exact ⟨by nlinarith [(hc₁ i).1, (hc₂ i).1], by nlinarith [(hc₁ i).2, (hc₂ i).2]⟩
  · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

private lemma isBounded_zonotope {m : ℕ} (w : Fin m → ℝ²) : Bornology.IsBounded (zonotope w) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ²)]
  refine ⟨∑ i, ‖w i‖, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖∑ i, c i • w i‖ ≤ ∑ i, ‖c i • w i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖w i‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc i).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc i).2

private lemma supportFunction_zonotope {m : ℕ} (w : Fin m → ℝ²) (u : ℝ²) :
    supportFunction (zonotope w) u = ∑ i, max (inner ℝ (w i) u) 0 := by
  apply le_antisymm
  · refine supportFunction_le ⟨0, zero_mem_zonotope w⟩ u ?_
    rintro _ ⟨c, hc, rfl⟩
    rw [sum_inner]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_left]
    rcases le_total (inner ℝ (w i) u) 0 with h | h
    · rw [max_eq_right h]; nlinarith [(hc i).1]
    · rw [max_eq_left h]; nlinarith [(hc i).2]
  · let c : Fin m → ℝ := fun i => if 0 ≤ inner ℝ (w i) u then 1 else 0
    have hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
      simp only [c]; split_ifs <;> norm_num
    have hmem : ∑ i, c i • w i ∈ zonotope w := ⟨c, hc, rfl⟩
    have hle := le_supportFunction (isBounded_zonotope w) hmem u
    rw [sum_inner] at hle
    have heq : ∑ i, inner ℝ (c i • w i) u = ∑ i, max (inner ℝ (w i) u) 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left]
      simp only [c]
      split_ifs with h
      · rw [one_mul, max_eq_left h]
      · rw [zero_mul, max_eq_right (le_of_not_ge h)]
    linarith

private lemma supportFunction_neg_zonotope {m : ℕ} (w : Fin m → ℝ²) (u : ℝ²) :
    supportFunction (-zonotope w) u = ∑ i, max (-inner ℝ (w i) u) 0 := by
  rw [supportFunction_neg, supportFunction_zonotope]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_neg_right]

private def zonotopeArea {m : ℕ} (w : Fin m → ℝ²) : ℝ :=
  ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j), det2 (w i) (w j)

private lemma discrete_ivt {n : ℕ} (f : ℕ → ℝ) (h0 : 0 ≤ f 0) (hn : f n < 0) :
    ∃ j < n, 0 ≤ f j ∧ f (j + 1) < 0 := by
  induction n with
  | zero => linarith
  | succ k ih =>
    by_cases hk : f k < 0
    · rcases ih hk with ⟨j, hj, h1, h2⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    · push Not at hk
      exact ⟨k, Nat.lt_succ_self k, hk, hn⟩

private lemma sum_split_one {M : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin M → α)
    {k : ℕ} (hk : k < M) :
    ∑ i : Fin M, f i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), f i) +
      f ⟨k, hk⟩ +
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => k < i.val), f i) := by
  have hu : (Finset.univ : Finset (Fin M)) =
      Finset.univ.filter (fun i : Fin M => i.val < k) ∪
      ({⟨k, hk⟩} ∪ Finset.univ.filter (fun i : Fin M => k < i.val)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      Fin.ext_iff, true_and, true_iff]
    omega
  have hd1 : Disjoint (Finset.univ.filter (fun i : Fin M => i.val < k))
      ({⟨k, hk⟩} ∪ Finset.univ.filter (fun i : Fin M => k < i.val)) := by
    rw [Finset.disjoint_union_right]
    refine ⟨Finset.disjoint_singleton_right.mpr (by simp), ?_⟩
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hd2 : Disjoint ({⟨k, hk⟩} : Finset (Fin M))
      (Finset.univ.filter (fun i : Fin M => k < i.val)) :=
    Finset.disjoint_singleton_left.mpr (by simp)
  conv_lhs => rw [hu]
  rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]

private lemma sum_split_two {N : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin N → α)
    {k : ℕ} (hk : k + 1 < N) :
    ∑ i : Fin N, f i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), f i) +
      (f ⟨k, by omega⟩ + f ⟨k + 1, hk⟩) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin N => k + 1 < i.val), f i) := by
  let k0 : Fin N := ⟨k, by omega⟩
  let k1 : Fin N := ⟨k + 1, hk⟩
  have hne : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; simp [k0, k1] at this
  have hu : (Finset.univ : Finset (Fin N)) =
      Finset.univ.filter (fun i : Fin N => i.val < k) ∪
      ({k0, k1} ∪ Finset.univ.filter (fun i : Fin N => k + 1 < i.val)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, k0, k1, true_and, true_iff]
    omega
  have hd1 : Disjoint (Finset.univ.filter (fun i : Fin N => i.val < k))
      ({k0, k1} ∪ Finset.univ.filter (fun i : Fin N => k + 1 < i.val)) := by
    rw [Finset.disjoint_union_right]
    refine ⟨?_, by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega⟩
    rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    exact ⟨by simp [k0], by simp [k1]⟩
  have hd2 : Disjoint ({k0, k1} : Finset (Fin N))
      (Finset.univ.filter (fun i : Fin N => k + 1 < i.val)) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨by simp [k0], by simp [k1]⟩
  conv_lhs => rw [hu]
  rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_pair hne]
  simp only [add_assoc, k0, k1]

private lemma sum_coord0 {m : ℕ} (w : Fin m → ℝ²) : (∑ i : Fin m, w i) 0 = ∑ i : Fin m, (w i) 0 := by
  have h := sum_inner (𝕜 := ℝ) Finset.univ w e0
  simp only [inner_eq_coords, e0, mk2_zero, mk2_one, mul_one, mul_zero, add_zero] at h
  exact h

/-! #### Zonotope helper definitions for strict angular ordering -/

private def zonP {m : ℕ} (w : Fin m → ℝ²) : ℝ² := ∑ i : Fin m, w i

private def zonA {m : ℕ} (w : Fin m → ℝ²) (k : ℕ) : ℝ² :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), w i

private def zonB {m : ℕ} (w : Fin m → ℝ²) (k : ℕ) : ℝ² :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.val), w i

private def zonDm {m : ℕ} (w : Fin m → ℝ²) (k : Fin m) : ℝ := det2 (zonA w k.val) (w k)
private def zonDp {m : ℕ} (w : Fin m → ℝ²) (k : Fin m) : ℝ := det2 (w k) (zonB w (k.val + 1))
private def zonC {m : ℕ} (w : Fin m → ℝ²) (k : ℕ) : ℝ := det2 (zonA w k) (zonB w k)

private noncomputable def zonHp {m : ℕ} (p : ℝ) (w : Fin m → ℝ²) (k : Fin m) : ℝ :=
  zonDp w k ^ p + zonDm w k ^ p

private noncomputable def zonH {m : ℕ} (p : ℝ) (w : Fin m → ℝ²) (k : Fin m) : ℝ :=
  zonHp p w k ^ (1 / p)

private noncomputable def zonAk {m : ℕ} (p : ℝ) (w : Fin m → ℝ²) (k : Fin m) : ℝ :=
  (zonDp w k / zonH p w k) ^ (p - 1)

private noncomputable def zonBk {m : ℕ} (p : ℝ) (w : Fin m → ℝ²) (k : Fin m) : ℝ :=
  (zonDm w k / zonH p w k) ^ (p - 1)

private noncomputable def zonUk {m : ℕ} (p : ℝ) (w : Fin m → ℝ²) (k : Fin m) : ℝ :=
  zonDm w k ^ p / zonHp p w k

private noncomputable def zonQp {m : ℕ} (p : ℝ) (w : Fin m → ℝ²) (k : Fin m) : ℝ² :=
  zonAk p w k • zonB w k.val - zonBk p w k • zonA w k.val

private noncomputable def zonQm {m : ℕ} (p : ℝ) (w : Fin m → ℝ²) (k : Fin m) : ℝ² :=
  zonAk p w k • zonB w (k.val + 1) - zonBk p w k • zonA w (k.val + 1)

private lemma zonA_zero {m : ℕ} (w : Fin m → ℝ²) : zonA w 0 = 0 := by simp [zonA]

private lemma zonB_end {m : ℕ} (w : Fin m → ℝ²) : zonB w m = 0 := by
  simp only [zonB]
  have h : Finset.univ.filter (fun i : Fin m => m ≤ i.val) = ∅ := by
    ext i; simp [Nat.not_le.mpr i.isLt]
  rw [h, Finset.sum_empty]

private lemma zonB_zero {m : ℕ} (w : Fin m → ℝ²) : zonB w 0 = zonP w := by
  simp only [zonB, zonP]; congr 1; ext i; simp

private lemma zonA_end {m : ℕ} (w : Fin m → ℝ²) : zonA w m = zonP w := by
  simp only [zonA, zonP]; congr 1; ext i; simp

private lemma zonA_step {m : ℕ} (w : Fin m → ℝ²) (k : Fin m) :
    zonA w (k.val + 1) = zonA w k.val + w k := by
  simp only [zonA]
  have hf : Finset.univ.filter (fun i : Fin m => i.val < k.val + 1) =
      insert k (Finset.univ.filter (fun i : Fin m => i.val < k.val)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hf, Finset.sum_insert (by simp), add_comm]

private lemma zonB_step {m : ℕ} (w : Fin m → ℝ²) (k : Fin m) :
    zonB w k.val = zonB w (k.val + 1) + w k := by
  simp only [zonB]
  have hf : Finset.univ.filter (fun i : Fin m => k.val ≤ i.val) =
      insert k (Finset.univ.filter (fun i : Fin m => k.val + 1 ≤ i.val)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hf, Finset.sum_insert (by simp), add_comm]

private lemma zonDm_eq {m : ℕ} (w : Fin m → ℝ²) (k : Fin m) :
    zonDm w k = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < k), det2 (w i) (w k) := by
  simp only [zonDm, zonA, det2_sum_left]; congr 1

private lemma zonDp_eq {m : ℕ} (w : Fin m → ℝ²) (k : Fin m) :
    zonDp w k = ∑ j ∈ Finset.univ.filter (fun j : Fin m => k < j), det2 (w k) (w j) := by
  simp only [zonDp, zonB, det2_sum_right]; congr 1

private lemma zonC_zero {m : ℕ} (w : Fin m → ℝ²) : zonC w 0 = 0 := by
  simp [zonC, zonA_zero, det2_zero_left]

private lemma zonC_end {m : ℕ} (w : Fin m → ℝ²) : zonC w m = 0 := by
  simp [zonC, zonB_end, det2_zero_right]

private lemma zonC_step {m : ℕ} (w : Fin m → ℝ²) (k : Fin m) :
    zonC w (k.val + 1) - zonC w k.val = zonDp w k - zonDm w k := by
  have h1 : zonC w (k.val + 1) = det2 (zonA w k.val) (zonB w (k.val + 1)) + zonDp w k := by
    simp only [zonC, zonDp, zonA_step w k, det2_add_left]
  have h2 : zonC w k.val = det2 (zonA w k.val) (zonB w (k.val + 1)) + zonDm w k := by
    simp only [zonC, zonDm, zonB_step w k, det2_add_right]
  linarith

private lemma zon_sum_Dp {m : ℕ} (w : Fin m → ℝ²) : ∑ k : Fin m, zonDp w k = zonotopeArea w := by
  simp only [zonotopeArea, zonDp_eq]

private lemma zon_sum_Dm {m : ℕ} (w : Fin m → ℝ²) : ∑ k : Fin m, zonDm w k = zonotopeArea w := by
  simp only [zonotopeArea, zonDm_eq]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    cases x₁; cases x₂; simp_all
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hy
    exact ⟨⟨y.2, y.1⟩, by simp [hy], rfl⟩
  · intro _ _; rfl

private lemma zon_plucker {m : ℕ} (w : Fin m → ℝ²) {k : ℕ} (hk : k + 1 < m) :
    zonDp w ⟨k, by omega⟩ * zonDm w ⟨k + 1, hk⟩ - zonDm w ⟨k, by omega⟩ * zonDp w ⟨k + 1, hk⟩ =
      zonC w (k + 1) * det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩) := by
  let k0 : Fin m := ⟨k, by omega⟩
  let k1 : Fin m := ⟨k + 1, hk⟩
  have hDm0 : zonDm w k0 = det2 (zonA w (k + 1)) (w k0) := by
    unfold zonDm
    have hstep : zonA w (k + 1) = zonA w k0.val + w k0 := zonA_step w k0
    rw [hstep, det2_add_left, det2_self, add_zero]
  have hDp1 : zonDp w k1 = det2 (w k1) (zonB w (k + 1)) := by
    unfold zonDp
    have hstep : zonB w (k + 1) = zonB w (k1.val + 1) + w k1 := zonB_step w k1
    rw [hstep, det2_add_right, det2_self, add_zero]
  have hpl := det2_plucker (zonA w (k + 1)) (zonB w (k + 1)) (w k0) (w k1)
  change det2 (w k0) (zonB w (k + 1)) * det2 (zonA w (k + 1)) (w k1) -
    zonDm w k0 * zonDp w k1 = det2 (zonA w (k + 1)) (zonB w (k + 1)) * det2 (w k0) (w k1)
  rw [hDm0, hDp1]
  linarith [hpl]

private lemma zonDm_nonneg {m : ℕ} {w : Fin m → ℝ²}
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j)) (k : Fin m) : 0 ≤ zonDm w k := by
  rw [zonDm_eq]; exact Finset.sum_nonneg fun i hi => hdet_nn i k (Finset.mem_filter.mp hi).2

private lemma zonDp_nonneg {m : ℕ} {w : Fin m → ℝ²}
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j)) (k : Fin m) : 0 ≤ zonDp w k := by
  rw [zonDp_eq]; exact Finset.sum_nonneg fun j hj => hdet_nn k j (Finset.mem_filter.mp hj).2

private lemma zonDm_pos {m : ℕ} {w : Fin m → ℝ²}
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    (k : Fin m) (hk : 0 < k.val) : 0 < zonDm w k := by
  rw [zonDm_eq]
  let prev : Fin m := ⟨k.val - 1, by omega⟩
  have hmem : prev ∈ Finset.univ.filter (fun i : Fin m => i < k) := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [Fin.lt_def]; simp [prev]; omega
  have hpos : 0 < det2 (w prev) (w k) := by
    have hsucc := hdet_succ (k.val - 1) (by omega)
    have heq : (⟨k.val - 1 + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
    rwa [heq] at hsucc
  calc 0 < det2 (w prev) (w k) := hpos
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < k), det2 (w i) (w k) :=
        Finset.single_le_sum (fun i hi => hdet_nn i k (Finset.mem_filter.mp hi).2) hmem

private lemma zonDp_pos {m : ℕ} {w : Fin m → ℝ²}
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    (k : Fin m) (hk : k.val + 1 < m) : 0 < zonDp w k := by
  rw [zonDp_eq]
  let nxt : Fin m := ⟨k.val + 1, hk⟩
  have hmem : nxt ∈ Finset.univ.filter (fun j : Fin m => k < j) := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [Fin.lt_def]; simp [nxt]
  calc 0 < det2 (w k) (w nxt) := hdet_succ k.val hk
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => k < j), det2 (w k) (w j) :=
        Finset.single_le_sum (fun j hj => hdet_nn k j (Finset.mem_filter.mp hj).2) hmem

private lemma zonC_pos {m : ℕ} {w : Fin m → ℝ²}
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    {k : ℕ} (hk0 : 0 < k) (hkm : k < m) : 0 < zonC w k := by
  have hrew : zonC w k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k),
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val), det2 (w i) (w j) := by
    simp only [zonC, zonA, zonB, det2_sum_left]
    refine Finset.sum_congr rfl fun i _ => det2_sum_right _ _ _
  rw [hrew]
  let i0 : Fin m := ⟨k - 1, by omega⟩
  let j0 : Fin m := ⟨k, hkm⟩
  have hi0 : i0 ∈ Finset.univ.filter (fun i : Fin m => i.val < k) := by simp [i0]; omega
  have hj0 : j0 ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val) := by simp [j0]
  have hpos0 : 0 < det2 (w i0) (w j0) := by
    have hsucc := hdet_succ (k - 1) (by omega)
    have heq : (⟨k - 1 + 1, by omega⟩ : Fin m) = j0 := Fin.ext (by dsimp [j0]; omega)
    rwa [heq] at hsucc
  have hinner : ∀ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k),
      0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val), det2 (w i) (w j) := by
    intro i hi
    refine Finset.sum_nonneg fun j hj => hdet_nn i j ?_
    rw [Fin.lt_def]
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    omega
  calc 0 < det2 (w i0) (w j0) := hpos0
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val), det2 (w i0) (w j) :=
        Finset.single_le_sum (fun j hj => hdet_nn i0 j (by
          rw [Fin.lt_def]; have := (Finset.mem_filter.mp hj).2; dsimp [i0]; omega)) hj0
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k),
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val), det2 (w i) (w j) :=
        Finset.single_le_sum hinner hi0

private lemma zonHp_pos {m : ℕ} (hm : 2 ≤ m) {p : ℝ} {w : Fin m → ℝ²}
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    (k : Fin m) : 0 < zonHp p w k := by
  unfold zonHp
  by_cases hk : k.val + 1 < m
  · linarith [Real.rpow_pos_of_pos (zonDp_pos hdet_nn hdet_succ k hk) p,
      Real.rpow_nonneg (zonDm_nonneg hdet_nn k) p]
  · have hk0 : 0 < k.val := by omega
    linarith [Real.rpow_pos_of_pos (zonDm_pos hdet_nn hdet_succ k hk0) p,
      Real.rpow_nonneg (zonDp_nonneg hdet_nn k) p]

private lemma zon_inner_rot_sup {m : ℕ} {w : Fin m → ℝ²}
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j)) (k : Fin m) :
    supportFunction (zonotope w) (rot90 (w k)) = zonDp w k ∧
    supportFunction (-zonotope w) (rot90 (w k)) = zonDm w k := by
  constructor
  · rw [supportFunction_zonotope, zonDp_eq]
    have hsplit : ∑ i : Fin m, max (inner ℝ (w i) (rot90 (w k))) 0 =
        ∑ i ∈ Finset.univ.filter (fun j : Fin m => k < j), max (det2 (w k) (w i)) 0 +
        ∑ i ∈ Finset.univ.filter (fun j : Fin m => ¬ (k < j)), max (det2 (w k) (w i)) 0 := by
      simp_rw [inner_rot90]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    rw [hsplit]
    have h1 : ∑ i ∈ Finset.univ.filter (fun j : Fin m => k < j), max (det2 (w k) (w i)) 0 =
        ∑ i ∈ Finset.univ.filter (fun j : Fin m => k < j), det2 (w k) (w i) :=
      Finset.sum_congr rfl fun i hi => max_eq_left (hdet_nn k i (Finset.mem_filter.mp hi).2)
    have h2 : ∑ i ∈ Finset.univ.filter (fun j : Fin m => ¬ (k < j)), max (det2 (w k) (w i)) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => max_eq_right ?_
      have hle : i ≤ k := le_of_not_gt (Finset.mem_filter.mp hi).2
      rcases hle.eq_or_lt with rfl | hlt
      · rw [det2_self]
      · rw [det2_anticomm]; linarith [hdet_nn i k hlt]
    rw [h1, h2, add_zero]
  · rw [supportFunction_neg_zonotope, zonDm_eq]
    have hsplit : ∑ i : Fin m, max (-inner ℝ (w i) (rot90 (w k))) 0 =
        ∑ i ∈ Finset.univ.filter (fun j : Fin m => j < k), max (det2 (w i) (w k)) 0 +
        ∑ i ∈ Finset.univ.filter (fun j : Fin m => ¬ (j < k)), max (det2 (w i) (w k)) 0 := by
      simp_rw [inner_rot90, det2_anticomm (w k), neg_neg]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    rw [hsplit]
    have h1 : ∑ i ∈ Finset.univ.filter (fun j : Fin m => j < k), max (det2 (w i) (w k)) 0 =
        ∑ i ∈ Finset.univ.filter (fun j : Fin m => j < k), det2 (w i) (w k) :=
      Finset.sum_congr rfl fun i hi => max_eq_left (hdet_nn i k (Finset.mem_filter.mp hi).2)
    have h2 : ∑ i ∈ Finset.univ.filter (fun j : Fin m => ¬ (j < k)), max (det2 (w i) (w k)) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => max_eq_right ?_
      have hge : k ≤ i := le_of_not_gt (Finset.mem_filter.mp hi).2
      rcases hge.eq_or_lt with rfl | hlt
      · rw [det2_self]
      · rw [det2_anticomm]; linarith [hdet_nn k i hlt]
    rw [h1, h2, add_zero]

private lemma zon_ak_q {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1)
    {w : Fin m → ℝ²} (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    (k : Fin m) : zonAk p w k ^ q = 1 - zonUk p w k ∧ zonBk p w k ^ q = zonUk p w k := by
  have hpq := holderConj_of_one_lt hp hq
  have hp0 : 0 < p := hpq.pos
  have hHp : 0 < zonHp p w k := zonHp_pos hm hdet_nn hdet_succ k
  have hH : 0 < zonH p w k := Real.rpow_pos_of_pos hHp _
  have hHeq : zonH p w k ^ p = zonHp p w k := by
    unfold zonH; rw [← Real.rpow_mul hHp.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  constructor
  · unfold zonAk zonUk
    rw [← Real.rpow_mul (div_nonneg (zonDp_nonneg hdet_nn k) hH.le),
      holder_sub_one_mul_symm hpq, Real.div_rpow (zonDp_nonneg hdet_nn k) hH.le, hHeq]
    have hne : zonHp p w k ≠ 0 := hHp.ne'
    unfold zonHp at hne ⊢
    field_simp [hne]; ring
  · unfold zonBk zonUk
    rw [← Real.rpow_mul (div_nonneg (zonDm_nonneg hdet_nn k) hH.le),
      holder_sub_one_mul_symm hpq, Real.div_rpow (zonDm_nonneg hdet_nn k) hH.le, hHeq]

private lemma zon_ak_dot {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 1 < p) {w : Fin m → ℝ²}
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    (k : Fin m) : zonAk p w k * zonDp w k + zonBk p w k * zonDm w k = zonH p w k := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hHp : 0 < zonHp p w k := zonHp_pos hm hdet_nn hdet_succ k
  have hH : 0 < zonH p w k := Real.rpow_pos_of_pos hHp _
  have hHeq : zonH p w k ^ p = zonHp p w k := by
    unfold zonH; rw [← Real.rpow_mul hHp.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hpow : ∀ t : ℝ, 0 ≤ t → (t / zonH p w k) ^ (p - 1) * t = t ^ p / zonH p w k ^ (p - 1) := by
    intro t ht
    rw [Real.div_rpow ht hH.le, div_mul_eq_mul_div]
    congr 1
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [Real.zero_rpow hpm1.ne', Real.zero_rpow hp0.ne', mul_zero]
    · calc t ^ (p - 1) * t = t ^ (p - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ ((p - 1) + 1) := (Real.rpow_add ht_pos _ _).symm
        _ = t ^ p := by congr 1; ring
  unfold zonAk zonBk
  rw [hpow (zonDp w k) (zonDp_nonneg hdet_nn k), hpow (zonDm w k) (zonDm_nonneg hdet_nn k),
    ← add_div]
  change zonHp p w k / zonH p w k ^ (p - 1) = zonH p w k
  rw [← hHeq, div_eq_iff (Real.rpow_pos_of_pos hH _).ne']
  calc zonH p w k ^ p = zonH p w k ^ (1 + (p - 1)) := by congr 1; ring
    _ = zonH p w k ^ (1 : ℝ) * zonH p w k ^ (p - 1) := Real.rpow_add hH _ _
    _ = zonH p w k * zonH p w k ^ (p - 1) := by rw [Real.rpow_one]

private lemma zon_ak_sum_mul_H {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 1 < p) {w : Fin m → ℝ²}
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    (k : Fin m) :
    (zonAk p w k + zonBk p w k) * zonH p w k =
      zonHp p w k ^ (2 / p - 1) * (zonDp w k ^ (p - 1) + zonDm w k ^ (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hHp : 0 < zonHp p w k := zonHp_pos hm hdet_nn hdet_succ k
  have hH : 0 < zonH p w k := Real.rpow_pos_of_pos hHp _
  unfold zonAk zonBk
  rw [Real.div_rpow (zonDp_nonneg hdet_nn k) hH.le, Real.div_rpow (zonDm_nonneg hdet_nn k) hH.le,
    ← add_div]
  have hrew : (zonDp w k ^ (p - 1) + zonDm w k ^ (p - 1)) / zonH p w k ^ (p - 1) * zonH p w k =
      (zonH p w k / zonH p w k ^ (p - 1)) * (zonDp w k ^ (p - 1) + zonDm w k ^ (p - 1)) := by ring
  rw [hrew]
  congr 1
  have hH_div : zonH p w k / zonH p w k ^ (p - 1) = zonH p w k ^ (2 - p) := by
    calc zonH p w k / zonH p w k ^ (p - 1)
        = zonH p w k ^ (1 : ℝ) / zonH p w k ^ (p - 1) := by rw [Real.rpow_one]
      _ = zonH p w k ^ (1 - (p - 1)) := (Real.rpow_sub hH _ _).symm
      _ = zonH p w k ^ (2 - p) := by congr 1; ring
  rw [hH_div]
  unfold zonH
  rw [← Real.rpow_mul hHp.le]
  congr 1; field_simp [hp0.ne']

private lemma zon_cross_pos {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 1 < p) {w : Fin m → ℝ²}
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    {k : ℕ} (hk : k + 1 < m) :
    0 < zonAk p w ⟨k, by omega⟩ * zonBk p w ⟨k + 1, hk⟩ -
        zonBk p w ⟨k, by omega⟩ * zonAk p w ⟨k + 1, hk⟩ := by
  let k0 : Fin m := ⟨k, by omega⟩
  let k1 : Fin m := ⟨k + 1, hk⟩
  have hpm1 : 0 < p - 1 := by linarith
  have hH0 : 0 < zonH p w k0 := Real.rpow_pos_of_pos (zonHp_pos hm hdet_nn hdet_succ k0) _
  have hH1 : 0 < zonH p w k1 := Real.rpow_pos_of_pos (zonHp_pos hm hdet_nn hdet_succ k1) _
  have hpl_pos : 0 < zonDp w k0 * zonDm w k1 - zonDm w k0 * zonDp w k1 := by
    rw [zon_plucker w hk]
    exact mul_pos (zonC_pos hdet_nn hdet_succ (Nat.succ_pos k) hk) (hdet_succ k hk)
  have hlt : zonDm w k0 * zonDp w k1 < zonDp w k0 * zonDm w k1 := by linarith
  have hdiv_lt : (zonDm w k0 / zonH p w k0) * (zonDp w k1 / zonH p w k1) <
      (zonDp w k0 / zonH p w k0) * (zonDm w k1 / zonH p w k1) := by
    have hH01 : 0 < zonH p w k0 * zonH p w k1 := mul_pos hH0 hH1
    have h1 : (zonDm w k0 / zonH p w k0) * (zonDp w k1 / zonH p w k1) =
        (zonDm w k0 * zonDp w k1) / (zonH p w k0 * zonH p w k1) := by ring
    have h2 : (zonDp w k0 / zonH p w k0) * (zonDm w k1 / zonH p w k1) =
        (zonDp w k0 * zonDm w k1) / (zonH p w k0 * zonH p w k1) := by ring
    rw [h1, h2]
    exact div_lt_div_of_pos_right hlt hH01
  have hrpow := Real.rpow_lt_rpow
    (mul_nonneg (div_nonneg (zonDm_nonneg hdet_nn k0) hH0.le) (div_nonneg (zonDp_nonneg hdet_nn k1) hH1.le))
    hdiv_lt hpm1
  rw [Real.mul_rpow (div_nonneg (zonDm_nonneg hdet_nn k0) hH0.le) (div_nonneg (zonDp_nonneg hdet_nn k1) hH1.le),
    Real.mul_rpow (div_nonneg (zonDp_nonneg hdet_nn k0) hH0.le) (div_nonneg (zonDm_nonneg hdet_nn k1) hH1.le)] at hrpow
  unfold zonAk zonBk
  linarith

private lemma zon_uk_lt {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1)
    {w : Fin m → ℝ²} (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    {k : ℕ} (hk : k + 1 < m) :
    zonUk p w ⟨k, by omega⟩ < zonUk p w ⟨k + 1, hk⟩ := by
  have hpq := holderConj_of_one_lt hp hq
  have hq0 : 0 < q := hpq.symm.pos
  let k0 : Fin m := ⟨k, by omega⟩
  let k1 : Fin m := ⟨k + 1, hk⟩
  have hH0 : 0 < zonH p w k0 := Real.rpow_pos_of_pos (zonHp_pos hm hdet_nn hdet_succ k0) _
  have hH1 : 0 < zonH p w k1 := Real.rpow_pos_of_pos (zonHp_pos hm hdet_nn hdet_succ k1) _
  have hak0 : 0 ≤ zonAk p w k0 := Real.rpow_nonneg (div_nonneg (zonDp_nonneg hdet_nn k0) hH0.le) _
  have hbk0 : 0 ≤ zonBk p w k0 := Real.rpow_nonneg (div_nonneg (zonDm_nonneg hdet_nn k0) hH0.le) _
  have hak1 : 0 ≤ zonAk p w k1 := Real.rpow_nonneg (div_nonneg (zonDp_nonneg hdet_nn k1) hH1.le) _
  have hbk1 : 0 ≤ zonBk p w k1 := Real.rpow_nonneg (div_nonneg (zonDm_nonneg hdet_nn k1) hH1.le) _
  have hcr := zon_cross_pos hm hp hdet_nn hdet_succ hk
  have hlt : zonBk p w k0 * zonAk p w k1 < zonAk p w k0 * zonBk p w k1 := by linarith
  have hq_lt := Real.rpow_lt_rpow (mul_nonneg hbk0 hak1) hlt hq0
  rw [Real.mul_rpow hbk0 hak1, Real.mul_rpow hak0 hbk1,
    (zon_ak_q hm hp hq hdet_nn hdet_succ k0).1, (zon_ak_q hm hp hq hdet_nn hdet_succ k0).2,
    (zon_ak_q hm hp hq hdet_nn hdet_succ k1).1, (zon_ak_q hm hp hq hdet_nn hdet_succ k1).2] at hq_lt
  nlinarith

private lemma zon_det_QpQm {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 1 < p) {w : Fin m → ℝ²}
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    (k : Fin m) :
    det2 (zonQp p w k) (zonQm p w k) = (zonAk p w k + zonBk p w k) * zonH p w k := by
  have hQp_eq : zonQp p w k = zonQm p w k + (zonAk p w k + zonBk p w k) • w k := by
    simp only [zonQp, zonQm, zonB_step w k, zonA_step w k]
    apply ext2 <;> simp <;> ring
  rw [hQp_eq, det2_add_left, det2_self, zero_add, det2_smul_left]
  congr 1
  simp only [zonQm, det2_sub_right, det2_smul_right]
  have h1 : det2 (w k) (zonA w (k.val + 1)) = -zonDm w k := by
    rw [zonA_step w k, det2_add_right, det2_self, add_zero, det2_anticomm]; rfl
  rw [h1, ← zon_ak_dot hm hp hdet_nn hdet_succ k]
  simp only [zonDp]; ring

private lemma zon_det_QpQm_pos {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1)
    {w : Fin m → ℝ²} (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    (k : Fin m) : 0 < det2 (zonQp p w k) (zonQm p w k) := by
  have hpq := holderConj_of_one_lt hp hq
  have hq0 : 0 < q := hpq.symm.pos
  rw [zon_det_QpQm hm hp hdet_nn hdet_succ k]
  have hH : 0 < zonH p w k := Real.rpow_pos_of_pos (zonHp_pos hm hdet_nn hdet_succ k) _
  have hak : 0 ≤ zonAk p w k := Real.rpow_nonneg (div_nonneg (zonDp_nonneg hdet_nn k) hH.le) _
  have hbk : 0 ≤ zonBk p w k := Real.rpow_nonneg (div_nonneg (zonDm_nonneg hdet_nn k) hH.le) _
  have hab : 0 < zonAk p w k + zonBk p w k := by
    rcases zon_ak_q hm hp hq hdet_nn hdet_succ k with ⟨h1, h2⟩
    by_contra hle; push Not at hle
    have ha0 : zonAk p w k = 0 := le_antisymm (by linarith) hak
    have hb0 : zonBk p w k = 0 := le_antisymm (by linarith) hbk
    rw [ha0, Real.zero_rpow hq0.ne'] at h1
    rw [hb0, Real.zero_rpow hq0.ne'] at h2
    linarith
  exact mul_pos hab hH

private lemma zon_det_QmQp_pos {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 1 < p) {w : Fin m → ℝ²}
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    {k : ℕ} (hk : k + 1 < m) :
    0 < det2 (zonQm p w ⟨k, by omega⟩) (zonQp p w ⟨k + 1, hk⟩) := by
  let k0 : Fin m := ⟨k, by omega⟩
  let k1 : Fin m := ⟨k + 1, hk⟩
  have heq : det2 (zonQm p w k0) (zonQp p w k1) =
      (zonAk p w k0 * zonBk p w k1 - zonBk p w k0 * zonAk p w k1) * zonC w (k + 1) := by
    unfold zonQm zonQp zonC
    have h1 : (k0.val + 1) = k + 1 := rfl
    have h2 : k1.val = k + 1 := rfl
    rw [h1, h2, det2_sub_left, det2_sub_right, det2_sub_right, det2_smul_left, det2_smul_left,
      det2_smul_left, det2_smul_left, det2_smul_right, det2_smul_right, det2_smul_right,
      det2_smul_right, det2_self, det2_self, det2_anticomm (zonB w (k + 1)) (zonA w (k + 1))]
    ring
  rw [heq]
  exact mul_pos (zon_cross_pos hm hp hdet_nn hdet_succ hk)
    (zonC_pos hdet_nn hdet_succ (Nat.succ_pos k) hk)

private lemma zon_cover_pos {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1)
    {w : Fin m → ℝ²} (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    {x : ℝ²} (hx : x ∈ lpSum p (zonotope w) (-zonotope w)) (hPx : 0 ≤ det2 (zonP w) x) :
    x ∈ (⋃ k : Fin m, closedTriangle (zonQp p w k) (zonQm p w k)) ∪
        (⋃ k : Fin m, -(closedTriangle (zonQp p w k) (zonQm p w k))) ∪
        (⋃ k : Fin (m - 1), (linearMapOfVecs (zonB w (k.val + 1)) (-zonA w (k.val + 1))) ''
          lqSector q (zonUk p w ⟨k.val, by omega⟩) (zonUk p w ⟨k.val + 1, by omega⟩)) := by
  have hpq := holderConj_of_one_lt hp hq
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hpm1 : 0 < p - 1 := by linarith
  have hqm1 : 0 < q - 1 := sub_pos.mpr hpq.symm.lt
  have hDm0 : zonDm w ⟨0, by omega⟩ = 0 := by simp [zonDm, zonA_zero, det2_zero_left]
  have hDp_last : zonDp w ⟨m - 1, by omega⟩ = 0 := by
    have h1 : m - 1 + 1 = m := by omega
    simp [zonDp, h1, zonB_end, det2_zero_right]
  have hQp0 : zonQp p w ⟨0, by omega⟩ = zonP w := by
    have huk0 : zonUk p w ⟨0, by omega⟩ = 0 := by simp [zonUk, hDm0, Real.zero_rpow hp0.ne']
    have ha0_nn : 0 ≤ zonAk p w ⟨0, by omega⟩ :=
      Real.rpow_nonneg (div_nonneg (zonDp_nonneg hdet_nn _)
        (Real.rpow_pos_of_pos (zonHp_pos hm hdet_nn hdet_succ _) _).le) _
    have ha0 : zonAk p w ⟨0, by omega⟩ = 1 := by
      have h1 : zonAk p w ⟨0, by omega⟩ ^ q = 1 := by
        rw [(zon_ak_q hm hp hq hdet_nn hdet_succ _).1, huk0, sub_zero]
      calc zonAk p w ⟨0, by omega⟩ = (zonAk p w ⟨0, by omega⟩ ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul ha0_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
        _ = 1 := by rw [h1, Real.one_rpow]
    have hb0 : zonBk p w ⟨0, by omega⟩ = 0 := by simp [zonBk, hDm0, Real.zero_rpow hpm1.ne']
    simp [zonQp, ha0, hb0, zonB_zero, zonA_zero]
  have hQm_last : zonQm p w ⟨m - 1, by omega⟩ = -zonP w := by
    have h1 : m - 1 + 1 = m := by omega
    have huk1 : zonUk p w ⟨m - 1, by omega⟩ = 1 := by
      unfold zonUk zonHp
      rw [hDp_last, Real.zero_rpow hp0.ne', zero_add]
      have hpos := Real.rpow_pos_of_pos (zonDm_pos hdet_nn hdet_succ ⟨m - 1, by omega⟩ (by dsimp; omega)) p
      exact div_self hpos.ne'
    have hb1_nn : 0 ≤ zonBk p w ⟨m - 1, by omega⟩ :=
      Real.rpow_nonneg (div_nonneg (zonDm_nonneg hdet_nn _)
        (Real.rpow_pos_of_pos (zonHp_pos hm hdet_nn hdet_succ _) _).le) _
    have hb1 : zonBk p w ⟨m - 1, by omega⟩ = 1 := by
      have h2 : zonBk p w ⟨m - 1, by omega⟩ ^ q = 1 := by
        rw [(zon_ak_q hm hp hq hdet_nn hdet_succ _).2, huk1]
      calc zonBk p w ⟨m - 1, by omega⟩ = (zonBk p w ⟨m - 1, by omega⟩ ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hb1_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
        _ = 1 := by rw [h2, Real.one_rpow]
    have ha1 : zonAk p w ⟨m - 1, by omega⟩ = 0 := by simp [zonAk, hDp_last, Real.zero_rpow hpm1.ne']
    simp [zonQm, ha1, hb1, h1, zonB_end, zonA_end]
  rcases hPx.eq_or_lt with hPx0 | hPx_pos
  · have hP0 : det2 (w ⟨0, by omega⟩) (zonP w) = zonDp w ⟨0, by omega⟩ := by
      have hB0s : zonP w = zonB w (0 + 1) + w ⟨0, by omega⟩ := by
        simpa [zonB_zero] using zonB_step w ⟨0, by omega⟩
      rw [hB0s, det2_add_right, det2_self, add_zero]; rfl
    have hDp0 : 0 < zonDp w ⟨0, by omega⟩ := zonDp_pos hdet_nn hdet_succ ⟨0, by omega⟩ (by dsimp; omega)
    have hP_ne : zonP w ≠ 0 := fun h0 => by rw [h0, det2_zero_right] at hP0; linarith
    have hcol : ∃ lam : ℝ, x = lam • zonP w := by
      by_cases hP00 : (zonP w) 0 = 0
      · have hP01 : (zonP w) 1 ≠ 0 := fun h1 => hP_ne (ext2 hP00 h1)
        refine ⟨x 1 / (zonP w) 1, ?_⟩
        apply ext2
        · simp only [PiLp.smul_apply, smul_eq_mul, hP00, mul_zero]
          have hmul : (zonP w) 1 * x 0 = 0 := by
            simp only [det2, hP00, zero_mul, zero_sub] at hPx0; linarith
          exact (mul_eq_zero.mp hmul).resolve_left hP01
        · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hP01]
      · refine ⟨x 0 / (zonP w) 0, ?_⟩
        apply ext2
        · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hP00]
        · simp only [PiLp.smul_apply, smul_eq_mul]
          simp only [det2] at hPx0; field_simp [hP00]; linarith
    rcases hcol with ⟨lam, rfl⟩
    have hpos_bound : ∀ z ∈ lpSum p (zonotope w) (-zonotope w), ∀ t : ℝ, z = t • zonP w → t ≤ 1 := by
      intro z hz t hzt
      have h := hz (rot90 (w ⟨0, by omega⟩))
      rw [(zon_inner_rot_sup hdet_nn ⟨0, by omega⟩).1, (zon_inner_rot_sup hdet_nn ⟨0, by omega⟩).2,
        hDm0, Real.zero_rpow hp0.ne', add_zero, ← Real.rpow_mul (zonDp_nonneg hdet_nn _),
        mul_one_div_cancel hp0.ne', Real.rpow_one, hzt, inner_rot90, det2_smul_right, hP0] at h
      nlinarith
    have h1 : lam ≤ 1 := hpos_bound (lam • zonP w) hx lam rfl
    have hneg_mem : (-lam) • zonP w ∈ lpSum p (zonotope w) (-zonotope w) := by
      intro u
      have h := hx (-u)
      rw [supportFunction_neg, neg_neg] at h
      rw [← supportFunction_neg, add_comm] at h
      simpa [inner_neg_right, inner_neg_left, real_inner_smul_left] using h
    have h2 : -lam ≤ 1 := hpos_bound ((-lam) • zonP w) hneg_mem (-lam) rfl
    rcases le_total 0 lam with hlam | hlam
    · left; left
      exact Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, lam, 0, hlam, le_rfl, by linarith, by simp [hQp0]⟩
    · left; right
      refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
      rw [Set.mem_neg]
      exact ⟨-lam, 0, by linarith, le_rfl, by linarith, by simp [hQp0]⟩
  · let ray : ℕ → ℝ² := fun j =>
      if hj : j < 2 * m then
        if j % 2 = 0 then zonQp p w ⟨j / 2, by omega⟩ else zonQm p w ⟨j / 2, by omega⟩
      else 0
    have hray0 : ray 0 = zonP w := by simp [ray, show 0 < 2 * m by omega, hQp0]
    have hray_end : ray (2 * m - 1) = -zonP w := by
      have hlt : 2 * m - 1 < 2 * m := by omega
      have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
      simp only [ray, hlt, dite_true, hodd, ite_false]
      have heq : (⟨(2 * m - 1) / 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hQm_last]
    rcases discrete_ivt (n := 2 * m - 1) (fun j => det2 (ray j) x)
      (by rw [hray0]; exact hPx_pos.le)
      (by rw [hray_end, det2_neg_left]; linarith) with ⟨j, hj_lt, hj_nn, hj1_neg⟩
    have hcone : ∀ u v : ℝ², 0 < det2 u v → 0 ≤ det2 u x → det2 v x < 0 →
        ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • u + t • v := by
      intro u v huv hux hvx
      refine ⟨det2 x v / det2 u v, det2 u x / det2 u v,
        div_nonneg (by rw [det2_anticomm]; linarith) huv.le,
        div_nonneg hux huv.le, ?_⟩
      apply ext2 <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [huv.ne']; simp only [det2]; ring
    by_cases hpar : j % 2 = 0
    · let k : Fin m := ⟨j / 2, by omega⟩
      have hrj : ray j = zonQp p w k := by
        have hlt : j < 2 * m := by omega
        simp only [ray, hlt, dite_true, hpar, ite_true]; rfl
      have hrj1 : ray (j + 1) = zonQm p w k := by
        have hlt : j + 1 < 2 * m := by omega
        have hodd : ¬ (j + 1) % 2 = 0 := by omega
        simp only [ray, hlt, dite_true, hodd, ite_false]
        exact congrArg (zonQm p w) (Fin.ext (by dsimp [k]; omega))
      rw [hrj] at hj_nn; rw [hrj1] at hj1_neg
      rcases hcone (zonQp p w k) (zonQm p w k) (zon_det_QpQm_pos hm hp hq hdet_nn hdet_succ k)
        hj_nn hj1_neg with ⟨s, t, hs, ht, hxst⟩
      have hst : s + t ≤ 1 := by
        have hxu := hx (rot90 (w k))
        rw [(zon_inner_rot_sup hdet_nn k).1, (zon_inner_rot_sup hdet_nn k).2] at hxu
        have hQm_u : inner ℝ (zonQm p w k) (rot90 (w k)) = zonH p w k := by
          rw [inner_rot90]
          simp only [zonQm, det2_sub_right, det2_smul_right]
          have h1 : det2 (w k) (zonA w (k.val + 1)) = -zonDm w k := by
            rw [zonA_step w k, det2_add_right, det2_self, add_zero, det2_anticomm]; rfl
          rw [h1, ← zon_ak_dot hm hp hdet_nn hdet_succ k]; simp only [zonDp]; ring
        have hQp_u : inner ℝ (zonQp p w k) (rot90 (w k)) = zonH p w k := by
          have hQp_eq : zonQp p w k = zonQm p w k + (zonAk p w k + zonBk p w k) • w k := by
            simp only [zonQp, zonQm, zonB_step w k, zonA_step w k]
            apply ext2 <;> simp <;> ring
          rw [hQp_eq, inner_add_left, real_inner_smul_left, hQm_u, inner_rot90, det2_self,
            mul_zero, add_zero]
        rw [hxst, inner_add_left, real_inner_smul_left, real_inner_smul_left, hQp_u, hQm_u] at hxu
        have hHpos : 0 < zonH p w k := Real.rpow_pos_of_pos (zonHp_pos hm hdet_nn hdet_succ k) _
        change s * zonH p w k + t * zonH p w k ≤ zonH p w k at hxu
        nlinarith
      left; left
      exact Set.mem_iUnion.mpr ⟨k, s, t, hs, ht, hst, hxst⟩
    · let k : ℕ := j / 2
      have hk1 : k + 1 < m := by omega
      let k0 : Fin m := ⟨k, by omega⟩
      let k1 : Fin m := ⟨k + 1, hk1⟩
      have hrj : ray j = zonQm p w k0 := by
        have hlt : j < 2 * m := by omega
        simp only [ray, hlt, dite_true, hpar, ite_false]; rfl
      have hrj1 : ray (j + 1) = zonQp p w k1 := by
        have hlt : j + 1 < 2 * m := by omega
        have hev : (j + 1) % 2 = 0 := by omega
        simp only [ray, hlt, dite_true, hev, ite_true]
        exact congrArg (zonQp p w) (Fin.ext (by dsimp [k1, k]; omega))
      rw [hrj] at hj_nn; rw [hrj1] at hj1_neg
      rcases hcone (zonQm p w k0) (zonQp p w k1) (zon_det_QmQp_pos hm hp hdet_nn hdet_succ hk1)
        hj_nn hj1_neg with ⟨s, t, hs, ht, hxst⟩
      have hH0 : 0 < zonH p w k0 := Real.rpow_pos_of_pos (zonHp_pos hm hdet_nn hdet_succ k0) _
      have hH1 : 0 < zonH p w k1 := Real.rpow_pos_of_pos (zonHp_pos hm hdet_nn hdet_succ k1) _
      have hak0 : 0 ≤ zonAk p w k0 := Real.rpow_nonneg (div_nonneg (zonDp_nonneg hdet_nn k0) hH0.le) _
      have hbk0 : 0 ≤ zonBk p w k0 := Real.rpow_nonneg (div_nonneg (zonDm_nonneg hdet_nn k0) hH0.le) _
      have hak1 : 0 ≤ zonAk p w k1 := Real.rpow_nonneg (div_nonneg (zonDp_nonneg hdet_nn k1) hH1.le) _
      have hbk1 : 0 ≤ zonBk p w k1 := Real.rpow_nonneg (div_nonneg (zonDm_nonneg hdet_nn k1) hH1.le) _
      let α : ℝ := s * zonAk p w k0 + t * zonAk p w k1
      let β : ℝ := s * zonBk p w k0 + t * zonBk p w k1
      have hα_nn : 0 ≤ α := add_nonneg (mul_nonneg hs hak0) (mul_nonneg ht hak1)
      have hβ_nn : 0 ≤ β := add_nonneg (mul_nonneg hs hbk0) (mul_nonneg ht hbk1)
      have hx_ab : x = linearMapOfVecs (zonB w (k + 1)) (-zonA w (k + 1)) (mk2 α β) := by
        rw [hxst]
        simp only [zonQm, zonQp, k0, k1, linearMapOfVecs_apply, mk2_zero, mk2_one, α, β]
        apply ext2 <;> simp <;> ring
      have hcr := zon_cross_pos hm hp hdet_nn hdet_succ hk1
      have hlo_ab : zonBk p w k0 * α ≤ zonAk p w k0 * β := by
        have : zonAk p w k0 * β - zonBk p w k0 * α =
            t * (zonAk p w k0 * zonBk p w k1 - zonBk p w k0 * zonAk p w k1) := by
          simp only [α, β]; ring
        nlinarith
      have hhi_ab : zonAk p w k1 * β ≤ zonBk p w k1 * α := by
        have : zonBk p w k1 * α - zonAk p w k1 * β =
            s * (zonAk p w k0 * zonBk p w k1 - zonBk p w k0 * zonAk p w k1) := by
          simp only [α, β]; ring
        nlinarith
      have hlo_u : zonUk p w k0 * (α ^ q + β ^ q) ≤ β ^ q := by
        have hr := Real.rpow_le_rpow (mul_nonneg hbk0 hα_nn) hlo_ab hq0.le
        rw [Real.mul_rpow hbk0 hα_nn, Real.mul_rpow hak0 hβ_nn,
          (zon_ak_q hm hp hq hdet_nn hdet_succ k0).2, (zon_ak_q hm hp hq hdet_nn hdet_succ k0).1] at hr
        linarith
      have hhi_u : β ^ q ≤ zonUk p w k1 * (α ^ q + β ^ q) := by
        have hr := Real.rpow_le_rpow (mul_nonneg hak1 hβ_nn) hhi_ab hq0.le
        rw [Real.mul_rpow hak1 hβ_nn, Real.mul_rpow hbk1 hα_nn,
          (zon_ak_q hm hp hq hdet_nn hdet_succ k1).1, (zon_ak_q hm hp hq hdet_nn hdet_succ k1).2] at hr
        linarith
      have hsum_le1 : α ^ q + β ^ q ≤ 1 := by
        set denom := zonC w (k + 1) * det2 (w k0) (w k1)
        have hdenom_pos : 0 < denom :=
          mul_pos (zonC_pos hdet_nn hdet_succ (Nat.succ_pos k) hk1) (hdet_succ k hk1)
        have hdenom_eq : denom = zonDp w k0 * zonDm w k1 - zonDm w k0 * zonDp w k1 :=
          (zon_plucker w hk1).symm
        let c1 : ℝ := (α ^ (q - 1) * zonDm w k1 - β ^ (q - 1) * zonDp w k1) / denom
        let c2 : ℝ := (β ^ (q - 1) * zonDp w k0 - α ^ (q - 1) * zonDm w k0) / denom
        have hc1_nn : 0 ≤ c1 := by
          refine div_nonneg ?_ hdenom_pos.le
          have hr := Real.rpow_le_rpow (mul_nonneg hak1 hβ_nn) hhi_ab hqm1.le
          rw [Real.mul_rpow hak1 hβ_nn, Real.mul_rpow hbk1 hα_nn] at hr
          have ha1 : zonAk p w k1 ^ (q - 1) = zonDp w k1 / zonH p w k1 := by
            unfold zonAk
            rw [← Real.rpow_mul (div_nonneg (zonDp_nonneg hdet_nn k1) hH1.le),
              holder_mul_sub_one hpq, Real.rpow_one]
          have hb1 : zonBk p w k1 ^ (q - 1) = zonDm w k1 / zonH p w k1 := by
            unfold zonBk
            rw [← Real.rpow_mul (div_nonneg (zonDm_nonneg hdet_nn k1) hH1.le),
              holder_mul_sub_one hpq, Real.rpow_one]
          rw [ha1, hb1] at hr
          have hmul := mul_le_mul_of_nonneg_right hr hH1.le
          have h1 : zonDp w k1 / zonH p w k1 * β ^ (q - 1) * zonH p w k1 = zonDp w k1 * β ^ (q - 1) := by
            field_simp [hH1.ne']
          have h2 : zonDm w k1 / zonH p w k1 * α ^ (q - 1) * zonH p w k1 = zonDm w k1 * α ^ (q - 1) := by
            field_simp [hH1.ne']
          linarith
        have hc2_nn : 0 ≤ c2 := by
          refine div_nonneg ?_ hdenom_pos.le
          have hr := Real.rpow_le_rpow (mul_nonneg hbk0 hα_nn) hlo_ab hqm1.le
          rw [Real.mul_rpow hbk0 hα_nn, Real.mul_rpow hak0 hβ_nn] at hr
          have ha0 : zonAk p w k0 ^ (q - 1) = zonDp w k0 / zonH p w k0 := by
            unfold zonAk
            rw [← Real.rpow_mul (div_nonneg (zonDp_nonneg hdet_nn k0) hH0.le),
              holder_mul_sub_one hpq, Real.rpow_one]
          have hb0 : zonBk p w k0 ^ (q - 1) = zonDm w k0 / zonH p w k0 := by
            unfold zonBk
            rw [← Real.rpow_mul (div_nonneg (zonDm_nonneg hdet_nn k0) hH0.le),
              holder_mul_sub_one hpq, Real.rpow_one]
          rw [ha0, hb0] at hr
          have hmul := mul_le_mul_of_nonneg_right hr hH0.le
          have h1 : zonDm w k0 / zonH p w k0 * α ^ (q - 1) * zonH p w k0 = zonDm w k0 * α ^ (q - 1) := by
            field_simp [hH0.ne']
          have h2 : zonDp w k0 / zonH p w k0 * β ^ (q - 1) * zonH p w k0 = zonDp w k0 * β ^ (q - 1) := by
            field_simp [hH0.ne']
          linarith
        let u : ℝ² := c1 • rot90 (w k0) + c2 • rot90 (w k1)
        have hsign_le : ∀ i : Fin m, i.val < k + 1 → inner ℝ (w i) u ≤ 0 := by
          intro i hi
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
            inner_rot90, inner_rot90]
          have h1 : det2 (w k0) (w i) ≤ 0 := by
            have hle : i ≤ k0 := by rw [Fin.le_def]; dsimp [k0]; omega
            rcases hle.eq_or_lt with rfl | hlt
            · rw [det2_self]
            · rw [det2_anticomm]; linarith [hdet_nn i k0 hlt]
          have h2 : det2 (w k1) (w i) ≤ 0 := by
            rw [det2_anticomm]
            have hlt : i < k1 := by rw [Fin.lt_def]; dsimp [k1]; omega
            linarith [hdet_nn i k1 hlt]
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc1_nn h1)
            (mul_nonpos_of_nonneg_of_nonpos hc2_nn h2)
        have hsign_ge : ∀ i : Fin m, k + 1 ≤ i.val → 0 ≤ inner ℝ (w i) u := by
          intro i hi
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
            inner_rot90, inner_rot90]
          have h1 : 0 ≤ det2 (w k0) (w i) :=
            hdet_nn k0 i (by rw [Fin.lt_def]; dsimp [k0]; omega)
          have h2 : 0 ≤ det2 (w k1) (w i) := by
            have hle : k1 ≤ i := by rw [Fin.le_def]; dsimp [k1]; omega
            rcases hle.eq_or_lt with rfl | hlt
            · rw [det2_self]
            · exact hdet_nn k1 i hlt
          exact add_nonneg (mul_nonneg hc1_nn h1) (mul_nonneg hc2_nn h2)
        have hBu : inner ℝ (zonB w (k + 1)) u = α ^ (q - 1) := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
            inner_rot90, inner_rot90]
          have h1 : det2 (w k0) (zonB w (k + 1)) = zonDp w k0 := rfl
          have h2 : det2 (w k1) (zonB w (k + 1)) = zonDp w k1 := by
            have hstep : zonB w (k + 1) = zonB w (k1.val + 1) + w k1 := zonB_step w k1
            rw [hstep, det2_add_right, det2_self, add_zero]; rfl
          rw [h1, h2]
          simp only [c1, c2]; field_simp [hdenom_pos.ne']; rw [hdenom_eq]; ring
        have hAu : inner ℝ (-zonA w (k + 1)) u = β ^ (q - 1) := by
          rw [inner_neg_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            inner_rot90, inner_rot90]
          have h1 : det2 (w k0) (zonA w (k + 1)) = -zonDm w k0 := by
            have hstep : zonA w (k + 1) = zonA w k0.val + w k0 := zonA_step w k0
            rw [hstep, det2_add_right, det2_self, add_zero, det2_anticomm]; rfl
          have h2 : det2 (w k1) (zonA w (k + 1)) = -zonDm w k1 := det2_anticomm _ _
          rw [h1, h2]
          simp only [c1, c2]; field_simp [hdenom_pos.ne']; rw [hdenom_eq]; ring
        have hsup1 : supportFunction (zonotope w) u = α ^ (q - 1) := by
          rw [supportFunction_zonotope]
          have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin m => k + 1 ≤ i.val) (fun i => max (inner ℝ (w i) u) 0)).symm
          rw [hsp]
          have hpos_part : ∑ i ∈ Finset.univ.filter (fun i : Fin m => k + 1 ≤ i.val),
              max (inner ℝ (w i) u) 0 = inner ℝ (zonB w (k + 1)) u := by
            unfold zonB; rw [sum_inner]
            exact Finset.sum_congr rfl fun i hi => max_eq_left (hsign_ge i (Finset.mem_filter.mp hi).2)
          have hneg_part : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (k + 1 ≤ i.val)),
              max (inner ℝ (w i) u) 0 = 0 :=
            Finset.sum_eq_zero fun i hi =>
              max_eq_right (hsign_le i (by have := (Finset.mem_filter.mp hi).2; omega))
          rw [hpos_part, hneg_part, add_zero, hBu]
        have hsup2 : supportFunction (-zonotope w) u = β ^ (q - 1) := by
          rw [supportFunction_neg_zonotope]
          have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin m => i.val < k + 1) (fun i => max (-inner ℝ (w i) u) 0)).symm
          rw [hsp]
          have hpos_part : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k + 1),
              max (-inner ℝ (w i) u) 0 = inner ℝ (-zonA w (k + 1)) u := by
            unfold zonA; rw [inner_neg_left, sum_inner, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i hi =>
              max_eq_left (neg_nonneg.mpr (hsign_le i (Finset.mem_filter.mp hi).2))
          have hneg_part : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (i.val < k + 1)),
              max (-inner ℝ (w i) u) 0 = 0 :=
            Finset.sum_eq_zero fun i hi =>
              max_eq_right (neg_nonpos.mpr (hsign_ge i (by have := (Finset.mem_filter.mp hi).2; omega)))
          rw [hpos_part, hneg_part, add_zero, hAu]
        have hxu := hx u
        rw [hsup1, hsup2, ← Real.rpow_mul hα_nn, ← Real.rpow_mul hβ_nn,
          holder_symm_sub_one_mul hpq] at hxu
        have hinner_x : inner ℝ x u = α ^ q + β ^ q := by
          rw [hx_ab, linearMapOfVecs_apply, mk2_zero, mk2_one, inner_add_left,
            real_inner_smul_left, real_inner_smul_left, hBu, hAu]
          have hpow : ∀ r : ℝ, 0 ≤ r → r * r ^ (q - 1) = r ^ q := by
            intro r hr
            rcases hr.eq_or_lt with rfl | hr_pos
            · rw [Real.zero_rpow hq0.ne', zero_mul]
            · calc r * r ^ (q - 1) = r ^ (1 : ℝ) * r ^ (q - 1) := by rw [Real.rpow_one]
                _ = r ^ (1 + (q - 1)) := (Real.rpow_add hr_pos _ _).symm
                _ = r ^ q := by congr 1; ring
          rw [hpow α hα_nn, hpow β hβ_nn]
        rw [hinner_x] at hxu
        set Sval := α ^ q + β ^ q
        have hS_nn : 0 ≤ Sval := add_nonneg (Real.rpow_nonneg hα_nn q) (Real.rpow_nonneg hβ_nn q)
        rcases hS_nn.eq_or_lt with hS0 | hS_pos
        · linarith
        · have h1 : Sval ^ (1 / q) ≤ 1 := by
            have hmul : Sval ^ (1 / q) * Sval ^ (1 / p) = Sval := by
              rw [← Real.rpow_add hS_pos, add_comm, hq, Real.rpow_one]
            have hSp : 0 < Sval ^ (1 / p) := Real.rpow_pos_of_pos hS_pos _
            exact (mul_le_iff_le_one_right hSp).mp (by rw [mul_comm, hmul]; exact hxu)
          calc Sval = (Sval ^ (1 / q)) ^ q := by
                rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
            _ ≤ 1 ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) h1 hq0.le
            _ = 1 := Real.one_rpow q
      right
      refine Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, mk2 α β, ?_, hx_ab.symm⟩
      exact ⟨hα_nn, hβ_nn, hsum_le1, hlo_u, hhi_u⟩

private lemma zon_sbp {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (w : Fin m → ℝ²) :
    ∑ k : Fin (m - 1), zonC w (k.val + 1) *
      (phiFn q (zonUk p w ⟨k.val + 1, by omega⟩) - phiFn q (zonUk p w ⟨k.val, by omega⟩)) =
    ∑ k : Fin m, (zonDm w k - zonDp w k) * psiFn q (zonUk p w k) := by
  have hpsi_diff : ∀ k : Fin (m - 1),
      phiFn q (zonUk p w ⟨k.val + 1, by omega⟩) - phiFn q (zonUk p w ⟨k.val, by omega⟩) =
      psiFn q (zonUk p w ⟨k.val + 1, by omega⟩) - psiFn q (zonUk p w ⟨k.val, by omega⟩) :=
    fun _ => by simp only [psiFn]; ring
  simp_rw [hpsi_diff, mul_sub, Finset.sum_sub_distrib]
  have hm_eq : (m - 1) + 1 = m := by omega
  let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq
  have hsum_left : ∑ k : Fin (m - 1), zonC w (k.val + 1) * psiFn q (zonUk p w ⟨k.val + 1, by omega⟩) =
      ∑ k : Fin m, zonC w k.val * psiFn q (zonUk p w k) := by
    have h1 : ∑ k : Fin m, zonC w k.val * psiFn q (zonUk p w k) =
        zonC w 0 * psiFn q (zonUk p w ⟨0, by omega⟩) +
        ∑ k : Fin (m - 1), zonC w (k.val + 1) * psiFn q (zonUk p w ⟨k.val + 1, by omega⟩) := by
      rw [← e.sum_comp, Fin.sum_univ_succ]
      rfl
    rw [h1, zonC_zero, zero_mul, zero_add]
  have hsum_right : ∑ k : Fin (m - 1), zonC w (k.val + 1) * psiFn q (zonUk p w ⟨k.val, by omega⟩) =
      ∑ k : Fin m, zonC w (k.val + 1) * psiFn q (zonUk p w k) := by
    have h1 : ∑ k : Fin m, zonC w (k.val + 1) * psiFn q (zonUk p w k) =
        (∑ k : Fin (m - 1), zonC w (k.val + 1) * psiFn q (zonUk p w ⟨k.val, by omega⟩)) +
        zonC w m * psiFn q (zonUk p w ⟨m - 1, by omega⟩) := by
      rw [← e.sum_comp, Fin.sum_univ_castSucc]
      congr 1
      have he : e (Fin.last (m - 1)) = ⟨m - 1, by omega⟩ := Fin.ext (by simp [e])
      rw [he]
      simp only [hm_eq]
    rw [h1, zonC_end, zero_mul, add_zero]
  rw [hsum_left, hsum_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc zonC w k.val * psiFn q (zonUk p w k) - zonC w (k.val + 1) * psiFn q (zonUk p w k)
      = -(zonC w (k.val + 1) - zonC w k.val) * psiFn q (zonUk p w k) := by ring
    _ = -(zonDp w k - zonDm w k) * psiFn q (zonUk p w k) := by rw [zonC_step w k]
    _ = (zonDm w k - zonDp w k) * psiFn q (zonUk p w k) := by ring

private lemma volume_lpSum_zonotope_strict_le {m : ℕ} (hm : 2 ≤ m) (w : Fin m → ℝ²)
    (hdet_nn : ∀ i j : Fin m, i < j → 0 ≤ det2 (w i) (w j))
    (hdet_succ : ∀ k : ℕ, (hk : k + 1 < m) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p (zonotope w) (-zonotope w)) ≤ ENNReal.ofReal (rsConstant q * zonotopeArea w) := by
  have hpq := holderConj_of_one_lt hp hq
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  let Δ : Fin m → Set ℝ² := fun k => closedTriangle (zonQp p w k) (zonQm p w k)
  let S : Fin (m - 1) → Set ℝ² := fun k =>
    (linearMapOfVecs (zonB w (k.val + 1)) (-zonA w (k.val + 1))) ''
      lqSector q (zonUk p w ⟨k.val, by omega⟩) (zonUk p w ⟨k.val + 1, by omega⟩)
  have hcover : lpSum p (zonotope w) (-zonotope w) ⊆
      ((⋃ k : Fin m, Δ k) ∪ (⋃ k : Fin m, -Δ k)) ∪
      ((⋃ k : Fin (m - 1), S k) ∪ (⋃ k : Fin (m - 1), -S k)) := by
    intro x hx
    rcases le_total 0 (det2 (zonP w) x) with hPx | hPx
    · rcases zon_cover_pos hm hp hq hdet_nn hdet_succ hx hPx with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h3)
    · have hnx : -x ∈ lpSum p (zonotope w) (-zonotope w) := by
        intro u
        have h := hx (-u)
        rw [supportFunction_neg, neg_neg] at h
        rw [← supportFunction_neg, add_comm] at h
        simpa [inner_neg_left, inner_neg_right] using h
      have hPnx : 0 ≤ det2 (zonP w) (-x) := by rw [det2_neg_right]; linarith
      rcases zon_cover_pos hm hp hq hdet_nn hdet_succ hnx hPnx with (h1 | h2) | h3
      · rcases Set.mem_iUnion.mp h1 with ⟨k, hk⟩
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, by simpa [Set.mem_neg] using hk⟩))
      · rcases Set.mem_iUnion.mp h2 with ⟨k, hk⟩
        exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, by simpa [Set.mem_neg] using hk⟩))
      · rcases Set.mem_iUnion.mp h3 with ⟨k, hk⟩
        exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_neg.mpr hk⟩))
  have hmono_sec : MonotoneOn (sectorAreaFn q) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (continuous_sectorAreaFn hq0).continuousOn ?_ ?_
    · intro u hu; rw [interior_Icc] at hu
      exact (hasDerivAt_sectorAreaFn hq1 hu.1 hu.2).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu
      rw [(hasDerivAt_sectorAreaFn hq1 hu.1 hu.2).deriv]
      have h1 : 0 < u ^ (1 / q - 1) := Real.rpow_pos_of_pos hu.1 _
      have h2 : 0 < (1 - u) ^ (1 / q - 1) := Real.rpow_pos_of_pos (by linarith [hu.2]) _
      positivity
  have huk_mem : ∀ k : Fin m, zonUk p w k ∈ Set.Icc (0 : ℝ) 1 := fun k => by
    have hHp := zonHp_pos (p := p) hm hdet_nn hdet_succ k
    unfold zonUk
    exact ⟨div_nonneg (Real.rpow_nonneg (zonDm_nonneg hdet_nn k) p) hHp.le,
      (div_le_one hHp).mpr (by unfold zonHp; linarith [Real.rpow_nonneg (zonDp_nonneg hdet_nn k) p])⟩
  have hΔ_tot : (∑ k : Fin m, volume (Δ k)) + (∑ k : Fin m, volume (-Δ k)) =
      ENNReal.ofReal (∑ k : Fin m, (zonAk p w k + zonBk p w k) * zonH p w k) := by
    have hvol : ∀ k : Fin m, volume (Δ k) =
        ENNReal.ofReal (((zonAk p w k + zonBk p w k) * zonH p w k) / 2) := fun k => by
      rw [volume_closedTriangle_eq (zon_det_QpQm_pos hm hp hq hdet_nn hdet_succ k).le,
        zon_det_QpQm hm hp hdet_nn hdet_succ k]
    simp_rw [Measure.measure_neg, hvol, ← Finset.sum_add_distrib]
    have hnn : ∀ k : Fin m, 0 ≤ ((zonAk p w k + zonBk p w k) * zonH p w k) / 2 := fun k => by
      linarith [zon_det_QpQm_pos hm hp hq hdet_nn hdet_succ k, zon_det_QpQm hm hp hdet_nn hdet_succ k]
    have hterm : ∀ k : Fin m,
        ENNReal.ofReal (((zonAk p w k + zonBk p w k) * zonH p w k) / 2) +
        ENNReal.ofReal (((zonAk p w k + zonBk p w k) * zonH p w k) / 2) =
        ENNReal.ofReal ((zonAk p w k + zonBk p w k) * zonH p w k) := fun k => by
      rw [← ENNReal.ofReal_add (hnn k) (hnn k)]; congr 1; ring
    simp_rw [hterm]
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by linarith [hnn k]]
  have hS_tot : (∑ k : Fin (m - 1), volume (S k)) + (∑ k : Fin (m - 1), volume (-S k)) =
      ENNReal.ofReal (∑ k : Fin (m - 1), zonC w (k.val + 1) *
        (phiFn q (zonUk p w ⟨k.val + 1, by omega⟩) - phiFn q (zonUk p w ⟨k.val, by omega⟩))) := by
    have hvol : ∀ k : Fin (m - 1),
        volume (S k) = ENNReal.ofReal (zonC w (k.val + 1) *
          (sectorAreaFn q (zonUk p w ⟨k.val + 1, by omega⟩) -
           sectorAreaFn q (zonUk p w ⟨k.val, by omega⟩))) := by
      intro k
      have hdetS : det2 (zonB w (k.val + 1)) (-zonA w (k.val + 1)) = zonC w (k.val + 1) := by
        rw [det2_neg_right, det2_anticomm, neg_neg]; rfl
      have hCk := zonC_pos hdet_nn hdet_succ (Nat.succ_pos k.val) (by omega)
      simp only [S]
      rw [Measure.addHaar_image_linearMap, det_linearMapOfVecs, hdetS, abs_of_pos hCk,
        volume_lqSector_eq hq1 (huk_mem _).1 (zon_uk_lt hm hp hq hdet_nn hdet_succ (by omega)).le
          (huk_mem _).2,
        ← ENNReal.ofReal_mul hCk.le]
    simp_rw [Measure.measure_neg, hvol, ← Finset.sum_add_distrib]
    have hnn : ∀ k : Fin (m - 1), 0 ≤ zonC w (k.val + 1) *
        (sectorAreaFn q (zonUk p w ⟨k.val + 1, by omega⟩) -
         sectorAreaFn q (zonUk p w ⟨k.val, by omega⟩)) := fun k =>
      mul_nonneg (zonC_pos hdet_nn hdet_succ (Nat.succ_pos k.val) (by omega)).le
        (sub_nonneg.mpr (hmono_sec (huk_mem _) (huk_mem _)
          (zon_uk_lt hm hp hq hdet_nn hdet_succ (by omega)).le))
    have hterm : ∀ k : Fin (m - 1),
        ENNReal.ofReal (zonC w (k.val + 1) *
          (sectorAreaFn q (zonUk p w ⟨k.val + 1, by omega⟩) -
           sectorAreaFn q (zonUk p w ⟨k.val, by omega⟩))) +
        ENNReal.ofReal (zonC w (k.val + 1) *
          (sectorAreaFn q (zonUk p w ⟨k.val + 1, by omega⟩) -
           sectorAreaFn q (zonUk p w ⟨k.val, by omega⟩))) =
        ENNReal.ofReal (zonC w (k.val + 1) *
          (phiFn q (zonUk p w ⟨k.val + 1, by omega⟩) -
           phiFn q (zonUk p w ⟨k.val, by omega⟩))) := fun k => by
      rw [← ENNReal.ofReal_add (hnn k) (hnn k)]; congr 1; simp only [phiFn]; ring
    simp_rw [hterm]
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by simp only [phiFn]; linarith [hnn k]]
  have hnn1 : 0 ≤ ∑ k : Fin m, (zonAk p w k + zonBk p w k) * zonH p w k :=
    Finset.sum_nonneg fun k _ => by
      linarith [zon_det_QpQm_pos hm hp hq hdet_nn hdet_succ k, zon_det_QpQm hm hp hdet_nn hdet_succ k]
  have hnn2 : 0 ≤ ∑ k : Fin (m - 1), zonC w (k.val + 1) *
      (phiFn q (zonUk p w ⟨k.val + 1, by omega⟩) - phiFn q (zonUk p w ⟨k.val, by omega⟩)) :=
    Finset.sum_nonneg fun k _ => by
      have hCk := (zonC_pos hdet_nn hdet_succ (Nat.succ_pos k.val) (by omega)).le
      have hdiff := sub_nonneg.mpr (hmono_sec (huk_mem _) (huk_mem _)
        (zon_uk_lt hm hp hq hdet_nn hdet_succ (k := k.val) (by omega)).le)
      simp only [phiFn]; nlinarith
  have hvol_le : volume (lpSum p (zonotope w) (-zonotope w)) ≤
      ENNReal.ofReal (∑ k : Fin m, (zonAk p w k + zonBk p w k) * zonH p w k +
        ∑ k : Fin (m - 1), zonC w (k.val + 1) *
          (phiFn q (zonUk p w ⟨k.val + 1, by omega⟩) - phiFn q (zonUk p w ⟨k.val, by omega⟩))) := by
    calc volume (lpSum p (zonotope w) (-zonotope w))
        ≤ volume (((⋃ k : Fin m, Δ k) ∪ (⋃ k : Fin m, -Δ k)) ∪
            ((⋃ k : Fin (m - 1), S k) ∪ (⋃ k : Fin (m - 1), -S k))) := measure_mono hcover
      _ ≤ volume ((⋃ k : Fin m, Δ k) ∪ (⋃ k : Fin m, -Δ k)) +
          volume ((⋃ k : Fin (m - 1), S k) ∪ (⋃ k : Fin (m - 1), -S k)) := measure_union_le _ _
      _ ≤ (volume (⋃ k : Fin m, Δ k) + volume (⋃ k : Fin m, -Δ k)) +
          (volume (⋃ k : Fin (m - 1), S k) + volume (⋃ k : Fin (m - 1), -S k)) :=
            add_le_add (measure_union_le _ _) (measure_union_le _ _)
      _ ≤ ((∑ k : Fin m, volume (Δ k)) + (∑ k : Fin m, volume (-Δ k))) +
          ((∑ k : Fin (m - 1), volume (S k)) + (∑ k : Fin (m - 1), volume (-S k))) :=
            add_le_add
              (add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _))
              (add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _))
      _ = ENNReal.ofReal (∑ k : Fin m, (zonAk p w k + zonBk p w k) * zonH p w k) +
          ENNReal.ofReal (∑ k : Fin (m - 1), zonC w (k.val + 1) *
            (phiFn q (zonUk p w ⟨k.val + 1, by omega⟩) -
             phiFn q (zonUk p w ⟨k.val, by omega⟩))) := by rw [hΔ_tot, hS_tot]
      _ = ENNReal.ofReal _ := (ENNReal.ofReal_add hnn1 hnn2).symm
  have hreal_le : ∑ k : Fin m, (zonAk p w k + zonBk p w k) * zonH p w k +
      ∑ k : Fin (m - 1), zonC w (k.val + 1) *
        (phiFn q (zonUk p w ⟨k.val + 1, by omega⟩) - phiFn q (zonUk p w ⟨k.val, by omega⟩)) ≤
      rsConstant q * zonotopeArea w := by
    rw [zon_sbp hm w, ← Finset.sum_add_distrib]
    calc ∑ k : Fin m, ((zonAk p w k + zonBk p w k) * zonH p w k +
            (zonDm w k - zonDp w k) * psiFn q (zonUk p w k))
        ≤ ∑ k : Fin m, (rsConstant q / 2) * (zonDp w k + zonDm w k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [zon_ak_sum_mul_H hm hp hdet_nn hdet_succ k]
          have hDsum : 0 < zonDp w k + zonDm w k := by
            by_cases hk : k.val + 1 < m
            · linarith [zonDp_pos hdet_nn hdet_succ k hk, zonDm_nonneg hdet_nn k]
            · linarith [zonDm_pos hdet_nn hdet_succ k (by omega), zonDp_nonneg hdet_nn k]
          exact homog_key_ineq hp hq (zonDp_nonneg hdet_nn k) (zonDm_nonneg hdet_nn k) hDsum
      _ = (rsConstant q / 2) * ((∑ k : Fin m, zonDp w k) + (∑ k : Fin m, zonDm w k)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = rsConstant q * zonotopeArea w := by
          rw [zon_sum_Dp, zon_sum_Dm]; ring
  exact hvol_le.trans (ENNReal.ofReal_le_ofReal hreal_le)

private lemma volume_lpSum_zonotope_le :
    ∀ (N : ℕ), 2 ≤ N → ∀ (w : Fin N → ℝ²),
      (∀ i, 0 ≤ (w i) 0) →
      (0 < ∑ i, (w i) 0) →
      (∀ i, w i ≠ 0) →
      (∀ i j : Fin N, i < j → 0 ≤ det2 (w i) (w j)) →
      (0 < zonotopeArea w) →
      ∀ {p q : ℝ}, 1 < p → 1 / p + 1 / q = 1 →
      volume (lpSum p (zonotope w) (-zonotope w)) ≤ ENNReal.ofReal (rsConstant q * zonotopeArea w) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN2 w hw0 hsum0 hne hdet_nn harea p q hp hq
    by_cases hstrict : ∀ k : ℕ, (hk : k + 1 < N) → 0 < det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩)
    · exact volume_lpSum_zonotope_strict_le hN2 w hdet_nn hstrict hp hq
    · push Not at hstrict
      rcases hstrict with ⟨k, hk, hle0⟩
      let k0 : Fin N := ⟨k, by omega⟩
      let k1 : Fin N := ⟨k + 1, hk⟩
      have hdet0 : det2 (w k0) (w k1) = 0 :=
        le_antisymm hle0 (hdet_nn k0 k1 (by rw [Fin.lt_def]; dsimp [k0, k1]; omega))
      have hpos_scale : ∃ lam : ℝ, 0 < lam ∧ w k1 = lam • w k0 := by
        by_cases hx0 : (w k0) 0 = 0
        · have hy0 : (w k0) 1 ≠ 0 := fun hy => hne k0 (ext2 hx0 hy)
          have hx1 : (w k1) 0 = 0 := by
            simp only [det2, hx0, zero_mul, zero_sub, neg_eq_zero] at hdet0
            exact (mul_eq_zero.mp hdet0).resolve_left hy0
          have hy1 : (w k1) 1 ≠ 0 := fun hy => hne k1 (ext2 hx1 hy)
          have hsame : 0 < (w k1) 1 / (w k0) 1 := by
            by_contra hnot; push Not at hnot
            have hpos_j : ∃ j : Fin N, 0 < (w j) 0 := by
              by_contra hall; push Not at hall
              have : ∑ i : Fin N, (w i) 0 ≤ 0 := Finset.sum_nonpos fun i _ => hall i
              linarith
            rcases hpos_j with ⟨j, hj0⟩
            have hj_ne0 : j.val ≠ k := fun h => by
              have : j = k0 := Fin.ext h; rw [this] at hj0; linarith
            have hj_ne1 : j.val ≠ k + 1 := fun h => by
              have : j = k1 := Fin.ext h; rw [this] at hj0; linarith
            have hcases : j < k0 ∨ k1 < j := by
              rw [Fin.lt_def, Fin.lt_def]; dsimp [k0, k1]; omega
            rcases lt_or_gt_of_ne hy0 with h0lt | h0gt
            · have h1gt : 0 < (w k1) 1 := by
                rcases lt_or_gt_of_ne hy1 with h1lt | h1gt
                · exfalso; linarith [div_pos_of_neg_of_neg h1lt h0lt]
                · exact h1gt
              rcases hcases with hjlt | hjgt
              · have := hdet_nn j k0 hjlt; simp only [det2, hx0, mul_zero, sub_zero] at this; nlinarith
              · have := hdet_nn k1 j hjgt; simp only [det2, hx1, zero_mul, zero_sub] at this; nlinarith
            · have h1lt : (w k1) 1 < 0 := by
                rcases lt_or_gt_of_ne hy1 with h1lt | h1gt
                · exact h1lt
                · exfalso; linarith [div_pos h1gt h0gt]
              rcases hcases with hjlt | hjgt
              · have h1 := hdet_nn j k1 (by rw [Fin.lt_def] at hjlt ⊢; dsimp [k0, k1] at hjlt ⊢; omega)
                simp only [det2, hx1, mul_zero, sub_zero] at h1; nlinarith
              · have h1 := hdet_nn k0 j (by rw [Fin.lt_def] at hjgt ⊢; dsimp [k0, k1] at hjgt ⊢; omega)
                simp only [det2, hx0, zero_mul, zero_sub] at h1; nlinarith
          refine ⟨(w k1) 1 / (w k0) 1, hsame, ext2 (by simp [hx0, hx1]) (by simp [div_mul_cancel₀ _ hy0])⟩
        · have hx0_pos : 0 < (w k0) 0 := lt_of_le_of_ne (hw0 k0) (Ne.symm hx0)
          have hx1_pos : 0 < (w k1) 0 := by
            by_contra hnot; push Not at hnot
            have hx1_0 : (w k1) 0 = 0 := le_antisymm hnot (hw0 k1)
            have hy1 : (w k1) 1 = 0 := by
              simp only [det2, hx1_0, mul_zero, sub_zero] at hdet0
              exact (mul_eq_zero.mp hdet0).resolve_left hx0_pos.ne'
            exact hne k1 (ext2 hx1_0 hy1)
          refine ⟨(w k1) 0 / (w k0) 0, div_pos hx1_pos hx0_pos, ?_⟩
          apply ext2
          · simp [div_mul_cancel₀ _ hx0_pos.ne']
          · simp only [PiLp.smul_apply, smul_eq_mul]
            simp only [det2] at hdet0; field_simp [hx0_pos.ne']; linarith
      rcases hpos_scale with ⟨lam, hlam_pos, hw_eq⟩
      have hN3 : 3 ≤ N := by
        by_contra hlt; push Not at hlt
        have hN_eq : N = 2 := by omega
        subst hN_eq
        have hk0 : k = 0 := by omega
        subst hk0
        have harea0 : zonotopeArea w = det2 (w 0) (w 1) := by
          simp only [zonotopeArea, Fin.sum_univ_two]
          have hf0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by
            ext j; refine Fin.cases ?_ (fun r => Fin.cases ?_ (fun z => Fin.elim0 z) r) j <;> simp
          have hf1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by
            ext j; refine Fin.cases ?_ (fun r => Fin.cases ?_ (fun z => Fin.elim0 z) r) j <;> simp
          rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty, add_zero]
        have heq0 : det2 (w 0) (w 1) = 0 := hdet0
        linarith
      let M := N - 1
      have hM_lt : M < N := by omega
      have hM2 : 2 ≤ M := by omega
      have hkM : k < M := by omega
      let w' : Fin M → ℝ² := fun i =>
        if hi : i.val < k then w ⟨i.val, by omega⟩
        else if hi2 : i.val = k then w k0 + w k1
        else w ⟨i.val + 1, by omega⟩
      have hw'_0 : ∀ i : Fin M, 0 ≤ (w' i) 0 := fun i => by
        simp only [w']; split_ifs
        · exact hw0 _
        · simp only [PiLp.add_apply]; linarith [hw0 k0, hw0 k1]
        · exact hw0 _
      have hw'_sum : ∑ i : Fin M, w' i = ∑ i : Fin N, w i := by
        rw [sum_split_one w' hkM, sum_split_two w hk]
        have hmid : w' ⟨k, hkM⟩ = w k0 + w k1 := by simp [w']
        have hlo : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), w' i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), w i := by
          refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, by omega⟩, by simp [hj], Fin.ext rfl⟩
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [w', hi]
        have hhi : ∑ i ∈ Finset.univ.filter (fun i : Fin M => k < i.val), w' i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => k + 1 < i.val), w i := by
          refine Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
          · intro i₁ _ i₂ _ h
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val - 1, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have h1 : ¬ i.val < k := by omega
            have h2 : ¬ i.val = k := by omega
            simp [w', h1, h2]
        rw [hmid, hlo, hhi]
      have hw'_sum0 : 0 < ∑ i : Fin M, (w' i) 0 := by
        rw [← sum_coord0 w', hw'_sum, sum_coord0 w]; exact hsum0
      have hw'_ne : ∀ i : Fin M, w' i ≠ 0 := fun i => by
        simp only [w']; split_ifs
        · exact hne _
        · rw [hw_eq, show w k0 + lam • w k0 = (1 + lam) • w k0 by rw [add_smul, one_smul]]
          exact smul_ne_zero (by linarith) (hne k0)
        · exact hne _
      have hw'_det_nn : ∀ i j : Fin M, i < j → 0 ≤ det2 (w' i) (w' j) := by
        intro i j hij
        rw [Fin.lt_def] at hij
        simp only [w']
        split_ifs
        · exact hdet_nn _ _ (by rw [Fin.lt_def]; dsimp; omega)
        · rw [det2_add_right]
          exact add_nonneg (hdet_nn _ k0 (by rw [Fin.lt_def]; dsimp [k0]; omega))
            (hdet_nn _ k1 (by rw [Fin.lt_def]; dsimp [k1]; omega))
        · exact hdet_nn _ _ (by rw [Fin.lt_def]; dsimp; omega)
        · omega
        · omega
        · rw [det2_add_left]
          exact add_nonneg (hdet_nn k0 _ (by rw [Fin.lt_def]; dsimp [k0]; omega))
            (hdet_nn k1 _ (by rw [Fin.lt_def]; dsimp [k1]; omega))
        · omega
        · omega
        · exact hdet_nn _ _ (by rw [Fin.lt_def]; dsimp; omega)
      have hzon_eq : zonotope w' = zonotope w := by
        ext x
        constructor
        · rintro ⟨c, hc, rfl⟩
          let cN : Fin N → ℝ := fun j =>
            if hj : j.val < k then c ⟨j.val, by omega⟩
            else if j.val = k ∨ j.val = k + 1 then c ⟨k, hkM⟩
            else c ⟨j.val - 1, by omega⟩
          refine ⟨cN, fun j => by simp only [cN]; split_ifs <;> exact hc _, ?_⟩
          rw [sum_split_one (fun i => c i • w' i) hkM, sum_split_two (fun j => cN j • w j) hk]
          have hmid : c ⟨k, hkM⟩ • w' ⟨k, hkM⟩ = cN k0 • w k0 + cN k1 • w k1 := by
            have hc0 : cN k0 = c ⟨k, hkM⟩ := by simp [cN, k0]
            have hc1 : cN k1 = c ⟨k, hkM⟩ := by simp [cN, k1]
            have hwmid : w' ⟨k, hkM⟩ = w k0 + w k1 := by simp [w']
            rw [hc0, hc1, hwmid, smul_add]
          have hlo : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), c i • w' i =
              ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k), cN j • w j := by
            refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
            · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨⟨j.val, by omega⟩, by simp [hj], Fin.ext rfl⟩
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp [w', cN, hi]
          have hhi : ∑ i ∈ Finset.univ.filter (fun i : Fin M => k < i.val), c i • w' i =
              ∑ j ∈ Finset.univ.filter (fun j : Fin N => k + 1 < j.val), cN j • w j := by
            refine Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
            · intro i₁ _ i₂ _ h
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨⟨j.val - 1, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have h1 : ¬ i.val < k := by omega
              have h2 : ¬ i.val = k := by omega
              have h3 : ¬ i.val + 1 < k := by omega
              have h4 : ¬ (i.val + 1 = k ∨ i.val + 1 = k + 1) := by omega
              simp only [w', cN, h1, h2, h3, h4, dite_false, ite_false]
              have hsub : i.val + 1 - 1 = i.val := by omega
              have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin M) = i := Fin.ext hsub
              rw [hfin]
          rw [hmid, hlo, hhi]
        · rintro ⟨c, hc, rfl⟩
          let cmid : ℝ := (c k0 + lam * c k1) / (1 + lam)
          have hcmid : cmid ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by nlinarith [(hc k0).1, (hc k1).1]) (by linarith),
              (div_le_one (by linarith)).mpr (by nlinarith [(hc k0).2, (hc k1).2])⟩
          let cM : Fin M → ℝ := fun i =>
            if hi : i.val < k then c ⟨i.val, by omega⟩
            else if i.val = k then cmid
            else c ⟨i.val + 1, by omega⟩
          refine ⟨cM, fun i => by simp only [cM]; split_ifs; exact hc _; exact hcmid; exact hc _, ?_⟩
          rw [sum_split_one (fun i => cM i • w' i) hkM, sum_split_two (fun j => c j • w j) hk]
          have hmid : c k0 • w k0 + c k1 • w k1 = cM ⟨k, hkM⟩ • w' ⟨k, hkM⟩ := by
            have hcm : cM ⟨k, hkM⟩ = cmid := by simp [cM]
            have hwmid : w' ⟨k, hkM⟩ = w k0 + w k1 := by simp [w']
            rw [hcm, hwmid, hw_eq]
            apply ext2 <;>
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cmid]
              field_simp [(by linarith : 1 + lam ≠ 0)]
          have hlo : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k), c j • w j =
              ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), cM i • w' i := by
            symm
            refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
            · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨⟨j.val, by omega⟩, by simp [hj], Fin.ext rfl⟩
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp [w', cM, hi]
          have hhi : ∑ j ∈ Finset.univ.filter (fun j : Fin N => k + 1 < j.val), c j • w j =
              ∑ i ∈ Finset.univ.filter (fun i : Fin M => k < i.val), cM i • w' i := by
            symm
            refine Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
            · intro i₁ _ i₂ _ h
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨⟨j.val - 1, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have h1 : ¬ i.val < k := by omega
              have h2 : ¬ i.val = k := by omega
              simp [w', cM, h1, h2]
          rw [hmid, hlo, hhi]
      have harea_eq : zonotopeArea w' = zonotopeArea w := by
        let sufM : Fin M → ℝ² := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j), w' j
        let sufN : Fin N → ℝ² := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), w j
        have hrewM : zonotopeArea w' = ∑ i : Fin M, det2 (w' i) (sufM i) := by
          simp only [zonotopeArea, sufM, det2_sum_right]
        have hrewN : zonotopeArea w = ∑ i : Fin N, det2 (w i) (sufN i) := by
          simp only [zonotopeArea, sufN, det2_sum_right]
        have hsuf_lo : ∀ i : Fin M, i.val < k → sufM i = sufN ⟨i.val, by omega⟩ := by
          intro i hi
          have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val ≤ i.val), w' j) + sufM i =
              ∑ j : Fin M, w' j := by
            simp only [sufM]
            rw [← Finset.sum_union]
            · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, Fin.lt_def, iff_true]; omega
            · rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [Fin.lt_def] at h2; omega
          have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val ≤ i.val), w j) +
              sufN ⟨i.val, by omega⟩ = ∑ j : Fin N, w j := by
            simp only [sufN]
            rw [← Finset.sum_union]
            · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, Fin.lt_def, iff_true]; omega
            · rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [Fin.lt_def] at h2; dsimp at h2; omega
          have hpre : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val ≤ i.val), w' j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val ≤ i.val), w j := by
            refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
            · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨⟨j.val, by omega⟩, (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj⟩), Fin.ext rfl⟩
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hjk : j.val < k := by omega
              simp [w', hjk]
          rw [hpre] at h1
          exact add_left_cancel (h1.trans (hw'_sum.trans h2.symm))
        have hsuf_hi : ∀ i : Fin M, k ≤ i.val → sufM i = sufN ⟨i.val + 1, by omega⟩ := by
          intro i hi
          simp only [sufM, sufN]
          refine Finset.sum_bij (fun j _ => ⟨j.val + 1, by omega⟩) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj ⊢; omega
          · intro j₁ _ j₂ _ h
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
            have hmem : (⟨j.val - 1, by omega⟩ : Fin M) ∈
                Finset.univ.filter (fun j : Fin M => i < j) := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              rw [Fin.lt_def]; dsimp; omega
            exact ⟨⟨j.val - 1, by omega⟩, hmem, Fin.ext (by dsimp; omega)⟩
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
            have h1 : ¬ j.val < k := by omega
            have h2 : ¬ j.val = k := by omega
            simp [w', h1, h2]
        have hsuf_k0 : sufN k0 = w k1 + sufN k1 := by
          simp only [sufN]
          have hf : Finset.univ.filter (fun j : Fin N => k0 < j) =
              insert k1 (Finset.univ.filter (fun j : Fin N => k1 < j)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.lt_def, Fin.ext_iff, k0, k1]; omega
          rw [hf, Finset.sum_insert (by simp)]
        rw [hrewM, hrewN, sum_split_one (fun i => det2 (w' i) (sufM i)) hkM,
          sum_split_two (fun i => det2 (w i) (sufN i)) hk]
        have hmid : det2 (w' ⟨k, hkM⟩) (sufM ⟨k, hkM⟩) =
            det2 (w k0) (sufN k0) + det2 (w k1) (sufN k1) := by
          have hwmid : w' ⟨k, hkM⟩ = w k0 + w k1 := by simp [w']
          rw [hwmid, hsuf_hi ⟨k, hkM⟩ le_rfl, hsuf_k0, det2_add_left, det2_add_right,
            hdet0, zero_add]
        have hlo : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), det2 (w' i) (sufM i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), det2 (w i) (sufN i) := by
          refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, by omega⟩, by simp [hj], Fin.ext rfl⟩
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [hsuf_lo i hi]; simp [w', hi]
        have hhi : ∑ i ∈ Finset.univ.filter (fun i : Fin M => k < i.val), det2 (w' i) (sufM i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => k + 1 < i.val), det2 (w i) (sufN i) := by
          refine Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
          · intro i₁ _ i₂ _ h
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val - 1, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [hsuf_hi i (by omega)]
            have h1 : ¬ i.val < k := by omega
            have h2 : ¬ i.val = k := by omega
            simp [w', h1, h2]
        rw [hmid, hlo, hhi]
      rw [← hzon_eq, ← harea_eq]
      exact ih M hM_lt hM2 w' hw'_0 hw'_sum0 hw'_ne hw'_det_nn (harea_eq.symm ▸ harea) hp hq

/-! ### Section 6: Polygonal Approximation and Proof of `volume_lpSum_le` -/

private noncomputable def uDir (α : ℝ) : ℝ² := mk2 (Real.cos α) (Real.sin α)

private lemma norm_sq_eq_coords (x : ℝ²) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_uDir (α : ℝ) : ‖uDir α‖ = 1 := by
  have hsq : ‖uDir α‖ ^ 2 = 1 := by
    rw [norm_sq_eq_coords]; simp [uDir, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (uDir α)]

private lemma det2_uDir (α β : ℝ) : det2 (uDir α) (uDir β) = Real.sin (β - α) := by
  simp only [det2, uDir, mk2_zero, mk2_one, Real.sin_sub]; ring

private lemma norm_uDir_sub_le (α β : ℝ) : ‖uDir α - uDir β‖ ≤ |α - β| := by
  have hsq : ‖uDir α - uDir β‖ ^ 2 = (2 * |Real.sin ((α - β) / 2)|) ^ 2 := by
    rw [norm_sq_eq_coords]
    simp only [PiLp.sub_apply, uDir, mk2_zero, mk2_one]
    have hcos : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' ((α - β) / 2)
      have h1 : 2 * ((α - β) / 2) = α - β := by ring
      rw [h1] at h2
      linarith [Real.sin_sq_add_cos_sq ((α - β) / 2)]
    have hsub := Real.cos_sub α β
    have h1 := Real.sin_sq_add_cos_sq α
    have h2 := Real.sin_sq_add_cos_sq β
    rw [mul_pow, sq_abs]
    nlinarith
  have heq : ‖uDir α - uDir β‖ = 2 * |Real.sin ((α - β) / 2)| := by
    have hnn1 : 0 ≤ ‖uDir α - uDir β‖ := norm_nonneg _
    have hnn2 : 0 ≤ 2 * |Real.sin ((α - β) / 2)| := by positivity
    nlinarith
  rw [heq]
  have habs := Real.abs_sin_le_abs (x := (α - β) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
  linarith

private lemma uDir_combo {α β θ : ℝ} (hsin : Real.sin (β - α) ≠ 0) :
    uDir θ = (Real.sin (β - θ) / Real.sin (β - α)) • uDir α +
      (Real.sin (θ - α) / Real.sin (β - α)) • uDir β := by
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, uDir, mk2_zero]
    field_simp [hsin]
    simp only [Real.sin_sub]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, uDir, mk2_one]
    field_simp [hsin]
    simp only [Real.sin_sub]; ring

private lemma uDir_mid_sum (α δ : ℝ) :
    uDir (α - δ) + uDir (α + δ) = (2 * Real.cos δ) • uDir α := by
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, uDir, mk2_zero,
      Real.cos_sub, Real.cos_add]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, uDir, mk2_one,
      Real.sin_sub, Real.sin_add]; ring

private lemma sin_add_sin_div_le {α β θ δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    (hβα : β - α = δ) :
    (Real.sin (β - θ) + Real.sin (θ - α)) / Real.sin δ ≤ 1 / Real.cos (δ / 2) := by
  have hsum : Real.sin (β - θ) + Real.sin (θ - α) =
      2 * Real.sin (δ / 2) * Real.cos ((β + α - 2 * θ) / 2) := by
    rw [Real.sin_add_sin]
    have h1 : ((β - θ) + (θ - α)) / 2 = δ / 2 := by linarith
    have h2 : ((β - θ) - (θ - α)) / 2 = (β + α - 2 * θ) / 2 := by ring
    rw [h1, h2]
  have hsin_eq : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
    have := Real.sin_two_mul (δ / 2)
    have h1 : 2 * (δ / 2) = δ := by ring
    rwa [h1] at this
  have hs_pos : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc_pos : 0 < Real.cos (δ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [hsum, hsin_eq]
  have hcancel : 2 * Real.sin (δ / 2) * Real.cos ((β + α - 2 * θ) / 2) /
      (2 * Real.sin (δ / 2) * Real.cos (δ / 2)) =
      Real.cos ((β + α - 2 * θ) / 2) / Real.cos (δ / 2) := by
    field_simp [hs_pos.ne', hc_pos.ne']
  rw [hcancel]
  exact div_le_div_of_nonneg_right (Real.cos_le_one _) hc_pos.le

private lemma exists_angle_of_nonneg_y {x : ℝ²} (hx : x ≠ 0) (hy : 0 ≤ x 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, x = ‖x‖ • uDir θ := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := (norm_sq_eq_coords x).symm
  have hdiv_mem : x 0 / ‖x‖ ∈ Set.Icc (-1 : ℝ) 1 := by
    have habs : |x 0| ≤ ‖x‖ := by
      have : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg (x 1)]
      have h1 : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by simpa [sq_abs] using this
      nlinarith [abs_nonneg (x 0)]
    rw [Set.mem_Icc, le_div_iff₀ hnorm, div_le_iff₀ hnorm]
    rcases abs_le.mp habs with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  refine ⟨Real.arccos (x 0 / ‖x‖), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  apply ext2
  · simp only [PiLp.smul_apply, smul_eq_mul, uDir, mk2_zero,
      Real.cos_arccos hdiv_mem.1 hdiv_mem.2, mul_div_cancel₀ _ hnorm.ne']
  · simp only [PiLp.smul_apply, smul_eq_mul, uDir, mk2_one, Real.sin_arccos]
    have hsqrt : Real.sqrt (1 - (x 0 / ‖x‖) ^ 2) = x 1 / ‖x‖ := by
      have heq : 1 - (x 0 / ‖x‖) ^ 2 = (x 1 / ‖x‖) ^ 2 := by
        field_simp [hnorm.ne']; linarith
      rw [heq, Real.sqrt_sq (div_nonneg hy hnorm.le)]
    rw [hsqrt, mul_div_cancel₀ _ hnorm.ne']

private lemma det_nonneg_all_of_adj {N : ℕ} {w : Fin N → ℝ²}
    (hw0 : ∀ k, 0 ≤ (w k) 0) (hne : ∀ k, w k ≠ 0)
    (hadj : ∀ k : ℕ, (hk : k + 1 < N) → 0 ≤ det2 (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩))
    (hno_flip : ∀ k : ℕ, (hk : k + 1 < N) →
      (w ⟨k, by omega⟩) 0 = 0 → 0 < (w ⟨k, by omega⟩) 1 →
      (w ⟨k + 1, hk⟩) 0 = 0 → 0 ≤ (w ⟨k + 1, hk⟩) 1) :
    ∀ i j : Fin N, i < j → 0 ≤ det2 (w i) (w j) := by
  let sl : Fin N → ℝ := fun k => (w k) 1 / ‖w k‖
  have hnorm_pos : ∀ k, 0 < ‖w k‖ := fun k => norm_pos_iff.mpr (hne k)
  have hsl_step : ∀ k : ℕ, (hk : k + 1 < N) → sl ⟨k, by omega⟩ ≤ sl ⟨k + 1, hk⟩ := by
    intro k hk
    let u := w ⟨k, by omega⟩
    let v := w ⟨k + 1, hk⟩
    have hu0 : 0 ≤ u 0 := hw0 _
    have hv0 : 0 ≤ v 0 := hw0 _
    have hnu : 0 < ‖u‖ := hnorm_pos _
    have hnv : 0 < ‖v‖ := hnorm_pos _
    have hdet : 0 ≤ u 0 * v 1 - u 1 * v 0 := hadj k hk
    change u 1 / ‖u‖ ≤ v 1 / ‖v‖
    rw [div_le_div_iff₀ hnu hnv]
    have husq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_eq_coords u
    have hvsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := norm_sq_eq_coords v
    rcases le_total 0 (u 1) with hu1 | hu1 <;> rcases le_total 0 (v 1) with hv1 | hv1
    · have h1 : (u 1 * v 0) ^ 2 ≤ (u 0 * v 1) ^ 2 := by
        have hle : u 1 * v 0 ≤ u 0 * v 1 := by linarith
        nlinarith [mul_nonneg hu1 hv0, mul_nonneg hu0 hv1]
      have hsq : (u 1 * ‖v‖) ^ 2 ≤ (v 1 * ‖u‖) ^ 2 := by
        calc (u 1 * ‖v‖) ^ 2 = u 1 ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by rw [mul_pow, hvsq]
          _ ≤ v 1 ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by nlinarith
          _ = (v 1 * ‖u‖) ^ 2 := by rw [mul_pow, husq]
      nlinarith [mul_nonneg hu1 hnv.le, mul_nonneg hv1 hnu.le]
    · by_cases hu1z : u 1 = 0
      · by_cases hv1z : v 1 = 0
        · simp [hu1z, hv1z]
        · have hv1lt : v 1 < 0 := lt_of_le_of_ne hv1 hv1z
          have hu0z : u 0 = 0 := by nlinarith
          exact absurd (ext2 hu0z hu1z) (hne _)
      · have hu1gt : 0 < u 1 := lt_of_le_of_ne hu1 (Ne.symm hu1z)
        by_cases hv1z : v 1 = 0
        · have hv0z : v 0 = 0 := by nlinarith
          exact absurd (ext2 hv0z hv1z) (hne _)
        · have hv1lt : v 1 < 0 := lt_of_le_of_ne hv1 hv1z
          have hu0z : u 0 = 0 := by nlinarith
          have hv0z : v 0 = 0 := by nlinarith
          linarith [hno_flip k hk hu0z hu1gt hv0z]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hu1 hnv.le, mul_nonneg hv1 hnu.le]
    · have h1 : ((-v 1) * u 0) ^ 2 ≤ ((-u 1) * v 0) ^ 2 := by
        have hle : (-v 1) * u 0 ≤ (-u 1) * v 0 := by linarith
        nlinarith [mul_nonneg (neg_nonneg.mpr hv1) hu0, mul_nonneg (neg_nonneg.mpr hu1) hv0]
      have hsq : ((-v 1) * ‖u‖) ^ 2 ≤ ((-u 1) * ‖v‖) ^ 2 := by
        calc ((-v 1) * ‖u‖) ^ 2 = v 1 ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by rw [mul_pow, neg_sq, husq]
          _ ≤ u 1 ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by nlinarith
          _ = ((-u 1) * ‖v‖) ^ 2 := by rw [mul_pow, neg_sq, hvsq]
      nlinarith [mul_nonneg (neg_nonneg.mpr hv1) hnu.le, mul_nonneg (neg_nonneg.mpr hu1) hnv.le]
  have hsl_mono : ∀ i j : Fin N, i ≤ j → sl i ≤ sl j := by
    intro i j hij
    have hnat : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d < N), sl ⟨a, by omega⟩ ≤ sl ⟨a + d, ha⟩ := by
      intro d
      induction d with
      | zero => intro a ha; exact le_rfl
      | succ d ih =>
        intro a ha
        have h1 := ih a (by omega)
        have h2 := hsl_step (a + d) (by omega)
        have heq : (⟨a + d + 1, by omega⟩ : Fin N) = ⟨a + (d + 1), ha⟩ := Fin.ext (by dsimp; omega)
        rw [heq] at h2
        exact h1.trans h2
    have hle : i.val ≤ j.val := hij
    have h := hnat (j.val - i.val) i.val (by omega)
    have hi : (⟨i.val, by omega⟩ : Fin N) = i := Fin.ext rfl
    have hj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
    rwa [hi, hj] at h
  intro i j hij
  have hsl_le : sl i ≤ sl j := hsl_mono i j hij.le
  let u := w i; let v := w j
  have hu0 : 0 ≤ u 0 := hw0 i
  have hv0 : 0 ≤ v 0 := hw0 j
  have hnu : 0 < ‖u‖ := hnorm_pos i
  have hnv : 0 < ‖v‖ := hnorm_pos j
  have hmul : u 1 * ‖v‖ ≤ v 1 * ‖u‖ := (div_le_div_iff₀ hnu hnv).mp hsl_le
  have husq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_eq_coords u
  have hvsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := norm_sq_eq_coords v
  change 0 ≤ u 0 * v 1 - u 1 * v 0
  rcases le_total 0 (u 1) with hu1 | hu1 <;> rcases le_total 0 (v 1) with hv1 | hv1
  · have hsq : (u 1 * ‖v‖) ^ 2 ≤ (v 1 * ‖u‖) ^ 2 := by nlinarith [mul_nonneg hu1 hnv.le]
    have h1 : (u 1 * v 0) ^ 2 ≤ (u 0 * v 1) ^ 2 := by
      rw [mul_pow, mul_pow, husq, hvsq] at hsq; nlinarith
    nlinarith [mul_nonneg hu1 hv0, mul_nonneg hu0 hv1]
  · have hu10 : u 1 = 0 := by nlinarith [mul_nonneg hu1 hnv.le, mul_nonpos_of_nonpos_of_nonneg hv1 hnu.le]
    have hv10 : v 1 = 0 := by nlinarith [mul_nonneg hu1 hnv.le, mul_nonpos_of_nonpos_of_nonneg hv1 hnu.le]
    simp [hu10, hv10]
  · nlinarith
  · have hsq : ((-v 1) * ‖u‖) ^ 2 ≤ ((-u 1) * ‖v‖) ^ 2 := by
      nlinarith [mul_nonneg (neg_nonneg.mpr hv1) hnu.le]
    have h1 : ((-v 1) * u 0) ^ 2 ≤ ((-u 1) * v 0) ^ 2 := by
      rw [mul_pow, mul_pow, neg_sq, neg_sq, husq, hvsq] at hsq; nlinarith
    nlinarith [mul_nonneg (neg_nonneg.mpr hv1) hu0, mul_nonneg (neg_nonneg.mpr hu1) hv0]

private lemma sum_Ico_sub_telescope {α : Type*} [AddCommGroup α] (f : ℕ → α) :
    ∀ {a b : ℕ}, a ≤ b → ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih, sub_add_sub_cancel]

private lemma zonotopeArea_telescope {N : ℕ} (p : Fin (N + 1) → ℝ²)
    (hp_anti : p ⟨N, Nat.lt_succ_self N⟩ = -p ⟨0, Nat.zero_lt_succ N⟩) :
    let w : Fin N → ℝ² := fun k => p ⟨k.val, by omega⟩ - p ⟨k.val + 1, by omega⟩
    zonotopeArea w = ∑ k : Fin N, det2 (p ⟨k.val, by omega⟩) (p ⟨k.val + 1, by omega⟩) := by
  intro w
  let pf : ℕ → ℝ² := fun n => if h : n < N + 1 then p ⟨n, h⟩ else 0
  have htel : ∀ a b : ℕ, a ≤ b → b ≤ N →
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => a ≤ j.val ∧ j.val < b), w j = pf a - pf b := by
    intro a b hab hbN
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin N => a ≤ j.val ∧ j.val < b), w j =
        ∑ k ∈ Finset.Ico a b, (pf k - pf (k + 1)) := by
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.mpr hj
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk; rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
        exact ⟨⟨k, by omega⟩, by simp [h1, h2], rfl⟩
      · intro j hj
        have hlt1 : j.val < N + 1 := by omega
        have hlt2 : j.val + 1 < N + 1 := by omega
        simp only [w, pf, hlt1, hlt2, dite_true]
    rw [hbij, sum_Ico_sub_telescope pf hab]
  have hsuf : ∀ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), w j =
        p ⟨i.val + 1, by omega⟩ + p ⟨0, Nat.zero_lt_succ N⟩ := by
    intro i
    have hfilt : Finset.univ.filter (fun j : Fin N => i < j) =
        Finset.univ.filter (fun j : Fin N => i.val + 1 ≤ j.val ∧ j.val < N) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact ⟨fun h => ⟨h, j.isLt⟩, fun h => h.1⟩
    rw [hfilt, htel (i.val + 1) N (by omega) le_rfl]
    have h1 : i.val + 1 < N + 1 := by omega
    have h2 : N < N + 1 := Nat.lt_succ_self N
    simp only [pf, h1, h2, dite_true, hp_anti, sub_neg_eq_add]
  have hsum_w : ∑ i : Fin N, w i = p ⟨0, Nat.zero_lt_succ N⟩ + p ⟨0, Nat.zero_lt_succ N⟩ := by
    have hfilt : (Finset.univ : Finset (Fin N)) =
        Finset.univ.filter (fun j : Fin N => 0 ≤ j.val ∧ j.val < N) := by
      ext j; simp
    rw [hfilt, htel 0 N (Nat.zero_le N) le_rfl]
    have h1 : 0 < N + 1 := Nat.zero_lt_succ N
    have h2 : N < N + 1 := Nat.lt_succ_self N
    simp only [pf, h1, h2, dite_true, hp_anti, sub_neg_eq_add]
  have hrew : zonotopeArea w = ∑ i : Fin N, det2 (w i)
      (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), w j) := by
    simp only [zonotopeArea, det2_sum_right]
  rw [hrew]
  simp_rw [hsuf, det2_add_right]
  rw [Finset.sum_add_distrib, ← det2_sum_left, hsum_w, det2_add_left, det2_self, add_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [w, det2_sub_left, det2_self, sub_zero]

private noncomputable def radFn (K : Set ℝ²) (u : ℝ²) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ t • u ∈ K}

private lemma radFn_props {K : Set ℝ²} (hKc : IsCompact K)
    {r R : ℝ} (hr : 0 < r) (hrK : Metric.closedBall (0 : ℝ²) r ⊆ K)
    (hKR : K ⊆ Metric.closedBall (0 : ℝ²) R) {u : ℝ²} (hu : u ≠ 0) :
    r / ‖u‖ ≤ radFn K u ∧ radFn K u ≤ R / ‖u‖ ∧
    radFn K u • u ∈ K ∧ (∀ t, radFn K u < t → t • u ∉ K) := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • u ∈ K}
  have hmem_lo : r / ‖u‖ ∈ S := by
    refine ⟨div_nonneg hr.le hnu.le, hrK ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr.le hnu.le), div_mul_cancel₀ _ hnu.ne']
  have hbdd : BddAbove S := by
    refine ⟨R / ‖u‖, fun t ht => ?_⟩
    have hnorm : ‖t • u‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hKR ht.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hnorm
    exact (le_div_iff₀ hnu).mpr hnorm
  have hne : S.Nonempty := ⟨r / ‖u‖, hmem_lo⟩
  have hclosed : IsClosed S :=
    isClosed_Ici.inter (hKc.isClosed.preimage (continuous_id.smul continuous_const))
  have hmem_sup : radFn K u ∈ S := hclosed.csSup_mem hne hbdd
  refine ⟨le_csSup hbdd hmem_lo, csSup_le hne fun t ht => ?_, hmem_sup.2, fun t ht hmem => ?_⟩
  · have hnorm : ‖t • u‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hKR ht.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hnorm
    exact (le_div_iff₀ hnu).mpr hnorm
  · have ht0 : 0 ≤ t := (div_nonneg hr.le hnu.le).trans ((le_csSup hbdd hmem_lo).trans ht.le)
    exact not_lt.mpr (le_csSup hbdd ⟨ht0, hmem⟩) ht

private noncomputable def radAng (N k : ℕ) : ℝ :=
  (k : ℝ) * (Real.pi / N)

private noncomputable def radRho (K : Set ℝ²) (N k : ℕ) : ℝ :=
  radFn K (uDir (radAng N k))

private noncomputable def radPt (K : Set ℝ²) (N : ℕ) (k : Fin (N + 1)) : ℝ² :=
  radRho K N k.val • uDir (radAng N k.val)

private noncomputable def radEdge (K : Set ℝ²) (N : ℕ) (k : Fin N) : ℝ² :=
  radPt K N ⟨k.val, by omega⟩ - radPt K N ⟨k.val + 1, by omega⟩

private def radPoly (K : Set ℝ²) (N : ℕ) : Set ℝ² :=
  convexHull ℝ (Set.range (radPt K N) ∪ Set.range (fun k => -radPt K N k))

private lemma uDir_ne_zero (θ : ℝ) : uDir θ ≠ 0 := fun h => by
  have := norm_uDir θ; rw [h, norm_zero] at this; norm_num at this

private lemma radAng_sub_succ (N k : ℕ) :
    radAng N (k + 1) - radAng N k = Real.pi / N := by
  simp only [radAng, Nat.cast_add, Nat.cast_one]; ring

private lemma radPt_basic {K : Set ℝ²} (hKc : IsCompact K)
    (hsym : -K = K) (he0 : e0 ∈ K) (hx0_le : ∀ x ∈ K, |x 0| ≤ 1)
    {r R : ℝ} (hr : 0 < r) (hrK : Metric.closedBall (0 : ℝ²) r ⊆ K)
    (hKR : K ⊆ Metric.closedBall (0 : ℝ²) R) {N : ℕ} (hN3 : 3 ≤ N) :
    (∀ k : ℕ, r ≤ radRho K N k) ∧
    (∀ k : ℕ, radRho K N k ≤ R) ∧
    (∀ k : Fin (N + 1), radPt K N k ∈ K) ∧
    radPt K N ⟨0, Nat.zero_lt_succ N⟩ = e0 ∧
    radPt K N ⟨N, Nat.lt_succ_self N⟩ = -e0 ∧
    (∀ k : ℕ, (hk : k < N) → 0 < det2 (radPt K N ⟨k, by omega⟩) (radPt K N ⟨k + 1, by omega⟩)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hδ_pos : 0 < Real.pi / N := div_pos Real.pi_pos hN_pos
  have hδ_lt_pi : Real.pi / N < Real.pi := by
    rw [div_lt_iff₀ hN_pos]
    have h1N : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    nlinarith [Real.pi_pos]
  have hsinδ_pos : 0 < Real.sin (Real.pi / N) := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
  have hρ_lo : ∀ k : ℕ, r ≤ radRho K N k := fun k => by
    have h := (radFn_props hKc hr hrK hKR (uDir_ne_zero (radAng N k))).1
    simpa [radRho, norm_uDir] using h
  have hρ_hi : ∀ k : ℕ, radRho K N k ≤ R := fun k => by
    have h := (radFn_props hKc hr hrK hKR (uDir_ne_zero (radAng N k))).2.1
    simpa [radRho, norm_uDir] using h
  have hρ_pos : ∀ k : ℕ, 0 < radRho K N k := fun k => lt_of_lt_of_le hr (hρ_lo k)
  have hpt_mem : ∀ k : Fin (N + 1), radPt K N k ∈ K := fun k =>
    (radFn_props hKc hr hrK hKR (uDir_ne_zero (radAng N k.val))).2.2.1
  have hpt0 : radPt K N ⟨0, Nat.zero_lt_succ N⟩ = e0 := by
    have hu0 : uDir (radAng N 0) = e0 := by simp [radAng, uDir, e0]
    have hρ0 : radRho K N 0 = 1 := by
      apply le_antisymm
      · have hmem : radRho K N 0 • e0 ∈ K := by
          have h := (radFn_props hKc hr hrK hKR (uDir_ne_zero (radAng N 0))).2.2.1
          change radRho K N 0 • uDir (radAng N 0) ∈ K at h
          rwa [hu0] at h
        have hle := (abs_le.mp (hx0_le _ hmem)).2
        simpa [e0] using hle
      · by_contra hlt; push Not at hlt
        exact (radFn_props hKc hr hrK hKR (uDir_ne_zero (radAng N 0))).2.2.2 1 hlt
          (by simpa [hu0] using he0)
    simp [radPt, hu0, hρ0]
  have hptN : radPt K N ⟨N, Nat.lt_succ_self N⟩ = -e0 := by
    have hαN : radAng N N = Real.pi := by simp [radAng, mul_div_cancel₀ _ hN_pos.ne']
    have huN : uDir (radAng N N) = -e0 := by
      rw [hαN]; apply ext2 <;> simp [uDir, e0]
    have hne0 : -e0 ∈ K := by rw [← hsym]; simpa using he0
    have hρN : radRho K N N = 1 := by
      apply le_antisymm
      · have hmem : radRho K N N • (-e0) ∈ K := by
          have h := (radFn_props hKc hr hrK hKR (uDir_ne_zero (radAng N N))).2.2.1
          change radRho K N N • uDir (radAng N N) ∈ K at h
          rwa [huN] at h
        have hle := (abs_le.mp (hx0_le _ hmem)).1
        simp only [PiLp.smul_apply, PiLp.neg_apply, e0, mk2_zero, smul_eq_mul, mul_neg, mul_one] at hle
        linarith
      · by_contra hlt; push Not at hlt
        exact (radFn_props hKc hr hrK hKR (uDir_ne_zero (radAng N N))).2.2.2 1 hlt
          (by simpa [huN] using hne0)
    simp [radPt, huN, hρN]
  have hdet_pos : ∀ k : ℕ, (hk : k < N) →
      0 < det2 (radPt K N ⟨k, by omega⟩) (radPt K N ⟨k + 1, by omega⟩) := by
    intro k hk
    have heq : det2 (radPt K N ⟨k, by omega⟩) (radPt K N ⟨k + 1, by omega⟩) =
        radRho K N k * (radRho K N (k + 1) * Real.sin (Real.pi / N)) := by
      simp only [radPt, det2_smul_left, det2_smul_right, det2_uDir, radAng_sub_succ]; ring
    rw [heq]
    exact mul_pos (hρ_pos k) (mul_pos (hρ_pos (k + 1)) hsinδ_pos)
  exact ⟨hρ_lo, hρ_hi, hpt_mem, hpt0, hptN, hdet_pos⟩

private lemma radPt_x_mono {K : Set ℝ²} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hsym : -K = K) (he0 : e0 ∈ K) (hx0_le : ∀ x ∈ K, |x 0| ≤ 1)
    {r R : ℝ} (hr : 0 < r) (hrK : Metric.closedBall (0 : ℝ²) r ⊆ K)
    (hKR : K ⊆ Metric.closedBall (0 : ℝ²) R) {N : ℕ} (hN3 : 3 ≤ N)
    (k : ℕ) (hk : k < N) :
    (radPt K N ⟨k + 1, by omega⟩) 0 ≤ (radPt K N ⟨k, by omega⟩) 0 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hδ_pos : 0 < Real.pi / N := div_pos Real.pi_pos hN_pos
  have hδ_lt_pi : Real.pi / N < Real.pi := by
    rw [div_lt_iff₀ hN_pos]
    have h1N : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    nlinarith [Real.pi_pos]
  have hsinδ_pos : 0 < Real.sin (Real.pi / N) := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
  rcases radPt_basic hKc hsym he0 hx0_le hr hrK hKR hN3 with
    ⟨hρ_lo, _, hpt_mem, hpt0, hptN, _⟩
  have hρ_pos : ∀ j : ℕ, 0 < radRho K N j := fun j => lt_of_lt_of_le hr (hρ_lo j)
  by_cases hk0 : k = 0
  · subst hk0
    rw [hpt0]
    simpa [e0] using (abs_le.mp (hx0_le _ (hpt_mem ⟨1, by omega⟩))).2
  · by_cases hkN : k + 1 = N
    · have heq : (⟨k + 1, by omega⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hkN
      rw [heq, hptN]
      have hle := (abs_le.mp (hx0_le _ (hpt_mem ⟨k, by omega⟩))).1
      simpa [e0] using hle
    · have hαk_pos : 0 < radAng N k := mul_pos (Nat.cast_pos.mpr (by omega)) hδ_pos
      have hαk1_lt : radAng N (k + 1) < Real.pi := by
        have hlt : ((k + 1 : ℕ) : ℝ) < N := by exact_mod_cast (by omega : k + 1 < N)
        calc radAng N (k + 1) = ((k + 1 : ℕ) : ℝ) * (Real.pi / N) := rfl
          _ < N * (Real.pi / N) := mul_lt_mul_of_pos_right hlt hδ_pos
          _ = Real.pi := mul_div_cancel₀ _ hN_pos.ne'
      have hαk_lt : radAng N k < radAng N (k + 1) := by
        linarith [radAng_sub_succ N k]
      rcases lt_or_ge 0 (Real.cos (radAng N k)) with hck_pos | hck_le
      · rcases lt_or_ge 0 (Real.cos (radAng N (k + 1))) with hck1_pos | hck1_le
        · have hs1 : 0 < Real.sin (radAng N (k + 1)) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) hαk1_lt
          have hcombo := uDir_combo (α := 0) (β := radAng N (k + 1)) (θ := radAng N k)
            (by simpa using hs1.ne')
          simp only [sub_zero] at hcombo
          set s1 := Real.sin (radAng N (k + 1) - radAng N k) / Real.sin (radAng N (k + 1))
          set s2 := Real.sin (radAng N k) / Real.sin (radAng N (k + 1))
          have hs1_pos : 0 < s1 := div_pos (by rw [radAng_sub_succ]; exact hsinδ_pos) hs1
          have hs2_nn : 0 ≤ s2 :=
            div_nonneg (Real.sin_pos_of_pos_of_lt_pi hαk_pos (by linarith)).le hs1.le
          have hden_pos : 0 < s1 + s2 / radRho K N (k + 1) := by
            linarith [div_nonneg hs2_nn (hρ_pos (k + 1)).le]
          let qpt : ℝ² := (s1 / (s1 + s2 / radRho K N (k + 1))) • e0 +
            ((s2 / radRho K N (k + 1)) / (s1 + s2 / radRho K N (k + 1))) •
              radPt K N ⟨k + 1, by omega⟩
          have hq_mem : qpt ∈ K := hK he0 (hpt_mem ⟨k + 1, by omega⟩)
            (a := s1 / (s1 + s2 / radRho K N (k + 1)))
            (b := (s2 / radRho K N (k + 1)) / (s1 + s2 / radRho K N (k + 1)))
            (div_nonneg hs1_pos.le hden_pos.le)
            (div_nonneg (div_nonneg hs2_nn (hρ_pos (k + 1)).le) hden_pos.le)
            (by field_simp [hden_pos.ne'])
          have hq_eq : qpt = (1 / (s1 + s2 / radRho K N (k + 1))) • uDir (radAng N k) := by
            have hu0 : uDir 0 = e0 := by simp [uDir, e0]
            rw [hcombo, hu0]
            simp only [qpt, radPt, smul_add, smul_smul]
            congr 1
            · congr 1; ring
            · congr 1; field_simp [(hρ_pos (k + 1)).ne', hden_pos.ne']
          have hle_ρ : 1 / (s1 + s2 / radRho K N (k + 1)) ≤ radRho K N k := by
            by_contra hlt; push Not at hlt
            exact (radFn_props hKc hr hrK hKR (uDir_ne_zero (radAng N k))).2.2.2 _ hlt
              (hq_eq ▸ hq_mem)
          have hq0_ge : (radPt K N ⟨k + 1, by omega⟩) 0 ≤ qpt 0 := by
            have hle1 : (radPt K N ⟨k + 1, by omega⟩) 0 ≤ 1 :=
              (abs_le.mp (hx0_le _ (hpt_mem ⟨k + 1, by omega⟩))).2
            simp only [qpt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0, mk2_zero, mul_one]
            have h1 : s1 / (s1 + s2 / radRho K N (k + 1)) +
                (s2 / radRho K N (k + 1)) / (s1 + s2 / radRho K N (k + 1)) = 1 := by
              field_simp [hden_pos.ne']
            nlinarith [div_nonneg hs1_pos.le hden_pos.le]
          have hq0_le : qpt 0 ≤ (radPt K N ⟨k, by omega⟩) 0 := by
            rw [hq_eq]
            simp only [radPt, PiLp.smul_apply, smul_eq_mul, uDir, mk2_zero]
            exact mul_le_mul_of_nonneg_right hle_ρ hck_pos.le
          linarith
        · simp only [radPt, PiLp.smul_apply, smul_eq_mul, uDir, mk2_zero]
          have h1 : radRho K N (k + 1) * Real.cos (radAng N (k + 1)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (hρ_pos (k + 1)).le hck1_le
          have h2 : 0 ≤ radRho K N k * Real.cos (radAng N k) :=
            mul_nonneg (hρ_pos k).le hck_pos.le
          linarith
      · have hck1_neg : Real.cos (radAng N (k + 1)) < 0 := by
          have hlt : Real.cos (radAng N (k + 1)) < Real.cos (radAng N k) :=
            Real.strictAntiOn_cos ⟨hαk_pos.le, by linarith⟩ ⟨by linarith, hαk1_lt.le⟩ hαk_lt
          linarith
        have hs1 : 0 < Real.sin (Real.pi - radAng N k) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hcombo := uDir_combo (α := radAng N k) (β := Real.pi) (θ := radAng N (k + 1)) hs1.ne'
        set s1 := Real.sin (Real.pi - radAng N (k + 1)) / Real.sin (Real.pi - radAng N k)
        set s2 := Real.sin (radAng N (k + 1) - radAng N k) / Real.sin (Real.pi - radAng N k)
        have hs1_nn : 0 ≤ s1 :=
          div_nonneg (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le hs1.le
        have hs2_pos : 0 < s2 := div_pos (by rw [radAng_sub_succ]; exact hsinδ_pos) hs1
        have hden_pos : 0 < s1 / radRho K N k + s2 := by
          linarith [div_nonneg hs1_nn (hρ_pos k).le]
        have hne0 : -e0 ∈ K := by rw [← hsym]; simpa using he0
        let qpt : ℝ² := ((s1 / radRho K N k) / (s1 / radRho K N k + s2)) •
            radPt K N ⟨k, by omega⟩ +
          (s2 / (s1 / radRho K N k + s2)) • (-e0)
        have hq_mem : qpt ∈ K := hK (hpt_mem ⟨k, by omega⟩) hne0
          (a := (s1 / radRho K N k) / (s1 / radRho K N k + s2))
          (b := s2 / (s1 / radRho K N k + s2))
          (div_nonneg (div_nonneg hs1_nn (hρ_pos k).le) hden_pos.le)
          (div_nonneg hs2_pos.le hden_pos.le) (by field_simp [hden_pos.ne'])
        have hq_eq : qpt = (1 / (s1 / radRho K N k + s2)) • uDir (radAng N (k + 1)) := by
          have hupi : uDir Real.pi = -e0 := by apply ext2 <;> simp [uDir, e0]
          rw [hcombo, hupi]
          simp only [qpt, radPt, smul_add, smul_smul]
          congr 1
          · congr 1; field_simp [(hρ_pos k).ne', hden_pos.ne']
          · congr 1; ring
        have hle_ρ : 1 / (s1 / radRho K N k + s2) ≤ radRho K N (k + 1) := by
          by_contra hlt; push Not at hlt
          exact (radFn_props hKc hr hrK hKR (uDir_ne_zero (radAng N (k + 1)))).2.2.2 _ hlt
            (hq_eq ▸ hq_mem)
        have hq0_le : qpt 0 ≤ (radPt K N ⟨k, by omega⟩) 0 := by
          have hge1 : -1 ≤ (radPt K N ⟨k, by omega⟩) 0 :=
            (abs_le.mp (hx0_le _ (hpt_mem ⟨k, by omega⟩))).1
          simp only [qpt, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
            e0, mk2_zero, mul_neg, mul_one]
          have h1 : (s1 / radRho K N k) / (s1 / radRho K N k + s2) +
              s2 / (s1 / radRho K N k + s2) = 1 := by
            field_simp [hden_pos.ne']
          nlinarith [div_nonneg hs2_pos.le hden_pos.le]
        have hpt1_le : (radPt K N ⟨k + 1, by omega⟩) 0 ≤ qpt 0 := by
          rw [hq_eq]
          simp only [radPt, PiLp.smul_apply, smul_eq_mul, uDir, mk2_zero]
          nlinarith
        linarith

private lemma radEdge_props {K : Set ℝ²} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hsym : -K = K) (he0 : e0 ∈ K) (hx0_le : ∀ x ∈ K, |x 0| ≤ 1)
    {r R : ℝ} (hr : 0 < r) (hrK : Metric.closedBall (0 : ℝ²) r ⊆ K)
    (hKR : K ⊆ Metric.closedBall (0 : ℝ²) R) {N : ℕ} (hN3 : 3 ≤ N) :
    (∀ k : Fin N, 0 ≤ (radEdge K N k) 0) ∧
    (∀ k : Fin N, radEdge K N k ≠ 0) ∧
    0 < ∑ k : Fin N, (radEdge K N k) 0 ∧
    (∀ i j : Fin N, i < j → 0 ≤ det2 (radEdge K N i) (radEdge K N j)) ∧
    zonotopeArea (radEdge K N) =
      ∑ k : Fin N, det2 (radPt K N ⟨k.val, by omega⟩) (radPt K N ⟨k.val + 1, by omega⟩) ∧
    0 < zonotopeArea (radEdge K N) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let δ : ℝ := Real.pi / N
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hN_pos
  have hδ_lt_half : δ < Real.pi / 2 := by
    have h2N : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
    rw [div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hsinδ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  rcases radPt_basic hKc hsym he0 hx0_le hr hrK hKR hN3 with
    ⟨hρ_lo, _, hpt_mem, hpt0, hptN, hdet_pt_pos⟩
  have hρ_pos : ∀ j : ℕ, 0 < radRho K N j := fun j => lt_of_lt_of_le hr (hρ_lo j)
  have hw0 : ∀ k : Fin N, 0 ≤ (radEdge K N k) 0 := fun k => by
    simp only [radEdge, PiLp.sub_apply]
    linarith [radPt_x_mono hK hKc hsym he0 hx0_le hr hrK hKR hN3 k.val k.isLt]
  have hw_ne : ∀ k : Fin N, radEdge K N k ≠ 0 := fun k h0 => by
    have heq : radPt K N ⟨k.val, by omega⟩ = radPt K N ⟨k.val + 1, by omega⟩ := sub_eq_zero.mp h0
    have hpos := hdet_pt_pos k.val k.isLt
    rw [heq, det2_self] at hpos; linarith
  have hw_sum0 : 0 < ∑ k : Fin N, (radEdge K N k) 0 := by
    rw [← sum_coord0]
    have hsum_w : ∑ k : Fin N, radEdge K N k = 2 • e0 := by
      let pf : ℕ → ℝ² := fun n => if h : n < N + 1 then radPt K N ⟨n, h⟩ else 0
      have hbij : ∑ k : Fin N, radEdge K N k = ∑ k ∈ Finset.Ico 0 N, (pf k - pf (k + 1)) := by
        refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, k.isLt⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro n hn; exact ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩, Finset.mem_univ _, rfl⟩
        · intro k _
          have h1 : k.val < N + 1 := by omega
          have h2 : k.val + 1 < N + 1 := by omega
          simp only [radEdge, pf, h1, h2, dite_true]
      rw [hbij, sum_Ico_sub_telescope pf (Nat.zero_le N)]
      have h1 : 0 < N + 1 := Nat.zero_lt_succ N
      have h2 : N < N + 1 := Nat.lt_succ_self N
      simp only [pf, h1, h2, dite_true, hpt0, hptN, sub_neg_eq_add, two_smul]
    rw [hsum_w]; simp [e0]
  have hw_adj : ∀ k : ℕ, (hk : k + 1 < N) →
      0 ≤ det2 (radEdge K N ⟨k, by omega⟩) (radEdge K N ⟨k + 1, hk⟩) := by
    intro k hk
    let c1 := 1 / radRho K N k
    let c2 := 1 / radRho K N (k + 2)
    have hc1 : 0 < c1 := one_div_pos.mpr (hρ_pos k)
    have hc2 : 0 < c2 := one_div_pos.mpr (hρ_pos (k + 2))
    have hsumc : 0 < c1 + c2 := by linarith
    let qpt : ℝ² := (c1 / (c1 + c2)) • radPt K N ⟨k, by omega⟩ +
      (c2 / (c1 + c2)) • radPt K N ⟨k + 2, by omega⟩
    have hq_mem : qpt ∈ K := hK (hpt_mem ⟨k, by omega⟩) (hpt_mem ⟨k + 2, by omega⟩)
      (a := c1 / (c1 + c2)) (b := c2 / (c1 + c2))
      (div_nonneg hc1.le hsumc.le) (div_nonneg hc2.le hsumc.le) (by field_simp [hsumc.ne'])
    have hq_eq : qpt = (2 * Real.cos δ / (c1 + c2)) • uDir (radAng N (k + 1)) := by
      have hmid : uDir (radAng N k) + uDir (radAng N (k + 2)) =
          (2 * Real.cos δ) • uDir (radAng N (k + 1)) := by
        have h1 : radAng N k = radAng N (k + 1) - δ := by linarith [radAng_sub_succ N k]
        have h2 : radAng N (k + 2) = radAng N (k + 1) + δ := by linarith [radAng_sub_succ N (k + 1)]
        rw [h1, h2]
        apply ext2
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, uDir, mk2_zero,
            Real.cos_sub, Real.cos_add]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, uDir, mk2_one,
            Real.sin_sub, Real.sin_add]; ring
      have h1 : (c1 / (c1 + c2)) • radPt K N ⟨k, by omega⟩ =
          (1 / (c1 + c2)) • uDir (radAng N k) := by
        simp only [radPt, smul_smul, c1]; congr 1; field_simp [(hρ_pos k).ne', hsumc.ne']
      have h2 : (c2 / (c1 + c2)) • radPt K N ⟨k + 2, by omega⟩ =
          (1 / (c1 + c2)) • uDir (radAng N (k + 2)) := by
        simp only [radPt, smul_smul, c2]; congr 1; field_simp [(hρ_pos (k + 2)).ne', hsumc.ne']
      simp only [qpt, h1, h2, ← smul_add, hmid, smul_smul]; congr 1; ring
    have hle_ρ : 2 * Real.cos δ / (c1 + c2) ≤ radRho K N (k + 1) := by
      by_contra hlt; push Not at hlt
      exact (radFn_props hKc hr hrK hKR (uDir_ne_zero (radAng N (k + 1)))).2.2.2 _ hlt
        (hq_eq ▸ hq_mem)
    have hkey : 0 ≤ radRho K N (k + 1) * (radRho K N k + radRho K N (k + 2)) -
        2 * Real.cos δ * (radRho K N k * radRho K N (k + 2)) := by
      have hmul := mul_le_mul_of_nonneg_right hle_ρ
        (mul_pos (mul_pos (hρ_pos k) (hρ_pos (k + 2))) hsumc).le
      have hsum_eq : (radRho K N k * radRho K N (k + 2)) * (c1 + c2) =
          radRho K N k + radRho K N (k + 2) := by
        simp only [c1, c2]; field_simp [(hρ_pos k).ne', (hρ_pos (k + 2)).ne']; ring
      have hlhs : 2 * Real.cos δ / (c1 + c2) * (radRho K N k * radRho K N (k + 2) * (c1 + c2)) =
          2 * Real.cos δ * (radRho K N k * radRho K N (k + 2)) := by field_simp [hsumc.ne']
      rw [hlhs, ← mul_assoc, mul_comm (radRho K N (k + 1)), mul_assoc, hsum_eq] at hmul
      linarith
    have hdet_eq : det2 (radEdge K N ⟨k, by omega⟩) (radEdge K N ⟨k + 1, hk⟩) =
        Real.sin δ * (radRho K N (k + 1) * (radRho K N k + radRho K N (k + 2)) -
          2 * Real.cos δ * (radRho K N k * radRho K N (k + 2))) := by
      simp only [radEdge, det2_sub_left, det2_sub_right, det2_self, sub_zero]
      simp only [radPt, det2_smul_left, det2_smul_right, det2_uDir]
      have hs1 : radAng N (k + 1) - radAng N k = δ := radAng_sub_succ N k
      have hs2 : radAng N (k + 2) - radAng N (k + 1) = δ := radAng_sub_succ N (k + 1)
      have hs3 : radAng N (k + 2) - radAng N k = 2 * δ := by linarith
      rw [hs1, hs2, hs3, Real.sin_two_mul]; ring
    rw [hdet_eq]
    exact mul_nonneg hsinδ_pos.le hkey
  have hw_no_flip : ∀ k : ℕ, (hk : k + 1 < N) →
      (radEdge K N ⟨k, by omega⟩) 0 = 0 → 0 < (radEdge K N ⟨k, by omega⟩) 1 →
      (radEdge K N ⟨k + 1, hk⟩) 0 = 0 → 0 ≤ (radEdge K N ⟨k + 1, hk⟩) 1 := by
    intro k hk hwx0 hwy0 hwx1
    have hpx_eq0 : (radPt K N ⟨k, by omega⟩) 0 = (radPt K N ⟨k + 1, by omega⟩) 0 := by
      simp only [radEdge, PiLp.sub_apply] at hwx0; linarith
    have hpx_eq1 : (radPt K N ⟨k + 1, by omega⟩) 0 = (radPt K N ⟨k + 2, by omega⟩) 0 := by
      simp only [radEdge, PiLp.sub_apply] at hwx1; linarith
    have hdet0 := hdet_pt_pos k (by omega)
    have hdet1 := hdet_pt_pos (k + 1) hk
    simp only [det2, hpx_eq0] at hdet0
    simp only [radEdge, PiLp.sub_apply] at hwy0
    have hpx_neg : (radPt K N ⟨k + 1, by omega⟩) 0 < 0 := by nlinarith
    simp only [det2, hpx_eq1] at hdet1
    simp only [radEdge, PiLp.sub_apply]
    nlinarith
  have hw_det_nn : ∀ i j : Fin N, i < j → 0 ≤ det2 (radEdge K N i) (radEdge K N j) :=
    det_nonneg_all_of_adj hw0 hw_ne hw_adj hw_no_flip
  have harea_eq : zonotopeArea (radEdge K N) =
      ∑ k : Fin N, det2 (radPt K N ⟨k.val, by omega⟩) (radPt K N ⟨k.val + 1, by omega⟩) := by
    have hweq : radEdge K N =
        fun k : Fin N => radPt K N ⟨k.val, by omega⟩ - radPt K N ⟨k.val + 1, by omega⟩ := rfl
    rw [hweq]
    exact zonotopeArea_telescope (radPt K N) (by rw [hpt0, hptN])
  have harea_pos : 0 < zonotopeArea (radEdge K N) := by
    rw [harea_eq]
    exact Finset.sum_pos (fun k _ => hdet_pt_pos k.val k.isLt) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact ⟨hw0, hw_ne, hw_sum0, hw_det_nn, harea_eq, harea_pos⟩

private lemma radPoly_inclusions {K : Set ℝ²} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hsym : -K = K) (he0 : e0 ∈ K) (hx0_le : ∀ x ∈ K, |x 0| ≤ 1)
    {r R : ℝ} (hr : 0 < r) (hrK : Metric.closedBall (0 : ℝ²) r ⊆ K)
    (hKR : K ⊆ Metric.closedBall (0 : ℝ²) R) {N : ℕ} (hN3 : 3 ≤ N)
    {ε : ℝ} (hε1 : ε < 1)
    (hN_bound : (1 - ε) * (1 + R * Real.pi / ((N : ℝ) * r)) ≤
      Real.cos (Real.pi / (2 * (N : ℝ)))) :
    -radPoly K N = radPoly K N ∧
    radPoly K N ⊆ K ∧
    e0 ∈ radPoly K N ∧
    e0 +ᵥ radPoly K N ⊆ zonotope (radEdge K N) ∧
    (1 - ε) • K ⊆ radPoly K N := by
  have hR : 0 < R := by
    have hmem : e0 ∈ Metric.closedBall (0 : ℝ²) R := hKR he0
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have : ‖e0‖ = 1 := by simpa [uDir, e0] using norm_uDir 0
    linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let δ : ℝ := Real.pi / N
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hN_pos
  have hδ_lt_pi : δ < Real.pi := by
    rw [div_lt_iff₀ hN_pos]
    have h1N : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    nlinarith [Real.pi_pos]
  have hsinδ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
  rcases radPt_basic hKc hsym he0 hx0_le hr hrK hKR hN3 with
    ⟨hρ_lo, _, hpt_mem, hpt0, hptN, _⟩
  have hρ_pos : ∀ j : ℕ, 0 < radRho K N j := fun j => lt_of_lt_of_le hr (hρ_lo j)
  let V : Set ℝ² := Set.range (radPt K N) ∪ Set.range (fun k => -radPt K N k)
  have hPN_sym : -radPoly K N = radPoly K N := by
    have hV_sym : -V = V := by
      ext y; simp only [V, Set.mem_neg, Set.mem_union, Set.mem_range]
      constructor
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · exact Or.inr ⟨k, by rw [hk, neg_neg]⟩
        · exact Or.inl ⟨k, neg_inj.mp hk⟩
      · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · exact Or.inr ⟨k, rfl⟩
        · exact Or.inl ⟨k, (neg_neg _).symm⟩
    have hneg_ch : -convexHull ℝ V = convexHull ℝ (-V) := by
      have h := LinearMap.image_convexHull (-LinearMap.id : ℝ² →ₗ[ℝ] ℝ²) V
      have himg : ∀ S : Set ℝ², (-LinearMap.id : ℝ² →ₗ[ℝ] ℝ²) '' S = -S := fun S => by
        ext y; simp only [Set.mem_image, LinearMap.neg_apply, LinearMap.id_apply, Set.mem_neg]
        exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, neg_neg]; exact hx, fun hy => ⟨-y, hy, neg_neg y⟩⟩
      rw [himg, himg] at h; exact h
    change -convexHull ℝ V = convexHull ℝ V
    rw [hneg_ch, hV_sym]
  have hPN_sub_K : radPoly K N ⊆ K := by
    refine convexHull_min ?_ hK
    rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact hpt_mem k
    · exact (Set.ext_iff.mp hsym (-radPt K N k)).mp (Set.mem_neg.mpr (by simpa using hpt_mem k))
  have he0_mem_PN : e0 ∈ radPoly K N :=
    subset_convexHull ℝ V (Or.inl ⟨⟨0, Nat.zero_lt_succ N⟩, hpt0⟩)
  have h0_mem_PN : (0 : ℝ²) ∈ radPoly K N := by
    have hne0 : -e0 ∈ radPoly K N :=
      subset_convexHull ℝ V (Or.inl ⟨⟨N, Nat.lt_succ_self N⟩, hptN⟩)
    have hmid : (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • (-e0) ∈ radPoly K N :=
      convex_convexHull ℝ V he0_mem_PN hne0 (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
    have h0eq : (0 : ℝ²) = (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • (-e0) := by
      apply ext2 <;> simp [e0]
    exact h0eq ▸ hmid
  have hPN_sub_zon : e0 +ᵥ radPoly K N ⊆ zonotope (radEdge K N) := by
    have hconv_z := convex_zonotope (radEdge K N)
    have hsub : ∀ x ∈ radPoly K N, e0 + x ∈ zonotope (radEdge K N) := by
      have hpre_conv : Convex ℝ {x : ℝ² | e0 + x ∈ zonotope (radEdge K N)} := by
        intro x hx y hy a b ha hb hab
        have hcomb := hconv_z hx hy ha hb hab
        have heq : e0 + (a • x + b • y) = a • (e0 + x) + b • (e0 + y) := by
          apply ext2 <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc e0 _ + (a * x _ + b * y _) = (a + b) * e0 _ + (a * x _ + b * y _) := by
                    rw [hab, one_mul]
              _ = a * (e0 _ + x _) + b * (e0 _ + y _) := by ring
        change e0 + (a • x + b • y) ∈ zonotope (radEdge K N)
        exact heq ▸ hcomb
      refine convexHull_min ?_ hpre_conv
      let pf : ℕ → ℝ² := fun n => if h : n < N + 1 then radPt K N ⟨n, h⟩ else 0
      have htel : ∀ a b : ℕ, a ≤ b → b ≤ N →
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => a ≤ j.val ∧ j.val < b), radEdge K N j =
            pf a - pf b := by
        intro a b hab hbN
        have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin N => a ≤ j.val ∧ j.val < b),
            radEdge K N j = ∑ k ∈ Finset.Ico a b, (pf k - pf (k + 1)) := by
          refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro m hm; rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
            exact ⟨⟨m, by omega⟩, by simp [h1, h2], rfl⟩
          · intro j _
            have h1 : j.val < N + 1 := by omega
            have h2 : j.val + 1 < N + 1 := by omega
            simp only [radEdge, pf, h1, h2, dite_true]
        rw [hbij, sum_Ico_sub_telescope pf hab]
      rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · let c : Fin N → ℝ := fun j => if k.val ≤ j.val then 1 else 0
        refine ⟨c, fun j => by simp only [c]; split_ifs <;> norm_num, ?_⟩
        have hsum : ∑ j : Fin N, c j • radEdge K N j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin N => k.val ≤ j.val ∧ j.val < N),
              radEdge K N j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [c, j.isLt, and_true]; split_ifs <;> simp
        rw [hsum, htel k.val N (by omega) le_rfl]
        have h1 : k.val < N + 1 := k.isLt
        have h2 : N < N + 1 := Nat.lt_succ_self N
        simp only [pf, h1, h2, dite_true, hptN, sub_neg_eq_add, add_comm]
      · let c : Fin N → ℝ := fun j => if j.val < k.val then 1 else 0
        refine ⟨c, fun j => by simp only [c]; split_ifs <;> norm_num, ?_⟩
        have hsum : ∑ j : Fin N, c j • radEdge K N j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin N => 0 ≤ j.val ∧ j.val < k.val),
              radEdge K N j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [c, Nat.zero_le, true_and]; split_ifs <;> simp
        rw [hsum, htel 0 k.val (Nat.zero_le _) (by omega)]
        have h1 : 0 < N + 1 := Nat.zero_lt_succ N
        have h2 : k.val < N + 1 := k.isLt
        simp only [pf, h1, h2, dite_true, hpt0, sub_eq_add_neg]
    rintro _ ⟨x, hx, rfl⟩
    exact hsub x hx
  have hK_sub_PN : (1 - ε) • K ⊆ radPoly K N := by
    have hpos_y : ∀ x ∈ K, 0 ≤ x 1 → (1 - ε) • x ∈ radPoly K N := by
      intro x hx hy
      by_cases hx0 : x = 0
      · simpa [hx0] using h0_mem_PN
      · rcases exists_angle_of_nonneg_y hx0 hy with ⟨θ, ⟨hθ0, hθpi⟩, hx_eq⟩
        have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx
        let k : ℕ := min (N - 1) (Nat.floor (θ / δ))
        have hkN : k < N := lt_of_le_of_lt (min_le_left _ _) (by omega)
        have hθ_lo : radAng N k ≤ θ := by
          have hk_le : k ≤ Nat.floor (θ / δ) := min_le_right _ _
          have h1 : (k : ℝ) ≤ θ / δ :=
            (Nat.cast_le.mpr hk_le).trans (Nat.floor_le (div_nonneg hθ0 hδ_pos.le))
          exact (le_div_iff₀ hδ_pos).mp h1
        have hθ_hi : θ ≤ radAng N (k + 1) := by
          by_cases hcap : Nat.floor (θ / δ) ≤ N - 1
          · have hk_eq : k = Nat.floor (θ / δ) := min_eq_right hcap
            have hlt : θ / δ < (k : ℝ) + 1 := by rw [hk_eq]; exact Nat.lt_floor_add_one _
            have hle : θ / δ ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
            exact (div_le_iff₀ hδ_pos).mp hle
          · push Not at hcap
            have hk_eq : k = N - 1 := min_eq_left (by omega)
            have hk1 : k + 1 = N := by omega
            rw [hk1]; simp only [radAng, mul_div_cancel₀ _ hN_pos.ne']; exact hθpi
        have hsub_eq : radAng N (k + 1) - radAng N k = δ := radAng_sub_succ N k
        have hcombo := uDir_combo (α := radAng N k) (β := radAng N (k + 1)) (θ := θ)
          (by rw [hsub_eq]; exact hsinδ_pos.ne')
        rw [hsub_eq] at hcombo
        set s1 := Real.sin (radAng N (k + 1) - θ) / Real.sin δ
        set s2 := Real.sin (θ - radAng N k) / Real.sin δ
        have hs1_nn : 0 ≤ s1 :=
          div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsinδ_pos.le
        have hs2_nn : 0 ≤ s2 :=
          div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsinδ_pos.le
        have hs_sum : s1 + s2 ≤ 1 / Real.cos (δ / 2) := by
          simp only [s1, s2, ← add_div]
          exact sin_add_sin_div_le hδ_pos hδ_lt_pi (by linarith)
        have hratio_le : ∀ j : ℕ, |radAng N j - θ| ≤ δ →
            ‖x‖ / radRho K N j ≤ 1 + R * Real.pi / ((N : ℝ) * r) := by
          intro j hj
          let η := R * Real.pi / ((N : ℝ) * r)
          have hη_pos : 0 < η := div_pos (mul_pos hR Real.pi_pos) (mul_pos hN_pos hr)
          let y : ℝ² := ‖x‖ • uDir (radAng N j)
          have hdiff_norm : ‖y - x‖ ≤ η * r := by
            rw [hx_eq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
            calc ‖x‖ * ‖uDir (radAng N j) - uDir θ‖ ≤ R * |radAng N j - θ| :=
                  mul_le_mul hxR (norm_uDir_sub_le _ _) (norm_nonneg _) hR.le
              _ ≤ R * δ := mul_le_mul_of_nonneg_left hj hR.le
              _ = η * r := by simp only [η, δ]; field_simp [hN_pos.ne', hr.ne']
          have hz_mem : η⁻¹ • (y - x) ∈ K := by
            refine hrK ?_
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hη_pos), inv_mul_le_iff₀ hη_pos]
            linarith
          have hy_mem : (1 / (1 + η)) • y ∈ K := by
            have hcomb := hK hx hz_mem (a := 1 / (1 + η)) (b := η / (1 + η))
              (div_nonneg zero_le_one (by linarith))
              (div_nonneg hη_pos.le (by linarith)) (by field_simp [(by linarith : 1 + η ≠ 0)])
            convert hcomb using 1
            apply ext2 <;>
            · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              field_simp [(by linarith : 1 + η ≠ 0), hη_pos.ne']; ring
          have hle : ‖x‖ / (1 + η) ≤ radRho K N j := by
            by_contra hlt; push Not at hlt
            have hsm : (‖x‖ / (1 + η)) • uDir (radAng N j) ∈ K := by
              convert hy_mem using 1; simp only [y, smul_smul]; congr 1; ring
            exact (radFn_props hKc hr hrK hKR (uDir_ne_zero (radAng N j))).2.2.2 _ hlt hsm
          rw [div_le_iff₀ (hρ_pos j)]
          have h1 := (div_le_iff₀ (by linarith : 0 < 1 + η)).mp hle
          linarith
        have hr1 := hratio_le k (abs_le.mpr ⟨by linarith, by linarith⟩)
        have hr2 := hratio_le (k + 1) (abs_le.mpr ⟨by linarith, by linarith⟩)
        set c1 := (1 - ε) * (‖x‖ * s1 / radRho K N k)
        set c2 := (1 - ε) * (‖x‖ * s2 / radRho K N (k + 1))
        have hc1_nn : 0 ≤ c1 :=
          mul_nonneg (by linarith) (div_nonneg (mul_nonneg (norm_nonneg x) hs1_nn) (hρ_pos k).le)
        have hc2_nn : 0 ≤ c2 :=
          mul_nonneg (by linarith) (div_nonneg (mul_nonneg (norm_nonneg x) hs2_nn) (hρ_pos (k + 1)).le)
        have hc_sum : c1 + c2 ≤ 1 := by
          have hcos_half : 0 < Real.cos (δ / 2) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
          have hδ2 : δ / 2 = Real.pi / (2 * (N : ℝ)) := by simp only [δ]; ring
          calc c1 + c2 = (1 - ε) * (s1 * (‖x‖ / radRho K N k) +
                  s2 * (‖x‖ / radRho K N (k + 1))) := by simp only [c1, c2]; ring
            _ ≤ (1 - ε) * (s1 * (1 + R * Real.pi / ((N : ℝ) * r)) +
                  s2 * (1 + R * Real.pi / ((N : ℝ) * r))) := by
                refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by linarith)
                · exact mul_le_mul_of_nonneg_left hr1 hs1_nn
                · exact mul_le_mul_of_nonneg_left hr2 hs2_nn
            _ = ((1 - ε) * (1 + R * Real.pi / ((N : ℝ) * r))) * (s1 + s2) := by ring
            _ ≤ Real.cos (δ / 2) * (1 / Real.cos (δ / 2)) := by
                rw [hδ2]
                exact mul_le_mul hN_bound (hδ2 ▸ hs_sum) (add_nonneg hs1_nn hs2_nn)
                  (hδ2 ▸ hcos_half.le)
            _ = 1 := mul_one_div_cancel hcos_half.ne'
        have hmem1 : radPt K N ⟨k, by omega⟩ ∈ radPoly K N :=
          subset_convexHull ℝ V (Or.inl ⟨⟨k, by omega⟩, rfl⟩)
        have hmem2 : radPt K N ⟨k + 1, by omega⟩ ∈ radPoly K N :=
          subset_convexHull ℝ V (Or.inl ⟨⟨k + 1, by omega⟩, rfl⟩)
        have hcomb_mem : c1 • radPt K N ⟨k, by omega⟩ +
            c2 • radPt K N ⟨k + 1, by omega⟩ ∈ radPoly K N := by
          rcases (add_nonneg hc1_nn hc2_nn).eq_or_lt with h0 | hpos
          · have hc10 : c1 = 0 := by linarith
            have hc20 : c2 = 0 := by linarith
            simpa [hc10, hc20] using h0_mem_PN
          · have hmid : (c1 / (c1 + c2)) • radPt K N ⟨k, by omega⟩ +
                (c2 / (c1 + c2)) • radPt K N ⟨k + 1, by omega⟩ ∈ radPoly K N :=
              convex_convexHull ℝ V hmem1 hmem2
                (a := c1 / (c1 + c2)) (b := c2 / (c1 + c2))
                (div_nonneg hc1_nn hpos.le) (div_nonneg hc2_nn hpos.le) (by field_simp [hpos.ne'])
            have hfin : (c1 + c2) • ((c1 / (c1 + c2)) • radPt K N ⟨k, by omega⟩ +
                (c2 / (c1 + c2)) • radPt K N ⟨k + 1, by omega⟩) +
                (1 - (c1 + c2)) • (0 : ℝ²) ∈ radPoly K N :=
              convex_convexHull ℝ V hmid h0_mem_PN
                (a := c1 + c2) (b := 1 - (c1 + c2)) hpos.le (by linarith) (by ring)
            have heq : c1 • radPt K N ⟨k, by omega⟩ + c2 • radPt K N ⟨k + 1, by omega⟩ =
                (c1 + c2) • ((c1 / (c1 + c2)) • radPt K N ⟨k, by omega⟩ +
                (c2 / (c1 + c2)) • radPt K N ⟨k + 1, by omega⟩) +
                (1 - (c1 + c2)) • (0 : ℝ²) := by
              simp only [smul_zero, add_zero, smul_add, smul_smul]
              congr 1 <;> · congr 1; field_simp [hpos.ne']
            exact heq ▸ hfin
        have heq_x : (1 - ε) • x =
            c1 • radPt K N ⟨k, by omega⟩ + c2 • radPt K N ⟨k + 1, by omega⟩ := by
          rw [hx_eq, hcombo]
          simp only [radPt, c1, c2, smul_add, smul_smul]
          congr 1
          · congr 1; field_simp [(hρ_pos k).ne']
          · congr 1; field_simp [(hρ_pos (k + 1)).ne']
        exact heq_x ▸ hcomb_mem
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total 0 (x 1) with hy | hy
    · exact hpos_y x hx hy
    · have hnx : -x ∈ K := by rw [← hsym]; simpa using hx
      have hmem := hpos_y (-x) hnx (by simp only [PiLp.neg_apply]; linarith)
      rw [smul_neg] at hmem
      rw [← hPN_sym]; exact Set.mem_neg.mpr hmem
  exact ⟨hPN_sym, hPN_sub_K, he0_mem_PN, hPN_sub_zon, hK_sub_PN⟩

private lemma radPoly_area_le_volume {K : Set ℝ²} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hsym : -K = K) (he0 : e0 ∈ K) (hx0_le : ∀ x ∈ K, |x 0| ≤ 1)
    {r R : ℝ} (hr : 0 < r) (hrK : Metric.closedBall (0 : ℝ²) r ⊆ K)
    (hKR : K ⊆ Metric.closedBall (0 : ℝ²) R) {N : ℕ} (hN3 : 3 ≤ N) :
    ENNReal.ofReal (zonotopeArea (radEdge K N)) ≤ volume K := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hδ_pos : 0 < Real.pi / N := div_pos Real.pi_pos hN_pos
  have h0K : (0 : ℝ²) ∈ K := hrK (by simp [Metric.mem_closedBall, hr.le])
  rcases radPt_basic hKc hsym he0 hx0_le hr hrK hKR hN3 with
    ⟨hρ_lo, _, hpt_mem, _, _, hdet_pt_pos⟩
  have hρ_pos : ∀ j : ℕ, 0 < radRho K N j := fun j => lt_of_lt_of_le hr (hρ_lo j)
  have harea_eq := (radEdge_props hK hKc hsym he0 hx0_le hr hrK hKR hN3).2.2.2.2.1
  let Tp : Fin N → Set ℝ² :=
    fun k => openTriangle (radPt K N ⟨k.val, by omega⟩) (radPt K N ⟨k.val + 1, by omega⟩)
  let Tm : Fin N → Set ℝ² := fun k => -(Tp k)
  have hTp_meas : ∀ k : Fin N, MeasurableSet (Tp k) := by
    intro k
    let e := linearEquivOfDetNeZero (radPt K N ⟨k.val, by omega⟩)
      (radPt K N ⟨k.val + 1, by omega⟩) (hdet_pt_pos k.val k.isLt).ne'
    have himg : Tp k = e.symm ⁻¹' stdTriOpen := by
      ext y
      simp only [Tp, openTriangle, Set.mem_ofPred_eq, Set.mem_preimage, stdTriOpen]
      constructor
      · rintro ⟨s, t, hs, ht, hst, rfl⟩
        have heq : e (mk2 s t) =
            s • radPt K N ⟨k.val, by omega⟩ + t • radPt K N ⟨k.val + 1, by omega⟩ := by
          simp [e, linearEquivOfDetNeZero_apply]
        rw [← heq, e.symm_apply_apply]; exact ⟨hs, ht, hst⟩
      · rintro ⟨h0, h1, h01⟩
        refine ⟨(e.symm y) 0, (e.symm y) 1, h0, h1, h01, ?_⟩
        calc y = e (e.symm y) := (e.apply_symm_apply y).symm
          _ = (e.symm y) 0 • radPt K N ⟨k.val, by omega⟩ +
                (e.symm y) 1 • radPt K N ⟨k.val + 1, by omega⟩ :=
              linearEquivOfDetNeZero_apply _ _ _ _
    rw [himg]
    have hopen_std : IsOpen stdTriOpen := by
      have h1 : IsOpen {x : ℝ² | 0 < x 0} := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
      have h2 : IsOpen {x : ℝ² | 0 < x 1} := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
      have h3 : IsOpen {x : ℝ² | x 0 + x 1 < 1} :=
        isOpen_lt ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)) continuous_const
      exact h1.inter (h2.inter h3)
    exact (hopen_std.preimage e.symm.toLinearMap.continuous_of_finiteDimensional).measurableSet
  have hTp_sub : ∀ k : Fin N, Tp k ⊆ K := by
    rintro k _ ⟨s, t, hs, ht, hst, rfl⟩
    have hpos : 0 < s + t := by linarith
    have hmid : (s / (s + t)) • radPt K N ⟨k.val, by omega⟩ +
        (t / (s + t)) • radPt K N ⟨k.val + 1, by omega⟩ ∈ K :=
      hK (hpt_mem _) (hpt_mem _) (a := s / (s + t)) (b := t / (s + t))
        (div_nonneg hs.le hpos.le) (div_nonneg ht.le hpos.le) (by field_simp [hpos.ne'])
    have hfin := hK hmid h0K (a := s + t) (b := 1 - (s + t)) hpos.le (by linarith) (by ring)
    convert hfin using 1
    simp only [smul_zero, add_zero, smul_add, smul_smul]
    congr 1 <;> · congr 1; field_simp [hpos.ne']
  have hTp_ypos : ∀ k : Fin N, ∀ x ∈ Tp k, 0 < x 1 := by
    rintro k _ ⟨s, t, hs, ht, _, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, radPt, uDir, mk2_one]
    have hs1 : 0 ≤ Real.sin (radAng N k.val) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le) (by
        have hle : (k.val : ℝ) ≤ N := by exact_mod_cast k.isLt.le
        calc radAng N k.val = (k.val : ℝ) * (Real.pi / N) := rfl
          _ ≤ N * (Real.pi / N) := mul_le_mul_of_nonneg_right hle hδ_pos.le
          _ = Real.pi := mul_div_cancel₀ _ hN_pos.ne')
    have hs2 : 0 ≤ Real.sin (radAng N (k.val + 1)) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le) (by
        have hle : ((k.val + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast k.isLt
        calc radAng N (k.val + 1) = ((k.val + 1 : ℕ) : ℝ) * (Real.pi / N) := rfl
          _ ≤ N * (Real.pi / N) := mul_le_mul_of_nonneg_right hle hδ_pos.le
          _ = Real.pi := mul_div_cancel₀ _ hN_pos.ne')
    by_cases hk1 : k.val + 1 < N
    · have hs2_pos : 0 < Real.sin (radAng N (k.val + 1)) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ_pos) (by
          have hlt : ((k.val + 1 : ℕ) : ℝ) < N := by exact_mod_cast hk1
          calc radAng N (k.val + 1) = ((k.val + 1 : ℕ) : ℝ) * (Real.pi / N) := rfl
            _ < N * (Real.pi / N) := mul_lt_mul_of_pos_right hlt hδ_pos
            _ = Real.pi := mul_div_cancel₀ _ hN_pos.ne')
      have hterm1 : 0 ≤ s * (radRho K N k.val * Real.sin (radAng N k.val)) :=
        mul_nonneg hs.le (mul_nonneg (hρ_pos _).le hs1)
      have hterm2 : 0 < t * (radRho K N (k.val + 1) * Real.sin (radAng N (k.val + 1))) :=
        mul_pos ht (mul_pos (hρ_pos _) hs2_pos)
      linarith
    · have hk_pos : 0 < k.val := by omega
      have hs1_pos : 0 < Real.sin (radAng N k.val) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos (Nat.cast_pos.mpr hk_pos) hδ_pos) (by
          have hlt : (k.val : ℝ) < N := by exact_mod_cast k.isLt
          calc radAng N k.val = (k.val : ℝ) * (Real.pi / N) := rfl
            _ < N * (Real.pi / N) := mul_lt_mul_of_pos_right hlt hδ_pos
            _ = Real.pi := mul_div_cancel₀ _ hN_pos.ne')
      have hterm1 : 0 < s * (radRho K N k.val * Real.sin (radAng N k.val)) :=
        mul_pos hs (mul_pos (hρ_pos _) hs1_pos)
      have hterm2 : 0 ≤ t * (radRho K N (k.val + 1) * Real.sin (radAng N (k.val + 1))) :=
        mul_nonneg ht.le (mul_nonneg (hρ_pos _).le hs2)
      linarith
  have hTp_disj : Pairwise (fun i j => Disjoint (Tp i) (Tp j)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases hxi with ⟨s1, t1, hs1, _, _, rfl⟩
    rcases hxj with ⟨s2, t2, hs2, ht2, _, heq⟩
    have hdet_neg : det2 (radPt K N ⟨i.val + 1, by omega⟩)
        (s1 • radPt K N ⟨i.val, by omega⟩ + t1 • radPt K N ⟨i.val + 1, by omega⟩) < 0 := by
      rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, add_zero,
        det2_anticomm]
      linarith [mul_pos hs1 (hdet_pt_pos i.val i.isLt)]
    have hdet_pos : 0 < det2 (radPt K N ⟨i.val + 1, by omega⟩)
        (s2 • radPt K N ⟨j.val, by omega⟩ + t2 • radPt K N ⟨j.val + 1, by omega⟩) := by
      rw [det2_add_right, det2_smul_right, det2_smul_right]
      have h1 : 0 ≤ det2 (radPt K N ⟨i.val + 1, by omega⟩) (radPt K N ⟨j.val, by omega⟩) := by
        simp only [radPt, det2_smul_left, det2_smul_right, det2_uDir]
        refine mul_nonneg (hρ_pos _).le (mul_nonneg (hρ_pos _).le ?_)
        refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
        · have : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (Fin.lt_def.mp hlt)
          simp only [radAng]; nlinarith
        · have hle : (j.val : ℝ) - ((i.val + 1 : ℕ) : ℝ) ≤ N := by
            have hcast : (j.val : ℝ) ≤ N := by exact_mod_cast j.isLt.le
            linarith [show (0 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) from Nat.cast_nonneg _]
          calc radAng N j.val - radAng N (i.val + 1) =
                ((j.val : ℝ) - ((i.val + 1 : ℕ) : ℝ)) * (Real.pi / N) := by simp [radAng]; ring
            _ ≤ N * (Real.pi / N) := mul_le_mul_of_nonneg_right hle hδ_pos.le
            _ = Real.pi := mul_div_cancel₀ _ hN_pos.ne'
      have h2 : 0 < det2 (radPt K N ⟨i.val + 1, by omega⟩)
          (radPt K N ⟨j.val + 1, by omega⟩) := by
        simp only [radPt, det2_smul_left, det2_smul_right, det2_uDir]
        refine mul_pos (hρ_pos _) (mul_pos (hρ_pos _) ?_)
        refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
        · have : ((i.val + 1 : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by have := Fin.lt_def.mp hlt; omega : i.val + 1 < j.val + 1)
          simp only [radAng]; nlinarith
        · have hltN : ((j.val + 1 : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) < N := by
            have hle1 : i.val + 1 ≤ j.val + 1 := by have := Fin.lt_def.mp hlt; omega
            have hlt_nat : j.val + 1 - (i.val + 1) < N := by have := j.isLt; omega
            have hcast : ((j.val + 1 : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) =
                ((j.val + 1 - (i.val + 1) : ℕ) : ℝ) := by rw [Nat.cast_sub hle1]
            rw [hcast]; exact_mod_cast hlt_nat
          calc radAng N (j.val + 1) - radAng N (i.val + 1) =
                (((j.val + 1 : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ)) * (Real.pi / N) := by
                simp [radAng]; ring
            _ < N * (Real.pi / N) := mul_lt_mul_of_pos_right hltN hδ_pos
            _ = Real.pi := mul_div_cancel₀ _ hN_pos.ne'
      linarith [mul_nonneg hs2.le h1, mul_pos ht2 h2]
    rw [heq] at hdet_neg; linarith
  have hTm_disj : Pairwise (fun i j => Disjoint (Tm i) (Tm j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.mp (hTp_disj hij) (Set.mem_neg.mp hxi) (Set.mem_neg.mp hxj)
  have hpm_disj : Disjoint (⋃ k : Fin N, Tp k) (⋃ k : Fin N, Tm k) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    rcases Set.mem_iUnion.mp h1 with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp h2 with ⟨j, hj⟩
    have hy1 := hTp_ypos i x hi
    have hy2 := hTp_ypos j (-x) (Set.mem_neg.mp hj)
    simp only [PiLp.neg_apply] at hy2
    linarith
  have hunion_sub : (⋃ k : Fin N, Tp k) ∪ (⋃ k : Fin N, Tm k) ⊆ K := by
    rintro x (h1 | h2)
    · rcases Set.mem_iUnion.mp h1 with ⟨k, hk⟩; exact hTp_sub k hk
    · rcases Set.mem_iUnion.mp h2 with ⟨k, hk⟩
      rw [← hsym]; exact Set.mem_neg.mpr (hTp_sub k (Set.mem_neg.mp hk))
  have hTm_meas : ∀ k : Fin N, MeasurableSet (Tm k) := fun k => (hTp_meas k).neg
  have hvol_union : volume ((⋃ k : Fin N, Tp k) ∪ (⋃ k : Fin N, Tm k)) =
      ENNReal.ofReal (zonotopeArea (radEdge K N)) := by
    rw [measure_union hpm_disj (MeasurableSet.iUnion hTm_meas),
      measure_iUnion hTp_disj hTp_meas, measure_iUnion hTm_disj hTm_meas]
    simp_rw [tsum_fintype, Tm, Measure.measure_neg, ← Finset.sum_add_distrib]
    have hterm : ∀ k : Fin N, volume (Tp k) + volume (Tp k) =
        ENNReal.ofReal (det2 (radPt K N ⟨k.val, by omega⟩) (radPt K N ⟨k.val + 1, by omega⟩)) :=
      fun k => by
        rw [volume_openTriangle_eq (hdet_pt_pos k.val k.isLt).le,
          ← ENNReal.ofReal_add (by linarith [hdet_pt_pos k.val k.isLt])
            (by linarith [hdet_pt_pos k.val k.isLt])]
        congr 1; ring
    simp_rw [hterm, harea_eq]
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => (hdet_pt_pos k.val k.isLt).le]
  exact hvol_union ▸ measure_mono hunion_sub

private lemma volume_lpSum_normalized_step {K : Set ℝ²} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hsym : -K = K) (he0 : e0 ∈ K) (hx0_le : ∀ x ∈ K, |x 0| ≤ 1)
    {r R : ℝ} (hr : 0 < r) (hrK : Metric.closedBall (0 : ℝ²) r ⊆ K)
    (hKR : K ⊆ Metric.closedBall (0 : ℝ²) R)
    {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ENNReal.ofReal ((1 - ε) ^ 2) * volume (lpSum p (e0 +ᵥ K) (-(e0 +ᵥ K))) ≤
      ENNReal.ofReal (rsConstant q) * volume K := by
  have hpq := holderConj_of_one_lt hp hq
  have hp0 : 0 < p := hpq.pos
  have hexN : ∃ N : ℕ, 3 ≤ N ∧
      (1 - ε) * (1 + R * Real.pi / ((N : ℝ) * r)) ≤ Real.cos (Real.pi / (2 * (N : ℝ))) := by
    have hlim_lhs : Filter.Tendsto (fun n : ℕ => (1 - ε) * (1 + R * Real.pi / ((n : ℝ) * r)))
        Filter.atTop (nhds (1 - ε)) := by
      have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h1 : Filter.Tendsto (fun n : ℕ => R * Real.pi / r * (n : ℝ)⁻¹) Filter.atTop (nhds 0) := by
        simpa using hinv.const_mul (R * Real.pi / r)
      have h2 : Filter.Tendsto (fun n : ℕ => (1 - ε) * (1 + R * Real.pi / r * (n : ℝ)⁻¹))
          Filter.atTop (nhds ((1 - ε) * (1 + 0))) :=
        (h1.const_add 1).const_mul (1 - ε)
      simp only [add_zero, mul_one] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      ring
    have hlim_rhs : Filter.Tendsto (fun n : ℕ => Real.cos (Real.pi / (2 * (n : ℝ))))
        Filter.atTop (nhds 1) := by
      have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h1 : Filter.Tendsto (fun n : ℕ => (Real.pi / 2) * (n : ℝ)⁻¹) Filter.atTop (nhds 0) := by
        simpa using hinv.const_mul (Real.pi / 2)
      have h2 : Filter.Tendsto (fun n : ℕ => Real.cos ((Real.pi / 2) * (n : ℝ)⁻¹))
          Filter.atTop (nhds (Real.cos 0)) :=
        (Real.continuous_cos.continuousAt.tendsto).comp h1
      rw [Real.cos_zero] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      congr 1; ring
    have hev := (hlim_lhs.eventually (gt_mem_nhds (by linarith : 1 - ε < 1 - ε / 2))).and
      ((hlim_rhs.eventually (lt_mem_nhds (by linarith : 1 - ε / 2 < 1))).and
        (Filter.eventually_ge_atTop 3))
    rcases hev.exists with ⟨N, h1, h2, h3⟩
    exact ⟨N, h3, by linarith⟩
  rcases hexN with ⟨N, hN3, hN_bound⟩
  rcases radEdge_props hK hKc hsym he0 hx0_le hr hrK hKR hN3 with
    ⟨hw0, hw_ne, hw_sum0, hw_det_nn, _, harea_pos⟩
  rcases radPoly_inclusions hK hKc hsym he0 hx0_le hr hrK hKR hN3 hε1 hN_bound with
    ⟨hPN_sym, hPN_sub_K, he0_mem_PN, hPN_sub_zon, hK_sub_PN⟩
  have harea_le_volK := radPoly_area_le_volume hK hKc hsym he0 hx0_le hr hrK hKR hN3
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hscale_vol : volume (lpSum p ((1 - ε) • (e0 +ᵥ K)) (-((1 - ε) • (e0 +ᵥ K)))) =
      ENNReal.ofReal ((1 - ε) ^ 2) * volume (lpSum p (e0 +ᵥ K) (-(e0 +ᵥ K))) := by
    rw [lpSum_smul_pos h1ε_pos]
    let eS : ℝ² ≃ₗ[ℝ] ℝ² := smulLinearEquiv (1 - ε) h1ε_pos.ne'
    have himg : (1 - ε) • lpSum p (e0 +ᵥ K) (-(e0 +ᵥ K)) =
        eS.toLinearMap '' lpSum p (e0 +ᵥ K) (-(e0 +ᵥ K)) := rfl
    rw [himg, Measure.addHaar_image_linearMap]
    have hdetS : LinearMap.det eS.toLinearMap = (1 - ε) ^ 2 := by
      have heq : eS.toLinearMap = linearMapOfVecs ((1 - ε) • e0) ((1 - ε) • e1) := by
        apply LinearMap.ext; intro x
        apply ext2 <;> (simp [eS, smulLinearEquiv, linearMapOfVecs_apply, e0, e1]; ring)
      rw [heq, det_linearMapOfVecs]
      simp [det2, e0, e1]; ring
    rw [hdetS, abs_of_nonneg (sq_nonneg _)]
  have hsub1 : (1 - ε) • (e0 +ᵥ K) ⊆ ((1 - ε) • e0) +ᵥ radPoly K N := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simp only [vadd_eq_add, smul_add]
    exact ⟨(1 - ε) • x, hK_sub_PN ⟨x, hx, rfl⟩, rfl⟩
  have hPN_bd : Bornology.IsBounded (radPoly K N) := hKc.isBounded.subset hPN_sub_K
  have hbd1 : Bornology.IsBounded ((1 - ε) • (e0 +ᵥ K)) := by
    have hcomp1 : IsCompact ((1 - ε) • (e0 +ᵥ K)) :=
      (hKc.image (continuous_const.add continuous_id)).image (continuous_const_smul (1 - ε))
    exact hcomp1.isBounded
  have h0_mem_1 : (0 : ℝ²) ∈ (1 - ε) • (e0 +ᵥ K) := by
    have hne0 : -e0 ∈ K := by rw [← hsym]; simpa using he0
    refine ⟨e0 + (-e0), ⟨-e0, hne0, rfl⟩, by simp⟩
  have hlp1 : lpSum p ((1 - ε) • (e0 +ᵥ K)) (-((1 - ε) • (e0 +ᵥ K))) ⊆
      lpSum p (((1 - ε) • e0) +ᵥ radPoly K N) (-(((1 - ε) • e0) +ᵥ radPoly K N)) :=
    lpSum_mono hp0 hbd1
      (isBounded_vadd hPN_bd ((1 - ε) • e0)) h0_mem_1 hsub1
  have hlp2 : lpSum p (((1 - ε) • e0) +ᵥ radPoly K N) (-(((1 - ε) • e0) +ᵥ radPoly K N)) ⊆
      lpSum p (e0 +ᵥ radPoly K N) (-(e0 +ᵥ radPoly K N)) :=
    lpSum_vadd_mono_ray hp h1ε_pos.le (by linarith) hPN_bd hPN_sym he0_mem_PN
  have h0_mem_e0PN : (0 : ℝ²) ∈ e0 +ᵥ radPoly K N := by
    have hne0 : -e0 ∈ radPoly K N := by rw [← hPN_sym]; simpa using he0_mem_PN
    exact ⟨-e0, hne0, by simp⟩
  have hlp3 : lpSum p (e0 +ᵥ radPoly K N) (-(e0 +ᵥ radPoly K N)) ⊆
      lpSum p (zonotope (radEdge K N)) (-zonotope (radEdge K N)) :=
    lpSum_mono hp0 (isBounded_vadd hPN_bd e0) (isBounded_zonotope (radEdge K N))
      h0_mem_e0PN hPN_sub_zon
  have hzon_bound := volume_lpSum_zonotope_le N (by omega) (radEdge K N)
    hw0 hw_sum0 hw_ne hw_det_nn harea_pos hp hq
  calc ENNReal.ofReal ((1 - ε) ^ 2) * volume (lpSum p (e0 +ᵥ K) (-(e0 +ᵥ K)))
      = volume (lpSum p ((1 - ε) • (e0 +ᵥ K)) (-((1 - ε) • (e0 +ᵥ K)))) := hscale_vol.symm
    _ ≤ volume (lpSum p (zonotope (radEdge K N)) (-zonotope (radEdge K N))) :=
        measure_mono (hlp1.trans (hlp2.trans hlp3))
    _ ≤ ENNReal.ofReal (rsConstant q * zonotopeArea (radEdge K N)) := hzon_bound
    _ = ENNReal.ofReal (rsConstant q) * ENNReal.ofReal (zonotopeArea (radEdge K N)) :=
        ENNReal.ofReal_mul (rsConstant_pos hpq.symm.lt).le
    _ ≤ ENNReal.ofReal (rsConstant q) * volume K := by gcongr

private lemma volume_lpSum_normalized_le {K : Set ℝ²} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hsym : -K = K) (he0 : e0 ∈ K) (hx0_le : ∀ x ∈ K, |x 0| ≤ 1)
    {r R : ℝ} (hr : 0 < r) (hrK : Metric.closedBall (0 : ℝ²) r ⊆ K)
    (hKR : K ⊆ Metric.closedBall (0 : ℝ²) R)
    {p q : ℝ} (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p (e0 +ᵥ K) (-(e0 +ᵥ K))) ≤ ENNReal.ofReal (rsConstant q) * volume K := by
  let cseq : ℕ → ENNReal := fun n => ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ 2)
  have hsup1 : (⨆ n : ℕ, cseq n) = 1 := by
    apply le_antisymm
    · refine iSup_le fun n => ?_
      have hle : (1 - 1 / ((n : ℝ) + 2)) ^ 2 ≤ 1 := by
        have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have h2 : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        nlinarith
      exact (ENNReal.ofReal_le_ofReal hle).trans (by simp)
    · rw [← ENNReal.ofReal_one]
      have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ 2))
          Filter.atTop (nhds (ENNReal.ofReal 1)) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have hinv : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hsub : Filter.Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) ^ 2) Filter.atTop
            (nhds ((1 - 0) ^ 2)) :=
          (tendsto_const_nhds.sub hinv).pow 2
        simpa using hsub
      exact le_of_tendsto htend (Filter.Eventually.of_forall fun n => le_iSup cseq n)
  calc volume (lpSum p (e0 +ᵥ K) (-(e0 +ᵥ K)))
      = 1 * volume (lpSum p (e0 +ᵥ K) (-(e0 +ᵥ K))) := (one_mul _).symm
    _ = (⨆ n : ℕ, cseq n) * volume (lpSum p (e0 +ᵥ K) (-(e0 +ᵥ K))) := by rw [hsup1]
    _ = ⨆ n : ℕ, cseq n * volume (lpSum p (e0 +ᵥ K) (-(e0 +ᵥ K))) := by rw [ENNReal.iSup_mul]
    _ ≤ ENNReal.ofReal (rsConstant q) * volume K := by
        refine iSup_le fun n => volume_lpSum_normalized_step hK hKc hsym he0 hx0_le hr hrK hKR
          hp hq (by positivity) ?_
        rw [div_lt_one (by positivity)]; linarith

theorem volume_lpSum_le (K : Set ℝ²) (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) (hsym : HasCentreOfSymmetry K) (h0 : (0 : ℝ²) ∈ K)
    (p q : ℝ) (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p K (-K)) ≤ ENNReal.ofReal (rsConstant q) * volume K := by
  rcases hsym with ⟨c, hc⟩
  let K₀ : Set ℝ² := (-c) +ᵥ K
  have hK_eq : K = c +ᵥ K₀ := by
    ext x; simp only [K₀, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
    have : c + (-c + x) = x := by rw [← add_assoc, add_neg_cancel, zero_add]
    rw [this]
  have hK₀_conv : Convex ℝ K₀ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
    simp only [vadd_eq_add]
    apply ext2 <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      calc -c _ + (a * x _ + b * y _) = (a + b) * (-c _) + (a * x _ + b * y _) := by
              rw [hab, one_mul]
        _ = a * (-c _ + x _) + b * (-c _ + y _) := by ring
  have hK₀_comp : IsCompact K₀ := hKc.image (continuous_const.add continuous_id)
  have hK₀_sym : -K₀ = K₀ := by
    ext x
    simp only [K₀, Set.mem_neg, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
    rw [hc (c + (-x))]
    have h1 : 2 • c - (c + -x) = c + x := by apply ext2 <;> simp <;> ring
    rw [h1]
  have hc_mem : c ∈ K₀ := by
    have hnc : -c ∈ K₀ := ⟨0, h0, by simp⟩
    rw [← hK₀_sym]; simpa using hnc
  have h0_int : (0 : ℝ²) ∈ interior K₀ := by
    rcases hKi with ⟨z, hz⟩
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz) with ⟨r, hr, hball⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨r, hr, fun y hy => ?_⟩
    have h1 : z + y ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      simpa [sub_zero, add_sub_cancel_left] using hy)
    have h2 : (z - c) + y ∈ K₀ := ⟨z + y, h1, by apply ext2 <;> simp <;> ring⟩
    have h3 : (c - z) + y ∈ K₀ := by
      have hny : z + (-y) ∈ K := hball (by
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        simpa [sub_zero, add_sub_cancel_left, norm_neg] using hy)
      have hmem : (z - c) + (-y) ∈ K₀ := ⟨z + (-y), hny, by apply ext2 <;> simp <;> ring⟩
      rw [← hK₀_sym]
      have heq : -((c - z) + y) = (z - c) + (-y) := by apply ext2 <;> simp <;> ring
      exact Set.mem_neg.mpr (heq ▸ hmem)
    have hmid := hK₀_conv h2 h3 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    convert hmid using 1
    apply ext2 <;> simp <;> ring
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int) with ⟨r0, hr0, hball0⟩
  have hr_ball : Metric.closedBall (0 : ℝ²) (r0 / 2) ⊆ K₀ := fun y hy =>
    hball0 (Metric.closedBall_subset_ball (by linarith) hy)
  rcases hK₀_comp.isBounded.subset_closedBall (0 : ℝ²) with ⟨R0, hKR0⟩
  have hpush : ∃ (v : ℝ²) (θ : ℝ), v ∈ K₀ ∧ v ∉ interior K₀ ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ c = θ • v := by
    by_cases hc0 : c = 0
    · have he0_ne : e0 ≠ 0 := fun h => by
        have := congrArg (fun z : ℝ² => z 0) h; simp [e0] at this
      have hp_rad := radFn_props hK₀_comp (by linarith : 0 < r0 / 2) hr_ball hKR0 he0_ne
      refine ⟨radFn K₀ e0 • e0, 0, hp_rad.2.2.1, ?_, le_rfl, zero_le_one, by simp [hc0]⟩
      intro hint
      rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨δ, hδ, hdb⟩
      have hne0 : ‖e0‖ = 1 := by simpa [uDir, e0] using norm_uDir 0
      have hmem : (radFn K₀ e0 + δ / 2) • e0 ∈ K₀ := hdb (by
        rw [Metric.mem_ball, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hne0, mul_one]
        have : radFn K₀ e0 + δ / 2 - radFn K₀ e0 = δ / 2 := by ring
        rw [this, abs_of_pos (by linarith)]; linarith)
      exact hp_rad.2.2.2 _ (by linarith) hmem
    · have hp_rad := radFn_props hK₀_comp (by linarith : 0 < r0 / 2) hr_ball hKR0 hc0
      have ht_ge1 : 1 ≤ radFn K₀ c := by
        by_contra hlt; push Not at hlt
        exact hp_rad.2.2.2 1 hlt (by simpa using hc_mem)
      have ht_pos : 0 < radFn K₀ c := by linarith
      refine ⟨radFn K₀ c • c, (radFn K₀ c)⁻¹, hp_rad.2.2.1, ?_, inv_nonneg.mpr ht_pos.le,
        inv_le_one_of_one_le₀ ht_ge1, by rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]⟩
      intro hint
      rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨δ, hδ, hdb⟩
      have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      have hmem : (radFn K₀ c + δ / (2 * ‖c‖)) • c ∈ K₀ := hdb (by
        rw [Metric.mem_ball, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have h1 : radFn K₀ c + δ / (2 * ‖c‖) - radFn K₀ c = δ / (2 * ‖c‖) := by ring
        rw [h1, abs_of_pos (div_pos hδ (by linarith)), div_mul_eq_mul_div,
          show δ * ‖c‖ / (2 * ‖c‖) = δ / 2 by field_simp [hnc.ne']]
        linarith)
      exact hp_rad.2.2.2 _ (by linarith [div_pos hδ (by linarith : 0 < 2 * ‖c‖)]) hmem
  rcases hpush with ⟨v, θ, hv_mem, hv_not_int, hθ0, hθ1, rfl⟩
  rcases geometric_hahn_banach_open_point hK₀_conv.interior isOpen_interior hv_not_int with ⟨f, hf⟩
  have hfv_pos : 0 < f v := by simpa using hf 0 h0_int
  have hf_le : ∀ x ∈ K₀, f x ≤ f v := by
    intro x hx
    have hlt_all : ∀ t : ℝ, 0 ≤ t → t < 1 → t * f x < f v := by
      intro t ht0 ht1
      have htx_int : t • x ∈ interior K₀ := by
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
        refine ⟨(1 - t) * r0, mul_pos (by linarith) hr0, fun y hy => ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have hz_ball : (1 - t)⁻¹ • (y - t • x) ∈ Metric.ball (0 : ℝ²) r0 := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (by linarith : 0 < 1 - t)), inv_mul_lt_iff₀ (by linarith)]
          exact hy
        have hcomb := hK₀_conv hx (hball0 hz_ball) (a := t) (b := 1 - t) ht0 (by linarith) (by ring)
        have heq : y = t • x + (1 - t) • ((1 - t)⁻¹ • (y - t • x)) := by
          rw [smul_smul, mul_inv_cancel₀ (by linarith : 1 - t ≠ 0), one_smul, add_sub_cancel]
        exact heq ▸ hcomb
      simpa [map_smul, smul_eq_mul] using hf (t • x) htx_int
    by_contra hgt; push Not at hgt
    have hfx_pos : 0 < f x := by linarith
    set t0 := (f v / f x + 1) / 2
    have ht0_lt : t0 < 1 := by
      have : f v / f x < 1 := (div_lt_one hfx_pos).mpr hgt
      simp only [t0]; linarith
    have ht0_nn : 0 ≤ t0 := by
      have : 0 < f v / f x := div_pos hfv_pos hfx_pos
      simp only [t0]; linarith
    have h1 := hlt_all t0 ht0_nn ht0_lt
    have h2 : t0 * f x = (f v + f x) / 2 := by
      simp only [t0]; field_simp [hfx_pos.ne']
    linarith
  let w₀ : ℝ² := mk2 (-f e1) (f e0)
  have hf_eq : ∀ z : ℝ², f z = z 0 * f e0 + z 1 * f e1 := fun z => by
    have hz : z = z 0 • e0 + z 1 • e1 := by apply ext2 <;> simp [e0, e1]
    conv_lhs => rw [hz, map_add, map_smul, map_smul]
    simp [smul_eq_mul]
  have hfw0 : f w₀ = 0 := by rw [hf_eq]; simp [w₀]; ring
  have hdet_vw : det2 v w₀ = f v := by rw [hf_eq]; simp [det2, w₀]
  let e : ℝ² ≃ₗ[ℝ] ℝ² := linearEquivOfDetNeZero v w₀ (by rw [hdet_vw]; exact hfv_pos.ne')
  let K₁ : Set ℝ² := e.symm '' K₀
  have he_e0 : e e0 = v := by apply ext2 <;> simp [e, linearEquivOfDetNeZero_apply, e0]
  have he_e1 : e e1 = w₀ := by apply ext2 <;> simp [e, linearEquivOfDetNeZero_apply, e1]
  have hK₀_eq : K₀ = e '' K₁ := by
    ext x; simp only [K₁, Set.mem_image]
    exact ⟨fun hx => ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ => by rw [e.apply_symm_apply] at hzx; exact hzx ▸ hz⟩
  have hK₁_conv : Convex ℝ K₁ := hK₀_conv.linear_image e.symm.toLinearMap
  have hK₁_comp : IsCompact K₁ := hK₀_comp.image e.symm.toLinearMap.continuous_of_finiteDimensional
  have hK₁_sym : -K₁ = K₁ := by
    rw [show K₁ = e.symm '' K₀ from rfl, neg_image_linearEquiv, hK₀_sym]
  have he0_K₁ : e0 ∈ K₁ := ⟨v, hv_mem, by rw [← he_e0, e.symm_apply_apply]⟩
  have hx0_K₁ : ∀ y ∈ K₁, |y 0| ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have hf_y : f x = (e.symm x) 0 * f v := by
      have hdecomp : x = (e.symm x) 0 • v + (e.symm x) 1 • w₀ := by
        calc x = e (e.symm x) := (e.apply_symm_apply x).symm
          _ = (e.symm x) 0 • v + (e.symm x) 1 • w₀ := linearEquivOfDetNeZero_apply _ _ _ _
      conv_lhs => rw [hdecomp, map_add, map_smul, map_smul, hfw0]
      simp only [smul_eq_mul, mul_zero, add_zero]
    have h1 : (e.symm x) 0 * f v ≤ f v := hf_y ▸ hf_le x hx
    have h2 : -(e.symm x) 0 * f v ≤ f v := by
      have hnx : -x ∈ K₀ := by rw [← hK₀_sym]; simpa using hx
      have hfn := hf_le (-x) hnx
      rw [map_neg, hf_y] at hfn; linarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h0_int_K₁ : (0 : ℝ²) ∈ interior K₁ := by
    have hpre : e ⁻¹' K₀ = K₁ := by
      ext y; simp only [K₁, Set.mem_preimage, Set.mem_image]
      exact ⟨fun hy => ⟨e y, hy, e.symm_apply_apply y⟩,
        fun ⟨x, hx, hxy⟩ => by rw [← hxy, e.apply_symm_apply]; exact hx⟩
    rw [← hpre]
    have hcont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
    have hopen : IsOpen (e ⁻¹' interior K₀) := isOpen_interior.preimage hcont
    exact interior_maximal (Set.preimage_mono interior_subset) hopen
      (by simp only [Set.mem_preimage, map_zero]; exact h0_int)
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int_K₁) with ⟨r1, hr1, hball1⟩
  rcases hK₁_comp.isBounded.subset_closedBall (0 : ℝ²) with ⟨R1, hKR1⟩
  have hnorm_bound := volume_lpSum_normalized_le hK₁_conv hK₁_comp hK₁_sym he0_K₁ hx0_K₁
    (by linarith : 0 < r1 / 2)
    (fun y hy => hball1 (Metric.closedBall_subset_ball (by linarith) hy))
    hKR1 hp hq
  have hvadd_eq : v +ᵥ K₀ = e '' (e0 +ᵥ K₁) := by
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_image]
    constructor
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      have heq : -e0 + e.symm x = e.symm (-v + x) := by
        rw [map_add, map_neg, ← he_e0, e.symm_apply_apply]
      rw [heq]; exact ⟨-v + x, hx, rfl⟩
    · rintro ⟨y, ⟨z, hz, hzy⟩, rfl⟩
      have heq : -v + e y = z := by
        have h1 := congrArg e hzy
        rw [e.apply_symm_apply, map_add, map_neg, he_e0] at h1
        exact h1.symm
      rw [heq]; exact hz
  have hvol_K : volume K = volume K₀ := by
    rw [hK_eq, measure_vadd]
  have hcoe : (e : ℝ² → ℝ²) = ⇑e.toLinearMap := rfl
  calc volume (lpSum p K (-K))
      = volume (lpSum p ((θ • v) +ᵥ K₀) (-((θ • v) +ᵥ K₀))) := by rw [hK_eq]
    _ ≤ volume (lpSum p (v +ᵥ K₀) (-(v +ᵥ K₀))) :=
        measure_mono (lpSum_vadd_mono_ray hp hθ0 hθ1 hK₀_comp.isBounded hK₀_sym hv_mem)
    _ = volume (e '' lpSum p (e0 +ᵥ K₁) (-(e0 +ᵥ K₁))) := by
        rw [hvadd_eq, neg_image_linearEquiv, lpSum_linearEquiv]
    _ = ENNReal.ofReal |LinearMap.det e.toLinearMap| *
          volume (lpSum p (e0 +ᵥ K₁) (-(e0 +ᵥ K₁))) := by
        rw [hcoe, Measure.addHaar_image_linearMap]
    _ ≤ ENNReal.ofReal |LinearMap.det e.toLinearMap| *
          (ENNReal.ofReal (rsConstant q) * volume K₁) := by gcongr
    _ = ENNReal.ofReal (rsConstant q) *
          (ENNReal.ofReal |LinearMap.det e.toLinearMap| * volume K₁) := by
        ring
    _ = ENNReal.ofReal (rsConstant q) * volume K₀ := by
        rw [hK₀_eq, hcoe, Measure.addHaar_image_linearMap]
    _ = ENNReal.ofReal (rsConstant q) * volume K := by rw [hvol_K]

end Arxiv.«2607.03582»
