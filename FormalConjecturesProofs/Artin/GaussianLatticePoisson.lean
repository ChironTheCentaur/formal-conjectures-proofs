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

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Multivariate Positive-Definite Gaussian Poisson Summation on `ℤ^n`

Proves the `n`-dimensional theta transformation formula for any positive-definite symmetric real
matrix `Q : Matrix (Fin n) (Fin n) ℝ` and any real shift `b : Fin n → ℝ`:
```
∑' x : Fin n → ℤ, cexp (-π * ⟨x, Q x⟩ + 2πi * ⟨b, x⟩) =
  (√(det Q))⁻¹ * ∑' y : Fin n → ℤ, cexp (-π * ⟨y - b, Q⁻¹ (y - b)⟩)
```
purely by induction on `n` using Schur complements and Mathlib's 1D
`Complex.tsum_exp_neg_quadratic`, with zero `n`-dimensional Fourier analysis overhead.
-/

@[expose] public section

set_option autoImplicit false

open Complex Matrix
open scoped BigOperators

namespace ArtinLayerB

noncomputable section

/-- Real quadratic form `x ↦ ∑ i, ∑ j, x i * Q i j * x j` on `Fin n → ℝ`. -/
def quadForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x)

/-- Real dot product on `Fin n → ℝ` for an integer vector `x : Fin n → ℤ`. -/
def intVec {n : ℕ} (x : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (x i : ℝ)

lemma quadForm_pos_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < quadForm Q x := by
  simpa [quadForm] using hQ.dotProduct_mulVec_pos hx

lemma quadForm_nonneg_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (x : Fin n → ℝ) : 0 ≤ quadForm Q x := by
  simpa [quadForm] using hQ.posSemidef.dotProduct_mulVec_nonneg x

/-- Schur complement of the top-left `1 × 1` entry of a `(m + 1) × (m + 1)` real matrix. -/
private def schur1 {m : ℕ} (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of (fun i j => Q i.succ j.succ) -
    (Q 0 0)⁻¹ • Matrix.vecMulVec (fun i => Q 0 i.succ) (fun i => Q 0 i.succ)

private lemma schur1_quad_split {m : ℕ} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : Q.PosDef) (x₀ : ℝ) (x' : Fin m → ℝ) :
    quadForm Q (Fin.cons x₀ x') =
      Q 0 0 * (x₀ + (Q 0 0)⁻¹ * ((fun i => Q 0 i.succ) ⬝ᵥ x')) ^ 2 +
        quadForm (schur1 Q) x' := by
  set a : ℝ := Q 0 0
  have ha : 0 < a := hQ.diag_pos
  set v : Fin m → ℝ := fun i => Q 0 i.succ
  set R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => Q i.succ j.succ
  have hQsym : ∀ i j, Q i j = Q j i := fun i j => by
    have h := congr_fun (congr_fun hQ.isHermitian.eq j) i
    simpa using h
  unfold quadForm schur1
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hcross : (∑ i : Fin m, x' i * (Q i.succ 0 * x₀ + ∑ j : Fin m, Q i.succ j.succ * x' j)) =
      x₀ * (∑ i : Fin m, v i * x' i) +
        ∑ i : Fin m, ∑ j : Fin m, x' i * (Q i.succ j.succ * x' j) := by
    simp_rw [mul_add, Finset.sum_add_distrib, hQsym _ 0]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [v]; ring
    · refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hS_exp : (∑ i : Fin m, x' i * ∑ j : Fin m,
        (R - a⁻¹ • Matrix.vecMulVec v v) i j * x' j) =
      (∑ i : Fin m, ∑ j : Fin m, x' i * (Q i.succ j.succ * x' j)) -
        a⁻¹ * (∑ i : Fin m, v i * x' i) ^ 2 := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub, R]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    · rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  change x₀ * (a * x₀ + ∑ i : Fin m, v i * x' i) +
      ∑ i : Fin m, x' i * (Q i.succ 0 * x₀ + ∑ j : Fin m, Q i.succ j.succ * x' j) =
    a * (x₀ + a⁻¹ * ∑ i : Fin m, v i * x' i) ^ 2 +
      ∑ i : Fin m, x' i * ∑ j : Fin m, (R - a⁻¹ • Matrix.vecMulVec v v) i j * x' j
  rw [hcross, hS_exp]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp
  ring

private lemma schur1_posDef {m : ℕ} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : Q.PosDef) : (schur1 Q).PosDef := by
  have hQsym : ∀ i j, Q i j = Q j i := fun i j => by
    have h := congr_fun (congr_fun hQ.isHermitian.eq j) i
    simpa using h
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x' hx' => ?_
  · ext i j
    simp only [conjTranspose_apply, star_trivial, schur1, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul]
    rw [hQsym j.succ i.succ]
    ring
  · set a : ℝ := Q 0 0
    set v : Fin m → ℝ := fun i => Q 0 i.succ
    have hcons_ne : Fin.cons (α := fun _ => ℝ) (-a⁻¹ * (v ⬝ᵥ x')) x' ≠ 0 := by
      intro h0
      apply hx'
      ext i
      have := congr_fun h0 i.succ
      simpa using this
    have hpos := quadForm_pos_of_posDef hQ hcons_ne
    rw [schur1_quad_split hQ] at hpos
    have hz : -a⁻¹ * (v ⬝ᵥ x') + a⁻¹ * (v ⬝ᵥ x') = 0 := by ring
    change 0 < a * (-a⁻¹ * (v ⬝ᵥ x') + a⁻¹ * (v ⬝ᵥ x')) ^ 2 + quadForm (schur1 Q) x' at hpos
    rw [hz, zero_pow two_ne_zero, mul_zero, zero_add] at hpos
    exact hpos

private lemma det_eq_topLeft_mul_schur1 {m : ℕ} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : Q.PosDef) : Q.det = Q 0 0 * (schur1 Q).det := by
  set a : ℝ := Q 0 0
  have ha : 0 < a := hQ.diag_pos
  set v : Fin m → ℝ := fun i => Q 0 i.succ
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => a
  let B : Matrix Unit (Fin m) ℝ := Matrix.of fun _ j => v j
  let C : Matrix (Fin m) Unit ℝ := Matrix.of fun i _ => v i
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => Q i.succ j.succ
  have hQsym : ∀ i j, Q i j = Q j i := fun i j => by
    have h := congr_fun (congr_fun hQ.isHermitian.eq j) i
    simpa using h
  let e : Unit ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := fun s => by rcases s with ⟨⟩ | i <;> simp
      right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
  have hQblock : Q.submatrix e e = Matrix.fromBlocks A B C R := by
    ext x y
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;>
      simp [e, A, B, C, R, a, v, hQsym]
  rw [← Matrix.det_submatrix_equiv_self e Q, hQblock]
  have hdetA : A.det = a := by simp [A, Matrix.det_unique]
  let _ : Invertible A.det := by rw [hdetA]; exact invertibleOfNonzero ha.ne'
  let _ : Invertible A := Matrix.invertibleOfDetInvertible A
  rw [Matrix.det_fromBlocks₁₁, hdetA]
  have hinvA : ⅟A = Matrix.of fun (_ _ : Unit) => a⁻¹ := by
    apply invOf_eq_right_inv
    ext ⟨⟩ ⟨⟩
    simp [A, Matrix.mul_apply, ha.ne']
  have hschur : R - C * ⅟A * B = schur1 Q := by
    rw [hinvA]
    ext i j
    simp [R, B, C, schur1, Matrix.mul_apply, Matrix.vecMulVec_apply]
    ring
  rw [hschur]

/-- Positive-definite matrices are invertible and have strictly positive determinant. -/
lemma det_pos_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    0 < Q.det := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [det_eq_topLeft_mul_schur1 hQ]
    exact mul_pos hQ.diag_pos (ih (schur1_posDef hQ))

/-- PosDef matrices have a positive quadratic lower bound `c * ∑ i, (x i)^2 ≤ quadForm Q x`,
yielding rapid exponential decay / absolute summability over `Fin n → ℤ`. -/
lemma exists_pos_lower_bound_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * (∑ i : Fin n, (x i) ^ 2) ≤ quadForm Q x := by
  induction n with
  | zero => exact ⟨1, one_pos, fun _ => by simp [quadForm]⟩
  | succ m ih =>
    set a : ℝ := Q 0 0
    have ha : 0 < a := hQ.diag_pos
    set v : Fin m → ℝ := fun i => Q 0 i.succ
    obtain ⟨cS, hcS, hS_lb⟩ := ih (schur1_posDef hQ)
    set B : ℝ := ∑ i : Fin m, (v i) ^ 2
    have hCS : ∀ x' : Fin m → ℝ, (v ⬝ᵥ x') ^ 2 ≤ B * (∑ i : Fin m, (x' i) ^ 2) := fun x' => by
      simpa [dotProduct, B] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x'
    -- With `δ = min 1 (cS / (2 * (B / a + 1)))`, `δ * (B / a) ≤ cS / 2` and `δ ≤ 1`.
    set δ : ℝ := min 1 (cS / (2 * (B / a + 1)))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_B : δ * (B / a) ≤ cS / 2 := by
      have h1 : δ ≤ cS / (2 * (B / a + 1)) := min_le_right _ _
      have hden : 0 < B / a + 1 := by positivity
      have ha0 : a ≠ 0 := ha.ne'
      have hba : B + a ≠ 0 := by positivity
      calc δ * (B / a) ≤ (cS / (2 * (B / a + 1))) * (B / a) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (cS / (2 * (B / a + 1))) * (B / a + 1) := by gcongr; linarith
        _ = cS / 2 := by field_simp
    refine ⟨min (a * δ / 2) (cS / 2), lt_min (by positivity) (by positivity), fun x => ?_⟩
    set x₀ := x 0
    set x' : Fin m → ℝ := fun i => x i.succ
    have hx_eq : x = Fin.cons x₀ x' := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [x₀, x']
    rw [hx_eq, schur1_quad_split hQ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hsq_ineq : (1 / 2 : ℝ) * x₀ ^ 2 - (a⁻¹ * (v ⬝ᵥ x')) ^ 2 ≤ (x₀ + a⁻¹ * (v ⬝ᵥ x')) ^ 2 := by
      nlinarith [sq_nonneg (x₀ / 2 + a⁻¹ * (v ⬝ᵥ x'))]
    have hterm1 : (a * δ / 2) * x₀ ^ 2 - δ * (B / a) * (∑ i : Fin m, (x' i) ^ 2) ≤
        a * (x₀ + a⁻¹ * (v ⬝ᵥ x')) ^ 2 := by
      have h1 : δ * (a * (x₀ + a⁻¹ * (v ⬝ᵥ x')) ^ 2) ≤ a * (x₀ + a⁻¹ * (v ⬝ᵥ x')) ^ 2 :=
        mul_le_of_le_one_left (by positivity) hδ_le1
      have h2 : a * (a⁻¹ * (v ⬝ᵥ x')) ^ 2 ≤ (B / a) * (∑ i : Fin m, (x' i) ^ 2) := by
        have hcs := hCS x'
        have ha0 : a ≠ 0 := ha.ne'
        have hrew : a * (a⁻¹ * (v ⬝ᵥ x')) ^ 2 = (v ⬝ᵥ x') ^ 2 / a := by field_simp
        rw [hrew, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hcs ha.le
      have h3 : δ * (a * ((1 / 2 : ℝ) * x₀ ^ 2 - (a⁻¹ * (v ⬝ᵥ x')) ^ 2)) ≤
          δ * (a * (x₀ + a⁻¹ * (v ⬝ᵥ x')) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_ineq ha.le) hδ_pos.le
      have h4 : δ * (a * (a⁻¹ * (v ⬝ᵥ x')) ^ 2) ≤
          δ * ((B / a) * (∑ i : Fin m, (x' i) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 hδ_pos.le
      linarith
    have hterm2 := hS_lb x'
    have hc1 : min (a * δ / 2) (cS / 2) ≤ a * δ / 2 := min_le_left _ _
    have hc2 : min (a * δ / 2) (cS / 2) ≤ cS / 2 := min_le_right _ _
    have hsum_nn : 0 ≤ ∑ i : Fin m, (x' i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg x₀]

private lemma summable_prod_of_1d {n : ℕ} (f : Fin n → ℤ → ℝ)
    (hnn : ∀ i k, 0 ≤ f i k) (hs : ∀ i, Summable (f i)) :
    Summable (fun x : Fin n → ℤ => ∏ i : Fin n, f i (x i)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ m ih =>
    let e : (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← e.summable_iff]
    have htail := ih (fun i => f i.succ) (fun i k => hnn i.succ k) (fun i => hs i.succ)
    have hmul := Summable.mul_of_nonneg (hs 0) htail (hnn 0)
      (fun _ => Finset.prod_nonneg fun i _ => hnn i.succ _)
    refine hmul.congr fun ⟨k, x'⟩ => ?_
    simp [e, Fin.prod_univ_succ]

/-- Exponential summability of `exp (-π * quadForm Q (intVec x - b))` over `Fin n → ℤ`. -/
lemma summable_exp_neg_pi_quadForm_shift {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (b : Fin n → ℝ) :
    Summable (fun x : Fin n → ℤ => Real.exp (-Real.pi * quadForm Q (intVec x - b))) := by
  obtain ⟨c, hc, hlb⟩ := exists_pos_lower_bound_of_posDef hQ
  have h1d : ∀ i : Fin n,
      Summable (fun k : ℤ => Real.exp (-Real.pi * c * ((k : ℝ) - b i) ^ 2)) := by
    intro i
    have hbase : Summable (fun k : ℤ => Real.exp (-(Real.pi * c / 2) * (k : ℝ) ^ 2)) := by
      have hdom : Summable (fun k : ℤ => (1 + (Real.pi * c / 2) * (k : ℝ) ^ 2)⁻¹) := by
        have hnat : Summable (fun m : ℕ => (1 + (Real.pi * c / 2) * (m : ℝ) ^ 2)⁻¹) := by
          have h2 : Summable (fun m : ℕ => (Real.pi * c / 2)⁻¹ * ((m : ℝ) ^ 2)⁻¹) :=
            (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _
          have h0 : Summable (fun m : ℕ => if m = 0 then (1 : ℝ) else 0) :=
            summable_of_ne_finset_zero (s := {0}) fun b hb => by simp at hb; simp [hb]
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (h2.add h0)
          by_cases hm : m = 0
          · subst hm; simp
          · have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
            have hle : (1 + (Real.pi * c / 2) * (m : ℝ) ^ 2)⁻¹ ≤
                (Real.pi * c / 2)⁻¹ * ((m : ℝ) ^ 2)⁻¹ := by
              rw [← mul_inv]
              exact inv_anti₀ (by positivity) (by linarith)
            simp only [hm, ↓reduceIte, add_zero]
            exact hle
        refine Summable.of_nat_of_neg_add_one (by simpa using hnat) ?_
        refine (hnat.comp_injective Nat.succ_injective).congr fun m => ?_
        simp only [Function.comp_apply, Int.cast_neg, Int.cast_add, Int.cast_natCast,
          Int.cast_one, neg_sq, Nat.cast_succ]
      refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun k => ?_) hdom
      rw [neg_mul, Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      have := Real.add_one_le_exp ((Real.pi * c / 2) * (k : ℝ) ^ 2)
      linarith
    have hconst := hbase.mul_left (Real.exp (Real.pi * c * (b i) ^ 2))
    refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun k => ?_) hconst
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (1 / 2 : ℝ) * (k : ℝ) ^ 2 - (b i) ^ 2 ≤ ((k : ℝ) - b i) ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) / 2 - b i)]
    have hpc : 0 < Real.pi * c := by positivity
    nlinarith only [hsq, hpc]
  have hprod : Summable (fun x : Fin n → ℤ =>
      ∏ i : Fin n, Real.exp (-Real.pi * c * ((x i : ℝ) - b i) ^ 2)) :=
    summable_prod_of_1d (fun i k => Real.exp (-Real.pi * c * ((k : ℝ) - b i) ^ 2))
      (fun _ _ => Real.exp_nonneg _) h1d
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun x => ?_) hprod
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hq := hlb (intVec x - b)
  simp only [Pi.sub_apply, intVec] at hq
  rw [← Finset.mul_sum]
  nlinarith [Real.pi_pos]

/-- **Multivariate Positive-Definite Gaussian Poisson Summation on `ℤ^n`**:
for every `n : ℕ`, positive-definite symmetric real matrix `Q : Matrix (Fin n) (Fin n) ℝ`, and
shift `b : Fin n → ℝ`,
```
∑' x : Fin n → ℤ, cexp (-π * quadForm Q (intVec x) + 2πi * (b ⬝ᵥ intVec x)) =
  (Real.sqrt Q.det : ℂ)⁻¹ *
    ∑' y : Fin n → ℤ, cexp (-π * quadForm Q⁻¹ (intVec y - b)).
``` -/
theorem tsum_cexp_neg_pi_quadForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef)
    (b : Fin n → ℝ) :
    (∑' x : Fin n → ℤ,
      Complex.exp (-(Real.pi : ℂ) * (quadForm Q (intVec x) : ℂ) +
        2 * (Real.pi : ℂ) * I * ((b ⬝ᵥ intVec x : ℝ) : ℂ))) =
    (Real.sqrt Q.det : ℂ)⁻¹ *
      ∑' y : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) * (quadForm Q⁻¹ (intVec y - b) : ℂ)) := by
  induction n with
  | zero =>
    simp [quadForm, dotProduct]
  | succ m ih =>
    set a : ℝ := Q 0 0
    have ha : 0 < a := hQ.diag_pos
    set v : Fin m → ℝ := fun i => Q 0 i.succ
    set R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => Q i.succ j.succ
    set S : Matrix (Fin m) (Fin m) ℝ := schur1 Q
    have hQsym : ∀ i j, Q i j = Q j i := fun i j => by
      have h := congr_fun (congr_fun hQ.isHermitian.eq j) i
      simpa using h
    have hS_posDef : S.PosDef := schur1_posDef hQ
    have hS_det : 0 < S.det := det_pos_of_posDef hS_posDef
    have hQ_det : 0 < Q.det := det_pos_of_posDef hQ
    have hdet_eq : Q.det = a * S.det := det_eq_topLeft_mul_schur1 hQ
    -- Block quadratic identity for `Q⁻¹`:
    have hQinv_quad : ∀ (w₀ : ℝ) (w' : Fin m → ℝ),
        quadForm Q⁻¹ (Fin.cons w₀ w') =
          w₀ ^ 2 / a + quadForm S⁻¹ (w' - (w₀ / a) • v) := by
      intro w₀ w'
      have hQunit : IsUnit Q.det := hQ_det.ne'.isUnit
      have hSunit : IsUnit S.det := hS_det.ne'.isUnit
      set z' : Fin m → ℝ := S⁻¹ *ᵥ (w' - (w₀ / a) • v)
      set z₀ : ℝ := a⁻¹ * (w₀ - v ⬝ᵥ z')
      have hQz : Q *ᵥ Fin.cons z₀ z' = Fin.cons w₀ w' := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          change a * z₀ + v ⬝ᵥ z' = w₀
          simp only [z₀]; field_simp [ha.ne']; ring
        · intro j
          simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have hS_mul : (S *ᵥ z') j = w' j - (w₀ / a) * v j := by
            have hSz : S *ᵥ z' = w' - (w₀ / a) • v := by
              simp only [z', mulVec_mulVec, Matrix.mul_nonsing_inv S hSunit, one_mulVec]
            simpa using congr_fun hSz j
          have hS_def : (S *ᵥ z') j = (∑ k : Fin m, R j k * z' k) - a⁻¹ * v j * (v ⬝ᵥ z') := by
            simp only [S, schur1, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
              Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul, sub_mul,
              Finset.sum_sub_distrib, R]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          have hQj0 : Q j.succ 0 = v j := hQsym j.succ 0
          rw [hQj0]
          change v j * z₀ + ∑ k : Fin m, R j k * z' k = w' j
          simp only [z₀]
          linarith [show (w₀ / a) * v j = v j * (a⁻¹ * w₀) by ring]
      have hQinv_eq : Q⁻¹ *ᵥ Fin.cons w₀ w' = Fin.cons z₀ z' := by
        rw [← hQz, mulVec_mulVec, Matrix.nonsing_inv_mul Q hQunit, one_mulVec]
      unfold quadForm
      rw [hQinv_eq]
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hdot_eq : (w' - (w₀ / a) • v) ⬝ᵥ z' =
          (∑ i : Fin m, w' i * z' i) - (w₀ / a) * (v ⬝ᵥ z') := by
        simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
          Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      have h1 : w₀ * z₀ + ∑ i : Fin m, w' i * z' i =
          w₀ ^ 2 / a + (w' - (w₀ / a) • v) ⬝ᵥ z' := by
        rw [hdot_eq]; simp only [z₀]; field_simp [ha.ne']; ring
      simpa [z', dotProduct] using h1
    -- Split `Fin (m + 1) → ℤ` as `ℤ × (Fin m → ℤ)`, apply 1D Poisson on `x₀`, then IH on `x'`.
    let eZ : (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    set b₀ : ℝ := b 0
    set b' : Fin m → ℝ := fun i => b i.succ
    have hnorm_lhs : Summable (fun x : Fin (m + 1) → ℤ =>
        ‖Complex.exp (-(Real.pi : ℂ) * (quadForm Q (intVec x) : ℂ) +
          2 * (Real.pi : ℂ) * I * ((b ⬝ᵥ intVec x : ℝ) : ℂ))‖) := by
      refine (summable_exp_neg_pi_quadForm_shift hQ 0).congr fun x => ?_
      rw [Complex.norm_exp]
      simp [sub_zero]
    have hlhs_summ : Summable (fun p : ℤ × (Fin m → ℤ) =>
        Complex.exp (-(Real.pi : ℂ) * (quadForm Q (intVec (eZ (p.1, p.2))) : ℂ) +
          2 * (Real.pi : ℂ) * I * ((b ⬝ᵥ intVec (eZ (p.1, p.2)) : ℝ) : ℂ))) :=
      (eZ.summable_iff.mpr hnorm_lhs.of_norm)
    rw [← eZ.tsum_eq, ← (Equiv.prodComm (Fin m → ℤ) ℤ).tsum_eq]
    change ∑' p : (Fin m → ℤ) × ℤ,
        Complex.exp (-(Real.pi : ℂ) * (quadForm Q (intVec (eZ p.swap)) : ℂ) +
          2 * (Real.pi : ℂ) * I * ((b ⬝ᵥ intVec (eZ p.swap) : ℝ) : ℂ)) = _
    rw [hlhs_summ.prod_symm.tsum_prod'
      (fun x' => hlhs_summ.prod_symm.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
    simp only [Prod.swap_prod_mk]
    have hS_quad_eq : ∀ x' : Fin m → ℤ,
        quadForm S (intVec x') = quadForm R (intVec x') - a⁻¹ * (v ⬝ᵥ intVec x') ^ 2 := by
      intro x'
      unfold quadForm
      simp only [S, schur1, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_sub, R]
      congr 1
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hinner_x0 : ∀ x' : Fin m → ℤ,
        (∑' x₀ : ℤ, Complex.exp (-(Real.pi : ℂ) * (quadForm Q (intVec (eZ (x₀, x'))) : ℂ) +
          2 * (Real.pi : ℂ) * I * ((b ⬝ᵥ intVec (eZ (x₀, x')) : ℝ) : ℂ))) =
        (Real.sqrt a : ℂ)⁻¹ *
          ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (((k : ℝ) - b₀ : ℝ) : ℂ) ^ 2) *
            Complex.exp (-(Real.pi : ℂ) * (quadForm S (intVec x') : ℂ) +
              2 * (Real.pi : ℂ) * I *
                (((b' + (((k : ℝ) - b₀) / a) • v) ⬝ᵥ intVec x' : ℝ) : ℂ)) := by
      intro x'
      set u : ℝ := a⁻¹ * (v ⬝ᵥ intVec x')
      set c : ℂ := ((-a * u : ℝ) : ℂ) + I * (b₀ : ℂ)
      have hterm : ∀ x₀ : ℤ,
          Complex.exp (-(Real.pi : ℂ) * (quadForm Q (intVec (eZ (x₀, x'))) : ℂ) +
            2 * (Real.pi : ℂ) * I * ((b ⬝ᵥ intVec (eZ (x₀, x')) : ℝ) : ℂ)) =
          Complex.exp (-(Real.pi : ℂ) * (quadForm R (intVec x') : ℂ) +
            2 * (Real.pi : ℂ) * I * ((b' ⬝ᵥ intVec x' : ℝ) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (x₀ : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * c * (x₀ : ℂ)) := by
        intro x₀
        rw [← Complex.exp_add]
        congr 1
        have heZ_vec : intVec (eZ (x₀, x')) = Fin.cons (x₀ : ℝ) (intVec x') := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [intVec, eZ]
        have hq := schur1_quad_split hQ (x₀ : ℝ) (intVec x')
        have hdot : b ⬝ᵥ intVec (eZ (x₀, x')) = b₀ * (x₀ : ℝ) + b' ⬝ᵥ intVec x' := by
          rw [heZ_vec]
          simp [dotProduct, Fin.sum_univ_succ, b₀, b']
        rw [hdot, heZ_vec, hq, hS_quad_eq x']
        simp only [c, u]
        push_cast
        dsimp only [a, v]
        have ha0 : (Q 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        field_simp
        ring
      simp_rw [hterm, tsum_mul_left]
      have h1d := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha) c
      rw [h1d]
      have hsqrt_eq : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ)⁻¹ := by
        rw [one_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
        push_cast; rfl
      rw [hsqrt_eq, ← mul_assoc, mul_comm _ (Real.sqrt a : ℂ)⁻¹, mul_assoc, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun k => ?_
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hdot_new : (b' + (((k : ℝ) - b₀) / a) • v) ⬝ᵥ intVec x' =
          b' ⬝ᵥ intVec x' + (((k : ℝ) - b₀) / a) * (v ⬝ᵥ intVec x') := by
        simp [dotProduct, Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc]
      rw [hS_quad_eq x', hdot_new]
      push_cast
      simp only [c, u]
      have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      field_simp
      ring_nf
      simp [Complex.I_sq]
      ring
    simp_rw [hinner_x0, tsum_mul_left]
    -- Swap `∑' x'` and `∑' k` via absolute summability, then apply IH on `x'`.
    have hmid_summ : Summable (fun p : (Fin m → ℤ) × ℤ =>
        Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (((p.2 : ℝ) - b₀ : ℝ) : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (quadForm S (intVec p.1) : ℂ) +
          2 * (Real.pi : ℂ) * I *
            (((b' + (((p.2 : ℝ) - b₀) / a) • v) ⬝ᵥ intVec p.1 : ℝ) : ℂ))) := by
      have h1 : Summable (fun x' : Fin m → ℤ =>
          Real.exp (-Real.pi * quadForm S (intVec x'))) := by
        simpa [sub_zero] using summable_exp_neg_pi_quadForm_shift hS_posDef 0
      have h2 : Summable (fun k : ℤ => Real.exp (-Real.pi / a * ((k : ℝ) - b₀) ^ 2)) := by
        have hM : (Matrix.of (fun (_ _ : Fin 1) => a⁻¹)).PosDef := by
          refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; simp) fun z hz => ?_
          have hz0 : z 0 ≠ 0 := fun h => hz (by ext i; fin_cases i; exact h)
          simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply,
            Pi.star_apply, star_trivial]
          nlinarith [inv_pos.mpr ha, mul_self_pos.mpr hz0]
        have hs := summable_exp_neg_pi_quadForm_shift hM (fun _ => b₀)
        let e1 : ℤ ≃ (Fin 1 → ℤ) :=
          { toFun := fun k _ => k, invFun := fun f => f 0,
            left_inv := fun _ => rfl, right_inv := fun f => by ext i; fin_cases i; rfl }
        refine (e1.summable_iff.mpr hs).congr fun k => ?_
        simp [e1, quadForm, dotProduct, mulVec, intVec]
        ring
      have hprod := Summable.mul_of_nonneg h1 h2
        (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
      refine (hprod.congr fun p => ?_).of_norm
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-(Real.pi : ℂ) / (a : ℂ) * (((p.2 : ℝ) - b₀ : ℝ) : ℂ) ^ 2).re =
          -Real.pi / a * ((p.2 : ℝ) - b₀) ^ 2 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hre2 : (-(Real.pi : ℂ) * (quadForm S (intVec p.1) : ℂ) +
          2 * (Real.pi : ℂ) * I *
            (((b' + (((p.2 : ℝ) - b₀) / a) • v) ⬝ᵥ intVec p.1 : ℝ) : ℂ)).re =
          -Real.pi * quadForm S (intVec p.1) := by
        simp [Complex.add_re, Complex.mul_re]
      rw [hre1, hre2, mul_comm]
    have hmid_summ' : Summable (Function.uncurry fun (x' : Fin m → ℤ) (k : ℤ) =>
        Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (((k : ℝ) - b₀ : ℝ) : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (quadForm S (intVec x') : ℂ) +
          2 * (Real.pi : ℂ) * I *
            (((b' + (((k : ℝ) - b₀) / a) • v) ⬝ᵥ intVec x' : ℝ) : ℂ))) := hmid_summ
    rw [← hmid_summ'.tsum_comm]
    have hinner_ih : ∀ k : ℤ,
        (∑' x' : Fin m → ℤ,
          Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (((k : ℝ) - b₀ : ℝ) : ℂ) ^ 2) *
          Complex.exp (-(Real.pi : ℂ) * (quadForm S (intVec x') : ℂ) +
            2 * (Real.pi : ℂ) * I *
              (((b' + (((k : ℝ) - b₀) / a) • v) ⬝ᵥ intVec x' : ℝ) : ℂ))) =
        (Real.sqrt S.det : ℂ)⁻¹ *
          ∑' y' : Fin m → ℤ,
            Complex.exp (-(Real.pi : ℂ) *
              (quadForm Q⁻¹ (intVec (eZ (k, y')) - b) : ℂ)) := by
      intro k
      rw [tsum_mul_left, ih S hS_posDef (b' + (((k : ℝ) - b₀) / a) • v)]
      rw [← mul_assoc, mul_comm _ (Real.sqrt S.det : ℂ)⁻¹, mul_assoc, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun y' => ?_
      rw [← Complex.exp_add]
      congr 1
      have heZ_sub : intVec (eZ (k, y')) - b = Fin.cons ((k : ℝ) - b₀) (intVec y' - b') := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [intVec, eZ, b₀, b']
      have hqinv := hQinv_quad ((k : ℝ) - b₀) (intVec y' - b')
      have hsub_eq : intVec y' - (b' + (((k : ℝ) - b₀) / a) • v) =
          (intVec y' - b') - (((k : ℝ) - b₀) / a) • v := by ext i; simp; ring
      rw [heZ_sub, hqinv, hsub_eq]
      push_cast
      ring
    simp_rw [hinner_ih, tsum_mul_left, ← mul_assoc]
    have hsqrt_prod : (Real.sqrt a : ℂ)⁻¹ * (Real.sqrt S.det : ℂ)⁻¹ = (Real.sqrt Q.det : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul ha.le, ← hdet_eq]
    rw [hsqrt_prod]
    congr 1
    -- Recombine `∑' k, ∑' y'` into `∑' y : Fin (m + 1) → ℤ`.
    have hQinv_posDef : Q⁻¹.PosDef := by
      have hQunit : IsUnit Q.det := hQ_det.ne'.isUnit
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw => ?_
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hQ.isHermitian.eq]
      · set z := Q⁻¹ *ᵥ w
        have hz_ne : z ≠ 0 := by
          intro h0
          apply hw
          calc w = (Q * Q⁻¹) *ᵥ w := by rw [Matrix.mul_nonsing_inv Q hQunit, one_mulVec]
            _ = Q *ᵥ z := by rw [mulVec_mulVec]
            _ = 0 := by rw [h0, mulVec_zero]
        have hpos := quadForm_pos_of_posDef hQ hz_ne
        have hQz : Q *ᵥ z = w := by
          simp only [z, mulVec_mulVec, Matrix.mul_nonsing_inv Q hQunit, one_mulVec]
        have hdot_sym : z ⬝ᵥ (Q *ᵥ z) = (Q *ᵥ z) ⬝ᵥ z := by
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [quadForm, hdot_sym, hQz] at hpos
        exact hpos
    have hrhs_summ : Summable (fun p : ℤ × (Fin m → ℤ) =>
        Complex.exp (-(Real.pi : ℂ) * (quadForm Q⁻¹ (intVec (eZ p) - b) : ℂ))) := by
      have hr := summable_exp_neg_pi_quadForm_shift hQinv_posDef b
      have hC : Summable (fun y : Fin (m + 1) → ℤ =>
          Complex.exp (-(Real.pi : ℂ) * (quadForm Q⁻¹ (intVec y - b) : ℂ))) := by
        refine (hr.congr fun y => ?_).of_norm
        rw [Complex.norm_exp]
        simp
      exact eZ.summable_iff.mpr hC
    rw [← hrhs_summ.tsum_prod'
      (fun k => hrhs_summ.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
    exact Equiv.tsum_eq eZ
      (fun y : Fin (m + 1) → ℤ =>
        Complex.exp (-(Real.pi : ℂ) * (quadForm Q⁻¹ (intVec y - b) : ℂ)))

end

end ArtinLayerB

