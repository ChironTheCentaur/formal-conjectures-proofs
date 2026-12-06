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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Erdős Problem 1133: Robust Polynomial Interpolation and Norming Sets on `[-1, 1]`

Clean-room standalone formalization of both theorems from
`FormalConjectures/ErdosProblems/1133.lean`:

* `Erdos1133.erdos_1133` (Yang 2026 [arXiv:2609.14769, Theorem 2.1]): robust polynomial
  interpolation on `[-1, 1]`, including repeated nodes.
* `Erdos1133.erdos_1133.variants.weaker` (Erdős 1967): norming-set lower bound for
  degree-`n` polynomials evaluated at `⌊(1 + ε) n⌋` nodes in `[-1, 1]`.

## Proof architecture

Both theorems are proved using exact discrete trigonometric averaging on `2 N` equispaced
angles `s π / N`, an orthonormal Chebyshev basis, and `L`-spaced modulated Gibbs/Fejér test
kernels `kernelF` and `kernelPsi`:

1. For `erdos_1133`, we form the Chebyshev evaluation matrix `E` and take the spectral
   decomposition of `E * Eᵀ`. Averaging over Rademacher sign vectors `y ∈ {-1, 1}ⁿ` yields
   a master trace bound on small eigenvalues, controlling the codimension `D` of the large-
   singular-value subspace `G`. Testing the truncated pseudoinverse against `(kernelF, kernelPsi)`
   and averaging over the frequency spacing `L` produces a logarithmic lower bound exceeding `2 C`.
2. For `erdos_1133.variants.weaker`, Hahn–Banach extension on `(Fin m → ℝ, ‖·‖_∞)` produces
   `ℓ¹`-bounded reproducing weights `w_s` for degree-`≤ n` polynomials. Defining averaged
   weights `α_i` and decomposing high-frequency Chebyshev vectors into the `(n + 1)`-dimensional
   evaluation subspace and its `≤ ε n`-dimensional orthogonal complement yields a Hilbert–Schmidt
   bound via Bessel's inequality, which again contradicts the logarithmic lower bound obtained by
   averaging `(kernelF, kernelPsi)` over `L`.
-/

@[expose] public section

open Filter Set
open scoped Matrix

namespace Erdos1133

/-! ### Discrete trigonometric averaging and orthogonality -/

private noncomputable def trigGrid (N : ℕ) (s : Fin (2 * N)) : ℝ :=
  (s : ℝ) * Real.pi / (N : ℝ)

private noncomputable def trigAvg (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ s : Fin (2 * N), f (trigGrid N s)

private lemma trigAvg_const (N : ℕ) (hN : 0 < N) (c : ℝ) :
    trigAvg N (fun _ => c) = c := by
  unfold trigAvg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  push_cast
  field_simp [hN0]

private lemma trigAvg_add (N : ℕ) (f g : ℝ → ℝ) :
    trigAvg N (fun φ => f φ + g φ) = trigAvg N f + trigAvg N g := by
  unfold trigAvg
  rw [Finset.sum_add_distrib, mul_add]

private lemma trigAvg_sub (N : ℕ) (f g : ℝ → ℝ) :
    trigAvg N (fun φ => f φ - g φ) = trigAvg N f - trigAvg N g := by
  unfold trigAvg
  rw [Finset.sum_sub_distrib, mul_sub]

private lemma trigAvg_const_mul (N : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    trigAvg N (fun φ => c * f φ) = c * trigAvg N f := by
  unfold trigAvg
  rw [← Finset.mul_sum]
  ring

private lemma trigAvg_finset_sum {ι : Type*} (N : ℕ) (S : Finset ι) (f : ι → ℝ → ℝ) :
    trigAvg N (fun φ => ∑ i ∈ S, f i φ) = ∑ i ∈ S, trigAvg N (f i) := by
  unfold trigAvg
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma trigAvg_mono (N : ℕ) {f g : ℝ → ℝ} (h : ∀ φ, f φ ≤ g φ) :
    trigAvg N f ≤ trigAvg N g := by
  unfold trigAvg
  apply mul_le_mul_of_nonneg_left
  · exact Finset.sum_le_sum fun s _ => h _
  · positivity

private lemma abs_trigAvg_le (N : ℕ) (f : ℝ → ℝ) :
    |trigAvg N f| ≤ trigAvg N (fun φ => |f φ|) := by
  unfold trigAvg
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private lemma trigAvg_le_of_bound (N : ℕ) (hN : 0 < N) {f : ℝ → ℝ} {B : ℝ}
    (h : ∀ s : Fin (2 * N), f (trigGrid N s) ≤ B) :
    trigAvg N f ≤ B := by
  calc
    trigAvg N f ≤ trigAvg N (fun _ => B) := by
      unfold trigAvg
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => h s) (by positivity)
    _ = B := trigAvg_const N hN B

private lemma sum_cos_trigGrid_eq_zero (N a : ℕ) (ha0 : 0 < a) (ha : a < 2 * N) :
    ∑ s : Fin (2 * N), Real.cos ((a : ℝ) * trigGrid N s) = 0 := by
  have hN : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  set α : ℝ := (a : ℝ) * Real.pi / (N : ℝ)
  have hα_pos : 0 < α / 2 := by
    have : (0 : ℝ) < a := Nat.cast_pos.mpr ha0
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  have hα_lt : α / 2 < Real.pi := by
    have h1 : (a : ℝ) < 2 * (N : ℝ) := by exact_mod_cast ha
    have h2 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp [α]
    rw [div_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) * 2)]
    nlinarith
  have hsin_ne : 2 * Real.sin (α / 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt))
  apply mul_left_cancel₀ hsin_ne
  rw [mul_zero, Finset.mul_sum]
  simp only [trigGrid]
  rw [Fin.sum_univ_eq_sum_range (f := fun s : ℕ =>
    2 * Real.sin (α / 2) * Real.cos ((a : ℝ) * ((s : ℝ) * Real.pi / (N : ℝ))))]
  have hstep : ∀ s : ℕ,
      2 * Real.sin (α / 2) * Real.cos ((a : ℝ) * ((s : ℝ) * Real.pi / (N : ℝ))) =
        Real.sin ((((s + 1 : ℕ) : ℝ) - 1 / 2) * α) - Real.sin (((s : ℝ) - 1 / 2) * α) := by
    intro s
    have harg : (a : ℝ) * ((s : ℝ) * Real.pi / (N : ℝ)) = (s : ℝ) * α := by
      dsimp [α]; ring
    rw [harg, Real.two_mul_sin_mul_cos]
    have h1 : α / 2 - (s : ℝ) * α = -(((s : ℝ) - 1 / 2) * α) := by ring
    have h2 : α / 2 + (s : ℝ) * α = (((s + 1 : ℕ) : ℝ) - 1 / 2) * α := by push_cast; ring
    rw [h1, h2, Real.sin_neg]
    ring
  simp_rw [hstep]
  rw [Finset.sum_range_sub (fun s : ℕ => Real.sin (((s : ℝ) - 1 / 2) * α))]
  have hper : (((2 * N : ℕ) : ℝ) - 1 / 2) * α = (((0 : ℕ) : ℝ) - 1 / 2) * α + (a : ℕ) * (2 * Real.pi) := by
    dsimp [α]
    push_cast
    field_simp [hN0]
    ring
  rw [hper, Real.sin_add_nat_mul_two_pi, sub_self]

private lemma sum_sin_trigGrid_eq_zero (N a : ℕ) (ha0 : 0 < a) (ha : a < 2 * N) :
    ∑ s : Fin (2 * N), Real.sin ((a : ℝ) * trigGrid N s) = 0 := by
  have hN : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  set α : ℝ := (a : ℝ) * Real.pi / (N : ℝ)
  have hα_pos : 0 < α / 2 := by
    have : (0 : ℝ) < a := Nat.cast_pos.mpr ha0
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  have hα_lt : α / 2 < Real.pi := by
    have h1 : (a : ℝ) < 2 * (N : ℝ) := by exact_mod_cast ha
    have h2 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp [α]
    rw [div_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) * 2)]
    nlinarith
  have hsin_ne : 2 * Real.sin (α / 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt))
  apply mul_left_cancel₀ hsin_ne
  rw [mul_zero, Finset.mul_sum]
  simp only [trigGrid]
  rw [Fin.sum_univ_eq_sum_range (f := fun s : ℕ =>
    2 * Real.sin (α / 2) * Real.sin ((a : ℝ) * ((s : ℝ) * Real.pi / (N : ℝ))))]
  have hstep : ∀ s : ℕ,
      2 * Real.sin (α / 2) * Real.sin ((a : ℝ) * ((s : ℝ) * Real.pi / (N : ℝ))) =
        (-Real.cos ((((s + 1 : ℕ) : ℝ) - 1 / 2) * α)) - (-Real.cos (((s : ℝ) - 1 / 2) * α)) := by
    intro s
    have harg : (a : ℝ) * ((s : ℝ) * Real.pi / (N : ℝ)) = (s : ℝ) * α := by
      dsimp [α]; ring
    rw [harg, Real.two_mul_sin_mul_sin]
    have h1 : α / 2 - (s : ℝ) * α = -(((s : ℝ) - 1 / 2) * α) := by ring
    have h2 : α / 2 + (s : ℝ) * α = (((s + 1 : ℕ) : ℝ) - 1 / 2) * α := by push_cast; ring
    rw [h1, h2, Real.cos_neg]
    ring
  simp_rw [hstep]
  rw [Finset.sum_range_sub (fun s : ℕ => -Real.cos (((s : ℝ) - 1 / 2) * α))]
  have hper : (((2 * N : ℕ) : ℝ) - 1 / 2) * α = (((0 : ℕ) : ℝ) - 1 / 2) * α + (a : ℕ) * (2 * Real.pi) := by
    dsimp [α]
    push_cast
    field_simp [hN0]
    ring
  rw [hper, Real.cos_add_nat_mul_two_pi, sub_self]

private lemma trigAvg_cos_eq_zero (N a : ℕ) (ha0 : 0 < a) (ha : a < 2 * N) :
    trigAvg N (fun φ => Real.cos ((a : ℝ) * φ)) = 0 := by
  unfold trigAvg
  rw [sum_cos_trigGrid_eq_zero N a ha0 ha, mul_zero]

private lemma trigAvg_sin_eq_zero (N a : ℕ) (ha0 : 0 < a) (ha : a < 2 * N) :
    trigAvg N (fun φ => Real.sin ((a : ℝ) * φ)) = 0 := by
  unfold trigAvg
  rw [sum_sin_trigGrid_eq_zero N a ha0 ha, mul_zero]

private lemma trigAvg_cos_sub_shift_eq_zero (N a : ℕ) (t : ℝ) (ha0 : 0 < a) (ha : a < 2 * N) :
    trigAvg N (fun φ => Real.cos ((a : ℝ) * (t - φ))) = 0 := by
  have h : (fun φ => Real.cos ((a : ℝ) * (t - φ))) =
      fun φ => Real.cos ((a : ℝ) * t) * Real.cos ((a : ℝ) * φ) +
               Real.sin ((a : ℝ) * t) * Real.sin ((a : ℝ) * φ) := by
    ext φ
    rw [mul_sub, Real.cos_sub]
  rw [h, trigAvg_add, trigAvg_const_mul, trigAvg_const_mul,
      trigAvg_cos_eq_zero N a ha0 ha, trigAvg_sin_eq_zero N a ha0 ha]
  ring

private lemma trigAvg_cos_add_shift_eq_zero (N a : ℕ) (t : ℝ) (ha0 : 0 < a) (ha : a < 2 * N) :
    trigAvg N (fun φ => Real.cos ((a : ℝ) * (t + φ))) = 0 := by
  have h : (fun φ => Real.cos ((a : ℝ) * (t + φ))) =
      fun φ => Real.cos ((a : ℝ) * t) * Real.cos ((a : ℝ) * φ) -
               Real.sin ((a : ℝ) * t) * Real.sin ((a : ℝ) * φ) := by
    ext φ
    rw [mul_add, Real.cos_add]
  rw [h, trigAvg_sub, trigAvg_const_mul, trigAvg_const_mul,
      trigAvg_cos_eq_zero N a ha0 ha, trigAvg_sin_eq_zero N a ha0 ha]
  ring

private lemma trigAvg_cos_mul_cos (N a b : ℕ) (hN : 0 < N)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < 2 * N) :
    trigAvg N (fun φ => Real.cos ((a : ℝ) * φ) * Real.cos ((b : ℝ) * φ)) =
      if a = b then (1 / 2 : ℝ) else 0 := by
  have hprod : (fun φ => Real.cos ((a : ℝ) * φ) * Real.cos ((b : ℝ) * φ)) =
      fun φ => (1 / 2 : ℝ) * (Real.cos (((a : ℝ) - (b : ℝ)) * φ) +
                               Real.cos (((a + b : ℕ) : ℝ) * φ)) := by
    ext φ
    have := Real.two_mul_cos_mul_cos ((a : ℝ) * φ) ((b : ℝ) * φ)
    push_cast
    rw [show (a : ℝ) * φ - (b : ℝ) * φ = ((a : ℝ) - (b : ℝ)) * φ by ring,
        show (a : ℝ) * φ + (b : ℝ) * φ = ((a : ℝ) + (b : ℝ)) * φ by ring] at this
    linarith
  rw [hprod, trigAvg_const_mul, trigAvg_add,
      trigAvg_cos_eq_zero N (a + b) (by omega) hab, add_zero]
  split_ifs with hEq
  · subst hEq
    simp only [sub_self, zero_mul, Real.cos_zero]
    rw [trigAvg_const N hN 1, mul_one]
  · rcases lt_or_gt_of_ne hEq with hlt | hgt
    · have hsub : (fun φ => Real.cos (((a : ℝ) - (b : ℝ)) * φ)) =
          fun φ => Real.cos (((b - a : ℕ) : ℝ) * φ) := by
        ext φ
        rw [Nat.cast_sub (le_of_lt hlt)]
        rw [show ((a : ℝ) - (b : ℝ)) * φ = -(((b : ℝ) - (a : ℝ)) * φ) by ring, Real.cos_neg]
      rw [hsub, trigAvg_cos_eq_zero N (b - a) (by omega) (by omega), mul_zero]
    · have hsub : (fun φ => Real.cos (((a : ℝ) - (b : ℝ)) * φ)) =
          fun φ => Real.cos (((a - b : ℕ) : ℝ) * φ) := by
        ext φ
        rw [Nat.cast_sub (le_of_lt hgt)]
      rw [hsub, trigAvg_cos_eq_zero N (a - b) (by omega) (by omega), mul_zero]

/-! ### Orthonormal Chebyshev basis and polynomials -/

private noncomputable def chebFun (k : ℕ) (φ : ℝ) : ℝ :=
  if k = 0 then 1 else Real.sqrt 2 * Real.cos ((k : ℝ) * φ)

private lemma chebFun_sq_le_two (k : ℕ) (φ : ℝ) : (chebFun k φ) ^ 2 ≤ 2 := by
  unfold chebFun
  split_ifs
  · norm_num
  · rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hc : (Real.cos ((k : ℝ) * φ)) ^ 2 ≤ 1 := Real.cos_sq_le_one ((k : ℝ) * φ)
    nlinarith

private lemma trigAvg_chebFun_mul (N j k : ℕ) (hN : 0 < N) (hjk : j + k < 2 * N) :
    trigAvg N (fun φ => chebFun j φ * chebFun k φ) = if j = k then 1 else 0 := by
  unfold chebFun
  by_cases hj : j = 0 <;> by_cases hk : k = 0
  · subst hj; subst hk
    simp only [↓reduceIte, mul_one]
    exact trigAvg_const N hN 1
  · subst hj
    simp only [↓reduceIte, hk, one_mul]
    simp only [Ne.symm hk, ↓reduceIte]
    rw [trigAvg_const_mul,
        trigAvg_cos_eq_zero N k (Nat.pos_of_ne_zero hk) (by omega), mul_zero]
  · subst hk
    simp only [hj, ↓reduceIte, mul_one]
    rw [trigAvg_const_mul, trigAvg_cos_eq_zero N j (Nat.pos_of_ne_zero hj) (by omega), mul_zero]
  · simp only [hj, hk, ↓reduceIte]
    have hmul : (fun φ => (Real.sqrt 2 * Real.cos ((j : ℝ) * φ)) *
        (Real.sqrt 2 * Real.cos ((k : ℝ) * φ))) =
        fun φ => 2 * (Real.cos ((j : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) := by
      ext φ
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        (Real.sqrt 2 * Real.cos ((j : ℝ) * φ)) * (Real.sqrt 2 * Real.cos ((k : ℝ) * φ))
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.cos ((j : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) := by ring
        _ = 2 * (Real.cos ((j : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) := by rw [hsq]
    rw [hmul, trigAvg_const_mul,
        trigAvg_cos_mul_cos N j k hN (Nat.pos_of_ne_zero hj) (Nat.pos_of_ne_zero hk) hjk]
    split_ifs <;> norm_num

private noncomputable def chebPoly (m : ℕ) (a : Fin (m + 1) → ℝ) : Polynomial ℝ :=
  ∑ k : Fin (m + 1),
    Polynomial.C (if (k : ℕ) = 0 then a k else Real.sqrt 2 * a k) *
      Polynomial.Chebyshev.T ℝ ((k : ℕ) : ℤ)

private lemma natDegree_chebPoly_le (m : ℕ) (a : Fin (m + 1) → ℝ) :
    (chebPoly m a).natDegree ≤ m := by
  unfold chebPoly
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le m, fun k _ => ?_⟩
  dsimp only [Function.comp_apply]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.Chebyshev.natDegree_T]
  simp only [Int.natAbs_natCast]
  exact Nat.lt_succ_iff.mp k.2

private lemma eval_chebPoly_cos (m : ℕ) (a : Fin (m + 1) → ℝ) (φ : ℝ) :
    (chebPoly m a).eval (Real.cos φ) = ∑ k : Fin (m + 1), a k * chebFun k φ := by
  unfold chebPoly chebFun
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos]
  simp only [Int.cast_natCast]
  split_ifs with hk
  · rw [hk]; simp
  · ring

private lemma exists_cheb_coeffs :
    ∀ (m : ℕ) (P : Polynomial ℝ), P.natDegree ≤ m →
      ∃ a : Fin (m + 1) → ℝ, P = chebPoly m a := by
  intro m
  induction m with
  | zero =>
    intro P hP
    refine ⟨fun _ => P.coeff 0, ?_⟩
    unfold chebPoly
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, ↓reduceIte, Nat.cast_zero, Polynomial.Chebyshev.T_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hP)
  | succ m ih =>
    intro P hP
    set Tm : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (((m + 1 : ℕ) : ℤ))
    have hdegT : Tm.natDegree = m + 1 := by
      dsimp [Tm]
      rw [Polynomial.Chebyshev.natDegree_T]
      exact Int.natAbs_natCast (m + 1)
    have hTne : Tm ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdegT
      omega
    have hlc : Tm.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hTne
    set c : ℝ := P.coeff (m + 1) / Tm.leadingCoeff
    set Q : Polynomial ℝ := P - Polynomial.C c * Tm
    have hQdeg : Q.natDegree ≤ m := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      have hk' : m + 1 ≤ k := hk
      dsimp [Q]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk' with rfl | hlt
      · have hTm : Tm.coeff (m + 1) = Tm.leadingCoeff := by
          rw [← hdegT, Polynomial.coeff_natDegree]
        rw [hTm]
        dsimp [c]
        field_simp [hlc]
        ring
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hlt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Tm.natDegree < k)]
        ring
    obtain ⟨a', hQeq⟩ := ih Q hQdeg
    refine ⟨Fin.snoc a' (c / Real.sqrt 2), ?_⟩
    have hPeq : P = Q + Polynomial.C c * Tm := by dsimp [Q]; ring
    rw [hPeq, hQeq]
    unfold chebPoly
    conv_rhs => rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [Fin.snoc_castSucc]
    · simp only [Fin.snoc_last, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte]
      have hsq : Real.sqrt 2 * (c / Real.sqrt 2) = c := by
        have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        field_simp [hne]
      rw [hsq]

private lemma trigAvg_chebPoly_mul (N m : ℕ) (hN : m < N) (a b : Fin (m + 1) → ℝ) :
    trigAvg N (fun φ => (chebPoly m a).eval (Real.cos φ) * (chebPoly m b).eval (Real.cos φ)) =
      ∑ k : Fin (m + 1), a k * b k := by
  have hN0 : 0 < N := by omega
  have hfun : (fun φ => (chebPoly m a).eval (Real.cos φ) * (chebPoly m b).eval (Real.cos φ)) =
      fun φ => ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), (a j * b k) * (chebFun j φ * chebFun k φ) := by
    ext φ
    rw [eval_chebPoly_cos, eval_chebPoly_cos, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfun, trigAvg_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trigAvg_finset_sum]
  have hinner : ∑ k : Fin (m + 1), trigAvg N (fun φ => (a j * b k) * (chebFun j φ * chebFun k φ)) =
      ∑ k : Fin (m + 1), if j = k then a j * b k else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [trigAvg_const_mul, trigAvg_chebFun_mul N j k hN0 (by omega)]
    by_cases hjk : (j : ℕ) = (k : ℕ)
    · have : j = k := Fin.ext hjk
      simp [this]
    · have : j ≠ k := fun h => hjk (congrArg Fin.val h)
      simp [hjk, this]
  rw [hinner]
  simp

private lemma sum_sq_le_of_chebPoly_bound (N m : ℕ) (hN : m < N)
    (a : Fin (m + 1) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z ∈ Icc (-1 : ℝ) 1, |(chebPoly m a).eval z| ≤ C) :
    ∑ k : Fin (m + 1), (a k) ^ 2 ≤ C ^ 2 := by
  have hN0 : 0 < N := by omega
  have h1 : ∑ k : Fin (m + 1), (a k) ^ 2 =
      trigAvg N (fun φ => ((chebPoly m a).eval (Real.cos φ)) ^ 2) := by
    have := trigAvg_chebPoly_mul N m hN a a
    simp_rw [sq]
    exact this.symm
  rw [h1]
  refine trigAvg_le_of_bound N hN0 fun s => ?_
  have hcos : Real.cos (trigGrid N s) ∈ Icc (-1 : ℝ) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hval := hbound _ hcos
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg hC])

/-! ### Elementary Gibbs bound, Fejér kernel, and harmonic sum -/

private lemma sum_sin_mul_bound (ψ : ℝ) (h0 : 0 < ψ) (hpi : ψ < Real.pi) (r : ℕ) :
    |∑ j ∈ Finset.Icc 1 r, Real.sin ((j : ℝ) * ψ)| ≤ Real.pi / ψ := by
  have hhalf_pos : 0 < ψ / 2 := by linarith
  have hhalf_le : ψ / 2 ≤ Real.pi / 2 := by linarith
  have hsin_lb : ψ / Real.pi ≤ Real.sin (ψ / 2) := by
    have h := Real.mul_le_sin (le_of_lt hhalf_pos) hhalf_le
    have hEq : 2 / Real.pi * (ψ / 2) = ψ / Real.pi := by ring
    linarith
  have hsin_pos : 0 < Real.sin (ψ / 2) := lt_of_lt_of_le (by positivity) hsin_lb
  have htel : 2 * Real.sin (ψ / 2) * ∑ j ∈ Finset.Icc 1 r, Real.sin ((j : ℝ) * ψ) =
      Real.cos (ψ / 2) - Real.cos (((r : ℝ) + 1 / 2) * ψ) := by
    induction r with
    | zero => simp [div_eq_inv_mul]
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
      have h2 := Real.two_mul_sin_mul_sin (ψ / 2) (((r + 1 : ℕ) : ℝ) * ψ)
      have ha1 : ψ / 2 - ((r + 1 : ℕ) : ℝ) * ψ = -(((r : ℝ) + 1 / 2) * ψ) := by push_cast; ring
      have ha2 : ψ / 2 + ((r + 1 : ℕ) : ℝ) * ψ = (((r + 1 : ℕ) : ℝ) + 1 / 2) * ψ := by push_cast; ring
      rw [ha1, ha2, Real.cos_neg] at h2
      linarith
  have habs_rhs : |Real.cos (ψ / 2) - Real.cos (((r : ℝ) + 1 / 2) * ψ)| ≤ 2 := by
    calc
      |Real.cos (ψ / 2) - Real.cos (((r : ℝ) + 1 / 2) * ψ)|
          ≤ |Real.cos (ψ / 2)| + |Real.cos (((r : ℝ) + 1 / 2) * ψ)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hmul : 2 * Real.sin (ψ / 2) * |∑ j ∈ Finset.Icc 1 r, Real.sin ((j : ℝ) * ψ)| ≤ 2 := by
    rw [← abs_of_pos (mul_pos two_pos hsin_pos), ← abs_mul, htel]
    exact habs_rhs
  have hle1 : |∑ j ∈ Finset.Icc 1 r, Real.sin ((j : ℝ) * ψ)| ≤ 1 / Real.sin (ψ / 2) := by
    rw [le_div_iff₀ hsin_pos]
    linarith
  refine le_trans hle1 ?_
  rw [div_le_div_iff₀ hsin_pos h0]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have := mul_le_mul_of_nonneg_right hsin_lb (le_of_lt hpi_pos)
  rw [div_mul_cancel₀ _ (ne_of_gt hpi_pos)] at this
  linarith

private lemma abel_sum_Icc (a : ℕ → ℝ) (M K : ℕ) (hMK : M < K) :
    let D : ℕ → ℝ := fun r => ∑ j ∈ Finset.Icc 1 r, a j
    ∑ k ∈ Finset.Icc (M + 1) K, a k / (k : ℝ) =
      D K / (K : ℝ) - D M / ((M + 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.Icc (M + 1) (K - 1), D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
  intro D
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hMK
  induction d with
  | zero =>
    simp only [add_zero, Nat.add_sub_cancel]
    have hIcc1 : Finset.Icc (M + 1) (M + 1) = {M + 1} := Finset.Icc_self _
    have hIcc2 : Finset.Icc (M + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc1, hIcc2, Finset.sum_singleton, Finset.sum_empty, add_zero]
    have hDM : D (M + 1) = D M + a (M + 1) := by
      dsimp [D]
      have hI : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp)]
      ring
    rw [hDM]
    ring
  | succ d ih =>
    have hprev := ih (by omega)
    set K0 : ℕ := M + d + 1
    have hK1 : M + (d + 1) + 1 = K0 + 1 := by omega
    rw [hK1]
    have hI1 : Finset.Icc (M + 1) (K0 + 1) = insert (K0 + 1) (Finset.Icc (M + 1) K0) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hI2 : Finset.Icc (M + 1) (K0 + 1 - 1) = insert K0 (Finset.Icc (M + 1) (K0 - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI1, Finset.sum_insert (by simp), hprev, hI2, Finset.sum_insert (by simp; omega)]
    have hDK : D (K0 + 1) = D K0 + a (K0 + 1) := by
      dsimp [D]
      have hI : Finset.Icc 1 (K0 + 1) = insert (K0 + 1) (Finset.Icc 1 K0) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp)]
      ring
    rw [hDK]
    ring

private lemma abs_sum_sin_div_le_of_pos_lt_pi (K : ℕ) (ψ : ℝ) (h0 : 0 < ψ) (hpi : ψ < Real.pi) :
    |∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * ψ) / (k : ℝ)| ≤ 8 := by
  set M : ℕ := min K ⌊1 / ψ⌋₊
  have hsplit : Finset.Icc 1 K = Finset.Icc 1 M ∪ Finset.Icc (M + 1) K := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    have : M ≤ K := min_le_left _ _
    omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) K) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpart1 : |∑ k ∈ Finset.Icc 1 M, Real.sin ((k : ℝ) * ψ) / (k : ℝ)| ≤ 1 := by
    calc
      |∑ k ∈ Finset.Icc 1 M, Real.sin ((k : ℝ) * ψ) / (k : ℝ)|
          ≤ ∑ k ∈ Finset.Icc 1 M, |Real.sin ((k : ℝ) * ψ) / (k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 M, ψ := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos]
          calc
            |Real.sin ((k : ℝ) * ψ)| ≤ |(k : ℝ) * ψ| := Real.abs_sin_le_abs
            _ = ψ * (k : ℝ) := by rw [abs_of_pos (mul_pos hkpos h0)]; ring
      _ = (M : ℝ) * ψ := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (⌊1 / ψ⌋₊ : ℝ) * ψ := by
          have hM : (M : ℝ) ≤ (⌊1 / ψ⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
          exact mul_le_mul_of_nonneg_right hM (le_of_lt h0)
      _ ≤ (1 / ψ) * ψ := by
          exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (le_of_lt h0)
      _ = 1 := one_div_mul_cancel (ne_of_gt h0)
  have hpart2 : |∑ k ∈ Finset.Icc (M + 1) K, Real.sin ((k : ℝ) * ψ) / (k : ℝ)| ≤ 7 := by
    by_cases hMK : M < K
    · have hMeq : M = ⌊1 / ψ⌋₊ := by
        dsimp [M] at hMK ⊢
        rcases le_total K ⌊1 / ψ⌋₊ with hle | hle
        · rw [min_eq_left hle] at hMK; exact absurd hMK (lt_irrefl _)
        · exact min_eq_right hle
      have hM1 : 1 / ψ < ((M + 1 : ℕ) : ℝ) := by
        rw [hMeq]; push_cast; exact Nat.lt_floor_add_one (1 / ψ)
      rw [abel_sum_Icc (fun j => Real.sin ((j : ℝ) * ψ)) M K hMK]
      set D : ℕ → ℝ := fun r => ∑ j ∈ Finset.Icc 1 r, Real.sin ((j : ℝ) * ψ)
      have hD : ∀ r, |D r| ≤ Real.pi / ψ := fun r => sum_sin_mul_bound ψ h0 hpi r
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_tel : ∑ k ∈ Finset.Icc (M + 1) (K - 1),
          (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
            1 / ((M + 1 : ℕ) : ℝ) - 1 / (K : ℝ) := by
        have h1 : ∀ n : ℕ, M + 1 ≤ n →
            ∑ k ∈ Finset.Icc (M + 1) (n - 1), (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
              1 / ((M + 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
          intro n hn
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          induction d with
          | zero =>
            simp only [add_zero, Nat.add_sub_cancel]
            rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
          | succ d ih =>
            have hI : Finset.Icc (M + 1) (M + 1 + (d + 1) - 1) =
                insert (M + 1 + d) (Finset.Icc (M + 1) (M + 1 + d - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), ih (by omega)]
            push_cast
            ring
        exact h1 K (by omega)
      have hbound_mid :
          |∑ k ∈ Finset.Icc (M + 1) (K - 1), D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤
            (Real.pi / ψ) * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (K : ℝ)) := by
        calc
          |∑ k ∈ Finset.Icc (M + 1) (K - 1), D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))|
              ≤ ∑ k ∈ Finset.Icc (M + 1) (K - 1), |D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc (M + 1) (K - 1), (Real.pi / ψ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_Icc] at hk
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hdiff : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
              have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
              have h1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hkpos hle
              linarith
            rw [abs_mul, abs_of_nonneg hdiff]
            exact mul_le_mul_of_nonneg_right (hD k) hdiff
          _ = (Real.pi / ψ) * ∑ k ∈ Finset.Icc (M + 1) (K - 1), (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
          _ = (Real.pi / ψ) * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (K : ℝ)) := by rw [hsum_tel]
      calc
        |D K / (K : ℝ) - D M / ((M + 1 : ℕ) : ℝ) +
            ∑ k ∈ Finset.Icc (M + 1) (K - 1), D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))|
            ≤ |D K / (K : ℝ) - D M / ((M + 1 : ℕ) : ℝ)| +
              |∑ k ∈ Finset.Icc (M + 1) (K - 1), D k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| :=
          abs_add_le _ _
        _ ≤ (|D K / (K : ℝ)| + |D M / ((M + 1 : ℕ) : ℝ)|) +
            (Real.pi / ψ) * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (K : ℝ)) :=
          add_le_add (abs_sub _ _) hbound_mid
        _ ≤ ((Real.pi / ψ) / (K : ℝ) + (Real.pi / ψ) / ((M + 1 : ℕ) : ℝ)) +
            (Real.pi / ψ) * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (K : ℝ)) := by
          gcongr
          · rw [abs_div, abs_of_pos hKpos]; exact div_le_div_of_nonneg_right (hD K) (le_of_lt hKpos)
          · rw [abs_div, abs_of_pos hM1pos]; exact div_le_div_of_nonneg_right (hD M) (le_of_lt hM1pos)
        _ = 2 * Real.pi * ((1 / ψ) / ((M + 1 : ℕ) : ℝ)) := by ring
        _ ≤ 2 * Real.pi * 1 := by
          have hrat : (1 / ψ) / ((M + 1 : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one hM1pos]; exact le_of_lt hM1
          exact mul_le_mul_of_nonneg_left hrat (by positivity)
        _ ≤ 7 := by linarith [Real.pi_lt_d2]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, abs_zero]
      norm_num
  calc
    |∑ k ∈ Finset.Icc 1 M, Real.sin ((k : ℝ) * ψ) / (k : ℝ) +
        ∑ k ∈ Finset.Icc (M + 1) K, Real.sin ((k : ℝ) * ψ) / (k : ℝ)|
        ≤ |∑ k ∈ Finset.Icc 1 M, Real.sin ((k : ℝ) * ψ) / (k : ℝ)| +
          |∑ k ∈ Finset.Icc (M + 1) K, Real.sin ((k : ℝ) * ψ) / (k : ℝ)| := abs_add_le _ _
    _ ≤ 1 + 7 := add_le_add hpart1 hpart2
    _ = 8 := by norm_num

private lemma abs_sum_sin_div_le (K : ℕ) (ψ : ℝ) :
    |∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * ψ) / (k : ℝ)| ≤ 8 := by
  set q : ℤ := ⌊ψ / (2 * Real.pi)⌋
  set ψ₁ : ℝ := ψ - (q : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hψ₁_nonneg : 0 ≤ ψ₁ := by
    have h := Int.floor_le (ψ / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt h2pi)
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at hmul
    dsimp [ψ₁]; linarith
  have hψ₁_lt : ψ₁ < 2 * Real.pi := by
    have h := Int.lt_floor_add_one (ψ / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_right h h2pi
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at hmul
    dsimp [ψ₁]; linarith
  have hshift : ∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * ψ) / (k : ℝ) =
      ∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * ψ₁) / (k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have harg : (k : ℝ) * ψ = (k : ℝ) * ψ₁ + (((k : ℤ) * q : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp [ψ₁]; push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  rw [hshift]
  rcases eq_or_lt_of_le hψ₁_nonneg with h0 | hpos
  · rw [← h0]; simp
  · rcases lt_trichotomy ψ₁ Real.pi with hlt | heq | hgt
    · exact abs_sum_sin_div_le_of_pos_lt_pi K ψ₁ hpos hlt
    · rw [heq]
      have : ∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * Real.pi) / (k : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Real.sin_nat_mul_pi, zero_div]
      rw [this, abs_zero]; norm_num
    · set ψ₂ : ℝ := 2 * Real.pi - ψ₁
      have hψ₂_pos : 0 < ψ₂ := by dsimp [ψ₂]; linarith
      have hψ₂_lt : ψ₂ < Real.pi := by dsimp [ψ₂]; linarith
      have hneg : ∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * ψ₁) / (k : ℝ) =
          -(∑ k ∈ Finset.Icc 1 K, Real.sin ((k : ℝ) * ψ₂) / (k : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have harg : (k : ℝ) * ψ₁ = -((k : ℝ) * ψ₂) + (k : ℕ) * (2 * Real.pi) := by
          dsimp [ψ₂]; ring
        rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
        ring
      rw [hneg, abs_neg]
      exact abs_sum_sin_div_le_of_pos_lt_pi K ψ₂ hψ₂_pos hψ₂_lt

private noncomputable def fejerKernel (R : ℕ) (ψ : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 (R - 1), (1 - (k : ℝ) / (R : ℝ)) * Real.cos ((k : ℝ) * ψ)

private lemma mul_fejerKernel_eq_sq (R : ℕ) (hR : 1 ≤ R) (ψ : ℝ) :
    (R : ℝ) * fejerKernel R ψ =
      (∑ j ∈ Finset.range R, Real.cos ((j : ℝ) * ψ)) ^ 2 +
      (∑ j ∈ Finset.range R, Real.sin ((j : ℝ) * ψ)) ^ 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hR
  induction r with
  | zero =>
    unfold fejerKernel
    simp
  | succ r ih =>
    have hprev := ih (by omega)
    have hLHS : ((1 + (r + 1) : ℕ) : ℝ) * fejerKernel (1 + (r + 1)) ψ -
        ((1 + r : ℕ) : ℝ) * fejerKernel (1 + r) ψ =
        1 + 2 * ∑ k ∈ Finset.Icc 1 (1 + r), Real.cos ((k : ℝ) * ψ) := by
      unfold fejerKernel
      have h1 : ∀ n : ℕ, 1 ≤ n →
          (n : ℝ) * (1 + 2 * ∑ k ∈ Finset.Icc 1 (n - 1), (1 - (k : ℝ) / (n : ℝ)) * Real.cos ((k : ℝ) * ψ)) =
            (n : ℝ) + 2 * ∑ k ∈ Finset.Icc 1 (n - 1), ((n : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) := by
        intro n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_add, mul_one, ← mul_assoc, mul_comm (n : ℝ) 2, mul_assoc, Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp [hn0]
      rw [h1 (1 + (r + 1)) (by omega), h1 (1 + r) (by omega)]
      have hI : Finset.Icc 1 (1 + (r + 1) - 1) = insert (1 + r) (Finset.Icc 1 (1 + r - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hI2 : Finset.Icc 1 (1 + r) = insert (1 + r) (Finset.Icc 1 (1 + r - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), hI2, Finset.sum_insert (by simp)]
      have hdiff : ∑ k ∈ Finset.Icc 1 (1 + r - 1),
          (((1 + (r + 1) : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) -
          ∑ k ∈ Finset.Icc 1 (1 + r - 1), (((1 + r : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) =
          ∑ k ∈ Finset.Icc 1 (1 + r - 1), Real.cos ((k : ℝ) * ψ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      push_cast at hdiff ⊢
      linarith
    have hRHS :
        (∑ j ∈ Finset.range (1 + (r + 1)), Real.cos ((j : ℝ) * ψ)) ^ 2 +
          (∑ j ∈ Finset.range (1 + (r + 1)), Real.sin ((j : ℝ) * ψ)) ^ 2 -
        ((∑ j ∈ Finset.range (1 + r), Real.cos ((j : ℝ) * ψ)) ^ 2 +
          (∑ j ∈ Finset.range (1 + r), Real.sin ((j : ℝ) * ψ)) ^ 2) =
        1 + 2 * ∑ k ∈ Finset.Icc 1 (1 + r), Real.cos ((k : ℝ) * ψ) := by
      have hrange : 1 + (r + 1) = (1 + r) + 1 := by omega
      rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ]
      set C0 := ∑ j ∈ Finset.range (1 + r), Real.cos ((j : ℝ) * ψ)
      set S0 := ∑ j ∈ Finset.range (1 + r), Real.sin ((j : ℝ) * ψ)
      have hsc : Real.cos (((1 + r : ℕ) : ℝ) * ψ) ^ 2 + Real.sin (((1 + r : ℕ) : ℝ) * ψ) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      have hcross : C0 * Real.cos (((1 + r : ℕ) : ℝ) * ψ) + S0 * Real.sin (((1 + r : ℕ) : ℝ) * ψ) =
          ∑ k ∈ Finset.Icc 1 (1 + r), Real.cos ((k : ℝ) * ψ) := by
        dsimp [C0, S0]
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        have hstep : ∑ j ∈ Finset.range (1 + r),
            (Real.cos ((j : ℝ) * ψ) * Real.cos (((1 + r : ℕ) : ℝ) * ψ) +
             Real.sin ((j : ℝ) * ψ) * Real.sin (((1 + r : ℕ) : ℝ) * ψ)) =
            ∑ j ∈ Finset.range (1 + r), Real.cos (((1 + r - j : ℕ) : ℝ) * ψ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hcos := Real.cos_sub (((1 + r : ℕ) : ℝ) * ψ) ((j : ℝ) * ψ)
          rw [Nat.cast_sub (le_of_lt hj)]
          have harg : (((1 + r : ℕ) : ℝ) - (j : ℝ)) * ψ = ((1 + r : ℕ) : ℝ) * ψ - (j : ℝ) * ψ := by ring
          rw [harg, hcos]
          ring
        rw [hstep]
        refine Finset.sum_bij (fun j _ => 1 + r - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
        · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_range] at hj1 hj2; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨1 + r - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      linarith
    linarith

private lemma fejerKernel_nonneg (R : ℕ) (hR : 1 ≤ R) (ψ : ℝ) : 0 ≤ fejerKernel R ψ := by
  have hpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := mul_fejerKernel_eq_sq R hR ψ
  have hsq : 0 ≤ (R : ℝ) * fejerKernel R ψ := by rw [h]; positivity
  exact nonneg_of_mul_nonneg_right hsq hpos

private lemma log_le_sum_inv (R : ℕ) (hR : 1 ≤ R) :
    Real.log (R : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hR
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (by omega)
    have hI : Finset.Icc 1 (1 + (r + 1) - 1) = insert (1 + r) (Finset.Icc 1 (1 + r - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
    have hpos1 : (0 : ℝ) < ((1 + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos2 : (0 : ℝ) < ((1 + (r + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog : Real.log ((1 + (r + 1) : ℕ) : ℝ) - Real.log ((1 + r : ℕ) : ℝ) ≤
        1 / ((1 + r : ℕ) : ℝ) := by
      rw [← Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have h2 : ((1 + (r + 1) : ℕ) : ℝ) / ((1 + r : ℕ) : ℝ) - 1 = 1 / ((1 + r : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hpos1]; ring
      linarith
    linarith

/-! ### `L`-spaced modulated Gibbs and Fejér kernels -/

private noncomputable def kernelF (m R L : ℕ) (t φ : ℝ) : ℝ :=
  (1 / 16 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
    (1 / (k : ℝ)) *
      (Real.cos (((m - k * L : ℕ) : ℝ) * t) * Real.cos (((m - k * L : ℕ) : ℝ) * φ) -
       Real.cos (((m + k * L : ℕ) : ℝ) * t) * Real.cos (((m + k * L : ℕ) : ℝ) * φ))

private noncomputable def kernelPsi (m R L : ℕ) (t φ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (R - 1),
    (1 - (k : ℝ) / (R : ℝ)) *
      (Real.cos (((m - k * L : ℕ) : ℝ) * t) * Real.cos (((m - k * L : ℕ) : ℝ) * φ) +
       Real.cos (((m + k * L : ℕ) : ℝ) * t) * Real.cos (((m + k * L : ℕ) : ℝ) * φ))

private lemma abs_kernelF_le_one (m R L : ℕ) (hRL : (R - 1) * L ≤ m) (t φ : ℝ) :
    |kernelF m R L t φ| ≤ 1 := by
  have hterm : ∀ k ∈ Finset.Icc 1 (R - 1),
      Real.cos (((m - k * L : ℕ) : ℝ) * t) * Real.cos (((m - k * L : ℕ) : ℝ) * φ) -
      Real.cos (((m + k * L : ℕ) : ℝ) * t) * Real.cos (((m + k * L : ℕ) : ℝ) * φ) =
        Real.sin ((m : ℝ) * (t - φ)) * Real.sin ((k : ℝ) * ((L : ℝ) * (t - φ))) +
        Real.sin ((m : ℝ) * (t + φ)) * Real.sin ((k : ℝ) * ((L : ℝ) * (t + φ))) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hkL : k * L ≤ m := le_trans (Nat.mul_le_mul_right L hk.2) hRL
    rw [Nat.cast_sub hkL, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
    set M : ℝ := (m : ℝ)
    set K : ℝ := (k : ℝ) * (L : ℝ)
    have h1 := Real.two_mul_cos_mul_cos ((M - K) * t) ((M - K) * φ)
    have h2 := Real.two_mul_cos_mul_cos ((M + K) * t) ((M + K) * φ)
    have h3 := Real.two_mul_sin_mul_sin (M * (t - φ)) (K * (t - φ))
    have h4 := Real.two_mul_sin_mul_sin (M * (t + φ)) (K * (t + φ))
    have ha1 : (M - K) * t - (M - K) * φ = M * (t - φ) - K * (t - φ) := by ring
    have ha2 : (M - K) * t + (M - K) * φ = M * (t + φ) - K * (t + φ) := by ring
    have ha3 : (M + K) * t - (M + K) * φ = M * (t - φ) + K * (t - φ) := by ring
    have ha4 : (M + K) * t + (M + K) * φ = M * (t + φ) + K * (t + φ) := by ring
    have ha5 : (k : ℝ) * ((L : ℝ) * (t - φ)) = K * (t - φ) := by dsimp [K]; ring
    have ha6 : (k : ℝ) * ((L : ℝ) * (t + φ)) = K * (t + φ) := by dsimp [K]; ring
    rw [ha1, ha2] at h1
    rw [ha3, ha4] at h2
    rw [ha5, ha6]
    linarith
  have heq : kernelF m R L t φ =
      (1 / 16 : ℝ) * (Real.sin ((m : ℝ) * (t - φ)) *
          ∑ k ∈ Finset.Icc 1 (R - 1), Real.sin ((k : ℝ) * ((L : ℝ) * (t - φ))) / (k : ℝ) +
        Real.sin ((m : ℝ) * (t + φ)) *
          ∑ k ∈ Finset.Icc 1 (R - 1), Real.sin ((k : ℝ) * ((L : ℝ) * (t + φ))) / (k : ℝ)) := by
    unfold kernelF
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hterm k hk]
    ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  have h1 : |Real.sin ((m : ℝ) * (t - φ)) *
      ∑ k ∈ Finset.Icc 1 (R - 1), Real.sin ((k : ℝ) * ((L : ℝ) * (t - φ))) / (k : ℝ)| ≤ 8 := by
    rw [abs_mul]
    calc
      |Real.sin ((m : ℝ) * (t - φ))| *
          |∑ k ∈ Finset.Icc 1 (R - 1), Real.sin ((k : ℝ) * ((L : ℝ) * (t - φ))) / (k : ℝ)|
          ≤ 1 * 8 := mul_le_mul (Real.abs_sin_le_one _) (abs_sum_sin_div_le _ _) (abs_nonneg _) zero_le_one
      _ = 8 := one_mul 8
  have h2 : |Real.sin ((m : ℝ) * (t + φ)) *
      ∑ k ∈ Finset.Icc 1 (R - 1), Real.sin ((k : ℝ) * ((L : ℝ) * (t + φ))) / (k : ℝ)| ≤ 8 := by
    rw [abs_mul]
    calc
      |Real.sin ((m : ℝ) * (t + φ))| *
          |∑ k ∈ Finset.Icc 1 (R - 1), Real.sin ((k : ℝ) * ((L : ℝ) * (t + φ))) / (k : ℝ)|
          ≤ 1 * 8 := mul_le_mul (Real.abs_sin_le_one _) (abs_sum_sin_div_le _ _) (abs_nonneg _) zero_le_one
      _ = 8 := one_mul 8
  have hsum := le_trans (abs_add_le _ _) (add_le_add h1 h2)
  linarith

private lemma trigAvg_abs_kernelPsi_le_two (N m R L : ℕ)
    (hN : 0 < N) (hR : 1 ≤ R) (hL : 0 < L) (hRLm : (R - 1) * L ≤ m) (hRLN : (R - 1) * L < 2 * N)
    (t : ℝ) :
    trigAvg N (fun φ => |kernelPsi m R L t φ|) ≤ 2 := by
  have hterm : ∀ φ : ℝ, kernelPsi m R L t φ =
      (1 / 2 : ℝ) * Real.cos ((m : ℝ) * (t - φ)) * (fejerKernel R ((L : ℝ) * (t - φ)) - 1) +
      (1 / 2 : ℝ) * Real.cos ((m : ℝ) * (t + φ)) * (fejerKernel R ((L : ℝ) * (t + φ)) - 1) := by
    intro φ
    unfold kernelPsi fejerKernel
    have hsub : ∀ x : ℝ, (1 + 2 * x) - 1 = 2 * x := fun x => by ring
    rw [hsub, hsub]
    simp only [show ∀ a b : ℝ, (1 / 2 : ℝ) * a * (2 * b) = a * b from fun _ _ => by ring]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hkL : k * L ≤ m := le_trans (Nat.mul_le_mul_right L hk.2) hRLm
    rw [Nat.cast_sub hkL, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
    set M : ℝ := (m : ℝ)
    set K : ℝ := (k : ℝ) * (L : ℝ)
    have h1 := Real.two_mul_cos_mul_cos ((M - K) * t) ((M - K) * φ)
    have h2 := Real.two_mul_cos_mul_cos ((M + K) * t) ((M + K) * φ)
    have h3 := Real.two_mul_cos_mul_cos (M * (t - φ)) (K * (t - φ))
    have h4 := Real.two_mul_cos_mul_cos (M * (t + φ)) (K * (t + φ))
    have ha1 : (M - K) * t - (M - K) * φ = M * (t - φ) - K * (t - φ) := by ring
    have ha2 : (M - K) * t + (M - K) * φ = M * (t + φ) - K * (t + φ) := by ring
    have ha3 : (M + K) * t - (M + K) * φ = M * (t - φ) + K * (t - φ) := by ring
    have ha4 : (M + K) * t + (M + K) * φ = M * (t + φ) + K * (t + φ) := by ring
    have ha5 : (k : ℝ) * ((L : ℝ) * (t - φ)) = K * (t - φ) := by dsimp [K]; ring
    have ha6 : (k : ℝ) * ((L : ℝ) * (t + φ)) = K * (t + φ) := by dsimp [K]; ring
    rw [ha1, ha2] at h1
    rw [ha3, ha4] at h2
    rw [ha5, ha6]
    have hEq : Real.cos ((M - K) * t) * Real.cos ((M - K) * φ) +
        Real.cos ((M + K) * t) * Real.cos ((M + K) * φ) =
        Real.cos (M * (t - φ)) * Real.cos (K * (t - φ)) +
        Real.cos (M * (t + φ)) * Real.cos (K * (t + φ)) := by linarith
    rw [hEq]
    ring
  have hpoint : ∀ φ : ℝ, |kernelPsi m R L t φ| ≤
      (1 / 2 : ℝ) * (fejerKernel R ((L : ℝ) * (t - φ)) + 1) +
      (1 / 2 : ℝ) * (fejerKernel R ((L : ℝ) * (t + φ)) + 1) := by
    intro φ
    rw [hterm φ]
    have hf1 := fejerKernel_nonneg R hR ((L : ℝ) * (t - φ))
    have hf2 := fejerKernel_nonneg R hR ((L : ℝ) * (t + φ))
    have hb1 : |(1 / 2 : ℝ) * Real.cos ((m : ℝ) * (t - φ)) * (fejerKernel R ((L : ℝ) * (t - φ)) - 1)| ≤
        (1 / 2 : ℝ) * (fejerKernel R ((L : ℝ) * (t - φ)) + 1) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsub : |fejerKernel R ((L : ℝ) * (t - φ)) - 1| ≤ fejerKernel R ((L : ℝ) * (t - φ)) + 1 := by
        rw [abs_le]; constructor <;> linarith
      calc
        (1 / 2 : ℝ) * |Real.cos ((m : ℝ) * (t - φ))| * |fejerKernel R ((L : ℝ) * (t - φ)) - 1|
            ≤ (1 / 2 : ℝ) * 1 * (fejerKernel R ((L : ℝ) * (t - φ)) + 1) := by
              gcongr; exact Real.abs_cos_le_one _
        _ = (1 / 2 : ℝ) * (fejerKernel R ((L : ℝ) * (t - φ)) + 1) := by ring
    have hb2 : |(1 / 2 : ℝ) * Real.cos ((m : ℝ) * (t + φ)) * (fejerKernel R ((L : ℝ) * (t + φ)) - 1)| ≤
        (1 / 2 : ℝ) * (fejerKernel R ((L : ℝ) * (t + φ)) + 1) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsub : |fejerKernel R ((L : ℝ) * (t + φ)) - 1| ≤ fejerKernel R ((L : ℝ) * (t + φ)) + 1 := by
        rw [abs_le]; constructor <;> linarith
      calc
        (1 / 2 : ℝ) * |Real.cos ((m : ℝ) * (t + φ))| * |fejerKernel R ((L : ℝ) * (t + φ)) - 1|
            ≤ (1 / 2 : ℝ) * 1 * (fejerKernel R ((L : ℝ) * (t + φ)) + 1) := by
              gcongr; exact Real.abs_cos_le_one _
        _ = (1 / 2 : ℝ) * (fejerKernel R ((L : ℝ) * (t + φ)) + 1) := by ring
    exact le_trans (abs_add_le _ _) (add_le_add hb1 hb2)
  have havg1 : trigAvg N (fun φ => fejerKernel R ((L : ℝ) * (t - φ))) = 1 := by
    unfold fejerKernel
    rw [trigAvg_add, trigAvg_const N hN 1, trigAvg_const_mul, trigAvg_finset_sum]
    have h0 : ∑ k ∈ Finset.Icc 1 (R - 1),
        trigAvg N (fun φ => (1 - (k : ℝ) / (R : ℝ)) * Real.cos ((k : ℝ) * ((L : ℝ) * (t - φ)))) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      rw [trigAvg_const_mul]
      have harg : (fun φ => Real.cos ((k : ℝ) * ((L : ℝ) * (t - φ)))) =
          fun φ => Real.cos (((k * L : ℕ) : ℝ) * (t - φ)) := by
        ext φ; push_cast; ring_nf
      rw [harg, trigAvg_cos_sub_shift_eq_zero N (k * L) t
          (Nat.mul_pos (by omega) hL) (lt_of_le_of_lt (Nat.mul_le_mul_right L hk.2) hRLN),
          mul_zero]
    rw [h0]; ring
  have havg2 : trigAvg N (fun φ => fejerKernel R ((L : ℝ) * (t + φ))) = 1 := by
    unfold fejerKernel
    rw [trigAvg_add, trigAvg_const N hN 1, trigAvg_const_mul, trigAvg_finset_sum]
    have h0 : ∑ k ∈ Finset.Icc 1 (R - 1),
        trigAvg N (fun φ => (1 - (k : ℝ) / (R : ℝ)) * Real.cos ((k : ℝ) * ((L : ℝ) * (t + φ)))) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      rw [trigAvg_const_mul]
      have harg : (fun φ => Real.cos ((k : ℝ) * ((L : ℝ) * (t + φ)))) =
          fun φ => Real.cos (((k * L : ℕ) : ℝ) * (t + φ)) := by
        ext φ; push_cast; ring_nf
      rw [harg, trigAvg_cos_add_shift_eq_zero N (k * L) t
          (Nat.mul_pos (by omega) hL) (lt_of_le_of_lt (Nat.mul_le_mul_right L hk.2) hRLN),
          mul_zero]
    rw [h0]; ring
  calc
    trigAvg N (fun φ => |kernelPsi m R L t φ|)
        ≤ trigAvg N (fun φ =>
            (1 / 2 : ℝ) * (fejerKernel R ((L : ℝ) * (t - φ)) + 1) +
            (1 / 2 : ℝ) * (fejerKernel R ((L : ℝ) * (t + φ)) + 1)) := trigAvg_mono N hpoint
    _ = (1 / 2 : ℝ) * (trigAvg N (fun φ => fejerKernel R ((L : ℝ) * (t - φ))) + trigAvg N (fun _ => (1 : ℝ))) +
        (1 / 2 : ℝ) * (trigAvg N (fun φ => fejerKernel R ((L : ℝ) * (t + φ))) + trigAvg N (fun _ => (1 : ℝ))) := by
      rw [trigAvg_add, trigAvg_const_mul, trigAvg_const_mul, trigAvg_add, trigAvg_add]
    _ = 2 := by rw [havg1, havg2, trigAvg_const N hN 1]; ring

/-! ### Grid averaging, Bessel inequalities, and Chebyshev linearity -/

private noncomputable def gridAvg (N : ℕ) (f : Fin (2 * N) → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ s : Fin (2 * N), f s

private lemma trigAvg_eq_gridAvg (N : ℕ) (f : ℝ → ℝ) :
    trigAvg N f = gridAvg N (fun s => f (trigGrid N s)) := rfl

private lemma gridAvg_chebFun_mul (N j k : ℕ) (hN : 0 < N) (hjk : j + k < 2 * N) :
    gridAvg N (fun s => chebFun j (trigGrid N s) * chebFun k (trigGrid N s)) =
      if j = k then 1 else 0 :=
  trigAvg_chebFun_mul N j k hN hjk

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

private lemma gridAvg_const (N : ℕ) (hN : 0 < N) (c : ℝ) :
    gridAvg N (fun _ => c) = c :=
  trigAvg_const N hN c

private lemma gridAvg_add (N : ℕ) (f g : Fin (2 * N) → ℝ) :
    gridAvg N (fun s => f s + g s) = gridAvg N f + gridAvg N g := by
  unfold gridAvg
  rw [Finset.sum_add_distrib, mul_add]

private lemma gridAvg_sub (N : ℕ) (f g : Fin (2 * N) → ℝ) :
    gridAvg N (fun s => f s - g s) = gridAvg N f - gridAvg N g := by
  unfold gridAvg
  rw [Finset.sum_sub_distrib, mul_sub]

private lemma gridAvg_const_mul (N : ℕ) (c : ℝ) (f : Fin (2 * N) → ℝ) :
    gridAvg N (fun s => c * f s) = c * gridAvg N f := by
  unfold gridAvg
  rw [← Finset.mul_sum]
  ring

private lemma gridAvg_finset_sum {ι : Type*} (N : ℕ) (S : Finset ι)
    (f : ι → Fin (2 * N) → ℝ) :
    gridAvg N (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, gridAvg N (f i) := by
  unfold gridAvg
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma gridAvg_mono (N : ℕ) {f g : Fin (2 * N) → ℝ} (h : ∀ s, f s ≤ g s) :
    gridAvg N f ≤ gridAvg N g := by
  unfold gridAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => h s) (by positivity)

private lemma gridAvg_nonneg (N : ℕ) {f : Fin (2 * N) → ℝ} (h : ∀ s, 0 ≤ f s) :
    0 ≤ gridAvg N f := by
  unfold gridAvg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => h s)

private lemma gridAvg_le_of_bound (N : ℕ) (hN : 0 < N) {f : Fin (2 * N) → ℝ} {B : ℝ}
    (h : ∀ s, f s ≤ B) : gridAvg N f ≤ B := by
  calc
    gridAvg N f ≤ gridAvg N (fun _ => B) := gridAvg_mono N h
    _ = B := gridAvg_const N hN B

private lemma abs_gridAvg_le (N : ℕ) (f : Fin (2 * N) → ℝ) :
    |gridAvg N f| ≤ gridAvg N (fun s => |f s|) := by
  unfold gridAvg
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private lemma gridAvg_eq_zero_iff_of_nonneg (N : ℕ) (hN : 0 < N)
    {f : Fin (2 * N) → ℝ} (hf : ∀ s, 0 ≤ f s) :
    gridAvg N f = 0 ↔ ∀ s, f s = 0 := by
  unfold gridAvg
  have hpos : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
  rw [mul_eq_zero, or_iff_right (ne_of_gt hpos),
      Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hf s)]
  simp

private lemma bessel_gridAvg (N M : ℕ) (hN : 0 < N) (hMN : M ≤ N) (g : Fin (2 * N) → ℝ) :
    ∑ j : Fin M, (gridAvg N (fun s => g s * chebFun j (trigGrid N s))) ^ 2 ≤
      gridAvg N (fun s => (g s) ^ 2) := by
  set c : Fin M → ℝ := fun j => gridAvg N (fun s => g s * chebFun j (trigGrid N s))
  have hnonneg :
      0 ≤ gridAvg N (fun s => (g s - ∑ j : Fin M, c j * chebFun j (trigGrid N s)) ^ 2) :=
    gridAvg_nonneg N fun s => sq_nonneg _
  have hexp :
      (fun s : Fin (2 * N) => (g s - ∑ j : Fin M, c j * chebFun j (trigGrid N s)) ^ 2) =
      fun s => (g s) ^ 2 -
        2 * (∑ j : Fin M, c j * (g s * chebFun j (trigGrid N s))) +
        ∑ j : Fin M, ∑ k : Fin M,
          (c j * c k) * (chebFun j (trigGrid N s) * chebFun k (trigGrid N s)) := by
    ext s
    have hsq : (∑ j : Fin M, c j * chebFun j (trigGrid N s)) ^ 2 =
        ∑ j : Fin M, ∑ k : Fin M,
          (c j * c k) * (chebFun j (trigGrid N s) * chebFun k (trigGrid N s)) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hmid : g s * ∑ j : Fin M, c j * chebFun j (trigGrid N s) =
        ∑ j : Fin M, c j * (g s * chebFun j (trigGrid N s)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith [show (g s - ∑ j : Fin M, c j * chebFun j (trigGrid N s)) ^ 2 =
        (g s) ^ 2 - 2 * (g s * ∑ j : Fin M, c j * chebFun j (trigGrid N s)) +
        (∑ j : Fin M, c j * chebFun j (trigGrid N s)) ^ 2 by ring]
  rw [hexp, gridAvg_add, gridAvg_sub, gridAvg_const_mul, gridAvg_finset_sum, gridAvg_finset_sum]
    at hnonneg
  have hmid_val :
      ∑ j : Fin M, gridAvg N (fun s => c j * (g s * chebFun j (trigGrid N s))) =
        ∑ j : Fin M, (c j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gridAvg_const_mul]
    dsimp [c]
    ring
  have hquad_val :
      ∑ j : Fin M, gridAvg N (fun s => ∑ k : Fin M,
          (c j * c k) * (chebFun j (trigGrid N s) * chebFun k (trigGrid N s))) =
        ∑ j : Fin M, (c j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gridAvg_finset_sum]
    have hinner :
        ∑ k : Fin M, gridAvg N (fun s =>
            (c j * c k) * (chebFun j (trigGrid N s) * chebFun k (trigGrid N s))) =
          ∑ k : Fin M, if j = k then (c j) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gridAvg_const_mul, gridAvg_chebFun_mul N j k hN (by omega)]
      by_cases hjk : (j : ℕ) = (k : ℕ)
      · have hEq : j = k := Fin.ext hjk
        subst hEq
        simp [sq]
      · have hne : j ≠ k := fun h => hjk (congrArg Fin.val h)
        simp [hjk, hne]
    rw [hinner]
    simp
  rw [hmid_val, hquad_val] at hnonneg
  linarith

private lemma euclidean_inner_eq_sum {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) :
    inner ℝ u v = ∑ i : ι, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma bessel_euclidean {ι : Type*} [Fintype ι] {D : ℕ}
    (e : Fin D → EuclideanSpace ℝ ι)
    (he : ∀ d₁ d₂, inner ℝ (e d₁) (e d₂) = if d₁ = d₂ then 1 else 0)
    (v : EuclideanSpace ℝ ι) :
    ∑ d : Fin D, (inner ℝ (e d) v) ^ 2 ≤ ∑ i : ι, (v i) ^ 2 := by
  set c : Fin D → ℝ := fun d => inner ℝ (e d) v
  have hnonneg : 0 ≤ ∑ i : ι, (v i - ∑ d : Fin D, c d * (e d) i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdot : ∀ d : Fin D, ∑ i : ι, (e d) i * v i = c d := fun d => by
    dsimp [c]; exact (euclidean_inner_eq_sum (e d) v).symm
  have horth : ∀ d₁ d₂ : Fin D, ∑ i : ι, (e d₁) i * (e d₂) i = if d₁ = d₂ then 1 else 0 :=
    fun d₁ d₂ => by rw [← euclidean_inner_eq_sum, he d₁ d₂]
  have hexp :
      ∑ i : ι, (v i - ∑ d : Fin D, c d * (e d) i) ^ 2 =
        (∑ i : ι, (v i) ^ 2) - 2 * (∑ d : Fin D, (c d) ^ 2) + ∑ d : Fin D, (c d) ^ 2 := by
    have h1 : ∀ i : ι,
        (v i - ∑ d : Fin D, c d * (e d) i) ^ 2 =
          (v i) ^ 2 - 2 * (∑ d : Fin D, c d * ((e d) i * v i)) +
          ∑ d₁ : Fin D, ∑ d₂ : Fin D, (c d₁ * c d₂) * ((e d₁) i * (e d₂) i) := by
      intro i
      have hsq : (∑ d : Fin D, c d * (e d) i) ^ 2 =
          ∑ d₁ : Fin D, ∑ d₂ : Fin D, (c d₁ * c d₂) * ((e d₁) i * (e d₂) i) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => by ring
      have hmid : v i * ∑ d : Fin D, c d * (e d) i =
          ∑ d : Fin D, c d * ((e d) i * v i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      linarith [show (v i - ∑ d : Fin D, c d * (e d) i) ^ 2 =
          (v i) ^ 2 - 2 * (v i * ∑ d : Fin D, c d * (e d) i) +
          (∑ d : Fin D, c d * (e d) i) ^ 2 by ring]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmid_sum :
        ∑ i : ι, ∑ d : Fin D, c d * ((e d) i * v i) = ∑ d : Fin D, (c d) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, hdot d, sq]
    have hquad_sum :
        ∑ i : ι, ∑ d₁ : Fin D, ∑ d₂ : Fin D, (c d₁ * c d₂) * ((e d₁) i * (e d₂) i) =
          ∑ d₁ : Fin D, (c d₁) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      have hinner :
          ∑ d₂ : Fin D, ∑ i : ι, (c d₁ * c d₂) * ((e d₁) i * (e d₂) i) =
            ∑ d₂ : Fin D, if d₁ = d₂ then (c d₁) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        rw [← Finset.mul_sum, horth d₁ d₂]
        split_ifs with hEq
        · subst hEq; ring
        · ring
      rw [hinner]
      simp
    rw [hmid_sum, hquad_sum]
  rw [hexp] at hnonneg
  linarith

private lemma chebPoly_add (m : ℕ) (a b : Fin (m + 1) → ℝ) :
    chebPoly m (a + b) = chebPoly m a + chebPoly m b := by
  unfold chebPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply]
  split_ifs
  · rw [map_add, add_mul]
  · rw [mul_add, map_add, add_mul]

private lemma chebPoly_sub (m : ℕ) (a b : Fin (m + 1) → ℝ) :
    chebPoly m (a - b) = chebPoly m a - chebPoly m b := by
  unfold chebPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply]
  split_ifs
  · rw [map_sub, sub_mul]
  · rw [mul_sub, map_sub, sub_mul]

private lemma chebPoly_smul (m : ℕ) (c : ℝ) (a : Fin (m + 1) → ℝ) :
    chebPoly m (c • a) = Polynomial.C c * chebPoly m a := by
  unfold chebPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [map_mul, mul_assoc]
  · rw [show Real.sqrt 2 * (c * a k) = c * (Real.sqrt 2 * a k) by ring, map_mul, mul_assoc]

private lemma eval_chebPoly_single_cos (m : ℕ) (k : Fin (m + 1)) (φ : ℝ) :
    (chebPoly m (Pi.single k 1)).eval (Real.cos φ) = chebFun k φ := by
  rw [eval_chebPoly_cos]
  have hsum :
      ∑ j : Fin (m + 1), (Pi.single k (1 : ℝ) : Fin (m + 1) → ℝ) j * chebFun j φ =
        ∑ j : Fin (m + 1), if j = k then chebFun k φ else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  rw [hsum]
  simp

/-! ### Hahn–Banach reproducing weights and proof of `erdos_1133.variants.weaker` -/

private lemma chebPoly_bound_of_no_witness (n m : ℕ) (hn : 0 < n)
    (x : Fin m → Icc (-1 : ℝ) 1) {C : ℝ} (hC : 0 < C)
    (hno : ∀ P : Polynomial ℝ, P.natDegree = n →
      (∀ i : Fin m, |P.eval (x i : ℝ)| ≤ 1) →
      ∀ z ∈ Icc (-1 : ℝ) 1, |P.eval z| ≤ C) :
    ∀ a : Fin (n + 1) → ℝ, ∀ z ∈ Icc (-1 : ℝ) 1,
      |(chebPoly n a).eval z| ≤
        (2 * C + 1) * ‖fun i : Fin m => (chebPoly n a).eval (x i : ℝ)‖ := by
  have hunit : ∀ P : Polynomial ℝ, P.natDegree ≤ n →
      (∀ i : Fin m, |P.eval (x i : ℝ)| ≤ 1) →
      ∀ z ∈ Icc (-1 : ℝ) 1, |P.eval z| ≤ 2 * C + 1 := by
    intro P hPdeg hPpts z hz
    rcases eq_or_lt_of_le hPdeg with hEq | hLt
    · exact le_trans (hno P hEq hPpts z hz) (by linarith)
    · set Tn : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (n : ℤ)
      have hTdeg : Tn.natDegree = n := by
        dsimp [Tn]
        rw [Polynomial.Chebyshev.natDegree_T]
        exact Int.natAbs_natCast n
      have hTne : Tn ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hTdeg
        omega
      have hTbound : ∀ y ∈ Icc (-1 : ℝ) 1, |Tn.eval y| ≤ 1 := by
        intro y hy
        have hcos : Real.cos (Real.arccos y) = y := Real.cos_arccos hy.1 hy.2
        rw [← hcos]
        dsimp [Tn]
        rw [Polynomial.Chebyshev.T_real_cos]
        exact Real.abs_cos_le_one _
      set Q : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * P + Polynomial.C (1 / 2 : ℝ) * Tn
      have hQle : Q.natDegree ≤ n := by
        dsimp [Q]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_lt hLt)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hTdeg)
      have hQcoeff : Q.coeff n ≠ 0 := by
        dsimp [Q]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt hLt, mul_zero, zero_add]
        have hTn_coeff : Tn.coeff n = Tn.leadingCoeff := by
          rw [← hTdeg, Polynomial.coeff_natDegree]
        rw [hTn_coeff]
        exact mul_ne_zero (by norm_num) (Polynomial.leadingCoeff_ne_zero.mpr hTne)
      have hQdeg : Q.natDegree = n :=
        le_antisymm hQle (Polynomial.le_natDegree_of_ne_zero hQcoeff)
      have hQpts : ∀ i : Fin m, |Q.eval (x i : ℝ)| ≤ 1 := by
        intro i
        dsimp [Q]
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
        calc
          |(1 / 2 : ℝ) * P.eval (x i : ℝ) + (1 / 2 : ℝ) * Tn.eval (x i : ℝ)|
              ≤ |(1 / 2 : ℝ) * P.eval (x i : ℝ)| + |(1 / 2 : ℝ) * Tn.eval (x i : ℝ)| :=
            abs_add_le _ _
          _ = (1 / 2 : ℝ) * |P.eval (x i : ℝ)| + (1 / 2 : ℝ) * |Tn.eval (x i : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by
            gcongr
            · exact hPpts i
            · exact hTbound (x i : ℝ) (x i).2
          _ = 1 := by norm_num
      have hQz : |Q.eval z| ≤ C := hno Q hQdeg hQpts z hz
      have hTz : |Tn.eval z| ≤ 1 := hTbound z hz
      have hQz_eq : Q.eval z = (1 / 2 : ℝ) * P.eval z + (1 / 2 : ℝ) * Tn.eval z := by
        dsimp [Q]
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
      have hhalf : |(1 / 2 : ℝ) * P.eval z| ≤ C + 1 / 2 := by
        calc
          |(1 / 2 : ℝ) * P.eval z| = |Q.eval z - (1 / 2 : ℝ) * Tn.eval z| := by
            congr 1; linarith
          _ ≤ |Q.eval z| + |(1 / 2 : ℝ) * Tn.eval z| := abs_sub _ _
          _ = |Q.eval z| + (1 / 2 : ℝ) * |Tn.eval z| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ ≤ C + (1 / 2 : ℝ) * 1 := by gcongr
          _ = C + 1 / 2 := by ring
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hhalf
      linarith
  intro a z hz
  set P : Polynomial ℝ := chebPoly n a
  set v : Fin m → ℝ := fun i => P.eval (x i : ℝ)
  set M : ℝ := ‖v‖
  have hM_nonneg : 0 ≤ M := norm_nonneg v
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hMpos
  · have hv0 : ∀ i : Fin m, P.eval (x i : ℝ) = 0 := by
      intro i
      have h1 : |P.eval (x i : ℝ)| ≤ M := by
        simpa [M, v, Real.norm_eq_abs] using norm_le_pi_norm v i
      rw [← hM0] at h1
      exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    rw [← hM0, mul_zero]
    by_contra hpos
    push Not at hpos
    set t : ℝ := (2 * C + 2) / |P.eval z|
    have ht_pos : 0 < t := div_pos (by linarith) hpos
    have hP_scaled := hunit (Polynomial.C t * P)
      (le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_chebPoly_le n a))
      (fun i => by rw [Polynomial.eval_mul, Polynomial.eval_C, hv0 i, mul_zero, abs_zero]; norm_num)
      z hz
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos ht_pos] at hP_scaled
    have ht_mul : t * |P.eval z| = 2 * C + 2 := div_mul_cancel₀ _ (ne_of_gt hpos)
    linarith
  · have hP_scaled := hunit (Polynomial.C (1 / M) * P)
      (le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_chebPoly_le n a))
      (fun i => by
        rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
            abs_of_pos (one_div_pos.mpr hMpos), one_div_mul_eq_div, div_le_one hMpos]
        simpa [M, v, Real.norm_eq_abs] using norm_le_pi_norm v i)
      z hz
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
        abs_of_pos (one_div_pos.mpr hMpos), one_div_mul_eq_div, div_le_iff₀ hMpos] at hP_scaled
    exact hP_scaled

private lemma exists_reproducing_weights (n m : ℕ) (x : Fin m → Icc (-1 : ℝ) 1)
    {C' : ℝ} (hC' : 0 ≤ C')
    (hbound : ∀ a : Fin (n + 1) → ℝ, ∀ z ∈ Icc (-1 : ℝ) 1,
      |(chebPoly n a).eval z| ≤ C' * ‖fun i : Fin m => (chebPoly n a).eval (x i : ℝ)‖)
    (t : ℝ) :
    ∃ w : Fin m → ℝ, (∑ i : Fin m, |w i|) ≤ C' ∧
      ∀ k : Fin (n + 1),
        ∑ i : Fin m, w i * chebFun k (Real.arccos (x i : ℝ)) = chebFun k t := by
  let evalMap : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun a i => (chebPoly n a).eval (x i : ℝ)
      map_add' := fun a b => by
        ext i; simp [chebPoly_add, Polynomial.eval_add]
      map_smul' := fun c a => by
        ext i; simp [chebPoly_smul, Polynomial.eval_mul, Polynomial.eval_C] }
  let p : Submodule ℝ (Fin m → ℝ) := LinearMap.range evalMap
  have hcos_mem : Real.cos t ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  have hwell : ∀ a b : Fin (n + 1) → ℝ, evalMap a = evalMap b →
      (chebPoly n a).eval (Real.cos t) = (chebPoly n b).eval (Real.cos t) := by
    intro a b hab
    have hdiff0 : evalMap (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hb := hbound (a - b) (Real.cos t) hcos_mem
    have hnorm0 : ‖fun i : Fin m => (chebPoly n (a - b)).eval (x i : ℝ)‖ = 0 := by
      change ‖evalMap (a - b)‖ = 0
      rw [hdiff0, norm_zero]
    rw [hnorm0, mul_zero] at hb
    have h0 : (chebPoly n (a - b)).eval (Real.cos t) = 0 :=
      abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
    rw [chebPoly_sub, Polynomial.eval_sub] at h0
    linarith
  let φ : p →ₗ[ℝ] ℝ :=
    { toFun := fun v => (chebPoly n v.2.choose).eval (Real.cos t)
      map_add' := fun u v => by
        have h1 : evalMap (u.2.choose + v.2.choose) = ((u + v : p) : Fin m → ℝ) := by
          rw [map_add, u.2.choose_spec, v.2.choose_spec]; rfl
        have h2 := hwell (u + v).2.choose (u.2.choose + v.2.choose)
          ((u + v).2.choose_spec.trans h1.symm)
        rw [h2, chebPoly_add, Polynomial.eval_add]
      map_smul' := fun c u => by
        have h1 : evalMap (c • u.2.choose) = ((c • u : p) : Fin m → ℝ) := by
          rw [map_smul, u.2.choose_spec]; rfl
        have h2 := hwell (c • u).2.choose (c • u.2.choose)
          ((c • u).2.choose_spec.trans h1.symm)
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [h2, chebPoly_smul, Polynomial.eval_mul, Polynomial.eval_C] }
  have hφ_eval : ∀ a : Fin (n + 1) → ℝ,
      φ ⟨evalMap a, ⟨a, rfl⟩⟩ = (chebPoly n a).eval (Real.cos t) := fun a => by
    dsimp [φ]
    exact hwell _ a (Exists.choose_spec (⟨a, rfl⟩ : evalMap a ∈ p))
  have hφ_bound : ∀ v : p, ‖φ v‖ ≤ C' * ‖v‖ := by
    intro v
    rcases v.2 with ⟨a, ha⟩
    have hv_eq : v = ⟨evalMap a, ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
    rw [hv_eq, hφ_eval a, Real.norm_eq_abs]
    exact hbound a (Real.cos t) hcos_mem
  let f : StrongDual ℝ p := φ.mkContinuous C' hφ_bound
  have hf_norm : ‖f‖ ≤ C' := LinearMap.mkContinuous_norm_le φ hC' hφ_bound
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq p f
  let w : Fin m → ℝ := fun i => g (Pi.single i 1)
  have hg_sum : ∀ v : Fin m → ℝ, g v = ∑ i : Fin m, v i * w i := by
    intro v
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
      ext j
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  refine ⟨w, ?_, ?_⟩
  · let u : Fin m → ℝ := fun i => if 0 ≤ w i then 1 else -1
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      dsimp [u]
      split_ifs <;> norm_num
    have hgu : g u = ∑ i : Fin m, |w i| := by
      rw [hg_sum u]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [u]
      split_ifs with hw
      · rw [one_mul, abs_of_nonneg hw]
      · push Not at hw
        rw [neg_one_mul, abs_of_neg hw]
    calc
      ∑ i : Fin m, |w i| = g u := hgu.symm
      _ ≤ |g u| := le_abs_self _
      _ = ‖g u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g‖ * ‖u‖ := g.le_opNorm u
      _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg g)
      _ = ‖f‖ := by rw [mul_one, hg_norm]
      _ ≤ C' := hf_norm
  · intro k
    have hrep := hg_ext ⟨evalMap (Pi.single k 1), ⟨Pi.single k 1, rfl⟩⟩
    have hLHS : g (evalMap (Pi.single k 1)) =
        ∑ i : Fin m, w i * chebFun k (Real.arccos (x i : ℝ)) := by
      rw [hg_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [evalMap]
      have hcos : Real.cos (Real.arccos (x i : ℝ)) = (x i : ℝ) :=
        Real.cos_arccos (x i).2.1 (x i).2.2
      conv_lhs => rw [← hcos]
      rw [eval_chebPoly_single_cos, mul_comm]
    have hRHS : f ⟨evalMap (Pi.single k 1), ⟨Pi.single k 1, rfl⟩⟩ = chebFun k t := by
      change φ ⟨evalMap (Pi.single k 1), ⟨Pi.single k 1, rfl⟩⟩ = chebFun k t
      rw [hφ_eval, eval_chebPoly_single_cos]
    simpa [hLHS, hRHS] using hrep

private lemma weaker_high_freq_sum_sq_bound (n m N : ℕ) (hnN : n < N)
    (θ : Fin m → ℝ) (w : Fin (2 * N) → Fin m → ℝ) {C' : ℝ} (hC' : 0 ≤ C')
    (hw_norm : ∀ s : Fin (2 * N), ∑ i : Fin m, |w s i| ≤ C')
    (hw_rep : ∀ s : Fin (2 * N), ∀ k : Fin (n + 1),
      ∑ i : Fin m, w s i * chebFun k (θ i) = chebFun k (trigGrid N s)) :
    let a : ℕ → ℝ := fun j =>
      gridAvg N (fun s => chebFun j (trigGrid N s) * ∑ i : Fin m, w s i * chebFun j (θ i))
    ∃ D : ℕ, n + 1 + D ≤ m ∧
      ∑ j ∈ Finset.Icc (n + 1) (N - 1), (a j) ^ 2 ≤ 2 * C' ^ 2 * (D : ℝ) := by
  intro a
  have hN0 : 0 < N := by omega
  set α : Fin m → ℝ := fun i => gridAvg N (fun s => |w s i|)
  have hα_nonneg : ∀ i : Fin m, 0 ≤ α i := fun i =>
    gridAvg_nonneg N fun s => abs_nonneg _
  have hα_sum : ∑ i : Fin m, α i ≤ C' := by
    dsimp [α]
    rw [← gridAvg_finset_sum]
    exact gridAvg_le_of_bound N hN0 hw_norm
  set S : Finset (Fin m) := Finset.univ.filter (fun i => 0 < α i)
  have hw_zero_of_not_mem : ∀ i : Fin m, i ∉ S → ∀ s : Fin (2 * N), w s i = 0 := by
    intro i hi
    have hle : α i ≤ 0 := by
      dsimp [S] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact hi
    have h0 : α i = 0 := le_antisymm hle (hα_nonneg i)
    have habs0 : ∀ s : Fin (2 * N), |w s i| = 0 :=
      (gridAvg_eq_zero_iff_of_nonneg N hN0 fun s => abs_nonneg _).mp h0
    intro s
    exact abs_eq_zero.mp (habs0 s)
  have hα_pos : ∀ i : S, 0 < α i.1 := fun i => by
    have hi := i.2
    dsimp [S] at hi
    exact (Finset.mem_filter.mp hi).2
  set vVec : ℕ → EuclideanSpace ℝ S := fun j =>
    WithLp.toLp 2 (fun i : S => Real.sqrt (α i.1) * chebFun j (θ i.1))
  set uVec : ℕ → EuclideanSpace ℝ S := fun j =>
    WithLp.toLp 2 (fun i : S =>
      gridAvg N (fun s => w s i.1 * chebFun j (trigGrid N s)) / Real.sqrt (α i.1))
  have hinner_uv : ∀ j k : ℕ,
      inner ℝ (uVec j) (vVec k) =
        gridAvg N (fun s => chebFun j (trigGrid N s) * ∑ i : Fin m, w s i * chebFun k (θ i)) := by
    intro j k
    rw [euclidean_inner_eq_sum]
    have hcancel :
        ∑ i : S, (uVec j) i * (vVec k) i =
          ∑ i ∈ S, gridAvg N (fun s => w s i * chebFun j (trigGrid N s)) * chebFun k (θ i) := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [uVec, vVec]
      have hsq : Real.sqrt (α i.1) ≠ 0 := Real.sqrt_ne_zero'.mpr (hα_pos i)
      field_simp [hsq]
    rw [hcancel]
    have hfull :
        ∑ i ∈ S, gridAvg N (fun s => w s i * chebFun j (trigGrid N s)) * chebFun k (θ i) =
          ∑ i : Fin m, gridAvg N (fun s => w s i * chebFun j (trigGrid N s)) * chebFun k (θ i) := by
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
      have h0 : gridAvg N (fun s => w s i * chebFun j (trigGrid N s)) = 0 := by
        have : (fun s => w s i * chebFun j (trigGrid N s)) = fun _ => 0 := by
          ext s; rw [hw_zero_of_not_mem i hi s, zero_mul]
        rw [this, gridAvg_const N hN0 0]
      rw [h0, zero_mul]
    rw [hfull]
    have hmove :
        ∑ i : Fin m, gridAvg N (fun s => w s i * chebFun j (trigGrid N s)) * chebFun k (θ i) =
          ∑ i : Fin m, gridAvg N (fun s => chebFun j (trigGrid N s) * (w s i * chebFun k (θ i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, ← gridAvg_const_mul]
      congr 1
      ext s
      ring
    rw [hmove, ← gridAvg_finset_sum]
    congr 1
    ext s
    rw [Finset.mul_sum]
  have hinner_low : ∀ (j : ℕ) (k : Fin (n + 1)), j + (k : ℕ) < 2 * N →
      inner ℝ (uVec j) (vVec k) = if j = (k : ℕ) then 1 else 0 := by
    intro j k hjk
    rw [hinner_uv]
    have hrep : (fun s : Fin (2 * N) =>
        chebFun j (trigGrid N s) * ∑ i : Fin m, w s i * chebFun k (θ i)) =
        fun s => chebFun j (trigGrid N s) * chebFun k (trigGrid N s) := by
      ext s; rw [hw_rep s k]
    rw [hrep, gridAvg_chebFun_mul N j k hN0 hjk]
  have hlin : LinearIndependent ℝ (fun k : Fin (n + 1) => vVec k) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 : inner ℝ (uVec j) (∑ k : Fin (n + 1), c k • vVec k) = 0 := by
      rw [hc, inner_zero_right]
    rw [inner_sum] at h0
    have hsum :
        ∑ k : Fin (n + 1), inner ℝ (uVec j) (c k • vVec k) =
          ∑ k : Fin (n + 1), if j = k then c k else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, hinner_low j k (by omega)]
      by_cases hjk : (j : ℕ) = (k : ℕ)
      · have hEq : j = k := Fin.ext hjk
        simp [hEq]
      · have hne : j ≠ k := fun h => hjk (congrArg Fin.val h)
        simp [hjk, hne]
    rw [hsum] at h0
    simpa using h0
  set W : Submodule ℝ (EuclideanSpace ℝ S) :=
    Submodule.span ℝ (Set.range (fun k : Fin (n + 1) => vVec k))
  have hWdim : Module.finrank ℝ W = n + 1 := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hdim_eq : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = S.card := by
    rw [Submodule.finrank_add_finrank_orthogonal W, finrank_euclideanSpace, Fintype.card_coe]
  set D : ℕ := Module.finrank ℝ Wᗮ
  have hD_le : n + 1 + D ≤ m := by
    have hScard : S.card ≤ m := by
      calc
        S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ S)
        _ = m := by simp
    omega
  refine ⟨D, hD_le, ?_⟩
  let b : OrthonormalBasis (Fin D) ℝ Wᗮ := stdOrthonormalBasis ℝ Wᗮ
  let e : Fin D → EuclideanSpace ℝ S := fun d => (b d : EuclideanSpace ℝ S)
  have he_orth : ∀ d₁ d₂ : Fin D, inner ℝ (e d₁) (e d₂) = if d₁ = d₂ then 1 else 0 := by
    intro d₁ d₂
    change inner ℝ (b d₁) (b d₂) = if d₁ = d₂ then 1 else 0
    exact orthonormal_iff_ite.mp b.orthonormal d₁ d₂
  have hv_bessel : ∀ j : ℕ, ∑ d : Fin D, (inner ℝ (e d) (vVec j)) ^ 2 ≤ 2 * C' := by
    intro j
    calc
      ∑ d : Fin D, (inner ℝ (e d) (vVec j)) ^ 2
          ≤ ∑ i : S, ((vVec j) i) ^ 2 := bessel_euclidean e he_orth (vVec j)
      _ = ∑ i : S, α i.1 * (chebFun j (θ i.1)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [vVec]
          rw [mul_pow, Real.sq_sqrt (le_of_lt (hα_pos i))]
      _ ≤ ∑ i : S, α i.1 * 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (chebFun_sq_le_two j (θ i.1)) (le_of_lt (hα_pos i))
      _ = 2 * ∑ i ∈ S, α i := by
          rw [← Finset.sum_mul, mul_comm, Finset.sum_coe_sort S]
      _ ≤ 2 * ∑ i : Fin m, α i :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => hα_nonneg i)
            (by norm_num)
      _ ≤ 2 * C' := by gcongr
  have hu_mem : ∀ j ∈ Finset.Icc (n + 1) (N - 1), uVec j ∈ Wᗮ := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [Submodule.mem_orthogonal']
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨k, rfl⟩
      rw [hinner_low j k (by omega)]
      have hne : j ≠ (k : ℕ) := by omega
      simp [hne]
    · exact inner_zero_right _
    · intro x₁ x₂ _ _ hx₁ hx₂
      rw [inner_add_right, hx₁, hx₂, add_zero]
    · intro c x₁ _ hx₁
      rw [inner_smul_right, hx₁, mul_zero]
  have ha_sq_le : ∀ j ∈ Finset.Icc (n + 1) (N - 1),
      (a j) ^ 2 ≤ (2 * C') * ∑ d : Fin D, (inner ℝ (e d) (uVec j)) ^ 2 := by
    intro j hj
    have hu_repr : uVec j = ∑ d : Fin D, inner ℝ (e d) (uVec j) • e d := by
      have hrepr := b.sum_repr' ⟨uVec j, hu_mem j hj⟩
      have hcoe := congrArg Subtype.val hrepr
      simpa [e] using hcoe.symm
    have ha_eq : a j = ∑ d : Fin D, inner ℝ (e d) (uVec j) * inner ℝ (e d) (vVec j) := by
      dsimp [a]
      rw [← hinner_uv j j]
      conv_lhs => rw [hu_repr]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [real_inner_smul_left]
    rw [ha_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D))
      (fun d => inner ℝ (e d) (uVec j)) (fun d => inner ℝ (e d) (vVec j))
    calc
      (∑ d : Fin D, inner ℝ (e d) (uVec j) * inner ℝ (e d) (vVec j)) ^ 2
          ≤ (∑ d : Fin D, (inner ℝ (e d) (uVec j)) ^ 2) *
            (∑ d : Fin D, (inner ℝ (e d) (vVec j)) ^ 2) := hcs
      _ ≤ (∑ d : Fin D, (inner ℝ (e d) (uVec j)) ^ 2) * (2 * C') :=
          mul_le_mul_of_nonneg_left (hv_bessel j) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (2 * C') * ∑ d : Fin D, (inner ℝ (e d) (uVec j)) ^ 2 := by ring
  have hu_bessel : ∀ d : Fin D,
      ∑ j ∈ Finset.Icc (n + 1) (N - 1), (inner ℝ (e d) (uVec j)) ^ 2 ≤ C' := by
    intro d
    set gd : Fin (2 * N) → ℝ := fun s => ∑ i : S, ((e d) i / Real.sqrt (α i.1)) * w s i.1
    have hinner_eq : ∀ j : ℕ,
        inner ℝ (e d) (uVec j) = gridAvg N (fun s => gd s * chebFun j (trigGrid N s)) := by
      intro j
      rw [euclidean_inner_eq_sum]
      have h1 :
          ∑ i : S, (e d) i * (uVec j) i =
            ∑ i : S, gridAvg N (fun s =>
              (((e d) i / Real.sqrt (α i.1)) * w s i.1) * chebFun j (trigGrid N s)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [uVec]
        rw [show (e d) i * (gridAvg N (fun s => w s i.1 * chebFun j (trigGrid N s)) /
              Real.sqrt (α i.1)) =
            ((e d) i / Real.sqrt (α i.1)) *
              gridAvg N (fun s => w s i.1 * chebFun j (trigGrid N s)) by ring,
            ← gridAvg_const_mul]
        congr 1
        ext s
        ring
      rw [h1, ← gridAvg_finset_sum]
      congr 1
      ext s
      dsimp [gd]
      rw [Finset.sum_mul]
    have hsub_sum :
        ∑ j ∈ Finset.Icc (n + 1) (N - 1), (inner ℝ (e d) (uVec j)) ^ 2 ≤
          ∑ j : Fin N, (inner ℝ (e d) (uVec j)) ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (inner ℝ (e d) (uVec j)) ^ 2)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
      intro j hj
      simp only [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (by omega)
    have hbess : ∑ j : Fin N, (inner ℝ (e d) (uVec j)) ^ 2 ≤ gridAvg N (fun s => (gd s) ^ 2) := by
      simp_rw [hinner_eq]
      exact bessel_gridAvg N N hN0 (le_refl N) gd
    have hgd_sq : ∀ s : Fin (2 * N),
        (gd s) ^ 2 ≤ C' * ∑ i : S, ((e d) i) ^ 2 * |w s i.1| / α i.1 := by
      intro s
      have habs : |gd s| ≤ ∑ i : S,
          (|(e d) i| * Real.sqrt |w s i.1| / Real.sqrt (α i.1)) * Real.sqrt |w s i.1| := by
        calc
          |gd s| ≤ ∑ i : S, |((e d) i / Real.sqrt (α i.1)) * w s i.1| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : S, (|(e d) i| * Real.sqrt |w s i.1| / Real.sqrt (α i.1)) *
              Real.sqrt |w s i.1| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (hα_pos i))]
            have hsq : Real.sqrt |w s i.1| * Real.sqrt |w s i.1| = |w s i.1| :=
              Real.mul_self_sqrt (abs_nonneg _)
            calc
              |(e d) i| / Real.sqrt (α i.1) * |w s i.1|
                  = |(e d) i| / Real.sqrt (α i.1) * (Real.sqrt |w s i.1| * Real.sqrt |w s i.1|) := by
                    rw [hsq]
              _ = (|(e d) i| * Real.sqrt |w s i.1| / Real.sqrt (α i.1)) * Real.sqrt |w s i.1| := by
                    ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
        (fun i : S => |(e d) i| * Real.sqrt |w s i.1| / Real.sqrt (α i.1))
        (fun i : S => Real.sqrt |w s i.1|)
      have hterm1 :
          ∑ i : S, (|(e d) i| * Real.sqrt |w s i.1| / Real.sqrt (α i.1)) ^ 2 =
            ∑ i : S, ((e d) i) ^ 2 * |w s i.1| / α i.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _),
            Real.sq_sqrt (le_of_lt (hα_pos i))]
      have hterm2 : ∑ i : S, (Real.sqrt |w s i.1|) ^ 2 ≤ C' := by
        have heq : ∑ i : S, (Real.sqrt |w s i.1|) ^ 2 = ∑ i ∈ S, |w s i| := by
          rw [← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (abs_nonneg _)
        rw [heq]
        exact le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => abs_nonneg _)
          (hw_norm s)
      calc
        (gd s) ^ 2 = |gd s| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ i : S, (|(e d) i| * Real.sqrt |w s i.1| / Real.sqrt (α i.1)) *
              Real.sqrt |w s i.1|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ (∑ i : S, (|(e d) i| * Real.sqrt |w s i.1| / Real.sqrt (α i.1)) ^ 2) *
            (∑ i : S, (Real.sqrt |w s i.1|) ^ 2) := hcs
        _ ≤ (∑ i : S, ((e d) i) ^ 2 * |w s i.1| / α i.1) * C' := by
            rw [hterm1]
            exact mul_le_mul_of_nonneg_left hterm2
              (Finset.sum_nonneg fun i _ => by
                have := hα_pos i; positivity)
        _ = C' * ∑ i : S, ((e d) i) ^ 2 * |w s i.1| / α i.1 := by ring
    have he_norm1 : ∑ i : S, ((e d) i) ^ 2 = 1 := by
      have h1 := he_orth d d
      simp only [↓reduceIte] at h1
      rw [euclidean_inner_eq_sum] at h1
      simpa [sq] using h1
    calc
      ∑ j ∈ Finset.Icc (n + 1) (N - 1), (inner ℝ (e d) (uVec j)) ^ 2
          ≤ gridAvg N (fun s => (gd s) ^ 2) := le_trans hsub_sum hbess
      _ ≤ gridAvg N (fun s => C' * ∑ i : S, ((e d) i) ^ 2 * |w s i.1| / α i.1) :=
          gridAvg_mono N hgd_sq
      _ = C' * ∑ i : S, gridAvg N (fun s => ((e d) i) ^ 2 * |w s i.1| / α i.1) := by
          rw [gridAvg_const_mul, gridAvg_finset_sum]
      _ = C' * ∑ i : S, ((e d) i) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have hre : (fun s : Fin (2 * N) => ((e d) i) ^ 2 * |w s i.1| / α i.1) =
              fun s => (((e d) i) ^ 2 / α i.1) * |w s i.1| := by
            ext s; ring
          rw [hre, gridAvg_const_mul]
          change (((e d) i) ^ 2 / α i.1) * α i.1 = ((e d) i) ^ 2
          exact div_mul_cancel₀ _ (ne_of_gt (hα_pos i))
      _ = C' := by rw [he_norm1, mul_one]
  calc
    ∑ j ∈ Finset.Icc (n + 1) (N - 1), (a j) ^ 2
        ≤ ∑ j ∈ Finset.Icc (n + 1) (N - 1),
            (2 * C') * ∑ d : Fin D, (inner ℝ (e d) (uVec j)) ^ 2 :=
        Finset.sum_le_sum ha_sq_le
    _ = (2 * C') * ∑ d : Fin D,
          ∑ j ∈ Finset.Icc (n + 1) (N - 1), (inner ℝ (e d) (uVec j)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (2 * C') * ∑ _d : Fin D, C' := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => hu_bessel d) (by positivity)
    _ = 2 * C' ^ 2 * (D : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/--
Erdős proved that, for any $C>0$, there exists $\epsilon>0$ such that if $n$ is sufficiently
large and $m=\lfloor (1+\epsilon)n\rfloor$ then for any $x_1,\ldots,x_m\in [-1,1]$ there is a
polynomial $P$ of degree $n$ such that $\lvert P(x_i)\rvert\leq 1$ for $1\leq i\leq m$ and
$\max_{x\in [-1,1]}\lvert P(x)\rvert>C$.
-/
theorem erdos_1133.variants.weaker :
    ∀ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let m := ⌊(1 + ε) * (n : ℝ)⌋₊;
      ∀ x : Fin m → Icc (-1 : ℝ) 1,
        ∃ P : Polynomial ℝ,
          P.natDegree = n ∧
          (∀ i : Fin m, |P.eval (x i : ℝ)| ≤ 1) ∧
          ∃ z ∈ Icc (-1 : ℝ) 1, |P.eval z| > C := by
  intro C hC
  set C' : ℝ := 2 * C + 1
  have hC'_pos : 0 < C' := by dsimp [C']; linarith
  set R : ℕ := ⌈Real.exp (64 * C' + 1)⌉₊ + 2
  have hR2 : 2 ≤ R := by dsimp [R]; omega
  have hR_log : 64 * C' + 1 ≤ Real.log (R : ℝ) := by
    have hexp : Real.exp (64 * C' + 1) ≤ (R : ℝ) := by
      have h1 : Real.exp (64 * C' + 1) ≤ (⌈Real.exp (64 * C' + 1)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp (64 * C' + 1)⌉₊ : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast (by omega : ⌈Real.exp (64 * C' + 1)⌉₊ ≤ R)
      exact le_trans h1 h2
    calc
      64 * C' + 1 = Real.log (Real.exp (64 * C' + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (R : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
  set ε : ℝ := 1 / (32 * C' ^ 2 * (R : ℝ) + 1)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨ε, hε_pos, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨4 * R, fun n hn => ?_⟩
  dsimp only
  set m : ℕ := ⌊(1 + ε) * (n : ℝ)⌋₊
  intro x
  by_contra hno_raw
  push Not at hno_raw
  have hno : ∀ P : Polynomial ℝ, P.natDegree = n →
      (∀ i : Fin m, |P.eval (x i : ℝ)| ≤ 1) →
      ∀ z ∈ Icc (-1 : ℝ) 1, |P.eval z| ≤ C := by
    intro P hdeg hpts z hz
    exact hno_raw P hdeg hpts z hz
  have hn_pos : 0 < n := by omega
  have hbound : ∀ a : Fin (n + 1) → ℝ, ∀ z ∈ Icc (-1 : ℝ) 1,
      |(chebPoly n a).eval z| ≤ C' * ‖fun i : Fin m => (chebPoly n a).eval (x i : ℝ)‖ :=
    chebPoly_bound_of_no_witness n m hn_pos x hC hno
  set N : ℕ := 2 * n
  have hN0 : 0 < N := by omega
  set θ : Fin m → ℝ := fun i => Real.arccos (x i : ℝ)
  have hw_ex : ∀ s : Fin (2 * N), ∃ w : Fin m → ℝ, (∑ i : Fin m, |w i|) ≤ C' ∧
      ∀ k : Fin (n + 1), ∑ i : Fin m, w i * chebFun k (θ i) = chebFun k (trigGrid N s) :=
    fun s => exists_reproducing_weights n m x (le_of_lt hC'_pos) hbound (trigGrid N s)
  choose w hw_norm hw_rep using hw_ex
  set a : ℕ → ℝ := fun j =>
    gridAvg N (fun s => chebFun j (trigGrid N s) * ∑ i : Fin m, w s i * chebFun j (θ i))
  obtain ⟨D, hD_le, ha_sq⟩ :=
    weaker_high_freq_sum_sq_bound n m N (by omega) θ w (le_of_lt hC'_pos) hw_norm hw_rep
  have hD_eps : (D : ℝ) ≤ ε * (n : ℝ) := by
    have hm_le : (m : ℝ) ≤ (1 + ε) * (n : ℝ) :=
      Nat.floor_le (by positivity)
    have hD_cast : (n : ℝ) + 1 + (D : ℝ) ≤ (m : ℝ) := by exact_mod_cast hD_le
    linarith
  set M : ℕ := n / (2 * R)
  have hM_ge2 : 2 ≤ M := by
    dsimp [M]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le_4RM : (n : ℝ) ≤ 4 * (R : ℝ) * (M : ℝ) := by
    have hdiv : n = 2 * R * M + n % (2 * R) := (Nat.div_add_mod n (2 * R)).symm
    have hmod : n % (2 * R) < 2 * R := Nat.mod_lt n (by omega)
    have hnat : n ≤ 4 * R * M := by nlinarith
    exact_mod_cast hnat
  have hRM_lt_n : (R - 1) * M < n := by
    have h1 : 2 * R * M ≤ n := Nat.mul_div_le n (2 * R)
    have h2 : (R - 1) * M < 2 * R * M := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  set Sval : ℕ → ℝ := fun L =>
    gridAvg N (fun s => ∑ i : Fin m, w s i * kernelF n R L (trigGrid N s) (θ i))
  have hS_le : ∀ L ∈ Finset.Icc 1 M, Sval L ≤ C' := by
    intro L hL
    simp only [Finset.mem_Icc] at hL
    have hRL : (R - 1) * L ≤ n := le_trans (Nat.mul_le_mul_left (R - 1) hL.2) (le_of_lt hRM_lt_n)
    refine gridAvg_le_of_bound N hN0 fun s => ?_
    calc
      ∑ i : Fin m, w s i * kernelF n R L (trigGrid N s) (θ i)
          ≤ |∑ i : Fin m, w s i * kernelF n R L (trigGrid N s) (θ i)| := le_abs_self _
      _ ≤ ∑ i : Fin m, |w s i * kernelF n R L (trigGrid N s) (θ i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, |w s i| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          calc
            |w s i| * |kernelF n R L (trigGrid N s) (θ i)|
                ≤ |w s i| * 1 :=
              mul_le_mul_of_nonneg_left (abs_kernelF_le_one n R L hRL _ _) (abs_nonneg _)
            _ = |w s i| := mul_one _
      _ ≤ C' := hw_norm s
  have hS_eq : ∀ L ∈ Finset.Icc 1 M,
      Sval L = (1 / 32 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) * (1 - a (n + k * L)) := by
    intro L hL
    simp only [Finset.mem_Icc] at hL
    have hRL : (R - 1) * L < n := lt_of_le_of_lt (Nat.mul_le_mul_left (R - 1) hL.2) hRM_lt_n
    have hcheb_prod : ∀ j : ℕ, 0 < j → ∀ φ₁ φ₂ : ℝ,
        Real.cos ((j : ℝ) * φ₁) * Real.cos ((j : ℝ) * φ₂) =
          (1 / 2 : ℝ) * (chebFun j φ₁ * chebFun j φ₂) := by
      intro j hj φ₁ φ₂
      unfold chebFun
      have hj0 : j ≠ 0 := by omega
      simp only [hj0, ↓reduceIte]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        Real.cos ((j : ℝ) * φ₁) * Real.cos ((j : ℝ) * φ₂)
            = (1 / 2 : ℝ) * ((Real.sqrt 2 * Real.sqrt 2) *
                (Real.cos ((j : ℝ) * φ₁) * Real.cos ((j : ℝ) * φ₂))) := by rw [hsq]; ring
        _ = (1 / 2 : ℝ) * ((Real.sqrt 2 * Real.cos ((j : ℝ) * φ₁)) *
              (Real.sqrt 2 * Real.cos ((j : ℝ) * φ₂))) := by ring
    have hinner_s : ∀ s : Fin (2 * N),
        ∑ i : Fin m, w s i * kernelF n R L (trigGrid N s) (θ i) =
          (1 / 32 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) *
            (chebFun (n - k * L) (trigGrid N s) * chebFun (n - k * L) (trigGrid N s) -
             chebFun (n + k * L) (trigGrid N s) *
               ∑ i : Fin m, w s i * chebFun (n + k * L) (θ i)) := by
      intro s
      unfold kernelF
      have h1 :
          ∑ i : Fin m, w s i * ((1 / 16 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) *
            (Real.cos (((n - k * L : ℕ) : ℝ) * trigGrid N s) * Real.cos (((n - k * L : ℕ) : ℝ) * θ i) -
             Real.cos (((n + k * L : ℕ) : ℝ) * trigGrid N s) * Real.cos (((n + k * L : ℕ) : ℝ) * θ i))) =
          (1 / 32 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) *
            (chebFun (n - k * L) (trigGrid N s) * (∑ i : Fin m, w s i * chebFun (n - k * L) (θ i)) -
             chebFun (n + k * L) (trigGrid N s) * (∑ i : Fin m, w s i * chebFun (n + k * L) (θ i))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        have hkL_lt : k * L < n := lt_of_le_of_lt (Nat.mul_le_mul_right L hk.2) hRL
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcheb_prod (n - k * L) (by omega), hcheb_prod (n + k * L) (by omega)]
        ring
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have hlow_lt : n - k * L < n + 1 := by omega
      have hrep_k := hw_rep s ⟨n - k * L, hlow_lt⟩
      dsimp only at hrep_k
      rw [hrep_k]
    dsimp [Sval]
    simp_rw [hinner_s]
    rw [gridAvg_const_mul, gridAvg_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [gridAvg_const_mul, gridAvg_sub]
    congr 1
    have hlow_avg : gridAvg N (fun s => chebFun (n - k * L) (trigGrid N s) *
        chebFun (n - k * L) (trigGrid N s)) = 1 := by
      rw [gridAvg_chebFun_mul N (n - k * L) (n - k * L) hN0 (by omega)]
      simp
    rw [hlow_avg]
  have havg_le : (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, Sval L ≤ C' := by
    calc
      (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, Sval L
          ≤ (1 / (M : ℝ)) * ∑ _L ∈ Finset.Icc 1 M, C' := by
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hS_le) (by positivity)
      _ = C' := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            field_simp [ne_of_gt hM_pos]
  have ha_avg_le_half : ∀ k ∈ Finset.Icc 1 (R - 1),
      (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, a (n + k * L) ≤ 1 / 2 := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.Icc 1 M) (fun L => a (n + k * L))
    have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
      simp [Nat.card_Icc]
    rw [hcard] at hcs
    have hinj : ∑ L ∈ Finset.Icc 1 M, (a (n + k * L)) ^ 2 ≤
        ∑ j ∈ Finset.Icc (n + 1) (N - 1), (a j) ^ 2 := by
      have himg : (Finset.Icc 1 M).image (fun L => n + k * L) ⊆ Finset.Icc (n + 1) (N - 1) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨L, hL, rfl⟩
        simp only [Finset.mem_Icc] at hL ⊢
        have hkL_pos : 1 ≤ k * L := Nat.mul_pos (by omega) (by omega)
        have hkL_lt : k * L < n := lt_of_le_of_lt (Nat.mul_le_mul hk.2 hL.2) hRM_lt_n
        omega
      calc
        ∑ L ∈ Finset.Icc 1 M, (a (n + k * L)) ^ 2
            = ∑ j ∈ (Finset.Icc 1 M).image (fun L => n + k * L), (a j) ^ 2 := by
              symm
              refine Finset.sum_image fun L₁ _ L₂ _ hEq => ?_
              have hmul : k * L₁ = k * L₂ := by omega
              exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hmul
        _ ≤ ∑ j ∈ Finset.Icc (n + 1) (N - 1), (a j) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
    have hsq_le : ((1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, a (n + k * L)) ^ 2 ≤ 1 / 4 := by
      have hnum : 2 * C' ^ 2 * (D : ℝ) ≤ (1 / 4 : ℝ) * (M : ℝ) := by
        have hε_bound : 8 * C' ^ 2 * (R : ℝ) * ε ≤ 1 / 4 := by
          dsimp [ε]
          have hden : (0 : ℝ) < 32 * C' ^ 2 * (R : ℝ) + 1 := by
            have : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
            positivity
          rw [mul_one_div, div_le_iff₀ hden]
          linarith
        calc
          2 * C' ^ 2 * (D : ℝ) ≤ 2 * C' ^ 2 * (ε * (n : ℝ)) := by gcongr
          _ ≤ 2 * C' ^ 2 * (ε * (4 * (R : ℝ) * (M : ℝ))) := by gcongr
          _ = (8 * C' ^ 2 * (R : ℝ) * ε) * (M : ℝ) := by ring
          _ ≤ (1 / 4 : ℝ) * (M : ℝ) := by gcongr
      calc
        ((1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, a (n + k * L)) ^ 2
            = (1 / (M : ℝ) ^ 2) * (∑ L ∈ Finset.Icc 1 M, a (n + k * L)) ^ 2 := by ring
        _ ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) * ∑ L ∈ Finset.Icc 1 M, (a (n + k * L)) ^ 2) := by
            gcongr
        _ ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) * (2 * C' ^ 2 * (D : ℝ))) := by
            gcongr; exact le_trans hinj ha_sq
        _ ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) * ((1 / 4 : ℝ) * (M : ℝ))) := by gcongr
        _ = 1 / 4 := by field_simp [ne_of_gt hM_pos]
    nlinarith
  have havg_ge : (1 / 64 : ℝ) * Real.log (R : ℝ) ≤
      (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, Sval L := by
    have hsum_eq :
        (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, Sval L =
          (1 / 32 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) *
            (1 - (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, a (n + k * L)) := by
      have hcongr : ∑ L ∈ Finset.Icc 1 M, Sval L =
          ∑ L ∈ Finset.Icc 1 M,
            (1 / 32 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) * (1 - a (n + k * L)) :=
        Finset.sum_congr rfl hS_eq
      rw [hcongr, ← Finset.mul_sum, Finset.sum_comm]
      rw [← mul_assoc, mul_comm (1 / (M : ℝ)) (1 / 32 : ℝ), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      field_simp [ne_of_gt hM_pos]
    rw [hsum_eq]
    calc
      (1 / 64 : ℝ) * Real.log (R : ℝ)
          ≤ (1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (log_le_sum_inv R (by omega)) (by norm_num)
      _ = (1 / 32 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) * (1 / 2 : ℝ) := by
            rw [← Finset.sum_mul]; ring
      _ ≤ (1 / 32 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) *
            (1 - (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, a (n + k * L)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by norm_num)
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by simp only [Finset.mem_Icc] at hk; omega)
            have hhalf := ha_avg_le_half k hk
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-! ### Rademacher averaging, cube convex combinations, and spectral bounds for `erdos_1133` -/

private lemma bessel_euclidean_fintype {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : κ → EuclideanSpace ℝ ι)
    (he : ∀ k₁ k₂, inner ℝ (e k₁) (e k₂) = if k₁ = k₂ then 1 else 0)
    (v : EuclideanSpace ℝ ι) :
    ∑ k : κ, (inner ℝ (e k) v) ^ 2 ≤ ∑ i : ι, (v i) ^ 2 := by
  let eqv : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hsum : ∑ k : κ, (inner ℝ (e k) v) ^ 2 =
      ∑ d : Fin (Fintype.card κ), (inner ℝ (e (eqv.symm d)) v) ^ 2 :=
    (Equiv.sum_comp eqv.symm (fun k => (inner ℝ (e k) v) ^ 2)).symm
  rw [hsum]
  refine bessel_euclidean (fun d => e (eqv.symm d)) ?_ v
  intro d₁ d₂
  rw [he (eqv.symm d₁) (eqv.symm d₂)]
  by_cases h : d₁ = d₂
  · subst h; simp
  · have h' : eqv.symm d₁ ≠ eqv.symm d₂ := fun heq => h (eqv.symm.injective heq)
    simp [h, h']

private lemma sq_gridAvg_le_gridAvg_sq (N : ℕ) (hN : 0 < N) (f : Fin (2 * N) → ℝ) :
    (gridAvg N f) ^ 2 ≤ gridAvg N (fun s => (f s) ^ 2) := by
  unfold gridAvg
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (2 * N))) f
  have hcard : ((Finset.univ : Finset (Fin (2 * N))).card : ℝ) = 2 * (N : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  rw [hcard] at hcs
  have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    positivity
  calc
    (1 / (2 * (N : ℝ)) * ∑ s : Fin (2 * N), f s) ^ 2
        = (1 / (2 * (N : ℝ)) ^ 2) * (∑ s : Fin (2 * N), f s) ^ 2 := by ring
    _ ≤ (1 / (2 * (N : ℝ)) ^ 2) * ((2 * (N : ℝ)) * ∑ s : Fin (2 * N), (f s) ^ 2) := by
        gcongr
    _ = 1 / (2 * (N : ℝ)) * ∑ s : Fin (2 * N), (f s) ^ 2 := by
        field_simp [ne_of_gt hNpos]

private lemma chebPoly_finset_sum {ι : Type*} (m : ℕ) (s : Finset ι)
    (c : ι → ℝ) (a : ι → Fin (m + 1) → ℝ) :
    chebPoly m (fun r => ∑ y ∈ s, c y * a y r) =
      ∑ y ∈ s, Polynomial.C (c y) * chebPoly m (a y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    unfold chebPoly
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs <;> simp
  | insert y s hy ih =>
    have hfun : (fun r : Fin (m + 1) => ∑ u ∈ insert y s, c u * a u r) =
        c y • a y + fun r => ∑ u ∈ s, c u * a u r := by
      ext r
      rw [Finset.sum_insert hy]
      rfl
    rw [hfun, chebPoly_add, chebPoly_smul, ih, Finset.sum_insert hy]

private def signBit (b : Bool) : ℝ := if b then 1 else -1

private def rademacherVec {n : ℕ} (y : Fin n → Bool) : Fin n → ℝ :=
  fun i => signBit (y i)

private lemma signBit_sq (b : Bool) : signBit b * signBit b = 1 := by
  cases b <;> norm_num [signBit]

private lemma signBit_not (b : Bool) : signBit (!b) = -signBit b := by
  cases b <;> norm_num [signBit]

private lemma rademacherVec_mem_Icc {n : ℕ} (y : Fin n → Bool) (i : Fin n) :
    rademacherVec y i ∈ Icc (-1 : ℝ) 1 := by
  unfold rademacherVec signBit
  cases y i <;> constructor <;> norm_num

private lemma sum_rademacher_mul_eq_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ∑ y : Fin n → Bool, rademacherVec y i * rademacherVec y j = 0 := by
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun y => Function.update y i (!y i)
  have hinv : ∀ y, flip (flip y) = y := by
    intro y
    ext k
    dsimp [flip]
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hsum_eq :
      ∑ y : Fin n → Bool, rademacherVec (flip y) i * rademacherVec (flip y) j =
        ∑ y : Fin n → Bool, rademacherVec y i * rademacherVec y j := by
    refine Finset.sum_bij (fun y _ => flip y) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro y₁ _ y₂ _ hEq
      have := congrArg flip hEq
      rwa [hinv y₁, hinv y₂] at this
    · intro y _
      exact ⟨flip y, Finset.mem_univ _, hinv y⟩
  have hneg :
      ∑ y : Fin n → Bool, rademacherVec (flip y) i * rademacherVec (flip y) j =
        -(∑ y : Fin n → Bool, rademacherVec y i * rademacherVec y j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp [rademacherVec, flip]
    rw [Function.update_self, Function.update_of_ne (Ne.symm hij), signBit_not]
    ring
  linarith

private lemma sum_rademacher_dot_sq {n : ℕ} (u : Fin n → ℝ) :
    ∑ y : Fin n → Bool, (∑ i : Fin n, u i * rademacherVec y i) ^ 2 =
      (2 : ℝ) ^ n * ∑ i : Fin n, (u i) ^ 2 := by
  have hexp :
      ∑ y : Fin n → Bool, (∑ i : Fin n, u i * rademacherVec y i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (u i * u j) * ∑ y : Fin n → Bool, rademacherVec y i * rademacherVec y j := by
    have h1 : ∀ y : Fin n → Bool,
        (∑ i : Fin n, u i * rademacherVec y i) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (rademacherVec y i * rademacherVec y j) := by
      intro y
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner :
      ∑ j : Fin n, (u i * u j) * ∑ y : Fin n → Bool, rademacherVec y i * rademacherVec y j =
        ∑ j : Fin n, if j = i then (2 : ℝ) ^ n * (u i) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      have h1 : ∑ y : Fin n → Bool, rademacherVec y j * rademacherVec y j = (2 : ℝ) ^ n := by
        have : ∀ y : Fin n → Bool, rademacherVec y j * rademacherVec y j = 1 :=
          fun y => signBit_sq (y j)
        simp_rw [this]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [h1]; ring
    · simp only [hji, ↓reduceIte]
      rw [sum_rademacher_mul_eq_zero i j (Ne.symm hji), mul_zero]
  rw [hinner]
  simp

private noncomputable def cubeWeight {n : ℕ} (z : Fin n → ℝ) (y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, ((1 + rademacherVec y i * z i) / 2)

private lemma cubeWeight_nonneg {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, |z i| ≤ 1)
    (y : Fin n → Bool) : 0 ≤ cubeWeight z y := by
  unfold cubeWeight
  refine Finset.prod_nonneg fun i _ => ?_
  have hi := abs_le.mp (hz i)
  unfold rademacherVec signBit
  cases y i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

private lemma sum_cubeWeight {n : ℕ} (z : Fin n → ℝ) :
    ∑ y : Fin n → Bool, cubeWeight z y = 1 := by
  unfold cubeWeight rademacherVec
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => (1 + signBit b * z i) / 2)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [signBit, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma sum_cubeWeight_mul_rademacher {n : ℕ} (z : Fin n → ℝ) (i₀ : Fin n) :
    ∑ y : Fin n → Bool, cubeWeight z y * rademacherVec y i₀ = z i₀ := by
  have hprod : ∀ y : Fin n → Bool,
      cubeWeight z y * rademacherVec y i₀ =
        ∏ i : Fin n, (if i = i₀ then ((1 + signBit (y i) * z i) / 2) * signBit (y i)
                      else (1 + signBit (y i) * z i) / 2) := by
    intro y
    unfold cubeWeight rademacherVec
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hrest :
        ∏ i ∈ Finset.univ.erase i₀, (1 + signBit (y i) * z i) / 2 =
          ∏ i ∈ Finset.univ.erase i₀,
            (if i = i₀ then ((1 + signBit (y i) * z i) / 2) * signBit (y i)
             else (1 + signBit (y i) * z i) / 2) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [hne]
    rw [hrest]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if i = i₀ then ((1 + signBit b * z i) / 2) * signBit b else (1 + signBit b * z i) / 2)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h0 : ∑ b : Bool, (if i₀ = i₀ then ((1 + signBit b * z i₀) / 2) * signBit b
      else (1 + signBit b * z i₀) / 2) = z i₀ := by
    simp only [↓reduceIte]
    rw [Fintype.sum_bool]
    simp only [signBit, ↓reduceIte, Bool.false_eq_true]
    ring
  have h1 : ∏ i ∈ Finset.univ.erase i₀, ∑ b : Bool,
      (if i = i₀ then ((1 + signBit b * z i) / 2) * signBit b
       else (1 + signBit b * z i) / 2) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simp only [hne, ↓reduceIte]
    rw [Fintype.sum_bool]
    simp only [signBit, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [h0, h1, mul_one]

private lemma sum_sq_weighted_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y : ι, p y = 1) (v : ι → κ → ℝ) :
    ∑ i : κ, (∑ y : ι, p y * v y i) ^ 2 ≤ ∑ y : ι, p y * ∑ i : κ, (v y i) ^ 2 := by
  have hpt : ∀ i : κ, (∑ y : ι, p y * v y i) ^ 2 ≤ ∑ y : ι, p y * (v y i) ^ 2 := by
    intro i
    have hrew : ∑ y : ι, p y * v y i = ∑ y : ι, Real.sqrt (p y) * (Real.sqrt (p y) * v y i) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hp y)]
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun y => Real.sqrt (p y)) (fun y => Real.sqrt (p y) * v y i)
    have h1 : ∑ y : ι, (Real.sqrt (p y)) ^ 2 = 1 := by
      simpa [Real.sq_sqrt (hp _)] using hsum
    have h2 : ∑ y : ι, (Real.sqrt (p y) * v y i) ^ 2 = ∑ y : ι, p y * (v y i) ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_pow, Real.sq_sqrt (hp y)]
    rw [h1, one_mul, h2] at hcs
    exact hcs
  calc
    ∑ i : κ, (∑ y : ι, p y * v y i) ^ 2
        ≤ ∑ i : κ, ∑ y : ι, p y * (v y i) ^ 2 := Finset.sum_le_sum fun i _ => hpt i
    _ = ∑ y : ι, p y * ∑ i : κ, (v y i) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]

private lemma matrix_mul_transpose_isHermitian {n m : ℕ} (E : Matrix (Fin n) (Fin m) ℝ) :
    (E * Eᵀ).IsHermitian := by
  change (E * Eᵀ)ᴴ = E * Eᵀ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma dot_mulVec_eq_dot_transpose_mulVec {n m : ℕ}
    (E : Matrix (Fin n) (Fin m) ℝ) (u : Fin n → ℝ) (a : Fin m → ℝ) :
    ∑ i : Fin n, u i * (E *ᵥ a) i = ∑ r : Fin m, (Eᵀ *ᵥ u) r * a r := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

private lemma spectral_decomposition_summary {n m : ℕ}
    (E : Matrix (Fin n) (Fin (m + 1)) ℝ) {C B_err τ : ℝ} (_hC : 0 ≤ C) (hτ : 0 < τ)
    (happrox : ∀ y : Fin n → Bool, ∃ a : Fin (m + 1) → ℝ,
      (∑ r : Fin (m + 1), (a r) ^ 2 ≤ C ^ 2) ∧
      (∑ i : Fin n, ((E *ᵥ a) i - rademacherVec y i) ^ 2 ≤ B_err)) :
    ∃ (D : ℕ) (e : Fin D → EuclideanSpace ℝ (Fin (m + 1)))
      (pinv : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (m + 1))),
      (D : ℝ) ≤ (m : ℝ) + 1 - (n : ℝ) + 2 * B_err + 2 * τ * C ^ 2 ∧
      (∀ d₁ d₂ : Fin D, inner ℝ (e d₁) (e d₂) = if d₁ = d₂ then 1 else 0) ∧
      (∀ z₁ z₂ : Fin n → ℝ, pinv (fun i => z₁ i + z₂ i) = pinv z₁ + pinv z₂) ∧
      (∀ z₁ z₂ : Fin n → ℝ, pinv (fun i => z₁ i - z₂ i) = pinv z₁ - pinv z₂) ∧
      (∀ (c : ℝ) (z : Fin n → ℝ), pinv (fun i => c * z i) = c • pinv z) ∧
      (∀ z : Fin n → ℝ, ∑ r : Fin (m + 1), (pinv z r) ^ 2 ≤ (1 / τ) * ∑ i : Fin n, (z i) ^ 2) ∧
      (∀ a : Fin (m + 1) → ℝ,
        WithLp.toLp 2 a = pinv (E *ᵥ a) + ∑ d : Fin D, inner ℝ (e d) (WithLp.toLp 2 a) • e d) := by
  let M : Matrix (Fin n) (Fin n) ℝ := E * Eᵀ
  have hM : M.IsHermitian := matrix_mul_transpose_isHermitian E
  let u : Fin n → EuclideanSpace ℝ (Fin n) := fun j => hM.eigenvectorBasis j
  let lam : Fin n → ℝ := hM.eigenvalues
  have hu_orth : ∀ j k : Fin n, inner ℝ (u j) (u k) = if j = k then 1 else 0 :=
    fun j k => orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal j k
  have h_eig : ∀ j : Fin n, M *ᵥ ⇑(u j) = lam j • ⇑(u j) :=
    fun j => hM.mulVec_eigenvectorBasis j
  let ETu : Fin n → EuclideanSpace ℝ (Fin (m + 1)) := fun j => WithLp.toLp 2 (Eᵀ *ᵥ ⇑(u j))
  have hETu_inner : ∀ j k : Fin n,
      inner ℝ (ETu j) (ETu k) = if j = k then lam k else 0 := by
    intro j k
    rw [euclidean_inner_eq_sum]
    have h1 : ∑ r : Fin (m + 1), (ETu j) r * (ETu k) r =
        ∑ i : Fin n, (u j) i * (M *ᵥ ⇑(u k)) i := by
      have hmul : M *ᵥ ⇑(u k) = E *ᵥ (Eᵀ *ᵥ ⇑(u k)) := by
        dsimp [M]; rw [Matrix.mulVec_mulVec]
      rw [hmul]
      exact (dot_mulVec_eq_dot_transpose_mulVec E (⇑(u j)) (Eᵀ *ᵥ ⇑(u k))).symm
    rw [h1, h_eig k]
    have h2 : ∑ i : Fin n, (u j) i * (lam k • ⇑(u k)) i =
        lam k * ∑ i : Fin n, (u j) i * (u k) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h2, ← euclidean_inner_eq_sum, hu_orth j k]
    split_ifs <;> ring
  have hlam_nonneg : ∀ j : Fin n, 0 ≤ lam j := by
    intro j
    have h1 := hETu_inner j j
    simp only [↓reduceIte] at h1
    rw [← h1, euclidean_inner_eq_sum]
    exact Finset.sum_nonneg fun r _ => mul_self_nonneg _
  have hETu_zero_of_lam_zero : ∀ j : Fin n, lam j = 0 → ETu j = 0 := by
    intro j h0
    have h1 := hETu_inner j j
    simp only [↓reduceIte, h0] at h1
    rw [euclidean_inner_eq_sum] at h1
    have hsq : ∑ r : Fin (m + 1), ((ETu j) r) ^ 2 = 0 := by simpa [sq] using h1
    have hcoord : ∀ r : Fin (m + 1), (ETu j) r = 0 := by
      intro r
      have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsq r (Finset.mem_univ r)
      exact sq_eq_zero_iff.mp hr
    ext r
    exact hcoord r
  -- Small and large eigenvalue index sets
  set Bset : Finset (Fin n) := Finset.univ.filter (fun j => lam j < τ)
  set Gset : Finset (Fin n) := Finset.univ.filter (fun j => τ ≤ lam j)
  have hBG_card : Bset.card + Gset.card = n := by
    have hdisj : Disjoint Bset Gset := by
      rw [Finset.disjoint_left]
      intro j hjB hjG
      simp only [Bset, Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hjB hjG
      linarith
    have hunion : Bset ∪ Gset = Finset.univ := by
      ext j
      simp only [Bset, Gset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge (lam j) τ
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  -- Master bound on Bset.card via Rademacher averaging
  have hB_bound : (Bset.card : ℝ) ≤ 2 * B_err + 2 * τ * C ^ 2 := by
    have hper_y : ∀ y : Fin n → Bool,
        ∑ j ∈ Bset, (∑ i : Fin n, (u j) i * rademacherVec y i) ^ 2 ≤
          2 * B_err + 2 * τ * C ^ 2 := by
      intro y
      obtain ⟨a, ha_norm, ha_err⟩ := happrox y
      let aE : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 a
      let errE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => rademacherVec y i - (E *ᵥ a) i)
      have hsplit : ∀ j ∈ Bset,
          (∑ i : Fin n, (u j) i * rademacherVec y i) ^ 2 ≤
            2 * (inner ℝ (u j) errE) ^ 2 + 2 * (inner ℝ (ETu j) aE) ^ 2 := by
        intro j _
        have hsum_eq : ∑ i : Fin n, (u j) i * rademacherVec y i =
            inner ℝ (u j) errE + inner ℝ (ETu j) aE := by
          rw [euclidean_inner_eq_sum (u j) errE, euclidean_inner_eq_sum (ETu j) aE]
          have hEa : ∑ r : Fin (m + 1), (ETu j) r * aE r = ∑ i : Fin n, (u j) i * (E *ᵥ a) i :=
            (dot_mulVec_eq_dot_transpose_mulVec E (⇑(u j)) a).symm
          rw [hEa, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [errE]
          ring
        rw [hsum_eq]
        nlinarith [sq_nonneg (inner ℝ (u j) errE - inner ℝ (ETu j) aE)]
      have hterm1 : ∑ j ∈ Bset, (inner ℝ (u j) errE) ^ 2 ≤ B_err := by
        calc
          ∑ j ∈ Bset, (inner ℝ (u j) errE) ^ 2
              ≤ ∑ j : Fin n, (inner ℝ (u j) errE) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bset) fun _ _ _ => sq_nonneg _
          _ ≤ ∑ i : Fin n, (errE i) ^ 2 := bessel_euclidean u hu_orth errE
          _ = ∑ i : Fin n, ((E *ᵥ a) i - rademacherVec y i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_; dsimp [errE]; ring
          _ ≤ B_err := ha_err
      have hterm2 : ∑ j ∈ Bset, (inner ℝ (ETu j) aE) ^ 2 ≤ τ * C ^ 2 := by
        set Bpos : Finset (Fin n) := Bset.filter (fun j => 0 < lam j)
        have hsub : ∑ j ∈ Bset, (inner ℝ (ETu j) aE) ^ 2 =
            ∑ j ∈ Bpos, (inner ℝ (ETu j) aE) ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j hjB hjP => ?_
          have hle : lam j ≤ 0 := by
            dsimp [Bpos] at hjP
            simp only [Finset.mem_filter, hjB, true_and, not_lt] at hjP
            exact hjP
          have h0 : lam j = 0 := le_antisymm hle (hlam_nonneg j)
          rw [hETu_zero_of_lam_zero j h0, inner_zero_left]
          ring
        rw [hsub, ← Finset.sum_coe_sort Bpos]
        let wB : Bpos → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun j => (1 / Real.sqrt (lam j.1)) • ETu j.1
        have hwB_orth : ∀ j₁ j₂ : Bpos, inner ℝ (wB j₁) (wB j₂) = if j₁ = j₂ then 1 else 0 := by
          intro j₁ j₂
          dsimp [wB]
          rw [real_inner_smul_left, real_inner_smul_right, hETu_inner j₁.1 j₂.1]
          by_cases hEq : j₁ = j₂
          · subst hEq
            simp only [↓reduceIte]
            have hpos : 0 < lam j₁.1 := (Finset.mem_filter.mp j₁.2).2
            have hne : Real.sqrt (lam j₁.1) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
            have hsq : Real.sqrt (lam j₁.1) * Real.sqrt (lam j₁.1) = lam j₁.1 :=
              Real.mul_self_sqrt (le_of_lt hpos)
            calc
              (1 / Real.sqrt (lam j₁.1)) * ((1 / Real.sqrt (lam j₁.1)) * lam j₁.1)
                  = lam j₁.1 / (Real.sqrt (lam j₁.1) * Real.sqrt (lam j₁.1)) := by ring
              _ = lam j₁.1 / lam j₁.1 := by rw [hsq]
              _ = 1 := div_self (ne_of_gt hpos)
          · have hne : j₁.1 ≠ j₂.1 := fun h => hEq (Subtype.ext h)
            simp [hEq, hne]
        have hrew : ∀ j : Bpos, (inner ℝ (ETu j.1) aE) ^ 2 = lam j.1 * (inner ℝ (wB j) aE) ^ 2 := by
          intro j
          have hpos : 0 < lam j.1 := (Finset.mem_filter.mp j.2).2
          dsimp [wB]
          rw [real_inner_smul_left, mul_pow, one_div, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
          field_simp [ne_of_gt hpos]
        calc
          ∑ j : Bpos, (inner ℝ (ETu j.1) aE) ^ 2
              = ∑ j : Bpos, lam j.1 * (inner ℝ (wB j) aE) ^ 2 :=
              Finset.sum_congr rfl fun j _ => hrew j
          _ ≤ ∑ j : Bpos, τ * (inner ℝ (wB j) aE) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hjB : j.1 ∈ Bset := (Finset.mem_filter.mp j.2).1
              have hlt : lam j.1 < τ := (Finset.mem_filter.mp hjB).2
              exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (sq_nonneg _)
          _ = τ * ∑ j : Bpos, (inner ℝ (wB j) aE) ^ 2 := by rw [← Finset.mul_sum]
          _ ≤ τ * ∑ r : Fin (m + 1), (aE r) ^ 2 :=
              mul_le_mul_of_nonneg_left (bessel_euclidean_fintype wB hwB_orth aE) (le_of_lt hτ)
          _ ≤ τ * C ^ 2 := mul_le_mul_of_nonneg_left ha_norm (le_of_lt hτ)
      calc
        ∑ j ∈ Bset, (∑ i : Fin n, (u j) i * rademacherVec y i) ^ 2
            ≤ ∑ j ∈ Bset, (2 * (inner ℝ (u j) errE) ^ 2 + 2 * (inner ℝ (ETu j) aE) ^ 2) :=
            Finset.sum_le_sum hsplit
        _ = 2 * (∑ j ∈ Bset, (inner ℝ (u j) errE) ^ 2) +
            2 * (∑ j ∈ Bset, (inner ℝ (ETu j) aE) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * B_err + 2 * (τ * C ^ 2) := by gcongr
        _ = 2 * B_err + 2 * τ * C ^ 2 := by ring
    have hsum_y : ∑ y : Fin n → Bool, ∑ j ∈ Bset, (∑ i : Fin n, (u j) i * rademacherVec y i) ^ 2 ≤
        ∑ _y : Fin n → Bool, (2 * B_err + 2 * τ * C ^ 2) :=
      Finset.sum_le_sum fun y _ => hper_y y
    have hLHS :
        ∑ y : Fin n → Bool, ∑ j ∈ Bset, (∑ i : Fin n, (u j) i * rademacherVec y i) ^ 2 =
          (2 : ℝ) ^ n * (Bset.card : ℝ) := by
      rw [Finset.sum_comm]
      have hterm : ∀ j ∈ Bset,
          ∑ y : Fin n → Bool, (∑ i : Fin n, (u j) i * rademacherVec y i) ^ 2 = (2 : ℝ) ^ n := by
        intro j _
        rw [sum_rademacher_dot_sq]
        have hu1 : ∑ i : Fin n, ((u j) i) ^ 2 = 1 := by
          have h1 := hu_orth j j
          simp only [↓reduceIte] at h1
          rw [euclidean_inner_eq_sum] at h1
          simpa [sq] using h1
        rw [hu1, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hRHS :
        ∑ _y : Fin n → Bool, (2 * B_err + 2 * τ * C ^ 2) =
          (2 : ℝ) ^ n * (2 * B_err + 2 * τ * C ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hLHS, hRHS] at hsum_y
    exact le_of_mul_le_mul_left hsum_y (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
  -- Orthonormal right singular vectors for Gset
  let wG : Gset → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun j => (1 / Real.sqrt (lam j.1)) • ETu j.1
  have hlamG_pos : ∀ j : Gset, 0 < lam j.1 := fun j =>
    lt_of_lt_of_le hτ (Finset.mem_filter.mp j.2).2
  have hwG_orth : ∀ j₁ j₂ : Gset, inner ℝ (wG j₁) (wG j₂) = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    dsimp [wG]
    rw [real_inner_smul_left, real_inner_smul_right, hETu_inner j₁.1 j₂.1]
    by_cases hEq : j₁ = j₂
    · subst hEq
      simp only [↓reduceIte]
      have hpos := hlamG_pos j₁
      have hsq : Real.sqrt (lam j₁.1) * Real.sqrt (lam j₁.1) = lam j₁.1 :=
        Real.mul_self_sqrt (le_of_lt hpos)
      calc
        (1 / Real.sqrt (lam j₁.1)) * ((1 / Real.sqrt (lam j₁.1)) * lam j₁.1)
            = lam j₁.1 / (Real.sqrt (lam j₁.1) * Real.sqrt (lam j₁.1)) := by ring
        _ = lam j₁.1 / lam j₁.1 := by rw [hsq]
        _ = 1 := div_self (ne_of_gt hpos)
    · have hne : j₁.1 ≠ j₂.1 := fun h => hEq (Subtype.ext h)
      simp [hEq, hne]
  have hwG_orthonormal : Orthonormal ℝ wG := orthonormal_iff_ite.mpr hwG_orth
  set VG : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
    Submodule.span ℝ (Set.range wG)
  have hVG_dim : Module.finrank ℝ VG = Gset.card := by
    rw [finrank_span_eq_card hwG_orthonormal.linearIndependent, Fintype.card_coe]
  set D : ℕ := Module.finrank ℝ VGᗮ
  have hD_sum : Gset.card + D = m + 1 := by
    have := Submodule.finrank_add_finrank_orthogonal VG
    rw [hVG_dim, finrank_euclideanSpace, Fintype.card_fin] at this
    exact this
  let bPerp : OrthonormalBasis (Fin D) ℝ VGᗮ := stdOrthonormalBasis ℝ VGᗮ
  let e : Fin D → EuclideanSpace ℝ (Fin (m + 1)) := fun d => (bPerp d : EuclideanSpace ℝ (Fin (m + 1)))
  have he_orth : ∀ d₁ d₂ : Fin D, inner ℝ (e d₁) (e d₂) = if d₁ = d₂ then 1 else 0 := by
    intro d₁ d₂
    change inner ℝ (bPerp d₁) (bPerp d₂) = if d₁ = d₂ then 1 else 0
    exact orthonormal_iff_ite.mp bPerp.orthonormal d₁ d₂
  let pinv : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) := fun z =>
    ∑ j : Gset, ((1 / Real.sqrt (lam j.1)) * ∑ i : Fin n, (u j.1) i * z i) • wG j
  refine ⟨D, e, pinv, ?_, he_orth, ?_, ?_, ?_, ?_, ?_⟩
  · have hcast1 : (Gset.card : ℝ) + (D : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hD_sum
    have hcast2 : (Bset.card : ℝ) + (Gset.card : ℝ) = (n : ℝ) := by exact_mod_cast hBG_card
    linarith
  · intro z₁ z₂
    dsimp [pinv]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    congr 1
    have hsum : ∑ i : Fin n, (u j.1) i * (z₁ i + z₂ i) =
        (∑ i : Fin n, (u j.1) i * z₁ i) + ∑ i : Fin n, (u j.1) i * z₂ i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, mul_add]
  · intro z₁ z₂
    dsimp [pinv]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_smul]
    congr 1
    have hsum : ∑ i : Fin n, (u j.1) i * (z₁ i - z₂ i) =
        (∑ i : Fin n, (u j.1) i * z₁ i) - ∑ i : Fin n, (u j.1) i * z₂ i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, mul_sub]
  · intro c z
    dsimp [pinv]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [smul_smul]
    refine congrArg (· • wG j) ?_
    have hsum : ∑ i : Fin n, (u j.1) i * (c * z i) = c * ∑ i : Fin n, (u j.1) i * z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]; ring
  · intro z
    let c : Gset → ℝ := fun j => (1 / Real.sqrt (lam j.1)) * ∑ i : Fin n, (u j.1) i * z i
    have hnorm_sq : ∑ r : Fin (m + 1), (pinv z r) ^ 2 = ∑ j : Gset, (c j) ^ 2 := by
      have h1 : ∑ r : Fin (m + 1), (pinv z r) ^ 2 = inner ℝ (pinv z) (pinv z) := by
        rw [euclidean_inner_eq_sum]; refine Finset.sum_congr rfl fun r _ => sq _
      rw [h1]
      dsimp [pinv]
      change inner ℝ (∑ j : Gset, c j • wG j) (∑ k : Gset, c k • wG k) = ∑ j : Gset, (c j) ^ 2
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum]
      have hinner : ∑ k : Gset, inner ℝ (c j • wG j) (c k • wG k) =
          ∑ k : Gset, if j = k then (c j) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right, hwG_orth j k]
        split_ifs with hEq
        · subst hEq; ring
        · ring
      rw [hinner]
      simp
    rw [hnorm_sq]
    let zE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 z
    calc
      ∑ j : Gset, (c j) ^ 2
          = ∑ j : Gset, (1 / lam j.1) * (inner ℝ (u j.1) zE) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [c]
            rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt (hlamG_pos j)),
                euclidean_inner_eq_sum (u j.1) zE]
      _ ≤ ∑ j : Gset, (1 / τ) * (inner ℝ (u j.1) zE) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hge : τ ≤ lam j.1 := (Finset.mem_filter.mp j.2).2
            exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hτ hge) (sq_nonneg _)
      _ = (1 / τ) * ∑ j ∈ Gset, (inner ℝ (u j) zE) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_coe_sort Gset (fun j => (inner ℝ (u j) zE) ^ 2)]
      _ ≤ (1 / τ) * ∑ j : Fin n, (inner ℝ (u j) zE) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Gset) fun _ _ _ => sq_nonneg _)
              (by positivity)
      _ ≤ (1 / τ) * ∑ i : Fin n, (z i) ^ 2 :=
            mul_le_mul_of_nonneg_left (bessel_euclidean u hu_orth zE) (by positivity)
  · intro a
    let aE : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 a
    have hpinv_Ea : pinv (E *ᵥ a) = ∑ j : Gset, inner ℝ (wG j) aE • wG j := by
      dsimp [pinv]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [dot_mulVec_eq_dot_transpose_mulVec]
      dsimp [wG]
      rw [real_inner_smul_left, euclidean_inner_eq_sum (ETu j.1) aE]
    have hdiff_mem : aE - pinv (E *ᵥ a) ∈ VGᗮ := by
      rw [Submodule.mem_orthogonal']
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro y ⟨k, rfl⟩
        rw [hpinv_Ea, inner_sub_left, sum_inner]
        have hsum : ∑ j : Gset, inner ℝ (inner ℝ (wG j) aE • wG j) (wG k) =
            inner ℝ (wG k) aE := by
          have h1 : ∑ j : Gset, inner ℝ (inner ℝ (wG j) aE • wG j) (wG k) =
              ∑ j : Gset, if j = k then inner ℝ (wG k) aE else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [real_inner_smul_left, hwG_orth j k]
            split_ifs with hEq
            · subst hEq; ring
            · ring
          rw [h1]; simp
        rw [hsum, real_inner_comm]
        ring
      · exact inner_zero_right _
      · intro x₁ x₂ _ _ hx₁ hx₂; rw [inner_add_right, hx₁, hx₂, add_zero]
      · intro c x₁ _ hx₁; rw [inner_smul_right, hx₁, mul_zero]
    have hrepr : aE - pinv (E *ᵥ a) = ∑ d : Fin D, inner ℝ (e d) (aE - pinv (E *ᵥ a)) • e d := by
      have h1 := bPerp.sum_repr' ⟨aE - pinv (E *ᵥ a), hdiff_mem⟩
      have h2 := congrArg Subtype.val h1
      simpa [e] using h2.symm
    have hpinv_orth : ∀ d : Fin D, inner ℝ (e d) (pinv (E *ᵥ a)) = 0 := by
      intro d
      rw [hpinv_Ea, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_right]
      have hjVG : wG j ∈ VG := Submodule.subset_span ⟨j, rfl⟩
      have h0 : inner ℝ (e d) (wG j) = 0 :=
        (Submodule.mem_orthogonal' VG (e d)).mp (bPerp d).2 (wG j) hjVG
      rw [h0, mul_zero]
    have hdiff_eq : aE - pinv (E *ᵥ a) = ∑ d : Fin D, inner ℝ (e d) aE • e d := by
      rw [hrepr]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [inner_sub_right, hpinv_orth d, sub_zero]
    have hfinal := eq_add_of_sub_eq hdiff_eq
    exact hfinal.trans (add_comm _ _)

private noncomputable def basisVec (m r : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (fun j : Fin (m + 1) => if (j : ℕ) = r then (1 : ℝ) else 0)

private lemma inner_basisVec_right (m r : ℕ) (hr : r < m + 1)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    inner ℝ v (basisVec m r) = v ⟨r, hr⟩ := by
  rw [euclidean_inner_eq_sum]
  have hsum : ∑ j : Fin (m + 1), v j * (basisVec m r) j =
      ∑ j : Fin (m + 1), if j = ⟨r, hr⟩ then v j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [basisVec]
    by_cases hEq : (j : ℕ) = r
    · have hj : j = ⟨r, hr⟩ := Fin.ext hEq
      simp [hj]
    · have hj : j ≠ ⟨r, hr⟩ := fun h => hEq (congrArg Fin.val h)
      simp [hEq, hj]
  rw [hsum]
  simp

private lemma inner_basisVec_left (m r : ℕ) (hr : r < m + 1)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    inner ℝ (basisVec m r) v = v ⟨r, hr⟩ := by
  rw [real_inner_comm, inner_basisVec_right m r hr v]

private lemma inner_basisVec_basisVec (m r₁ r₂ : ℕ) (_hr₁ : r₁ < m + 1) (hr₂ : r₂ < m + 1) :
    inner ℝ (basisVec m r₁) (basisVec m r₂) = if r₁ = r₂ then 1 else 0 := by
  rw [inner_basisVec_right m r₂ hr₂]
  dsimp [basisVec]
  by_cases h : r₁ = r₂
  · subst h; simp
  · have h' : r₂ ≠ r₁ := Ne.symm h
    simp [h, h']

private lemma cheb_cos_mul_cos (j : ℕ) (hj : 0 < j) (φ₁ φ₂ : ℝ) :
    Real.cos ((j : ℝ) * φ₁) * Real.cos ((j : ℝ) * φ₂) =
      (1 / 2 : ℝ) * (chebFun j φ₁ * chebFun j φ₂) := by
  unfold chebFun
  have hj0 : j ≠ 0 := by omega
  simp only [hj0, ↓reduceIte]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc
    Real.cos ((j : ℝ) * φ₁) * Real.cos ((j : ℝ) * φ₂)
        = (1 / 2 : ℝ) * ((Real.sqrt 2 * Real.sqrt 2) *
            (Real.cos ((j : ℝ) * φ₁) * Real.cos ((j : ℝ) * φ₂))) := by rw [hsq]; ring
    _ = (1 / 2 : ℝ) * ((Real.sqrt 2 * Real.cos ((j : ℝ) * φ₁)) *
          (Real.sqrt 2 * Real.cos ((j : ℝ) * φ₂))) := by ring

private lemma pinv_finset_sum_linear {n m : ℕ} {ι : Type*}
    (pinv : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (m + 1)))
    (hadd : ∀ z₁ z₂ : Fin n → ℝ, pinv (fun i => z₁ i + z₂ i) = pinv z₁ + pinv z₂)
    (hsmul : ∀ (c : ℝ) (z : Fin n → ℝ), pinv (fun i => c * z i) = c • pinv z)
    (S : Finset ι) (c : ι → ℝ) (z : ι → Fin n → ℝ) :
    pinv (fun i => ∑ k ∈ S, c k * z k i) = ∑ k ∈ S, c k • pinv (z k) := by
  classical
  have hzero : pinv (fun _ => 0) = 0 := by
    have h := hsmul 0 (fun _ => 0)
    simpa using h
  induction S using Finset.induction with
  | empty => simpa using hzero
  | insert k S hk ih =>
    have hfun : (fun i => ∑ j ∈ insert k S, c j * z j i) =
        fun i => c k * z k i + ∑ j ∈ S, c j * z j i := by
      ext i; exact Finset.sum_insert hk
    rw [hfun, hadd, hsmul, ih, Finset.sum_insert hk]

private lemma erdos_1133_kernel_contradiction {n m R M D : ℕ} {C B_err τ : ℝ}
    (hC : 0 < C) (hR4 : 4 ≤ R) (hM2 : 2 ≤ M) (hRM_lt_m : (R - 1) * M < m)
    (hR_log : 256 * C + 512 ≤ Real.log (R : ℝ))
    (hτ : 0 < τ) (hBerr_bound : (1 / τ) * B_err * (R : ℝ) ≤ 1)
    (hD_M_half : (D : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ))
    (hD_M_C : C ^ 2 * (R : ℝ) * (D : ℝ) ≤ (M : ℝ))
    (θ : Fin n → ℝ)
    (E : Matrix (Fin n) (Fin (m + 1)) ℝ)
    (hE : ∀ (i : Fin n) (r : Fin (m + 1)), E i r = chebFun r (θ i))
    (a_y : (Fin n → Bool) → Fin (m + 1) → ℝ)
    (ha_y_bound : ∀ y : Fin n → Bool, ∀ xpt ∈ Icc (-1 : ℝ) 1,
      |(chebPoly m (a_y y)).eval xpt| ≤ C)
    (ha_y_err : ∀ y : Fin n → Bool,
      ∑ i : Fin n, ((E *ᵥ a_y y) i - rademacherVec y i) ^ 2 ≤ B_err)
    (e : Fin D → EuclideanSpace ℝ (Fin (m + 1)))
    (he_orth : ∀ d₁ d₂ : Fin D, inner ℝ (e d₁) (e d₂) = if d₁ = d₂ then 1 else 0)
    (pinv : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (m + 1)))
    (hpinv_add : ∀ z₁ z₂ : Fin n → ℝ, pinv (fun i => z₁ i + z₂ i) = pinv z₁ + pinv z₂)
    (hpinv_sub : ∀ z₁ z₂ : Fin n → ℝ, pinv (fun i => z₁ i - z₂ i) = pinv z₁ - pinv z₂)
    (hpinv_smul : ∀ (c : ℝ) (z : Fin n → ℝ), pinv (fun i => c * z i) = c • pinv z)
    (hpinv_norm : ∀ z : Fin n → ℝ,
      ∑ r : Fin (m + 1), (pinv z r) ^ 2 ≤ (1 / τ) * ∑ i : Fin n, (z i) ^ 2)
    (hdecomp : ∀ a : Fin (m + 1) → ℝ,
      WithLp.toLp 2 a = pinv (E *ᵥ a) + ∑ d : Fin D, inner ℝ (e d) (WithLp.toLp 2 a) • e d) :
    False := by
  set N : ℕ := m + R * M + 1
  have hN0 : 0 < N := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  set pCoeff : ℕ → ℝ := fun r => ∑ d : Fin D, (inner ℝ (e d) (basisVec m r)) ^ 2
  have hpCoeff_nonneg : ∀ r : ℕ, 0 ≤ pCoeff r := fun r =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpCoeff_sum : ∑ r ∈ Finset.range (m + 1), pCoeff r = (D : ℝ) := by
    dsimp [pCoeff]
    rw [Finset.sum_comm]
    have hinner : ∀ d : Fin D,
        ∑ r ∈ Finset.range (m + 1), (inner ℝ (e d) (basisVec m r)) ^ 2 = 1 := by
      intro d
      rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ => (inner ℝ (e d) (basisVec m r)) ^ 2)]
      have hsq : ∑ r : Fin (m + 1), (inner ℝ (e d) (basisVec m r)) ^ 2 =
          ∑ r : Fin (m + 1), ((e d) r) ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [inner_basisVec_right m r r.2 (e d)]
      rw [hsq]
      have h1 := he_orth d d
      simp only [↓reduceIte] at h1
      rw [euclidean_inner_eq_sum] at h1
      simpa [sq] using h1
    rw [Finset.sum_congr rfl fun d _ => hinner d]
    simp
  set fLow : ℕ → Fin (2 * N) → EuclideanSpace ℝ (Fin (m + 1)) := fun L s =>
    ∑ k ∈ Finset.Icc 1 (R - 1),
      ((1 / 32 : ℝ) * (1 / (k : ℝ)) * chebFun (m - k * L) (trigGrid N s)) •
        basisVec m (m - k * L)
  set psiLow : ℕ → Fin (2 * N) → EuclideanSpace ℝ (Fin (m + 1)) := fun L s =>
    ∑ k ∈ Finset.Icc 1 (R - 1),
      ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ)) * chebFun (m - k * L) (trigGrid N s)) •
        basisVec m (m - k * L)
  set zHigh : ℕ → Fin (2 * N) → Fin n → ℝ := fun L s i =>
    ∑ k ∈ Finset.Icc 1 (R - 1),
      ((1 / 32 : ℝ) * (1 / (k : ℝ)) * chebFun (m + k * L) (trigGrid N s)) *
        chebFun (m + k * L) (θ i)
  set zFull : ℕ → Fin (2 * N) → Fin n → ℝ := fun L s i =>
    kernelF m R L (trigGrid N s) (θ i)
  set aVec : ℕ → Fin (2 * N) → Fin (m + 1) → ℝ := fun L s r =>
    ∑ y : Fin n → Bool, cubeWeight (zFull L s) y * a_y y r
  set T5 : ℕ → ℝ := fun L =>
    gridAvg N (fun s => ∑ d : Fin D,
      inner ℝ (e d) (WithLp.toLp 2 (aVec L s)) * inner ℝ (e d) (psiLow L s))
  have hper_L : ∀ L ∈ Finset.Icc 1 M,
      (1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
          (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) * (1 - pCoeff (m - k * L)) - 1 + T5 L ≤
        2 * C ∧
      (T5 L) ^ 2 ≤ C ^ 2 * ∑ k ∈ Finset.Icc 1 (R - 1), pCoeff (m - k * L) := by
    intro L hL
    simp only [Finset.mem_Icc] at hL
    have hRL_lt_m : (R - 1) * L < m :=
      lt_of_le_of_lt (Nat.mul_le_mul_left (R - 1) hL.2) hRM_lt_m
    have hRL_le_m : (R - 1) * L ≤ m := le_of_lt hRL_lt_m
    have hsub_inj : ∀ k₁ ∈ Finset.Icc 1 (R - 1), ∀ k₂ ∈ Finset.Icc 1 (R - 1),
        m - k₁ * L = m - k₂ * L ↔ k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂
      simp only [Finset.mem_Icc] at hk₁ hk₂
      have h1 : k₁ * L < m := lt_of_le_of_lt (Nat.mul_le_mul_right L hk₁.2) hRL_lt_m
      have h2 : k₂ * L < m := lt_of_le_of_lt (Nat.mul_le_mul_right L hk₂.2) hRL_lt_m
      constructor
      · intro hEq
        have hmul : k₁ * L = k₂ * L := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) hmul
      · intro hEq; rw [hEq]
    have hz_abs : ∀ s : Fin (2 * N), ∀ i : Fin n, |zFull L s i| ≤ 1 := fun s i =>
      abs_kernelF_le_one m R L hRL_le_m (trigGrid N s) (θ i)
    have ha_poly_bound : ∀ s : Fin (2 * N), ∀ xpt ∈ Icc (-1 : ℝ) 1,
        |(chebPoly m (aVec L s)).eval xpt| ≤ C := by
      intro s xpt hxpt
      have hpoly : chebPoly m (aVec L s) =
          ∑ y : Fin n → Bool, Polynomial.C (cubeWeight (zFull L s) y) * chebPoly m (a_y y) :=
        chebPoly_finset_sum m Finset.univ (cubeWeight (zFull L s)) a_y
      rw [hpoly, Polynomial.eval_finsetSum]
      calc
        |∑ y : Fin n → Bool, (Polynomial.C (cubeWeight (zFull L s) y) * chebPoly m (a_y y)).eval xpt|
            ≤ ∑ y : Fin n → Bool,
                |(Polynomial.C (cubeWeight (zFull L s) y) * chebPoly m (a_y y)).eval xpt| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : Fin n → Bool, cubeWeight (zFull L s) y * C := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
                abs_of_nonneg (cubeWeight_nonneg (hz_abs s) y)]
            exact mul_le_mul_of_nonneg_left (ha_y_bound y xpt hxpt)
              (cubeWeight_nonneg (hz_abs s) y)
        _ = (∑ y : Fin n → Bool, cubeWeight (zFull L s) y) * C := (Finset.sum_mul ..).symm
        _ = C := by rw [sum_cubeWeight, one_mul]
    have ha_l2 : ∀ s : Fin (2 * N), ∑ r : Fin (m + 1), (aVec L s r) ^ 2 ≤ C ^ 2 := fun s =>
      sum_sq_le_of_chebPoly_bound N m (by omega) (aVec L s) (le_of_lt hC) (ha_poly_bound s)
    have ha_err : ∀ s : Fin (2 * N),
        ∑ i : Fin n, ((E *ᵥ aVec L s) i - zFull L s i) ^ 2 ≤ B_err := by
      intro s
      have hdiff : ∀ i : Fin n,
          (E *ᵥ aVec L s) i - zFull L s i =
            ∑ y : Fin n → Bool, cubeWeight (zFull L s) y * ((E *ᵥ a_y y) i - rademacherVec y i) := by
        intro i
        have hEa : (E *ᵥ aVec L s) i =
            ∑ y : Fin n → Bool, cubeWeight (zFull L s) y * (E *ᵥ a_y y) i := by
          simp only [Matrix.mulVec, dotProduct, aVec]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hEa, ← sum_cubeWeight_mul_rademacher (zFull L s) i, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hdiff]
      calc
        ∑ i : Fin n,
            (∑ y : Fin n → Bool, cubeWeight (zFull L s) y * ((E *ᵥ a_y y) i - rademacherVec y i)) ^ 2
            ≤ ∑ y : Fin n → Bool, cubeWeight (zFull L s) y *
                ∑ i : Fin n, ((E *ᵥ a_y y) i - rademacherVec y i) ^ 2 :=
            sum_sq_weighted_le (cubeWeight (zFull L s)) (cubeWeight_nonneg (hz_abs s))
              (sum_cubeWeight (zFull L s)) (fun y i => (E *ᵥ a_y y) i - rademacherVec y i)
        _ ≤ ∑ y : Fin n → Bool, cubeWeight (zFull L s) y * B_err := by
            refine Finset.sum_le_sum fun y _ => ?_
            exact mul_le_mul_of_nonneg_left (ha_y_err y) (cubeWeight_nonneg (hz_abs s) y)
        _ = (∑ y : Fin n → Bool, cubeWeight (zFull L s) y) * B_err := (Finset.sum_mul ..).symm
        _ = B_err := by rw [sum_cubeWeight, one_mul]
    have hinner_a_psi_le : ∀ s : Fin (2 * N),
        inner ℝ (WithLp.toLp 2 (aVec L s)) (psiLow L s) ≤ 2 * C := by
      intro s
      have heq_avg :
          trigAvg N (fun φ => (chebPoly m (aVec L s)).eval (Real.cos φ) *
              kernelPsi m R L (trigGrid N s) φ) =
            inner ℝ (WithLp.toLp 2 (aVec L s)) (psiLow L s) := by
        have hfun :
            (fun φ => (chebPoly m (aVec L s)).eval (Real.cos φ) *
                kernelPsi m R L (trigGrid N s) φ) =
            fun φ => ∑ r : Fin (m + 1), ∑ k ∈ Finset.Icc 1 (R - 1),
              ((aVec L s r * ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ)))) *
                chebFun (m - k * L) (trigGrid N s)) * (chebFun r φ * chebFun (m - k * L) φ) +
              ∑ r : Fin (m + 1), ∑ k ∈ Finset.Icc 1 (R - 1),
              ((aVec L s r * ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ)))) *
                chebFun (m + k * L) (trigGrid N s)) * (chebFun r φ * chebFun (m + k * L) φ) := by
          ext φ
          rw [eval_chebPoly_cos]
          unfold kernelPsi
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          have hkL : k * L < m := lt_of_le_of_lt (Nat.mul_le_mul_right L hk.2) hRL_lt_m
          rw [cheb_cos_mul_cos (m - k * L) (by omega), cheb_cos_mul_cos (m + k * L) (by omega)]
          ring
        rw [hfun, trigAvg_add, trigAvg_finset_sum, trigAvg_finset_sum]
        have hhigh0 :
            ∑ r : Fin (m + 1), trigAvg N (fun φ => ∑ k ∈ Finset.Icc 1 (R - 1),
              ((aVec L s r * ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ)))) *
                chebFun (m + k * L) (trigGrid N s)) * (chebFun r φ * chebFun (m + k * L) φ)) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [trigAvg_finset_sum]
          refine Finset.sum_eq_zero fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          have hkL_pos : 1 ≤ k * L := Nat.mul_pos (by omega) (by omega)
          have hkL_le : k * L ≤ R * M := Nat.mul_le_mul (by omega) hL.2
          rw [trigAvg_const_mul, trigAvg_chebFun_mul N r (m + k * L) hN0 (by omega)]
          have hne : (r : ℕ) ≠ m + k * L := by omega
          simp [hne]
        rw [hhigh0, add_zero]
        have hlow :
            ∑ r : Fin (m + 1), trigAvg N (fun φ => ∑ k ∈ Finset.Icc 1 (R - 1),
              ((aVec L s r * ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ)))) *
                chebFun (m - k * L) (trigGrid N s)) * (chebFun r φ * chebFun (m - k * L) φ)) =
            ∑ k ∈ Finset.Icc 1 (R - 1),
              ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ)) * chebFun (m - k * L) (trigGrid N s)) *
                inner ℝ (WithLp.toLp 2 (aVec L s)) (basisVec m (m - k * L)) := by
          have h1 :
              ∑ r : Fin (m + 1), trigAvg N (fun φ => ∑ k ∈ Finset.Icc 1 (R - 1),
                ((aVec L s r * ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ)))) *
                  chebFun (m - k * L) (trigGrid N s)) * (chebFun r φ * chebFun (m - k * L) φ)) =
              ∑ r : Fin (m + 1), ∑ k ∈ Finset.Icc 1 (R - 1),
                ((aVec L s r * ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ)))) *
                  chebFun (m - k * L) (trigGrid N s)) *
                  (if (r : ℕ) = m - k * L then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [trigAvg_finset_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [trigAvg_const_mul, trigAvg_chebFun_mul N r (m - k * L) hN0 (by omega)]
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          have hkL_lt : m - k * L < m + 1 := by omega
          rw [inner_basisVec_right m (m - k * L) hkL_lt]
          have hsum_r :
              ∑ r : Fin (m + 1),
                ((aVec L s r * ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ)))) *
                  chebFun (m - k * L) (trigGrid N s)) *
                  (if (r : ℕ) = m - k * L then (1 : ℝ) else 0) =
              ∑ r : Fin (m + 1),
                if r = ⟨m - k * L, hkL_lt⟩ then
                  ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ)) * chebFun (m - k * L) (trigGrid N s)) *
                    aVec L s r
                else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hEq : (r : ℕ) = m - k * L
            · have hr : r = ⟨m - k * L, hkL_lt⟩ := Fin.ext hEq
              simp only [hr, ↓reduceIte]; ring
            · have hr : r ≠ ⟨m - k * L, hkL_lt⟩ := fun h => hEq (congrArg Fin.val h)
              simp [hEq, hr]
          rw [hsum_r]
          simp
        rw [hlow]
        dsimp [psiLow]
        rw [inner_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [real_inner_smul_right]
      rw [← heq_avg]
      calc
        trigAvg N (fun φ => (chebPoly m (aVec L s)).eval (Real.cos φ) *
            kernelPsi m R L (trigGrid N s) φ)
            ≤ |trigAvg N (fun φ => (chebPoly m (aVec L s)).eval (Real.cos φ) *
                kernelPsi m R L (trigGrid N s) φ)| := le_abs_self _
        _ ≤ trigAvg N (fun φ => |(chebPoly m (aVec L s)).eval (Real.cos φ) *
                kernelPsi m R L (trigGrid N s) φ|) := abs_trigAvg_le N _
        _ ≤ trigAvg N (fun φ => C * |kernelPsi m R L (trigGrid N s) φ|) := by
            refine trigAvg_mono N fun φ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (ha_poly_bound s (Real.cos φ) ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩)
              (abs_nonneg _)
        _ = C * trigAvg N (fun φ => |kernelPsi m R L (trigGrid N s) φ|) := trigAvg_const_mul N C _
        _ ≤ C * 2 := by
            gcongr
            exact trigAvg_abs_kernelPsi_le_two N m R L hN0 (by omega) (by omega) hRL_le_m (by omega) _
        _ = 2 * C := by ring
    have hz_split : ∀ s : Fin (2 * N), ∀ i : Fin n,
        zFull L s i = (E *ᵥ ⇑(fLow L s)) i - zHigh L s i := by
      intro s i
      have hEf : (E *ᵥ ⇑(fLow L s)) i =
          ∑ k ∈ Finset.Icc 1 (R - 1),
            ((1 / 32 : ℝ) * (1 / (k : ℝ)) * chebFun (m - k * L) (trigGrid N s)) *
              chebFun (m - k * L) (θ i) := by
        simp only [Matrix.mulVec, dotProduct]
        have hcoord : ∀ r : Fin (m + 1), (fLow L s) r =
            ∑ k ∈ Finset.Icc 1 (R - 1),
              ((1 / 32 : ℝ) * (1 / (k : ℝ)) * chebFun (m - k * L) (trigGrid N s)) *
                (basisVec m (m - k * L)) r := by
          intro r
          dsimp [fLow]
          rw [← inner_basisVec_left m r r.2, inner_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [real_inner_smul_right, inner_basisVec_left m r r.2]
        simp_rw [hcoord, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        have hsum_r :
            ∑ r : Fin (m + 1), E i r *
              (((1 / 32 : ℝ) * (1 / (k : ℝ)) * chebFun (m - k * L) (trigGrid N s)) *
                (basisVec m (m - k * L)) r) =
            ∑ r : Fin (m + 1), if r = ⟨m - k * L, by omega⟩ then
              ((1 / 32 : ℝ) * (1 / (k : ℝ)) * chebFun (m - k * L) (trigGrid N s)) *
                chebFun (m - k * L) (θ i)
            else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp [basisVec]
          by_cases hEq : (r : ℕ) = m - k * L
          · have hr : r = ⟨m - k * L, by omega⟩ := Fin.ext hEq
            rw [hE i r, hEq]
            simp only [hr, ↓reduceIte]
            ring
          · have hr : r ≠ ⟨m - k * L, by omega⟩ := fun h => hEq (congrArg Fin.val h)
            simp [hEq, hr]
        rw [hsum_r]
        simp
      rw [hEf]
      dsimp [zFull, zHigh]
      unfold kernelF
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have hkL : k * L < m := lt_of_le_of_lt (Nat.mul_le_mul_right L hk.2) hRL_lt_m
      rw [cheb_cos_mul_cos (m - k * L) (by omega), cheb_cos_mul_cos (m + k * L) (by omega)]
      ring
    have ha_decomp : ∀ s : Fin (2 * N),
        inner ℝ (WithLp.toLp 2 (aVec L s)) (psiLow L s) =
          inner ℝ (fLow L s) (psiLow L s) -
          (∑ d : Fin D, inner ℝ (e d) (fLow L s) * inner ℝ (e d) (psiLow L s)) -
          inner ℝ (pinv (zHigh L s)) (psiLow L s) +
          inner ℝ (pinv (fun i => (E *ᵥ aVec L s) i - zFull L s i)) (psiLow L s) +
          ∑ d : Fin D, inner ℝ (e d) (WithLp.toLp 2 (aVec L s)) * inner ℝ (e d) (psiLow L s) := by
      intro s
      have h1 := hdecomp (aVec L s)
      have h2 := hdecomp (⇑(fLow L s))
      have hpinv_Ea :
          pinv (E *ᵥ aVec L s) =
            pinv (zFull L s) + pinv (fun i => (E *ᵥ aVec L s) i - zFull L s i) := by
        have hrew : E *ᵥ aVec L s = fun i => zFull L s i + ((E *ᵥ aVec L s) i - zFull L s i) := by
          ext i; ring
        conv_lhs => rw [hrew]
        exact hpinv_add _ _
      have hpinv_z : pinv (zFull L s) = pinv (E *ᵥ ⇑(fLow L s)) - pinv (zHigh L s) := by
        have hrew : zFull L s = fun i => (E *ᵥ ⇑(fLow L s)) i - zHigh L s i := funext (hz_split s)
        conv_lhs => rw [hrew]
        exact hpinv_sub _ _
      have hpinv_Ef :
          pinv (E *ᵥ ⇑(fLow L s)) = fLow L s - ∑ d : Fin D, inner ℝ (e d) (fLow L s) • e d := by
        have h2' : fLow L s = pinv (E *ᵥ ⇑(fLow L s)) +
            ∑ d : Fin D, inner ℝ (e d) (fLow L s) • e d := h2
        exact eq_sub_of_add_eq h2'.symm
      conv_lhs => rw [h1, hpinv_Ea, hpinv_z, hpinv_Ef]
      simp only [inner_add_left, inner_sub_left, sum_inner, real_inner_smul_left]
    have hT1 :
        gridAvg N (fun s => inner ℝ (fLow L s) (psiLow L s)) =
          (1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
            (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) := by
      have hexp : ∀ s : Fin (2 * N),
          inner ℝ (fLow L s) (psiLow L s) =
            ∑ k₁ ∈ Finset.Icc 1 (R - 1), ∑ k₂ ∈ Finset.Icc 1 (R - 1),
              ((1 / 64 : ℝ) * (1 / (k₁ : ℝ)) * (1 - (k₂ : ℝ) / (R : ℝ)) *
                (if m - k₁ * L = m - k₂ * L then 1 else 0)) *
              (chebFun (m - k₁ * L) (trigGrid N s) * chebFun (m - k₂ * L) (trigGrid N s)) := by
        intro s
        dsimp [fLow, psiLow]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
        simp only [Finset.mem_Icc] at hk₁ hk₂
        rw [real_inner_smul_left, real_inner_smul_right,
            inner_basisVec_basisVec m (m - k₁ * L) (m - k₂ * L) (by omega) (by omega)]
        ring
      simp_rw [hexp]
      rw [gridAvg_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      rw [gridAvg_finset_sum]
      have hinner :
          ∑ k₂ ∈ Finset.Icc 1 (R - 1),
            gridAvg N (fun s =>
              ((1 / 64 : ℝ) * (1 / (k₁ : ℝ)) * (1 - (k₂ : ℝ) / (R : ℝ)) *
                (if m - k₁ * L = m - k₂ * L then 1 else 0)) *
              (chebFun (m - k₁ * L) (trigGrid N s) * chebFun (m - k₂ * L) (trigGrid N s))) =
          ∑ k₂ ∈ Finset.Icc 1 (R - 1),
            if k₂ = k₁ then (1 / 64 : ℝ) * ((1 / (k₁ : ℝ)) * (1 - (k₁ : ℝ) / (R : ℝ))) else 0 := by
        refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
        rw [gridAvg_const_mul, gridAvg_chebFun_mul N (m - k₁ * L) (m - k₂ * L) hN0 (by omega)]
        by_cases hEq : k₂ = k₁
        · subst hEq; simp only [↓reduceIte]; ring
        · have hne : m - k₁ * L ≠ m - k₂ * L := fun h => hEq ((hsub_inj k₁ hk₁ k₂ hk₂).mp h).symm
          simp [hEq, hne]
      rw [hinner]
      simp [hk₁]
    have hT2 :
        gridAvg N (fun s => ∑ d : Fin D, inner ℝ (e d) (fLow L s) * inner ℝ (e d) (psiLow L s)) =
          (1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
            (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) * pCoeff (m - k * L) := by
      rw [gridAvg_finset_sum]
      have hper_d : ∀ d : Fin D,
          gridAvg N (fun s => inner ℝ (e d) (fLow L s) * inner ℝ (e d) (psiLow L s)) =
            ∑ k ∈ Finset.Icc 1 (R - 1),
              (1 / 64 : ℝ) * (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) *
                (inner ℝ (e d) (basisVec m (m - k * L))) ^ 2 := by
        intro d
        have hexp : ∀ s : Fin (2 * N),
            inner ℝ (e d) (fLow L s) * inner ℝ (e d) (psiLow L s) =
              ∑ k₁ ∈ Finset.Icc 1 (R - 1), ∑ k₂ ∈ Finset.Icc 1 (R - 1),
                ((1 / 64 : ℝ) * (1 / (k₁ : ℝ)) * (1 - (k₂ : ℝ) / (R : ℝ)) *
                  inner ℝ (e d) (basisVec m (m - k₁ * L)) *
                  inner ℝ (e d) (basisVec m (m - k₂ * L))) *
                (chebFun (m - k₁ * L) (trigGrid N s) * chebFun (m - k₂ * L) (trigGrid N s)) := by
          intro s
          dsimp [fLow, psiLow]
          rw [inner_sum, inner_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [real_inner_smul_right, real_inner_smul_right]
          ring
        simp_rw [hexp]
        rw [gridAvg_finset_sum]
        refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
        rw [gridAvg_finset_sum]
        have hinner :
            ∑ k₂ ∈ Finset.Icc 1 (R - 1),
              gridAvg N (fun s =>
                ((1 / 64 : ℝ) * (1 / (k₁ : ℝ)) * (1 - (k₂ : ℝ) / (R : ℝ)) *
                  inner ℝ (e d) (basisVec m (m - k₁ * L)) *
                  inner ℝ (e d) (basisVec m (m - k₂ * L))) *
                (chebFun (m - k₁ * L) (trigGrid N s) * chebFun (m - k₂ * L) (trigGrid N s))) =
            ∑ k₂ ∈ Finset.Icc 1 (R - 1),
              if k₂ = k₁ then
                (1 / 64 : ℝ) * (1 / (k₁ : ℝ)) * (1 - (k₁ : ℝ) / (R : ℝ)) *
                  (inner ℝ (e d) (basisVec m (m - k₁ * L))) ^ 2
              else 0 := by
          refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
          rw [gridAvg_const_mul, gridAvg_chebFun_mul N (m - k₁ * L) (m - k₂ * L) hN0 (by omega)]
          by_cases hEq : k₂ = k₁
          · subst hEq; simp only [↓reduceIte]; ring
          · have hne : m - k₁ * L ≠ m - k₂ * L := fun h => hEq ((hsub_inj k₁ hk₁ k₂ hk₂).mp h).symm
            simp [hEq, hne]
        rw [hinner]
        simp [hk₁]
      rw [Finset.sum_congr rfl fun d _ => hper_d d, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [pCoeff]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    have hT3 : gridAvg N (fun s => inner ℝ (pinv (zHigh L s)) (psiLow L s)) = 0 := by
      have hpinv_zh : ∀ s : Fin (2 * N),
          pinv (zHigh L s) = ∑ k₁ ∈ Finset.Icc 1 (R - 1),
            ((1 / 32 : ℝ) * (1 / (k₁ : ℝ)) * chebFun (m + k₁ * L) (trigGrid N s)) •
              pinv (fun i => chebFun (m + k₁ * L) (θ i)) := fun s =>
        pinv_finset_sum_linear pinv hpinv_add hpinv_smul (Finset.Icc 1 (R - 1))
          (fun k₁ => (1 / 32 : ℝ) * (1 / (k₁ : ℝ)) * chebFun (m + k₁ * L) (trigGrid N s))
          (fun k₁ i => chebFun (m + k₁ * L) (θ i))
      have hexp : ∀ s : Fin (2 * N),
          inner ℝ (pinv (zHigh L s)) (psiLow L s) =
            ∑ k₁ ∈ Finset.Icc 1 (R - 1), ∑ k₂ ∈ Finset.Icc 1 (R - 1),
              ((1 / 64 : ℝ) * (1 / (k₁ : ℝ)) * (1 - (k₂ : ℝ) / (R : ℝ)) *
                inner ℝ (pinv (fun i => chebFun (m + k₁ * L) (θ i))) (basisVec m (m - k₂ * L))) *
              (chebFun (m + k₁ * L) (trigGrid N s) * chebFun (m - k₂ * L) (trigGrid N s)) := by
        intro s
        rw [hpinv_zh s]
        dsimp [psiLow]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
      simp_rw [hexp]
      rw [gridAvg_finset_sum]
      refine Finset.sum_eq_zero fun k₁ hk₁ => ?_
      rw [gridAvg_finset_sum]
      refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
      simp only [Finset.mem_Icc] at hk₁ hk₂
      have hk₁L : k₁ * L ≤ R * M := Nat.mul_le_mul (by omega) hL.2
      have hk₁_pos : 1 ≤ k₁ * L := Nat.mul_pos (by omega) (by omega)
      rw [gridAvg_const_mul, gridAvg_chebFun_mul N (m + k₁ * L) (m - k₂ * L) hN0 (by omega)]
      have hne : m + k₁ * L ≠ m - k₂ * L := by omega
      simp [hne]
    have hT4 :
        |gridAvg N (fun s => inner ℝ (pinv (fun i => (E *ᵥ aVec L s) i - zFull L s i))
            (psiLow L s))| ≤ 1 := by
      have hpsi_norm : ∀ s : Fin (2 * N),
          ∑ r : Fin (m + 1), ((psiLow L s) r) ^ 2 ≤ (R : ℝ) := by
        intro s
        have h1 : ∑ r : Fin (m + 1), ((psiLow L s) r) ^ 2 = inner ℝ (psiLow L s) (psiLow L s) := by
          rw [euclidean_inner_eq_sum]; refine Finset.sum_congr rfl fun r _ => sq _
        rw [h1]
        dsimp [psiLow]
        rw [sum_inner]
        have hdiag :
            ∑ k₁ ∈ Finset.Icc 1 (R - 1),
              inner ℝ (((1 / 2 : ℝ) * (1 - (k₁ : ℝ) / (R : ℝ)) *
                chebFun (m - k₁ * L) (trigGrid N s)) • basisVec m (m - k₁ * L))
              (∑ k₂ ∈ Finset.Icc 1 (R - 1),
                ((1 / 2 : ℝ) * (1 - (k₂ : ℝ) / (R : ℝ)) *
                  chebFun (m - k₂ * L) (trigGrid N s)) • basisVec m (m - k₂ * L)) =
            ∑ k₁ ∈ Finset.Icc 1 (R - 1),
              ((1 / 2 : ℝ) * (1 - (k₁ : ℝ) / (R : ℝ)) *
                chebFun (m - k₁ * L) (trigGrid N s)) ^ 2 := by
          refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
          rw [inner_sum]
          have hinner :
              ∑ k₂ ∈ Finset.Icc 1 (R - 1),
                inner ℝ (((1 / 2 : ℝ) * (1 - (k₁ : ℝ) / (R : ℝ)) *
                  chebFun (m - k₁ * L) (trigGrid N s)) • basisVec m (m - k₁ * L))
                (((1 / 2 : ℝ) * (1 - (k₂ : ℝ) / (R : ℝ)) *
                  chebFun (m - k₂ * L) (trigGrid N s)) • basisVec m (m - k₂ * L)) =
              ∑ k₂ ∈ Finset.Icc 1 (R - 1),
                if k₂ = k₁ then
                  ((1 / 2 : ℝ) * (1 - (k₁ : ℝ) / (R : ℝ)) *
                    chebFun (m - k₁ * L) (trigGrid N s)) ^ 2
                else 0 := by
            refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
            rw [real_inner_smul_left, real_inner_smul_right,
                inner_basisVec_basisVec m (m - k₁ * L) (m - k₂ * L) (by omega) (by omega)]
            by_cases hEq : k₂ = k₁
            · subst hEq; simp only [↓reduceIte]; ring
            · have hne : m - k₁ * L ≠ m - k₂ * L := fun h => hEq ((hsub_inj k₁ hk₁ k₂ hk₂).mp h).symm
              simp [hEq, hne]
          rw [hinner]
          simp [hk₁]
        rw [hdiag]
        calc
          ∑ k ∈ Finset.Icc 1 (R - 1),
              ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ)) * chebFun (m - k * L) (trigGrid N s)) ^ 2
              ≤ ∑ _k ∈ Finset.Icc 1 (R - 1), (1 : ℝ) := by
                refine Finset.sum_le_sum fun k hk => ?_
                simp only [Finset.mem_Icc] at hk
                have hfac : (1 - (k : ℝ) / (R : ℝ)) ^ 2 ≤ 1 := by
                  have h0 : 0 ≤ (k : ℝ) / (R : ℝ) := by positivity
                  have h1 : (k : ℝ) / (R : ℝ) ≤ 1 := by
                    rw [div_le_one hR_pos]; exact_mod_cast (by omega : k ≤ R)
                  nlinarith
                have hcheb := chebFun_sq_le_two (m - k * L) (trigGrid N s)
                have hrew : ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ)) *
                    chebFun (m - k * L) (trigGrid N s)) ^ 2 =
                    (1 / 4 : ℝ) * (1 - (k : ℝ) / (R : ℝ)) ^ 2 *
                      (chebFun (m - k * L) (trigGrid N s)) ^ 2 := by ring
                rw [hrew]
                nlinarith [sq_nonneg (1 - (k : ℝ) / (R : ℝ)),
                           sq_nonneg (chebFun (m - k * L) (trigGrid N s))]
          _ = ((R - 1 : ℕ) : ℝ) := by
                simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
          _ ≤ (R : ℝ) := by exact_mod_cast (by omega : R - 1 ≤ R)
      have hpt : ∀ s : Fin (2 * N),
          |inner ℝ (pinv (fun i => (E *ᵥ aVec L s) i - zFull L s i)) (psiLow L s)| ≤ 1 := by
        intro s
        set errv : Fin n → ℝ := fun i => (E *ᵥ aVec L s) i - zFull L s i
        have hsq : (inner ℝ (pinv errv) (psiLow L s)) ^ 2 ≤ 1 := by
          rw [euclidean_inner_eq_sum]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m + 1)))
            (fun r => (pinv errv) r) (fun r => (psiLow L s) r)
          have h1 : ∑ r : Fin (m + 1), ((pinv errv) r) ^ 2 ≤ (1 / τ) * B_err :=
            le_trans (hpinv_norm errv) (mul_le_mul_of_nonneg_left (ha_err s) (by positivity))
          calc
            (∑ r : Fin (m + 1), (pinv errv) r * (psiLow L s) r) ^ 2
                ≤ (∑ r : Fin (m + 1), ((pinv errv) r) ^ 2) *
                  (∑ r : Fin (m + 1), ((psiLow L s) r) ^ 2) := hcs
            _ ≤ ((1 / τ) * B_err) * (R : ℝ) :=
                mul_le_mul h1 (hpsi_norm s)
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  (le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) h1)
            _ ≤ 1 := hBerr_bound
        have hsq' : |inner ℝ (pinv errv) (psiLow L s)| ^ 2 ≤ 1 := by rwa [sq_abs]
        nlinarith [abs_nonneg (inner ℝ (pinv errv) (psiLow L s))]
      exact le_trans (abs_gridAvg_le N _) (gridAvg_le_of_bound N hN0 hpt)
    have hT5_sq : (T5 L) ^ 2 ≤ C ^ 2 * ∑ k ∈ Finset.Icc 1 (R - 1), pCoeff (m - k * L) := by
      have hpt_sq : ∀ s : Fin (2 * N),
          (∑ d : Fin D, inner ℝ (e d) (WithLp.toLp 2 (aVec L s)) *
              inner ℝ (e d) (psiLow L s)) ^ 2 ≤
            C ^ 2 * ∑ d : Fin D, (inner ℝ (e d) (psiLow L s)) ^ 2 := by
        intro s
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D))
          (fun d => inner ℝ (e d) (WithLp.toLp 2 (aVec L s)))
          (fun d => inner ℝ (e d) (psiLow L s))
        have hbess : ∑ d : Fin D, (inner ℝ (e d) (WithLp.toLp 2 (aVec L s))) ^ 2 ≤ C ^ 2 :=
          le_trans (bessel_euclidean e he_orth (WithLp.toLp 2 (aVec L s))) (ha_l2 s)
        exact le_trans hcs
          (mul_le_mul_of_nonneg_right hbess (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have havg_psi_perp :
          gridAvg N (fun s => ∑ d : Fin D, (inner ℝ (e d) (psiLow L s)) ^ 2) ≤
            ∑ k ∈ Finset.Icc 1 (R - 1), pCoeff (m - k * L) := by
        rw [gridAvg_finset_sum]
        have hper_d : ∀ d : Fin D,
            gridAvg N (fun s => (inner ℝ (e d) (psiLow L s)) ^ 2) =
              ∑ k ∈ Finset.Icc 1 (R - 1),
                ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ))) ^ 2 *
                  (inner ℝ (e d) (basisVec m (m - k * L))) ^ 2 := by
          intro d
          have hexp : ∀ s : Fin (2 * N),
              (inner ℝ (e d) (psiLow L s)) ^ 2 =
                ∑ k₁ ∈ Finset.Icc 1 (R - 1), ∑ k₂ ∈ Finset.Icc 1 (R - 1),
                  (((1 / 2 : ℝ) * (1 - (k₁ : ℝ) / (R : ℝ))) *
                    ((1 / 2 : ℝ) * (1 - (k₂ : ℝ) / (R : ℝ))) *
                    inner ℝ (e d) (basisVec m (m - k₁ * L)) *
                    inner ℝ (e d) (basisVec m (m - k₂ * L))) *
                  (chebFun (m - k₁ * L) (trigGrid N s) * chebFun (m - k₂ * L) (trigGrid N s)) := by
            intro s
            dsimp [psiLow]
            rw [inner_sum, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k₂ _ => ?_
            rw [real_inner_smul_right, real_inner_smul_right]
            ring
          simp_rw [hexp]
          rw [gridAvg_finset_sum]
          refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
          rw [gridAvg_finset_sum]
          have hinner :
              ∑ k₂ ∈ Finset.Icc 1 (R - 1),
                gridAvg N (fun s =>
                  (((1 / 2 : ℝ) * (1 - (k₁ : ℝ) / (R : ℝ))) *
                    ((1 / 2 : ℝ) * (1 - (k₂ : ℝ) / (R : ℝ))) *
                    inner ℝ (e d) (basisVec m (m - k₁ * L)) *
                    inner ℝ (e d) (basisVec m (m - k₂ * L))) *
                  (chebFun (m - k₁ * L) (trigGrid N s) * chebFun (m - k₂ * L) (trigGrid N s))) =
              ∑ k₂ ∈ Finset.Icc 1 (R - 1),
                if k₂ = k₁ then
                  ((1 / 2 : ℝ) * (1 - (k₁ : ℝ) / (R : ℝ))) ^ 2 *
                    (inner ℝ (e d) (basisVec m (m - k₁ * L))) ^ 2
                else 0 := by
            refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
            rw [gridAvg_const_mul, gridAvg_chebFun_mul N (m - k₁ * L) (m - k₂ * L) hN0 (by omega)]
            by_cases hEq : k₂ = k₁
            · subst hEq; simp only [↓reduceIte]; ring
            · have hne : m - k₁ * L ≠ m - k₂ * L := fun h => hEq ((hsub_inj k₁ hk₁ k₂ hk₂).mp h).symm
              simp [hEq, hne]
          rw [hinner]
          simp [hk₁]
        rw [Finset.sum_congr rfl fun d _ => hper_d d, Finset.sum_comm]
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        rw [← Finset.mul_sum]
        have hfac : ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ))) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ (k : ℝ) / (R : ℝ) := by positivity
          have h1 : (k : ℝ) / (R : ℝ) ≤ 1 := by
            rw [div_le_one hR_pos]; exact_mod_cast (by omega : k ≤ R)
          nlinarith
        calc
          ((1 / 2 : ℝ) * (1 - (k : ℝ) / (R : ℝ))) ^ 2 * pCoeff (m - k * L)
              ≤ 1 * pCoeff (m - k * L) :=
            mul_le_mul_of_nonneg_right hfac (hpCoeff_nonneg _)
          _ = pCoeff (m - k * L) := one_mul _
      calc
        (T5 L) ^ 2 ≤ gridAvg N (fun s => (∑ d : Fin D,
              inner ℝ (e d) (WithLp.toLp 2 (aVec L s)) * inner ℝ (e d) (psiLow L s)) ^ 2) :=
            sq_gridAvg_le_gridAvg_sq N hN0 _
        _ ≤ gridAvg N (fun s => C ^ 2 * ∑ d : Fin D, (inner ℝ (e d) (psiLow L s)) ^ 2) :=
            gridAvg_mono N hpt_sq
        _ = C ^ 2 * gridAvg N (fun s => ∑ d : Fin D, (inner ℝ (e d) (psiLow L s)) ^ 2) :=
            gridAvg_const_mul N _ _
        _ ≤ C ^ 2 * ∑ k ∈ Finset.Icc 1 (R - 1), pCoeff (m - k * L) :=
            mul_le_mul_of_nonneg_left havg_psi_perp (sq_nonneg C)
    refine ⟨?_, hT5_sq⟩
    have hLHS_le : gridAvg N (fun s => inner ℝ (WithLp.toLp 2 (aVec L s)) (psiLow L s)) ≤ 2 * C :=
      gridAvg_le_of_bound N hN0 hinner_a_psi_le
    have hLHS_eq :
        gridAvg N (fun s => inner ℝ (WithLp.toLp 2 (aVec L s)) (psiLow L s)) =
          (1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
              (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) * (1 - pCoeff (m - k * L)) +
          gridAvg N (fun s => inner ℝ (pinv (fun i => (E *ᵥ aVec L s) i - zFull L s i))
              (psiLow L s)) + T5 L := by
      have hsum_step :
          gridAvg N (fun s => inner ℝ (WithLp.toLp 2 (aVec L s)) (psiLow L s)) =
            gridAvg N (fun s => inner ℝ (fLow L s) (psiLow L s)) -
            gridAvg N (fun s => ∑ d : Fin D, inner ℝ (e d) (fLow L s) * inner ℝ (e d) (psiLow L s)) -
            gridAvg N (fun s => inner ℝ (pinv (zHigh L s)) (psiLow L s)) +
            gridAvg N (fun s => inner ℝ (pinv (fun i => (E *ᵥ aVec L s) i - zFull L s i))
                (psiLow L s)) + T5 L := by
        simp_rw [ha_decomp]
        rw [gridAvg_add, gridAvg_add, gridAvg_sub, gridAvg_sub]
      rw [hsum_step, hT1, hT2, hT3, sub_zero]
      have hdiff :
          (1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) -
          (1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
              (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) * pCoeff (m - k * L) =
          (1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
              (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) * (1 - pCoeff (m - k * L)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hT4_lo : -1 ≤ gridAvg N (fun s =>
        inner ℝ (pinv (fun i => (E *ᵥ aVec L s) i - zFull L s i)) (psiLow L s)) :=
      (abs_le.mp hT4).1
    linarith
  have hp_inj : ∀ k ∈ Finset.Icc 1 (R - 1),
      ∑ L ∈ Finset.Icc 1 M, pCoeff (m - k * L) ≤ (D : ℝ) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have himg : (Finset.Icc 1 M).image (fun L => m - k * L) ⊆ Finset.range (m + 1) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨L, _, rfl⟩
      exact Finset.mem_range.mpr (by omega)
    calc
      ∑ L ∈ Finset.Icc 1 M, pCoeff (m - k * L)
          = ∑ r ∈ (Finset.Icc 1 M).image (fun L => m - k * L), pCoeff r := by
            symm
            refine Finset.sum_image fun L₁ hL₁ L₂ hL₂ hEq => ?_
            simp only [Finset.mem_coe, Finset.mem_Icc] at hL₁ hL₂
            have h1 : k * L₁ < m := lt_of_le_of_lt (Nat.mul_le_mul hk.2 hL₁.2) hRM_lt_m
            have h2 : k * L₂ < m := lt_of_le_of_lt (Nat.mul_le_mul hk.2 hL₂.2) hRM_lt_m
            have hmul : k * L₁ = k * L₂ := by omega
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hmul
      _ ≤ ∑ r ∈ Finset.range (m + 1), pCoeff r :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun r _ _ => hpCoeff_nonneg r
      _ = (D : ℝ) := hpCoeff_sum
  have hT5_avg : -1 ≤ (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, T5 L := by
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.Icc 1 M) T5
    have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [hcard] at hcs
    have hsum_sq : ∑ L ∈ Finset.Icc 1 M, (T5 L) ^ 2 ≤ (M : ℝ) := by
      calc
        ∑ L ∈ Finset.Icc 1 M, (T5 L) ^ 2
            ≤ ∑ L ∈ Finset.Icc 1 M, C ^ 2 * ∑ k ∈ Finset.Icc 1 (R - 1), pCoeff (m - k * L) :=
            Finset.sum_le_sum fun L hL => (hper_L L hL).2
        _ = C ^ 2 * ∑ k ∈ Finset.Icc 1 (R - 1), ∑ L ∈ Finset.Icc 1 M, pCoeff (m - k * L) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ C ^ 2 * ∑ _k ∈ Finset.Icc 1 (R - 1), (D : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hp_inj) (sq_nonneg C)
        _ = C ^ 2 * ((R - 1 : ℕ) : ℝ) * (D : ℝ) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            ring
        _ ≤ C ^ 2 * (R : ℝ) * (D : ℝ) := by
            have hle : ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : R - 1 ≤ R)
            have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
            have hC0 : 0 ≤ C ^ 2 := sq_nonneg C
            gcongr
        _ ≤ (M : ℝ) := hD_M_C
    have hsq : ((1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, T5 L) ^ 2 ≤ 1 := by
      calc
        ((1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, T5 L) ^ 2
            = (1 / (M : ℝ) ^ 2) * (∑ L ∈ Finset.Icc 1 M, T5 L) ^ 2 := by ring
        _ ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) * ∑ L ∈ Finset.Icc 1 M, (T5 L) ^ 2) := by gcongr
        _ ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) * (M : ℝ)) := by gcongr
        _ = 1 := by field_simp [ne_of_gt hM_pos]
    nlinarith
  have havg_ineq :
      (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M,
        ((1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
          (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) * (1 - pCoeff (m - k * L)) - 1 + T5 L) ≤
      2 * C := by
    calc
      (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M,
          ((1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
            (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) * (1 - pCoeff (m - k * L)) - 1 + T5 L)
          ≤ (1 / (M : ℝ)) * ∑ _L ∈ Finset.Icc 1 M, (2 * C) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L hL => (hper_L L hL).1) (by positivity)
      _ = 2 * C := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp [ne_of_gt hM_pos]
  have hmain_ge :
      (1 / 128 : ℝ) * Real.log (R : ℝ) - 1 / 64 ≤
        (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M,
          ((1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
            (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) * (1 - pCoeff (m - k * L))) := by
    have hswap :
        (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M,
            ((1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
              (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) * (1 - pCoeff (m - k * L))) =
          (1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
            ((1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ))) *
              (1 - (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, pCoeff (m - k * L)) := by
      rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (1 / (M : ℝ)) (1 / 64 : ℝ),
          mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      field_simp [ne_of_gt hM_pos]
    rw [hswap]
    have hterm_ge :
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) ≤
          ∑ k ∈ Finset.Icc 1 (R - 1),
            ((1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ))) *
              (1 - (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, pCoeff (m - k * L)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfac_nonneg : 0 ≤ (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) := by
        have h1 : (k : ℝ) / (R : ℝ) ≤ 1 := by
          rw [div_le_one hR_pos]; exact_mod_cast (by omega : k ≤ R)
        have h2 : 0 ≤ 1 - (k : ℝ) / (R : ℝ) := by linarith
        positivity
      have hp_half : (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, pCoeff (m - k * L) ≤ 1 / 2 := by
        calc
          (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, pCoeff (m - k * L)
              ≤ (1 / (M : ℝ)) * (D : ℝ) := mul_le_mul_of_nonneg_left (hp_inj k (Finset.mem_Icc.mpr hk)) (by positivity)
          _ ≤ (1 / (M : ℝ)) * ((1 / 2 : ℝ) * (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hD_M_half (by positivity)
          _ = 1 / 2 := by field_simp [ne_of_gt hM_pos]
      have hmul := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤
          1 - (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, pCoeff (m - k * L) by linarith) hfac_nonneg
      linarith
    have hharm : Real.log (R : ℝ) - 1 ≤
        ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) := by
      have hsplit :
          ∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) =
            (∑ k ∈ Finset.Icc 1 (R - 1), (1 / (k : ℝ))) - ((R - 1 : ℕ) : ℝ) / (R : ℝ) := by
        have h1 : ∀ k ∈ Finset.Icc 1 (R - 1),
            (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) = 1 / (k : ℝ) - 1 / (R : ℝ) := by
          intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hk0, ne_of_gt hR_pos]
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div]
      rw [hsplit]
      have hlog := log_le_sum_inv R (by omega)
      have hrat : ((R - 1 : ℕ) : ℝ) / (R : ℝ) ≤ 1 := by
        rw [div_le_one hR_pos]; exact_mod_cast (by omega : R - 1 ≤ R)
      linarith
    have hmul64 := mul_le_mul_of_nonneg_left hterm_ge (by norm_num : (0 : ℝ) ≤ 1 / 64)
    linarith
  have havg_split :
      (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M,
          ((1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
            (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) * (1 - pCoeff (m - k * L)) - 1 + T5 L) =
        (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M,
          ((1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (R - 1),
            (1 / (k : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) * (1 - pCoeff (m - k * L))) - 1 +
        (1 / (M : ℝ)) * ∑ L ∈ Finset.Icc 1 M, T5 L := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one, mul_add, mul_sub,
        one_div_mul_cancel (ne_of_gt hM_pos)]
  rw [havg_split] at havg_ineq
  linarith

/--
Let $C>0$. There exists $\epsilon>0$ such that if $n$ is sufficiently large the following holds.

For any $x_1,\ldots,x_n\in [-1,1]$ there exist $y_1,\ldots,y_n\in [-1,1]$ such that, if $P$ is a
polynomial of degree $m<(1+\epsilon)n$ with $P(x_i)=y_i$ for at least $(1-\epsilon)n$ many
$1\leq i\leq n$, then $$\max_{x\in [-1,1]}\lvert P(x)\rvert >C.$$
-/
theorem erdos_1133 :
    ∀ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ x : Fin n → Icc (-1 : ℝ) 1,
        ∃ y : Fin n → Icc (-1 : ℝ) 1,
          ∀ P : Polynomial ℝ,
            (P.natDegree : ℝ) < (1 + ε) * (n : ℝ) →
            ((Finset.univ.filter (fun i ↦ P.eval (x i : ℝ) = (y i : ℝ))).card : ℝ) ≥
              (1 - ε) * (n : ℝ) →
            ∃ z ∈ Icc (-1 : ℝ) 1, |P.eval z| > C := by
  intro C hC
  set R : ℕ := ⌈Real.exp (256 * C + 512)⌉₊ + 4
  have hR4 : 4 ≤ R := by dsimp [R]; omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_log : 256 * C + 512 ≤ Real.log (R : ℝ) := by
    have hexp : Real.exp (256 * C + 512) ≤ (R : ℝ) := by
      have h1 : Real.exp (256 * C + 512) ≤ (⌈Real.exp (256 * C + 512)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp (256 * C + 512)⌉₊ : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast (by omega : ⌈Real.exp (256 * C + 512)⌉₊ ≤ R)
      exact le_trans h1 h2
    calc
      256 * C + 512 = Real.log (Real.exp (256 * C + 512)) := (Real.log_exp _).symm
      _ ≤ Real.log (R : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
  set δ : ℝ := 1 / (16 * (C ^ 2 + 1) ^ 2 * (R : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  set ε₁ : ℝ := 1 / (16 * (2 + 2 * (C + 1) ^ 2) * (C ^ 2 + 1) * (R : ℝ) ^ 2)
  set ε₂ : ℝ := δ / ((C + 1) ^ 2 * (R : ℝ) + 1)
  set ε : ℝ := min ε₁ ε₂
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; positivity
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  refine ⟨ε, hε_pos, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max (4 * R) (⌈1 / ε⌉₊ + 1), fun n hn => ?_⟩
  have hn_4R : 4 * R ≤ n := le_trans (le_max_left _ _) hn
  have hn_eps_nat : ⌈1 / ε⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h1_le_eps_n : 1 ≤ ε * (n : ℝ) := by
    have hceil : 1 / ε ≤ (n : ℝ) := by
      have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈1 / ε⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ n)
      exact le_trans h1 h2
    rwa [div_le_iff₀ hε_pos, mul_comm] at hceil
  intro x
  by_contra hno_raw
  push Not at hno_raw
  set m : ℕ := ⌊(1 + ε) * (n : ℝ)⌋₊
  have hn_le_m : n ≤ m := by
    dsimp [m]
    exact Nat.le_floor (by nlinarith)
  have hm_le : (m : ℝ) ≤ (1 + ε) * (n : ℝ) := Nat.floor_le (by positivity)
  set θ : Fin n → ℝ := fun i => Real.arccos (x i : ℝ)
  let E : Matrix (Fin n) (Fin (m + 1)) ℝ := fun i r => chebFun r (θ i)
  set B_err : ℝ := (C + 1) ^ 2 * ε * (n : ℝ)
  set τ : ℝ := δ * (n : ℝ)
  have hτ_pos : 0 < τ := mul_pos hδ_pos hn_rpos
  -- For every Rademacher vector y, extract approximating Chebyshev coefficients a_y
  have hrad_ex : ∀ y : Fin n → Bool, ∃ a : Fin (m + 1) → ℝ,
      (∀ xpt ∈ Icc (-1 : ℝ) 1, |(chebPoly m a).eval xpt| ≤ C) ∧
      (∑ i : Fin n, ((E *ᵥ a) i - rademacherVec y i) ^ 2 ≤ B_err) := by
    intro y
    let yIcc : Fin n → Icc (-1 : ℝ) 1 := fun i => ⟨rademacherVec y i, rademacherVec_mem_Icc y i⟩
    obtain ⟨P, hPdeg, hPmatch, hPbound⟩ := hno_raw yIcc
    have hPdeg_m : P.natDegree ≤ m := by
      have hlt : (P.natDegree : ℝ) < (m : ℝ) + 1 :=
        lt_of_lt_of_le hPdeg (le_of_lt (Nat.lt_floor_add_one _))
      have hnat : P.natDegree < m + 1 := by exact_mod_cast hlt
      omega
    obtain ⟨a, rfl⟩ := exists_cheb_coeffs m P hPdeg_m
    refine ⟨a, hPbound, ?_⟩
    set Sgood : Finset (Fin n) := Finset.univ.filter (fun i => (chebPoly m a).eval (x i : ℝ) = rademacherVec y i)
    set Sbad : Finset (Fin n) := Finset.univ.filter (fun i => (chebPoly m a).eval (x i : ℝ) ≠ rademacherVec y i)
    have hEa_eq : ∀ i : Fin n, (E *ᵥ a) i = (chebPoly m a).eval (x i : ℝ) := by
      intro i
      have hcos : Real.cos (θ i) = (x i : ℝ) := Real.cos_arccos (x i).2.1 (x i).2.2
      rw [← hcos, eval_chebPoly_cos]
      simp only [Matrix.mulVec, dotProduct, E]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hbad_card : (Sbad.card : ℝ) ≤ ε * (n : ℝ) := by
      have hdisj : Disjoint Sgood Sbad := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Sgood, Sbad, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2 h1
      have hunion : Sgood ∪ Sbad = Finset.univ := by
        ext i
        simp only [Sgood, Sbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      have hsum_card : Sgood.card + Sbad.card = n := by
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at this
        exact this.symm
      have hsum_r : (Sgood.card : ℝ) + (Sbad.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
      have hgood : (1 - ε) * (n : ℝ) ≤ (Sgood.card : ℝ) := hPmatch
      linarith
    have hsub :
        ∑ i : Fin n, ((E *ᵥ a) i - rademacherVec y i) ^ 2 =
          ∑ i ∈ Sbad, ((E *ᵥ a) i - rademacherVec y i) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ Sbad) fun i _ hi => ?_
      dsimp [Sbad] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      rw [hEa_eq i, hi, sub_self, sq, mul_zero]
    rw [hsub]
    calc
      ∑ i ∈ Sbad, ((E *ᵥ a) i - rademacherVec y i) ^ 2
          ≤ ∑ _i ∈ Sbad, (C + 1) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : |(E *ᵥ a) i - rademacherVec y i| ≤ C + 1 := by
              rw [hEa_eq i]
              calc
                |(chebPoly m a).eval (x i : ℝ) - rademacherVec y i|
                    ≤ |(chebPoly m a).eval (x i : ℝ)| + |rademacherVec y i| := abs_sub _ _
                _ ≤ C + 1 := by
                    have hr : |rademacherVec y i| ≤ 1 := abs_le.mpr (rademacherVec_mem_Icc y i)
                    exact add_le_add (hPbound (x i : ℝ) (x i).2) hr
            have hsq : |(E *ᵥ a) i - rademacherVec y i| ^ 2 ≤ (C + 1) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
            rwa [sq_abs] at hsq
      _ = (Sbad.card : ℝ) * (C + 1) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (ε * (n : ℝ)) * (C + 1) ^ 2 := mul_le_mul_of_nonneg_right hbad_card (sq_nonneg _)
      _ = B_err := by dsimp [B_err]; ring
  choose a_y ha_y_bound ha_y_err using hrad_ex
  have ha_y_l2 : ∀ y : Fin n → Bool, ∑ r : Fin (m + 1), (a_y y r) ^ 2 ≤ C ^ 2 := fun y =>
    sum_sq_le_of_chebPoly_bound (m + 1) m (Nat.lt_succ_self m) (a_y y) (le_of_lt hC) (ha_y_bound y)
  obtain ⟨D, e, pinv, hD_bound, he_orth, hpinv_add, hpinv_sub, hpinv_smul, hpinv_norm, hdecomp⟩ :=
    spectral_decomposition_summary E (le_of_lt hC) hτ_pos (fun y => ⟨a_y y, ha_y_l2 y, ha_y_err y⟩)
  set M : ℕ := n / (2 * R)
  have hM2 : 2 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le_4RM : (n : ℝ) ≤ 4 * (R : ℝ) * (M : ℝ) := by
    have hdiv : n = 2 * R * M + n % (2 * R) := (Nat.div_add_mod n (2 * R)).symm
    have hmod : n % (2 * R) < 2 * R := Nat.mod_lt n (by omega)
    have hnat : n ≤ 4 * R * M := by nlinarith
    exact_mod_cast hnat
  have hRM_lt_m : (R - 1) * M < m := by
    have h1 : 2 * R * M ≤ n := Nat.mul_div_le n (2 * R)
    have h2 : (R - 1) * M < 2 * R * M := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hBerr_bound : (1 / τ) * B_err * (R : ℝ) ≤ 1 := by
    have hε_le2 : ε ≤ ε₂ := min_le_right _ _
    have hnum : (C + 1) ^ 2 * ε * (R : ℝ) ≤ δ := by
      have hden : (0 : ℝ) < (C + 1) ^ 2 * (R : ℝ) + 1 := by positivity
      calc
        (C + 1) ^ 2 * ε * (R : ℝ) ≤ (C + 1) ^ 2 * ε₂ * (R : ℝ) := by gcongr
        _ = δ * (((C + 1) ^ 2 * (R : ℝ)) / ((C + 1) ^ 2 * (R : ℝ) + 1)) := by dsimp [ε₂]; ring
        _ ≤ δ * 1 := by
            gcongr
            rw [div_le_one hden]
            linarith
        _ = δ := mul_one δ
    dsimp [τ, B_err]
    calc
      1 / (δ * (n : ℝ)) * ((C + 1) ^ 2 * ε * (n : ℝ)) * (R : ℝ)
          = ((C + 1) ^ 2 * ε * (R : ℝ)) / δ := by field_simp [ne_of_gt hδ_pos, ne_of_gt hn_rpos]
      _ ≤ δ / δ := div_le_div_of_nonneg_right hnum (le_of_lt hδ_pos)
      _ = 1 := div_self (ne_of_gt hδ_pos)
  have hD_small : (D : ℝ) ≤ (1 / ((C ^ 2 + 1) * (R : ℝ))) * (M : ℝ) := by
    have hε_le1 : ε ≤ ε₁ := min_le_left _ _
    have hpart_eps : (2 + 2 * (C + 1) ^ 2) * ε ≤ 1 / (16 * (C ^ 2 + 1) * (R : ℝ) ^ 2) := by
      calc
        (2 + 2 * (C + 1) ^ 2) * ε ≤ (2 + 2 * (C + 1) ^ 2) * ε₁ := by gcongr
        _ = 1 / (16 * (C ^ 2 + 1) * (R : ℝ) ^ 2) := by
            dsimp [ε₁]
            have h1 : (2 + 2 * (C + 1) ^ 2 : ℝ) ≠ 0 := by positivity
            field_simp [h1]
    have hpart_δ : 2 * C ^ 2 * δ ≤ 1 / (8 * (C ^ 2 + 1) * (R : ℝ) ^ 2) := by
      dsimp [δ]
      have hden1 : (0 : ℝ) < 16 * (C ^ 2 + 1) ^ 2 * (R : ℝ) ^ 2 := by positivity
      have hden2 : (0 : ℝ) < 8 * (C ^ 2 + 1) * (R : ℝ) ^ 2 := by positivity
      rw [mul_one_div, div_le_div_iff₀ hden1 hden2]
      nlinarith [sq_nonneg C, sq_nonneg (R : ℝ)]
    have hD_n : (D : ℝ) ≤ (1 / (4 * (C ^ 2 + 1) * (R : ℝ) ^ 2)) * (n : ℝ) := by
      have h1 : (D : ℝ) ≤ ((2 + 2 * (C + 1) ^ 2) * ε + 2 * C ^ 2 * δ) * (n : ℝ) := by
        dsimp [B_err, τ] at hD_bound
        linarith
      have h2 : (2 + 2 * (C + 1) ^ 2) * ε + 2 * C ^ 2 * δ ≤
          1 / (4 * (C ^ 2 + 1) * (R : ℝ) ^ 2) := by
        have hsum : 1 / (16 * (C ^ 2 + 1) * (R : ℝ) ^ 2) + 1 / (8 * (C ^ 2 + 1) * (R : ℝ) ^ 2) =
            3 / (16 * (C ^ 2 + 1) * (R : ℝ) ^ 2) := by
          have hne : (C ^ 2 + 1) * (R : ℝ) ^ 2 ≠ 0 := by positivity
          field_simp [hne]; ring
        have h34 : 3 / (16 * (C ^ 2 + 1) * (R : ℝ) ^ 2) ≤ 1 / (4 * (C ^ 2 + 1) * (R : ℝ) ^ 2) := by
          have hpos : (0 : ℝ) < (C ^ 2 + 1) * (R : ℝ) ^ 2 := by positivity
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hn_rpos))
    calc
      (D : ℝ) ≤ (1 / (4 * (C ^ 2 + 1) * (R : ℝ) ^ 2)) * (n : ℝ) := hD_n
      _ ≤ (1 / (4 * (C ^ 2 + 1) * (R : ℝ) ^ 2)) * (4 * (R : ℝ) * (M : ℝ)) := by gcongr
      _ = (1 / ((C ^ 2 + 1) * (R : ℝ))) * (M : ℝ) := by
          have hRne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
          have hCne : C ^ 2 + 1 ≠ 0 := by positivity
          field_simp [hRne, hCne]
  have hD_M_half : (D : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) := by
    have hcoeff : 1 / ((C ^ 2 + 1) * (R : ℝ)) ≤ 1 / 2 := by
      have hden : (0 : ℝ) < (C ^ 2 + 1) * (R : ℝ) := by positivity
      have hge : (2 : ℝ) ≤ (C ^ 2 + 1) * (R : ℝ) := by
        have hR4r : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR4
        nlinarith [sq_nonneg C]
      exact one_div_le_one_div_of_le (by norm_num) hge
    exact le_trans hD_small (mul_le_mul_of_nonneg_right hcoeff (le_of_lt hM_pos))
  have hD_M_C : C ^ 2 * (R : ℝ) * (D : ℝ) ≤ (M : ℝ) := by
    calc
      C ^ 2 * (R : ℝ) * (D : ℝ)
          ≤ C ^ 2 * (R : ℝ) * ((1 / ((C ^ 2 + 1) * (R : ℝ))) * (M : ℝ)) := by gcongr
      _ = (C ^ 2 / (C ^ 2 + 1)) * (M : ℝ) := by
          have hRne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
          have hCne : C ^ 2 + 1 ≠ 0 := by positivity
          field_simp [hRne, hCne]
      _ ≤ 1 * (M : ℝ) := by
          gcongr
          rw [div_le_one (by positivity : (0 : ℝ) < C ^ 2 + 1)]
          linarith
      _ = (M : ℝ) := one_mul _
  exact erdos_1133_kernel_contradiction hC hR4 hM2 hRM_lt_m hR_log hτ_pos
    hBerr_bound hD_M_half hD_M_C θ E (fun _ _ => rfl) a_y ha_y_bound ha_y_err
    e he_orth pinv hpinv_add hpinv_sub hpinv_smul hpinv_norm hdecomp

end Erdos1133
