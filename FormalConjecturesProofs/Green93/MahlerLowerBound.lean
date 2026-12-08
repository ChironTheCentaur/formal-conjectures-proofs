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

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Quantitative Mahler Measure Lower Bound (`Green93` Piece G1)

Proves the `m = 1, s = 1` Cantor–Straus (`2d × 2d` Vandermonde + Hadamard + Bertrand) Mahler
measure lower bound `M(f) > 2 ^ (1 / (18 * d))` for every monic irreducible polynomial `f ∈ ℤ[X]`
of degree `d ≥ 1` with `f(0) ≠ 0` that has no root of unity among its complex roots, together with
the modular order corollary `exists_pow_eq_one_of_mahlerMeasure_lt` used by `ModPEquidistribution`.
-/

@[expose] public section

set_option autoImplicit false

open Complex Matrix Polynomial
open scoped BigOperators Classical Matrix ComplexOrder

namespace Green93

noncomputable section

private lemma aeval_map_int_rat (z : ℂ) (f : ℤ[X]) :
    Polynomial.aeval z (f.map (algebraMap ℤ ℚ)) = Polynomial.aeval z f :=
  Polynomial.aeval_map_algebraMap ℚ z f

/-! ### Part 1: Hadamard's Determinant Inequality for Complex Matrices -/

/-- Hadamard's determinant inequality: `‖M.det‖ ≤ ∏ i, √(∑ j, ‖M i j‖ ^ 2)`. -/
theorem norm_det_le_prod_row_norm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ‖M.det‖ ≤ ∏ i : Fin N, Real.sqrt (∑ j : Fin N, ‖M i j‖ ^ 2) := by
  by_cases hN : N = 0
  · subst hN; simp
  by_cases hzero : ∃ i : Fin N, ∀ j : Fin N, M i j = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    have hdet : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i₀ hi₀
    rw [hdet, norm_zero]
    exact Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
  push Not at hzero
  let r : Fin N → ℝ := fun i => Real.sqrt (∑ j : Fin N, ‖M i j‖ ^ 2)
  have hr_pos : ∀ i : Fin N, 0 < r i := by
    intro i
    obtain ⟨j₀, hj₀⟩ := hzero i
    refine Real.sqrt_pos.mpr (Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩)
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => ((r i)⁻¹ : ℂ) * M i j
  have hMU : M = Matrix.diagonal (fun i => (r i : ℂ)) * U := by
    ext i j
    simp only [U, Matrix.diagonal_mul, Matrix.of_apply, ← mul_assoc]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (hr_pos i).ne',
      Complex.ofReal_one, one_mul]
  have hdet_eq : ‖M.det‖ = (∏ i : Fin N, r i) * ‖U.det‖ := by
    rw [hMU, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos i)]
  rw [hdet_eq]
  suffices hU : ‖U.det‖ ≤ 1 by
    calc (∏ i : Fin N, r i) * ‖U.det‖ ≤ (∏ i : Fin N, r i) * 1 :=
          mul_le_mul_of_nonneg_left hU (Finset.prod_nonneg fun i _ => (hr_pos i).le)
      _ = ∏ i : Fin N, r i := mul_one _
  let A : Matrix (Fin N) (Fin N) ℂ := U * Uᴴ
  have hA_psd : A.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Uᴴ
    simpa [A, Matrix.conjTranspose_conjTranspose] using h
  have hA_diag : ∀ i : Fin N, A i i = 1 := by
    intro i
    have hterm : ∀ j : Fin N, U i j * star (U i j) =
        (((r i)⁻¹ ^ 2 * ‖M i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      have hmul : M i j * starRingEnd ℂ (M i j) = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.sq_norm]
      have hUij : U i j = ((r i)⁻¹ : ℂ) * M i j := rfl
      rw [hUij, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
      calc ((r i)⁻¹ : ℂ) * M i j * (((r i)⁻¹ : ℂ) * starRingEnd ℂ (M i j))
          = ((r i)⁻¹ : ℂ) ^ 2 * (M i j * starRingEnd ℂ (M i j)) := by ring
        _ = (((r i)⁻¹ ^ 2 * ‖M i j‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]; push_cast; rfl
    have hsum : A i i = ∑ j : Fin N, (((r i)⁻¹ ^ 2 * ‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.sum_congr rfl fun j _ => hterm j
    rw [hsum, ← Complex.ofReal_sum, ← Finset.mul_sum]
    have hsq : ∑ j : Fin N, ‖M i j‖ ^ 2 = (r i) ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)).symm
    rw [hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hr_pos i).ne'), Complex.ofReal_one]
  have htr : ∑ i : Fin N, hA_psd.isHermitian.eigenvalues i = (N : ℝ) := by
    have ht := hA_psd.isHermitian.trace_eq_sum_eigenvalues
    have htr_val : A.trace = (N : ℂ) := by
      simp [Matrix.trace, Matrix.diag, hA_diag]
    rw [htr_val] at ht
    have hre := congr_arg Complex.re ht
    simpa using hre.symm
  have hdet_prod : ‖U.det‖ ^ 2 = ∏ i : Fin N, hA_psd.isHermitian.eigenvalues i := by
    have hd := hA_psd.isHermitian.det_eq_prod_eigenvalues
    have hdetA : A.det = ((‖U.det‖ ^ 2 : ℝ) : ℂ) := by
      simp only [A, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
        Complex.mul_conj, Complex.sq_norm]
    rw [hdetA] at hd
    have hre := congr_arg Complex.re hd
    simpa [← Complex.ofReal_prod, ← Complex.ofReal_pow] using hre
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin N => (N : ℝ)⁻¹) (fun i : Fin N => hA_psd.isHermitian.eigenvalues i)
    (fun _ _ => inv_nonneg.mpr hN_pos.le)
    (by simp [hN_pos.ne'])
    (fun i _ => hA_psd.eigenvalues_nonneg i)
  rw [← Finset.mul_sum, htr, inv_mul_cancel₀ hN_pos.ne'] at hamgm
  rw [Real.finsetProd_rpow _ _ (fun i _ => hA_psd.eigenvalues_nonneg i), ← hdet_prod] at hamgm
  have hsq_le : ‖U.det‖ ^ 2 ≤ 1 := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg ‖U.det‖) _) hamgm hN_pos.le
    rw [← Real.rpow_mul (sq_nonneg ‖U.det‖), inv_mul_cancel₀ hN_pos.ne', Real.rpow_one,
      Real.one_rpow] at hpow
    exact hpow
  nlinarith [norm_nonneg U.det]

/-! ### Part 2: Elementary Frobenius Congruence & Symmetric Polynomial Integrality -/

/-- For every prime `q` and integer polynomial `f ∈ ℤ[X]`, `f(X^q) - f(X)^q` is divisible by `q`
in `ℤ[X]`. -/
lemma exists_comp_X_pow_sub_pow_eq_C_mul {q : ℕ} (hq : q.Prime) (f : ℤ[X]) :
    ∃ g : ℤ[X], f.comp (X ^ q) - f ^ q = C (q : ℤ) * g := by
  have : Fact q.Prime := ⟨hq⟩
  have hzero : (f.comp (X ^ q) - f ^ q).map (Int.castRingHom (ZMod q)) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    have hfp : ∀ p : (ZMod q)[X], p ^ q = p.comp (X ^ q) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [add_pow_char, Polynomial.add_comp, hp₁, hp₂]
      | monomial k a =>
        rw [monomial_pow, ZMod.pow_card, Polynomial.monomial_comp, ← pow_mul, mul_comm q k,
          C_mul_X_pow_eq_monomial]
    rw [hfp (f.map (Int.castRingHom (ZMod q))), sub_self]
  have hdvd : ∀ k : ℕ, (q : ℤ) ∣ (f.comp (X ^ q) - f ^ q).coeff k := by
    intro k
    have hk : ((f.comp (X ^ q) - f ^ q).coeff k : ZMod q) = 0 := by
      have := congr_arg (fun p => p.coeff k) hzero
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hk
  let h := f.comp (X ^ q) - f ^ q
  refine ⟨∑ k ∈ h.support, monomial k (h.coeff k / (q : ℤ)), ?_⟩
  ext k
  change h.coeff k = (C (q : ℤ) * ∑ k ∈ h.support, monomial k (h.coeff k / (q : ℤ))).coeff k
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  by_cases hk : h.coeff k = 0
  · rw [hk]; simp
  · rw [ite_eq_left_iff.mpr fun h0 => (h0 hk).elim]
    exact (Int.mul_ediv_cancel' (hdvd k)).symm

/-- For any monic `f ∈ ℤ[X]` with complex roots indexed by `α : Fin d → ℂ` and any symmetric
multivariate integer polynomial `P : MvPolynomial (Fin d) ℤ`, `MvPolynomial.aeval α P` is an
integer. -/
lemma exists_int_eq_aeval_of_isSymmetric {d : ℕ} {f : ℤ[X]} (hf : f.Monic)
    {α : Fin d → ℂ} (hα : Multiset.map α Finset.univ.val = (f.map (algebraMap ℤ ℂ)).roots)
    {P : MvPolynomial (Fin d) ℤ} (hP : P.IsSymmetric) :
    ∃ z : ℤ, (z : ℂ) = MvPolynomial.aeval α P := by
  obtain ⟨Q, hQ⟩ := MvPolynomial.esymmAlgHom_fin_surjective (R := ℤ) (le_refl d) ⟨P, hP⟩
  have hPQ : P = MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) ℤ (i + 1)) Q :=
    (congr_arg Subtype.val hQ).symm.trans (MvPolynomial.esymmAlgHom_apply Q)
  have hdeg : (f.map (algebraMap ℤ ℂ)).natDegree = d := by
    have hsplit := IsAlgClosed.splits (f.map (algebraMap ℤ ℂ))
    have hcard := (Polynomial.splits_iff_card_roots.mp hsplit).symm
    rw [← hα, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hmonC : (f.map (algebraMap ℤ ℂ)).Monic := hf.map (algebraMap ℤ ℂ)
  have hesymm : ∀ i : Fin d,
      MvPolynomial.aeval α (MvPolynomial.esymm (Fin d) ℤ (i + 1)) =
        (((-1 : ℤ) ^ ((i : ℕ) + 1) * f.coeff (d - ((i : ℕ) + 1)) : ℤ) : ℂ) := by
    intro i
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hα]
    have hle : d - ((i : ℕ) + 1) ≤ (f.map (algebraMap ℤ ℂ)).natDegree := by omega
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits
      (IsAlgClosed.splits (f.map (algebraMap ℤ ℂ))) hle
    rw [hmonC.leadingCoeff, one_mul, hdeg,
      show d - (d - ((i : ℕ) + 1)) = (i : ℕ) + 1 by omega] at hvieta
    have hcoeff : (f.map (algebraMap ℤ ℂ)).coeff (d - ((i : ℕ) + 1)) =
        (f.coeff (d - ((i : ℕ) + 1)) : ℂ) := by simp
    rw [hcoeff] at hvieta
    have hmul := congr_arg (((-1 : ℂ) ^ ((i : ℕ) + 1)) * ·) hvieta
    have hsign : (-1 : ℂ) ^ ((i : ℕ) + 1) * (-1 : ℂ) ^ ((i : ℕ) + 1) = 1 := by
      rw [← mul_pow]; norm_num
    rw [← mul_assoc, hsign, one_mul] at hmul
    push_cast
    exact hmul.symm
  let c : Fin d → ℤ := fun i => (-1 : ℤ) ^ ((i : ℕ) + 1) * f.coeff (d - ((i : ℕ) + 1))
  refine ⟨MvPolynomial.aeval c Q, ?_⟩
  rw [hPQ]
  have hhom : (MvPolynomial.aeval α).comp
      (MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) ℤ (i + 1))) =
      (Algebra.ofId ℤ ℂ).comp (MvPolynomial.aeval c) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, eq_intCast]
    exact hesymm i
  exact (AlgHom.congr_fun hhom Q).symm

/-- Any alternating product `∏_{i < j} (p j - p i)` transforms by `Equiv.Perm.sign σ`. -/
lemma rename_prod_sub_eq_sign_mul {d : ℕ} (p : Fin d → MvPolynomial (Fin d) ℤ)
    (hp : ∀ (σ : Equiv.Perm (Fin d)) (i : Fin d), MvPolynomial.rename σ (p i) = p (σ i))
    (σ : Equiv.Perm (Fin d)) :
    MvPolynomial.rename σ (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (p j - p i)) =
      (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (p j - p i)) := by
  let V : MvPolynomial (Fin d) ℤ := (Matrix.vandermonde p).det
  have hV : V = ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (p j - p i) := Matrix.det_vandermonde p
  rw [← hV]
  have hmap : MvPolynomial.rename σ V = (Matrix.vandermonde (fun i : Fin d => p (σ i))).det := by
    dsimp only [V]
    rw [Matrix.det_apply, Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Matrix.vandermonde_apply, map_pow, hp σ (τ i)]
  have hsub : Matrix.vandermonde (fun i : Fin d => p (σ i)) =
      (Matrix.vandermonde p).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde_apply]
  rw [hmap, hsub, Matrix.det_permute, zsmul_eq_mul]

/-! ### Part 3: Root Non-Collision via Capelli & Irreducibility -/

/-- If `f ∈ ℤ[X]` is monic, irreducible over `ℚ`, `f(0) ≠ 0`, and has no root of unity among its
complex roots, then for any prime `q > 4 * f.natDegree`, the `2d` numbers
`α_1, ..., α_d, α_1^q, ..., α_d^q` are pairwise distinct. -/
lemma roots_and_pow_pairwise_distinct {d q : ℕ} {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap ℤ ℚ))) (hf0 : f.coeff 0 ≠ 0)
    (hnrou : ∀ z : ℂ, Polynomial.aeval z f = 0 → ∀ m : ℕ, 1 ≤ m → z ^ m ≠ 1)
    (hq : q.Prime) (hq_gt : 4 * d < q)
    {α : Fin d → ℂ} (hα : Multiset.map α Finset.univ.val = (f.map (algebraMap ℤ ℂ)).roots) :
    (∀ i j : Fin d, i ≠ j → α i ≠ α j) ∧
    (∀ i j : Fin d, α i ^ q ≠ α j) ∧
    (∀ i j : Fin d, i ≠ j → α i ^ q ≠ α j ^ q) := by
  have hfQ_mon : (f.map (algebraMap ℤ ℚ)).Monic := hf.map (algebraMap ℤ ℚ)
  have hfC_eq : f.map (algebraMap ℤ ℂ) = (f.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]; congr 1
  have hdeg : (f.map (algebraMap ℤ ℚ)).natDegree = d := by
    have hsplit := IsAlgClosed.splits (f.map (algebraMap ℤ ℂ))
    have hcard := (Polynomial.splits_iff_card_roots.mp hsplit).symm
    rw [← hα, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hcard
    rw [← hcard, hfC_eq, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
  have hroot : ∀ i : Fin d, Polynomial.aeval (α i) f = 0 := by
    intro i
    have hmem : α i ∈ (f.map (algebraMap ℤ ℂ)).roots := by
      rw [← hα]; exact Multiset.mem_map_of_mem α (Finset.mem_univ i)
    have hne : f.map (algebraMap ℤ ℂ) ≠ 0 := (hf.map _).ne_zero
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      (Polynomial.mem_roots hne).mp hmem
  have hrootQ : ∀ i : Fin d, Polynomial.aeval (α i) (f.map (algebraMap ℤ ℚ)) = 0 := by
    intro i; rw [aeval_map_int_rat]; exact hroot i
  have hα_ne0 : ∀ i : Fin d, α i ≠ 0 := by
    intro i h0
    have h := hroot i
    rw [h0, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at h
    exact hf0 (by simpa using h)
  -- (1) Pairwise distinctness `α i ≠ α j` from separability of `f` over `ℚ`.
  have hsep : (f.map (algebraMap ℤ ℂ)).Separable := by
    rw [hfC_eq]; exact hirr.separable.map
  have hnodup_roots : (f.map (algebraMap ℤ ℂ)).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hinj : Function.Injective α := by
    rw [← hα] at hnodup_roots
    intro i j hij
    by_contra hne
    have hpair := Multiset.nodup_map_iff_inj_on (f := α) (Finset.univ : Finset (Fin d)).nodup
    exact hne (hpair.mp hnodup_roots i (Finset.mem_univ i) j (Finset.mem_univ j) hij)
  -- (2) No collision `α i ^ q = α j`: else `f ∣ f(X^q)` maps roots to roots -> root of unity!
  have hno_cross : ∀ i j : Fin d, α i ^ q ≠ α j := by
    intro i j hcross
    have hroot_comp : Polynomial.aeval (α i) ((f.map (algebraMap ℤ ℚ)).comp (X ^ q)) = 0 := by
      rw [Polynomial.aeval_comp, Polynomial.aeval_X_pow, hcross, hrootQ j]
    have hdvd : f.map (algebraMap ℤ ℚ) ∣ (f.map (algebraMap ℤ ℚ)).comp (X ^ q) := by
      have hmin : minpoly ℚ (α i) = f.map (algebraMap ℤ ℚ) :=
        (minpoly.eq_of_irreducible_of_monic hirr (hrootQ i) hfQ_mon).symm
      have h1 := minpoly.dvd ℚ (α i) hroot_comp
      rwa [hmin] at h1
    have hclosed : ∀ z : ℂ, Polynomial.aeval z f = 0 → Polynomial.aeval (z ^ q) f = 0 := by
      intro z hz
      have hzQ : Polynomial.aeval z (f.map (algebraMap ℤ ℚ)) = 0 := by
        rw [aeval_map_int_rat]; exact hz
      rcases hdvd with ⟨u, hu⟩
      have h1 := congr_arg (Polynomial.aeval z) hu
      rw [map_mul, hzQ, zero_mul, Polynomial.aeval_comp, Polynomial.aeval_X_pow] at h1
      rwa [aeval_map_int_rat] at h1
    have hpow_root : ∀ k : ℕ, α i ^ (q ^ k) ∈ (f.map (algebraMap ℤ ℂ)).roots.toFinset := by
      intro k
      have hk_zero : Polynomial.aeval (α i ^ (q ^ k)) f = 0 := by
        induction k with
        | zero => simpa using hroot i
        | succ k ih =>
          rw [pow_succ, pow_mul]; exact hclosed _ ih
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hf.map _).ne_zero]
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hk_zero
    have hnot_inj : ¬Function.Injective (fun k : ℕ =>
        (⟨α i ^ (q ^ k), hpow_root k⟩ : (f.map (algebraMap ℤ ℂ)).roots.toFinset)) :=
      fun hinj' => (not_finite_iff_infinite.mpr inferInstance) (Finite.of_injective _ hinj')
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨a, b, hab, hne⟩
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    have heq : α i ^ (q ^ a) = α i ^ (q ^ b) := congr_arg Subtype.val hab
    have hq_lt : q ^ a < q ^ b := Nat.pow_lt_pow_right hq.one_lt hlt
    have hdiff : 1 ≤ q ^ b - q ^ a := by omega
    have h1 : α i ^ (q ^ b - q ^ a) = 1 := by
      have hmul : α i ^ (q ^ a) * α i ^ (q ^ b - q ^ a) = α i ^ (q ^ a) * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hq_lt.le, mul_one, ← heq]
      exact mul_left_cancel₀ (pow_ne_zero _ (hα_ne0 i)) hmul
    exact hnrou (α i) (hroot i) (q ^ b - q ^ a) hdiff h1
  -- (3) Pairwise distinctness `α i ^ q ≠ α j ^ q` via Capelli + cyclotomic degree `q - 1 > d`.
  have hpow_inj : ∀ i j : Fin d, i ≠ j → α i ^ q ≠ α j ^ q := by
    intro i j hij hpeq
    have hne_ij : α i ≠ α j := fun h => hij (hinj h)
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {α i}
    let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {α i ^ q}
    have hmin_i : minpoly ℚ (α i) = f.map (algebraMap ℤ ℚ) :=
      (minpoly.eq_of_irreducible_of_monic hirr (hrootQ i) hfQ_mon).symm
    have hint_i : IsIntegral ℚ (α i) := ⟨f.map (algebraMap ℤ ℚ), hfQ_mon, hrootQ i⟩
    have hfinK : Module.finrank ℚ K = d := by
      rw [IntermediateField.adjoin.finrank hint_i, hmin_i, hdeg]
    have hnot_mem : α i ∉ L := by
      intro hmem
      have hint_q : IsIntegral ℚ (α i ^ q) := hint_i.pow q
      have hmem_alg : α i ∈ Algebra.adjoin ℚ ({α i ^ q} : Set ℂ) := by
        have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint_q.isAlgebraic
        have h2 : α i ∈ L.toSubalgebra := hmem
        rwa [h1] at h2
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_alg
      rcases hmem_alg with ⟨P, hP⟩
      change Polynomial.aeval (α i ^ q) P = α i at hP
      have hP_zero : Polynomial.aeval (α i) (P.comp (X ^ q) - X) = 0 := by
        rw [map_sub, Polynomial.aeval_comp, Polynomial.aeval_X_pow, Polynomial.aeval_X, hP,
          sub_self]
      have hdvd : f.map (algebraMap ℤ ℚ) ∣ P.comp (X ^ q) - X := by
        rw [← hmin_i]; exact minpoly.dvd ℚ (α i) hP_zero
      rcases hdvd with ⟨u, hu⟩
      have hj := congr_arg (Polynomial.aeval (α j)) hu
      rw [map_mul, hrootQ j, zero_mul, map_sub, Polynomial.aeval_comp, Polynomial.aeval_X_pow,
        Polynomial.aeval_X, ← hpeq, hP] at hj
      exact hne_ij (sub_eq_zero.mp hj)
    -- Work over `L` with `h = minpoly L (α i)` dividing `X^q - (α i ^ q)`.
    have hLK : L ≤ K := IntermediateField.adjoin_simple_le_iff.mpr
      (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (α i)) q)
    let αqL : L := ⟨α i ^ q, IntermediateField.mem_adjoin_simple_self ℚ (α i ^ q)⟩
    have hαqL_ne : αqL ≠ 0 := fun h =>
      hα_ne0 i ((pow_eq_zero_iff hq.ne_zero).mp (congr_arg Subtype.val h))
    have hint_L : IsIntegral L (α i) :=
      ⟨X ^ q - C αqL, Polynomial.monic_X_pow_sub_C αqL hq.ne_zero, by simp [αqL]⟩
    let hL : L[X] := minpoly L (α i)
    have hhL_mon : hL.Monic := minpoly.monic hint_L
    have hhL_dvd : hL ∣ X ^ q - C αqL :=
      minpoly.dvd L (α i) (by simp [αqL])
    let r : ℕ := hL.natDegree
    have hr_ge2 : 2 ≤ r := by
      have hr_pos : 0 < r := minpoly.natDegree_pos hint_L
      by_contra hlt2
      have hr1 : r = 1 := by omega
      have hlin : hL = X - C (-hL.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · have hdeg1 : hL.natDegree = 1 := hr1
          have h1 : hL.coeff 1 = 1 := by rw [← hdeg1]; exact hhL_mon.leadingCoeff
          simp [h1]
        · have hgt : hL.natDegree < k + 2 := by dsimp only [r] at hr1; omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X]
      have hrootL := minpoly.aeval L (α i)
      rw [show minpoly L (α i) = hL from rfl, hlin] at hrootL
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hrootL
      exact hnot_mem (hrootL ▸ (-hL.coeff 0).2)
    have hr_le_d : r ≤ d := by
      have hfL_root : Polynomial.aeval (α i) (f.map (algebraMap ℤ L)) = 0 := by
        rw [Polynomial.aeval_map_algebraMap]
        exact hroot i
      have hdvd_f : hL ∣ f.map (algebraMap ℤ L) := minpoly.dvd L (α i) hfL_root
      have hle := Polynomial.natDegree_le_of_dvd hdvd_f (hf.map (algebraMap ℤ L)).ne_zero
      have hdeg_f : f.natDegree = d := by
        rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at hdeg
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ L).injective_int, hdeg_f] at hle
    -- Evaluate `hL.coeff 0 ^ q` via complex roots of `hL`, all of which satisfy `w^q = α i ^ q`.
    have hcoeff0_pow : (((-1 : L) ^ r * hL.coeff 0) : L) ^ q = αqL ^ r := by
      apply Subtype.ext
      have hmap_dvd : hL.map (algebraMap L ℂ) ∣ X ^ q - C (α i ^ q) := by
        simpa [αqL] using Polynomial.map_dvd (algebraMap L ℂ) hhL_dvd
      have hmap_mon : (hL.map (algebraMap L ℂ)).Monic := hhL_mon.map _
      have hmap_deg : (hL.map (algebraMap L ℂ)).natDegree = r := by
        rw [Polynomial.natDegree_map]
      have hcard_r : (hL.map (algebraMap L ℂ)).roots.card = r := by
        rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _), hmap_deg]
      have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (hL.map (algebraMap L ℂ))))
      rw [hmap_mon.leadingCoeff, map_one, one_mul] at hfac
      have hmul_sign : (-1 : ℂ) ^ r * ((hL.coeff 0 : L) : ℂ) =
          (hL.map (algebraMap L ℂ)).roots.prod := by
        have hev := congr_arg (Polynomial.eval 0) hfac.symm
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hev
        simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub] at hev
        have hneg : ∀ s : Multiset ℂ,
            (s.map (fun x : ℂ => -x)).prod = (-1 : ℂ) ^ s.card * s.prod := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', ih]
            ring
        rw [hneg, hcard_r] at hev
        have h1 := congr_arg (((-1 : ℂ) ^ r) * ·) hev
        have hs : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
        rw [← mul_assoc, hs, one_mul] at h1
        exact h1
      have hroots_pow : ∀ w ∈ (hL.map (algebraMap L ℂ)).roots, w ^ q = α i ^ q := by
        intro w hw
        have hroot_w : Polynomial.eval w (hL.map (algebraMap L ℂ)) = 0 :=
          (Polynomial.mem_roots hmap_mon.ne_zero).mp hw
        rcases hmap_dvd with ⟨u, hu⟩
        have h1 := congr_arg (Polynomial.eval w) hu
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_mul, hroot_w, zero_mul] at h1
        exact sub_eq_zero.mp h1
      have hprod_pow : ((hL.map (algebraMap L ℂ)).roots.prod) ^ q = (α i ^ q) ^ r := by
        have hpow_map : ∀ s : Multiset ℂ, s.prod ^ q = (s.map (· ^ q)).prod := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            simp only [Multiset.prod_cons, Multiset.map_cons, mul_pow, ih]
        rw [hpow_map]
        have heq_map : (hL.map (algebraMap L ℂ)).roots.map (· ^ q) =
            Multiset.replicate r (α i ^ q) := by
          refine Multiset.eq_replicate.mpr ⟨?_, ?_⟩
          · rw [Multiset.card_map, hcard_r]
          · intro y hy
            rcases Multiset.mem_map.mp hy with ⟨w, hw, rfl⟩
            exact hroots_pow w hw
        rw [heq_map, Multiset.prod_replicate]
      have hLHS : ((((-1 : L) ^ r * hL.coeff 0) ^ q : L) : ℂ) =
          ((-1 : ℂ) ^ r * ((hL.coeff 0 : L) : ℂ)) ^ q := by
        push_cast; rfl
      rw [hLHS, hmul_sign, hprod_pow]
      push_cast; rfl
    -- By Bézout (`gcd(r, q) = 1`), extract `γ ∈ L` with `γ^q = αqL`, forcing `ζ = α i / γ ∈ K`!
    have hcop : Nat.Coprime r q := (hq.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    let u : ℤ := Nat.gcdA r q
    let v : ℤ := Nat.gcdB r q
    have hbez : (r : ℤ) * u + (q : ℤ) * v = 1 := by
      have h := Nat.gcd_eq_gcd_ab r q
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h.symm
    let c0 : L := (-1 : L) ^ r * hL.coeff 0
    have hc0_ne : c0 ≠ 0 := fun h => by
      have h1 := hcoeff0_pow
      change c0 ^ q = αqL ^ r at h1
      rw [h, zero_pow hq.ne_zero] at h1
      exact pow_ne_zero r hαqL_ne h1.symm
    let γ : L := c0 ^ u * αqL ^ v
    have hγ_pow : γ ^ q = αqL := by
      have h1 : (γ : L) ^ (q : ℤ) = αqL ^ (1 : ℤ) := by
        dsimp only [γ]
        rw [mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm u (q : ℤ), _root_.zpow_mul]
        have hcq : c0 ^ (q : ℤ) = αqL ^ (r : ℤ) := by
          rw [zpow_natCast, zpow_natCast]; exact hcoeff0_pow
        rw [hcq, ← _root_.zpow_mul, ← zpow_add₀ hαqL_ne, mul_comm v (q : ℤ), hbez]
      simpa using h1
    have hγ_ne : (γ : ℂ) ≠ 0 := fun h => hαqL_ne (by
      have h1 := congr_arg (Subtype.val : L → ℂ) hγ_pow
      rw [SubmonoidClass.coe_pow, h, zero_pow hq.ne_zero] at h1
      exact Subtype.ext h1.symm)
    let ζ : ℂ := α i / (γ : ℂ)
    have hζ_pow : ζ ^ q = 1 := by
      dsimp only [ζ]
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero q hγ_ne)]
      exact (congr_arg (Subtype.val : L → ℂ) hγ_pow).symm
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      have h2 : α i = (γ : ℂ) := (div_eq_one_iff_eq hγ_ne).mp h1
      exact hnot_mem (h2 ▸ γ.2)
    have hζ_prim : IsPrimitiveRoot ζ q := by
      have hord_dvd : orderOf ζ ∣ q := orderOf_dvd_of_pow_eq_one hζ_pow
      have hord_ne1 : orderOf ζ ≠ 1 := fun h => hζ_ne1 (orderOf_eq_one_iff.mp h)
      have hord_eq : orderOf ζ = q :=
        (hq.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
      exact hord_eq ▸ IsPrimitiveRoot.orderOf ζ
    have hζ_memK : ζ ∈ K := div_mem (IntermediateField.mem_adjoin_simple_self ℚ (α i)) (hLK γ.2)
    have hζ_sub : IntermediateField.adjoin ℚ {ζ} ≤ K :=
      IntermediateField.adjoin_simple_le_iff.mpr hζ_memK
    have hcyc_irr : Irreducible (Polynomial.cyclotomic q ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hq.pos
    have hcyc_root : Polynomial.aeval ζ (Polynomial.cyclotomic q ℚ) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic,
        ← Polynomial.IsRoot.def, Polynomial.isRoot_cyclotomic_iff_charZero hq.pos]
      exact hζ_prim
    have hmin_ζ : minpoly ℚ ζ = Polynomial.cyclotomic q ℚ :=
      (minpoly.eq_of_irreducible_of_monic hcyc_irr hcyc_root
        (Polynomial.cyclotomic.monic q ℚ)).symm
    have hint_ζ : IsIntegral ℚ ζ :=
      ⟨Polynomial.cyclotomic q ℚ, Polynomial.cyclotomic.monic q ℚ, hcyc_root⟩
    have hfin_ζ : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) = q - 1 := by
      rw [IntermediateField.adjoin.finrank hint_ζ, hmin_ζ, Polynomial.natDegree_cyclotomic,
        Nat.totient_prime hq]
    have hle_fin : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) ≤ Module.finrank ℚ K := by
      have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint_i
      exact Submodule.finrank_mono (show (IntermediateField.adjoin ℚ {ζ}).toSubmodule ≤
        K.toSubmodule from hζ_sub)
    rw [hfin_ζ, hfinK] at hle_fin
    omega
  exact ⟨fun i j h => fun heq => h (hinj heq), hno_cross, hpow_inj⟩

/-! ### Part 4: Cantor–Straus (`m = 1, s = 1`) Mahler Measure Lower Bound -/

/-- **Cantor–Straus (`m = 1, s = 1`) Quantitative Mahler Measure Lower Bound**:
Every monic polynomial `f ∈ ℤ[X]` of degree `d ≥ 1` with `f(0) ≠ 0`, irreducible over `ℚ`, having
no root of unity among its complex roots satisfies `2 ^ (1 / (18 * d)) < M(f)`. -/
theorem mahlerMeasure_gt_of_irreducible_not_rootOfUnity {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap ℤ ℚ))) (hf0 : f.coeff 0 ≠ 0)
    (hnrou : ∀ z : ℂ, Polynomial.aeval z f = 0 → ∀ m : ℕ, 1 ≤ m → z ^ m ≠ 1) :
    (2 : ℝ) ^ ((1 : ℝ) / (18 * (f.natDegree : ℝ))) < (f.map (algebraMap ℤ ℂ)).mahlerMeasure := by
  set d := f.natDegree
  have hd_pos : 0 < d := by
    have h1 := hirr.natDegree_pos
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at h1
  -- Pick a prime `q ∈ (4 * d, 8 * d]` via Bertrand's postulate.
  obtain ⟨q, hq, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * d) (by omega)
  -- Index the `d` complex roots of `f` by `α : Fin d → ℂ`.
  have hsplit := IsAlgClosed.splits (f.map (algebraMap ℤ ℂ))
  have hcard_roots : (f.map (algebraMap ℤ ℂ)).roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℂ).injective_int]
  obtain ⟨L, hL⟩ := Quotient.exists_rep (f.map (algebraMap ℤ ℂ)).roots
  have hL_eq : (L : Multiset ℂ) = (f.map (algebraMap ℤ ℂ)).roots := hL
  have hL_len : L.length = d := by
    have := congr_arg Multiset.card hL_eq
    rw [Multiset.coe_card, hcard_roots] at this
    exact this
  let α : Fin d → ℂ := fun i => L.get (i.cast hL_len.symm)
  have hα : Multiset.map α Finset.univ.val = (f.map (algebraMap ℤ ℂ)).roots := by
    rw [← hL_eq]
    have h1 : List.ofFn α = L := by
      refine List.ext_get (by simp [hL_len]) fun n hn1 hn2 => ?_
      simp [α]
    rw [← h1]
    exact Fin.univ_val_map α
  obtain ⟨hdist, hno_cross, hpow_dist⟩ :=
    roots_and_pow_pairwise_distinct hf hirr hf0 hnrou hq hq_gt hα
  -- Build the `2d × 2d` Vandermonde vector `v : Fin (d + d) → ℂ` on `(α, α^q)`.
  let v : Fin (d + d) → ℂ := Fin.append α (fun i => α i ^ q)
  let V : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := Matrix.vandermonde v
  -- Exact lower bound `q ^ d ≤ ‖V.det‖` via symmetric polynomial integrality + `f(X^q) ≡ f(X)^q`.
  obtain ⟨g, hg⟩ := exists_comp_X_pow_sub_pow_eq_C_mul hq f
  have hdet_lower : (q : ℝ) ^ d ≤ ‖V.det‖ := by
    let P₁ : MvPolynomial (Fin d) ℤ :=
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)
    let P₂ : MvPolynomial (Fin d) ℤ :=
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j ^ q - MvPolynomial.X i ^ q)
    let P₃ : MvPolynomial (Fin d) ℤ :=
      ∏ i : Fin d, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) g
    let P : MvPolynomial (Fin d) ℤ := P₁ * P₂ * P₃
    have hP_symm : P.IsSymmetric := by
      intro σ
      dsimp only [P]
      rw [map_mul, map_mul]
      have h1 := rename_prod_sub_eq_sign_mul (fun i : Fin d => MvPolynomial.X i)
        (fun τ i => MvPolynomial.rename_X τ i) σ
      have h2 := rename_prod_sub_eq_sign_mul (fun i : Fin d => MvPolynomial.X i ^ q)
        (fun τ i => by rw [map_pow, MvPolynomial.rename_X]) σ
      have h3 : MvPolynomial.rename σ P₃ = P₃ := by
        dsimp only [P₃]
        rw [map_prod]
        refine Fintype.prod_equiv σ _ _ fun i => ?_
        rw [← Polynomial.aeval_algHom_apply (MvPolynomial.rename σ) (MvPolynomial.X i) g,
          MvPolynomial.rename_X]
      change (MvPolynomial.rename σ P₁) * (MvPolynomial.rename σ P₂) *
          (MvPolynomial.rename σ P₃) = P₁ * P₂ * P₃
      rw [h1, h2, h3, smul_mul_smul_comm]
      have hsq : ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ)) = 1 :=
        congr_arg Units.val (Int.units_mul_self (Equiv.Perm.sign σ))
      rw [hsq, one_smul]
    obtain ⟨z, hz⟩ := exists_int_eq_aeval_of_isSymmetric hf hα hP_symm
    -- Relate `V.det` to `q^d * (z : ℂ)`.
    have hv_inj : Function.Injective v := by
      intro a b hab
      refine Fin.addCases (m := d) (n := d) (fun i => Fin.addCases (m := d) (n := d)
        (fun j h => ?_) (fun j h => ?_) b)
        (fun i => Fin.addCases (m := d) (n := d)
          (fun j h => ?_) (fun j h => ?_) b) a hab
      · simp only [v, Fin.append_left] at h
        by_contra hne
        exact hdist i j (fun hij => hne (by subst hij; rfl)) h
      · simp only [v, Fin.append_left, Fin.append_right] at h
        exact (hno_cross j i h.symm).elim
      · simp only [v, Fin.append_left, Fin.append_right] at h
        exact (hno_cross i j h).elim
      · simp only [v, Fin.append_right] at h
        by_contra hne
        exact hpow_dist i j (fun hij => hne (by subst hij; rfl)) h
    have hV_ne : V.det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      rw [Finset.mem_Ioi] at hj
      exact sub_ne_zero.mpr fun h => hj.ne' (hv_inj h)
    have hdet_factor : ‖V.det‖ = (q : ℝ) ^ d * ‖(z : ℂ)‖ := by
      have hV_split : V.det =
          (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (α j - α i)) *
          (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (α j ^ q - α i ^ q)) *
          (∏ i : Fin d, ∏ j : Fin d, (α j ^ q - α i)) := by
        rw [Matrix.det_vandermonde, Fin.prod_univ_add]
        have hL_part : ∀ i : Fin d,
            (∏ b ∈ Finset.Ioi (Fin.castAdd d i), (v b - v (Fin.castAdd d i))) =
            (∏ j ∈ Finset.Ioi i, (α j - α i)) * (∏ j : Fin d, (α j ^ q - α i)) := by
          intro i
          rw [show Finset.Ioi (Fin.castAdd d i) =
              Finset.univ.filter (Fin.castAdd d i < ·) from by ext; simp,
            Finset.prod_filter, Fin.prod_univ_add]
          congr 1
          · rw [show Finset.Ioi i = Finset.univ.filter (i < ·) from by ext; simp,
              Finset.prod_filter]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hiff : Fin.castAdd d i < Fin.castAdd d j ↔ i < j := Iff.rfl
            rw [if_congr hiff rfl rfl]
            simp only [v, Fin.append_left]
          · refine Finset.prod_congr rfl fun j _ => ?_
            have hlt : Fin.castAdd d i < Fin.natAdd d j := by
              change (i : ℕ) < d + (j : ℕ); omega
            simp only [hlt, ↓reduceIte, v, Fin.append_left, Fin.append_right]
        have hR_part : ∀ i : Fin d,
            (∏ b ∈ Finset.Ioi (Fin.natAdd d i), (v b - v (Fin.natAdd d i))) =
            ∏ j ∈ Finset.Ioi i, (α j ^ q - α i ^ q) := by
          intro i
          rw [show Finset.Ioi (Fin.natAdd d i) =
              Finset.univ.filter (Fin.natAdd d i < ·) from by ext; simp,
            Finset.prod_filter, Fin.prod_univ_add]
          have h1 : (∏ j : Fin d,
              if Fin.natAdd d i < Fin.castAdd d j
              then v (Fin.castAdd d j) - v (Fin.natAdd d i) else 1) = 1 := by
            refine Finset.prod_eq_one fun j _ => ?_
            have hnot : ¬(Fin.natAdd d i < Fin.castAdd d j) := by
              change ¬(d + (i : ℕ) < (j : ℕ)); omega
            simp only [hnot, ↓reduceIte]
          rw [h1, one_mul, show Finset.Ioi i = Finset.univ.filter (i < ·) from by ext; simp,
            Finset.prod_filter]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hiff : Fin.natAdd d i < Fin.natAdd d j ↔ i < j := by
            change d + (i : ℕ) < d + (j : ℕ) ↔ (i : ℕ) < (j : ℕ); omega
          rw [if_congr hiff rfl rfl]
          simp only [v, Fin.append_right]
        simp_rw [hL_part, hR_part, Finset.prod_mul_distrib]
        ring
      have hcross_eq : (∏ i : Fin d, ∏ j : Fin d, (α j ^ q - α i)) =
          ((q : ℂ) ^ d) * (∏ j : Fin d, Polynomial.aeval (α j) g) := by
        have hqd : ((q : ℂ) ^ d) = ∏ _j : Fin d, (q : ℂ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_comm, hqd, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hfac : f.map (algebraMap ℤ ℂ) = ∏ i : Fin d, (X - C (α i)) := by
          have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
            (Polynomial.splits_iff_card_roots.mp hsplit)
          rw [(hf.map (algebraMap ℤ ℂ)).leadingCoeff, map_one, one_mul, ← hα,
            Multiset.map_map] at h1
          exact h1.symm
        have heval_f : Polynomial.aeval (α j ^ q) f = ∏ i : Fin d, (α j ^ q - α i) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hfac, Polynomial.eval_prod]
          simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have hroot_j : Polynomial.aeval (α j) f = 0 := by
          have hmem : α j ∈ (f.map (algebraMap ℤ ℂ)).roots := by
            rw [← hα]; exact Multiset.mem_map_of_mem α (Finset.mem_univ j)
          simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
            (Polynomial.mem_roots (hf.map _).ne_zero).mp hmem
        have hgj := congr_arg (Polynomial.aeval (α j)) hg
        rw [map_sub, Polynomial.aeval_comp, Polynomial.aeval_X_pow, map_pow, hroot_j,
          zero_pow hq.ne_zero, sub_zero, map_mul, Polynomial.aeval_C] at hgj
        rw [← heval_f, hgj]; simp
      have hP_eval : MvPolynomial.aeval α P =
          (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (α j - α i)) *
          (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (α j ^ q - α i ^ q)) *
          (∏ j : Fin d, Polynomial.aeval (α j) g) := by
        dsimp only [P, P₁, P₂, P₃]
        simp only [map_mul, map_prod, map_sub, map_pow, MvPolynomial.aeval_X]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval α) (MvPolynomial.X j) g,
          MvPolynomial.aeval_X]
      rw [hV_split, hcross_eq,
        show (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (α j - α i)) *
            (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (α j ^ q - α i ^ q)) *
            ((q : ℂ) ^ d * ∏ j : Fin d, Polynomial.aeval (α j) g) =
          (q : ℂ) ^ d * MvPolynomial.aeval α P by rw [hP_eval]; ring,
        ← hz, norm_mul, norm_pow, Complex.norm_natCast]
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, Int.cast_zero, norm_zero, mul_zero] at hdet_factor
      exact hV_ne (norm_eq_zero.mp hdet_factor)
    have hz_ge : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hz_ne
    rw [hdet_factor]
    calc (q : ℝ) ^ d = (q : ℝ) ^ d * 1 := (mul_one _).symm
      _ ≤ (q : ℝ) ^ d * ‖(z : ℂ)‖ := mul_le_mul_of_nonneg_left hz_ge (by positivity)
  -- Hadamard upper bound `‖V.det‖ ≤ (2 * d) ^ d * M(f) ^ ((2 * d - 1) * (q + 1))`.
  have hM_eq : (f.map (algebraMap ℤ ℂ)).mahlerMeasure = ∏ i : Fin d, max 1 ‖α i‖ := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      (hf.map (algebraMap ℤ ℂ)).leadingCoeff, norm_one, one_mul, ← hα, Multiset.map_map]
    rfl
  have hM_ge1 : (1 : ℝ) ≤ (f.map (algebraMap ℤ ℂ)).mahlerMeasure := by
    rw [hM_eq]
    calc (1 : ℝ) = ∏ _i : Fin d, (1 : ℝ) := by simp
      _ ≤ ∏ i : Fin d, max 1 ‖α i‖ :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun _ _ => le_max_left _ _)
  have hdet_upper : ‖V.det‖ ≤ ((2 * d : ℕ) : ℝ) ^ d *
      (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ ((2 * d - 1) * (q + 1)) := by
    refine (norm_det_le_prod_row_norm V).trans ?_
    have hrow : ∀ r : Fin (d + d),
        Real.sqrt (∑ j : Fin (d + d), ‖V r j‖ ^ 2) ≤
          Real.sqrt (2 * d : ℝ) * (max 1 ‖v r‖) ^ (2 * d - 1) := by
      intro r
      have hterm : ∀ j : Fin (d + d), ‖V r j‖ ^ 2 ≤ ((max 1 ‖v r‖) ^ (2 * d - 1)) ^ 2 := by
        intro j
        dsimp only [V]
        rw [Matrix.vandermonde_apply, norm_pow]
        have h1 : ‖v r‖ ^ (j : ℕ) ≤ (max 1 ‖v r‖) ^ (j : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
        have h2 : (max 1 ‖v r‖) ^ (j : ℕ) ≤ (max 1 ‖v r‖) ^ (2 * d - 1) :=
          pow_le_pow_right₀ (le_max_left _ _) (by omega)
        exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (h1.trans h2) 2
      calc Real.sqrt (∑ j : Fin (d + d), ‖V r j‖ ^ 2)
          ≤ Real.sqrt (∑ _j : Fin (d + d), ((max 1 ‖v r‖) ^ (2 * d - 1)) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
        _ = Real.sqrt ((2 * d : ℝ) * ((max 1 ‖v r‖) ^ (2 * d - 1)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            congr 2; push_cast; ring
        _ = Real.sqrt (2 * d : ℝ) * (max 1 ‖v r‖) ^ (2 * d - 1) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hprod_le : (∏ r : Fin (d + d), Real.sqrt (∑ j : Fin (d + d), ‖V r j‖ ^ 2)) ≤
        ∏ r : Fin (d + d), (Real.sqrt (2 * d : ℝ) * (max 1 ‖v r‖) ^ (2 * d - 1)) :=
      Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun r _ => hrow r)
    refine hprod_le.trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsqrt_pow : Real.sqrt (2 * d : ℝ) ^ (d + d) = ((2 * d : ℕ) : ℝ) ^ d := by
      rw [show d + d = 2 * d by ring, pow_mul, Real.sq_sqrt (by positivity)]
      push_cast; rfl
    rw [hsqrt_pow, Fin.prod_univ_add]
    have hL : (∏ i : Fin d, max 1 ‖v (Fin.castAdd d i)‖ ^ (2 * d - 1)) =
        (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (2 * d - 1) := by
      simp only [v, Fin.append_left, ← Finset.prod_pow, hM_eq]
    have hR : (∏ i : Fin d, max 1 ‖v (Fin.natAdd d i)‖ ^ (2 * d - 1)) =
        (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ ((2 * d - 1) * q) := by
      have hvR : ∀ i : Fin d, ‖v (Fin.natAdd d i)‖ = ‖α i‖ ^ q := fun i => by
        rw [show v (Fin.natAdd d i) = α i ^ q from Fin.append_right α (fun j => α j ^ q) i,
          norm_pow]
      have hmax : ∀ i : Fin d, max (1 : ℝ) (‖α i‖ ^ q) = (max 1 ‖α i‖) ^ q := fun i => by
        by_cases h1 : ‖α i‖ ≤ 1
        · rw [max_eq_left h1, max_eq_left (pow_le_one₀ (norm_nonneg _) h1), one_pow]
        · push Not at h1
          rw [max_eq_right h1.le, max_eq_right (one_le_pow₀ h1.le)]
      simp_rw [hvR, hmax, ← pow_mul]
      rw [Finset.prod_pow, hM_eq, mul_comm q (2 * d - 1)]
    rw [hL, hR, ← pow_add]
    exact le_of_eq (by congr 2; ring)
  -- Compare `q ^ d ≤ (2 d)^d * M(f)^((2 d - 1)(q + 1))` -> `2 < M(f)^(18 d)`.
  have hcomp : (q : ℝ) ^ d ≤ ((2 * d : ℕ) : ℝ) ^ d *
      (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ ((2 * d - 1) * (q + 1)) :=
    hdet_lower.trans hdet_upper
  have hM_gt2 : (2 : ℝ) < (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (18 * d) := by
    have h2d_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_div : (2 : ℝ) < (q : ℝ) / ((2 * d : ℕ) : ℝ) := by
      rw [lt_div_iff₀ h2d_pos]
      have : 2 * (2 * d) < q := by omega
      exact_mod_cast this
    have hpow_lt : (2 : ℝ) ^ d < ((q : ℝ) / ((2 * d : ℕ) : ℝ)) ^ d :=
      pow_lt_pow_left₀ hq_div (by positivity) hd_pos.ne'
    have hq_le_M : ((q : ℝ) / ((2 * d : ℕ) : ℝ)) ^ d ≤
        (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ ((2 * d - 1) * (q + 1)) := by
      rw [div_pow, div_le_iff₀ (pow_pos h2d_pos d), mul_comm]
      exact hcomp
    have hexp_le : (2 * d - 1) * (q + 1) ≤ (18 * d) * d := by
      have h1 : 2 * d - 1 ≤ 2 * d := Nat.sub_le _ _
      have h2 : q + 1 ≤ 9 * d := by omega
      calc (2 * d - 1) * (q + 1) ≤ (2 * d) * (9 * d) := Nat.mul_le_mul h1 h2
        _ = (18 * d) * d := by ring
    have hpow_mono : (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ ((2 * d - 1) * (q + 1)) ≤
        ((f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (18 * d)) ^ d := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hM_ge1 hexp_le
    have hfinal : (2 : ℝ) ^ d < ((f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (18 * d)) ^ d :=
      hpow_lt.trans_le (hq_le_M.trans hpow_mono)
    by_contra hle
    push Not at hle
    exact hfinal.not_ge (pow_le_pow_left₀ (by positivity) hle d)
  have h18_pos : (0 : ℝ) < 18 * (d : ℝ) := by positivity
  have hr := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 2) hM_gt2 (inv_pos.mpr h18_pos)
  rw [← Real.rpow_natCast _ (18 * d), ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ _),
    Nat.cast_mul, Nat.cast_ofNat, mul_inv_cancel₀ h18_pos.ne', Real.rpow_one] at hr
  rwa [one_div]

/-! ### Part 5: Elementary Totient Bound & Modular Order Corollary -/

/-- For every `q ≥ 1`, `q ≤ 2 * (Nat.totient q) ^ 2`. -/
lemma le_two_mul_totient_sq {q : ℕ} (hq : 1 ≤ q) : q ≤ 2 * (Nat.totient q) ^ 2 := by
  induction q using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; norm_num
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    let k := n.factorization p
    have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpn
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    let m := n / p ^ k
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
    have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
    have hcop : Nat.Coprime (p ^ k) m := by
      rw [Nat.coprime_pow_left_iff hk_pos]
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))
    have hpk_tot : Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk_pos
    by_cases hp2 : p = 2
    · have hm_odd : Odd m := by
        rw [Nat.odd_iff]
        have hnot2 : ¬(2 ∣ m) := by
          have hcop2 : Nat.Coprime (2 ^ k) m := hp2 ▸ hcop
          have h2m : Nat.Coprime 2 m := hcop2.coprime_dvd_left (dvd_pow_self 2 hk_pos.ne')
          exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp h2m
        omega
      have hodd_bound : ∀ t : ℕ, Odd t → t ≤ (Nat.totient t) ^ 2 := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t iht =>
          intro ht_odd
          by_cases ht1 : t = 1
          · subst ht1; norm_num
          have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 => by
            subst h0; exact Nat.not_odd_zero ht_odd
          obtain ⟨r, hr, hrt⟩ := Nat.exists_prime_and_dvd ht1
          have hr_ge3 : 3 ≤ r := by
            have h2 := hr.two_le
            have hne2 : r ≠ 2 := fun h2' => by
              subst h2'; rcases ht_odd with ⟨u, hu⟩; omega
            omega
          let e := t.factorization r
          have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hr ht_pos.ne' hrt
          have hre_dvd : r ^ e ∣ t := Nat.ordProj_dvd t r
          let s := t / r ^ e
          have ht_eq : t = r ^ e * s := (Nat.mul_div_cancel' hre_dvd).symm
          have hs_lt : s < t := Nat.div_lt_self ht_pos (one_lt_pow₀ hr.one_lt he_pos.ne')
          have hs_odd : Odd s := by
            rcases Nat.even_or_odd s with ⟨u, hu⟩ | hso
            · exfalso
              have heven : Even t := ⟨r ^ e * u, by rw [ht_eq, hu]; ring⟩
              exact (Nat.not_even_iff_odd.mpr ht_odd) heven
            · exact hso
          have hcop_s : Nat.Coprime (r ^ e) s := by
            rw [Nat.coprime_pow_left_iff he_pos]
            exact hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hr ht_pos.ne')
          have hre_le : r ^ e ≤ (Nat.totient (r ^ e)) ^ 2 := by
            rw [Nat.totient_prime_pow hr he_pos, mul_pow]
            have h1 : r ^ (e - 1) * r = r ^ e := by rw [← pow_succ, Nat.sub_add_cancel he_pos]
            have h2 : r ≤ (r - 1) ^ 2 := by zify [show 1 ≤ r by omega]; nlinarith
            have h3 : r ^ (e - 1) ≤ (r ^ (e - 1)) ^ 2 := by
              rw [sq]; exact Nat.le_mul_self _
            calc r ^ e = r ^ (e - 1) * r := h1.symm
              _ ≤ (r ^ (e - 1)) ^ 2 * (r - 1) ^ 2 := Nat.mul_le_mul h3 h2
          rw [ht_eq, Nat.totient_mul hcop_s, mul_pow]
          exact Nat.mul_le_mul hre_le (iht s hs_lt hs_odd)
      have h2k_le : 2 ^ k ≤ 2 * (Nat.totient (2 ^ k)) ^ 2 := by
        rw [Nat.totient_prime_pow Nat.prime_two hk_pos]
        have h1 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk_pos]
        have h2 : 2 ^ (k - 1) ≤ (2 ^ (k - 1)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
        calc 2 ^ k = 2 * 2 ^ (k - 1) := by linarith
          _ ≤ 2 * (2 ^ (k - 1) * (2 - 1)) ^ 2 := by simpa using Nat.mul_le_mul_left 2 h2
      rw [hn_eq, hp2, Nat.totient_mul (hp2 ▸ hcop), mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul h2k_le (hodd_bound m hm_odd)
    · have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
      have hpk_le : p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := by
        rw [hpk_tot, mul_pow]
        have h1 : p ^ (k - 1) * p = p ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk_pos]
        have h2 : p ≤ (p - 1) ^ 2 := by zify [show 1 ≤ p by omega]; nlinarith
        have h3 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
        calc p ^ k = p ^ (k - 1) * p := h1.symm
          _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul h3 h2
      have hm_lt : m < n := Nat.div_lt_self (by omega) (one_lt_pow₀ hp.one_lt hk_pos.ne')
      have ihm := ih m hm_lt hm_pos
      rw [hn_eq, Nat.totient_mul hcop, mul_pow]
      calc p ^ k * m ≤ (Nat.totient (p ^ k)) ^ 2 * (2 * (Nat.totient m) ^ 2) :=
            Nat.mul_le_mul hpk_le ihm
        _ = 2 * ((Nat.totient (p ^ k)) ^ 2 * (Nat.totient m) ^ 2) := by ring

/-- **Modular Order Corollary for `ModPEquidistribution`**:
If `m ∈ ℤ[X]` is monic of degree `d ≥ 1` with `m(0) ≠ 0` and Mahler measure
`M(m) < 2 ^ (1 / (18 * d))`, then every root `r ∈ ZMod p` (`p` prime) of `m` satisfies `r ^ q = 1`
for some `1 ≤ q ≤ 2 * d ^ 2`. -/
theorem exists_pow_eq_one_of_mahlerMeasure_lt {m : ℤ[X]} (hm : m.Monic) (hd : 1 ≤ m.natDegree)
    (hm0 : m.coeff 0 ≠ 0)
    (hM : (m.map (algebraMap ℤ ℂ)).mahlerMeasure <
      (2 : ℝ) ^ ((1 : ℝ) / (18 * (m.natDegree : ℝ))))
    {p : ℕ} (hp : p.Prime) {r : ZMod p} (hr : Polynomial.aeval r m = 0) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 * m.natDegree ^ 2 ∧ r ^ q = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  -- Strong induction on `m.natDegree` to find a monic irreducible factor `f ∣ m` with `f(r) = 0`.
  have hex_fac : ∀ (P : ℤ[X]), P.Monic → 1 ≤ P.natDegree → Polynomial.aeval r P = 0 →
      ∃ f : ℤ[X], f.Monic ∧ Irreducible (f.map (algebraMap ℤ ℚ)) ∧
        f ∣ P ∧ Polynomial.aeval r f = 0 := by
    intro P
    induction hdeg : P.natDegree using Nat.strong_induction_on generalizing P with
    | h n ih =>
      intro hPm hn hPr
      by_cases hirr : Irreducible (P.map (algebraMap ℤ ℚ))
      · exact ⟨P, hPm, hirr, dvd_rfl, hPr⟩
      · have hP_ne0 : P.map (algebraMap ℤ ℚ) ≠ 0 := (hPm.map _).ne_zero
        have hP_nu : ¬IsUnit (P.map (algebraMap ℤ ℚ)) := by
          intro hu
          have := Polynomial.natDegree_eq_zero_of_isUnit hu
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at this
          omega
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨aQ, bQ, habQ, haQ_nu, hbQ_nu⟩ := hirr hP_nu
        have haQ_ne : aQ ≠ 0 := fun h => hP_ne0 (by rw [habQ, h, zero_mul])
        have hbQ_ne : bQ ≠ 0 := fun h => hP_ne0 (by rw [habQ, h, mul_zero])
        -- Scale `aQ, bQ` to monic polynomials in `ℚ[X]`, then lift to `ℤ[X]` via Gauss's lemma.
        let aM := aQ * C aQ.leadingCoeff⁻¹
        let bM := bQ * C bQ.leadingCoeff⁻¹
        have haM : aM.Monic := Polynomial.monic_mul_leadingCoeff_inv haQ_ne
        have hbM : bM.Monic := Polynomial.monic_mul_leadingCoeff_inv hbQ_ne
        have habM : P.map (algebraMap ℤ ℚ) = aM * bM := by
          have hlc : aQ.leadingCoeff * bQ.leadingCoeff = 1 := by
            have := congr_arg Polynomial.leadingCoeff habQ
            rw [(hPm.map _).leadingCoeff, Polynomial.leadingCoeff_mul] at this
            exact this.symm
          calc P.map (algebraMap ℤ ℚ) = aQ * bQ := habQ
            _ = aQ * bQ * C (aQ.leadingCoeff * bQ.leadingCoeff)⁻¹ := by
                rw [hlc, inv_one, map_one, mul_one]
            _ = aM * bM := by dsimp only [aM, bM]; rw [mul_inv, map_mul]; ring
        have ha_pos : 1 ≤ aM.natDegree := by
          by_contra hlt
          have h0 : aM.natDegree = 0 := by omega
          have h1 : aM = 1 := Polynomial.eq_one_of_monic_natDegree_zero haM h0
          apply haQ_nu
          have : aQ = C aQ.leadingCoeff := by
            have := congr_arg (· * C aQ.leadingCoeff) h1
            dsimp only [aM] at this
            rw [mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr haQ_ne),
              map_one, mul_one, one_mul] at this
            exact this
          rw [this]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr haQ_ne))
        have hb_pos : 1 ≤ bM.natDegree := by
          by_contra hlt
          have h0 : bM.natDegree = 0 := by omega
          have h1 : bM = 1 := Polynomial.eq_one_of_monic_natDegree_zero hbM h0
          apply hbQ_nu
          have : bQ = C bQ.leadingCoeff := by
            have := congr_arg (· * C bQ.leadingCoeff) h1
            dsimp only [bM] at this
            rw [mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hbQ_ne),
              map_one, mul_one, one_mul] at this
            exact this
          rw [this]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hbQ_ne))
        obtain ⟨aZ, haZ_eq⟩ :=
          IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := ℚ) hPm ⟨bM, habM⟩
        obtain ⟨bZ, hbZ_eq⟩ :=
          IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := ℚ) hPm
            ⟨aM, by rw [mul_comm, habM]⟩
        rw [haM.leadingCoeff, map_one, mul_one] at haZ_eq
        rw [hbM.leadingCoeff, map_one, mul_one] at hbZ_eq
        have haZ_mon : aZ.Monic := by
          have h := congr_arg Polynomial.leadingCoeff haZ_eq
          rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℤ ℚ).injective_int,
            haM.leadingCoeff] at h
          exact (algebraMap ℤ ℚ).injective_int (by simpa using h)
        have hbZ_mon : bZ.Monic := by
          have h := congr_arg Polynomial.leadingCoeff hbZ_eq
          rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℤ ℚ).injective_int,
            hbM.leadingCoeff] at h
          exact (algebraMap ℤ ℚ).injective_int (by simpa using h)
        have hP_eq : P = aZ * bZ := by
          apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
          rw [Polynomial.map_mul, haZ_eq, hbZ_eq, habM]
        have hdeg_add : aZ.natDegree + bZ.natDegree = n := by
          rw [← hdeg, hP_eq, haZ_mon.natDegree_mul hbZ_mon]
        have haZ_deg : 1 ≤ aZ.natDegree := by
          rwa [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, haZ_eq]
        have hbZ_deg : 1 ≤ bZ.natDegree := by
          rwa [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, hbZ_eq]
        have hmul0 : Polynomial.aeval r aZ * Polynomial.aeval r bZ = 0 := by
          rw [← map_mul, ← hP_eq, hPr]
        rcases mul_eq_zero.mp hmul0 with har | hbr
        · obtain ⟨f, hfM, hfi, hfd, hfr⟩ := ih aZ.natDegree (by omega) aZ rfl haZ_mon haZ_deg har
          exact ⟨f, hfM, hfi, hfd.trans ⟨bZ, hP_eq⟩, hfr⟩
        · obtain ⟨f, hfM, hfi, hfd, hfr⟩ := ih bZ.natDegree (by omega) bZ rfl hbZ_mon hbZ_deg hbr
          exact ⟨f, hfM, hfi, hfd.trans ⟨aZ, by rw [mul_comm, hP_eq]⟩, hfr⟩
  obtain ⟨f, hfM, hfi, hfd, hfr⟩ := hex_fac m hm hd hr
  rcases hfd with ⟨u, hu⟩
  have hf_deg_pos : 1 ≤ f.natDegree := by
    have h1 := hfi.natDegree_pos
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at h1
  have hf_deg_le : f.natDegree ≤ m.natDegree := by
    have hu_ne : u ≠ 0 := fun h => hm.ne_zero (by rw [hu, h, mul_zero])
    rw [hu, Polynomial.natDegree_mul hfM.ne_zero hu_ne]; omega
  have hf0 : f.coeff 0 ≠ 0 := fun h0 => hm0 (by rw [hu, Polynomial.mul_coeff_zero, h0, zero_mul])
  -- Mahler measure is multiplicative and `M(u) ≥ 1`, so `M(f) ≤ M(m) < 2^(1/(18 * deg f))`.
  have hMf_lt : (f.map (algebraMap ℤ ℂ)).mahlerMeasure <
      (2 : ℝ) ^ ((1 : ℝ) / (18 * (f.natDegree : ℝ))) := by
    have hu_mon : u.Monic := by
      have h1 := congr_arg Polynomial.leadingCoeff hu
      rw [hm.leadingCoeff, Polynomial.leadingCoeff_mul, hfM.leadingCoeff, one_mul] at h1
      exact h1.symm
    have hMu_ge1 : (1 : ℝ) ≤ (u.map (algebraMap ℤ ℂ)).mahlerMeasure := by
      rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hu_mon.map _).leadingCoeff,
        norm_one, one_mul]
      have h1 : ∀ s : Multiset ℝ, (∀ x ∈ s, (1 : ℝ) ≤ x) → (1 : ℝ) ≤ s.prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a t ih =>
          intro h
          rw [Multiset.prod_cons]
          exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self a t))
            (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))
      refine h1 _ fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩
      exact le_max_left _ _
    have hMf_le_Mm : (f.map (algebraMap ℤ ℂ)).mahlerMeasure ≤
        (m.map (algebraMap ℤ ℂ)).mahlerMeasure := by
      rw [hu, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]
      exact le_mul_of_one_le_right (Polynomial.mahlerMeasure_nonneg _) hMu_ge1
    have hpow_le : (2 : ℝ) ^ ((1 : ℝ) / (18 * (m.natDegree : ℝ))) ≤
        (2 : ℝ) ^ ((1 : ℝ) / (18 * (f.natDegree : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.mul_le_mul_left 18 hf_deg_le))
    exact hMf_le_Mm.trans_lt (hM.trans_le hpow_le)
  -- By Cantor–Straus contrapositive, `f` has a complex root `ζ` that is a root of unity!
  have hex_rou : ∃ ζ : ℂ, Polynomial.aeval ζ f = 0 ∧ ∃ k : ℕ, 1 ≤ k ∧ ζ ^ k = 1 := by
    by_contra hno
    push Not at hno
    exact hMf_lt.not_ge (mahlerMeasure_gt_of_irreducible_not_rootOfUnity hfM hfi hf0 hno).le
  rcases hex_rou with ⟨ζ, hζ_root, k, hk_pos, hζ_pow⟩
  let q := orderOf ζ
  have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr
    (orderOf_ne_zero_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk_pos, hζ_pow⟩))
  have hζ_prim : IsPrimitiveRoot ζ q := IsPrimitiveRoot.orderOf ζ
  have hcyc_irr : Irreducible (Polynomial.cyclotomic q ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hq_pos
  have hcyc_root : Polynomial.aeval ζ (Polynomial.cyclotomic q ℚ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic,
      ← Polynomial.IsRoot.def, Polynomial.isRoot_cyclotomic_iff_charZero hq_pos]
    exact hζ_prim
  have hζ_rootQ : Polynomial.aeval ζ (f.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_int_rat]; exact hζ_root
  have hmin_f : minpoly ℚ ζ = f.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hfi hζ_rootQ (hfM.map _)).symm
  have hmin_cyc : minpoly ℚ ζ = Polynomial.cyclotomic q ℚ :=
    (minpoly.eq_of_irreducible_of_monic hcyc_irr hcyc_root
      (Polynomial.cyclotomic.monic q ℚ)).symm
  have hf_eq_cyc : f = Polynomial.cyclotomic q ℤ := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← hmin_f, hmin_cyc, Polynomial.map_cyclotomic]
  have htot_eq : Nat.totient q = f.natDegree := by
    rw [hf_eq_cyc, Polynomial.natDegree_cyclotomic]
  have hq_le : q ≤ 2 * m.natDegree ^ 2 := by
    calc q ≤ 2 * (Nat.totient q) ^ 2 := le_two_mul_totient_sq hq_pos
      _ = 2 * f.natDegree ^ 2 := by rw [htot_eq]
      _ ≤ 2 * m.natDegree ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hf_deg_le 2)
  have hf_dvd_Xq : f ∣ X ^ q - 1 := by
    rw [hf_eq_cyc]; exact Polynomial.cyclotomic.dvd_X_pow_sub_one q ℤ
  have hr_pow : r ^ q = 1 := by
    rcases hf_dvd_Xq with ⟨v, hv⟩
    have h1 := congr_arg (Polynomial.aeval r) hv
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, map_mul, hfr, zero_mul] at h1
    exact sub_eq_zero.mp h1
  exact ⟨q, hq_pos, hq_le, hr_pow⟩

end

end Green93

