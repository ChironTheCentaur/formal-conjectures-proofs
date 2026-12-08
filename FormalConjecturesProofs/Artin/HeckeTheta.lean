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

public import FormalConjecturesProofs.Artin.GaussianLatticePoisson
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Discriminant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Trace.Basic

/-!
# Hecke Theta Function and Weak FE-Pair for Number Fields (`ARTIN-B3` Part 2A)

Constructs the real-coordinate Minkowski embedding `coordVec : K → (CoordIdx K → ℝ)`, relates the
trace pairing `Tr_{K/ℚ}(x * z)` and positive-definite quadratic forms `idealQuadForm I y` for a
fractional ideal `I` and its trace-dual `dualUnit I`, deduces the exact Hecke theta transformation
from `GaussianLatticePoisson.tsum_cexp_neg_pi_quadForm`, integrates over the Dirichlet unit cube
`unitCube K` via Mathlib's `CanonicalEmbedding.expMapBasis`, and packages the class-group sum into
a `WeakFEPair ℂ` (`k = 1`, `ε = 1`, `f₀ = g₀ = classNumber K`) whose entire Mellin transform `Λ₀`
is uniformly bounded on `-1/2 ≤ Re s ≤ 3/2`.
-/

@[expose] public section

set_option autoImplicit false

open Complex Filter Matrix MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.Units NumberField.Units.dirichletUnitTheorem Set
open scoped BigOperators Classical nonZeroDivisors Topology

namespace ArtinLayerB

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-! ### Part 1: Real Minkowski Coordinates, Trace Identity, and Dual Lattice -/

/-- Real Minkowski coordinate index: one coordinate per real place, two (`Re`, `Im`) per complex
place. Its cardinality equals `Module.finrank ℚ K`. -/
abbrev CoordIdx : Type _ :=
  {w : InfinitePlace K // w.IsReal} ⊕ ({w : InfinitePlace K // w.IsComplex} × Fin 2)

lemma card_coordIdx : Fintype.card (CoordIdx K) = Module.finrank ℚ K := by
  simp only [CoordIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  dsimp only [nrRealPlaces, nrComplexPlaces] at h
  omega

/-- Canonical equivalence `Fin (finrank ℚ K) ≃ CoordIdx K`. -/
def eIdx : Fin (Module.finrank ℚ K) ≃ CoordIdx K :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_coordIdx])

/-- Real coordinate embedding `Φ : K → (CoordIdx K → ℝ)` scaling complex coordinates by `√2`. -/
def coordVec {K : Type*} [Field K] [NumberField K] (x : K) : CoordIdx K → ℝ
  | Sum.inl w => w.1.embedding_of_isReal w.2 x
  | Sum.inr (w, ⟨0, _⟩) => Real.sqrt 2 * (w.1.embedding x).re
  | Sum.inr (w, ⟨1, _⟩) => Real.sqrt 2 * (w.1.embedding x).im

/-- Sign vector `+1` on real and `Re` coordinates, `-1` on `Im` coordinates. -/
def coordSign {K : Type*} [Field K] [NumberField K] : CoordIdx K → ℝ
  | Sum.inl _ => 1
  | Sum.inr (_, ⟨0, _⟩) => 1
  | Sum.inr (_, ⟨1, _⟩) => -1

/-- Weight vector assigning `y w` to every coordinate belonging to infinite place `w`. -/
def coordWeight {K : Type*} [Field K] [NumberField K] (y : InfinitePlace K → ℝ) :
    CoordIdx K → ℝ
  | Sum.inl w => y w.1
  | Sum.inr (w, _) => y w.1

lemma coordVec_add {K : Type*} [Field K] [NumberField K] (x y : K) (i : CoordIdx K) :
    coordVec (x + y) i = coordVec x i + coordVec y i := by
  rcases i with w | ⟨w, ⟨k, hk⟩⟩
  · simp [coordVec]
  · interval_cases k <;> simp [coordVec, mul_add]

lemma coordVec_smul {K : Type*} [Field K] [NumberField K] (r : ℚ) (x : K) (i : CoordIdx K) :
    coordVec (r • x) i = (r : ℝ) * coordVec x i := by
  have hsmul : r • x = (r : K) * x := by rw [Algebra.smul_def, eq_ratCast]
  rw [hsmul]
  rcases i with w | ⟨w, ⟨k, hk⟩⟩
  · simp [coordVec, map_mul, map_ratCast]
  · interval_cases k
    · simp only [coordVec, map_mul, map_ratCast, Complex.mul_re, Complex.ratCast_re,
        Complex.ratCast_im, zero_mul, sub_zero]
      ring
    · simp only [coordVec, map_mul, map_ratCast, Complex.mul_im, Complex.ratCast_re,
        Complex.ratCast_im, zero_mul, add_zero]
      ring

lemma coordVec_sum {K : Type*} [Field K] [NumberField K] {ι : Type*} (s : Finset ι)
    (f : ι → K) (i : CoordIdx K) :
    coordVec (∑ j ∈ s, f j) i = ∑ j ∈ s, coordVec (f j) i := by
  induction s using Finset.induction_on with
  | empty =>
    rcases i with w | ⟨w, ⟨k, hk⟩⟩
    · simp [coordVec]
    · interval_cases k <;> simp [coordVec]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, coordVec_add, ih, Finset.sum_insert has]

lemma coordSign_sq {K : Type*} [Field K] [NumberField K] (i : CoordIdx K) :
    coordSign i * coordSign i = 1 := by
  rcases i with w | ⟨w, ⟨k, hk⟩⟩
  · simp [coordSign]
  · interval_cases k <;> simp [coordSign]

/-- Exact trace pairing in real Minkowski coordinates:
`∑ i, coordSign i * coordVec x i * coordVec z i = Tr_{K/ℚ}(x * z)`. -/
theorem sum_coordSign_mul_coordVec {K : Type*} [Field K] [NumberField K] (x z : K) :
    (∑ i : CoordIdx K, coordSign i * coordVec x i * coordVec z i) =
      (Algebra.trace ℚ K (x * z) : ℝ) := by
  have htrC : ((Algebra.trace ℚ K (x * z) : ℚ) : ℂ) =
      ∑ φ : K →+* ℂ, φ (x * z) := by
    have h1 := _root_.trace_eq_sum_embeddings (K := ℚ) (L := K) (E := ℂ) (x := x * z)
    have halg : (algebraMap ℚ ℂ) (Algebra.trace ℚ K (x * z)) =
        ((Algebra.trace ℚ K (x * z) : ℚ) : ℂ) := by simp
    rw [← halg, h1]
    exact Fintype.sum_equiv (RingHom.equivRatAlgHom (R := K) (S := ℂ)).symm _ _ fun _ => rfl
  have hre : (Algebra.trace ℚ K (x * z) : ℝ) = (∑ φ : K →+* ℂ, φ (x * z)).re := by
    have := congr_arg Complex.re htrC
    simpa [Complex.ratCast_re] using this
  rw [hre, Complex.re_sum]
  rw [← Finset.univ.sum_fiberwise (fun φ : K →+* ℂ => InfinitePlace.mk φ)]
  rw [NumberField.InfinitePlace.sum_eq_sum_add_sum]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    have hfib : Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w.1) =
        {w.1.embedding} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      conv_lhs => rw [← mk_embedding w.1]
      rw [mk_eq_iff, eq_comm (a := φ)]
      constructor
      · rintro (h | h)
        · exact h
        · have := congr_arg ComplexEmbedding.conjugate h
          rw [ComplexEmbedding.involutive_conjugate K φ,
            conjugate_embedding_eq_of_isReal w.2] at this
          exact this.symm
      · rintro rfl; exact Or.inl rfl
    rw [hfib, Finset.sum_singleton]
    have hxz : w.1.embedding (x * z) =
        ((w.1.embedding_of_isReal w.2 (x * z) : ℝ) : ℂ) :=
      (embedding_of_isReal_apply w.2 (x * z)).symm
    rw [hxz, Complex.ofReal_re, map_mul]
    simp [coordSign, coordVec]
  · refine Finset.sum_congr rfl fun w _ => ?_
    have hne : w.1.embedding ≠ ComplexEmbedding.conjugate w.1.embedding := by
      intro h
      exact not_isReal_iff_isComplex.mpr w.2
        (isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr h.symm))
    have hfib : Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w.1) =
        {w.1.embedding, ComplexEmbedding.conjugate w.1.embedding} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      conv_lhs => rw [← mk_embedding w.1]
      rw [mk_eq_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · have := congr_arg ComplexEmbedding.conjugate h
          rw [ComplexEmbedding.involutive_conjugate K φ] at this
          exact Or.inr this
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (ComplexEmbedding.involutive_conjugate K _)
    rw [hfib, Finset.sum_pair hne]
    simp only [ComplexEmbedding.conjugate_coe_eq, Complex.conj_re, Complex.conj_im,
      Fin.sum_univ_two, coordSign, coordVec, map_mul, Complex.mul_re]
    ring_nf
    rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
    ring

/-- Exact positive-definite quadratic form in real Minkowski coordinates:
`∑ i, coordWeight y i * (coordVec x i)^2 = ∑ w, w.mult * y w * (w x)^2`. -/
theorem sum_coordWeight_mul_coordVec_sq {K : Type*} [Field K] [NumberField K]
    (y : InfinitePlace K → ℝ) (x : K) :
    (∑ i : CoordIdx K, coordWeight y i * (coordVec x i) ^ 2) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * y w * (w x) ^ 2 := by
  rw [NumberField.InfinitePlace.sum_eq_sum_add_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [mult_isReal w, Nat.cast_one, one_mul, ← norm_embedding_of_isReal w.2 x]
    simp [coordWeight, coordVec, sq_abs]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [mult_isComplex w, Nat.cast_ofNat, ← norm_embedding_eq w.1 x, Fin.sum_univ_two]
    simp only [coordWeight, coordVec]
    have hnorm : ‖w.1.embedding x‖ ^ 2 = (w.1.embedding x).re ^ 2 + (w.1.embedding x).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring

/-- The determinant of `diagonal (coordWeight y ∘ eIdx K)` equals `∏ w, (y w)^(w.mult)`. -/
lemma prod_coordWeight_eq {K : Type*} [Field K] [NumberField K] (y : InfinitePlace K → ℝ) :
    (∏ i : Fin (Module.finrank ℚ K), coordWeight y (eIdx K i)) =
      ∏ w : InfinitePlace K, (y w) ^ w.mult := by
  rw [Fintype.prod_equiv (eIdx K) _ (coordWeight y) fun _ => rfl]
  rw [NumberField.InfinitePlace.prod_eq_prod_mul_prod,
    Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal w, pow_one]; rfl
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex w, Fin.prod_univ_two, sq]; rfl

/-- Fractional ideal `dual ℤ ℚ I` packaged as a unit of `FractionalIdeal (𝓞 K)⁰ K`. -/
def dualUnit {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ I.1) (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero I))

@[simp]
lemma dualUnit_val {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (dualUnit I).1 = FractionalIdeal.dual ℤ ℚ I.1 := rfl

/-- `ℚ`-basis of `K` indexed by `Fin (finrank ℚ K)` that spans `I` over `ℤ`. -/
def idealBasis {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Basis (Fin (Module.finrank ℚ K)) ℚ K :=
  (NumberField.basisOfFractionalIdeal K I).reindex
    (Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,
        ← Module.finrank_eq_card_basis (NumberField.basisOfFractionalIdeal K I)]))

lemma mem_span_idealBasis {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : K) :
    x ∈ Submodule.span ℤ (Set.range (idealBasis I)) ↔ x ∈ (I.1 : Set K) := by
  unfold idealBasis
  rw [Basis.coe_reindex, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  exact NumberField.mem_span_basisOfFractionalIdeal K

lemma mem_span_idealBasis_traceDual {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : K) :
    x ∈ Submodule.span ℤ (Set.range (idealBasis I).traceDual) ↔ x ∈ ((dualUnit I).1 : Set K) := by
  have hspan : (I.1 : Submodule (𝓞 K) K).restrictScalars ℤ =
      Submodule.span ℤ (Set.range (idealBasis I)) := by
    ext y; exact (mem_span_idealBasis I y).symm
  have htd := Submodule.traceDual_span_of_basis (A := ℤ) (K := ℚ) (B := 𝓞 K) (L := K)
    (I.1 : Submodule (𝓞 K) K) (idealBasis I) hspan
  have hcoe : ((dualUnit I).1 : Submodule (𝓞 K) K) =
      Submodule.traceDual ℤ ℚ (I.1 : Submodule (𝓞 K) K) :=
    FractionalIdeal.coe_dual ℤ ℚ (Units.ne_zero I)
  have hmem_iff : x ∈ ((dualUnit I).1 : Submodule (𝓞 K) K) ↔
      x ∈ (Submodule.traceDual ℤ ℚ (I.1 : Submodule (𝓞 K) K)).restrictScalars ℤ := by
    rw [hcoe]; rfl
  change x ∈ Submodule.span ℤ (Set.range (idealBasis I).traceDual) ↔
    x ∈ ((dualUnit I).1 : Submodule (𝓞 K) K)
  rw [hmem_iff, htd]

/-- Embedding matrix `M_{i, j} = coordVec (b j) (eIdx i)` for any `ℚ`-basis `b` of `K`. -/
def basisCoordMatrix {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) :
    Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℝ :=
  Matrix.of fun i j => coordVec (b j) (eIdx K i)

/-- Diagonal sign matrix `Σ = diag(coordSign ∘ eIdx K)`. -/
def signMatrix (K : Type*) [Field K] [NumberField K] :
    Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℝ :=
  Matrix.diagonal fun i => coordSign (eIdx K i)

lemma signMatrix_mul_self : signMatrix K * signMatrix K = 1 := by
  ext i j
  simp only [signMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact coordSign_sq (eIdx K i)
  · rfl

lemma abs_det_signMatrix : |(signMatrix K).det| = 1 := by
  rw [signMatrix, Matrix.det_diagonal, Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rcases eIdx K i with w | ⟨w, ⟨k, hk⟩⟩
  · simp [coordSign]
  · interval_cases k <;> simp [coordSign]

lemma basisCoordMatrix_transpose_mul_sign_mul {K : Type*} [Field K] [NumberField K]
    (b₁ b₂ : Basis (Fin (Module.finrank ℚ K)) ℚ K) :
    (basisCoordMatrix b₁)ᵀ * signMatrix K * basisCoordMatrix b₂ =
      Matrix.of fun j k => (Algebra.trace ℚ K (b₁ j * b₂ k) : ℝ) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, basisCoordMatrix, signMatrix,
    Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [← sum_coordSign_mul_coordVec (b₁ j) (b₂ k)]
  rw [← Fintype.sum_equiv (eIdx K) _ _ fun _ => rfl]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma traceDual_orthogonality {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) :
    (basisCoordMatrix b.traceDual)ᵀ * signMatrix K * basisCoordMatrix b = 1 := by
  rw [basisCoordMatrix_transpose_mul_sign_mul]
  ext j k
  simp only [Matrix.of_apply, Matrix.one_apply, mul_comm (b.traceDual j) (b k),
    Module.Basis.trace_mul_traceDual]
  by_cases h : j = k
  · subst h; simp
  · have h' : k ≠ j := Ne.symm h
    simp [h, h']

/-- Positive-definite quadratic form matrix `Q(b, y) = M(b)ᵀ · D(y) · M(b)`. -/
def basisQuadMatrix {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) (y : InfinitePlace K → ℝ) :
    Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℝ :=
  (basisCoordMatrix b)ᵀ * Matrix.diagonal (fun i => coordWeight y (eIdx K i)) *
    basisCoordMatrix b

lemma basisQuadMatrix_quadForm {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) (y : InfinitePlace K → ℝ)
    (z : Fin (Module.finrank ℚ K) → ℤ) :
    quadForm (basisQuadMatrix b y) (intVec z) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * y w * (w (∑ j, (z j : ℚ) • b j)) ^ 2 := by
  rw [← sum_coordWeight_mul_coordVec_sq y (∑ j, (z j : ℚ) • b j)]
  rw [← Fintype.sum_equiv (eIdx K) _ _ fun _ => rfl]
  unfold quadForm basisQuadMatrix
  simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, basisCoordMatrix,
    Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, intVec]
  have hlin : ∀ i : Fin (Module.finrank ℚ K),
      coordVec (∑ j, (z j : ℚ) • b j) (eIdx K i) =
        ∑ j, (z j : ℝ) * coordVec (b j) (eIdx K i) := by
    intro i
    rw [coordVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coordVec_smul]; push_cast; rfl
  simp_rw [hlin, sq, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

lemma basisQuadMatrix_posDef {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) {y : InfinitePlace K → ℝ}
    (hy : ∀ w, 0 < y w) :
    (basisQuadMatrix b y).PosDef := by
  have hM_inv : IsUnit (basisCoordMatrix b).det := by
    have h1 := congr_arg Matrix.det (traceDual_orthogonality b)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold basisQuadMatrix
    simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · set u := basisCoordMatrix b *ᵥ v
    have hu_ne : u ≠ 0 := by
      intro h0
      apply hv
      have h1 : ((basisCoordMatrix b)⁻¹ * basisCoordMatrix b) *ᵥ v = 0 := by
        rw [← Matrix.mulVec_mulVec]
        change (basisCoordMatrix b)⁻¹ *ᵥ u = 0
        rw [h0, Matrix.mulVec_zero]
      rwa [Matrix.nonsing_inv_mul _ hM_inv, Matrix.one_mulVec] at h1
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, u i₀ ≠ 0 := Function.ne_iff.mp hu_ne
    have hval : star v ⬝ᵥ (basisQuadMatrix b y *ᵥ v) =
        ∑ i, coordWeight y (eIdx K i) * (u i) ^ 2 := by
      unfold basisQuadMatrix
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change v ⬝ᵥ ((basisCoordMatrix b)ᵀ *ᵥ
        (Matrix.diagonal (fun i => coordWeight y (eIdx K i)) *ᵥ u)) = _
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal, sq]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hval]
    have hpos : ∀ i, 0 < coordWeight y (eIdx K i) := by
      intro i
      rcases eIdx K i with w | ⟨w, _⟩ <;> exact hy w.1
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hpos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, mul_pos (hpos i₀) (sq_pos_of_ne_zero hi₀)⟩

lemma basisQuadMatrix_inv {K : Type*} [Field K] [NumberField K]
    (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) {y : InfinitePlace K → ℝ}
    (hy : ∀ w, 0 < y w) :
    (basisQuadMatrix b y)⁻¹ = basisQuadMatrix b.traceDual (fun w => (y w)⁻¹) := by
  have hD_inv : Matrix.diagonal (fun i => coordWeight (fun w => (y w)⁻¹) (eIdx K i)) *
      Matrix.diagonal (fun i => coordWeight y (eIdx K i)) = 1 := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · rcases eIdx K i with w | ⟨w, _⟩ <;> exact inv_mul_cancel₀ (hy w.1).ne'
    · rfl
  have hM_prod : basisCoordMatrix b.traceDual * (basisCoordMatrix b)ᵀ = signMatrix K := by
    have h1 := traceDual_orthogonality b
    have hdet : IsUnit (basisCoordMatrix b).det := by
      have hd := congr_arg Matrix.det h1
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hd
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hd)
    have hinv : (basisCoordMatrix b.traceDual)ᵀ * signMatrix K = (basisCoordMatrix b)⁻¹ := by
      have h1' := congr_arg (· * (basisCoordMatrix b)⁻¹) h1
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet] using h1'
    have h2 : basisCoordMatrix b * ((basisCoordMatrix b.traceDual)ᵀ * signMatrix K) = 1 := by
      rw [hinv, Matrix.mul_nonsing_inv _ hdet]
    have h3 : (basisCoordMatrix b * (basisCoordMatrix b.traceDual)ᵀ) * signMatrix K = 1 := by
      simpa [Matrix.mul_assoc] using h2
    have h4 : basisCoordMatrix b * (basisCoordMatrix b.traceDual)ᵀ = signMatrix K := by
      have := congr_arg (· * signMatrix K) h3
      simpa [Matrix.mul_assoc, signMatrix_mul_self] using this
    have h5 := congr_arg Matrix.transpose h4
    simpa [Matrix.transpose_mul, signMatrix, Matrix.diagonal_transpose] using h5
  have hcomm : Matrix.diagonal (fun i => coordWeight (fun w => (y w)⁻¹) (eIdx K i)) *
      signMatrix K = signMatrix K *
      Matrix.diagonal (fun i => coordWeight (fun w => (y w)⁻¹) (eIdx K i)) := by
    ext i j
    simp only [signMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> ring
  have hmul : basisQuadMatrix b.traceDual (fun w => (y w)⁻¹) * basisQuadMatrix b y = 1 := by
    unfold basisQuadMatrix
    calc (basisCoordMatrix b.traceDual)ᵀ *
            Matrix.diagonal (fun i => coordWeight (fun w => (y w)⁻¹) (eIdx K i)) *
            basisCoordMatrix b.traceDual *
            ((basisCoordMatrix b)ᵀ * Matrix.diagonal (fun i => coordWeight y (eIdx K i)) *
              basisCoordMatrix b)
        = (basisCoordMatrix b.traceDual)ᵀ *
            (Matrix.diagonal (fun i => coordWeight (fun w => (y w)⁻¹) (eIdx K i)) *
              (basisCoordMatrix b.traceDual * (basisCoordMatrix b)ᵀ)) *
            Matrix.diagonal (fun i => coordWeight y (eIdx K i)) * basisCoordMatrix b := by
          simp only [Matrix.mul_assoc]
      _ = (basisCoordMatrix b.traceDual)ᵀ * signMatrix K *
            (Matrix.diagonal (fun i => coordWeight (fun w => (y w)⁻¹) (eIdx K i)) *
              Matrix.diagonal (fun i => coordWeight y (eIdx K i))) *
            basisCoordMatrix b := by
          rw [hM_prod, hcomm]; simp only [Matrix.mul_assoc]
      _ = (basisCoordMatrix b.traceDual)ᵀ * signMatrix K * basisCoordMatrix b := by
          rw [hD_inv, Matrix.mul_one]
      _ = 1 := traceDual_orthogonality b
  exact Matrix.inv_eq_left_inv hmul

lemma abs_det_basisCoordMatrix_idealBasis {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    |(basisCoordMatrix (idealBasis I)).det| =
      Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ) := by
  have htrace : (basisCoordMatrix (idealBasis I))ᵀ * signMatrix K *
      basisCoordMatrix (idealBasis I) =
      (Algebra.traceMatrix ℚ (idealBasis I)).map (algebraMap ℚ ℝ) := by
    rw [basisCoordMatrix_transpose_mul_sign_mul]
    ext j k; simp [Algebra.traceMatrix, Algebra.traceForm_apply]
  have hdet_sq : |(basisCoordMatrix (idealBasis I)).det| ^ 2 =
      |(Algebra.discr ℚ (idealBasis I) : ℝ)| := by
    have hd := congr_arg (fun M => |M.det|) htrace
    simp only [Matrix.det_mul, Matrix.det_transpose, abs_mul, abs_det_signMatrix, mul_one,
      ← sq] at hd
    rw [hd, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Algebra.discr_def]
    rfl
  -- Relate `Algebra.discr ℚ (idealBasis I)` to `NumberField.discr K * (absNorm I)^2`.
  let eInt : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin (Module.finrank ℚ K) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Module.finrank_eq_card_basis (NumberField.integralBasis K)])
  let bInt : Basis (Fin (Module.finrank ℚ K)) ℚ K := (NumberField.integralBasis K).reindex eInt
  let P : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℚ :=
    bInt.toMatrix (idealBasis I)
  have hvec : (idealBasis I : Fin (Module.finrank ℚ K) → K) =
      (bInt : Fin (Module.finrank ℚ K) → K) ᵥ* P.map (algebraMap ℚ K) := by
    ext j
    simp only [P, Matrix.vecMul, dotProduct, Matrix.map_apply, Basis.toMatrix_apply,
      mul_comm (bInt _), ← Algebra.smul_def]
    exact (bInt.sum_repr (idealBasis I j)).symm
  have hdiscr_ch : Algebra.discr ℚ (idealBasis I) = P.det ^ 2 * Algebra.discr ℚ bInt := by
    conv_lhs => rw [hvec]
    exact Algebra.discr_of_matrix_vecMul bInt P
  have hdiscr_int : Algebra.discr ℚ bInt = (NumberField.discr K : ℚ) := by
    dsimp only [bInt]
    rw [Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  have hP_det : |P.det| = FractionalIdeal.absNorm I.1 := by
    let eI : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Free.ChooseBasisIndex ℤ I.1 :=
      eInt.trans (Fintype.equivOfCardEq (by
        rw [Fintype.card_fin,
          ← Module.finrank_eq_card_basis (NumberField.basisOfFractionalIdeal K I)])).symm
    have h1 := NumberField.det_basisOfFractionalIdeal_eq_absNorm K I eI
    rw [← h1]
    have hP_eq : P.det =
        (NumberField.integralBasis K).det
          ((NumberField.basisOfFractionalIdeal K I).reindex eI.symm) := by
      rw [Basis.det_apply]
      have hsub : P = Matrix.reindex eInt eInt
          ((NumberField.integralBasis K).toMatrix
            ((NumberField.basisOfFractionalIdeal K I).reindex eI.symm)) := by
        ext i j
        simp only [P, bInt, idealBasis, Matrix.reindex_apply, Matrix.submatrix_apply,
          Basis.toMatrix_apply, Basis.coe_reindex, Basis.repr_reindex,
          Finsupp.equivMapDomain_apply, Function.comp_apply, eI, Equiv.symm_symm,
          Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [hsub, Matrix.det_reindex_self]
    rw [hP_eq]
  have hsq_eq : |(basisCoordMatrix (idealBasis I)).det| ^ 2 =
      (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ)) ^ 2 := by
    rw [hdet_sq, hdiscr_ch, hdiscr_int]
    push_cast
    rw [abs_mul, abs_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), mul_comm]
    congr 2
    exact_mod_cast hP_det
  have hrhs_nn : 0 ≤ Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast FractionalIdeal.absNorm_nonneg I.1)
  nlinarith [abs_nonneg (basisCoordMatrix (idealBasis I)).det, hrhs_nn, hsq_eq]

lemma absNorm_dualUnit {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (FractionalIdeal.absNorm (dualUnit I).1 : ℝ) =
      (|(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ))⁻¹ := by
  -- Both `idealBasis (dualUnit I)` and `(idealBasis I).traceDual` span `(dualUnit I).1` over `ℤ`,
  -- so the base-change matrix between them is unimodular (`|det| = 1`), equating `|det M|`.
  let bD := idealBasis (dualUnit I)
  let bT := (idealBasis I).traceDual
  have hdet_eq : |(basisCoordMatrix bD).det| = |(basisCoordMatrix bT).det| := by
    let A : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℚ := bT.toMatrix bD
    let B : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℚ := bD.toMatrix bT
    have hAB : A * B = 1 := Basis.toMatrix_mul_toMatrix_flip bT bD
    have hA_int : ∀ i j, ∃ z : ℤ, A i j = z := by
      intro i j
      have hmem : bD j ∈ Submodule.span ℤ (Set.range bT) :=
        (mem_span_idealBasis_traceDual I (bD j)).mpr
          ((mem_span_idealBasis (dualUnit I) (bD j)).mp (Submodule.subset_span ⟨j, rfl⟩))
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      rcases hmem with ⟨c, hc⟩
      have hc' : ∑ k, (c k : ℚ) • bT k = bD j := by
        simpa [Finsupp.sum_fintype, Int.cast_smul_eq_zsmul] using hc
      refine ⟨c i, ?_⟩
      simp only [A, Basis.toMatrix_apply, ← hc', map_sum, map_smul, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hB_int : ∀ i j, ∃ z : ℤ, B i j = z := by
      intro i j
      have hmem : bT j ∈ Submodule.span ℤ (Set.range bD) :=
        (mem_span_idealBasis (dualUnit I) (bT j)).mpr
          ((mem_span_idealBasis_traceDual I (bT j)).mp (Submodule.subset_span ⟨j, rfl⟩))
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      rcases hmem with ⟨c, hc⟩
      have hc' : ∑ k, (c k : ℚ) • bD k = bT j := by
        simpa [Finsupp.sum_fintype, Int.cast_smul_eq_zsmul] using hc
      refine ⟨c i, ?_⟩
      simp only [B, Basis.toMatrix_apply, ← hc', map_sum, map_smul, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let AZ : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ :=
      Matrix.of fun i j => (hA_int i j).choose
    let BZ : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ :=
      Matrix.of fun i j => (hB_int i j).choose
    have hAZ : AZ.map (Int.castRingHom ℚ) = A := by
      ext i j; exact (hA_int i j).choose_spec.symm
    have hBZ : BZ.map (Int.castRingHom ℚ) = B := by
      ext i j; exact (hB_int i j).choose_spec.symm
    have hdetZ : AZ.det * BZ.det = 1 := by
      have h1 := congr_arg Matrix.det hAB
      rw [Matrix.det_mul, Matrix.det_one, ← hAZ, ← hBZ,
        ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, ← RingHom.map_det, ← map_mul] at h1
      simp only [Int.coe_castRingHom] at h1
      exact_mod_cast h1
    have hdetA : |A.det| = 1 := by
      have h1 : |AZ.det| = 1 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdetZ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      rw [← hAZ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simp only [Int.coe_castRingHom]
      exact_mod_cast h1
    have hM_ch : basisCoordMatrix bD = basisCoordMatrix bT * A.map (algebraMap ℚ ℝ) := by
      ext i j
      simp only [basisCoordMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
      have hrepr : bD j = ∑ k, A k j • bT k := by
        simp [A, Basis.toMatrix_apply]
      rw [hrepr, coordVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coordVec_smul]
      change (A k j : ℝ) * coordVec (bT k) (eIdx K i) =
        coordVec (bT k) (eIdx K i) * (A k j : ℝ)
      ring
    rw [hM_ch, Matrix.det_mul, abs_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have hA_real : |(algebraMap ℚ ℝ A.det)| = 1 := by
      change |(A.det : ℝ)| = 1; exact_mod_cast hdetA
    rw [hA_real, mul_one]
  have hprod1 : |(basisCoordMatrix bT).det| * |(basisCoordMatrix (idealBasis I)).det| = 1 := by
    have h1 := congr_arg (fun M => |M.det|) (traceDual_orthogonality (idealBasis I))
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, abs_mul, abs_one,
      abs_det_signMatrix, mul_one] at h1
    exact h1
  rw [← hdet_eq, abs_det_basisCoordMatrix_idealBasis (dualUnit I),
    abs_det_basisCoordMatrix_idealBasis I] at hprod1
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hI_pos : 0 < (FractionalIdeal.absNorm I.1 : ℝ) := by
    have hne : FractionalIdeal.absNorm I.1 ≠ 0 :=
      mt FractionalIdeal.absNorm_eq_zero_iff.mp (Units.ne_zero I)
    exact Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.1) hne.symm)
  have hprod2 : (FractionalIdeal.absNorm (dualUnit I).1 : ℝ) *
      (|(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ)) = 1 := by
    have hsq : Real.sqrt |(NumberField.discr K : ℝ)| * Real.sqrt |(NumberField.discr K : ℝ)| =
        |(NumberField.discr K : ℝ)| := Real.mul_self_sqrt hdiscr_pos.le
    calc (FractionalIdeal.absNorm (dualUnit I).1 : ℝ) *
            (|(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ))
        = (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm (dualUnit I).1 : ℝ)) *
            (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ)) := by
          conv_lhs => rw [← hsq]
          ring
      _ = 1 := hprod1
  exact eq_inv_of_mul_eq_one_left hprod2

/-! ### Part 2: Hecke Theta Function and Exact Poisson Functional Equation -/

/-- Hecke theta series of a fractional ideal `I` at positive weights `y : InfinitePlace K → ℝ`. -/
def thetaIdeal {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (y : InfinitePlace K → ℝ) : ℝ :=
  ∑' x : I.1, Real.exp (-Real.pi * ∑ w : InfinitePlace K, (w.mult : ℝ) * y w * (w (x : K)) ^ 2)

/-- `ℤ`-lattice equivalence `(Fin (finrank ℚ K) → ℤ) ≃ I.1` from `idealBasis I`. -/
def idealLatticeEquiv {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (Fin (Module.finrank ℚ K) → ℤ) ≃ ↥I.1 :=
  Equiv.ofBijective
    (fun z => ⟨∑ j, (z j : ℚ) • idealBasis I j,
      (mem_span_idealBasis I _).mp (Submodule.sum_mem _ fun j _ => by
        rw [Int.cast_smul_eq_zsmul]
        exact Submodule.smul_mem _ (z j) (Submodule.subset_span ⟨j, rfl⟩))⟩)
    ⟨fun z₁ z₂ h => by
      have hK : (∑ j, (z₁ j : ℚ) • idealBasis I j) = ∑ j, (z₂ j : ℚ) • idealBasis I j :=
        congr_arg Subtype.val h
      ext j
      have hrepr := congr_arg (fun v => (idealBasis I).repr v j) hK
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
      exact_mod_cast hrepr,
    fun ⟨x, hx⟩ => by
      have hmem := (mem_span_idealBasis I x).mpr hx
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      rcases hmem with ⟨c, hc⟩
      refine ⟨fun j => c j, Subtype.ext ?_⟩
      simpa [Finsupp.sum_fintype, Int.cast_smul_eq_zsmul] using hc⟩

/-- `ℤ`-lattice equivalence `(Fin (finrank ℚ K) → ℤ) ≃ (dualUnit I).1` via `traceDual`. -/
def dualLatticeEquiv {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (Fin (Module.finrank ℚ K) → ℤ) ≃ ↥(dualUnit I).1 :=
  Equiv.ofBijective
    (fun z => ⟨∑ j, (z j : ℚ) • (idealBasis I).traceDual j,
      (mem_span_idealBasis_traceDual I _).mp (Submodule.sum_mem _ fun j _ => by
        rw [Int.cast_smul_eq_zsmul]
        exact Submodule.smul_mem _ (z j) (Submodule.subset_span ⟨j, rfl⟩))⟩)
    ⟨fun z₁ z₂ h => by
      have hK : (∑ j, (z₁ j : ℚ) • (idealBasis I).traceDual j) =
          ∑ j, (z₂ j : ℚ) • (idealBasis I).traceDual j := congr_arg Subtype.val h
      ext j
      have hrepr := congr_arg (fun v => (idealBasis I).traceDual.repr v j) hK
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
      exact_mod_cast hrepr,
    fun ⟨x, hx⟩ => by
      have hmem := (mem_span_idealBasis_traceDual I x).mpr hx
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      rcases hmem with ⟨c, hc⟩
      refine ⟨fun j => c j, Subtype.ext ?_⟩
      simpa [Finsupp.sum_fintype, Int.cast_smul_eq_zsmul] using hc⟩

/-- **Exact Hecke Theta Functional Equation** from `tsum_cexp_neg_pi_quadForm`. -/
theorem thetaIdeal_transform {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {y : InfinitePlace K → ℝ} (hy : ∀ w, 0 < y w) :
    thetaIdeal I y =
      (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ) *
        ∏ w : InfinitePlace K, (y w) ^ ((w.mult : ℝ) / 2))⁻¹ *
      thetaIdeal (dualUnit I) (fun w => (y w)⁻¹) := by
  have hP := tsum_cexp_neg_pi_quadForm (basisQuadMatrix (idealBasis I) y)
    (basisQuadMatrix_posDef (idealBasis I) hy) 0
  have hQ_det : Real.sqrt (basisQuadMatrix (idealBasis I) y).det =
      Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ) *
        ∏ w : InfinitePlace K, (y w) ^ ((w.mult : ℝ) / 2) := by
    have hdet : (basisQuadMatrix (idealBasis I) y).det =
        |(basisCoordMatrix (idealBasis I)).det| ^ 2 * ∏ w : InfinitePlace K, (y w) ^ w.mult := by
      unfold basisQuadMatrix
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
        prod_coordWeight_eq]
      ring_nf; rw [sq_abs]; ring
    rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _),
      abs_det_basisCoordMatrix_idealBasis I]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.finsetProd_rpow _ _ (fun w _ => pow_nonneg (hy w).le _)]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hy w).le, mul_one_div]
  have hP_re := congr_arg Complex.re hP
  have hlhs_summ : Summable fun z : Fin (Module.finrank ℚ K) → ℤ =>
      Real.exp (-Real.pi * quadForm (basisQuadMatrix (idealBasis I) y) (intVec z)) := by
    simpa [sub_zero] using summable_exp_neg_pi_quadForm_shift
      (basisQuadMatrix_posDef (idealBasis I) hy) 0
  have hrhs_summ : Summable fun z : Fin (Module.finrank ℚ K) → ℤ =>
      Real.exp (-Real.pi * quadForm (basisQuadMatrix (idealBasis I).traceDual
        (fun w => (y w)⁻¹)) (intVec z)) := by
    simpa [sub_zero] using summable_exp_neg_pi_quadForm_shift
      (basisQuadMatrix_posDef (idealBasis I).traceDual fun w => inv_pos.mpr (hy w)) 0
  have hlhs_eq : (∑' z : Fin (Module.finrank ℚ K) → ℤ,
        Complex.exp (-(Real.pi : ℂ) * (quadForm (basisQuadMatrix (idealBasis I) y) (intVec z) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((0 ⬝ᵥ intVec z : ℝ) : ℂ))).re = thetaIdeal I y := by
    have h1 : ∀ z, Complex.exp (-(Real.pi : ℂ) *
        (quadForm (basisQuadMatrix (idealBasis I) y) (intVec z) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((0 ⬝ᵥ intVec z : ℝ) : ℂ)) =
        ((Real.exp (-Real.pi *
          quadForm (basisQuadMatrix (idealBasis I) y) (intVec z)) : ℝ) : ℂ) := by
      intro z; simp [Complex.ofReal_exp]
    simp_rw [h1, Complex.re_tsum (Complex.summable_ofReal.mpr hlhs_summ), Complex.ofReal_re]
    symm
    rw [thetaIdeal]
    symm
    rw [← Equiv.tsum_eq (idealLatticeEquiv I)]
    refine tsum_congr fun z => ?_
    rw [basisQuadMatrix_quadForm]; rfl
  have hrhs_eq : (((Real.sqrt (basisQuadMatrix (idealBasis I) y).det : ℂ)⁻¹) *
        ∑' z : Fin (Module.finrank ℚ K) → ℤ,
          Complex.exp (-(Real.pi : ℂ) *
            (quadForm (basisQuadMatrix (idealBasis I) y)⁻¹ (intVec z - 0) : ℂ))).re =
      (Real.sqrt (basisQuadMatrix (idealBasis I) y).det)⁻¹ *
        thetaIdeal (dualUnit I) (fun w => (y w)⁻¹) := by
    rw [basisQuadMatrix_inv (idealBasis I) hy]
    have h1 : ∀ z, Complex.exp (-(Real.pi : ℂ) *
        (quadForm (basisQuadMatrix (idealBasis I).traceDual
          (fun w => (y w)⁻¹)) (intVec z - 0) : ℂ)) =
        ((Real.exp (-Real.pi * quadForm (basisQuadMatrix (idealBasis I).traceDual
          (fun w => (y w)⁻¹)) (intVec z)) : ℝ) : ℂ) := by
      intro z; simp [Complex.ofReal_exp]
    simp_rw [h1]
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.re_tsum (Complex.summable_ofReal.mpr hrhs_summ)]
    simp only [Complex.ofReal_re]
    congr 1
    symm
    rw [thetaIdeal, ← Equiv.tsum_eq (dualLatticeEquiv I)]
    refine tsum_congr fun z => ?_
    rw [basisQuadMatrix_quadForm]; rfl
  rw [hlhs_eq, hrhs_eq, hQ_det] at hP_re
  exact hP_re

/-- Multiplication by any unit `η : (𝓞 K)ˣ` leaves `thetaIdeal I` invariant under scaling `y`. -/
lemma thetaIdeal_unit_scale {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : InfinitePlace K → ℝ) (η : (𝓞 K)ˣ) :
    thetaIdeal I (fun w => (w (η : K)) ^ 2 * y w) = thetaIdeal I y := by
  let eη : ↥I.1 ≃ ↥I.1 :=
    { toFun := fun x => ⟨(η : K) * x.1, by
        have := (I.1 : Submodule (𝓞 K) K).smul_mem (η : 𝓞 K) x.2
        simpa [Algebra.smul_def] using this⟩
      invFun := fun x => ⟨((η⁻¹ : (𝓞 K)ˣ) : K) * x.1, by
        have := (I.1 : Submodule (𝓞 K) K).smul_mem ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) x.2
        simpa [Algebra.smul_def] using this⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (by
        dsimp only
        rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
          one_mul])
      right_inv := fun ⟨x, _⟩ => Subtype.ext (by
        dsimp only
        rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
          one_mul]) }
  unfold thetaIdeal
  conv_rhs => rw [← Equiv.tsum_eq eη]
  refine tsum_congr fun x => ?_
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  change (w.mult : ℝ) * ((w (η : K)) ^ 2 * y w) * (w x.1) ^ 2 =
    (w.mult : ℝ) * y w * (w ((η : K) * x.1)) ^ 2
  rw [map_mul, mul_pow]; ring

/-! ### Part 3: Dirichlet Unit-Cube Integration and `heckeWeakFEPair` -/

/-- Lift `u : {w : InfinitePlace K // w ≠ w₀} → ℝ` to `realSpace K` by placing `v` at `w₀`. -/
def unitCoord {K : Type*} [Field K] [NumberField K] (v : ℝ)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) : realSpace K :=
  fun w => if h : w = w₀ then v else u ⟨w, h⟩

/-- The open unit cube `(0, 1)^{w ≠ w₀}` in unit-logarithm coordinates. -/
def unitCube (K : Type*) [Field K] [NumberField K] :
    Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) :=
  Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1

lemma volume_unitCube : volume (unitCube K) = 1 := by
  rw [unitCube, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ioo]

/-- Normalization scale `(√|d_K| * N(I))⁻¹` of a fractional ideal `I`. -/
def scaleI {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ))⁻¹

lemma scaleI_pos {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    0 < scaleI I := by
  have hd : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hI : 0 < (FractionalIdeal.absNorm I.1 : ℝ) := by
    have hne : FractionalIdeal.absNorm I.1 ≠ 0 :=
      mt FractionalIdeal.absNorm_eq_zero_iff.mp (Units.ne_zero I)
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.1) hne.symm
  unfold scaleI; positivity

lemma scaleI_dualUnit {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    scaleI (dualUnit I) = (scaleI I)⁻¹ := by
  unfold scaleI
  rw [absNorm_dualUnit I, inv_inv]
  have hd : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hI : 0 < (FractionalIdeal.absNorm I.1 : ℝ) := by
    have hne : FractionalIdeal.absNorm I.1 ≠ 0 :=
      mt FractionalIdeal.absNorm_eq_zero_iff.mp (Units.ne_zero I)
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.1) hne.symm
  rw [mul_inv, inv_inv]
  field_simp [hI.ne', (Real.sqrt_pos.mpr hd).ne']
  rw [Real.sq_sqrt hd.le]

/-- Positive weights `y_w(I, t, u) = (scaleI I * t)^{2/n} * (expMapBasis (unitCoord 0 u) w)^2`. -/
def heckeY {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) (w : InfinitePlace K) : ℝ :=
  (scaleI I * t) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * (expMapBasis (unitCoord 0 u) w) ^ 2

lemma heckeY_pos {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {t : ℝ} (ht : 0 < t) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) (w : InfinitePlace K) :
    0 < heckeY I t u w :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos (scaleI_pos I) ht) _)
    (sq_pos_of_pos (expMapBasis_pos _ _))

/-- Product of all fundamental units `η_tot = ∏ i, fundSystem K i`. -/
def fundUnitProd (K : Type*) [Field K] [NumberField K] : (𝓞 K)ˣ :=
  ∏ i : {w : InfinitePlace K // w ≠ w₀}, fundSystem K (equivFinRank.symm i)

lemma expMapBasis_unitCoord_one_sub {K : Type*} [Field K] [NumberField K]
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) (w : InfinitePlace K) :
    expMapBasis (unitCoord 0 (fun i => 1 - u i)) w =
      w (fundUnitProd K : K) * (expMapBasis (unitCoord 0 u) w)⁻¹ := by
  have h1 := congr_fun (expMapBasis_apply' (unitCoord 0 (fun i => 1 - u i))) w
  have h2 := congr_fun (expMapBasis_apply' (unitCoord 0 u)) w
  simp only [unitCoord, ↓reduceDIte, Real.exp_zero, Pi.smul_apply, one_smul] at h1 h2
  rw [h1, h2]
  have hη : w (fundUnitProd K : K) =
      ∏ i : {w : InfinitePlace K // w ≠ w₀}, w (fundSystem K (equivFinRank.symm i) : K) := by
    unfold fundUnitProd
    change w ((algebraMap (𝓞 K) K) ((Units.coeHom (𝓞 K))
      (∏ i : {w : InfinitePlace K // w ≠ w₀}, fundSystem K (equivFinRank.symm i)))) = _
    rw [map_prod, map_prod, map_prod]
    rfl
  rw [hη, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : 0 < w (fundSystem K (equivFinRank.symm i) : K) :=
    pos_iff.mpr (by
      have hne : (fundSystem K (equivFinRank.symm i) : 𝓞 K) ≠ 0 := Units.ne_zero _
      exact (RingOfIntegers.coe_ne_zero_iff).mpr hne)
  simp only [i.2, ↓reduceDIte]
  rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one, Real.rpow_neg hpos.le]

lemma thetaIdeal_heckeY_inv {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    thetaIdeal I (heckeY I (1 / t) u) =
      t * thetaIdeal (dualUnit I) (heckeY (dualUnit I) t (fun i => 1 - u i)) := by
  have ht1 : 0 < 1 / t := one_div_pos.mpr ht
  rw [thetaIdeal_transform I (heckeY_pos I ht1 u)]
  have hprod : Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.1 : ℝ) *
      ∏ w : InfinitePlace K, (heckeY I (1 / t) u w) ^ ((w.mult : ℝ) / 2) = 1 / t := by
    have hpow_prod : (∏ w : InfinitePlace K, (heckeY I (1 / t) u w) ^ ((w.mult : ℝ) / 2)) =
        scaleI I * (1 / t) := by
      unfold heckeY
      have hsplit : ∀ w : InfinitePlace K,
          ((scaleI I * (1 / t)) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) *
            (expMapBasis (unitCoord 0 u) w) ^ 2) ^ ((w.mult : ℝ) / 2) =
          (scaleI I * (1 / t)) ^ ((w.mult : ℝ) / (Module.finrank ℚ K : ℝ)) *
            (expMapBasis (unitCoord 0 u) w) ^ w.mult := by
        intro w
        rw [Real.mul_rpow (Real.rpow_nonneg (mul_pos (scaleI_pos I) ht1).le _) (sq_nonneg _),
          ← Real.rpow_mul (mul_pos (scaleI_pos I) ht1).le,
          show (2 : ℝ) / (Module.finrank ℚ K : ℝ) * ((w.mult : ℝ) / 2) =
            (w.mult : ℝ) / (Module.finrank ℚ K : ℝ) by ring,
          ← Real.rpow_natCast (expMapBasis (unitCoord 0 u) w) 2,
          ← Real.rpow_mul (expMapBasis_pos _ _).le,
          show (2 : ℕ) * ((w.mult : ℝ) / 2) = (w.mult : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      have hunit : (∏ w : InfinitePlace K, (expMapBasis (unitCoord 0 u) w) ^ w.mult) = 1 := by
        rw [prod_expMapBasis_pow]; simp [unitCoord]
      rw [hunit, mul_one, ← Real.rpow_sum_of_pos (mul_pos (scaleI_pos I) ht1), ← Finset.sum_div]
      have hsum : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast sum_mult_eq (K := K)
      rw [hsum, div_self (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'),
        Real.rpow_one]
    rw [hpow_prod, ← mul_assoc, scaleI, mul_inv_cancel₀ (by
      have := scaleI_pos I; unfold scaleI at this; exact (inv_pos.mp this).ne'), one_mul]
  rw [hprod, one_div, inv_inv]
  congr 1
  let ηinv : (𝓞 K)ˣ := (fundUnitProd K)⁻¹
  have hfun : (fun w => (heckeY I t⁻¹ u w)⁻¹) =
      fun w => (w (ηinv : K)) ^ 2 * heckeY (dualUnit I) t (fun i => 1 - u i) w := by
    ext w
    unfold heckeY
    rw [mul_inv, ← Real.inv_rpow (mul_pos (scaleI_pos I) (inv_pos.mpr ht)).le,
      mul_inv, inv_inv, ← scaleI_dualUnit I, expMapBasis_unitCoord_one_sub u w, mul_pow]
    have hη_pos : 0 < w (fundUnitProd K : K) :=
      pos_iff.mpr ((RingOfIntegers.coe_ne_zero_iff).mpr (Units.ne_zero _))
    have hη_inv : w (ηinv : K) = (w (fundUnitProd K : K))⁻¹ := by
      have h1 : w ((fundUnitProd K : K) * (ηinv : K)) = 1 := by
        have hmul : (fundUnitProd K : K) * (ηinv : K) = 1 := by
          rw [← map_mul, ← Units.val_mul]
          dsimp only [ηinv]
          rw [mul_inv_cancel, Units.val_one, map_one]
        rw [hmul, map_one]
      rw [map_mul] at h1
      exact eq_inv_of_mul_eq_one_right h1
    rw [hη_inv]
    field_simp [hη_pos.ne', (expMapBasis_pos _ _).ne']
  rw [hfun, thetaIdeal_unit_scale]

/-- Integrated Hecke theta function `heckeF I t = ∫ u ∈ (0, 1)^r, thetaIdeal I (heckeY I t u)`. -/
def heckeF {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℂ :=
  ((∫ u in unitCube K, thetaIdeal I (heckeY I t u) : ℝ) : ℂ)

/-- Uniform exponential tail bound for `thetaIdeal I (heckeY I t u) - 1` on `u ∈ [0, 1]^r`. -/
lemma exists_thetaIdeal_sub_one_bound {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ C > 0, ∃ α > 0, ∀ t ≥ (1 : ℝ), ∀ u ∈ unitCube K,
      0 ≤ thetaIdeal I (heckeY I t u) - 1 ∧
        thetaIdeal I (heckeY I t u) - 1 ≤
          C * Real.exp (-α * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ))) := by
  let S : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(0 : {w : InfinitePlace K // w ≠ w₀} → ℝ),
    fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  have hmin_w : ∀ w : InfinitePlace K, ∃ c > 0, ∀ u ∈ S,
      c ≤ (expMapBasis (unitCoord 0 u) w) ^ 2 := by
    intro w
    have hcont : Continuous fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ =>
        (expMapBasis (unitCoord 0 u) w) ^ 2 := by
      have hc0 : Continuous (unitCoord (K := K) 0) :=
        continuous_pi fun w' => by
          by_cases h : w' = w₀
          · simp [unitCoord, h]; exact continuous_const
          · simp [unitCoord, h]
            exact continuous_apply (⟨w', h⟩ : {w : InfinitePlace K // w ≠ w₀})
      exact ((continuous_apply w).comp ((continuous_expMapBasis K).comp hc0)).pow 2
    obtain ⟨u₀, hu₀, hmin⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
    exact ⟨(expMapBasis (unitCoord 0 u₀) w) ^ 2, sq_pos_of_pos (expMapBasis_pos _ _),
      fun u hu => hmin hu⟩
  choose cw hcw_pos hcw_le using hmin_w
  let cU : ℝ := (Finset.univ.image cw).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hcU_pos : 0 < cU := by
    have hmem := Finset.min'_mem (Finset.univ.image cw)
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
    dsimp only [cU]; rw [← hw]; exact hcw_pos w
  have hcU_le : ∀ u ∈ S, ∀ w : InfinitePlace K, cU ≤ (expMapBasis (unitCoord 0 u) w) ^ 2 := by
    intro u hu w
    exact (Finset.min'_le _ (cw w) (Finset.mem_image_of_mem cw (Finset.mem_univ w))).trans
      (hcw_le w u hu)
  obtain ⟨lam, hlam_pos, hlam_le⟩ :=
    exists_pos_lower_bound_of_posDef (basisQuadMatrix_posDef (idealBasis I) (fun _ => zero_lt_one))
  set γ : ℝ := Real.pi * (scaleI I) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * cU * lam
  have hγ_pos : 0 < γ := by
    have := scaleI_pos I; positivity
  have hsumm_half : Summable fun z : Fin (Module.finrank ℚ K) → ℤ =>
      Real.exp (-(γ / 2) * ∑ i, (intVec z i) ^ 2) := by
    have hM : (Matrix.diagonal fun _ : Fin (Module.finrank ℚ K) => (γ / (2 * Real.pi))).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.diagonal_transpose])
        fun v hv => ?_
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_trivial]
      exact Finset.sum_pos' (fun i _ => by
        have hpos : 0 < γ / (2 * Real.pi) := by positivity
        nlinarith [mul_self_nonneg (v i)])
        ⟨i₀, Finset.mem_univ _, by
          have hpos : 0 < γ / (2 * Real.pi) := by positivity
          have hv2 : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
          nlinarith⟩
    refine (summable_exp_neg_pi_quadForm_shift hM 0).congr fun z => ?_
    congr 1
    simp only [quadForm, dotProduct, Matrix.mulVec_diagonal, sub_zero, sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  set C : ℝ := (∑' z : Fin (Module.finrank ℚ K) → ℤ,
      Real.exp (-(γ / 2) * ∑ i, (intVec z i) ^ 2)) + 1
  refine ⟨C, by
    have hnn : 0 ≤ ∑' z : Fin (Module.finrank ℚ K) → ℤ,
        Real.exp (-(γ / 2) * ∑ i, (intVec z i) ^ 2) :=
      tsum_nonneg fun _ => Real.exp_nonneg _
    linarith,
    γ / 2, by positivity, fun t ht u hu => ?_⟩
  have huS : u ∈ S := fun i _ => Set.Ioo_subset_Icc_self (hu i (Set.mem_univ i))
  have ht_pos : 0 < t := by linarith
  have hQ_pos := basisQuadMatrix_posDef (idealBasis I) (heckeY_pos I ht_pos u)
  have hsumm_t : Summable fun z : Fin (Module.finrank ℚ K) → ℤ =>
      Real.exp (-Real.pi *
        quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z)) := by
    simpa [sub_zero] using summable_exp_neg_pi_quadForm_shift hQ_pos 0
  have htheta_eq : thetaIdeal I (heckeY I t u) =
      ∑' z : Fin (Module.finrank ℚ K) → ℤ,
        Real.exp (-Real.pi *
          quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z)) := by
    rw [thetaIdeal, ← Equiv.tsum_eq (idealLatticeEquiv I)]
    refine tsum_congr fun z => ?_
    rw [basisQuadMatrix_quadForm]; rfl
  have hzero_term : Real.exp (-Real.pi *
      quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec 0)) = 1 := by
    have h0 : intVec (0 : Fin (Module.finrank ℚ K) → ℤ) = 0 := by ext i; simp [intVec]
    simp [h0, quadForm]
  have hsub_eq : thetaIdeal I (heckeY I t u) - 1 =
      ∑' z : Fin (Module.finrank ℚ K) → ℤ,
        if z = 0 then 0 else
          Real.exp (-Real.pi *
            quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z)) := by
    rw [htheta_eq, ← hzero_term]
    have hsplit := hsumm_t.tsum_eq_add_tsum_ite (0 : Fin (Module.finrank ℚ K) → ℤ)
    linarith
  rw [hsub_eq]
  constructor
  · exact tsum_nonneg fun z => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _]
  · have htn_ge1 : (1 : ℝ) ≤ t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) :=
      Real.one_le_rpow ht (by positivity)
    have hpt : ∀ z : Fin (Module.finrank ℚ K) → ℤ,
        (if z = 0 then (0 : ℝ) else
          Real.exp (-Real.pi *
            quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z))) ≤
        Real.exp (-(γ / 2) * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ))) *
          Real.exp (-(γ / 2) * ∑ i, (intVec z i) ^ 2) := by
      intro z
      split_ifs with hz
      · positivity
      · rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hnz : (1 : ℝ) ≤ ∑ i, (intVec z i) ^ 2 := by
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
          have h1 : (1 : ℝ) ≤ (intVec z i₀) ^ 2 := by
            have : (1 : ℤ) ≤ |z i₀| := Int.one_le_abs hi₀
            have : (1 : ℝ) ≤ |(z i₀ : ℝ)| := by exact_mod_cast this
            simpa [intVec, sq_abs] using pow_le_pow_left₀ zero_le_one this 2
          exact h1.trans (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
        have hq_ge : (scaleI I * t) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * cU *
            quadForm (basisQuadMatrix (idealBasis I) (fun _ => 1)) (intVec z) ≤
            quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z) := by
          rw [basisQuadMatrix_quadForm, basisQuadMatrix_quadForm, Finset.mul_sum]
          refine Finset.sum_le_sum fun w _ => ?_
          unfold heckeY
          have h1 := hcU_le u huS w
          have h2 : 0 ≤ (scaleI I * t) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) :=
            Real.rpow_nonneg (mul_pos (scaleI_pos I) ht_pos).le _
          have h3 : 0 ≤ (w.mult : ℝ) * (w (∑ j, (z j : ℚ) • idealBasis I j)) ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h1 h2,
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h3]
        have hq0 := hlam_le (intVec z)
        have hmul_rpow : (scaleI I * t) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) =
            (scaleI I) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) *
              t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) :=
          Real.mul_rpow (scaleI_pos I).le ht_pos.le
        have hmain : γ * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * (∑ i, (intVec z i) ^ 2) ≤
            Real.pi * quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z) := by
          have hstep1 : γ * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * (∑ i, (intVec z i) ^ 2) =
              Real.pi * ((scaleI I * t) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * cU) *
                (lam * ∑ i, (intVec z i) ^ 2) := by
            rw [hmul_rpow]; dsimp only [γ]; ring
          rw [hstep1]
          have hnn : 0 ≤ Real.pi * ((scaleI I * t) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * cU) :=
            mul_nonneg Real.pi_pos.le (mul_nonneg
              (Real.rpow_nonneg (mul_pos (scaleI_pos I) ht_pos).le _) hcU_pos.le)
          have hstep2 := mul_le_mul_of_nonneg_left hq0 hnn
          nlinarith [Real.pi_pos, hq_ge]
        have hsplit_half : (γ / 2) * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) +
            (γ / 2) * (∑ i, (intVec z i) ^ 2) ≤
            γ * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * (∑ i, (intVec z i) ^ 2) := by
          have h1 : t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) ≤
              t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * (∑ i, (intVec z i) ^ 2) :=
            le_mul_of_one_le_right (by positivity) hnz
          have h2 : ∑ i, (intVec z i) ^ 2 ≤
              t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * (∑ i, (intVec z i) ^ 2) :=
            le_mul_of_one_le_left (by positivity) htn_ge1
          nlinarith
        linarith
    have hsumm_lhs : Summable fun z : Fin (Module.finrank ℚ K) → ℤ =>
        if z = 0 then (0 : ℝ) else
          Real.exp (-Real.pi *
            quadForm (basisQuadMatrix (idealBasis I) (heckeY I t u)) (intVec z)) :=
      Summable.of_nonneg_of_le (fun z => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
        hpt (hsumm_half.mul_left _)
    have hle := Summable.tsum_le_tsum hpt hsumm_lhs (hsumm_half.mul_left _)
    rw [tsum_mul_left] at hle
    have hexp_nn : 0 ≤ Real.exp (-(γ / 2) * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ))) :=
      Real.exp_nonneg _
    have hC_ge : (∑' z : Fin (Module.finrank ℚ K) → ℤ,
        Real.exp (-(γ / 2) * ∑ i, (intVec z i) ^ 2)) ≤ C := by dsimp only [C]; linarith
    calc _ ≤ Real.exp (-(γ / 2) * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ))) *
              ∑' z : Fin (Module.finrank ℚ K) → ℤ,
                Real.exp (-(γ / 2) * ∑ i, (intVec z i) ^ 2) := hle
      _ ≤ C * Real.exp (-(γ / 2) * t ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ))) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hC_ge hexp_nn

lemma continuousOn_thetaIdeal_heckeY {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ContinuousOn (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) =>
        thetaIdeal I (heckeY I p.1 p.2))
      (Set.Ioi 0 ×ˢ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
  let S : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hS_ne : S.Nonempty := ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  have hmin_w : ∀ w : InfinitePlace K, ∃ c > 0, ∀ u ∈ S,
      c ≤ (expMapBasis (unitCoord 0 u) w) ^ 2 := by
    intro w
    have hcont : Continuous fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ =>
        (expMapBasis (unitCoord 0 u) w) ^ 2 := by
      have hc0 : Continuous (unitCoord (K := K) 0) :=
        continuous_pi fun w' => by
          by_cases h : w' = w₀
          · simp [unitCoord, h]; exact continuous_const
          · simp [unitCoord, h]
            exact continuous_apply (⟨w', h⟩ : {w : InfinitePlace K // w ≠ w₀})
      exact ((continuous_apply w).comp ((continuous_expMapBasis K).comp hc0)).pow 2
    obtain ⟨u₀, _, hmin⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
    exact ⟨(expMapBasis (unitCoord 0 u₀) w) ^ 2, sq_pos_of_pos (expMapBasis_pos _ _),
      fun u hu => hmin hu⟩
  choose cw hcw_pos hcw_le using hmin_w
  let cU : ℝ := (Finset.univ.image cw).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hcU_pos : 0 < cU := by
    have hmem := Finset.min'_mem (Finset.univ.image cw)
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
    dsimp only [cU]; rw [← hw]; exact hcw_pos w
  have hcU_le : ∀ u ∈ S, ∀ w : InfinitePlace K, cU ≤ (expMapBasis (unitCoord 0 u) w) ^ 2 :=
    fun u hu w => (Finset.min'_le _ (cw w) (Finset.mem_image_of_mem cw (Finset.mem_univ w))).trans
      (hcw_le w u hu)
  intro p hp
  rcases hp with ⟨hp1, hp2⟩
  set t₀ : ℝ := p.1 / 2
  have ht₀_pos : 0 < t₀ := half_pos hp1
  let U : Set (ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ)) := Set.Ici t₀ ×ˢ S
  have hp1' : 0 < p.1 := hp1
  have hU_mem : U ∈ 𝓝[Set.Ioi 0 ×ˢ S] p := by
    have h1 : Set.Ioi t₀ ∈ 𝓝 p.1 :=
      isOpen_Ioi.mem_nhds (show t₀ < p.1 by dsimp only [t₀]; linarith)
    have h2 : Set.Ioi t₀ ×ˢ Set.univ ∈ 𝓝 p := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod h1 Filter.univ_mem
    refine Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds h2) self_mem_nhdsWithin) ?_
    rintro ⟨t, u⟩ ⟨⟨ht_gt, _⟩, ⟨_, huS⟩⟩
    exact ⟨ht_gt.le, huS⟩
  have hcont_U : ContinuousOn (fun q : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) =>
      thetaIdeal I (heckeY I q.1 q.2)) U := by
    have hQ0_pos := basisQuadMatrix_posDef (idealBasis I)
      (fun _ => mul_pos (Real.rpow_pos_of_pos (mul_pos (scaleI_pos I) ht₀_pos)
        ((2 : ℝ) / (Module.finrank ℚ K : ℝ))) hcU_pos)
    have hM_summ : Summable fun z : Fin (Module.finrank ℚ K) → ℤ =>
        Real.exp (-Real.pi * quadForm (basisQuadMatrix (idealBasis I)
          (fun _ => (scaleI I * t₀) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * cU)) (intVec z)) := by
      simpa [sub_zero] using summable_exp_neg_pi_quadForm_shift hQ0_pos 0
    have heq : Set.EqOn (fun q : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) =>
          thetaIdeal I (heckeY I q.1 q.2))
        (fun q => ∑' z : Fin (Module.finrank ℚ K) → ℤ,
          Real.exp (-Real.pi *
            quadForm (basisQuadMatrix (idealBasis I) (heckeY I q.1 q.2)) (intVec z))) U := by
      intro q _
      dsimp only
      rw [thetaIdeal, ← Equiv.tsum_eq (idealLatticeEquiv I)]
      refine tsum_congr fun z => ?_
      rw [basisQuadMatrix_quadForm]; rfl
    refine ContinuousOn.congr ?_ heq
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont_z : ∀ z : Fin (Module.finrank ℚ K) → ℤ,
        Continuous fun q : U => Real.exp (-Real.pi *
          quadForm (basisQuadMatrix (idealBasis I) (heckeY I q.1.1 q.1.2)) (intVec z)) := by
      intro z
      refine Real.continuous_exp.comp (continuous_const.mul ?_)
      have hterm : (fun q : U =>
          quadForm (basisQuadMatrix (idealBasis I) (heckeY I q.1.1 q.1.2)) (intVec z)) =
          fun q : U => ∑ w : InfinitePlace K,
            (w.mult : ℝ) * heckeY I q.1.1 q.1.2 w * (w (∑ j, (z j : ℚ) • idealBasis I j)) ^ 2 := by
        ext q; exact basisQuadMatrix_quadForm (idealBasis I) (heckeY I q.1.1 q.1.2) z
      rw [hterm]
      refine continuous_finsetSum _ fun w _ => ?_
      have hc0 : Continuous fun q : U => unitCoord (K := K) 0 q.1.2 :=
        continuous_pi fun w' => by
          by_cases h : w' = w₀
          · simp [unitCoord, h]; exact continuous_const
          · simp [unitCoord, h]
            exact (continuous_apply (⟨w', h⟩ : {w : InfinitePlace K // w ≠ w₀})).comp
              (continuous_snd.comp continuous_subtype_val)
      have hc_t : Continuous fun q : U =>
          (scaleI I * q.1.1) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) :=
        Continuous.rpow_const
          (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
          (fun q => Or.inl (mul_pos (scaleI_pos I) (ht₀_pos.trans_le q.2.1)).ne')
      have hc_u : Continuous fun q : U => (expMapBasis (unitCoord 0 q.1.2) w) ^ 2 :=
        ((continuous_apply w).comp ((continuous_expMapBasis K).comp hc0)).pow 2
      exact (continuous_const.mul (hc_t.mul hc_u)).mul continuous_const
    refine continuous_tsum hcont_z hM_summ (fun z ⟨q, hq⟩ => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.mpr ?_
      refine mul_le_mul_of_nonpos_left ?_ (by linarith [Real.pi_pos])
      rw [basisQuadMatrix_quadForm, basisQuadMatrix_quadForm]
      refine Finset.sum_le_sum fun w _ => ?_
      unfold heckeY
      have h1 : (scaleI I * t₀) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) ≤
          (scaleI I * q.1) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) :=
        Real.rpow_le_rpow (mul_pos (scaleI_pos I) ht₀_pos).le
          (mul_le_mul_of_nonneg_left hq.1 (scaleI_pos I).le) (by positivity)
      have h2 : cU ≤ (expMapBasis (unitCoord 0 q.2) w) ^ 2 := hcU_le q.2 hq.2 w
      have h3 : (scaleI I * t₀) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) * cU ≤
          (scaleI I * q.1) ^ ((2 : ℝ) / (Module.finrank ℚ K : ℝ)) *
            (expMapBasis (unitCoord 0 q.2) w) ^ 2 :=
        mul_le_mul h1 h2 hcU_pos.le (Real.rpow_nonneg (mul_pos (scaleI_pos I)
          (ht₀_pos.trans_le hq.1)).le _)
      have h4 : 0 ≤ (w.mult : ℝ) * (w (∑ j, (z j : ℚ) • idealBasis I j)) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h3 h4]
  exact ContinuousWithinAt.mono_of_mem_nhdsWithin
    (hcont_U p ⟨show t₀ ≤ p.1 by dsimp only [t₀]; linarith, hp2⟩) hU_mem

private lemma continuousOn_prod_snd_slice {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {F : α × β → γ} {s : Set α} {t : Set β} (hF : ContinuousOn F (s ×ˢ t))
    {a : α} (ha : a ∈ s) : ContinuousOn (fun b => F (a, b)) t :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hb => ⟨ha, hb⟩

private lemma continuousOn_prod_fst_slice {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {F : α × β → γ} {s : Set α} {t : Set β} (hF : ContinuousOn F (s ×ˢ t))
    {b : β} (hb : b ∈ t) : ContinuousOn (fun a => F (a, b)) s :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ha => ⟨ha, hb⟩

lemma continuousOn_thetaIdeal_heckeY_u {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ => thetaIdeal I (heckeY I t u))
      (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) :=
  continuousOn_prod_snd_slice (F := fun p => thetaIdeal I (heckeY I p.1 p.2))
    (continuousOn_thetaIdeal_heckeY I) ht

lemma integrableOn_thetaIdeal_heckeY {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => thetaIdeal I (heckeY I t u)) (unitCube K) :=
  ((continuousOn_thetaIdeal_heckeY_u I ht).integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
    fun _u hu i _ => Set.Ioo_subset_Icc_self (hu i (Set.mem_univ i))

lemma integrableOn_const_unitCube {K : Type*} [Field K] [NumberField K] (c : ℝ) :
    IntegrableOn (fun _ : {w : InfinitePlace K // w ≠ w₀} → ℝ => c) (unitCube K) :=
  MeasureTheory.integrableOn_const (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top)

lemma continuousOn_heckeF {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ContinuousOn (heckeF I) (Set.Ioi 0) := by
  have hre : ContinuousOn (fun t : ℝ => ∫ u in unitCube K, thetaIdeal I (heckeY I t u))
      (Set.Ioi 0) := by
    let S : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
    have hS_comp : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
    intro t ht
    have hcomp_K : IsCompact (Set.Icc (t / 2) (t + 1) ×ˢ S) := isCompact_Icc.prod hS_comp
    have ht0 : 0 < t := ht
    have hsub : Set.Icc (t / 2) (t + 1) ×ˢ S ⊆ Set.Ioi 0 ×ˢ S := by
      rintro ⟨s, u⟩ ⟨hs, hu⟩
      have hs1 : t / 2 ≤ s := hs.1
      exact ⟨show 0 < s by linarith, hu⟩
    obtain ⟨M, hM⟩ := hcomp_K.exists_bound_of_continuousOn
      ((continuousOn_thetaIdeal_heckeY I).mono hsub)
    have hcont_at : ContinuousAt (fun s => ∫ u in unitCube K, thetaIdeal I (heckeY I s u)) t := by
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
      · filter_upwards [isOpen_Ioo.mem_nhds ⟨half_lt_self ht, lt_add_one t⟩] with s hs
        have hs_pos : 0 < s := by have hs1 : t / 2 < s := hs.1; linarith
        exact (integrableOn_thetaIdeal_heckeY I hs_pos).aestronglyMeasurable
      · filter_upwards [isOpen_Ioo.mem_nhds ⟨half_lt_self ht, lt_add_one t⟩] with s hs
        filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
          with u hu
        exact hM (s, u)
          ⟨⟨hs.1.le, hs.2.le⟩, fun i _ => Set.Ioo_subset_Icc_self (hu i (Set.mem_univ i))⟩
      · exact integrableOn_const_unitCube M
      · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
          with u hu
        have huS : u ∈ S := fun i _ => Set.Ioo_subset_Icc_self (hu i (Set.mem_univ i))
        have hc : ContinuousOn (fun s => thetaIdeal I (heckeY I s u)) (Set.Ioi 0) :=
          continuousOn_prod_fst_slice (F := fun p => thetaIdeal I (heckeY I p.1 p.2))
            (continuousOn_thetaIdeal_heckeY I) huS
        exact (hc t ht).continuousAt (isOpen_Ioi.mem_nhds ht)
    exact hcont_at.continuousWithinAt
  exact Complex.continuous_ofReal.comp_continuousOn hre

lemma heckeF_inv {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t) :
    heckeF I (1 / t) = (t : ℂ) * heckeF (dualUnit I) t := by
  unfold heckeF
  rw [← Complex.ofReal_mul]
  congr 1
  have hcongr : (∫ u in unitCube K, thetaIdeal I (heckeY I (1 / t) u)) =
      t * ∫ u in unitCube K,
        thetaIdeal (dualUnit I) (heckeY (dualUnit I) t (fun i => 1 - u i)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u _ => ?_
    exact thetaIdeal_heckeY_inv I ht u
  rw [hcongr]
  congr 1
  -- Measure-preserving involution `u ↦ (fun i => 1 - u i)` on `unitCube K`.
  let φ : ({w : InfinitePlace K // w ≠ w₀} → ℝ) → ({w : InfinitePlace K // w ≠ w₀} → ℝ) :=
    fun u i => 1 - u i
  have hmp : MeasurePreserving φ volume volume := by
    have h1 : ∀ i : {w : InfinitePlace K // w ≠ w₀},
        MeasurePreserving (fun x : ℝ => 1 - x) volume volume := by
      intro _
      have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hadd := MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)
      have hcomp : MeasurePreserving ((fun x : ℝ => 1 + x) ∘ Neg.neg) volume volume :=
        hadd.comp hneg
      convert hcomp using 1
      ext x; simp [sub_eq_add_neg]
    exact MeasureTheory.measurePreserving_pi _ _ fun i => h1 i
  have hpre : φ ⁻¹' unitCube K = unitCube K := by
    ext u
    simp only [Set.mem_preimage, unitCube, Set.mem_univ_pi, Set.mem_Ioo, φ]
    refine forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hmeas : MeasurableEmbedding φ := by
    refine ⟨fun u₁ u₂ h => ?_, ?_, fun s hs => ?_⟩
    · ext i; have := congr_fun h i; dsimp only [φ] at this; linarith
    · exact (continuous_pi fun i => continuous_const.sub (continuous_apply i)).measurable
    · have hinvol : φ ∘ φ = id := by ext u i; simp [φ]
      have himg : φ '' s = φ ⁻¹' s := by
        ext u; constructor
        · rintro ⟨v, hv, rfl⟩; simpa [φ] using hv
        · intro hu; exact ⟨φ u, hu, by ext i; simp [φ]⟩
      rw [himg]
      exact (continuous_pi fun i => continuous_const.sub (continuous_apply i)).measurable hs
  conv_lhs => rw [← hpre]
  exact hmp.setIntegral_preimage_emb hmeas
    (fun u => thetaIdeal (dualUnit I) (heckeY (dualUnit I) t u)) (unitCube K)

lemma heckeF_sub_one_isBigO_rpow {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (r : ℝ) :
    (fun t : ℝ => heckeF I t - 1) =O[atTop] (· ^ r) := by
  obtain ⟨C, hC, α, hα, hbound⟩ := exists_thetaIdeal_sub_one_bound I
  set p : ℝ := (2 : ℝ) / (Module.finrank ℚ K : ℝ)
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp : 0 < p := by positivity
  have hdec : (fun t : ℝ => Real.exp (-α * t ^ p)) =O[atTop] (fun t : ℝ => t ^ r) := by
    have h0 := isLittleO_rpow_exp_atTop (-r / p)
    have hcomp := h0.comp_tendsto (Filter.tendsto_id.const_mul_atTop hα)
    have hbd_y : ∀ᶠ y : ℝ in atTop, y ^ (-r / p) ≤ α ^ (r / p) * Real.exp (α * y) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        hcomp.bound (by norm_num : (0 : ℝ) < 1)] with y hy h1
      have hy_pos : 0 < y := by linarith
      simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (Real.exp_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg (mul_pos hα hy_pos).le _)] at h1
      rw [Real.mul_rpow hα.le hy_pos.le] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hα.le (r / p))
      rw [← mul_assoc, ← Real.rpow_add hα, show r / p + -r / p = 0 by ring, Real.rpow_zero,
        one_mul] at hmul
      exact hmul
    have ht_pow : Tendsto (fun t : ℝ => t ^ p) atTop atTop := tendsto_rpow_atTop hp
    refine Asymptotics.IsBigO.of_bound (α ^ (r / p)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht_pow.eventually hbd_y] with t ht h1
    have ht_pos : 0 < t := by linarith
    have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    have hexp : Real.exp (-α * t ^ p) = (Real.exp (α * t ^ p))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    have hpow_eq : (t ^ p) ^ (-r / p) = (t ^ r)⁻¹ := by
      rw [← Real.rpow_mul ht_pos.le, ← Real.rpow_neg ht_pos.le]
      congr 1; field_simp [hp.ne']
    rw [hpow_eq] at h1
    rw [hexp, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos ht_pos r).le
    rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos ht_pos r).ne'] at h2
    calc (1 : ℝ) ≤ α ^ (r / p) * Real.exp (α * t ^ p) * t ^ r := h2
      _ = Real.exp (α * t ^ p) * (α ^ (r / p) * t ^ r) := by ring
  have hle_exp : (fun t : ℝ => heckeF I t - 1) =O[atTop] (fun t : ℝ => Real.exp (-α * t ^ p)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hsub_int : heckeF I t - 1 =
        ((∫ u in unitCube K, (thetaIdeal I (heckeY I t u) - 1) : ℝ) : ℂ) := by
      unfold heckeF
      have h1 : (1 : ℂ) = ((∫ _u in unitCube K, (1 : ℝ) : ℝ) : ℂ) := by
        simp [Measure.real_def, volume_unitCube]
      rw [h1, ← Complex.ofReal_sub]
      congr 1
      have ht_pos : 0 < t := by linarith
      exact (MeasureTheory.integral_sub (integrableOn_thetaIdeal_heckeY I ht_pos)
        (integrableOn_const_unitCube (K := K) 1)).symm
    rw [hsub_int, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    have hnn : 0 ≤ ∫ u in unitCube K, (thetaIdeal I (heckeY I t u) - 1) :=
      MeasureTheory.setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
        fun u hu => (hbound t ht u hu).1
    rw [abs_of_nonneg hnn]
    have ht_pos : 0 < t := by linarith
    have hint_diff : IntegrableOn (fun u => thetaIdeal I (heckeY I t u) - 1) (unitCube K) :=
      (integrableOn_thetaIdeal_heckeY I ht_pos).sub (integrableOn_const_unitCube (K := K) 1)
    have hint_c : IntegrableOn (fun _ : {w : InfinitePlace K // w ≠ w₀} → ℝ =>
        C * Real.exp (-α * t ^ p)) (unitCube K) :=
      integrableOn_const_unitCube (K := K) (C * Real.exp (-α * t ^ p))
    have hle := MeasureTheory.setIntegral_mono_on hint_diff hint_c
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u hu => (hbound t ht u hu).2
    simpa [Measure.real_def, volume_unitCube] using hle
  exact hle_exp.trans hdec

/-! ### Part 4: Class-Group Sum and `heckeWeakFEPair` -/

/-- Canonical representative in `(FractionalIdeal (𝓞 K)⁰ K)ˣ` for each ideal class `c`. -/
lemma classGroup_mk_surjective (K : Type*) [Field K] [NumberField K] :
    Function.Surjective (ClassGroup.mk (R := 𝓞 K) K) := by
  intro c
  rcases QuotientGroup.mk'_surjective _ c with ⟨I, rfl⟩
  refine ⟨Units.map
    (FractionalIdeal.canonicalEquiv (𝓞 K)⁰ (FractionRing (𝓞 K)) K).toMonoidHom I, ?_⟩
  rw [ClassGroup.mk_def]
  congr 1
  ext1
  simp [FractionalIdeal.canonicalEquiv_canonicalEquiv]

def classRep {K : Type*} [Field K] [NumberField K] (c : ClassGroup (𝓞 K)) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (classGroup_mk_surjective K c).choose

lemma classRep_mk {K : Type*} [Field K] [NumberField K] (c : ClassGroup (𝓞 K)) :
    ClassGroup.mk K (classRep c) = c :=
  (classGroup_mk_surjective K c).choose_spec

/-- Class-group summed Hecke theta function `F(t) = ∑_c heckeF (classRep c) t`. -/
def heckeSumF (K : Type*) [Field K] [NumberField K] (t : ℝ) : ℂ :=
  ∑ c : ClassGroup (𝓞 K), heckeF (classRep c) t

/-- Dual class-group summed Hecke theta function `G(t) = ∑_c heckeF (dualUnit (classRep c)) t`. -/
def heckeSumG (K : Type*) [Field K] [NumberField K] (t : ℝ) : ℂ :=
  ∑ c : ClassGroup (𝓞 K), heckeF (dualUnit (classRep c)) t

/-- `WeakFEPair` (`k = 1`, `ε = 1`, `f₀ = g₀ = classNumber K`) for `ζ_K`. -/
def heckeWeakFEPair (K : Type*) [Field K] [NumberField K] : WeakFEPair ℂ where
  f := heckeSumF K
  g := heckeSumG K
  k := 1
  ε := 1
  f₀ := (NumberField.classNumber K : ℂ)
  g₀ := (NumberField.classNumber K : ℂ)
  hf_int := (continuousOn_finsetSum _ fun c _ =>
    continuousOn_heckeF (classRep (K := K) c)).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_finsetSum _ fun c _ =>
    continuousOn_heckeF (dualUnit (classRep (K := K) c))).locallyIntegrableOn measurableSet_Ioi
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq := fun t ht => by
    simp only [heckeSumF, heckeSumG, Real.rpow_one, one_mul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => heckeF_inv (classRep (K := K) c) ht
  hf_top := fun r => by
    have hsub : (fun t => heckeSumF K t - (NumberField.classNumber K : ℂ)) =
        ∑ c : ClassGroup (𝓞 K), fun t => heckeF (classRep (K := K) c) t - 1 := by
      ext t
      simp only [heckeSumF, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, NumberField.classNumber]
    rw [hsub]
    exact Asymptotics.IsBigO.sum fun c _ => heckeF_sub_one_isBigO_rpow (classRep (K := K) c) r
  hg_top := fun r => by
    have hsub : (fun t => heckeSumG K t - (NumberField.classNumber K : ℂ)) =
        ∑ c : ClassGroup (𝓞 K), fun t => heckeF (dualUnit (classRep (K := K) c)) t - 1 := by
      ext t
      simp only [heckeSumG, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, NumberField.classNumber]
    rw [hsub]
    exact Asymptotics.IsBigO.sum fun c _ =>
      heckeF_sub_one_isBigO_rpow (dualUnit (classRep (K := K) c)) r

/-- Uniform bound on the entire Mellin transform `(heckeWeakFEPair K).Λ₀` on the vertical strip
`-1/2 ≤ Re s ≤ 3/2`. -/
theorem norm_heckeWeakFEPair_Λ₀_le_of_strip (K : Type*) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      ‖(heckeWeakFEPair K).Λ₀ s‖ ≤ M := by
  let P := heckeWeakFEPair K
  have h1 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ)) * ‖P.f_modif t‖) (Set.Ioi 0) := by
    have hm := (P.isStrongFEPair_toStrongFEPair.hasMellin (-(1 / 2 : ℂ))).1
    refine Integrable.congr hm.norm
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    change t ^ ((-(1 / 2 : ℂ) - 1).re) * ‖P.f_modif t‖ = _
    congr 2; norm_num
  have h2 : IntegrableOn (fun t : ℝ => t ^ (1 / 2 : ℝ) * ‖P.f_modif t‖) (Set.Ioi 0) := by
    have hm := (P.isStrongFEPair_toStrongFEPair.hasMellin (3 / 2 : ℂ)).1
    refine Integrable.congr hm.norm
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    change t ^ (((3 / 2 : ℂ) - 1).re) * ‖P.f_modif t‖ = _
    congr 2; norm_num
  refine ⟨∫ t in Set.Ioi 0, (t ^ (-(3 / 2 : ℝ)) * ‖P.f_modif t‖ +
      t ^ (1 / 2 : ℝ) * ‖P.f_modif t‖),
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht => add_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))
      (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)),
    fun s hs1 hs2 => ?_⟩
  change ‖mellin P.f_modif s‖ ≤ _
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  refine MeasureTheory.setIntegral_mono_on (P.isStrongFEPair_toStrongFEPair.hasMellin s).1.norm
    (h1.add h2) measurableSet_Ioi fun t ht => ?_
  simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
    Complex.one_re]
  have hpow : t ^ (s.re - 1) ≤ t ^ (-(3 / 2 : ℝ)) + t ^ (1 / 2 : ℝ) := by
    by_cases ht1 : t ≤ 1
    · have hle : t ^ (s.re - 1) ≤ t ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
      linarith [Real.rpow_nonneg ht.le (1 / 2 : ℝ)]
    · push Not at ht1
      have hle : t ^ (s.re - 1) ≤ t ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      linarith [Real.rpow_nonneg ht.le (-(3 / 2 : ℝ))]
  nlinarith [norm_nonneg (P.f_modif t)]

end

end ArtinLayerB

