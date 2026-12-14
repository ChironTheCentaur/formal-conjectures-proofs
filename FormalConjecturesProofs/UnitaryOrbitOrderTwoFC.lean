/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Unitary-orbit distance under finite matrix amplification: Order two (Marcoux–Zhang Theorem 5.3)

Proves `UnitaryOrbitAmplification.unitary_orbit_amplification.variants.order_two`:
for any positive integer $k$ and any two normal $2 \times 2$ complex matrices $A, B$,
$$\operatorname{orbitDist}(\operatorname{amplify} k \, A, \operatorname{amplify} k \, B) =
  \operatorname{orbitDist}(A, B).$$
-/

@[expose] public section

namespace UnitaryOrbitAmplification

open scoped Matrix Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator-norm distance from $A$ to the unitary similarity orbit of $B$. -/
noncomputable def orbitDist (A B : Mat ι) : ℝ :=
  ⨅ U : Matrix.unitaryGroup ι ℂ, ‖A - star (U : Mat ι) * B * (U : Mat ι)‖

theorem orbitDist_le (A B : Mat ι) (U : Matrix.unitaryGroup ι ℂ) :
    orbitDist A B ≤ ‖A - star (U : Mat ι) * B * (U : Mat ι)‖ :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ U

/-- Conjugating both matrices independently gives the same distance between unitary orbits. -/
theorem orbitDist_eq_iInf_orbits (A B : Mat ι) :
    orbitDist A B = ⨅ P : Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ,
      ‖star (P.1 : Mat ι) * A * P.1 - star (P.2 : Mat ι) * B * P.2‖ := by
  let conj := Unitary.conjStarAlgAut ℂ (Mat ι)
  change orbitDist A B = ⨅ P : Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ,
    ‖(conj P.1).symm A - (conj P.2).symm B‖
  apply le_antisymm
  · refine le_ciInf fun ⟨U, V⟩ ↦ ?_
    calc
      orbitDist A B ≤ ‖A - (conj (V * star U)).symm B‖ := orbitDist_le _ _ _
      _ = ‖conj U ((conj U).symm A - (conj V).symm B)‖ := by
        rw [map_sub, StarAlgEquiv.apply_symm_apply]
        simp only [conj, Unitary.conjStarAlgAut_symm, star_mul, star_star,
          Unitary.conjStarAlgAut_mul_apply]
      _ = _ := StarAlgEquiv.norm_map _ _
  · refine le_ciInf fun V ↦ ?_
    have h := ciInf_le (f := fun P : Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ ↦
      ‖(conj P.1).symm A - (conj P.2).symm B‖)
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (1, V)
    simpa only [conj, Unitary.conjStarAlgAut_symm_apply, OneMemClass.coe_one,
      star_one, one_mul, mul_one] using h

/-- The distance between two unitary orbits is symmetric. -/
theorem orbitDist_comm (A B : Mat ι) : orbitDist A B = orbitDist B A := by
  rw [orbitDist_eq_iInf_orbits, orbitDist_eq_iInf_orbits B A]
  exact (Equiv.prodComm _ _).iInf_congr fun ⟨_, _⟩ ↦ norm_sub_rev _ _

/-- Repeating a matrix in $k$ diagonal blocks as a unital star-algebra homomorphism. -/
def amplify (k : ℕ) : Mat ι →⋆ₐ[ℂ] Mat (ι × Fin k) where
  toRingHom := (Matrix.blockDiagonalRingHom ι (Fin k) ℂ).comp (Pi.constRingHom (Fin k) (Mat ι))
  commutes' z :=
    (congrArg Matrix.blockDiagonal
        (funext fun _ : Fin k ↦ Algebra.algebraMap_eq_smul_one z)).trans
      ((Matrix.blockDiagonal_smul z (1 : Fin k → Mat ι)).trans
        ((congrArg (z • ·) Matrix.blockDiagonal_one).trans
          (Algebra.algebraMap_eq_smul_one z).symm))
  map_star' A := (Matrix.blockDiagonal_conjTranspose (fun _ : Fin k ↦ A)).symm

theorem amplify_injective (k : ℕ) [NeZero k] : Function.Injective (amplify (ι := ι) k) := by
  intro A B h
  change Matrix.blockDiagonal (fun _ : Fin k ↦ A) = Matrix.blockDiagonal (fun _ : Fin k ↦ B) at h
  exact congrFun (Matrix.blockDiagonal_injective h) 0

/-- Finite nonempty block repetition preserves the spectral norm. -/
theorem norm_amplify (k : ℕ) [NeZero k] (A : Mat ι) : ‖amplify k A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (amplify k) (amplify_injective k) A

/-- Repeating the same conjugating unitary gives an upper bound for the enlarged orbit distance. -/
theorem orbitDist_amplify_le (k : ℕ) [NeZero k] (A B : Mat ι) :
    orbitDist (amplify k A) (amplify k B) ≤ orbitDist A B := by
  refine le_ciInf fun U ↦ ?_
  let φ := amplify (ι := ι) k
  have hu : φ (U : Mat ι) ∈ Matrix.unitaryGroup (ι × Fin k) ℂ :=
    ⟨by simpa only [map_mul, map_star, map_one] using congrArg φ U.property.1,
      by simpa only [map_mul, map_star, map_one] using congrArg φ U.property.2⟩
  calc
    _ ≤ ‖φ A - star (φ (U : Mat ι)) * φ B * φ (U : Mat ι)‖ := orbitDist_le _ _ ⟨_, hu⟩
    _ = ‖φ (A - star (U : Mat ι) * B * (U : Mat ι))‖ := by rw [map_sub, map_mul, map_mul, map_star]
    _ = _ := norm_amplify k _

/-- A scalar matrix has a singleton unitary orbit. -/
theorem orbitDist_scalar (A : Mat ι) (z : ℂ) :
    orbitDist A (algebraMap ℂ (Mat ι) z) = ‖A - algebraMap ℂ (Mat ι) z‖ := by
  have h (U : Matrix.unitaryGroup ι ℂ) :
      star (U : Mat ι) * algebraMap ℂ (Mat ι) z * U = algebraMap ℂ (Mat ι) z := by
    rw [← Algebra.commutes z (star (U : Mat ι)), mul_assoc,
      Unitary.star_mul_self_of_mem U.property, mul_one]
  simp [orbitDist, h]

/-- Question 5.4 holds whenever the second matrix is scalar, for every first matrix. -/
theorem orbitDist_amplify_scalar (k : ℕ) [NeZero k] (A : Mat ι) (z : ℂ) :
    orbitDist (amplify k A) (amplify k (algebraMap ℂ (Mat ι) z)) =
      orbitDist A (algebraMap ℂ (Mat ι) z) := by
  have hz : amplify k (algebraMap ℂ (Mat ι) z) = algebraMap ℂ (Mat (ι × Fin k)) z :=
    (amplify (ι := ι) k).commutes z
  rw [hz, orbitDist_scalar, orbitDist_scalar, ← hz, ← map_sub, norm_amplify]

/-! ### Helper lemmas for Order Two -/

private lemma orbitDist_conj (A B : Mat ι) (U V : Matrix.unitaryGroup ι ℂ) :
    orbitDist (star (U : Mat ι) * A * (U : Mat ι)) (star (V : Mat ι) * B * (V : Mat ι)) =
      orbitDist A B := by
  rw [orbitDist_eq_iInf_orbits, orbitDist_eq_iInf_orbits A B]
  let e : Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ ≃
      Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ :=
    Equiv.prodCongr (Equiv.mulLeft U) (Equiv.mulLeft V)
  refine e.iInf_congr fun ⟨P, Q⟩ ↦ ?_
  simp only [e, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_mulLeft,
    Submonoid.coe_mul, star_mul, mul_assoc]

private lemma amplify_unitary (k : ℕ) (U : Matrix.unitaryGroup ι ℂ) :
    amplify k (U : Mat ι) ∈ Matrix.unitaryGroup (ι × Fin k) ℂ :=
  ⟨by simpa only [map_mul, map_star, map_one] using congrArg (amplify k) U.property.1,
   by simpa only [map_mul, map_star, map_one] using congrArg (amplify k) U.property.2⟩

/-- Every normal $2 \times 2$ complex matrix is unitarily diagonalizable. -/
private lemma exists_unitary_diagonal_of_isStarNormal_fin2 (A : Mat (Fin 2)) (hA : IsStarNormal A) :
    ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ) (d : Fin 2 → ℂ),
      star (U : Mat (Fin 2)) * A * U = Matrix.diagonal d := by
  set H₁ : Mat (Fin 2) := (1 / 2 : ℂ) • (A + star A)
  set H₂ : Mat (Fin 2) := (-Complex.I / 2 : ℂ) • (A - star A)
  have hH₁ : H₁.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    simp only [H₁, star_smul, star_add, star_star, star_div₀, star_one, star_ofNat, add_comm]
  have hH₂ : H₂.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    simp only [H₂, star_smul, star_sub, star_star, star_div₀, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg, star_ofNat]
    rw [← neg_sub A (star A), smul_neg, ← neg_smul, neg_div]
  have hA_eq : A = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcomm : H₁ * H₂ = H₂ * H₁ := by
    have hn : star A * A = A * star A := hA.star_comm_self.eq
    simp only [H₁, H₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hc : (1 / 2 : ℂ) * (-Complex.I / 2) = (-Complex.I / 2) * (1 / 2) := by ring
    rw [hc]
    congr 1
    rw [mul_sub, sub_mul, add_mul, mul_add, add_mul, mul_add, hn]
  let U₁ := hH₁.eigenvectorUnitary
  let d₁ : Fin 2 → ℂ := RCLike.ofReal ∘ hH₁.eigenvalues
  have hU₁H₁ : star (U₁ : Mat (Fin 2)) * H₁ * U₁ = Matrix.diagonal d₁ := by
    simpa only [Unitary.conjStarAlgAut_star_apply] using hH₁.conjStarAlgAut_star_eigenvectorUnitary
  set K₂ : Mat (Fin 2) := star (U₁ : Mat (Fin 2)) * H₂ * U₁
  have hK₂ : K₂.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    simp only [K₂, star_mul, star_star, mul_assoc]
    rw [show star H₂ = H₂ from hH₂.eq]
  have hK₂_comm : K₂ * Matrix.diagonal d₁ = Matrix.diagonal d₁ * K₂ := by
    calc K₂ * Matrix.diagonal d₁
        = star (U₁ : Mat (Fin 2)) * H₂ * U₁ * (star (U₁ : Mat (Fin 2)) * H₁ * U₁) := by
            rw [hU₁H₁]
      _ = star (U₁ : Mat (Fin 2)) * (H₂ * ((U₁ : Mat (Fin 2)) * star (U₁ : Mat (Fin 2))) * H₁) * U₁ := by
            simp only [mul_assoc]
      _ = star (U₁ : Mat (Fin 2)) * (H₂ * H₁) * U₁ := by
            rw [U₁.property.2, mul_one]
      _ = star (U₁ : Mat (Fin 2)) * (H₁ * H₂) * U₁ := by rw [hcomm]
      _ = star (U₁ : Mat (Fin 2)) * (H₁ * ((U₁ : Mat (Fin 2)) * star (U₁ : Mat (Fin 2))) * H₂) * U₁ := by
            rw [U₁.property.2, mul_one]
      _ = Matrix.diagonal d₁ * K₂ := by
            rw [← hU₁H₁]; simp only [K₂, mul_assoc]
  by_cases hd : d₁ 0 = d₁ 1
  · let U₂ := hK₂.eigenvectorUnitary
    let d₂ : Fin 2 → ℂ := RCLike.ofReal ∘ hK₂.eigenvalues
    have hU₂K₂ : star (U₂ : Mat (Fin 2)) * K₂ * U₂ = Matrix.diagonal d₂ := by
      simpa only [Unitary.conjStarAlgAut_star_apply] using hK₂.conjStarAlgAut_star_eigenvectorUnitary
    have hd₁_scalar : Matrix.diagonal d₁ = d₁ 0 • (1 : Mat (Fin 2)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hd]
    refine ⟨U₁ * U₂, fun i ↦ d₁ i + Complex.I * d₂ i, ?_⟩
    have h1 : star ((U₁ * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat (Fin 2)) * H₁ *
        (U₁ * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) = Matrix.diagonal d₁ := by
      simp only [Submonoid.coe_mul, star_mul]
      calc star (U₂ : Mat (Fin 2)) * star (U₁ : Mat (Fin 2)) * H₁ * ((U₁ : Mat (Fin 2)) * U₂)
          = star (U₂ : Mat (Fin 2)) * (star (U₁ : Mat (Fin 2)) * H₁ * U₁) * U₂ := by
              simp only [mul_assoc]
        _ = star (U₂ : Mat (Fin 2)) * (d₁ 0 • (1 : Mat (Fin 2))) * U₂ := by
              rw [hU₁H₁, hd₁_scalar]
        _ = d₁ 0 • (star (U₂ : Mat (Fin 2)) * U₂) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one]
        _ = Matrix.diagonal d₁ := by
              rw [U₂.property.1, hd₁_scalar]
    have h2 : star ((U₁ * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat (Fin 2)) * H₂ *
        (U₁ * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) = Matrix.diagonal d₂ := by
      simp only [Submonoid.coe_mul, star_mul]
      calc star (U₂ : Mat (Fin 2)) * star (U₁ : Mat (Fin 2)) * H₂ * ((U₁ : Mat (Fin 2)) * U₂)
          = star (U₂ : Mat (Fin 2)) * K₂ * U₂ := by simp only [K₂, mul_assoc]
        _ = Matrix.diagonal d₂ := hU₂K₂
    calc star ((U₁ * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat (Fin 2)) * A *
          (U₁ * U₂ : Matrix.unitaryGroup (Fin 2) ℂ)
        = star ((U₁ * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat (Fin 2)) * H₁ *
            (U₁ * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) +
          Complex.I • (star ((U₁ * U₂ : Matrix.unitaryGroup (Fin 2) ℂ) : Mat (Fin 2)) * H₂ *
            (U₁ * U₂ : Matrix.unitaryGroup (Fin 2) ℂ)) := by
            conv_lhs => rw [hA_eq]
            simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      _ = Matrix.diagonal d₁ + Complex.I • Matrix.diagonal d₂ := by rw [h1, h2]
      _ = Matrix.diagonal (fun i ↦ d₁ i + Complex.I * d₂ i) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hK₂_diag : K₂ = Matrix.diagonal (fun i ↦ K₂ i i) := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp
      · have h01 := congrFun (congrFun hK₂_comm 0) 1
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h01
        have : K₂ 0 1 * (d₁ 1 - d₁ 0) = 0 := by linear_combination h01
        have hne : d₁ 1 - d₁ 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
        have hzero : K₂ 0 1 = 0 := (mul_eq_zero.mp this).resolve_right hne
        simp [hzero]
      · have h10 := congrFun (congrFun hK₂_comm 1) 0
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h10
        have : K₂ 1 0 * (d₁ 0 - d₁ 1) = 0 := by linear_combination h10
        have hne : d₁ 0 - d₁ 1 ≠ 0 := sub_ne_zero.mpr hd
        have hzero : K₂ 1 0 = 0 := (mul_eq_zero.mp this).resolve_right hne
        simp [hzero]
      · simp
    refine ⟨U₁, fun i ↦ d₁ i + Complex.I * K₂ i i, ?_⟩
    calc star (U₁ : Mat (Fin 2)) * A * U₁
        = star (U₁ : Mat (Fin 2)) * H₁ * U₁ +
          Complex.I • (star (U₁ : Mat (Fin 2)) * H₂ * U₁) := by
            conv_lhs => rw [hA_eq]
            simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      _ = Matrix.diagonal d₁ + Complex.I • K₂ := by rw [hU₁H₁]
      _ = Matrix.diagonal d₁ + Complex.I • Matrix.diagonal (fun i ↦ K₂ i i) := by rw [← hK₂_diag]
      _ = Matrix.diagonal (fun i ↦ d₁ i + Complex.I * K₂ i i) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Unified 2D compression lemma: if `P` and `Q` have an invariant 2D subspace spanned by
orthonormal vectors `u₁, u₂` on which `P` acts as `diag(1, 0)` and `Q` acts as
`[[c, √(c(1-c))], [√(c(1-c)), 1-c]]`, then `orbitDist (diag a) (diag b)` is bounded above
by `‖((a 0 - a 1) • P + a 1 • 1) - ((b 0 - b 1) • Q + b 1 • 1)‖`. -/
private lemma orbitDist_le_of_two_dim_subspace {k : ℕ} (a b : Fin 2 → ℂ)
    (P Q : Mat (Fin 2 × Fin k)) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (u₁ u₂ : EuclideanSpace ℂ (Fin 2 × Fin k))
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (horth : inner ℂ u₁ u₂ = 0)
    (hPu₁ : Matrix.toEuclideanCLM (𝕜 := ℂ) P u₁ = u₁)
    (hPu₂ : Matrix.toEuclideanCLM (𝕜 := ℂ) P u₂ = 0)
    (hQu₁ : Matrix.toEuclideanCLM (𝕜 := ℂ) Q u₁ =
      (c : ℂ) • u₁ + (Real.sqrt (c * (1 - c)) : ℂ) • u₂)
    (hQu₂ : Matrix.toEuclideanCLM (𝕜 := ℂ) Q u₂ =
      (Real.sqrt (c * (1 - c)) : ℂ) • u₁ + ((1 - c : ℝ) : ℂ) • u₂) :
    orbitDist (Matrix.diagonal a) (Matrix.diagonal b) ≤
      ‖((a 0 - a 1) • P + a 1 • (1 : Mat (Fin 2 × Fin k))) -
        ((b 0 - b 1) • Q + b 1 • (1 : Mat (Fin 2 × Fin k)))‖ := by
  set α : ℝ := Real.sqrt c
  set β : ℝ := Real.sqrt (1 - c)
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hα2 : α ^ 2 = c := Real.sq_sqrt hc0
  have hβ2 : β ^ 2 = 1 - c := Real.sq_sqrt h1c
  have hαβ : α * β = Real.sqrt (c * (1 - c)) := (Real.sqrt_mul hc0 (1 - c)).symm
  let U : Mat (Fin 2) := Matrix.of ![![(α : ℂ), (β : ℂ)], ![(-β : ℂ), (α : ℂ)]]
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
    · exact_mod_cast (by linarith [hα2, hβ2] : α * α + β * β = 1)
    · ring
    · ring
    · exact_mod_cast (by linarith [hα2, hβ2] : β * β + α * α = 1)
  let Q₂ : Mat (Fin 2) := Matrix.of ![![(c : ℂ), (Real.sqrt (c * (1 - c)) : ℂ)],
    ![(Real.sqrt (c * (1 - c)) : ℂ), ((1 - c : ℝ) : ℂ)]]
  have hU_diag : star U * Matrix.diagonal b * U =
      (b 0 - b 1) • Q₂ + b 1 • (1 : Mat (Fin 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Q₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
    · have h1 : (α : ℂ) * (α : ℂ) = (c : ℂ) := by exact_mod_cast (by linarith [hα2] : α * α = c)
      have h2 : (β : ℂ) * (β : ℂ) = 1 - (c : ℂ) := by
        have : (β : ℂ) * (β : ℂ) = ((1 - c : ℝ) : ℂ) := by
          exact_mod_cast (by linarith [hβ2] : β * β = 1 - c)
        simpa using this
      linear_combination b 0 * h1 + b 1 * h2
    · have h3 : (α : ℂ) * (β : ℂ) = (Real.sqrt (c * (1 - c)) : ℂ) := by exact_mod_cast hαβ
      linear_combination (b 0 - b 1) * h3
    · have h3 : (α : ℂ) * (β : ℂ) = (Real.sqrt (c * (1 - c)) : ℂ) := by exact_mod_cast hαβ
      linear_combination (b 0 - b 1) * h3
    · have h1 : (α : ℂ) * (α : ℂ) = (c : ℂ) := by exact_mod_cast (by linarith [hα2] : α * α = c)
      have h2 : (β : ℂ) * (β : ℂ) = 1 - (c : ℂ) := by
        have : (β : ℂ) * (β : ℂ) = ((1 - c : ℝ) : ℂ) := by
          exact_mod_cast (by linarith [hβ2] : β * β = 1 - c)
        simpa using this
      linear_combination b 0 * h2 + b 1 * h1
  let J : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2 × Fin k) :=
    fun z ↦ z 0 • u₁ + z 1 • u₂
  have hJ_norm (z : EuclideanSpace ℂ (Fin 2)) : ‖J z‖ = ‖z‖ := by
    have hsq : ‖J z‖ ^ 2 = ‖z‖ ^ 2 := by
      have horth' : inner ℂ u₂ u₁ = 0 := by
        rw [← inner_conj_symm, horth, map_zero]
      have hinner : inner ℂ (J z) (J z) = ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 : ℝ) : ℂ) := by
        change inner ℂ (z 0 • u₁ + z 1 • u₂) (z 0 • u₁ + z 1 • u₂) = _
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          horth, horth', mul_zero, add_zero, zero_add]
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu₁, hu₂]
        simp [RCLike.mul_conj]
      have h1 : ‖J z‖ ^ 2 = (inner ℂ (J z) (J z)).re := by
        have := inner_self_eq_norm_sq (𝕜 := ℂ) (J z)
        simpa using this.symm
      rw [h1, hinner, Complex.ofReal_re, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (J z), norm_nonneg z]
  set M_small : Mat (Fin 2) := Matrix.diagonal a - star U * Matrix.diagonal b * U
  set M_big : Mat (Fin 2 × Fin k) :=
    ((a 0 - a 1) • P + a 1 • (1 : Mat (Fin 2 × Fin k))) -
      ((b 0 - b 1) • Q + b 1 • (1 : Mat (Fin 2 × Fin k)))
  have hJ_intertwine (z : EuclideanSpace ℂ (Fin 2)) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) M_big (J z) =
        J (Matrix.toEuclideanCLM (𝕜 := ℂ) M_small z) := by
    have hone : (1 : EuclideanSpace ℂ (Fin 2 × Fin k) →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin k)) (J z) =
        J z := rfl
    have hA_big : Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((a 0 - a 1) • P + a 1 • (1 : Mat (Fin 2 × Fin k))) (J z) =
        (a 0 * z 0) • u₁ + (a 1 * z 1) • u₂ := by
      simp only [map_add, map_smul, map_one, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, hone]
      simp only [J, map_add, map_smul, hPu₁, hPu₂, smul_zero]
      module
    have hB_big : Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((b 0 - b 1) • Q + b 1 • (1 : Mat (Fin 2 × Fin k))) (J z) =
        (((b 0 - b 1) * (c : ℂ) + b 1) * z 0 +
          ((b 0 - b 1) * (Real.sqrt (c * (1 - c)) : ℂ)) * z 1) • u₁ +
        (((b 0 - b 1) * (Real.sqrt (c * (1 - c)) : ℂ)) * z 0 +
          ((b 0 - b 1) * ((1 - c : ℝ) : ℂ) + b 1) * z 1) • u₂ := by
      simp only [map_add, map_smul, map_one, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, hone]
      simp only [J, map_add, map_smul, hQu₁, hQu₂]
      module
    have hM_small_0 : (Matrix.toEuclideanCLM (𝕜 := ℂ) M_small z) 0 =
        a 0 * z 0 - (((b 0 - b 1) * (c : ℂ) + b 1) * z 0 +
          ((b 0 - b 1) * (Real.sqrt (c * (1 - c)) : ℂ)) * z 1) := by
      change (M_small *ᵥ z.ofLp) 0 = _
      simp [M_small, hU_diag, Q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hM_small_1 : (Matrix.toEuclideanCLM (𝕜 := ℂ) M_small z) 1 =
        a 1 * z 1 - (((b 0 - b 1) * (Real.sqrt (c * (1 - c)) : ℂ)) * z 0 +
          ((b 0 - b 1) * ((1 - c : ℝ) : ℂ) + b 1) * z 1) := by
      change (M_small *ᵥ z.ofLp) 1 = _
      simp [M_small, hU_diag, Q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hsub : Matrix.toEuclideanCLM (𝕜 := ℂ) M_big (J z) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) ((a 0 - a 1) • P + a 1 • (1 : Mat (Fin 2 × Fin k))) (J z) -
        Matrix.toEuclideanCLM (𝕜 := ℂ) ((b 0 - b 1) • Q + b 1 • (1 : Mat (Fin 2 × Fin k))) (J z) := by
      simp only [M_big, map_sub, FunLike.coe_sub, Pi.sub_apply]
    rw [hsub, hA_big, hB_big]
    simp only [J, hM_small_0, hM_small_1]
    module
  calc orbitDist (Matrix.diagonal a) (Matrix.diagonal b)
      ≤ ‖M_small‖ := orbitDist_le _ _ ⟨U, hU_mem⟩
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_small‖ := rfl
    _ ≤ ‖M_big‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M_big) fun z ↦ ?_
        calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_small z‖
            = ‖J (Matrix.toEuclideanCLM (𝕜 := ℂ) M_small z)‖ := (hJ_norm _).symm
          _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_big (J z)‖ := by rw [← hJ_intertwine z]
          _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_big‖ * ‖J z‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ = ‖M_big‖ * ‖z‖ := by rw [hJ_norm]; rfl

/-- Embed a vector `x : Fin k → ℂ` into the top (`0`) or bottom (`1`) block of `Fin 2 × Fin k`. -/
private noncomputable def embedBlock {k : ℕ} (r : Fin 2) (x : EuclideanSpace ℂ (Fin k)) :
    EuclideanSpace ℂ (Fin 2 × Fin k) :=
  WithLp.toLp 2 (fun p : Fin 2 × Fin k ↦ if p.1 = r then x p.2 else 0)

private lemma norm_embedBlock {k : ℕ} (r : Fin 2) (x : EuclideanSpace ℂ (Fin k)) :
    ‖embedBlock r x‖ = ‖x‖ := by
  have hsq : ‖embedBlock r x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [embedBlock, WithLp.ofLp_toLp]
    fin_cases r <;> simp [Fin.sum_univ_two]
  nlinarith [norm_nonneg (embedBlock r x), norm_nonneg x]

private lemma inner_embedBlock_zero_one {k : ℕ} (x y : EuclideanSpace ℂ (Fin k)) :
    inner ℂ (embedBlock 0 x) (embedBlock 1 y) = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp [embedBlock]

private lemma amplify_apply (k : ℕ) (A : Mat ι) (p q : ι × Fin k) :
    amplify k A p q = if p.2 = q.2 then A p.1 q.1 else 0 := by
  change Matrix.blockDiagonal (fun _ : Fin k ↦ A) p q = _
  exact Matrix.blockDiagonal_apply _ p q

private lemma toEuclideanCLM_P_embedBlock_zero {k : ℕ} (x : EuclideanSpace ℂ (Fin k)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ)
      (amplify k (Matrix.diagonal ![(1 : ℂ), 0])) (embedBlock 0 x) = embedBlock 0 x := by
  apply PiLp.ext
  intro ⟨r, i⟩
  change (amplify k (Matrix.diagonal ![(1 : ℂ), 0]) *ᵥ (embedBlock 0 x).ofLp) (r, i) = _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    amplify_apply, embedBlock, WithLp.ofLp_toLp]
  fin_cases r <;> simp

private lemma toEuclideanCLM_P_embedBlock_one {k : ℕ} (x : EuclideanSpace ℂ (Fin k)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ)
      (amplify k (Matrix.diagonal ![(1 : ℂ), 0])) (embedBlock 1 x) = 0 := by
  apply PiLp.ext
  intro ⟨r, i⟩
  change (amplify k (Matrix.diagonal ![(1 : ℂ), 0]) *ᵥ (embedBlock 1 x).ofLp) (r, i) = _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    amplify_apply, embedBlock, WithLp.ofLp_toLp]
  fin_cases r <;> simp

/-- Marcoux and Zhang, Theorem 5.3. Finite repetition preserves the orbit distance of
two normal matrices of order two. -/
theorem unitary_orbit_amplification.variants.order_two (k : ℕ) (hk : 0 < k)
    (A B : Mat (Fin 2)) (hA : IsStarNormal A) (hB : IsStarNormal B) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  have : NeZero k := ⟨hk.ne'⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  -- Step 1: Diagonalize A and B via unitary conjugation
  obtain ⟨U_A, a, hUA⟩ := exists_unitary_diagonal_of_isStarNormal_fin2 A hA
  obtain ⟨U_B, b, hUB⟩ := exists_unitary_diagonal_of_isStarNormal_fin2 B hB
  suffices hdiag : orbitDist (amplify k (Matrix.diagonal a)) (amplify k (Matrix.diagonal b)) =
      orbitDist (Matrix.diagonal a) (Matrix.diagonal b) by
    have h1 : orbitDist (Matrix.diagonal a) (Matrix.diagonal b) = orbitDist A B := by
      rw [← hUA, ← hUB, orbitDist_conj]
    have h2 : orbitDist (amplify k (Matrix.diagonal a)) (amplify k (Matrix.diagonal b)) =
        orbitDist (amplify k A) (amplify k B) := by
      rw [← hUA, ← hUB]
      simp only [map_mul, map_star]
      exact orbitDist_conj (amplify k A) (amplify k B)
        ⟨amplify k (U_A : Mat (Fin 2)), amplify_unitary k U_A⟩
        ⟨amplify k (U_B : Mat (Fin 2)), amplify_unitary k U_B⟩
    rw [← h2, ← h1, hdiag]
  -- Step 2: Handle scalar cases immediately
  by_cases hb : b 0 = b 1
  · have hB_sc : Matrix.diagonal b = algebraMap ℂ (Mat (Fin 2)) (b 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hb, Algebra.algebraMap_eq_smul_one]
    rw [hB_sc]
    exact orbitDist_amplify_scalar k _ _
  by_cases ha : a 0 = a 1
  · have hA_sc : Matrix.diagonal a = algebraMap ℂ (Mat (Fin 2)) (a 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, Algebra.algebraMap_eq_smul_one]
    rw [hA_sc, orbitDist_comm, orbitDist_comm (algebraMap ℂ (Mat (Fin 2)) (a 0))]
    exact orbitDist_amplify_scalar k _ _
  -- Step 3: Main inequality (≤ is already orbitDist_amplify_le)
  refine le_antisymm (orbitDist_amplify_le k _ _) (le_ciInf fun W ↦ ?_)
  set E₀ : Mat (Fin 2) := Matrix.diagonal ![(1 : ℂ), 0]
  set P : Mat (Fin 2 × Fin k) := amplify k E₀
  set Q : Mat (Fin 2 × Fin k) := star (W : Mat (Fin 2 × Fin k)) * P * W
  have hE₀_herm : star E₀ = E₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀]
  have hE₀_idem : E₀ * E₀ = E₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_herm : star P = P := by
    simp only [P, ← map_star, hE₀_herm]
  have hP_idem : P * P = P := by
    simp only [P, ← map_mul, hE₀_idem]
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    simp only [Q, star_mul, star_star, hP_herm, mul_assoc]
  have hQ_idem : Q * Q = Q := by
    calc Q * Q
        = star (W : Mat (Fin 2 × Fin k)) * P *
            ((W : Mat (Fin 2 × Fin k)) * star (W : Mat (Fin 2 × Fin k))) * P * W := by
            simp only [Q, mul_assoc]
      _ = star (W : Mat (Fin 2 × Fin k)) * (P * P) * W := by
            rw [W.property.2, mul_one]; simp only [mul_assoc]
      _ = Q := by rw [hP_idem]
  have hdiagA : Matrix.diagonal a = (a 0 - a 1) • E₀ + a 1 • (1 : Mat (Fin 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀]
  have hdiagB : Matrix.diagonal b = (b 0 - b 1) • E₀ + b 1 • (1 : Mat (Fin 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀]
  have hampA : amplify k (Matrix.diagonal a) =
      (a 0 - a 1) • P + a 1 • (1 : Mat (Fin 2 × Fin k)) := by
    rw [hdiagA, map_add, map_smul, map_smul, map_one]
  have hampB : star (W : Mat (Fin 2 × Fin k)) * amplify k (Matrix.diagonal b) * W =
      (b 0 - b 1) • Q + b 1 • (1 : Mat (Fin 2 × Fin k)) := by
    rw [hdiagB, map_add, map_smul, map_smul, map_one]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, W.property.1, P, Q]
  rw [hampA, hampB]
  -- Extract the 2 × 2 blocks of Q (each k × k)
  let Q₀₀ : Mat (Fin k) := Matrix.of fun i j ↦ Q (0, i) (0, j)
  let Q₁₀ : Mat (Fin k) := Matrix.of fun i j ↦ Q (1, i) (0, j)
  let Q₀₁ : Mat (Fin k) := Matrix.of fun i j ↦ Q (0, i) (1, j)
  let Q₁₁ : Mat (Fin k) := Matrix.of fun i j ↦ Q (1, i) (1, j)
  have hQ₀₀_herm : Q₀₀.IsHermitian := by
    ext i j
    have := congrFun (congrFun hQ_herm (0, i)) (0, j)
    simpa [Q₀₀, Matrix.conjTranspose_apply] using this
  have hQ₁₁_herm : Q₁₁.IsHermitian := by
    ext i j
    have := congrFun (congrFun hQ_herm (1, i)) (1, j)
    simpa [Q₁₁, Matrix.conjTranspose_apply] using this
  have hQ₀₁_adj : Q₀₁ = Q₁₀ᴴ := by
    ext i j
    have := congrFun (congrFun hQ_herm (0, i)) (1, j)
    simpa [Q₀₁, Q₁₀, Matrix.conjTranspose_apply] using this.symm
  have hQ_block00 : Q₀₀ * Q₀₀ + Q₀₁ * Q₁₀ = Q₀₀ := by
    ext i j
    have := congrFun (congrFun hQ_idem (0, i)) (0, j)
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply,
      Q₀₀, Q₀₁, Q₁₀, Matrix.of_apply] using this
  have hQ_block11 : Q₁₀ * Q₀₁ + Q₁₁ * Q₁₁ = Q₁₁ := by
    ext i j
    have := congrFun (congrFun hQ_idem (1, i)) (1, j)
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply,
      Q₁₁, Q₀₁, Q₁₀, Matrix.of_apply] using this
  -- Action of Q on embedded vectors
  have hQ_embed0 (x : EuclideanSpace ℂ (Fin k)) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) Q (embedBlock 0 x) =
        embedBlock 0 (WithLp.toLp 2 (Q₀₀ *ᵥ x.ofLp)) +
        embedBlock 1 (WithLp.toLp 2 (Q₁₀ *ᵥ x.ofLp)) := by
    apply PiLp.ext
    intro ⟨r, i⟩
    change (Q *ᵥ (embedBlock 0 x).ofLp) (r, i) = _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      embedBlock, WithLp.ofLp_toLp, PiLp.add_apply, Q₀₀, Q₁₀, Matrix.of_apply]
    fin_cases r <;> simp
  have hQ_embed1 (y : EuclideanSpace ℂ (Fin k)) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) Q (embedBlock 1 y) =
        embedBlock 0 (WithLp.toLp 2 (Q₀₁ *ᵥ y.ofLp)) +
        embedBlock 1 (WithLp.toLp 2 (Q₁₁ *ᵥ y.ofLp)) := by
    apply PiLp.ext
    intro ⟨r, i⟩
    change (Q *ᵥ (embedBlock 1 y).ofLp) (r, i) = _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      embedBlock, WithLp.ofLp_toLp, PiLp.add_apply, Q₀₁, Q₁₁, Matrix.of_apply]
    fin_cases r <;> simp
  -- Norm squared of Q₁₀ *ᵥ x for an eigenvector x of Q₀₀ with eigenvalue c
  have hQ₁₀_norm_sq (j : Fin k) :
      ‖WithLp.toLp 2 (Q₁₀ *ᵥ (hQ₀₀_herm.eigenvectorBasis j).ofLp)‖ ^ 2 =
        hQ₀₀_herm.eigenvalues j * (1 - hQ₀₀_herm.eigenvalues j) := by
    set x := hQ₀₀_herm.eigenvectorBasis j
    set c := hQ₀₀_herm.eigenvalues j
    have hx_eig : Q₀₀ *ᵥ x.ofLp = (c : ℂ) • x.ofLp := by
      simpa [RCLike.real_smul_eq_coe_smul] using hQ₀₀_herm.mulVec_eigenvectorBasis j
    have hx_norm : ‖x‖ = 1 := hQ₀₀_herm.eigenvectorBasis.orthonormal.1 j
    have hdot : dotProduct (star x.ofLp) ((Q₀₁ * Q₁₀) *ᵥ x.ofLp) =
        ((c * (1 - c) : ℝ) : ℂ) := by
      have hsub : Q₀₁ * Q₁₀ = Q₀₀ - Q₀₀ * Q₀₀ := eq_sub_of_add_eq' hQ_block00
      rw [hsub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hx_eig, Matrix.mulVec_smul, hx_eig,
        smul_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, hx_norm]
      simp only [smul_eq_mul]
      push_cast
      ring
    have hdot2 : dotProduct (star x.ofLp) ((Q₀₁ * Q₁₀) *ᵥ x.ofLp) =
        Complex.ofReal (‖WithLp.toLp 2 (Q₁₀ *ᵥ x.ofLp)‖ ^ 2) := by
      rw [hQ₀₁_adj, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star, dotProduct_comm,
        ← EuclideanSpace.inner_eq_star_dotProduct (x := WithLp.toLp 2 (Q₁₀ *ᵥ x.ofLp)),
        inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_pow]
    have hre := congrArg Complex.re (hdot2.symm.trans hdot)
    rw [Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  -- Every eigenvalue of Q₀₀ lies in [0, 1]
  have heig_bounds (j : Fin k) :
      0 ≤ hQ₀₀_herm.eigenvalues j ∧ hQ₀₀_herm.eigenvalues j ≤ 1 := by
    have hnn : 0 ≤ hQ₀₀_herm.eigenvalues j * (1 - hQ₀₀_herm.eigenvalues j) := by
      rw [← hQ₁₀_norm_sq j]; positivity
    constructor <;> nlinarith
  -- Split: either some eigenvalue of Q₀₀ lies strictly in (0, 1), or all are in {0, 1}
  by_cases hstrict : ∃ j : Fin k, 0 < hQ₀₀_herm.eigenvalues j ∧ hQ₀₀_herm.eigenvalues j < 1
  · obtain ⟨j, hc0, hc1⟩ := hstrict
    set c : ℝ := hQ₀₀_herm.eigenvalues j
    set s : ℝ := Real.sqrt (c * (1 - c))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hc0 (sub_pos.mpr hc1))
    set x : EuclideanSpace ℂ (Fin k) := hQ₀₀_herm.eigenvectorBasis j
    set w : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (Q₁₀ *ᵥ x.ofLp)
    have hw_norm : ‖w‖ = s := by
      have hsq : ‖w‖ ^ 2 = s ^ 2 := by
        rw [hQ₁₀_norm_sq j, Real.sq_sqrt (le_of_lt (mul_pos hc0 (sub_pos.mpr hc1)))]
      nlinarith [norm_nonneg w, hs_pos]
    set y : EuclideanSpace ℂ (Fin k) := (s⁻¹ : ℂ) • w
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        hw_norm, inv_mul_cancel₀ hs_pos.ne']
    set u₁ := embedBlock 0 x
    set u₂ := embedBlock 1 y
    have hu₁_norm : ‖u₁‖ = 1 := by
      rw [norm_embedBlock]; exact hQ₀₀_herm.eigenvectorBasis.orthonormal.1 j
    have hu₂_norm : ‖u₂‖ = 1 := by
      rw [norm_embedBlock]; exact hy_norm
    have hQu₁ : Matrix.toEuclideanCLM (𝕜 := ℂ) Q u₁ = (c : ℂ) • u₁ + (s : ℂ) • u₂ := by
      rw [hQ_embed0]
      have hx_eig : WithLp.toLp 2 (Q₀₀ *ᵥ x.ofLp) = (c : ℂ) • x := by
        apply PiLp.ext; intro i
        have := congrFun (hQ₀₀_herm.mulVec_eigenvectorBasis j) i
        simpa [RCLike.real_smul_eq_coe_smul] using this
      have hw_eq : w = (s : ℂ) • y := by
        simp only [y, smul_smul]
        have : (s : ℂ) * (s⁻¹ : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ hs_pos.ne'
        rw [this, one_smul]
      rw [hx_eig]
      change embedBlock 0 ((c : ℂ) • x) + embedBlock 1 w = (c : ℂ) • embedBlock 0 x + (s : ℂ) • embedBlock 1 y
      rw [hw_eq]
      apply PiLp.ext; intro ⟨r, i⟩
      fin_cases r <;> simp [embedBlock]
    have hQu₂ : Matrix.toEuclideanCLM (𝕜 := ℂ) Q u₂ =
        (s : ℂ) • u₁ + ((1 - c : ℝ) : ℂ) • u₂ := by
      have hQQu₁ : Matrix.toEuclideanCLM (𝕜 := ℂ) Q (Matrix.toEuclideanCLM (𝕜 := ℂ) Q u₁) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) Q u₁ := by
        change (Matrix.toEuclideanCLM (𝕜 := ℂ) Q * Matrix.toEuclideanCLM (𝕜 := ℂ) Q) u₁ = _
        rw [← map_mul, hQ_idem]
      rw [hQu₁, map_add, map_smul, map_smul, hQu₁] at hQQu₁
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hs2 : (s : ℂ) * (s : ℂ) = (c : ℂ) - (c : ℂ) * (c : ℂ) := by
        have h1 : s * s = c * (1 - c) := Real.mul_self_sqrt (mul_pos hc0 (sub_pos.mpr hc1)).le
        have h2 : (s : ℂ) * (s : ℂ) = ((c * (1 - c) : ℝ) : ℂ) := by exact_mod_cast h1
        rw [h2]; push_cast; ring
      have hmul : (s : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) Q u₂ =
          (s : ℂ) • ((s : ℂ) • u₁ + ((1 - c : ℝ) : ℂ) • u₂) := by
        have h1 : (s : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) Q u₂ =
            ((c : ℂ) - (c : ℂ) * (c : ℂ)) • u₁ + ((s : ℂ) - (c : ℂ) * (s : ℂ)) • u₂ := by
          have hstep := eq_sub_of_add_eq' hQQu₁
          rw [hstep]
          simp only [smul_add, smul_smul]
          module
        rw [h1, smul_add, smul_smul, smul_smul, hs2]
        congr 2
        push_cast; ring
      exact smul_right_injective _ hs_ne hmul
    exact orbitDist_le_of_two_dim_subspace a b P Q c hc0.le hc1.le u₁ u₂ hu₁_norm hu₂_norm
      (inner_embedBlock_zero_one x y)
      (toEuclideanCLM_P_embedBlock_zero x) (toEuclideanCLM_P_embedBlock_one y) hQu₁ hQu₂
  · -- Case 2: Every eigenvalue of Q₀₀ is 0 or 1, so Q₁₀ = 0 and Q₀₁ = 0!
    push Not at hstrict
    have heig01 (j : Fin k) : hQ₀₀_herm.eigenvalues j = 0 ∨ hQ₀₀_herm.eigenvalues j = 1 := by
      obtain ⟨h0, h1⟩ := heig_bounds j
      rcases eq_or_lt_of_le h0 with h0' | h0'
      · exact Or.inl h0'.symm
      · exact Or.inr (le_antisymm h1 (hstrict j h0'))
    have hQ₁₀_zero : Q₁₀ = 0 := by
      have hmul : Q₁₀ * (hQ₀₀_herm.eigenvectorUnitary : Mat (Fin k)) = 0 := by
        ext i j
        have hcol : (Q₁₀ * (hQ₀₀_herm.eigenvectorUnitary : Mat (Fin k))) i j =
            (Q₁₀ *ᵥ (hQ₀₀_herm.eigenvectorBasis j).ofLp) i := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [hcol]
        have hsq : ‖WithLp.toLp 2 (Q₁₀ *ᵥ (hQ₀₀_herm.eigenvectorBasis j).ofLp)‖ ^ 2 = 0 := by
          rw [hQ₁₀_norm_sq j]
          rcases heig01 j with h | h <;> simp [h]
        have hv0 : WithLp.toLp 2 (Q₁₀ *ᵥ (hQ₀₀_herm.eigenvectorBasis j).ofLp) = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        exact congrArg (fun v : EuclideanSpace ℂ (Fin k) ↦ v i) hv0
      calc Q₁₀ = Q₁₀ * ((hQ₀₀_herm.eigenvectorUnitary : Mat (Fin k)) *
            star (hQ₀₀_herm.eigenvectorUnitary : Mat (Fin k))) := by
              rw [hQ₀₀_herm.eigenvectorUnitary.property.2, mul_one]
        _ = 0 := by rw [← Matrix.mul_assoc, hmul, zero_mul]
    have hQ₀₁_zero : Q₀₁ = 0 := by rw [hQ₀₁_adj, hQ₁₀_zero, Matrix.conjTranspose_zero]
    have hQ₁₁_idem : Q₁₁ * Q₁₁ = Q₁₁ := by
      simpa [hQ₁₀_zero] using hQ_block11
    -- Every eigenvalue of Q₁₁ is 0 or 1
    have heig11_01 (j : Fin k) : hQ₁₁_herm.eigenvalues j = 0 ∨ hQ₁₁_herm.eigenvalues j = 1 := by
      set y := hQ₁₁_herm.eigenvectorBasis j
      set d := hQ₁₁_herm.eigenvalues j
      have hy_eig : Q₁₁ *ᵥ y.ofLp = (d : ℂ) • y.ofLp := by
        simpa [RCLike.real_smul_eq_coe_smul] using hQ₁₁_herm.mulVec_eigenvectorBasis j
      have hsq : ((d : ℂ) * (d : ℂ)) • y.ofLp = (d : ℂ) • y.ofLp := by
        calc ((d : ℂ) * (d : ℂ)) • y.ofLp
            = (d : ℂ) • (Q₁₁ *ᵥ y.ofLp) := by rw [hy_eig, smul_smul]
          _ = Q₁₁ *ᵥ ((d : ℂ) • y.ofLp) := (Matrix.mulVec_smul _ _ _).symm
          _ = (Q₁₁ * Q₁₁) *ᵥ y.ofLp := by rw [← hy_eig, Matrix.mulVec_mulVec]
          _ = (d : ℂ) • y.ofLp := by rw [hQ₁₁_idem, hy_eig]
      have hy_ne : y.ofLp ≠ 0 := by
        intro h0
        have h1 : ‖y‖ = 1 := hQ₁₁_herm.eigenvectorBasis.orthonormal.1 j
        have h2 : y = 0 := PiLp.ext fun i ↦ congrFun h0 i
        rw [h2, norm_zero] at h1
        norm_num at h1
      have hd_eq : (d : ℂ) * (d : ℂ) = (d : ℂ) := smul_left_injective ℂ hy_ne hsq
      have hd_real : d * d = d := by exact_mod_cast hd_eq
      have : d * (d - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    -- Trace identity: trace Q₀₀ + trace Q₁₁ = trace Q = trace P = k
    have htrQ : Q.trace = (k : ℂ) := by
      calc Q.trace = (star (W : Mat (Fin 2 × Fin k)) * P * W).trace := rfl
        _ = (W * (star (W : Mat (Fin 2 × Fin k)) * P)).trace := Matrix.trace_mul_comm _ _
        _ = ((W : Mat (Fin 2 × Fin k)) * star (W : Mat (Fin 2 × Fin k)) * P).trace := by
            rw [Matrix.mul_assoc]
        _ = P.trace := by rw [W.property.2, one_mul]
        _ = (k : ℂ) := by
            simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, P, E₀,
              amplify_apply]
    have htr_sum : (∑ j : Fin k, hQ₀₀_herm.eigenvalues j) +
        (∑ j : Fin k, hQ₁₁_herm.eigenvalues j) = (k : ℝ) := by
      have htr_blocks : Q.trace = Q₀₀.trace + Q₁₁.trace := by
        simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
          Q₀₀, Q₁₁, Matrix.of_apply]
      rw [hQ₀₀_herm.trace_eq_sum_eigenvalues, hQ₁₁_herm.trace_eq_sum_eigenvalues] at htr_blocks
      have hC : (∑ j : Fin k, (hQ₀₀_herm.eigenvalues j : ℂ)) +
          (∑ j : Fin k, (hQ₁₁_herm.eigenvalues j : ℂ)) = (k : ℂ) :=
        htr_blocks.symm.trans htrQ
      have hre := congrArg Complex.re hC
      simpa using hre
    by_cases hex1 : ∃ j₀ : Fin k, hQ₀₀_herm.eigenvalues j₀ = 1
    · -- Subcase 2a: Q₀₀ has eigenvalue 1, so trace Q₁₁ ≤ k - 1 < k, so Q₁₁ has eigenvalue 0
      obtain ⟨j₀, hj₀⟩ := hex1
      have htr0_ge : (1 : ℝ) ≤ ∑ j : Fin k, hQ₀₀_herm.eigenvalues j := by
        calc (1 : ℝ) = hQ₀₀_herm.eigenvalues j₀ := hj₀.symm
          _ ≤ ∑ j : Fin k, hQ₀₀_herm.eigenvalues j :=
              Finset.single_le_sum (fun j _ ↦ (heig_bounds j).1) (Finset.mem_univ j₀)
      have hex0 : ∃ j₁ : Fin k, hQ₁₁_herm.eigenvalues j₁ = 0 := by
        by_contra hall
        push Not at hall
        have hall1 : ∀ j : Fin k, hQ₁₁_herm.eigenvalues j = 1 :=
          fun j ↦ (heig11_01 j).resolve_left (hall j)
        have htr1 : ∑ j : Fin k, hQ₁₁_herm.eigenvalues j = (k : ℝ) := by
          simp [hall1]
        linarith
      obtain ⟨j₁, hj₁⟩ := hex0
      set x := hQ₀₀_herm.eigenvectorBasis j₀
      set y := hQ₁₁_herm.eigenvectorBasis j₁
      set u₁ := embedBlock 0 x
      set u₂ := embedBlock 1 y
      have hQu₁ : Matrix.toEuclideanCLM (𝕜 := ℂ) Q u₁ =
          ((1 : ℝ) : ℂ) • u₁ + (Real.sqrt (1 * (1 - 1)) : ℂ) • u₂ := by
        rw [hQ_embed0, hQ₁₀_zero, Matrix.zero_mulVec]
        have hx_eig : WithLp.toLp 2 (Q₀₀ *ᵥ x.ofLp) = x := by
          apply PiLp.ext; intro i
          have := congrFun (hQ₀₀_herm.mulVec_eigenvectorBasis j₀) i
          simpa [hj₀] using this
        rw [hx_eig]
        simp only [sub_self, mul_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, add_zero,
          Complex.ofReal_one, one_smul]
        apply PiLp.ext; intro ⟨r, i⟩; fin_cases r <;> simp [u₁, embedBlock]
      have hQu₂ : Matrix.toEuclideanCLM (𝕜 := ℂ) Q u₂ =
          (Real.sqrt (1 * (1 - 1)) : ℂ) • u₁ + ((1 - 1 : ℝ) : ℂ) • u₂ := by
        rw [hQ_embed1, hQ₀₁_zero, Matrix.zero_mulVec]
        have hy_eig : WithLp.toLp 2 (Q₁₁ *ᵥ y.ofLp) = 0 := by
          apply PiLp.ext; intro i
          have := congrFun (hQ₁₁_herm.mulVec_eigenvectorBasis j₁) i
          simpa [hj₁] using this
        rw [hy_eig]
        simp only [sub_self, mul_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, add_zero]
        apply PiLp.ext; intro ⟨r, i⟩; fin_cases r <;> simp [embedBlock]
      exact orbitDist_le_of_two_dim_subspace a b P Q 1 zero_le_one le_rfl u₁ u₂
        (by rw [norm_embedBlock]; exact hQ₀₀_herm.eigenvectorBasis.orthonormal.1 j₀)
        (by rw [norm_embedBlock]; exact hQ₁₁_herm.eigenvectorBasis.orthonormal.1 j₁)
        (inner_embedBlock_zero_one x y)
        (toEuclideanCLM_P_embedBlock_zero x) (toEuclideanCLM_P_embedBlock_one y) hQu₁ hQu₂
    · -- Subcase 2b: every eigenvalue of Q₀₀ is 0, so trace Q₁₁ = k, so every eigenvalue of Q₁₁ is 1
      push Not at hex1
      have hall0 : ∀ j : Fin k, hQ₀₀_herm.eigenvalues j = 0 :=
        fun j ↦ (heig01 j).resolve_right (hex1 j)
      have htr0 : ∑ j : Fin k, hQ₀₀_herm.eigenvalues j = 0 := by simp [hall0]
      have htr1 : ∑ j : Fin k, hQ₁₁_herm.eigenvalues j = (k : ℝ) := by linarith
      have hex1' : ∃ j₁ : Fin k, hQ₁₁_herm.eigenvalues j₁ = 1 := by
        by_contra hall
        push Not at hall
        have hall0' : ∀ j : Fin k, hQ₁₁_herm.eigenvalues j = 0 :=
          fun j ↦ (heig11_01 j).resolve_right (hall j)
        have : ∑ j : Fin k, hQ₁₁_herm.eigenvalues j = 0 := by simp [hall0']
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        linarith
      obtain ⟨j₁, hj₁⟩ := hex1'
      let j₀ : Fin k := ⟨0, hk⟩
      set x := hQ₀₀_herm.eigenvectorBasis j₀
      set y := hQ₁₁_herm.eigenvectorBasis j₁
      set u₁ := embedBlock 0 x
      set u₂ := embedBlock 1 y
      have hQu₁ : Matrix.toEuclideanCLM (𝕜 := ℂ) Q u₁ =
          ((0 : ℝ) : ℂ) • u₁ + (Real.sqrt (0 * (1 - 0)) : ℂ) • u₂ := by
        rw [hQ_embed0, hQ₁₀_zero, Matrix.zero_mulVec]
        have hx_eig : WithLp.toLp 2 (Q₀₀ *ᵥ x.ofLp) = 0 := by
          apply PiLp.ext; intro i
          have := congrFun (hQ₀₀_herm.mulVec_eigenvectorBasis j₀) i
          simpa [hall0 j₀] using this
        rw [hx_eig]
        simp only [zero_mul, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, add_zero]
        apply PiLp.ext; intro ⟨r, i⟩; fin_cases r <;> simp [embedBlock]
      have hQu₂ : Matrix.toEuclideanCLM (𝕜 := ℂ) Q u₂ =
          (Real.sqrt (0 * (1 - 0)) : ℂ) • u₁ + ((1 - 0 : ℝ) : ℂ) • u₂ := by
        rw [hQ_embed1, hQ₀₁_zero, Matrix.zero_mulVec]
        have hy_eig : WithLp.toLp 2 (Q₁₁ *ᵥ y.ofLp) = y := by
          apply PiLp.ext; intro i
          have := congrFun (hQ₁₁_herm.mulVec_eigenvectorBasis j₁) i
          simpa [hj₁] using this
        rw [hy_eig]
        simp only [zero_mul, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, zero_add,
          sub_zero, Complex.ofReal_one, one_smul]
        apply PiLp.ext; intro ⟨r, i⟩; fin_cases r <;> simp [u₂, embedBlock]
      exact orbitDist_le_of_two_dim_subspace a b P Q 0 le_rfl zero_le_one u₁ u₂
        (by rw [norm_embedBlock]; exact hQ₀₀_herm.eigenvectorBasis.orthonormal.1 j₀)
        (by rw [norm_embedBlock]; exact hQ₁₁_herm.eigenvectorBasis.orthonormal.1 j₁)
        (inner_embedBlock_zero_one x y)
        (toEuclideanCLM_P_embedBlock_zero x) (toEuclideanCLM_P_embedBlock_one y) hQu₁ hQu₂

end UnitaryOrbitAmplification
