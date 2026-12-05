module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

namespace UnitaryOrbitAmplification

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator-norm distance from $A$ to the unitary similarity orbit of $B$. -/
noncomputable def orbitDist (A B : Mat ι) : ℝ :=
  ⨅ U : Matrix.unitaryGroup ι ℂ, ‖A - star (U : Mat ι) * B * (U : Mat ι)‖

private theorem orbitDist_le (A B : Mat ι) (U : Matrix.unitaryGroup ι ℂ) :
    orbitDist A B ≤ ‖A - star (U : Mat ι) * B * (U : Mat ι)‖ :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ U

/-- Repeating a matrix in $k$ diagonal blocks as a unital star-algebra homomorphism. -/
def amplify (k : ℕ) : Mat ι →⋆ₐ[ℂ] Mat (ι × Fin k) where
  toRingHom := (Matrix.blockDiagonalRingHom ι (Fin k) ℂ).comp (Pi.constRingHom (Fin k) (Mat ι))
  commutes' z := by
    change Matrix.blockDiagonal (fun _ : Fin k ↦ algebraMap ℂ (Mat ι) z) = _
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.blockDiagonal_smul z (1 : Fin k → Mat ι)).trans (by rw [Matrix.blockDiagonal_one])
  map_star' A := (Matrix.blockDiagonal_conjTranspose (fun _ : Fin k ↦ A)).symm

private theorem amplify_injective (k : ℕ) [NeZero k] :
    Function.Injective (amplify (ι := ι) k) := by
  intro A B h
  change Matrix.blockDiagonal (fun _ : Fin k ↦ A) = Matrix.blockDiagonal (fun _ : Fin k ↦ B) at h
  exact congrFun (Matrix.blockDiagonal_injective h) 0

private theorem norm_amplify (k : ℕ) [NeZero k] (A : Mat ι) : ‖amplify k A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (amplify k) (amplify_injective k) A

private theorem orbitDist_amplify_le (k : ℕ) [NeZero k] (A B : Mat ι) :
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

private def permUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨σ⁻¹.permMatrix ℂ, by
    constructor
    · simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    · simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]⟩

private lemma star_permUnitary_mul_diagonal_mul {n : ℕ} (σ : Equiv.Perm (Fin n))
    (d : Fin n → ℂ) :
    star (permUnitary σ : Mat (Fin n)) * Matrix.diagonal d * (permUnitary σ : Mat (Fin n)) =
      Matrix.diagonal (d ∘ σ) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have h1 : (permUnitary σ : Mat (Fin n)) *ᵥ Pi.single j 1 = Pi.single j 1 ∘ ⇑(σ⁻¹) :=
    Matrix.permMatrix_mulVec σ⁻¹
  have h2 : star (permUnitary σ : Mat (Fin n)) = σ.permMatrix ℂ := by
    simp [permUnitary, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2, Matrix.permMatrix_mulVec]
  ext i
  simp only [Function.comp_apply, Matrix.mulVec_diagonal, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma exists_unitary_sorted_diagonal {n : ℕ} (A : Mat (Fin n)) (hA : IsSelfAdjoint A) :
    ∃ (U : Matrix.unitaryGroup (Fin n) ℂ) (α : Fin n → ℝ),
      Monotone α ∧
      star (U : Mat (Fin n)) * A * (U : Mat (Fin n)) = Matrix.diagonal (fun i ↦ (α i : ℂ)) := by
  have hHerm : A.IsHermitian := hA
  let σ := Tuple.sort hHerm.eigenvalues
  refine ⟨hHerm.eigenvectorUnitary * permUnitary σ, hHerm.eigenvalues ∘ σ,
    Tuple.monotone_sort hHerm.eigenvalues, ?_⟩
  have hdiag :
      star (hHerm.eigenvectorUnitary : Mat (Fin n)) * A * (hHerm.eigenvectorUnitary : Mat (Fin n)) =
        Matrix.diagonal (fun i ↦ (hHerm.eigenvalues i : ℂ)) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hHerm.conjStarAlgAut_star_eigenvectorUnitary
  calc
    star ((hHerm.eigenvectorUnitary * permUnitary σ : Matrix.unitaryGroup (Fin n) ℂ) : Mat (Fin n)) *
        A * ((hHerm.eigenvectorUnitary * permUnitary σ : Matrix.unitaryGroup (Fin n) ℂ) : Mat (Fin n))
      = star (permUnitary σ : Mat (Fin n)) *
          (star (hHerm.eigenvectorUnitary : Mat (Fin n)) * A * (hHerm.eigenvectorUnitary : Mat (Fin n))) *
          (permUnitary σ : Mat (Fin n)) := by
        simp only [Submonoid.coe_mul, star_mul, mul_assoc]
    _ = star (permUnitary σ : Mat (Fin n)) * Matrix.diagonal (fun i ↦ (hHerm.eigenvalues i : ℂ)) *
          (permUnitary σ : Mat (Fin n)) := by rw [hdiag]
    _ = Matrix.diagonal (fun i ↦ ((hHerm.eigenvalues ∘ σ) i : ℂ)) :=
        star_permUnitary_mul_diagonal_mul σ (fun i ↦ (hHerm.eigenvalues i : ℂ))

private lemma re_inner_toEuclideanCLM_diagonal {N : ℕ} (γ : Fin N → ℝ)
    (x : EuclideanSpace ℂ (Fin N)) :
    Complex.re ⟪x, Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (Matrix.diagonal (fun i ↦ (γ i : ℂ))) x⟫_ℂ =
      ∑ i : Fin N, γ i * ‖x.ofLp i‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  rw [← smul_eq_mul (γ i : ℂ), inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact congrArg (γ i * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (x.ofLp i)).symm

private lemma weyl_le_of_sorted_diagonal {N : ℕ} {X Y : Mat (Fin N)}
    {UX UY : Matrix.unitaryGroup (Fin N) ℂ} {α β : Fin N → ℝ}
    (hα : Monotone α) (hβ : Monotone β)
    (hX : star (UX : Mat (Fin N)) * X * (UX : Mat (Fin N)) = Matrix.diagonal (fun i ↦ (α i : ℂ)))
    (hY : star (UY : Mat (Fin N)) * Y * (UY : Mat (Fin N)) = Matrix.diagonal (fun i ↦ (β i : ℂ)))
    (j : Fin N) :
    α j - β j ≤ ‖X - Y‖ := by
  let toCLM : Mat (Fin N) ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
    Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
  let D : Mat (Fin N) := Matrix.diagonal (fun i ↦ (α i : ℂ))
  let Y' : Mat (Fin N) := star (UX : Mat (Fin N)) * Y * (UX : Mat (Fin N))
  let V : Matrix.unitaryGroup (Fin N) ℂ := star UX * UY
  have hY' : star (V : Mat (Fin N)) * Y' * (V : Mat (Fin N)) =
      Matrix.diagonal (fun i ↦ (β i : ℂ)) := by
    have hUX : (UX : Mat (Fin N)) * star (UX : Mat (Fin N)) = 1 :=
      Unitary.mul_star_self_of_mem UX.property
    calc
      star (V : Mat (Fin N)) * Y' * (V : Mat (Fin N))
        = star (UY : Mat (Fin N)) * ((UX : Mat (Fin N)) * star (UX : Mat (Fin N))) * Y *
            ((UX : Mat (Fin N)) * star (UX : Mat (Fin N))) * (UY : Mat (Fin N)) := by
          simp only [V, Y', Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, mul_assoc]
      _ = star (UY : Mat (Fin N)) * Y * (UY : Mat (Fin N)) := by
          simp only [hUX, mul_one]
      _ = Matrix.diagonal (fun i ↦ (β i : ℂ)) := hY
  have hnorm : ‖D - Y'‖ = ‖X - Y‖ := by
    have hsub : D - Y' = Unitary.conjStarAlgAut ℂ (Mat (Fin N)) (star UX) (X - Y) := by
      simp [D, Y', hX, Unitary.conjStarAlgAut_apply, mul_sub, sub_mul]
    rw [hsub]
    exact StarAlgEquiv.norm_map _ _
  let b := (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
    Submodule.span ℂ (Set.range (fun r : {r : Fin N // j ≤ r} ↦ b r.1))
  let T₀ : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
    Submodule.span ℂ (Set.range (fun s : {s : Fin N // s ≤ j} ↦ b s.1))
  let TV : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    toCLM (V : Mat (Fin N))
  let eV : EuclideanSpace ℂ (Fin N) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
    LinearEquiv.ofLinearMap TV.toLinearMap (toCLM (star (V : Mat (Fin N)))).toLinearMap
      (LinearMap.ext fun w ↦ by
        change (toCLM (V : Mat (Fin N)) * toCLM (star (V : Mat (Fin N)))) w = w
        rw [← map_mul, Unitary.mul_star_self_of_mem V.property, map_one]
        rfl)
      (LinearMap.ext fun w ↦ by
        change (toCLM (star (V : Mat (Fin N))) * toCLM (V : Mat (Fin N))) w = w
        rw [← map_mul, Unitary.star_mul_self_of_mem V.property, map_one]
        rfl)
  let T : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := T₀.map (eV : _ →ₗ[ℂ] _)
  have hS_rank : Module.finrank ℂ S = Fintype.card {r : Fin N // j ≤ r} :=
    finrank_span_eq_card (b.linearIndependent.comp Subtype.val Subtype.val_injective)
  have hT_rank : Module.finrank ℂ T = Fintype.card {s : Fin N // s ≤ j} := by
    rw [LinearEquiv.finrank_map_eq eV T₀]
    exact finrank_span_eq_card (b.linearIndependent.comp Subtype.val Subtype.val_injective)
  have hcard : Fintype.card {r : Fin N // j ≤ r} + Fintype.card {s : Fin N // s ≤ j} = N + 1 := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hunion :
        Finset.univ.filter (fun r : Fin N ↦ j ≤ r) ∪ Finset.univ.filter (fun s : Fin N ↦ s ≤ j) =
          Finset.univ := by
      ext x
      simp [le_total]
    have hinter :
        Finset.univ.filter (fun r : Fin N ↦ j ≤ r) ∩ Finset.univ.filter (fun s : Fin N ↦ s ≤ j) =
          {j} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ by simp [h]⟩
    have := Finset.card_union_add_card_inter
      (Finset.univ.filter (fun r : Fin N ↦ j ≤ r))
      (Finset.univ.filter (fun s : Fin N ↦ s ≤ j))
    rw [hunion, hinter, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at this
    omega
  have hinf_pos : 0 < Module.finrank ℂ (S ⊓ T : Submodule ℂ (EuclideanSpace ℂ (Fin N))) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq S T
    have hle : Module.finrank ℂ (S ⊔ T : Submodule ℂ (EuclideanSpace ℂ (Fin N))) ≤ N := by
      simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le (S ⊔ T)
    omega
  have hinf_ne : (S ⊓ T : Submodule ℂ (EuclideanSpace ℂ (Fin N))) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  obtain ⟨hvS, hvT⟩ := hv_mem
  have hv_zero : ∀ r : Fin N, r < j → v.ofLp r = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hvS
    · rintro _ ⟨⟨r', hr'⟩, rfl⟩ r hr
      have hne : r ≠ r' := (lt_of_lt_of_le hr hr').ne
      simpa [b, EuclideanSpace.basisFun_apply] using hne
    · intro r _; simp
    · intro x y _ _ hx hy r hr; simp [hx r hr, hy r hr]
    · intro c x _ hx r hr; simp [hx r hr]
  obtain ⟨w, hwT₀, hwv⟩ := hvT
  have hwv' : TV w = v := hwv
  have hw_zero : ∀ s : Fin N, j < s → w.ofLp s = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hwT₀
    · rintro _ ⟨⟨s', hs'⟩, rfl⟩ s hs
      have hne : s ≠ s' := (lt_of_le_of_lt hs' hs).ne'
      simpa [b, EuclideanSpace.basisFun_apply] using hne
    · intro s _; simp
    · intro x y _ _ hx hy s hs; simp [hx s hs, hy s hs]
    · intro c x _ hx s hs; simp [hx s hs]
  have hTV_adj : ∀ y : EuclideanSpace ℂ (Fin N),
      ⟪TV w, y⟫_ℂ = ⟪w, toCLM (star (V : Mat (Fin N))) y⟫_ℂ := by
    intro y
    rw [← ContinuousLinearMap.adjoint_inner_right]
    congr 1
    exact congrArg (fun f : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) ↦ f y)
      (map_star toCLM (V : Mat (Fin N))).symm
  have hnorm_wv : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    have hinner : ⟪v, v⟫_ℂ = ⟪w, w⟫_ℂ := by
      rw [← hwv', hTV_adj]
      change ⟪w, (toCLM (star (V : Mat (Fin N))) * toCLM (V : Mat (Fin N))) w⟫_ℂ = ⟪w, w⟫_ℂ
      rw [← map_mul, Unitary.star_mul_self_of_mem V.property, map_one]
      rfl
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
  have hD_ge : α j * ‖v‖ ^ 2 ≤ Complex.re ⟪v, toCLM D v⟫_ℂ := by
    rw [re_inner_toEuclideanCLM_diagonal, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    by_cases hr : r < j
    · simp [hv_zero r hr]
    · exact mul_le_mul_of_nonneg_right (hα (not_lt.mp hr)) (sq_nonneg _)
  have hY'_le : Complex.re ⟪v, toCLM Y' v⟫_ℂ ≤ β j * ‖v‖ ^ 2 := by
    have hinner_Y' :
        ⟪v, toCLM Y' v⟫_ℂ =
          ⟪w, toCLM (Matrix.diagonal (fun i ↦ (β i : ℂ))) w⟫_ℂ := by
      rw [← hwv', hTV_adj]
      change ⟪w, (toCLM (star (V : Mat (Fin N))) * toCLM Y' * toCLM (V : Mat (Fin N))) w⟫_ℂ = _
      rw [← map_mul, ← map_mul, hY']
    rw [hinner_Y', re_inner_toEuclideanCLM_diagonal, ← hnorm_wv, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hs : j < s
    · simp [hw_zero s hs]
    · exact mul_le_mul_of_nonneg_right (hβ (not_lt.mp hs)) (sq_nonneg _)
  have hdiff : (α j - β j) * ‖v‖ ^ 2 ≤ ‖X - Y‖ * ‖v‖ ^ 2 := by
    calc
      (α j - β j) * ‖v‖ ^ 2 = α j * ‖v‖ ^ 2 - β j * ‖v‖ ^ 2 := by ring
      _ ≤ Complex.re ⟪v, toCLM D v⟫_ℂ -
            Complex.re ⟪v, toCLM Y' v⟫_ℂ := sub_le_sub hD_ge hY'_le
      _ = Complex.re ⟪v, toCLM (D - Y') v⟫_ℂ := by
            rw [map_sub, sub_apply, inner_sub_right, Complex.sub_re]
      _ ≤ ‖⟪v, toCLM (D - Y') v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖toCLM (D - Y') v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖toCLM (D - Y')‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖D - Y'‖ * ‖v‖ ^ 2 := by
            rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
      _ = ‖X - Y‖ * ‖v‖ ^ 2 := by rw [hnorm]
  exact le_of_mul_le_mul_right hdiff (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))

private lemma weyl_abs_sub_le_of_sorted_diagonal {N : ℕ} {X Y : Mat (Fin N)}
    {UX UY : Matrix.unitaryGroup (Fin N) ℂ} {α β : Fin N → ℝ}
    (hα : Monotone α) (hβ : Monotone β)
    (hX : star (UX : Mat (Fin N)) * X * (UX : Mat (Fin N)) = Matrix.diagonal (fun i ↦ (α i : ℂ)))
    (hY : star (UY : Mat (Fin N)) * Y * (UY : Mat (Fin N)) = Matrix.diagonal (fun i ↦ (β i : ℂ)))
    (j : Fin N) :
    |α j - β j| ≤ ‖X - Y‖ := by
  rw [abs_sub_le_iff]
  refine ⟨weyl_le_of_sorted_diagonal hα hβ hX hY j, ?_⟩
  rw [norm_sub_rev]
  exact weyl_le_of_sorted_diagonal hβ hα hY hX j

private def reindexStarAlgEquiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) : Mat ι ≃⋆ₐ[ℂ] Mat κ where
  __ := Matrix.reindexAlgEquiv ℂ ℂ e
  map_smul' c A := map_smul (Matrix.reindexAlgEquiv ℂ ℂ e) c A
  map_star' A := by
    ext i j
    simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]

private lemma amplify_diagonal (k : ℕ) (d : ι → ℂ) :
    amplify k (Matrix.diagonal d) = Matrix.diagonal (fun p : ι × Fin k ↦ d p.1) := by
  ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
  change Matrix.blockDiagonal (fun _ : Fin k ↦ Matrix.diagonal d) (i₁, r₁) (i₂, r₂) = _
  rw [Matrix.blockDiagonal_apply]
  by_cases hr : r₁ = r₂ <;> by_cases hi : i₁ = i₂ <;> simp [hr, hi]

private lemma reindexStarAlgEquiv_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (d : ι → ℂ) :
    reindexStarAlgEquiv e (Matrix.diagonal d) = Matrix.diagonal (d ∘ e.symm) := by
  ext i j
  simp [reindexStarAlgEquiv, Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.diagonal_apply, e.symm.injective.eq_iff]

/-- Marcoux, Sarkowicz, and Zhang (2025, arXiv:2508.13834), Corollary 3.5. Finite repetition preserves the orbit
distance of self-adjoint matrices of every positive order. -/
theorem unitary_orbit_amplification.variants.selfAdjoint {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Mat (Fin n)) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  have : NeZero k := ⟨hk.ne'⟩
  refine le_antisymm (orbitDist_amplify_le k A B) ?_
  obtain ⟨UA, α, hα, hUA⟩ := exists_unitary_sorted_diagonal A hA
  obtain ⟨UB, β, hβ, hUB⟩ := exists_unitary_sorted_diagonal B hB
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ |α i - β i|)
  have hM_nonneg : 0 ≤ M :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun i : Fin n ↦ |α i - β i|) (Finset.mem_univ ⟨0, hn⟩))
  have horbit_le_M : orbitDist A B ≤ M := by
    let U : Matrix.unitaryGroup (Fin n) ℂ := UB * star UA
    have hconj : A - star (U : Mat (Fin n)) * B * (U : Mat (Fin n)) =
        Unitary.conjStarAlgAut ℂ (Mat (Fin n)) UA
          (Matrix.diagonal (fun i ↦ ((α i - β i : ℝ) : ℂ))) := by
      have hA_eq : A = (UA : Mat (Fin n)) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
          star (UA : Mat (Fin n)) := by
        calc
          A = ((UA : Mat (Fin n)) * star (UA : Mat (Fin n))) * A *
                ((UA : Mat (Fin n)) * star (UA : Mat (Fin n))) := by
              simp [Unitary.mul_star_self_of_mem UA.property]
          _ = (UA : Mat (Fin n)) *
                (star (UA : Mat (Fin n)) * A * (UA : Mat (Fin n))) *
                star (UA : Mat (Fin n)) := by simp only [mul_assoc]
          _ = (UA : Mat (Fin n)) * Matrix.diagonal (fun i ↦ (α i : ℂ)) *
                star (UA : Mat (Fin n)) := by rw [hUA]
      have hB_eq : star (U : Mat (Fin n)) * B * (U : Mat (Fin n)) =
          (UA : Mat (Fin n)) * Matrix.diagonal (fun i ↦ (β i : ℂ)) *
            star (UA : Mat (Fin n)) := by
        calc
          star (U : Mat (Fin n)) * B * (U : Mat (Fin n))
            = (UA : Mat (Fin n)) *
                (star (UB : Mat (Fin n)) * B * (UB : Mat (Fin n))) *
                star (UA : Mat (Fin n)) := by
              simp only [U, Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, mul_assoc]
          _ = (UA : Mat (Fin n)) * Matrix.diagonal (fun i ↦ (β i : ℂ)) *
                star (UA : Mat (Fin n)) := by rw [hUB]
      rw [hA_eq, hB_eq, Unitary.conjStarAlgAut_apply, ← sub_mul, ← mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
    calc
      orbitDist A B ≤ ‖A - star (U : Mat (Fin n)) * B * (U : Mat (Fin n))‖ := orbitDist_le A B U
      _ = ‖Matrix.diagonal (fun i : Fin n ↦ ((α i - β i : ℝ) : ℂ))‖ := by
            rw [hconj]; exact StarAlgEquiv.norm_map _ _
      _ = ‖fun i : Fin n ↦ ((α i - β i : ℝ) : ℂ)‖ := Matrix.l2_opNorm_diagonal _
      _ ≤ M := by
            rw [pi_norm_le_iff_of_nonneg hM_nonneg]
            intro i
            simpa only [Complex.norm_real, Real.norm_eq_abs] using
              Finset.le_sup' (fun j : Fin n ↦ |α j - β j|) (Finset.mem_univ i)
  refine le_ciInf fun W ↦ horbit_le_M.trans ?_
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  let e : Fin n × Fin k ≃ Fin (n * k) := finProdFinEquiv
  let Φ : Mat (Fin n × Fin k) ≃⋆ₐ[ℂ] Mat (Fin (n * k)) := reindexStarAlgEquiv e
  let φ : Mat (Fin n) →⋆ₐ[ℂ] Mat (Fin (n * k)) := Φ.toStarAlgHom.comp (amplify (ι := Fin n) k)
  let mapU : Matrix.unitaryGroup (Fin n) ℂ → Matrix.unitaryGroup (Fin (n * k)) ℂ := fun U ↦
    ⟨φ (U : Mat (Fin n)),
      ⟨by simpa only [map_mul, map_star, map_one] using congrArg φ U.property.1,
        by simpa only [map_mul, map_star, map_one] using congrArg φ U.property.2⟩⟩
  let ΦW : Matrix.unitaryGroup (Fin (n * k)) ℂ :=
    ⟨Φ (W : Mat (Fin n × Fin k)),
      ⟨by simpa only [map_mul, map_star, map_one] using congrArg Φ W.property.1,
        by simpa only [map_mul, map_star, map_one] using congrArg Φ W.property.2⟩⟩
  let α' : Fin (n * k) → ℝ := fun idx ↦ α (e.symm idx).1
  let β' : Fin (n * k) → ℝ := fun idx ↦ β (e.symm idx).1
  have hfst_mono : Monotone (fun idx : Fin (n * k) ↦ (e.symm idx).1) := by
    intro idx₁ idx₂ hidx
    change idx₁.val / k ≤ idx₂.val / k
    exact Nat.div_le_div_right hidx
  have hα' : Monotone α' := hα.comp hfst_mono
  have hβ' : Monotone β' := hβ.comp hfst_mono
  let X : Mat (Fin (n * k)) := φ A
  let Y : Mat (Fin (n * k)) := star (ΦW : Mat (Fin (n * k))) * φ B * (ΦW : Mat (Fin (n * k)))
  have hX : star (mapU UA : Mat (Fin (n * k))) * X * (mapU UA : Mat (Fin (n * k))) =
      Matrix.diagonal (fun idx ↦ (α' idx : ℂ)) := by
    change star (φ (UA : Mat (Fin n))) * φ A * φ (UA : Mat (Fin n)) = _
    rw [← map_star, ← map_mul, ← map_mul, hUA]
    change Φ (amplify k (Matrix.diagonal (fun i ↦ (α i : ℂ)))) = _
    rw [amplify_diagonal, reindexStarAlgEquiv_diagonal]
    rfl
  have hY : star ((star ΦW * mapU UB : Matrix.unitaryGroup (Fin (n * k)) ℂ) : Mat (Fin (n * k))) *
      Y * ((star ΦW * mapU UB : Matrix.unitaryGroup (Fin (n * k)) ℂ) : Mat (Fin (n * k))) =
      Matrix.diagonal (fun idx ↦ (β' idx : ℂ)) := by
    have hΦW : (ΦW : Mat (Fin (n * k))) * star (ΦW : Mat (Fin (n * k))) = 1 :=
      Unitary.mul_star_self_of_mem ΦW.property
    calc
      star ((star ΦW * mapU UB : Matrix.unitaryGroup (Fin (n * k)) ℂ) : Mat (Fin (n * k))) *
          Y * ((star ΦW * mapU UB : Matrix.unitaryGroup (Fin (n * k)) ℂ) : Mat (Fin (n * k)))
        = star (mapU UB : Mat (Fin (n * k))) *
            ((ΦW : Mat (Fin (n * k))) * star (ΦW : Mat (Fin (n * k)))) * φ B *
            ((ΦW : Mat (Fin (n * k))) * star (ΦW : Mat (Fin (n * k)))) *
            (mapU UB : Mat (Fin (n * k))) := by
          simp only [Y, Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, mul_assoc]
      _ = star (φ (UB : Mat (Fin n))) * φ B * φ (UB : Mat (Fin n)) := by
          simp only [hΦW, mul_one, mapU]
      _ = φ (star (UB : Mat (Fin n)) * B * (UB : Mat (Fin n))) := by
          rw [map_mul, map_mul, map_star]
      _ = Matrix.diagonal (fun idx ↦ (β' idx : ℂ)) := by
          rw [hUB]
          change Φ (amplify k (Matrix.diagonal (fun i ↦ (β i : ℂ)))) = _
          rw [amplify_diagonal, reindexStarAlgEquiv_diagonal]
          rfl
  have hweyl := weyl_abs_sub_le_of_sorted_diagonal hα' hβ' hX hY (e (i, ⟨0, hk⟩))
  have hidx : (e.symm (e (i, ⟨0, hk⟩))).1 = i := by simp
  have hnorm_XY : ‖X - Y‖ =
      ‖amplify k A - star (W : Mat (Fin n × Fin k)) * amplify k B * (W : Mat (Fin n × Fin k))‖ := by
    have hEq : X - Y =
        Φ (amplify k A - star (W : Mat (Fin n × Fin k)) * amplify k B * (W : Mat (Fin n × Fin k))) := by
      simp only [X, Y, ΦW, φ, StarAlgHom.comp_apply, map_sub, map_mul, map_star]
      rfl
    rw [hEq]
    exact StarAlgEquiv.norm_map Φ _
  simpa only [α', β', hidx, hnorm_XY] using hweyl

end UnitaryOrbitAmplification
