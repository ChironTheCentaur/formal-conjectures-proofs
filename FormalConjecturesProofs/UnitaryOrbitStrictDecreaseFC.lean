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

public import FormalConjecturesProofs.UnitaryOrbitOrderTwoFC
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Unitary-orbit distance under finite matrix amplification: Strict decrease (Marcoux–Zhang Theorem 5.1)

Proves `UnitaryOrbitAmplification.unitary_orbit_amplification.variants.strict_decrease`:
there exist positive integers $n, k$ and matrices $A, B \in M_n(\mathbb{C})$ such that
$$\operatorname{orbitDist}(\operatorname{amplify} k \, A, \operatorname{amplify} k \, B) <
  \operatorname{orbitDist}(A, B).$$

## Construction and proof outline

For $r \ge 1$ and $m = 6r$ (matrix size $n = 2m = 12r$), define the continuous $2 \times 2$
dimension-drop path
$$f(t) = \begin{pmatrix} 10 t & \alpha(t) \\ 0 & 10 t \end{pmatrix}, \qquad
  \alpha(t) = \min(3t, 1, 3(1 - t)),$$
which is scalar at the endpoints $t = 0, 1$ and constant off-diagonal $1$ on the plateau
$[1/3, 2/3]$. Define two block-diagonal matrices $A, B \in M_{12r}(\mathbb{C})$:
- $A$ consists of $6r$ blocks $f\big(\frac{2j+1}{12r}\big)$ ($0 \le j < 6r$);
- $B$ consists of the $1 \times 1$ scalar $(0)$, $6r - 1$ blocks $f\big(\frac{j}{6r}\big)$
  ($1 \le j < 6r$), and the $1 \times 1$ scalar $(10)$.

1. **Upper bound for $k = 2$:** In $A^{(2)}$ and $B^{(2)}$, the two endpoint scalars $(0) \oplus (0)$
   and $(10) \oplus (10)$ of $B^{(2)}$ pair into $2 \times 2$ blocks $f(0)$ and $f(1)$, and an
   explicit permutation unitary $W \in U(24r)$ matches every $2 \times 2$ block of $A^{(2)}$ with
   one of $B^{(2)}$ at parameter distance $\frac{1}{12r}$, giving
   $\operatorname{orbitDist}(\operatorname{amplify} 2 \, A, \operatorname{amplify} 2 \, B) \le
   \frac{13}{12r}$.
2. **Universal lower bound for $k = 1$:** For any unitary $U \in U(12r)$, if
   $\|A - U^* B U\| \le \varepsilon := 10^{-5}$, then conjugating the spectral projection $Q_B$ of
   $B$ onto $\{0\} \cup \{s_j < 1/2\}$ (which has **odd** rank $6r - 1$) produces an orthogonal
   projection $P' = U^* Q_B U$ that almost commutes with the $*$-polynomials
   $N(A) = \frac{1}{2}[A, A^* A - A A^*]$ and $S(A) = \operatorname{Re}(A - N(A))$. An elementary
   Sylvester bound localizes $P'$ to be nearly $I$ on $t < 1/3$ and nearly $0$ on $t > 2/3$, while
   near-commutation with $N(A) = E_{12}$ on the plateau $[1/3, 2/3]$ forces $P'$ to be within
   operator norm $< 1$ of an orthogonal projection $Q$ of **even** rank $4r + 2 k_1$. Since two
   orthogonal projections at distance $< 1$ have equal rank, this yields $6r - 1 = 4r + 2 k_1$,
   a contradiction.

Choosing $r = 10^6$ gives $\frac{13}{12 \cdot 10^6} < 10^{-5} \le \operatorname{orbitDist}(A, B)$.
-/

@[expose] public section

namespace UnitaryOrbitAmplification

open scoped Matrix Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Part 1: Elementary Operator-Norm, Projection, and Sylvester Lemmas -/

private lemma amplify_apply (k : ℕ) (A : Mat ι) (p q : ι × Fin k) :
    amplify k A p q = if p.2 = q.2 then A p.1 q.1 else 0 := by
  change Matrix.blockDiagonal (fun _ : Fin k ↦ A) p q = _
  exact Matrix.blockDiagonal_apply _ p q

/-- Operator norm bound for a matrix supported on the graph of a permutation `π`. -/
private lemma norm_le_of_perm_support (E : Mat ι) (π : Equiv.Perm ι) {c : ℝ} (hc : 0 ≤ c)
    (hsupp : ∀ i j, j ≠ π i → E i j = 0) (hval : ∀ i, ‖E i (π i)‖ ≤ c) :
    ‖E‖ ≤ c := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E‖ ≤ c
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    calc ∑ i : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) E x) i‖ ^ 2
        = ∑ i : ι, ‖E i (π i) * x (π i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hmv : (Matrix.toEuclideanCLM (𝕜 := ℂ) E x) i = E i (π i) * x (π i) := by
            change ∑ j : ι, E i j * x j = E i (π i) * x (π i)
            rw [Finset.sum_eq_single (π i)]
            · intro j _ hj; rw [hsupp i j hj, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hmv]
      _ ≤ ∑ i : ι, c ^ 2 * ‖x (π i)‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hval i) 2) (sq_nonneg _)
      _ = ∑ j : ι, c ^ 2 * ‖x j‖ ^ 2 := Equiv.sum_comp π (fun j ↦ c ^ 2 * ‖x j‖ ^ 2)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) E x),
    mul_nonneg hc (norm_nonneg x)]

/-- Explicit unitary matrix associated to a permutation `σ : Equiv.Perm ι`. -/
private def permUnitary (σ : Equiv.Perm ι) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.of fun p q ↦ if σ p = q then (1 : ℂ) else 0, by
    refine ⟨?_, ?_⟩
    · ext p q
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ.symm p)]
      · simp [Equiv.apply_symm_apply]
      · intro r _ hr
        have hne : σ r ≠ p := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · ext p q
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ p)]
      · simp [eq_comm]
      · intro r _ hr
        simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h⟩

private lemma norm_unitary_conj (U : Matrix.unitaryGroup ι ℂ) (X : Mat ι) :
    ‖star (U : Mat ι) * X * (U : Mat ι)‖ = ‖X‖ := by
  rw [CStarRing.norm_mul_coe_unitary]
  calc ‖star (U : Mat ι) * X‖
      = ‖star (star (U : Mat ι) * X)‖ := (norm_star _).symm
    _ = ‖star X * (U : Mat ι)‖ := by rw [star_mul, star_star]
    _ = ‖star X‖ := CStarRing.norm_mul_coe_unitary (star X) U
    _ = ‖X‖ := norm_star _

private lemma conj_permUnitary_apply (σ : Equiv.Perm ι) (M : Mat ι) (p q : ι) :
    (star (permUnitary σ : Mat ι) * M * (permUnitary σ : Mat ι)) p q = M (σ.symm p) (σ.symm q) := by
  have h1 : (star (permUnitary σ : Mat ι) * M) p (σ.symm q) = M (σ.symm p) (σ.symm q) := by
    simp only [Matrix.mul_apply, permUnitary, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm p)]
    · simp
    · intro r _ hr
      have hne : σ r ≠ p := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm q)]
  · simp only [permUnitary, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte, mul_one]
    exact h1
  · intro r _ hr
    have hne : σ r ≠ q := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
    simp [permUnitary, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Principal/rectangular submatrix extracted via injective index maps has operator norm at most
that of the ambient matrix. -/
private lemma norm_submatrix_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Mat ι) (f g : κ → ι) (hf : Function.Injective f) (hg : Function.Injective g) :
    ‖Matrix.of (fun u v : κ ↦ M (f u) (g v))‖ ≤ ‖M‖ := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun u v ↦ M (f u) (g v))‖ ≤ ‖M‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  classical
  let y : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 (fun i : ι ↦ if h : ∃ v : κ, g v = i then x h.choose else 0)
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : ι, ‖y i‖ ^ 2 = ∑ i ∈ Finset.univ.image g, ‖y i‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hnot : ¬ ∃ v : κ, g v = i := by
          rintro ⟨v, rfl⟩
          exact hi (Finset.mem_image_of_mem g (Finset.mem_univ v))
        simp [y, hnot]
      rw [hsum, Finset.sum_image (fun a _ b _ h ↦ hg h)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hex : ∃ w : κ, g w = g v := ⟨v, rfl⟩
      have hch : hex.choose = v := hg hex.choose_spec
      simp [y, hex, hch]
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hle_y : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun u v ↦ M (f u) (g v)) x‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M y‖ := by
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun u v ↦ M (f u) (g v)) x‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcoord (u : κ) :
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun u v ↦ M (f u) (g v)) x) u =
            (Matrix.toEuclideanCLM (𝕜 := ℂ) M y) (f u) := by
        change ∑ v : κ, M (f u) (g v) * x v = ∑ j : ι, M (f u) j * y j
        have hsum : ∑ j : ι, M (f u) j * y j =
            ∑ j ∈ Finset.univ.image g, M (f u) j * y j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          have hnot : ¬ ∃ v : κ, g v = j := by
            rintro ⟨v, rfl⟩; exact hj (Finset.mem_image_of_mem g (Finset.mem_univ v))
          simp [y, hnot]
        rw [hsum, Finset.sum_image (fun a _ b _ h ↦ hg h)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hex : ∃ w : κ, g w = g v := ⟨v, rfl⟩
        have hch : hex.choose = v := hg hex.choose_spec
        simp [y, hex, hch]
      calc ∑ u : κ, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun u v ↦ M (f u) (g v)) x) u‖ ^ 2
          = ∑ u : κ, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M y) (f u)‖ ^ 2 :=
            Finset.sum_congr rfl fun u _ ↦ by rw [hcoord u]
        _ = ∑ i ∈ Finset.univ.image f, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M y) i‖ ^ 2 := by
            rw [Finset.sum_image (fun a _ b _ h ↦ hf h)]
        _ ≤ ∑ i : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M y) i‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun u v ↦ M (f u) (g v)) x),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M y)]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun u v ↦ M (f u) (g v)) x‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M y‖ := hle_y
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖M‖ * ‖x‖ := by rw [hy_norm]; rfl

/-- The operator norm of a Hermitian matrix equals the maximum absolute eigenvalue, and is attained
at some eigenvector. -/
private lemma exists_eigenvalue_norm_eq [Nonempty ι] {H : Mat ι} (hH : H.IsHermitian) :
    ∃ i : ι, |hH.eigenvalues i| = ‖H‖ := by
  let U := hH.eigenvectorUnitary
  have hdiag : star (U : Mat ι) * H * (U : Mat ι) = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    simpa only [Unitary.conjStarAlgAut_star_apply] using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hnorm : ‖H‖ = ‖fun i : ι ↦ (hH.eigenvalues i : ℂ)‖ := by
    have h1 : ‖star (U : Mat ι) * H * (U : Mat ι)‖ = ‖H‖ := norm_unitary_conj U H
    rw [← h1, hdiag, Matrix.l2_opNorm_diagonal]
    rfl
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j : ι ↦ |hH.eigenvalues j|)
    Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ ?_⟩
  · rw [hnorm]
    have := norm_le_pi_norm (fun j : ι ↦ (hH.eigenvalues j : ℂ)) i
    simpa [Complex.norm_real] using this
  · rw [hnorm]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ ?_
    simpa [Complex.norm_real] using hi j (Finset.mem_univ j)

/-- Elementary 4-line Sylvester bound: if `A₁, B₁` are Hermitian, `R₁, R₂` are orthogonal
projections with `T = R₁ * T * R₂`, `A₁ ≤ c₁ I` on `ran R₁`, `B₁ ≥ c₂ I` on `ran R₂` (`c₁ < c₂`),
then `(c₂ - c₁) * ‖T‖ ≤ ‖T * B₁ - A₁ * T‖`. -/
private lemma sylvester_bound [Nonempty ι] {A₁ B₁ R₁ R₂ T : Mat ι}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hR₁ : R₁.IsHermitian) (hR₁2 : R₁ * R₁ = R₁)
    (hR₂ : R₂.IsHermitian) (hR₂2 : R₂ * R₂ = R₂)
    (hT : T = R₁ * T * R₂)
    {c₁ c₂ : ℝ} (_hc : c₁ < c₂)
    (hA_le : ∀ y : EuclideanSpace ℂ ι, R₁ *ᵥ y.ofLp = y.ofLp →
      (inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) A₁ y)).re ≤ c₁ * ‖y‖ ^ 2)
    (hB_ge : ∀ x : EuclideanSpace ℂ ι, R₂ *ᵥ x.ofLp = x.ofLp →
      c₂ * ‖x‖ ^ 2 ≤ (inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) B₁ x)).re) :
    (c₂ - c₁) * ‖T‖ ≤ ‖T * B₁ - A₁ * T‖ := by
  by_cases hT0 : ‖T‖ = 0
  · rw [hT0, mul_zero]; exact norm_nonneg _
  have hs_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
  set H : Mat ι := star T * T
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    simp [H, star_mul]
  have hH_norm : ‖H‖ = ‖T‖ ^ 2 := by
    rw [sq]; exact CStarRing.norm_star_mul_self
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_norm_eq hH
  set x : EuclideanSpace ℂ ι := hH.eigenvectorBasis i₀
  have hx_norm : ‖x‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
  have hx_eig : H *ᵥ x.ofLp = (hH.eigenvalues i₀ : ℂ) • x.ofLp := by
    simpa [RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i₀
  -- Eigenvalue of `Tᴴ * T` is nonnegative, so `hH.eigenvalues i₀ = ‖T‖ ^ 2`
  have heig_nn : 0 ≤ hH.eigenvalues i₀ := by
    have hinner : inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) H x) =
        ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) T x‖ ^ 2 : ℝ) : ℂ) := by
      have hadj : Matrix.toEuclideanCLM (𝕜 := ℂ) H =
          star (Matrix.toEuclideanCLM (𝕜 := ℂ) T) * Matrix.toEuclideanCLM (𝕜 := ℂ) T := by
        simp [H, map_mul, map_star]
      rw [hadj, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    have hinner2 : inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) H x) = (hH.eigenvalues i₀ : ℂ) := by
      have hT_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) H x = (hH.eigenvalues i₀ : ℂ) • x := by
        apply PiLp.ext; intro j; exact congrFun hx_eig j
      rw [hT_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hx_norm]
      simp
    have hre := congrArg Complex.re (hinner2.symm.trans hinner)
    rw [Complex.ofReal_re, Complex.ofReal_re] at hre
    rw [hre]; positivity
  have heig_eq : hH.eigenvalues i₀ = ‖T‖ ^ 2 := by
    rw [← hH_norm, ← hi₀, abs_of_nonneg heig_nn]
  have hx_eig' : H *ᵥ x.ofLp = ((‖T‖ ^ 2 : ℝ) : ℂ) • x.ofLp := by
    rw [hx_eig, heig_eq]
  -- `x` lies in `ran R₂` and `y = T x` lies in `ran R₁`
  have hR₂H : R₂ * H = H := by
    have hTstar : star T = R₂ * star T * R₁ := by
      calc star T = star (R₁ * T * R₂) := by rw [← hT]
        _ = star R₂ * star T * star R₁ := by simp only [star_mul, mul_assoc]
        _ = R₂ * star T * R₁ := by
            simp only [Matrix.star_eq_conjTranspose, hR₁.eq, hR₂.eq]
    calc R₂ * H = R₂ * (star T * T) := rfl
      _ = R₂ * ((R₂ * star T * R₁) * T) := by conv_lhs => rw [hTstar]
      _ = (R₂ * R₂) * star T * R₁ * T := by simp only [mul_assoc]
      _ = (R₂ * star T * R₁) * T := by rw [hR₂2]
      _ = H := by rw [← hTstar]
  have hx_R₂ : R₂ *ᵥ x.ofLp = x.ofLp := by
    have h1 : ((‖T‖ ^ 2 : ℝ) : ℂ) • (R₂ *ᵥ x.ofLp) = ((‖T‖ ^ 2 : ℝ) : ℂ) • x.ofLp := by
      calc ((‖T‖ ^ 2 : ℝ) : ℂ) • (R₂ *ᵥ x.ofLp)
          = R₂ *ᵥ (((‖T‖ ^ 2 : ℝ) : ℂ) • x.ofLp) := (Matrix.mulVec_smul _ _ _).symm
        _ = R₂ *ᵥ (H *ᵥ x.ofLp) := by rw [← hx_eig']
        _ = (R₂ * H) *ᵥ x.ofLp := Matrix.mulVec_mulVec _ _ _
        _ = H *ᵥ x.ofLp := by rw [hR₂H]
        _ = ((‖T‖ ^ 2 : ℝ) : ℂ) • x.ofLp := hx_eig'
    have hne : ((‖T‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hs_pos).ne'
    exact smul_right_injective _ hne h1
  set y : EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (𝕜 := ℂ) T x
  have hy_R₁ : R₁ *ᵥ y.ofLp = y.ofLp := by
    have hR₁T : R₁ * T = T := by
      calc R₁ * T = R₁ * (R₁ * T * R₂) := by conv_lhs => rw [hT]
        _ = (R₁ * R₁) * T * R₂ := by simp only [mul_assoc]
        _ = R₁ * T * R₂ := by rw [hR₁2]
        _ = T := hT.symm
    change R₁ *ᵥ (T *ᵥ x.ofLp) = T *ᵥ x.ofLp
    rw [Matrix.mulVec_mulVec, hR₁T]
  have hy_norm : ‖y‖ = ‖T‖ := by
    have hsq : ‖y‖ ^ 2 = ‖T‖ ^ 2 := by
      have h1 : inner ℂ y y = ((‖T‖ ^ 2 : ℝ) : ℂ) := by
        have hTy : Matrix.toEuclideanCLM (𝕜 := ℂ) (star T) y = ((‖T‖ ^ 2 : ℝ) : ℂ) • x := by
          change Matrix.toEuclideanCLM (𝕜 := ℂ) (star T) (Matrix.toEuclideanCLM (𝕜 := ℂ) T x) = _
          have : (Matrix.toEuclideanCLM (𝕜 := ℂ) (star T) * Matrix.toEuclideanCLM (𝕜 := ℂ) T) x =
              Matrix.toEuclideanCLM (𝕜 := ℂ) H x := by rw [← map_mul]
          change (Matrix.toEuclideanCLM (𝕜 := ℂ) (star T) * Matrix.toEuclideanCLM (𝕜 := ℂ) T) x = _
          rw [this]
          apply PiLp.ext; intro j; exact congrFun hx_eig' j
        calc inner ℂ y y = inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) T x) y := rfl
          _ = inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) (star T) y) := by
              rw [map_star, ContinuousLinearMap.star_eq_adjoint,
                ContinuousLinearMap.adjoint_inner_right]
          _ = inner ℂ x (((‖T‖ ^ 2 : ℝ) : ℂ) • x) := by rw [hTy]
          _ = ((‖T‖ ^ 2 : ℝ) : ℂ) := by
              rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hx_norm]; simp
      have h2 : (inner ℂ y y).re = ‖y‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) y
      rw [← h2, h1, Complex.ofReal_re]
    nlinarith [norm_nonneg y, hs_pos]
  -- Evaluate `Re ⟨y, (T B₁ - A₁ T) x⟩`
  have hleft : (c₂ - c₁) * ‖T‖ ^ 2 ≤
      (inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) (T * B₁ - A₁ * T) x)).re := by
    have hsub : Matrix.toEuclideanCLM (𝕜 := ℂ) (T * B₁ - A₁ * T) x =
        Matrix.toEuclideanCLM (𝕜 := ℂ) T (Matrix.toEuclideanCLM (𝕜 := ℂ) B₁ x) -
        Matrix.toEuclideanCLM (𝕜 := ℂ) A₁ y := by
      simp [y, map_sub, map_mul]
    rw [hsub, inner_sub_right, Complex.sub_re]
    have hterm1 : inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) T (Matrix.toEuclideanCLM (𝕜 := ℂ) B₁ x)) =
        ((‖T‖ ^ 2 : ℝ) : ℂ) * inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) B₁ x) := by
      have hTy : Matrix.toEuclideanCLM (𝕜 := ℂ) (star T) y = ((‖T‖ ^ 2 : ℝ) : ℂ) • x := by
        have : (Matrix.toEuclideanCLM (𝕜 := ℂ) (star T) * Matrix.toEuclideanCLM (𝕜 := ℂ) T) x =
            Matrix.toEuclideanCLM (𝕜 := ℂ) H x := by rw [← map_mul]
        change (Matrix.toEuclideanCLM (𝕜 := ℂ) (star T) * Matrix.toEuclideanCLM (𝕜 := ℂ) T) x = _
        rw [this]
        apply PiLp.ext; intro j; exact congrFun hx_eig' j
      calc inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) T (Matrix.toEuclideanCLM (𝕜 := ℂ) B₁ x))
          = inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (star T) y)
              (Matrix.toEuclideanCLM (𝕜 := ℂ) B₁ x) := by
            rw [map_star, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left]
        _ = inner ℂ (((‖T‖ ^ 2 : ℝ) : ℂ) • x) (Matrix.toEuclideanCLM (𝕜 := ℂ) B₁ x) := by
            rw [hTy]
        _ = ((‖T‖ ^ 2 : ℝ) : ℂ) * inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) B₁ x) := by
            rw [inner_smul_left]; simp
    rw [hterm1]
    have hre1 : (((‖T‖ ^ 2 : ℝ) : ℂ) * inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) B₁ x)).re =
        ‖T‖ ^ 2 * (inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) B₁ x)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre1]
    have hB := hB_ge x hx_R₂
    rw [hx_norm, one_pow, mul_one] at hB
    have hA := hA_le y hy_R₁
    rw [hy_norm] at hA
    nlinarith [sq_nonneg ‖T‖]
  have hright : (inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) (T * B₁ - A₁ * T) x)).re ≤
      ‖T‖ * ‖T * B₁ - A₁ * T‖ := by
    calc (inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) (T * B₁ - A₁ * T) x)).re
        ≤ ‖inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) (T * B₁ - A₁ * T) x)‖ :=
          Complex.re_le_norm _
      _ ≤ ‖y‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (T * B₁ - A₁ * T) x‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (T * B₁ - A₁ * T)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖T‖ * ‖T * B₁ - A₁ * T‖ := by rw [hy_norm, hx_norm, mul_one]; rfl
  have _ := hA₁
  have _ := hB₁
  nlinarith

/-- If a Hermitian matrix `H` satisfies `‖H - H * H‖ ≤ δ` with `δ < 1/4`, then rounding its
eigenvalues at `1/2` yields an orthogonal projection `Q` with `‖H - Q‖ ≤ 2 * δ`. -/
private lemma exists_proj_near_of_sq_sub_small {H : Mat ι} (hH : H.IsHermitian) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ4 : δ < 1 / 4) (hsq : ‖H - H * H‖ ≤ δ) :
    ∃ Q : Mat ι, Q.IsHermitian ∧ Q * Q = Q ∧ ‖H - Q‖ ≤ 2 * δ := by
  let U := hH.eigenvectorUnitary
  let d : ι → ℝ := hH.eigenvalues
  have hU_diag : star (U : Mat ι) * H * (U : Mat ι) = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hU_sq : star (U : Mat ι) * (H - H * H) * (U : Mat ι) =
      Matrix.diagonal (fun i ↦ ((d i - d i * d i : ℝ) : ℂ)) := by
    have hHH : star (U : Mat ι) * (H * H) * (U : Mat ι) =
        (star (U : Mat ι) * H * (U : Mat ι)) * (star (U : Mat ι) * H * (U : Mat ι)) := by
      calc star (U : Mat ι) * (H * H) * (U : Mat ι)
          = star (U : Mat ι) * H * ((U : Mat ι) * star (U : Mat ι)) * H * (U : Mat ι) := by
            rw [U.property.2, mul_one]; simp only [mul_assoc]
        _ = (star (U : Mat ι) * H * (U : Mat ι)) * (star (U : Mat ι) * H * (U : Mat ι)) := by
            simp only [mul_assoc]
    rw [mul_sub, sub_mul, hHH, hU_diag, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  let q : ι → ℝ := fun i ↦ if 1 / 2 < d i then 1 else 0
  let Q : Mat ι := (U : Mat ι) * Matrix.diagonal (fun i ↦ (q i : ℂ)) * star (U : Mat ι)
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    simp only [Q, star_mul, star_star, mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hQ_idem : Q * Q = Q := by
    have hq2 : Matrix.diagonal (fun i ↦ (q i : ℂ)) * Matrix.diagonal (fun i ↦ (q i : ℂ)) =
        Matrix.diagonal (fun i ↦ (q i : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; simp only [q]; split_ifs <;> simp
    calc Q * Q
        = (U : Mat ι) * Matrix.diagonal (fun i ↦ (q i : ℂ)) *
            (star (U : Mat ι) * (U : Mat ι)) *
            Matrix.diagonal (fun i ↦ (q i : ℂ)) * star (U : Mat ι) := by
          simp only [Q, mul_assoc]
      _ = (U : Mat ι) * (Matrix.diagonal (fun i ↦ (q i : ℂ)) *
            Matrix.diagonal (fun i ↦ (q i : ℂ))) * star (U : Mat ι) := by
          rw [U.property.1, mul_one]; simp only [mul_assoc]
      _ = Q := by rw [hq2]
  have hQ_conj : star (U : Mat ι) * Q * (U : Mat ι) = Matrix.diagonal (fun i ↦ (q i : ℂ)) := by
    calc star (U : Mat ι) * Q * (U : Mat ι)
        = (star (U : Mat ι) * (U : Mat ι)) * Matrix.diagonal (fun i ↦ (q i : ℂ)) *
            (star (U : Mat ι) * (U : Mat ι)) := by simp only [Q, mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (q i : ℂ)) := by rw [U.property.1, one_mul, mul_one]
  refine ⟨Q, hQ_herm, hQ_idem, ?_⟩
  have hnorm_eq : ‖H - Q‖ = ‖fun i : ι ↦ ((d i - q i : ℝ) : ℂ)‖ := by
    have h1 : ‖star (U : Mat ι) * (H - Q) * (U : Mat ι)‖ = ‖H - Q‖ := norm_unitary_conj U (H - Q)
    have hsub : Matrix.diagonal (fun i ↦ (d i : ℂ)) - Matrix.diagonal (fun i ↦ (q i : ℂ)) =
        Matrix.diagonal (fun i ↦ ((d i - q i : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← h1, mul_sub, sub_mul, hU_diag, hQ_conj, hsub, Matrix.l2_opNorm_diagonal]
  rw [hnorm_eq]
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hdi : |d i - d i * d i| ≤ δ := by
    have h1 : ‖star (U : Mat ι) * (H - H * H) * (U : Mat ι)‖ = ‖H - H * H‖ :=
      norm_unitary_conj U (H - H * H)
    rw [hU_sq, Matrix.l2_opNorm_diagonal] at h1
    have h2 := norm_le_pi_norm (fun j : ι ↦ ((d j - d j * d j : ℝ) : ℂ)) i
    rw [h1, Complex.norm_real, Real.norm_eq_abs] at h2
    exact h2.trans hsq
  have habs := abs_le.mp hdi
  dsimp only [q]
  split_ifs with hgt
  · -- `1/2 < d i`, so `|d i - 1| = |d i - d i ^ 2| / d i ≤ 2 * δ`
    have hpos : 1 / 2 < d i := hgt
    rw [abs_le]
    constructor <;> nlinarith
  · -- `d i ≤ 1/2`, so `1 - d i ≥ 1/2`, so `|d i| = |d i - d i ^ 2| / (1 - d i) ≤ 2 * δ`
    push Not at hgt
    rw [abs_le]
    constructor <;> nlinarith

/-- Two orthogonal projections at operator-norm distance `< 1` have the same trace. -/
private lemma trace_eq_of_proj_norm_sub_lt_one {P Q : Mat ι}
    (hP : P.IsHermitian) (hP2 : P * P = P)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (hdist : ‖P - Q‖ < 1) :
    P.trace = Q.trace := by
  have heig01 : ∀ {R : Mat ι} (hR : R.IsHermitian), R * R = R →
      ∀ i : ι, hR.eigenvalues i = 0 ∨ hR.eigenvalues i = 1 := by
    intro R hR hR2 i
    set y := hR.eigenvectorBasis i
    set d := hR.eigenvalues i
    have hy_eig : R *ᵥ y.ofLp = (d : ℂ) • y.ofLp := by
      simpa [RCLike.real_smul_eq_coe_smul] using hR.mulVec_eigenvectorBasis i
    have hsq : ((d : ℂ) * (d : ℂ)) • y.ofLp = (d : ℂ) • y.ofLp := by
      calc ((d : ℂ) * (d : ℂ)) • y.ofLp
          = (d : ℂ) • (R *ᵥ y.ofLp) := by rw [hy_eig, smul_smul]
        _ = R *ᵥ ((d : ℂ) • y.ofLp) := (Matrix.mulVec_smul _ _ _).symm
        _ = (R * R) *ᵥ y.ofLp := by rw [← hy_eig, Matrix.mulVec_mulVec]
        _ = (d : ℂ) • y.ofLp := by rw [hR2, hy_eig]
    have hy_ne : y.ofLp ≠ 0 := by
      intro h0
      have h1 : ‖y‖ = 1 := hR.eigenvectorBasis.orthonormal.1 i
      have h2 : y = 0 := PiLp.ext fun j ↦ congrFun h0 j
      rw [h2, norm_zero] at h1
      norm_num at h1
    have hd_eq : (d : ℂ) * (d : ℂ) = (d : ℂ) := smul_left_injective ℂ hy_ne hsq
    have hd_real : d * d = d := by exact_mod_cast hd_eq
    have : d * (d - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  let SP : Finset ι := Finset.univ.filter (fun i ↦ hP.eigenvalues i = 1)
  let SQ : Finset ι := Finset.univ.filter (fun i ↦ hQ.eigenvalues i = 1)
  have htrP : P.trace = (SP.card : ℂ) := by
    rw [hP.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    have hsum : ∑ i : ι, (hP.eigenvalues i : ℂ) =
        ∑ i : ι, (if hP.eigenvalues i = 1 then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases heig01 hP hP2 i with h | h <;> simp [h]
    rw [hsum, Finset.sum_boole]
  have htrQ : Q.trace = (SQ.card : ℂ) := by
    rw [hQ.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    have hsum : ∑ i : ι, (hQ.eigenvalues i : ℂ) =
        ∑ i : ι, (if hQ.eigenvalues i = 1 then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases heig01 hQ hQ2 i with h | h <;> simp [h]
    rw [hsum, Finset.sum_boole]
  -- Helper: `card SP ≤ card SQ` whenever `‖P - Q‖ < 1`
  have hle : ∀ {R₁ R₂ : Mat ι} (hR₁ : R₁.IsHermitian) (hR₁2 : R₁ * R₁ = R₁)
      (hR₂ : R₂.IsHermitian) (hR₂2 : R₂ * R₂ = R₂),
      ‖R₁ - R₂‖ < 1 →
      (Finset.univ.filter (fun i ↦ hR₁.eigenvalues i = 1)).card ≤
        (Finset.univ.filter (fun i ↦ hR₂.eigenvalues i = 1)).card := by
    intro R₁ R₂ hR₁ hR₁2 hR₂ hR₂2 hlt
    by_contra hgt
    push Not at hgt
    let S₁ : Finset ι := Finset.univ.filter (fun i ↦ hR₁.eigenvalues i = 1)
    let S₂ : Finset ι := Finset.univ.filter (fun i ↦ hR₂.eigenvalues i = 0)
    have hS₂_card : S₂.card + (Finset.univ.filter (fun i ↦ hR₂.eigenvalues i = 1)).card =
        Fintype.card ι := by
      have hdisj : Disjoint S₂ (Finset.univ.filter (fun i ↦ hR₂.eigenvalues i = 1)) := by
        rw [Finset.disjoint_filter]
        intro i _ h0 h1; linarith
      have hunion : S₂ ∪ Finset.univ.filter (fun i ↦ hR₂.eigenvalues i = 1) = Finset.univ := by
        ext i; simp only [S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact heig01 hR₂ hR₂2 i
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    let V₁ : Submodule ℂ (EuclideanSpace ℂ ι) :=
      Submodule.span ℂ (Set.range fun i : S₁ ↦ hR₁.eigenvectorBasis i.1)
    let V₂ : Submodule ℂ (EuclideanSpace ℂ ι) :=
      Submodule.span ℂ (Set.range fun i : S₂ ↦ hR₂.eigenvectorBasis i.1)
    have hV₁_dim : Module.finrank ℂ V₁ = S₁.card := by
      have hind : LinearIndependent ℂ (fun i : S₁ ↦ hR₁.eigenvectorBasis i.1) :=
        hR₁.eigenvectorBasis.orthonormal.linearIndependent.comp _ Subtype.val_injective
      rw [finrank_span_eq_card hind, Fintype.card_coe]
    have hV₂_dim : Module.finrank ℂ V₂ = S₂.card := by
      have hind : LinearIndependent ℂ (fun i : S₂ ↦ hR₂.eigenvectorBasis i.1) :=
        hR₂.eigenvectorBasis.orthonormal.linearIndependent.comp _ Subtype.val_injective
      rw [finrank_span_eq_card hind, Fintype.card_coe]
    have hinf_pos : 0 < Module.finrank ℂ (V₁ ⊓ V₂ : Submodule ℂ (EuclideanSpace ℂ ι)) := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
      have hsup_le : Module.finrank ℂ (V₁ ⊔ V₂ : Submodule ℂ (EuclideanSpace ℂ ι)) ≤
          Fintype.card ι := by
        calc Module.finrank ℂ (V₁ ⊔ V₂ : Submodule ℂ (EuclideanSpace ℂ ι))
            ≤ Module.finrank ℂ (EuclideanSpace ℂ ι) := Submodule.finrank_le _
          _ = Fintype.card ι := finrank_euclideanSpace
      have hgt' : (Finset.univ.filter (fun i ↦ hR₂.eigenvalues i = 1)).card < S₁.card := hgt
      omega
    have hinf_ne : (V₁ ⊓ V₂ : Submodule ℂ (EuclideanSpace ℂ ι)) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hinf_pos
      omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    have hv_V₁ : Matrix.toEuclideanCLM (𝕜 := ℂ) R₁ v = v := by
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [map_add, hx, hy]) (fun a x _ hx ↦ by rw [map_smul, hx]) hv_mem.1
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      have hi1 : hR₁.eigenvalues i = 1 := (Finset.mem_filter.mp hi).2
      apply PiLp.ext; intro j
      have := congrFun (hR₁.mulVec_eigenvectorBasis i) j
      simpa [hi1] using this
    have hv_V₂ : Matrix.toEuclideanCLM (𝕜 := ℂ) R₂ v = 0 := by
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [map_add, hx, hy, add_zero]) (fun a x _ hx ↦ by rw [map_smul, hx, smul_zero]) hv_mem.2
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      have hi0 : hR₂.eigenvalues i = 0 := (Finset.mem_filter.mp hi).2
      apply PiLp.ext; intro j
      have := congrFun (hR₂.mulVec_eigenvectorBasis i) j
      simpa [hi0] using this
    have hnorm_v : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R₁ - R₂) v‖ = ‖v‖ := by
      rw [map_sub, FunLike.coe_sub, Pi.sub_apply, hv_V₁, hv_V₂, sub_zero]
    have hle_op : ‖v‖ ≤ ‖R₁ - R₂‖ * ‖v‖ := by
      calc ‖v‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R₁ - R₂) v‖ := hnorm_v.symm
        _ ≤ ‖R₁ - R₂‖ * ‖v‖ := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (R₁ - R₂)) v
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    nlinarith
  have h1 := hle hP hP2 hQ hQ2 hdist
  have h2 := hle hQ hQ2 hP hP2 (by rwa [norm_sub_rev])
  rw [htrP, htrQ, le_antisymm h1 h2]

/-! ### Part 2: Explicit Dimension-Drop Family `A r, B r : Mat (Fin (12 * r))` -/

/-- Piecewise-linear plateau bump function `α(t) = min(3t, 1, 3(1-t))` on `[0, 1]`. -/
private noncomputable def bump (t : ℝ) : ℝ :=
  min (3 * t) (min 1 (3 * (1 - t)))

private lemma bump_zero : bump 0 = 0 := by
  simp [bump]

private lemma bump_one : bump 1 = 0 := by
  simp [bump]

private lemma bump_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ bump t := by
  simp only [bump, le_min_iff]
  constructor <;> [linarith; constructor <;> linarith]

private lemma bump_le_one (t : ℝ) : bump t ≤ 1 :=
  (min_le_right _ _).trans (min_le_left _ _)

private lemma bump_eq_one {t : ℝ} (h1 : 1 / 3 ≤ t) (h2 : t ≤ 2 / 3) : bump t = 1 := by
  simp only [bump]
  have ha : 1 ≤ 3 * t := by linarith
  have hb : 1 ≤ 3 * (1 - t) := by linarith
  rw [min_eq_left hb, min_eq_right ha]

private lemma bump_lip (t s : ℝ) : |bump t - bump s| ≤ 3 * |t - s| := by
  simp only [bump]
  have h1 : |min 1 (3 * (1 - t)) - min 1 (3 * (1 - s))| ≤ 3 * |t - s| := by
    rw [abs_le]
    have hab := abs_le.mp (le_refl |t - s|)
    constructor
    · rw [le_sub_iff_add_le, le_min_iff]
      constructor
      · linarith [min_le_left (1 : ℝ) (3 * (1 - s)), abs_nonneg (t - s)]
      · linarith [min_le_right (1 : ℝ) (3 * (1 - s)), hab.2]
    · rw [sub_le_iff_le_add]
      by_cases h : (1 : ℝ) ≤ 3 * (1 - s)
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (by linarith [abs_nonneg (t - s)])
      · push Not at h
        rw [min_eq_right h.le]
        exact (min_le_right _ _).trans (by linarith [hab.1])
  rw [abs_le]
  have hab := abs_le.mp (le_refl |t - s|)
  have h1ab := abs_le.mp h1
  constructor
  · rw [le_sub_iff_add_le, le_min_iff]
    constructor
    · linarith [min_le_left (3 * s) (min 1 (3 * (1 - s))), hab.1]
    · linarith [min_le_right (3 * s) (min 1 (3 * (1 - s))), h1ab.1]
  · rw [sub_le_iff_le_add]
    by_cases h : 3 * s ≤ min 1 (3 * (1 - s))
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith [hab.2])
    · push Not at h
      rw [min_eq_right h.le]
      exact (min_le_right _ _).trans (by linarith [h1ab.2])

/-- Grid point for the `j`-th `2 × 2` block of `A r` (`0 ≤ j < 6r`). -/
private noncomputable def tA (r : ℕ) (j : ℕ) : ℝ :=
  (2 * (j : ℝ) + 1) / (12 * (r : ℝ))

/-- Grid point for the `j`-th `2 × 2` block of `B r` (`1 ≤ j < 6r`), with endpoints `0` and `1`. -/
private noncomputable def sB (r : ℕ) (j : ℕ) : ℝ :=
  (j : ℝ) / (6 * (r : ℝ))

/-- The matrix `A r : Mat (Fin (12 * r))`: `6r` blocks `f(tA r j)` on `(2j, 2j+1)`. -/
private noncomputable def matA (r : ℕ) : Mat (Fin (12 * r)) :=
  Matrix.of fun i j ↦
    if i.val = j.val then ((10 * tA r (i.val / 2) : ℝ) : ℂ)
    else if i.val % 2 = 0 ∧ j.val = i.val + 1 then ((bump (tA r (i.val / 2)) : ℝ) : ℂ)
    else 0

/-- The matrix `B r : Mat (Fin (12 * r))`: `(0)`, then `6r - 1` blocks `f(sB r j)` on `(2j-1, 2j)`,
then `(10)`. -/
private noncomputable def matB (r : ℕ) : Mat (Fin (12 * r)) :=
  Matrix.of fun i j ↦
    if i.val = j.val then
      if i.val = 0 then 0
      else if i.val + 1 = 12 * r then 10
      else ((10 * sB r ((i.val + 1) / 2) : ℝ) : ℂ)
    else if i.val % 2 = 1 ∧ i.val + 1 < 12 * r ∧ j.val = i.val + 1 then
      ((bump (sB r ((i.val + 1) / 2)) : ℝ) : ℂ)
    else 0

/-! ### Part 3: Upper Bound `orbitDist (amplify 2 (matA r)) (amplify 2 (matB r)) ≤ 13 / (12 * r)` -/

/-- Explicit permutation matching `2 × 2` blocks of `amplify 2 (matA r)` with `amplify 2 (matB r)`. -/
private def matchPerm (r : ℕ) (hr : 0 < r) : Equiv.Perm (Fin (12 * r) × Fin 2) :=
  { toFun := fun ⟨i, c⟩ ↦
      if c = 0 then
        if h0 : i.val = 0 then (⟨0, by omega⟩, 0)
        else if h1 : i.val = 1 then (⟨0, by omega⟩, 1)
        else (⟨i.val - 1, by omega⟩, 0)
      else
        if h2 : i.val + 2 = 12 * r then (⟨12 * r - 1, by omega⟩, 0)
        else if h1 : i.val + 1 = 12 * r then (⟨12 * r - 1, by omega⟩, 1)
        else (⟨i.val + 1, by omega⟩, 1)
    invFun := fun ⟨i, c⟩ ↦
      if h0 : i.val = 0 then
        if c = 0 then (⟨0, by omega⟩, 0) else (⟨1, by omega⟩, 0)
      else if h1 : i.val + 1 = 12 * r then
        if c = 0 then (⟨12 * r - 2, by omega⟩, 1) else (⟨12 * r - 1, by omega⟩, 1)
      else if c = 0 then
        (⟨i.val + 1, by omega⟩, 0)
      else
        (⟨i.val - 1, by omega⟩, 1)
    left_inv := fun ⟨⟨i, hi⟩, c⟩ ↦ by
      rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl <;> dsimp only
      · simp only [↓reduceIte]
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases h1 : i = 1
          · subst h1; simp
          · simp only [h0, h1, ↓reduceDIte, show i - 1 ≠ 0 by omega,
              show i - 1 + 1 ≠ 12 * r by omega, ↓reduceIte]
            exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · simp only [one_ne_zero, ↓reduceIte]
        by_cases h2 : i + 2 = 12 * r
        · simp only [h2, ↓reduceDIte, show 12 * r - 1 ≠ 0 by omega,
            show 12 * r - 1 + 1 = 12 * r by omega, ↓reduceIte]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
        · by_cases h1 : i + 1 = 12 * r
          · simp only [h2, h1, ↓reduceDIte, show 12 * r - 1 ≠ 0 by omega,
              show 12 * r - 1 + 1 = 12 * r by omega, one_ne_zero, ↓reduceIte]
            exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
          · simp only [h2, h1, ↓reduceDIte, show i + 1 ≠ 0 by omega,
              one_ne_zero, ↓reduceIte]
            exact Prod.ext (Fin.ext (by dsimp)) rfl
    right_inv := fun ⟨⟨i, hi⟩, c⟩ ↦ by
      rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl <;> dsimp only
      · by_cases h0 : i = 0
        · subst h0; simp
        · by_cases h1 : i + 1 = 12 * r
          · simp only [h0, h1, ↓reduceDIte, ↓reduceIte, one_ne_zero,
              show 12 * r - 2 + 2 = 12 * r by omega]
            exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
          · simp only [h0, h1, ↓reduceDIte, ↓reduceIte, show i + 1 ≠ 0 by omega,
              show i + 1 ≠ 1 by omega]
            exact Prod.ext (Fin.ext (by dsimp)) rfl
      · by_cases h0 : i = 0
        · subst h0; simp
        · by_cases h1 : i + 1 = 12 * r
          · simp only [h0, h1, ↓reduceDIte, one_ne_zero, ↓reduceIte,
              show 12 * r - 1 + 2 ≠ 12 * r by omega, show 12 * r - 1 + 1 = 12 * r by omega]
            exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
          · simp only [h0, h1, ↓reduceDIte, one_ne_zero, ↓reduceIte,
              show i - 1 + 2 ≠ 12 * r by omega, show i - 1 + 1 ≠ 12 * r by omega]
            exact Prod.ext (Fin.ext (by dsimp; omega)) rfl }

/-- Involution pairing each even index `2j` with `2j+1` inside each copy of `Fin (12 * r) × Fin 2`. -/
private def pairSwap (r : ℕ) : Equiv.Perm (Fin (12 * r) × Fin 2) :=
  { toFun := fun ⟨i, c⟩ ↦
      (if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩, c)
    invFun := fun ⟨i, c⟩ ↦
      (if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩, c)
    left_inv := fun ⟨⟨i, hi⟩, c⟩ ↦ by
      dsimp only
      by_cases h : i % 2 = 0
      · simp only [h, ↓reduceDIte, show ¬ (i + 1) % 2 = 0 by omega]
        exact Prod.ext (Fin.ext (by dsimp)) rfl
      · simp only [h, ↓reduceDIte, show (i - 1) % 2 = 0 by omega]
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    right_inv := fun ⟨⟨i, hi⟩, c⟩ ↦ by
      dsimp only
      by_cases h : i % 2 = 0
      · simp only [h, ↓reduceDIte, show ¬ (i + 1) % 2 = 0 by omega]
        exact Prod.ext (Fin.ext (by dsimp)) rfl
      · simp only [h, ↓reduceDIte, show (i - 1) % 2 = 0 by omega]
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl }

private lemma orbitDist_amplify_two_le (r : ℕ) (hr : 0 < r) :
    orbitDist (amplify 2 (matA r)) (amplify 2 (matB r)) ≤ 13 / (12 * (r : ℝ)) := by
  let σ := (matchPerm r hr).symm
  let W := permUnitary σ
  refine (orbitDist_le _ _ W).trans ?_
  set D : Mat (Fin (12 * r) × Fin 2) :=
    amplify 2 (matA r) -
      star (W : Mat (Fin (12 * r) × Fin 2)) * amplify 2 (matB r) * (W : Mat (Fin (12 * r) × Fin 2))
  have hD_apply (p q : Fin (12 * r) × Fin 2) :
      D p q = amplify 2 (matA r) p q - amplify 2 (matB r) (matchPerm r hr p) (matchPerm r hr q) := by
    simp only [D, Matrix.sub_apply, W, conj_permUnitary_apply, σ, Equiv.symm_symm]
  -- Split `D = diag(d) + E` where `E` is supported on `q = pairSwap r p`
  let d : Fin (12 * r) × Fin 2 → ℂ := fun p ↦ D p p
  let E : Mat (Fin (12 * r) × Fin 2) := D - Matrix.diagonal d
  have hsplit : D = Matrix.diagonal d + E := by simp [E]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hd_bound : ∀ p : Fin (12 * r) × Fin 2, ‖d p‖ ≤ 10 / (12 * (r : ℝ)) := by
    rintro ⟨⟨i, hi⟩, c⟩
    dsimp only [d]
    rw [hD_apply]
    simp only [amplify_apply, ↓reduceIte]
    have hA : matA r ⟨i, hi⟩ ⟨i, hi⟩ = ((10 * tA r (i / 2) : ℝ) : ℂ) := by
      simp [matA]
    rw [hA]
    rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
    · -- copy c = 0
      by_cases hi0 : i = 0
      · subst hi0
        have hB : matB r (matchPerm r hr (⟨0, hi⟩, 0)).1 (matchPerm r hr (⟨0, hi⟩, 0)).1 = 0 := by
          simp [matchPerm, matB]
        rw [hB, sub_zero, Complex.norm_real, Real.norm_eq_abs, tA]
        have : (10 * ((2 * ((0 / 2 : ℕ) : ℝ) + 1) / (12 * (r : ℝ))) : ℝ) = 10 / (12 * (r : ℝ)) := by
          norm_num; ring
        rw [this, abs_of_nonneg (by positivity)]
      · by_cases hi1 : i = 1
        · subst hi1
          have hB : matB r (matchPerm r hr (⟨1, hi⟩, 0)).1 (matchPerm r hr (⟨1, hi⟩, 0)).1 = 0 := by
            simp [matchPerm, matB]
          rw [hB, sub_zero, Complex.norm_real, Real.norm_eq_abs, tA]
          have : (10 * ((2 * ((1 / 2 : ℕ) : ℝ) + 1) / (12 * (r : ℝ))) : ℝ) = 10 / (12 * (r : ℝ)) := by
            norm_num; ring
          rw [this, abs_of_nonneg (by positivity)]
        · have hge2 : 2 ≤ i := by omega
          have hB : matB r (matchPerm r hr (⟨i, hi⟩, 0)).1 (matchPerm r hr (⟨i, hi⟩, 0)).1 =
              ((10 * sB r (i / 2) : ℝ) : ℂ) := by
            have h1 : (matchPerm r hr (⟨i, hi⟩, 0)).1.val = i - 1 := by
              simp [matchPerm, hi0, hi1]
            have h2 : i - 1 ≠ 0 := by omega
            have h3 : (i - 1) + 1 ≠ 12 * r := by omega
            have h4 : ((i - 1) + 1) / 2 = i / 2 := by omega
            simp [matB, h1, h2, h3, h4]
          rw [hB, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, tA, sB]
          have hdiff : 10 * ((2 * ((i / 2 : ℕ) : ℝ) + 1) / (12 * (r : ℝ))) -
              10 * (((i / 2 : ℕ) : ℝ) / (6 * (r : ℝ))) = 10 / (12 * (r : ℝ)) := by
            field_simp; ring
          rw [hdiff, abs_of_nonneg (by positivity)]
    · -- copy c = 1
      by_cases hi2 : i + 2 = 12 * r
      · have hB : matB r (matchPerm r hr (⟨i, hi⟩, 1)).1 (matchPerm r hr (⟨i, hi⟩, 1)).1 = 10 := by
          have h1 : (matchPerm r hr (⟨i, hi⟩, 1)).1.val = 12 * r - 1 := by
            simp [matchPerm, hi2]
          have h2 : 12 * r - 1 ≠ 0 := by omega
          have h3 : (12 * r - 1) + 1 = 12 * r := by omega
          simp [matB, h1, h2, h3]
        have hdiv : i / 2 = 6 * r - 1 := by omega
        rw [hB, hdiv, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, tA]
        have hcast : ((6 * r - 1 : ℕ) : ℝ) = 6 * (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]
        have hdiff : 10 * ((2 * (6 * (r : ℝ) - 1) + 1) / (12 * (r : ℝ))) - 10 =
            -(10 / (12 * (r : ℝ))) := by
          field_simp; ring
        rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
      · by_cases hi1 : i + 1 = 12 * r
        · have hB : matB r (matchPerm r hr (⟨i, hi⟩, 1)).1 (matchPerm r hr (⟨i, hi⟩, 1)).1 = 10 := by
            have h1 : (matchPerm r hr (⟨i, hi⟩, 1)).1.val = 12 * r - 1 := by
              simp [matchPerm, hi2, hi1]
            have h2 : 12 * r - 1 ≠ 0 := by omega
            have h3 : (12 * r - 1) + 1 = 12 * r := by omega
            simp [matB, h1, h2, h3]
          have hdiv : i / 2 = 6 * r - 1 := by omega
          rw [hB, hdiv, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, tA]
          have hcast : ((6 * r - 1 : ℕ) : ℝ) = 6 * (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast]
          have hdiff : 10 * ((2 * (6 * (r : ℝ) - 1) + 1) / (12 * (r : ℝ))) - 10 =
              -(10 / (12 * (r : ℝ))) := by
            field_simp; ring
          rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
        · have hB : matB r (matchPerm r hr (⟨i, hi⟩, 1)).1 (matchPerm r hr (⟨i, hi⟩, 1)).1 =
              ((10 * sB r (i / 2 + 1) : ℝ) : ℂ) := by
            have h1 : (matchPerm r hr (⟨i, hi⟩, 1)).1.val = i + 1 := by
              simp [matchPerm, hi2, hi1]
            have h3 : (i + 1) + 1 ≠ 12 * r := by omega
            have h4 : ((i + 1) + 1) / 2 = i / 2 + 1 := by omega
            simp [matB, h1, h3, h4]
          rw [hB, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, tA, sB]
          have hdiff : 10 * ((2 * ((i / 2 : ℕ) : ℝ) + 1) / (12 * (r : ℝ))) -
              10 * (((i / 2 + 1 : ℕ) : ℝ) / (6 * (r : ℝ))) = -(10 / (12 * (r : ℝ))) := by
            push_cast; field_simp; ring
          rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  have hE_supp : ∀ p q : Fin (12 * r) × Fin 2, q ≠ pairSwap r p → E p q = 0 := by
    rintro ⟨⟨i, hi⟩, c⟩ ⟨⟨j, hj⟩, c'⟩ hne
    simp only [E, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases hpq : ((⟨i, hi⟩, c) : Fin (12 * r) × Fin 2) = (⟨j, hj⟩, c')
    · rw [hpq]; simp [d]
    · simp only [hpq, ↓reduceIte, sub_zero, hD_apply]
      have hA0 : amplify 2 (matA r) (⟨i, hi⟩, c) (⟨j, hj⟩, c') = 0 := by
        rw [amplify_apply]
        split_ifs with hcc
        · subst hcc
          have hij : i ≠ j := fun h ↦ hpq (by cases h; rfl)
          simp only [matA, Matrix.of_apply, hij, ↓reduceIte]
          split_ifs with hstep
          · exfalso; apply hne
            ext
            · simp [pairSwap, hstep.1, hstep.2]
            · rfl
          · rfl
        · rfl
      have hB0 : amplify 2 (matB r) (matchPerm r hr (⟨i, hi⟩, c))
          (matchPerm r hr (⟨j, hj⟩, c')) = 0 := by
        rw [amplify_apply]
        split_ifs with hcc
        · have hij : (matchPerm r hr (⟨i, hi⟩, c)).1.val ≠ (matchPerm r hr (⟨j, hj⟩, c')).1.val := by
            intro h
            have heq : matchPerm r hr (⟨i, hi⟩, c) = matchPerm r hr (⟨j, hj⟩, c') :=
              Prod.ext (Fin.ext h) hcc
            exact hpq ((matchPerm r hr).injective heq)
          simp only [matB, Matrix.of_apply, hij, ↓reduceIte]
          split_ifs with hstep
          · exfalso; apply hne
            rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl <;>
            rcases (show c' = 0 ∨ c' = 1 by fin_cases c' <;> simp) with rfl | rfl <;>
            simp only [matchPerm, Equiv.coe_fn_mk, ↓reduceIte, one_ne_zero] at hcc hstep
            · split_ifs at hcc hstep
              all_goals
                dsimp only at hcc hstep
                first
                  | (simp at hcc; done)
                  | (simp at hstep; done)
                  | omega
                  | (have hi_ev : i % 2 = 0 := by omega
                     exact Prod.ext (Fin.ext (by simp only [pairSwap, Equiv.coe_fn_mk, hi_ev, ↓reduceDIte]; omega)) rfl)
            · split_ifs at hcc hstep
              all_goals
                dsimp only at hcc hstep
                first | (simp at hcc; done) | (simp at hstep; done) | omega
            · split_ifs at hcc hstep
              all_goals
                dsimp only at hcc hstep
                first | (simp at hcc; done) | (simp at hstep; done) | omega
            · split_ifs at hcc hstep
              all_goals
                dsimp only at hcc hstep
                first
                  | (simp at hcc; done)
                  | (simp at hstep; done)
                  | omega
                  | (have hi_ev : i % 2 = 0 := by omega
                     exact Prod.ext (Fin.ext (by simp only [pairSwap, Equiv.coe_fn_mk, hi_ev, ↓reduceDIte]; omega)) rfl)
          · rfl
        · rfl
      rw [hA0, hB0, sub_zero]
  have hE_val : ∀ p : Fin (12 * r) × Fin 2, ‖E p (pairSwap r p)‖ ≤ 3 / (12 * (r : ℝ)) := by
    rintro ⟨⟨i, hi⟩, c⟩
    have hne : (⟨i, hi⟩, c) ≠ pairSwap r (⟨i, hi⟩, c) := by
      intro h
      have hv := congrArg (fun x : Fin (12 * r) × Fin 2 ↦ x.1.val) h
      dsimp only [pairSwap, Equiv.coe_fn_mk] at hv
      by_cases hev : i % 2 = 0
      · simp [hev] at hv
      · simp [hev] at hv; omega
    simp only [E, Matrix.sub_apply, Matrix.diagonal_apply, hne, ↓reduceIte, sub_zero, hD_apply]
    by_cases hodd : i % 2 = 1
    · -- For odd `i`, `pairSwap` goes backward (`i - 1`), where BOTH `matA` and `matB` vanish!
      have hA0 : amplify 2 (matA r) (⟨i, hi⟩, c) (pairSwap r (⟨i, hi⟩, c)) = 0 := by
        have hnot0 : ¬ i % 2 = 0 := by omega
        simp [amplify_apply, pairSwap, matA, hnot0, show i ≠ i - 1 by omega]
      have hB0 : amplify 2 (matB r) (matchPerm r hr (⟨i, hi⟩, c))
          (matchPerm r hr (pairSwap r (⟨i, hi⟩, c))) = 0 := by
        have hnot0 : ¬ i % 2 = 0 := by omega
        rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
        · by_cases hi1 : i = 1
          · subst hi1; simp [amplify_apply, pairSwap, matchPerm]
          · have h1 : matchPerm r hr (⟨i, hi⟩, 0) = (⟨i - 1, by omega⟩, 0) := by
              simp [matchPerm, show i ≠ 0 by omega, hi1]
            have h2 : matchPerm r hr (pairSwap r (⟨i, hi⟩, 0)) = (⟨i - 2, by omega⟩, 0) := by
              simp only [pairSwap, Equiv.coe_fn_mk, hnot0, ↓reduceDIte, matchPerm, ↓reduceIte,
                show i - 1 ≠ 0 by omega, show i - 1 ≠ 1 by omega]
              exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
            rw [h1, h2, amplify_apply]
            simp only [↓reduceIte, matB, Matrix.of_apply, show i - 1 ≠ i - 2 by omega,
              show ¬ (i - 1) % 2 = 1 by omega, false_and]
        · by_cases hilast : i + 1 = 12 * r
          · have h1 : matchPerm r hr (⟨i, hi⟩, 1) = (⟨12 * r - 1, by omega⟩, 1) := by
              simp [matchPerm, show i + 2 ≠ 12 * r by omega, hilast]
            have h2 : matchPerm r hr (pairSwap r (⟨i, hi⟩, 1)) = (⟨12 * r - 1, by omega⟩, 0) := by
              simp only [pairSwap, Equiv.coe_fn_mk, hnot0, ↓reduceDIte, matchPerm, one_ne_zero,
                ↓reduceIte, show i - 1 + 2 = 12 * r by omega]
            rw [h1, h2, amplify_apply]; simp
          · have h1 : matchPerm r hr (⟨i, hi⟩, 1) = (⟨i + 1, by omega⟩, 1) := by
              simp [matchPerm, show i + 2 ≠ 12 * r by omega, hilast]
            have h2 : matchPerm r hr (pairSwap r (⟨i, hi⟩, 1)) = (⟨i, by omega⟩, 1) := by
              simp only [pairSwap, Equiv.coe_fn_mk, hnot0, ↓reduceDIte, matchPerm, one_ne_zero,
                ↓reduceIte, show i - 1 + 2 ≠ 12 * r by omega, show i - 1 + 1 ≠ 12 * r by omega]
              exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
            rw [h1, h2, amplify_apply]
            simp only [↓reduceIte, matB, Matrix.of_apply, show i + 1 ≠ i by omega,
              show ¬ (i + 1) % 2 = 1 by omega, false_and]
      rw [hA0, hB0, sub_zero, norm_zero]
      positivity
    · -- For even `i`, `pairSwap` goes to `i + 1`!
      have hev : i % 2 = 0 := by omega
      have hA_val : amplify 2 (matA r) (⟨i, hi⟩, c) (pairSwap r (⟨i, hi⟩, c)) =
          ((bump (tA r (i / 2)) : ℝ) : ℂ) := by
        simp [amplify_apply, pairSwap, matA, hev]
      rw [hA_val]
      rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
      · by_cases hi0 : i = 0
        · subst hi0
          have hB0 : amplify 2 (matB r) (matchPerm r hr (⟨0, hi⟩, 0))
              (matchPerm r hr (pairSwap r (⟨0, hi⟩, 0))) = 0 := by
            simp [amplify_apply, pairSwap, matchPerm]
          rw [hB0, sub_zero, Complex.norm_real, Real.norm_eq_abs]
          have hlip := bump_lip (tA r (0 / 2)) 0
          rw [bump_zero, sub_zero] at hlip
          have ht0 : |tA r (0 / 2) - 0| = 1 / (12 * (r : ℝ)) := by
            simp only [tA, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, sub_zero]
            exact abs_of_nonneg (by positivity)
          rw [ht0] at hlip
          linarith [show 3 * (1 / (12 * (r : ℝ))) = 3 / (12 * (r : ℝ)) by ring]
        · have hge2 : 2 ≤ i := by omega
          have hB_val : amplify 2 (matB r) (matchPerm r hr (⟨i, hi⟩, 0))
              (matchPerm r hr (pairSwap r (⟨i, hi⟩, 0))) =
              ((bump (sB r (i / 2)) : ℝ) : ℂ) := by
            have h1 : (matchPerm r hr (⟨i, hi⟩, 0)) = (⟨i - 1, by omega⟩, 0) := by
              simp [matchPerm, hi0, show i ≠ 1 by omega]
            have h2 : (matchPerm r hr (pairSwap r (⟨i, hi⟩, 0))) = (⟨i, by omega⟩, 0) := by
              simp only [pairSwap, Equiv.coe_fn_mk, hev, ↓reduceDIte, matchPerm, ↓reduceIte,
                show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega]
              exact Prod.ext (Fin.ext (by dsimp)) rfl
            rw [h1, h2, amplify_apply]
            simp only [↓reduceIte]
            have h3 : i - 1 ≠ i := by omega
            have h4 : (i - 1) % 2 = 1 := by omega
            have h6 : (i - 1) + 1 = i := by omega
            simp [matB, h3, h4, h6, hi]
          rw [hB_val, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hlip := bump_lip (tA r (i / 2)) (sB r (i / 2))
          have hdiff : tA r (i / 2) - sB r (i / 2) = 1 / (12 * (r : ℝ)) := by
            simp only [tA, sB]; field_simp; ring
          have hpos : (0 : ℝ) ≤ 1 / (12 * (r : ℝ)) := by positivity
          rw [hdiff, abs_of_nonneg hpos] at hlip
          linarith [show 3 * (1 / (12 * (r : ℝ))) = 3 / (12 * (r : ℝ)) by ring]
      · by_cases hi2 : i + 2 = 12 * r
        · have hB0 : amplify 2 (matB r) (matchPerm r hr (⟨i, hi⟩, 1))
              (matchPerm r hr (pairSwap r (⟨i, hi⟩, 1))) = 0 := by
            have h1 : (matchPerm r hr (⟨i, hi⟩, 1)) = (⟨12 * r - 1, by omega⟩, 0) := by
              simp [matchPerm, hi2]
            have h2 : (matchPerm r hr (pairSwap r (⟨i, hi⟩, 1))) = (⟨12 * r - 1, by omega⟩, 1) := by
              simp [pairSwap, hev, matchPerm, show i + 1 + 2 ≠ 12 * r by omega,
                show i + 1 + 1 = 12 * r by omega]
            rw [h1, h2, amplify_apply]
            simp
          rw [hB0, sub_zero, Complex.norm_real, Real.norm_eq_abs]
          have hlip := bump_lip (tA r (i / 2)) 1
          rw [bump_one, sub_zero] at hlip
          have hdiv : i / 2 = 6 * r - 1 := by omega
          have hcast : ((6 * r - 1 : ℕ) : ℝ) = 6 * (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hdiff : tA r (i / 2) - 1 = -(1 / (12 * (r : ℝ))) := by
            rw [hdiv, tA, hcast]; field_simp; ring
          have hpos : (0 : ℝ) ≤ 1 / (12 * (r : ℝ)) := by positivity
          rw [hdiff, abs_neg, abs_of_nonneg hpos] at hlip
          linarith [show 3 * (1 / (12 * (r : ℝ))) = 3 / (12 * (r : ℝ)) by ring]
        · have hlt : i + 2 < 12 * r := by omega
          have hB_val : amplify 2 (matB r) (matchPerm r hr (⟨i, hi⟩, 1))
              (matchPerm r hr (pairSwap r (⟨i, hi⟩, 1))) =
              ((bump (sB r (i / 2 + 1)) : ℝ) : ℂ) := by
            have h1 : (matchPerm r hr (⟨i, hi⟩, 1)) = (⟨i + 1, by omega⟩, 1) := by
              simp [matchPerm, hi2, show i + 1 ≠ 12 * r by omega]
            have h2 : (matchPerm r hr (pairSwap r (⟨i, hi⟩, 1))) = (⟨i + 2, by omega⟩, 1) := by
              simp only [pairSwap, Equiv.coe_fn_mk, hev, ↓reduceDIte, matchPerm, one_ne_zero,
                ↓reduceIte, show i + 1 + 2 ≠ 12 * r by omega, show i + 1 + 1 ≠ 12 * r by omega]
            rw [h1, h2, amplify_apply]
            simp only [↓reduceIte]
            have h4 : (i + 1) % 2 = 1 := by omega
            have h5 : (i + 1) + 1 < 12 * r := by omega
            have h6 : (i + 1) + 1 = i + 2 := by omega
            have h7 : ((i + 1) + 1) / 2 = i / 2 + 1 := by omega
            simp [matB, h4, h5, h6, h7]
          rw [hB_val, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hlip := bump_lip (tA r (i / 2)) (sB r (i / 2 + 1))
          have hdiff : tA r (i / 2) - sB r (i / 2 + 1) = -(1 / (12 * (r : ℝ))) := by
            simp only [tA, sB]; push_cast; field_simp; ring
          have hpos : (0 : ℝ) ≤ 1 / (12 * (r : ℝ)) := by positivity
          rw [hdiff, abs_neg, abs_of_nonneg hpos] at hlip
          linarith [show 3 * (1 / (12 * (r : ℝ))) = 3 / (12 * (r : ℝ)) by ring]
  calc ‖D‖ = ‖Matrix.diagonal d + E‖ := by rw [hsplit]
    _ ≤ ‖Matrix.diagonal d‖ + ‖E‖ := norm_add_le _ _
    _ ≤ 10 / (12 * (r : ℝ)) + 3 / (12 * (r : ℝ)) := by
        refine add_le_add ?_ (norm_le_of_perm_support E (pairSwap r) (by positivity) hE_supp hE_val)
        rw [Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hd_bound
    _ = 13 / (12 * (r : ℝ)) := by ring

/-! ### Part 4: Universal Lower Bound `10⁻⁵ ≤ orbitDist (matA r) (matB r)` -/

/-- The `*-polynomials` `C(X) = X^* X - X X^*`, `N(X) = (X C - C X)/2`, `S(X) = Re(X - N(X))`. -/
private noncomputable def polyC (X : Mat ι) : Mat ι := star X * X - X * star X
private noncomputable def polyN (X : Mat ι) : Mat ι := (1 / 2 : ℂ) • (X * polyC X - polyC X * X)
private noncomputable def polyS (X : Mat ι) : Mat ι :=
  (1 / 2 : ℂ) • ((X - polyN X) + star (X - polyN X))

private lemma polyC_conj (U : Matrix.unitaryGroup ι ℂ) (X : Mat ι) :
    polyC (star (U : Mat ι) * X * (U : Mat ι)) = star (U : Mat ι) * polyC X * (U : Mat ι) := by
  simp only [polyC, star_mul, star_star, mul_sub, sub_mul, ← mul_assoc]
  have h1 : star (U : Mat ι) * star X * (U : Mat ι) * star (U : Mat ι) * X * (U : Mat ι) =
      star (U : Mat ι) * star X * X * (U : Mat ι) := by
    calc star (U : Mat ι) * star X * (U : Mat ι) * star (U : Mat ι) * X * (U : Mat ι)
        = star (U : Mat ι) * star X * ((U : Mat ι) * star (U : Mat ι)) * X * (U : Mat ι) := by
          simp only [mul_assoc]
      _ = star (U : Mat ι) * star X * X * (U : Mat ι) := by
          rw [U.property.2, mul_one]
  have h2 : star (U : Mat ι) * X * (U : Mat ι) * star (U : Mat ι) * star X * (U : Mat ι) =
      star (U : Mat ι) * X * star X * (U : Mat ι) := by
    calc star (U : Mat ι) * X * (U : Mat ι) * star (U : Mat ι) * star X * (U : Mat ι)
        = star (U : Mat ι) * X * ((U : Mat ι) * star (U : Mat ι)) * star X * (U : Mat ι) := by
          simp only [mul_assoc]
      _ = star (U : Mat ι) * X * star X * (U : Mat ι) := by
          rw [U.property.2, mul_one]
  rw [h1, h2]

private lemma polyN_conj (U : Matrix.unitaryGroup ι ℂ) (X : Mat ι) :
    polyN (star (U : Mat ι) * X * (U : Mat ι)) = star (U : Mat ι) * polyN X * (U : Mat ι) := by
  simp only [polyN, polyC_conj, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have h1 : star (U : Mat ι) * X * (U : Mat ι) * (star (U : Mat ι) * polyC X * (U : Mat ι)) =
      star (U : Mat ι) * (X * polyC X) * (U : Mat ι) := by
    calc star (U : Mat ι) * X * (U : Mat ι) * (star (U : Mat ι) * polyC X * (U : Mat ι))
        = star (U : Mat ι) * X * ((U : Mat ι) * star (U : Mat ι)) * polyC X * (U : Mat ι) := by
          simp only [mul_assoc]
      _ = star (U : Mat ι) * (X * polyC X) * (U : Mat ι) := by
          rw [U.property.2, mul_one]; simp only [mul_assoc]
  have h2 : star (U : Mat ι) * polyC X * (U : Mat ι) * (star (U : Mat ι) * X * (U : Mat ι)) =
      star (U : Mat ι) * (polyC X * X) * (U : Mat ι) := by
    calc star (U : Mat ι) * polyC X * (U : Mat ι) * (star (U : Mat ι) * X * (U : Mat ι))
        = star (U : Mat ι) * polyC X * ((U : Mat ι) * star (U : Mat ι)) * X * (U : Mat ι) := by
          simp only [mul_assoc]
      _ = star (U : Mat ι) * (polyC X * X) * (U : Mat ι) := by
          rw [U.property.2, mul_one]; simp only [mul_assoc]
  rw [h1, h2]

private lemma polyS_conj (U : Matrix.unitaryGroup ι ℂ) (X : Mat ι) :
    polyS (star (U : Mat ι) * X * (U : Mat ι)) = star (U : Mat ι) * polyS X * (U : Mat ι) := by
  simp only [polyS, polyN_conj, star_sub, star_mul, star_star, mul_add, add_mul, mul_sub, sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [mul_assoc]

private lemma polyS_isHermitian (X : Mat ι) : (polyS X).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
  simp [polyS, add_comm]

private lemma norm_matA_le (r : ℕ) (hr : 0 < r) : ‖matA r‖ ≤ 11 := by
  let d : Fin (12 * r) → ℂ := fun i ↦ ((10 * tA r (i.val / 2) : ℝ) : ℂ)
  let E : Mat (Fin (12 * r)) := matA r - Matrix.diagonal d
  let sw : Equiv.Perm (Fin (12 * r)) :=
    { toFun := fun i ↦ if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
      invFun := fun i ↦ if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        dsimp only
        by_cases h : i % 2 = 0
        · simp only [h, ↓reduceDIte, show ¬ (i + 1) % 2 = 0 by omega]; exact Fin.ext (by dsimp)
        · simp only [h, ↓reduceDIte, show (i - 1) % 2 = 0 by omega]; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨i, hi⟩ ↦ by
        dsimp only
        by_cases h : i % 2 = 0
        · simp only [h, ↓reduceDIte, show ¬ (i + 1) % 2 = 0 by omega]; exact Fin.ext (by dsimp)
        · simp only [h, ↓reduceDIte, show (i - 1) % 2 = 0 by omega]; exact Fin.ext (by dsimp; omega) }
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hd : ‖Matrix.diagonal d‖ ≤ 10 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ⟨i, hi⟩ ↦ ?_
    simp only [d, Complex.norm_real, Real.norm_eq_abs, tA]
    have h0 : (0 : ℝ) ≤ (2 * ((i / 2 : ℕ) : ℝ) + 1) / (12 * (r : ℝ)) := by positivity
    have h1 : (2 * ((i / 2 : ℕ) : ℝ) + 1) / (12 * (r : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (i / 2 : ℕ) < 6 * r := by omega
      have hcast : ((i / 2 : ℕ) : ℝ) + 1 ≤ 6 * (r : ℝ) := by exact_mod_cast this
      linarith
    rw [abs_of_nonneg (by linarith)]; linarith
  have hE : ‖E‖ ≤ 1 := by
    refine norm_le_of_perm_support E sw zero_le_one (fun ⟨i, hi⟩ ⟨j, hj⟩ hne ↦ ?_) (fun ⟨i, hi⟩ ↦ ?_)
    · simp only [E, Matrix.sub_apply, Matrix.diagonal_apply, matA, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp [d]
      · have hne' : (⟨i, hi⟩ : Fin (12 * r)) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
        simp only [hij, hne', ↓reduceIte, sub_zero]
        split_ifs with hstep
        · exfalso; apply hne; ext; simp [sw, hstep.1, hstep.2]
        · rfl
    · have hne : (⟨i, hi⟩ : Fin (12 * r)) ≠ sw ⟨i, hi⟩ := by
        intro h; have := congrArg Fin.val h; dsimp [sw] at this
        by_cases hev : i % 2 = 0
        · simp [hev] at this
        · simp [hev] at this; omega
      simp only [E, Matrix.sub_apply, Matrix.diagonal_apply, hne, ↓reduceIte, sub_zero,
        matA, Matrix.of_apply]
      by_cases hev : i % 2 = 0
      · have hsw : (sw ⟨i, hi⟩).val = i + 1 := by simp [sw, hev]
        rw [hsw]
        simp only [show i ≠ i + 1 by omega, ↓reduceIte, hev, and_self, Complex.norm_real,
          Real.norm_eq_abs]
        have h0 : 0 ≤ tA r (i / 2) := by simp only [tA]; positivity
        have h1 : tA r (i / 2) ≤ 1 := by
          simp only [tA]; rw [div_le_one (by positivity)]
          have : (i / 2 : ℕ) < 6 * r := by omega
          have hcast : ((i / 2 : ℕ) : ℝ) + 1 ≤ 6 * (r : ℝ) := by exact_mod_cast this
          linarith
        rw [abs_of_nonneg (bump_nonneg h0 h1)]
        exact bump_le_one _
      · have hne' : i ≠ (sw ⟨i, hi⟩).val := by simp [sw, hev]; omega
        simp [hne', hev]
  calc ‖matA r‖ = ‖Matrix.diagonal d + E‖ := by simp [E]
    _ ≤ ‖Matrix.diagonal d‖ + ‖E‖ := norm_add_le _ _
    _ ≤ 10 + 1 := add_le_add hd hE
    _ = 11 := by norm_num

private lemma norm_matB_le (r : ℕ) (hr : 0 < r) : ‖matB r‖ ≤ 11 := by
  let d : Fin (12 * r) → ℂ := fun i ↦ matB r i i
  let E : Mat (Fin (12 * r)) := matB r - Matrix.diagonal d
  let sw : Equiv.Perm (Fin (12 * r)) :=
    { toFun := fun i ↦
        if h0 : i.val = 0 then ⟨0, by omega⟩
        else if hlast : i.val + 1 = 12 * r then ⟨12 * r - 1, by omega⟩
        else if hodd : i.val % 2 = 1 then ⟨i.val + 1, by omega⟩
        else ⟨i.val - 1, by omega⟩
      invFun := fun i ↦
        if h0 : i.val = 0 then ⟨0, by omega⟩
        else if hlast : i.val + 1 = 12 * r then ⟨12 * r - 1, by omega⟩
        else if hodd : i.val % 2 = 1 then ⟨i.val + 1, by omega⟩
        else ⟨i.val - 1, by omega⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        dsimp only
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases hlast : i + 1 = 12 * r
          · simp only [h0, hlast, ↓reduceDIte, show 12 * r - 1 ≠ 0 by omega,
              show 12 * r - 1 + 1 = 12 * r by omega]
            exact Fin.ext (by dsimp; omega)
          · by_cases hodd : i % 2 = 1
            · simp only [h0, hlast, hodd, ↓reduceDIte, show i + 1 ≠ 0 by omega,
                show i + 1 + 1 ≠ 12 * r by omega, show ¬ (i + 1) % 2 = 1 by omega]
              exact Fin.ext (by dsimp)
            · simp only [h0, hlast, hodd, ↓reduceDIte, show i - 1 ≠ 0 by omega,
                show i - 1 + 1 ≠ 12 * r by omega, show (i - 1) % 2 = 1 by omega]
              exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨i, hi⟩ ↦ by
        dsimp only
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases hlast : i + 1 = 12 * r
          · simp only [h0, hlast, ↓reduceDIte, show 12 * r - 1 ≠ 0 by omega,
              show 12 * r - 1 + 1 = 12 * r by omega]
            exact Fin.ext (by dsimp; omega)
          · by_cases hodd : i % 2 = 1
            · simp only [h0, hlast, hodd, ↓reduceDIte, show i + 1 ≠ 0 by omega,
                show i + 1 + 1 ≠ 12 * r by omega, show ¬ (i + 1) % 2 = 1 by omega]
              exact Fin.ext (by dsimp)
            · simp only [h0, hlast, hodd, ↓reduceDIte, show i - 1 ≠ 0 by omega,
                show i - 1 + 1 ≠ 12 * r by omega, show (i - 1) % 2 = 1 by omega]
              exact Fin.ext (by dsimp; omega) }
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hd : ‖Matrix.diagonal d‖ ≤ 10 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ⟨i, hi⟩ ↦ ?_
    simp only [d, matB, Matrix.of_apply, ↓reduceIte]
    split_ifs with h0 hlast
    · simp
    · norm_num
    · rw [Complex.norm_real, Real.norm_eq_abs, sB]
      have hnn : 0 ≤ ((i + 1) / 2 : ℕ) / (6 * (r : ℝ)) := by positivity
      have hle : (((i + 1) / 2 : ℕ) : ℝ) / (6 * (r : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (i + 1) / 2 ≤ 6 * r := by omega
        exact_mod_cast this
      rw [abs_of_nonneg (by linarith)]; linarith
  have hE : ‖E‖ ≤ 1 := by
    refine norm_le_of_perm_support E sw zero_le_one (fun ⟨i, hi⟩ ⟨j, hj⟩ hne ↦ ?_) (fun ⟨i, hi⟩ ↦ ?_)
    · simp only [E, Matrix.sub_apply, Matrix.diagonal_apply, matB, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp [d, matB]
      · have hne' : (⟨i, hi⟩ : Fin (12 * r)) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
        simp only [hij, hne', ↓reduceIte, sub_zero]
        split_ifs with hstep
        · exfalso; apply hne; ext; simp [sw, show i ≠ 0 by omega, show i + 1 ≠ 12 * r by omega,
            hstep.1, hstep.2.2]
        · rfl
    · simp only [E, Matrix.sub_apply, Matrix.diagonal_apply]
      by_cases h0 : i = 0
      · subst h0; simp [sw, d]
      · by_cases hlast : i + 1 = 12 * r
        · have heq : (⟨i, hi⟩ : Fin (12 * r)) = sw ⟨i, hi⟩ := by
            ext; simp [sw, h0, hlast]; omega
          simp [← heq, d]
        · have hne : (⟨i, hi⟩ : Fin (12 * r)) ≠ sw ⟨i, hi⟩ := by
            intro h; have := congrArg Fin.val h; dsimp [sw] at this
            simp only [h0, ↓reduceDIte, hlast] at this
            by_cases hodd : i % 2 = 1
            · simp [hodd] at this
            · simp [hodd] at this; omega
          simp only [hne, ↓reduceIte, sub_zero, matB, Matrix.of_apply]
          by_cases hodd : i % 2 = 1
          · have hsw : (sw ⟨i, hi⟩).val = i + 1 := by simp [sw, h0, hlast, hodd]
            have hlt : i + 1 < 12 * r := by omega
            rw [hsw]
            simp only [show i ≠ i + 1 by omega, ↓reduceIte, hodd, hlt, and_self, Complex.norm_real,
              Real.norm_eq_abs]
            have hs0 : 0 ≤ sB r ((i + 1) / 2) := by simp only [sB]; positivity
            have hs1 : sB r ((i + 1) / 2) ≤ 1 := by
              simp only [sB]; rw [div_le_one (by positivity)]
              have : (i + 1) / 2 ≤ 6 * r := by omega
              exact_mod_cast this
            rw [abs_of_nonneg (bump_nonneg hs0 hs1)]
            exact bump_le_one _
          · have hne' : i ≠ (sw ⟨i, hi⟩).val := by simp [sw, h0, hlast, hodd]; omega
            simp [hne', hodd]
  calc ‖matB r‖ = ‖Matrix.diagonal d + E‖ := by simp [E]
    _ ≤ ‖Matrix.diagonal d‖ + ‖E‖ := norm_add_le _ _
    _ ≤ 10 + 1 := add_le_add hd hE
    _ = 11 := by norm_num

/-- Explicit formula for `polyC (matA r)`: diagonal with `-α^2` at even and `+α^2` at odd indices. -/
private lemma polyC_matA (r : ℕ) :
    polyC (matA r) = Matrix.diagonal fun i : Fin (12 * r) ↦
      if i.val % 2 = 0 then -((bump (tA r (i.val / 2)) ^ 2 : ℝ) : ℂ)
      else ((bump (tA r (i.val / 2)) ^ 2 : ℝ) : ℂ) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  let p : ℕ := if i % 2 = 0 then i + 1 else i - 1
  have hp_lt : p < 12 * r := by dsimp [p]; split_ifs <;> omega
  have hp_ne : (⟨i, hi⟩ : Fin (12 * r)) ≠ ⟨p, hp_lt⟩ := by
    intro h; have := congrArg Fin.val h; dsimp [p] at this; split_ifs at this <;> omega
  have hmul1 : (star (matA r) * matA r) ⟨i, hi⟩ ⟨j, hj⟩ =
      ∑ k ∈ ({⟨i, hi⟩, ⟨p, hp_lt⟩} : Finset (Fin (12 * r))),
        (star (matA r)) ⟨i, hi⟩ k * matA r k ⟨j, hj⟩ := by
    rw [Matrix.mul_apply]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hki : k ≠ i := fun h ↦ hnot.1 (Fin.ext h)
    have hk2 : k ≠ p := fun h ↦ hnot.2 (Fin.ext h)
    have h0 : (star (matA r)) ⟨i, hi⟩ ⟨k, hk⟩ = 0 := by
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, matA, Matrix.of_apply,
        hki, ↓reduceIte]
      split_ifs with h
      · exfalso; apply hk2; dsimp [p]; split_ifs <;> omega
      · simp
    rw [h0, zero_mul]
  have hmul2 : (matA r * star (matA r)) ⟨i, hi⟩ ⟨j, hj⟩ =
      ∑ k ∈ ({⟨i, hi⟩, ⟨p, hp_lt⟩} : Finset (Fin (12 * r))),
        matA r ⟨i, hi⟩ k * (star (matA r)) k ⟨j, hj⟩ := by
    rw [Matrix.mul_apply]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hik : i ≠ k := fun h ↦ hnot.1 (Fin.ext h.symm)
    have hk2 : k ≠ p := fun h ↦ hnot.2 (Fin.ext h)
    have h0 : matA r ⟨i, hi⟩ ⟨k, hk⟩ = 0 := by
      simp only [matA, Matrix.of_apply, hik, ↓reduceIte]
      split_ifs with h
      · exfalso; apply hk2; dsimp [p]; split_ifs <;> omega
      · rfl
    rw [h0, zero_mul]
  simp only [polyC, Matrix.sub_apply, hmul1, hmul2, Finset.sum_pair hp_ne, Matrix.diagonal_apply]
  by_cases hev : i % 2 = 0
  · have hp_eq : p = i + 1 := by simp [p, hev]
    have hdiv : (i + 1) / 2 = i / 2 := by omega
    by_cases hij : i = j
    · subst hij
      simp only [hev, ↓reduceIte, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        matA, Matrix.of_apply, hp_eq, show i + 1 ≠ i by omega, show i ≠ i + 1 by omega,
        show ¬ (i + 1) % 2 = 0 by omega, false_and, star_zero, mul_zero, add_zero,
        Complex.star_def, Complex.conj_ofReal, and_self]
      push_cast; ring
    · have hne : (⟨i, hi⟩ : Fin (12 * r)) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
      simp only [hne, ↓reduceIte]
      by_cases hj1 : j = i + 1
      · subst hj1
        simp only [hev, ↓reduceIte, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          matA, Matrix.of_apply, hp_eq, hij, show i + 1 ≠ i by omega,
          show ¬ (i + 1) % 2 = 0 by omega, false_and, star_zero, mul_zero, zero_mul, add_zero,
          zero_add, Complex.star_def, Complex.conj_ofReal, hdiv, and_self]
        ring
      · have ha1 : matA r ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
          simp only [matA, Matrix.of_apply, hij, show ¬ (i % 2 = 0 ∧ j = i + 1) by omega,
            ↓reduceIte]
        have ha2 : matA r ⟨p, hp_lt⟩ ⟨j, hj⟩ = 0 := by
          simp only [matA, Matrix.of_apply, hp_eq, show i + 1 ≠ j by omega,
            show ¬ ((i + 1) % 2 = 0 ∧ j = i + 1 + 1) by omega, ↓reduceIte]
        have ha3 : matA r ⟨j, hj⟩ ⟨i, hi⟩ = 0 := by
          simp only [matA, Matrix.of_apply, show j ≠ i by omega,
            show ¬ (j % 2 = 0 ∧ i = j + 1) by omega, ↓reduceIte]
        have ha4 : matA r ⟨j, hj⟩ ⟨p, hp_lt⟩ = 0 := by
          simp only [matA, Matrix.of_apply, hp_eq, show j ≠ i + 1 by omega,
            show ¬ (j % 2 = 0 ∧ i + 1 = j + 1) by omega, ↓reduceIte]
        simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ha1, ha2, ha3, ha4,
          star_zero, mul_zero, add_zero, sub_self]
  · have hodd : i % 2 = 1 := by omega
    have hp_eq : p = i - 1 := by simp [p, hev]
    have hdiv : (i - 1) / 2 = i / 2 := by omega
    by_cases hij : i = j
    · subst hij
      simp only [hev, ↓reduceIte, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        matA, Matrix.of_apply, hp_eq, show i - 1 ≠ i by omega, show i ≠ i - 1 by omega,
        show (i - 1) % 2 = 0 by omega, show (i - 1) + 1 = i by omega,
        and_self, false_and, star_zero, mul_zero, add_zero,
        Complex.star_def, Complex.conj_ofReal, hdiv]
      push_cast; ring
    · have hne : (⟨i, hi⟩ : Fin (12 * r)) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
      simp only [hne, ↓reduceIte]
      by_cases hj1 : j = i - 1
      · subst hj1
        simp only [hev, ↓reduceIte, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          matA, Matrix.of_apply, hp_eq, hij, show i - 1 ≠ i by omega,
          show (i - 1) % 2 = 0 by omega, show (i - 1) + 1 = i by omega,
          false_and, and_self, mul_zero, zero_mul, add_zero, zero_add,
          Complex.star_def, Complex.conj_ofReal, hdiv]
        ring
      · have ha1 : matA r ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
          simp only [matA, Matrix.of_apply, hij, show ¬ (i % 2 = 0 ∧ j = i + 1) by omega,
            ↓reduceIte]
        have ha2 : matA r ⟨p, hp_lt⟩ ⟨j, hj⟩ = 0 := by
          simp only [matA, Matrix.of_apply, hp_eq, show i - 1 ≠ j by omega,
            show ¬ ((i - 1) % 2 = 0 ∧ j = i - 1 + 1) by omega, ↓reduceIte]
        have ha3 : matA r ⟨j, hj⟩ ⟨i, hi⟩ = 0 := by
          simp only [matA, Matrix.of_apply, show j ≠ i by omega,
            show ¬ (j % 2 = 0 ∧ i = j + 1) by omega, ↓reduceIte]
        have ha4 : matA r ⟨j, hj⟩ ⟨p, hp_lt⟩ = 0 := by
          simp only [matA, Matrix.of_apply, hp_eq, show j ≠ i - 1 by omega,
            show ¬ (j % 2 = 0 ∧ i - 1 = j + 1) by omega, ↓reduceIte]
        simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ha1, ha2, ha3, ha4,
          star_zero, mul_zero, add_zero, sub_self]

/-- Explicit formula for `polyC (matB r)`: diagonal with `0` at endpoints, `-α^2` at odd, `+α^2` at even. -/
private lemma polyC_matB (r : ℕ) (_hr : 0 < r) :
    polyC (matB r) = Matrix.diagonal fun i : Fin (12 * r) ↦
      if i.val = 0 ∨ i.val + 1 = 12 * r then 0
      else if i.val % 2 = 1 then -((bump (sB r ((i.val + 1) / 2)) ^ 2 : ℝ) : ℂ)
      else ((bump (sB r ((i.val + 1) / 2)) ^ 2 : ℝ) : ℂ) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  -- For `i = 0` or `i + 1 = 12 * r`, `matB` has only diagonal entry in row/col `i`
  by_cases hi0 : i = 0
  · subst hi0
    have hrow (k : Fin (12 * r)) : matB r ⟨0, hi⟩ k = 0 := by simp [matB]
    have hcol (k : Fin (12 * r)) : matB r k ⟨0, hi⟩ = 0 := by
      rcases k with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; simp [matB]
      · simp only [matB, Matrix.of_apply, hk0,
          show ¬ (k % 2 = 1 ∧ k + 1 < 12 * r ∧ 0 = k + 1) by omega, ↓reduceIte]
    simp only [polyC, Matrix.sub_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, hrow, hcol, star_zero, zero_mul, Finset.sum_const_zero,
      sub_self, Matrix.diagonal_apply, true_or, ↓reduceIte, ite_self]
  by_cases hilast : i + 1 = 12 * r
  · have hrow (k : Fin (12 * r)) : matB r ⟨i, hi⟩ k = if k.val = i then 10 else 0 := by
      simp only [matB, Matrix.of_apply]
      split_ifs <;> try omega
      · rfl
      · rfl
    have hcol (k : Fin (12 * r)) : matB r k ⟨i, hi⟩ = if k.val = i then 10 else 0 := by
      simp only [matB, Matrix.of_apply]
      split_ifs <;> try omega
      · rfl
      · rfl
    have h1 : (star (matB r) * matB r) ⟨i, hi⟩ ⟨j, hj⟩ =
        if i = j then (100 : ℂ) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, hi⟩]
      · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hcol, hrow, ↓reduceIte]
        by_cases hij : i = j <;> simp [hij, eq_comm]; norm_num
      · intro k _ hk
        have hki : k.val ≠ i := fun h ↦ hk (Fin.ext h)
        simp [hcol, hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (matB r * star (matB r)) ⟨i, hi⟩ ⟨j, hj⟩ =
        if i = j then (100 : ℂ) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, hi⟩]
      · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hrow, hcol, ↓reduceIte]
        by_cases hij : i = j <;> simp [hij, eq_comm]; norm_num
      · intro k _ hk
        have hki : k.val ≠ i := fun h ↦ hk (Fin.ext h)
        simp [hrow, hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [polyC, Matrix.sub_apply, h1, h2, sub_self, Matrix.diagonal_apply, hilast, or_true,
      ↓reduceIte, ite_self]
  -- Interior index `0 < i` and `i + 1 < 12 * r`: partner index is `i + 1` (if odd) or `i - 1` (if even)
  let p : ℕ := if i % 2 = 1 then i + 1 else i - 1
  have hp_lt : p < 12 * r := by dsimp [p]; split_ifs <;> omega
  have hp_ne : (⟨i, hi⟩ : Fin (12 * r)) ≠ ⟨p, hp_lt⟩ := by
    intro h; have := congrArg Fin.val h; dsimp [p] at this; split_ifs at this <;> omega
  have hmul1 : (star (matB r) * matB r) ⟨i, hi⟩ ⟨j, hj⟩ =
      ∑ k ∈ ({⟨i, hi⟩, ⟨p, hp_lt⟩} : Finset (Fin (12 * r))),
        (star (matB r)) ⟨i, hi⟩ k * matB r k ⟨j, hj⟩ := by
    rw [Matrix.mul_apply]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hki : k ≠ i := fun h ↦ hnot.1 (Fin.ext h)
    have hkp : k ≠ p := fun h ↦ hnot.2 (Fin.ext h)
    have h0 : (star (matB r)) ⟨i, hi⟩ ⟨k, hk⟩ = 0 := by
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, matB, Matrix.of_apply,
        hki, ↓reduceIte]
      split_ifs with h
      · exfalso; apply hkp; dsimp [p]; split_ifs <;> omega
      · simp
    rw [h0, zero_mul]
  have hmul2 : (matB r * star (matB r)) ⟨i, hi⟩ ⟨j, hj⟩ =
      ∑ k ∈ ({⟨i, hi⟩, ⟨p, hp_lt⟩} : Finset (Fin (12 * r))),
        matB r ⟨i, hi⟩ k * (star (matB r)) k ⟨j, hj⟩ := by
    rw [Matrix.mul_apply]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hik : i ≠ k := fun h ↦ hnot.1 (Fin.ext h.symm)
    have hkp : k ≠ p := fun h ↦ hnot.2 (Fin.ext h)
    have h0 : matB r ⟨i, hi⟩ ⟨k, hk⟩ = 0 := by
      simp only [matB, Matrix.of_apply, hik, ↓reduceIte]
      split_ifs with h
      · exfalso; apply hkp; dsimp [p]; split_ifs <;> omega
      · rfl
    rw [h0, zero_mul]
  simp only [polyC, Matrix.sub_apply, hmul1, hmul2, Finset.sum_pair hp_ne, Matrix.diagonal_apply,
    hi0, hilast, or_self, ↓reduceIte]
  by_cases hodd : i % 2 = 1
  · have hp_eq : p = i + 1 := by simp [p, hodd]
    have hdiv : ((i + 1) + 1) / 2 = (i + 1) / 2 := by omega
    have hlt1 : i + 1 < 12 * r := by omega
    have hlast1 : i + 1 + 1 ≠ 12 * r := by omega
    by_cases hij : i = j
    · subst hij
      simp only [hodd, ↓reduceIte, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        matB, Matrix.of_apply, hp_eq, hi0, hilast, hlt1,
        show i + 1 ≠ i by omega, show i ≠ i + 1 by omega,
        show ¬ (i + 1) % 2 = 1 by omega, false_and, star_zero, mul_zero, add_zero,
        Complex.star_def, Complex.conj_ofReal, and_self]
      push_cast; ring
    · have hne : (⟨i, hi⟩ : Fin (12 * r)) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
      simp only [hne, ↓reduceIte]
      by_cases hj1 : j = i + 1
      · subst hj1
        simp only [hodd, ↓reduceIte, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          matB, Matrix.of_apply, hp_eq, hi0, hilast, hlt1, hlast1, hij,
          show i + 1 ≠ 0 by omega, show i + 1 ≠ i by omega, show ¬ (i + 1) % 2 = 1 by omega,
          false_and, star_zero, mul_zero, zero_mul, add_zero, zero_add, Complex.star_def,
          Complex.conj_ofReal, hdiv, and_self]
        ring
      · have hb1 : matB r ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
          simp only [matB, Matrix.of_apply, hij,
            show ¬ (i % 2 = 1 ∧ i + 1 < 12 * r ∧ j = i + 1) by omega, ↓reduceIte]
        have hb2 : matB r ⟨p, hp_lt⟩ ⟨j, hj⟩ = 0 := by
          simp only [matB, Matrix.of_apply, hp_eq, show i + 1 ≠ j by omega,
            show ¬ ((i + 1) % 2 = 1 ∧ i + 1 + 1 < 12 * r ∧ j = i + 1 + 1) by omega, ↓reduceIte]
        have hb3 : matB r ⟨j, hj⟩ ⟨i, hi⟩ = 0 := by
          simp only [matB, Matrix.of_apply, show j ≠ i by omega,
            show ¬ (j % 2 = 1 ∧ j + 1 < 12 * r ∧ i = j + 1) by omega, ↓reduceIte]
        have hb4 : matB r ⟨j, hj⟩ ⟨p, hp_lt⟩ = 0 := by
          simp only [matB, Matrix.of_apply, hp_eq, show j ≠ i + 1 by omega,
            show ¬ (j % 2 = 1 ∧ j + 1 < 12 * r ∧ i + 1 = j + 1) by omega, ↓reduceIte]
        simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hb1, hb2, hb3, hb4,
          star_zero, mul_zero, add_zero, sub_self]
  · have hev : i % 2 = 0 := by omega
    have hp_eq : p = i - 1 := by simp [p, hodd]
    have h01 : i - 1 ≠ 0 := by omega
    by_cases hij : i = j
    · subst hij
      have hdiv2 : i / 2 = (i + 1) / 2 := by omega
      simp only [hodd, ↓reduceIte, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        matB, Matrix.of_apply, hp_eq, hi0, hilast,
        show i - 1 ≠ i by omega, show i ≠ i - 1 by omega, show (i - 1) % 2 = 1 by omega,
        show i - 1 + 1 = i by omega, hi, false_and, and_self, star_zero, mul_zero,
        add_zero, Complex.star_def, Complex.conj_ofReal, hdiv2]
      push_cast; ring
    · have hne : (⟨i, hi⟩ : Fin (12 * r)) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
      simp only [hne, ↓reduceIte]
      by_cases hj1 : j = i - 1
      · subst hj1
        have hdiv2 : i / 2 = (i + 1) / 2 := by omega
        simp only [hodd, ↓reduceIte, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          matB, Matrix.of_apply, hp_eq, hi0, hilast, h01, hij,
          show i ≠ 12 * r by omega, show i - 1 ≠ i by omega,
          show (i - 1) % 2 = 1 by omega, show i - 1 + 1 = i by omega, hi, false_and, and_self,
          mul_zero, zero_mul, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal, hdiv2]
        ring
      · have hb1 : matB r ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
          simp only [matB, Matrix.of_apply, hij,
            show ¬ (i % 2 = 1 ∧ i + 1 < 12 * r ∧ j = i + 1) by omega, ↓reduceIte]
        have hb2 : matB r ⟨p, hp_lt⟩ ⟨j, hj⟩ = 0 := by
          simp only [matB, Matrix.of_apply, hp_eq, show i - 1 ≠ j by omega,
            show ¬ ((i - 1) % 2 = 1 ∧ i - 1 + 1 < 12 * r ∧ j = i - 1 + 1) by omega, ↓reduceIte]
        have hb3 : matB r ⟨j, hj⟩ ⟨i, hi⟩ = 0 := by
          simp only [matB, Matrix.of_apply, show j ≠ i by omega,
            show ¬ (j % 2 = 1 ∧ j + 1 < 12 * r ∧ i = j + 1) by omega, ↓reduceIte]
        have hb4 : matB r ⟨j, hj⟩ ⟨p, hp_lt⟩ = 0 := by
          simp only [matB, Matrix.of_apply, hp_eq, show j ≠ i - 1 by omega,
            show ¬ (j % 2 = 1 ∧ j + 1 < 12 * r ∧ i - 1 = j + 1) by omega, ↓reduceIte]
        simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hb1, hb2, hb3, hb4,
          star_zero, mul_zero, add_zero, sub_self]

private lemma norm_polyC_matA_le (r : ℕ) (hr : 0 < r) : ‖polyC (matA r)‖ ≤ 1 := by
  rw [polyC_matA, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ⟨i, hi⟩ ↦ ?_
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h0 : 0 ≤ tA r (i / 2) := by simp only [tA]; positivity
  have h1 : tA r (i / 2) ≤ 1 := by
    simp only [tA]; rw [div_le_one (by positivity)]
    have : (i / 2 : ℕ) < 6 * r := by omega
    have hcast : ((i / 2 : ℕ) : ℝ) + 1 ≤ 6 * (r : ℝ) := by exact_mod_cast this
    linarith
  have hb0 := bump_nonneg h0 h1
  have hb1 := bump_le_one (tA r (i / 2))
  split_ifs
  · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith

private lemma norm_polyC_matB_le (r : ℕ) (hr : 0 < r) : ‖polyC (matB r)‖ ≤ 1 := by
  rw [polyC_matB r hr, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ⟨i, hi⟩ ↦ ?_
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  split_ifs with h0 hodd
  · simp
  · have hs0 : 0 ≤ sB r ((i + 1) / 2) := by simp only [sB]; positivity
    have hs1 : sB r ((i + 1) / 2) ≤ 1 := by
      simp only [sB]; rw [div_le_one (by positivity)]
      have : (i + 1) / 2 ≤ 6 * r := by omega
      exact_mod_cast this
    have hb0 := bump_nonneg hs0 hs1
    have hb1 := bump_le_one (sB r ((i + 1) / 2))
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · have hs0 : 0 ≤ sB r ((i + 1) / 2) := by simp only [sB]; positivity
    have hs1 : sB r ((i + 1) / 2) ≤ 1 := by
      simp only [sB]; rw [div_le_one (by positivity)]
      have : (i + 1) / 2 ≤ 6 * r := by omega
      exact_mod_cast this
    have hb0 := bump_nonneg hs0 hs1
    have hb1 := bump_le_one (sB r ((i + 1) / 2))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith

/-- Explicit formula for `polyN (matA r)`: off-diagonal `α^3` on `(2j, 2j+1)`. -/
private lemma polyN_matA (r : ℕ) :
    polyN (matA r) = Matrix.of fun i j : Fin (12 * r) ↦
      if i.val % 2 = 0 ∧ j.val = i.val + 1 then ((bump (tA r (i.val / 2)) ^ 3 : ℝ) : ℂ)
      else 0 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [polyN, polyC_matA]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul, matA, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (i % 2 = 0 ∧ i = i + 1) := by omega
    simp only [↓reduceIte, hnot]
    ring
  · simp only [hij, ↓reduceIte]
    by_cases hstep : i % 2 = 0 ∧ j = i + 1
    · rcases hstep with ⟨h1, rfl⟩
      have hdiv : (i + 1) / 2 = i / 2 := by omega
      have hodd : ¬ (i + 1) % 2 = 0 := by omega
      simp only [h1, hodd, and_self, ↓reduceIte, hdiv]
      push_cast; ring
    · simp only [hstep, ↓reduceIte, zero_mul, mul_zero, sub_self]

/-- Explicit formula for `polyN (matB r)`: off-diagonal `α^3` on `(2j-1, 2j)`. -/
private lemma polyN_matB (r : ℕ) (hr : 0 < r) :
    polyN (matB r) = Matrix.of fun i j : Fin (12 * r) ↦
      if i.val % 2 = 1 ∧ i.val + 1 < 12 * r ∧ j.val = i.val + 1 then
        ((bump (sB r ((i.val + 1) / 2)) ^ 3 : ℝ) : ℂ)
      else 0 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [polyN, polyC_matB r hr]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul, matB, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (i % 2 = 1 ∧ i + 1 < 12 * r ∧ i = i + 1) := by omega
    simp only [↓reduceIte, hnot]
    ring
  · simp only [hij, ↓reduceIte]
    by_cases hstep : i % 2 = 1 ∧ i + 1 < 12 * r ∧ j = i + 1
    · rcases hstep with ⟨h1, h2, rfl⟩
      have hdiv : (i + 1 + 1) / 2 = (i + 1) / 2 := by omega
      have hi0 : i ≠ 0 := by omega
      have hilast : i + 1 ≠ 12 * r := by omega
      have hj0 : i + 1 ≠ 0 := by omega
      have hjlast : i + 1 + 1 ≠ 12 * r := by omega
      have hev : ¬ (i + 1) % 2 = 1 := by omega
      simp only [h1, h2, hi0, hilast, hj0, hjlast, hev, or_self, and_self, ↓reduceIte, hdiv]
      push_cast; ring
    · simp only [hstep, ↓reduceIte, zero_mul, mul_zero, sub_self]

/-- Explicit formula for `polyS (matA r)`. -/
private lemma polyS_matA (r : ℕ) :
    polyS (matA r) = Matrix.of fun i j : Fin (12 * r) ↦
      if i.val = j.val then ((10 * tA r (i.val / 2) : ℝ) : ℂ)
      else if i.val % 2 = 0 ∧ j.val = i.val + 1 then
        (((bump (tA r (i.val / 2)) - bump (tA r (i.val / 2)) ^ 3) / 2 : ℝ) : ℂ)
      else if j.val % 2 = 0 ∧ i.val = j.val + 1 then
        (((bump (tA r (j.val / 2)) - bump (tA r (j.val / 2)) ^ 3) / 2 : ℝ) : ℂ)
      else 0 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [polyS, polyN_matA]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, matA, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (i % 2 = 0 ∧ i = i + 1) := by omega
    simp only [↓reduceIte, hnot, sub_zero, Complex.star_def, Complex.conj_ofReal]
    ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases h1 : i % 2 = 0 ∧ j = i + 1
    · rcases h1 with ⟨h1a, rfl⟩
      have h2 : ¬ ((i + 1) % 2 = 0 ∧ i = i + 1 + 1) := by omega
      simp only [h1a, h2, and_self, ↓reduceIte, sub_zero, star_zero, add_zero]
      push_cast; ring
    · by_cases h2 : j % 2 = 0 ∧ i = j + 1
      · rcases h2 with ⟨h2a, rfl⟩
        simp only [h1, h2a, and_self, ↓reduceIte, sub_zero, zero_add, Complex.star_def,
          map_sub, Complex.conj_ofReal]
        push_cast; ring
      · simp [h1, h2]

/-- Explicit formula for `polyS (matB r)`. -/
private lemma polyS_matB (r : ℕ) (hr : 0 < r) :
    polyS (matB r) = Matrix.of fun i j : Fin (12 * r) ↦
      if i.val = j.val then
        if i.val = 0 then 0
        else if i.val + 1 = 12 * r then 10
        else ((10 * sB r ((i.val + 1) / 2) : ℝ) : ℂ)
      else if i.val % 2 = 1 ∧ i.val + 1 < 12 * r ∧ j.val = i.val + 1 then
        (((bump (sB r ((i.val + 1) / 2)) - bump (sB r ((i.val + 1) / 2)) ^ 3) / 2 : ℝ) : ℂ)
      else if j.val % 2 = 1 ∧ j.val + 1 < 12 * r ∧ i.val = j.val + 1 then
        (((bump (sB r ((j.val + 1) / 2)) - bump (sB r ((j.val + 1) / 2)) ^ 3) / 2 : ℝ) : ℂ)
      else 0 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [polyS, polyN_matB r hr]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, matB, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (i % 2 = 1 ∧ i + 1 < 12 * r ∧ i = i + 1) := by omega
    simp only [↓reduceIte, hnot, sub_zero]
    split_ifs <;> simp only [star_zero, Complex.star_def, Complex.conj_ofReal, map_ofNat] <;> ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases h1 : i % 2 = 1 ∧ i + 1 < 12 * r ∧ j = i + 1
    · rcases h1 with ⟨h1a, h1b, rfl⟩
      have h2 : ¬ ((i + 1) % 2 = 1 ∧ i + 1 + 1 < 12 * r ∧ i = i + 1 + 1) := by omega
      simp only [h1a, h1b, h2, and_self, ↓reduceIte, sub_zero, star_zero, add_zero]
      push_cast; ring
    · by_cases h2 : j % 2 = 1 ∧ j + 1 < 12 * r ∧ i = j + 1
      · rcases h2 with ⟨h2a, h2b, rfl⟩
        simp only [h1, h2a, h2b, and_self, ↓reduceIte, sub_zero, zero_add, Complex.star_def,
          map_sub, Complex.conj_ofReal]
        push_cast; ring
      · simp [h1, h2]

/-- Helper for quadratic form of a `2 × 2` Hermitian matrix `[[x, c], [c, x]]`. -/
private lemma re_quad_two (x c : ℝ) (z₀ z₁ : ℂ) :
    (starRingEnd ℂ z₀ * ((x : ℂ) * z₀ + (c : ℂ) * z₁) +
      starRingEnd ℂ z₁ * ((c : ℂ) * z₀ + (x : ℂ) * z₁)).re =
      x * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) + 2 * c * (starRingEnd ℂ z₀ * z₁).re := by
  have h0 : (starRingEnd ℂ z₀ * ((x : ℂ) * z₀)).re = x * ‖z₀‖ ^ 2 := by
    have : starRingEnd ℂ z₀ * ((x : ℂ) * z₀) = (x : ℂ) * (z₀ * starRingEnd ℂ z₀) := by ring
    rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h1 : (starRingEnd ℂ z₁ * ((x : ℂ) * z₁)).re = x * ‖z₁‖ ^ 2 := by
    have : starRingEnd ℂ z₁ * ((x : ℂ) * z₁) = (x : ℂ) * (z₁ * starRingEnd ℂ z₁) := by ring
    rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcross : (starRingEnd ℂ z₀ * ((c : ℂ) * z₁) + starRingEnd ℂ z₁ * ((c : ℂ) * z₀)).re =
      2 * c * (starRingEnd ℂ z₀ * z₁).re := by
    have hconj : starRingEnd ℂ z₁ * z₀ = starRingEnd ℂ (starRingEnd ℂ z₀ * z₁) := by
      simp [mul_comm]
    have ha : starRingEnd ℂ z₀ * ((c : ℂ) * z₁) = (c : ℂ) * (starRingEnd ℂ z₀ * z₁) := by ring
    have hb : starRingEnd ℂ z₁ * ((c : ℂ) * z₀) =
        (c : ℂ) * starRingEnd ℂ (starRingEnd ℂ z₀ * z₁) := by rw [← hconj]; ring
    rw [Complex.add_re, ha, hb]
    simp [Complex.mul_re]
    ring
  rw [mul_add, mul_add, Complex.add_re, Complex.add_re, Complex.add_re]
  have hcr : (starRingEnd ℂ z₀ * ((c : ℂ) * z₁)).re + (starRingEnd ℂ z₁ * ((c : ℂ) * z₀)).re =
      2 * c * (starRingEnd ℂ z₀ * z₁).re := by
    simpa [Complex.add_re] using hcross
  linarith

private lemma two_re_conj_mul_le (z₀ z₁ : ℂ) :
    |2 * (starRingEnd ℂ z₀ * z₁).re| ≤ ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 := by
  have h1 : |(starRingEnd ℂ z₀ * z₁).re| ≤ ‖z₀‖ * ‖z₁‖ := by
    calc |(starRingEnd ℂ z₀ * z₁).re| ≤ ‖starRingEnd ℂ z₀ * z₁‖ := Complex.abs_re_le_norm _
      _ = ‖z₀‖ * ‖z₁‖ := by simp
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_nonneg (‖z₀‖ - ‖z₁‖)]

/-- Lipschitz bounds on `polyC`, `polyN`, `polyS` for matrices of norm `≤ 11` and `‖polyC‖ ≤ 1`. -/
private lemma poly_lip {X Y : Mat ι} {ε : ℝ}
    (hX : ‖X‖ ≤ 11) (hY : ‖Y‖ ≤ 11) (hCX : ‖polyC X‖ ≤ 1) (hCY : ‖polyC Y‖ ≤ 1)
    (hXY : ‖X - Y‖ ≤ ε) :
    ‖polyN X - polyN Y‖ ≤ 485 * ε ∧ ‖polyS X - polyS Y‖ ≤ 486 * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hXY
  have hstar_diff : ‖star X - star Y‖ ≤ ε := by
    rw [← star_sub, norm_star]; exact hXY
  have hmul_lip : ∀ {A B A' B' : Mat ι} {a b' da db : ℝ},
      0 ≤ a → 0 ≤ b' → ‖A‖ ≤ a → ‖B'‖ ≤ b' → ‖A - A'‖ ≤ da → ‖B - B'‖ ≤ db →
      ‖A * B - A' * B'‖ ≤ a * db + da * b' := by
    intro A B A' B' a b' da db ha hb' hA hB' hdA hdB
    have heq : A * B - A' * B' = A * (B - B') + (A - A') * B' := by
      rw [mul_sub, sub_mul]; abel
    rw [heq]
    calc ‖A * (B - B') + (A - A') * B'‖
        ≤ ‖A * (B - B')‖ + ‖(A - A') * B'‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖B - B'‖ + ‖A - A'‖ * ‖B'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ a * db + da * b' :=
          add_le_add (mul_le_mul hA hdB (norm_nonneg _) ha)
            (mul_le_mul hdA hB' (norm_nonneg _) (norm_nonneg _ |>.trans hdA))
  have hC_diff : ‖polyC X - polyC Y‖ ≤ 44 * ε := by
    have heq : polyC X - polyC Y = (star X * X - star Y * Y) - (X * star X - Y * star Y) := by
      simp only [polyC]; abel
    rw [heq]
    have h1 := hmul_lip (by norm_num : (0 : ℝ) ≤ 11) (by norm_num : (0 : ℝ) ≤ 11)
      (by rwa [norm_star]) hY hstar_diff hXY
    have h2 := hmul_lip (by norm_num : (0 : ℝ) ≤ 11) (by norm_num : (0 : ℝ) ≤ 11)
      hX (by rwa [norm_star]) hXY hstar_diff
    calc ‖(star X * X - star Y * Y) - (X * star X - Y * star Y)‖
        ≤ ‖star X * X - star Y * Y‖ + ‖X * star X - Y * star Y‖ := norm_sub_le _ _
      _ ≤ (11 * ε + ε * 11) + (11 * ε + ε * 11) := add_le_add h1 h2
      _ = 44 * ε := by ring
  have hN_diff : ‖polyN X - polyN Y‖ ≤ 485 * ε := by
    have heq : polyN X - polyN Y =
        (1 / 2 : ℂ) • ((X * polyC X - Y * polyC Y) - (polyC X * X - polyC Y * Y)) := by
      simp only [polyN, ← smul_sub]
      congr 1; abel
    rw [heq, norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have h1 := hmul_lip (by norm_num : (0 : ℝ) ≤ 11) zero_le_one hX hCY hXY hC_diff
    have h2 := hmul_lip zero_le_one (by norm_num : (0 : ℝ) ≤ 11) hCX hY hC_diff hXY
    have h3 : ‖(X * polyC X - Y * polyC Y) - (polyC X * X - polyC Y * Y)‖ ≤
        (11 * (44 * ε) + ε * 1) + (1 * ε + 44 * ε * 11) :=
      (norm_sub_le _ _).trans (add_le_add h1 h2)
    linarith
  have hS_diff : ‖polyS X - polyS Y‖ ≤ 486 * ε := by
    have hP_diff : ‖(X - polyN X) - (Y - polyN Y)‖ ≤ 486 * ε := by
      have heq : (X - polyN X) - (Y - polyN Y) = (X - Y) - (polyN X - polyN Y) := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith)
    have heq : polyS X - polyS Y =
        (1 / 2 : ℂ) • (((X - polyN X) - (Y - polyN Y)) +
          star ((X - polyN X) - (Y - polyN Y))) := by
      simp only [polyS, ← smul_sub, star_sub]
      congr 1; abel
    rw [heq, norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have h3 : ‖((X - polyN X) - (Y - polyN Y)) + star ((X - polyN X) - (Y - polyN Y))‖ ≤
        2 * (486 * ε) := by
      calc _ ≤ ‖(X - polyN X) - (Y - polyN Y)‖ + ‖star ((X - polyN X) - (Y - polyN Y))‖ :=
            norm_add_le _ _
        _ = 2 * ‖(X - polyN X) - (Y - polyN Y)‖ := by rw [norm_star]; ring
        _ ≤ 2 * (486 * ε) := by linarith
    linarith
  exact ⟨hN_diff, hS_diff⟩

private lemma sub_cube_bounds {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ b - b ^ 3 ∧ b - b ^ 3 ≤ 1 := by
  refine ⟨?_, by nlinarith [pow_nonneg hb0 3]⟩
  have hfac : b - b ^ 3 = b * (1 - b) * (1 + b) := by ring
  rw [hfac]
  exact mul_nonneg (mul_nonneg hb0 (by linarith)) (by linarith)

/-- Equivalence decomposing `Fin (12 * r)` into the two endpoint scalars `0, 12r - 1` and the
`6r - 1` interior `2 × 2` blocks `(2j + 1, 2j + 2)` of `matB r`. -/
private def equivB (r : ℕ) (hr : 0 < r) : Fin 2 ⊕ (Fin (6 * r - 1) × Fin 2) ≃ Fin (12 * r) :=
  { toFun := fun
      | Sum.inl c => if c = 0 then ⟨0, by omega⟩ else ⟨12 * r - 1, by omega⟩
      | Sum.inr ⟨j, c⟩ => ⟨2 * j.val + 1 + c.val, by omega⟩
    invFun := fun i ↦
      if h0 : i.val = 0 then Sum.inl 0
      else if hlast : i.val + 1 = 12 * r then Sum.inl 1
      else Sum.inr (⟨(i.val - 1) / 2, by omega⟩, ⟨(i.val - 1) % 2, Nat.mod_lt _ (by norm_num)⟩)
    left_inv := fun x ↦ by
      rcases x with c | ⟨⟨j, hj⟩, c⟩
      · rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
        · simp
        · simp [show 12 * r - 1 ≠ 0 by omega, show 12 * r - 1 + 1 = 12 * r by omega]
      · rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl
        · simp only [Fin.val_zero, add_zero, show 2 * j + 1 ≠ 0 by omega,
            show 2 * j + 1 + 1 ≠ 12 * r by omega, ↓reduceDIte]
          congr 1
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        · simp only [Fin.val_one, show 2 * j + 1 + 1 ≠ 0 by omega,
            show 2 * j + 1 + 1 + 1 ≠ 12 * r by omega, ↓reduceDIte]
          congr 1
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    right_inv := fun ⟨i, hi⟩ ↦ by
      dsimp only
      by_cases h0 : i = 0
      · subst h0; simp
      · by_cases hlast : i + 1 = 12 * r
        · simp only [h0, hlast, ↓reduceDIte, one_ne_zero, ↓reduceIte]
          exact Fin.ext (by dsimp; omega)
        · simp only [h0, hlast, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega) }

private lemma polyS_matB_quad (r : ℕ) (hr : 0 < r) (v : EuclideanSpace ℂ (Fin (12 * r))) :
    (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS (matB r)) v)).re =
      10 * ‖v ⟨12 * r - 1, by omega⟩‖ ^ 2 +
      ∑ j : Fin (6 * r - 1),
        (10 * sB r (j.val + 1) *
            (‖v ⟨2 * j.val + 1, by omega⟩‖ ^ 2 + ‖v ⟨2 * j.val + 2, by omega⟩‖ ^ 2) +
          (bump (sB r (j.val + 1)) - bump (sB r (j.val + 1)) ^ 3) *
            (starRingEnd ℂ (v ⟨2 * j.val + 1, by omega⟩) * v ⟨2 * j.val + 2, by omega⟩).re) := by
  have hinner : inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS (matB r)) v) =
      ∑ i : Fin (12 * r), starRingEnd ℂ (v i) * (polyS (matB r) *ᵥ v.ofLp) i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (polyS (matB r) *ᵥ v.ofLp) i * starRingEnd ℂ (v i) = _
    ring
  rw [hinner, Complex.re_sum, ← Equiv.sum_comp (equivB r hr), Fintype.sum_sum_type,
    Fin.sum_univ_two, Fintype.sum_prod_type]
  have h0_term : (starRingEnd ℂ (v (equivB r hr (Sum.inl 0))) *
      (polyS (matB r) *ᵥ v.ofLp) (equivB r hr (Sum.inl 0))).re = 0 := by
    have he0 : equivB r hr (Sum.inl 0) = ⟨0, by omega⟩ := by simp [equivB]
    rw [he0]
    have hmv : (polyS (matB r) *ᵥ v.ofLp) ⟨0, by omega⟩ = 0 := by
      simp only [Matrix.mulVec, dotProduct, polyS_matB r hr, Matrix.of_apply]
      refine Finset.sum_eq_zero fun ⟨k, hk⟩ _ ↦ ?_
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [show 0 ≠ k by omega,
          show ¬ (0 % 2 = 1 ∧ 0 + 1 < 12 * r ∧ k = 0 + 1) by omega,
          show ¬ (k % 2 = 1 ∧ k + 1 < 12 * r ∧ 0 = k + 1) by omega, ↓reduceIte, zero_mul]
    rw [hmv, mul_zero, Complex.zero_re]
  have hlast_term : (starRingEnd ℂ (v (equivB r hr (Sum.inl 1))) *
      (polyS (matB r) *ᵥ v.ofLp) (equivB r hr (Sum.inl 1))).re =
      10 * ‖v ⟨12 * r - 1, by omega⟩‖ ^ 2 := by
    have he1 : equivB r hr (Sum.inl 1) = ⟨12 * r - 1, by omega⟩ := by simp [equivB]
    rw [he1]
    have hmv : (polyS (matB r) *ᵥ v.ofLp) ⟨12 * r - 1, by omega⟩ = 10 * v ⟨12 * r - 1, by omega⟩ := by
      simp only [Matrix.mulVec, dotProduct, polyS_matB r hr, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨12 * r - 1, by omega⟩]
      · simp [show 12 * r - 1 ≠ 0 by omega, show 12 * r - 1 + 1 = 12 * r by omega]
      · intro ⟨k, hk⟩ _ hk'
        have hne : 12 * r - 1 ≠ k := fun h ↦ hk' (Fin.ext h.symm)
        simp only [hne,
          show ¬ ((12 * r - 1) % 2 = 1 ∧ 12 * r - 1 + 1 < 12 * r ∧ k = 12 * r - 1 + 1) by omega,
          show ¬ (k % 2 = 1 ∧ k + 1 < 12 * r ∧ 12 * r - 1 = k + 1) by omega, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmv]
    have : starRingEnd ℂ (v ⟨12 * r - 1, by omega⟩) * (10 * v ⟨12 * r - 1, by omega⟩) =
        ((10 : ℝ) : ℂ) * (v ⟨12 * r - 1, by omega⟩ * starRingEnd ℂ (v ⟨12 * r - 1, by omega⟩)) := by
      push_cast; ring
    rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h0_term, hlast_term, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
  rw [Fin.sum_univ_two]
  have he1 : equivB r hr (Sum.inr (⟨j, hj⟩, 0)) = ⟨2 * j + 1, by omega⟩ := by
    ext; simp [equivB]
  have he2 : equivB r hr (Sum.inr (⟨j, hj⟩, 1)) = ⟨2 * j + 2, by omega⟩ := by
    ext; simp [equivB]
  rw [he1, he2]
  have hj1 : 2 * j + 1 < 12 * r := by omega
  have hj2 : 2 * j + 2 < 12 * r := by omega
  have hne : (⟨2 * j + 1, hj1⟩ : Fin (12 * r)) ≠ ⟨2 * j + 2, hj2⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hmv1 : (polyS (matB r) *ᵥ v.ofLp) ⟨2 * j + 1, hj1⟩ =
      ((10 * sB r (j + 1) : ℝ) : ℂ) * v ⟨2 * j + 1, hj1⟩ +
      (((bump (sB r (j + 1)) - bump (sB r (j + 1)) ^ 3) / 2 : ℝ) : ℂ) * v ⟨2 * j + 2, hj2⟩ := by
    simp only [Matrix.mulVec, dotProduct, polyS_matB r hr, Matrix.of_apply]
    trans (∑ k ∈ ({⟨2 * j + 1, hj1⟩, ⟨2 * j + 2, hj2⟩} : Finset (Fin (12 * r))),
      (if 2 * j + 1 = k.val then
        if 2 * j + 1 = 0 then 0
        else if 2 * j + 1 + 1 = 12 * r then 10
        else ((10 * sB r ((2 * j + 1 + 1) / 2) : ℝ) : ℂ)
       else if (2 * j + 1) % 2 = 1 ∧ 2 * j + 1 + 1 < 12 * r ∧ k.val = 2 * j + 1 + 1 then
        (((bump (sB r ((2 * j + 1 + 1) / 2)) - bump (sB r ((2 * j + 1 + 1) / 2)) ^ 3) / 2 : ℝ) : ℂ)
       else if k.val % 2 = 1 ∧ k.val + 1 < 12 * r ∧ 2 * j + 1 = k.val + 1 then
        (((bump (sB r ((k.val + 1) / 2)) - bump (sB r ((k.val + 1) / 2)) ^ 3) / 2 : ℝ) : ℂ)
       else 0) * v.ofLp k)
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hk1 : k ≠ 2 * j + 1 := fun h ↦ hnot.1 (Fin.ext h)
      have hk2 : k ≠ 2 * j + 2 := fun h ↦ hnot.2 (Fin.ext h)
      simp only [show 2 * j + 1 ≠ k by omega,
        show ¬ ((2 * j + 1) % 2 = 1 ∧ 2 * j + 1 + 1 < 12 * r ∧ k = 2 * j + 1 + 1) by omega,
        show ¬ (k % 2 = 1 ∧ k + 1 < 12 * r ∧ 2 * j + 1 = k + 1) by omega, ↓reduceIte, zero_mul]
    · rw [Finset.sum_pair hne]
      have hd1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      simp only [↓reduceIte, show 2 * j + 1 ≠ 0 by omega,
        show 2 * j + 1 + 1 ≠ 12 * r by omega, hd1, show 2 * j + 1 ≠ 2 * j + 2 by omega,
        show (2 * j + 1) % 2 = 1 by omega, show 2 * j + 1 + 1 < 12 * r by omega,
        show 2 * j + 2 = 2 * j + 1 + 1 by omega, and_self]
  have hmv2 : (polyS (matB r) *ᵥ v.ofLp) ⟨2 * j + 2, hj2⟩ =
      (((bump (sB r (j + 1)) - bump (sB r (j + 1)) ^ 3) / 2 : ℝ) : ℂ) * v ⟨2 * j + 1, hj1⟩ +
      ((10 * sB r (j + 1) : ℝ) : ℂ) * v ⟨2 * j + 2, hj2⟩ := by
    simp only [Matrix.mulVec, dotProduct, polyS_matB r hr, Matrix.of_apply]
    trans (∑ k ∈ ({⟨2 * j + 1, hj1⟩, ⟨2 * j + 2, hj2⟩} : Finset (Fin (12 * r))),
      (if 2 * j + 2 = k.val then
        if 2 * j + 2 = 0 then 0
        else if 2 * j + 2 + 1 = 12 * r then 10
        else ((10 * sB r ((2 * j + 2 + 1) / 2) : ℝ) : ℂ)
       else if (2 * j + 2) % 2 = 1 ∧ 2 * j + 2 + 1 < 12 * r ∧ k.val = 2 * j + 2 + 1 then
        (((bump (sB r ((2 * j + 2 + 1) / 2)) - bump (sB r ((2 * j + 2 + 1) / 2)) ^ 3) / 2 : ℝ) : ℂ)
       else if k.val % 2 = 1 ∧ k.val + 1 < 12 * r ∧ 2 * j + 2 = k.val + 1 then
        (((bump (sB r ((k.val + 1) / 2)) - bump (sB r ((k.val + 1) / 2)) ^ 3) / 2 : ℝ) : ℂ)
       else 0) * v.ofLp k)
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hk1 : k ≠ 2 * j + 1 := fun h ↦ hnot.1 (Fin.ext h)
      have hk2 : k ≠ 2 * j + 2 := fun h ↦ hnot.2 (Fin.ext h)
      simp only [show 2 * j + 2 ≠ k by omega,
        show ¬ ((2 * j + 2) % 2 = 1 ∧ 2 * j + 2 + 1 < 12 * r ∧ k = 2 * j + 2 + 1) by omega,
        show ¬ (k % 2 = 1 ∧ k + 1 < 12 * r ∧ 2 * j + 2 = k + 1) by omega, ↓reduceIte, zero_mul]
    · rw [Finset.sum_pair hne]
      have hd1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have hd2 : (2 * j + 2 + 1) / 2 = j + 1 := by omega
      simp only [↓reduceIte, show 2 * j + 2 ≠ 0 by omega,
        show 2 * j + 2 + 1 ≠ 12 * r by omega, hd1, hd2, show 2 * j + 2 ≠ 2 * j + 1 by omega,
        show ¬ (2 * j + 2) % 2 = 1 by omega, show (2 * j + 1) % 2 = 1 by omega,
        show 2 * j + 1 + 1 < 12 * r by omega, show 2 * j + 2 = 2 * j + 1 + 1 by omega,
        false_and, and_self]
  rw [hmv1, hmv2, ← Complex.add_re, re_quad_two]
  ring

private lemma norm_sq_matB (r : ℕ) (hr : 0 < r) (v : EuclideanSpace ℂ (Fin (12 * r))) :
    ‖v‖ ^ 2 = ‖v ⟨0, by omega⟩‖ ^ 2 + ‖v ⟨12 * r - 1, by omega⟩‖ ^ 2 +
      ∑ j : Fin (6 * r - 1),
        (‖v ⟨2 * j.val + 1, by omega⟩‖ ^ 2 + ‖v ⟨2 * j.val + 2, by omega⟩‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (equivB r hr), Fintype.sum_sum_type,
    Fin.sum_univ_two, Fintype.sum_prod_type]
  have he0 : equivB r hr (Sum.inl 0) = ⟨0, by omega⟩ := by simp [equivB]
  have he1 : equivB r hr (Sum.inl 1) = ⟨12 * r - 1, by omega⟩ := by simp [equivB]
  rw [he0, he1]
  congr 1
  refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h1 : equivB r hr (Sum.inr (⟨j, hj⟩, 0)) = ⟨2 * j + 1, by omega⟩ := by ext; simp [equivB]
  have h2 : equivB r hr (Sum.inr (⟨j, hj⟩, 1)) = ⟨2 * j + 2, by omega⟩ := by
    ext; simp [equivB]
  rw [h1, h2]

private lemma polyS_matB_le5 (r : ℕ) (hr : 0 < r) (v : EuclideanSpace ℂ (Fin (12 * r)))
    (hv_zero : ∀ i : Fin (12 * r), ¬ i.val < 6 * r - 1 → v i = 0) :
    (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS (matB r)) v)).re ≤ 5 * ‖v‖ ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [polyS_matB_quad r hr v, norm_sq_matB r hr v]
  have hlast0 : v ⟨12 * r - 1, by omega⟩ = 0 := hv_zero _ (by dsimp; omega)
  rw [hlast0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, add_zero, mul_add, Finset.mul_sum]
  have h0_nn : 0 ≤ 5 * ‖v ⟨0, by omega⟩‖ ^ 2 := by positivity
  suffices hsum : ∑ j : Fin (6 * r - 1),
      (10 * sB r (j.val + 1) *
          (‖v ⟨2 * j.val + 1, by omega⟩‖ ^ 2 + ‖v ⟨2 * j.val + 2, by omega⟩‖ ^ 2) +
        (bump (sB r (j.val + 1)) - bump (sB r (j.val + 1)) ^ 3) *
          (starRingEnd ℂ (v ⟨2 * j.val + 1, by omega⟩) * v ⟨2 * j.val + 2, by omega⟩).re) ≤
      ∑ j : Fin (6 * r - 1),
        5 * (‖v ⟨2 * j.val + 1, by omega⟩‖ ^ 2 + ‖v ⟨2 * j.val + 2, by omega⟩‖ ^ 2) by linarith
  refine Finset.sum_le_sum fun ⟨j, hj⟩ _ ↦ ?_
  by_cases hj_lo : j + 1 < 3 * r
  · by_cases hj_mid : 2 * r ≤ j + 1
    · have hs1 : 1 / 3 ≤ sB r (j + 1) := by
        simp only [sB]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : (2 * r : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hj_mid
        linarith
      have hs2 : sB r (j + 1) ≤ 2 / 3 := by
        simp only [sB]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : ((j + 1 : ℕ) : ℝ) ≤ (3 * r : ℝ) := by exact_mod_cast hj_lo.le
        linarith
      have hb1 : bump (sB r (j + 1)) = 1 := bump_eq_one hs1 hs2
      have hs_half : 10 * sB r (j + 1) ≤ 5 := by
        simp only [sB]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have : ((j + 1 : ℕ) : ℝ) ≤ (3 * r : ℝ) := by exact_mod_cast hj_lo.le
        linarith
      rw [hb1]; norm_num
      nlinarith [sq_nonneg ‖v ⟨2 * j + 1, by omega⟩‖, sq_nonneg ‖v ⟨2 * j + 2, by omega⟩‖]
    · push Not at hj_mid
      have hs0 : 0 ≤ sB r (j + 1) := by simp only [sB]; positivity
      have hs1 : sB r (j + 1) ≤ 1 / 3 := by
        simp only [sB]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : ((j + 1 : ℕ) : ℝ) ≤ (2 * r : ℝ) := by exact_mod_cast hj_mid.le
        linarith
      have hb0 := bump_nonneg hs0 (hs1.trans (by norm_num))
      have hb1 := bump_le_one (sB r (j + 1))
      obtain ⟨hdiff_nn, hdiff_le1⟩ := sub_cube_bounds hb0 hb1
      have hcross := two_re_conj_mul_le (v ⟨2 * j + 1, by omega⟩) (v ⟨2 * j + 2, by omega⟩)
      have hre_le : (starRingEnd ℂ (v ⟨2 * j + 1, by omega⟩) * v ⟨2 * j + 2, by omega⟩).re ≤
          (‖v ⟨2 * j + 1, by omega⟩‖ ^ 2 + ‖v ⟨2 * j + 2, by omega⟩‖ ^ 2) / 2 := by
        have := (abs_le.mp hcross).2; linarith
      nlinarith [sq_nonneg ‖v ⟨2 * j + 1, by omega⟩‖, sq_nonneg ‖v ⟨2 * j + 2, by omega⟩‖]
  · have hv1 : v ⟨2 * j + 1, by omega⟩ = 0 := hv_zero _ (by dsimp; omega)
    have hv2 : v ⟨2 * j + 2, by omega⟩ = 0 := hv_zero _ (by dsimp; omega)
    simp [hv1, hv2]

private lemma polyS_matB_ge5 (r : ℕ) (hr : 0 < r) (v : EuclideanSpace ℂ (Fin (12 * r)))
    (hv_zero : ∀ i : Fin (12 * r), i.val < 6 * r - 1 → v i = 0) :
    5 * ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS (matB r)) v)).re := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [polyS_matB_quad r hr v, norm_sq_matB r hr v]
  have h0_zero : v ⟨0, by omega⟩ = 0 := hv_zero _ (by dsimp; omega)
  rw [h0_zero, norm_zero, zero_pow two_ne_zero, zero_add, mul_add, Finset.mul_sum]
  have hlast_le : 5 * ‖v ⟨12 * r - 1, by omega⟩‖ ^ 2 ≤ 10 * ‖v ⟨12 * r - 1, by omega⟩‖ ^ 2 := by
    nlinarith [sq_nonneg ‖v ⟨12 * r - 1, by omega⟩‖]
  suffices hsum : ∑ j : Fin (6 * r - 1),
        5 * (‖v ⟨2 * j.val + 1, by omega⟩‖ ^ 2 + ‖v ⟨2 * j.val + 2, by omega⟩‖ ^ 2) ≤
      ∑ j : Fin (6 * r - 1),
        (10 * sB r (j.val + 1) *
            (‖v ⟨2 * j.val + 1, by omega⟩‖ ^ 2 + ‖v ⟨2 * j.val + 2, by omega⟩‖ ^ 2) +
          (bump (sB r (j.val + 1)) - bump (sB r (j.val + 1)) ^ 3) *
            (starRingEnd ℂ (v ⟨2 * j.val + 1, by omega⟩) * v ⟨2 * j.val + 2, by omega⟩).re) by
    linarith
  refine Finset.sum_le_sum fun ⟨j, hj⟩ _ ↦ ?_
  by_cases hj_hi : 3 * r ≤ j + 1
  · by_cases hj_mid : j + 1 ≤ 4 * r
    · have hs1 : 1 / 3 ≤ sB r (j + 1) := by
        simp only [sB]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : (3 * r : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hj_hi
        linarith
      have hs2 : sB r (j + 1) ≤ 2 / 3 := by
        simp only [sB]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : ((j + 1 : ℕ) : ℝ) ≤ (4 * r : ℝ) := by exact_mod_cast hj_mid
        linarith
      have hb1 : bump (sB r (j + 1)) = 1 := bump_eq_one hs1 hs2
      have hs_half : 5 ≤ 10 * sB r (j + 1) := by
        simp only [sB]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have : (3 * r : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hj_hi
        linarith
      rw [hb1]; norm_num
      nlinarith [sq_nonneg ‖v ⟨2 * j + 1, by omega⟩‖, sq_nonneg ‖v ⟨2 * j + 2, by omega⟩‖]
    · push Not at hj_mid
      have hs1 : 2 / 3 ≤ sB r (j + 1) := by
        simp only [sB]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : (4 * r : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hj_mid.le
        linarith
      have hs2 : sB r (j + 1) ≤ 1 := by
        simp only [sB]; rw [div_le_one (by positivity)]
        have : (j + 1 : ℕ) ≤ 6 * r := by omega
        exact_mod_cast this
      have hb0 := bump_nonneg (by linarith) hs2
      have hb1 := bump_le_one (sB r (j + 1))
      obtain ⟨hdiff_nn, hdiff_le1⟩ := sub_cube_bounds hb0 hb1
      have hcross := two_re_conj_mul_le (v ⟨2 * j + 1, by omega⟩) (v ⟨2 * j + 2, by omega⟩)
      have hre_ge : -((‖v ⟨2 * j + 1, by omega⟩‖ ^ 2 + ‖v ⟨2 * j + 2, by omega⟩‖ ^ 2) / 2) ≤
          (starRingEnd ℂ (v ⟨2 * j + 1, by omega⟩) * v ⟨2 * j + 2, by omega⟩).re := by
        have := (abs_le.mp hcross).1; linarith
      nlinarith [sq_nonneg ‖v ⟨2 * j + 1, by omega⟩‖, sq_nonneg ‖v ⟨2 * j + 2, by omega⟩‖]
  · have hv1 : v ⟨2 * j + 1, by omega⟩ = 0 := hv_zero _ (by dsimp; omega)
    have hv2 : v ⟨2 * j + 2, by omega⟩ = 0 := hv_zero _ (by dsimp; omega)
    simp [hv1, hv2]

private lemma polyS_matA_quad (r : ℕ) (y : EuclideanSpace ℂ (Fin (12 * r))) :
    (inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS (matA r)) y)).re =
      ∑ j : Fin (6 * r),
        (10 * tA r j.val * (‖y ⟨2 * j.val, by omega⟩‖ ^ 2 + ‖y ⟨2 * j.val + 1, by omega⟩‖ ^ 2) +
          (bump (tA r j.val) - bump (tA r j.val) ^ 3) *
            (starRingEnd ℂ (y ⟨2 * j.val, by omega⟩) * y ⟨2 * j.val + 1, by omega⟩).re) := by
  have hinner : inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS (matA r)) y) =
      ∑ i : Fin (12 * r), starRingEnd ℂ (y i) * (polyS (matA r) *ᵥ y.ofLp) i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (polyS (matA r) *ᵥ y.ofLp) i * starRingEnd ℂ (y i) = _
    ring
  rw [hinner, Complex.re_sum]
  let e2 : Fin (6 * r) × Fin 2 ≃ Fin (12 * r) :=
    { toFun := fun ⟨j, c⟩ ↦ ⟨2 * j.val + c.val, by omega⟩
      invFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨⟨j, hj⟩, c⟩ ↦ by
        rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl <;>
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨i, hi⟩ ↦ Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [e2, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Fin.val_one]
  have hne : (⟨2 * j, by omega⟩ : Fin (12 * r)) ≠ ⟨2 * j + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hmv0 : (polyS (matA r) *ᵥ y.ofLp) ⟨2 * j, by omega⟩ =
      ((10 * tA r j : ℝ) : ℂ) * y ⟨2 * j, by omega⟩ +
      (((bump (tA r j) - bump (tA r j) ^ 3) / 2 : ℝ) : ℂ) * y ⟨2 * j + 1, by omega⟩ := by
    simp only [Matrix.mulVec, dotProduct, polyS_matA, Matrix.of_apply]
    trans (∑ k ∈ ({⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩} : Finset (Fin (12 * r))),
      (if 2 * j = k.val then ((10 * tA r (2 * j / 2) : ℝ) : ℂ)
       else if (2 * j) % 2 = 0 ∧ k.val = 2 * j + 1 then
         (((bump (tA r (2 * j / 2)) - bump (tA r (2 * j / 2)) ^ 3) / 2 : ℝ) : ℂ)
       else if k.val % 2 = 0 ∧ 2 * j = k.val + 1 then
         (((bump (tA r (k.val / 2)) - bump (tA r (k.val / 2)) ^ 3) / 2 : ℝ) : ℂ)
       else 0) * y.ofLp k)
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hk0 : k ≠ 2 * j := fun h ↦ hnot.1 (Fin.ext h)
      have hk1 : k ≠ 2 * j + 1 := fun h ↦ hnot.2 (Fin.ext h)
      simp only [show 2 * j ≠ k by omega, show ¬ ((2 * j) % 2 = 0 ∧ k = 2 * j + 1) by omega,
        show ¬ (k % 2 = 0 ∧ 2 * j = k + 1) by omega, ↓reduceIte, zero_mul]
    · rw [Finset.sum_pair hne]
      have hd : 2 * j / 2 = j := by omega
      simp only [↓reduceIte, hd, show 2 * j ≠ 2 * j + 1 by omega,
        show (2 * j) % 2 = 0 by omega, and_self]
  have hmv1 : (polyS (matA r) *ᵥ y.ofLp) ⟨2 * j + 1, by omega⟩ =
      (((bump (tA r j) - bump (tA r j) ^ 3) / 2 : ℝ) : ℂ) * y ⟨2 * j, by omega⟩ +
      ((10 * tA r j : ℝ) : ℂ) * y ⟨2 * j + 1, by omega⟩ := by
    simp only [Matrix.mulVec, dotProduct, polyS_matA, Matrix.of_apply]
    trans (∑ k ∈ ({⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩} : Finset (Fin (12 * r))),
      (if 2 * j + 1 = k.val then ((10 * tA r ((2 * j + 1) / 2) : ℝ) : ℂ)
       else if (2 * j + 1) % 2 = 0 ∧ k.val = 2 * j + 1 + 1 then
         (((bump (tA r ((2 * j + 1) / 2)) - bump (tA r ((2 * j + 1) / 2)) ^ 3) / 2 : ℝ) : ℂ)
       else if k.val % 2 = 0 ∧ 2 * j + 1 = k.val + 1 then
         (((bump (tA r (k.val / 2)) - bump (tA r (k.val / 2)) ^ 3) / 2 : ℝ) : ℂ)
       else 0) * y.ofLp k)
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hk0 : k ≠ 2 * j := fun h ↦ hnot.1 (Fin.ext h)
      have hk1 : k ≠ 2 * j + 1 := fun h ↦ hnot.2 (Fin.ext h)
      simp only [show 2 * j + 1 ≠ k by omega,
        show ¬ ((2 * j + 1) % 2 = 0 ∧ k = 2 * j + 1 + 1) by omega,
        show ¬ (k % 2 = 0 ∧ 2 * j + 1 = k + 1) by omega, ↓reduceIte, zero_mul]
    · rw [Finset.sum_pair hne]
      have hd0 : 2 * j / 2 = j := by omega
      have hd1 : (2 * j + 1) / 2 = j := by omega
      simp only [↓reduceIte, hd0, hd1, show 2 * j + 1 ≠ 2 * j by omega,
        show ¬ (2 * j + 1) % 2 = 0 by omega, show (2 * j) % 2 = 0 by omega, false_and, and_self]
  rw [hmv0, hmv1, ← Complex.add_re, re_quad_two]
  ring

private lemma norm_sq_matA (r : ℕ) (y : EuclideanSpace ℂ (Fin (12 * r))) :
    ‖y‖ ^ 2 = ∑ j : Fin (6 * r),
      (‖y ⟨2 * j.val, by omega⟩‖ ^ 2 + ‖y ⟨2 * j.val + 1, by omega⟩‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  let e2 : Fin (6 * r) × Fin 2 ≃ Fin (12 * r) :=
    { toFun := fun ⟨j, c⟩ ↦ ⟨2 * j.val + c.val, by omega⟩
      invFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨⟨j, hj⟩, c⟩ ↦ by
        rcases (show c = 0 ∨ c = 1 by fin_cases c <;> simp) with rfl | rfl <;>
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨i, hi⟩ ↦ Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [Fin.sum_univ_two]; simp [e2]

private lemma polyS_matA_le4 (r : ℕ) (hr : 0 < r) (y : EuclideanSpace ℂ (Fin (12 * r)))
    (hy0 : ∀ i : Fin (12 * r), ¬ i.val < 4 * r → y i = 0) :
    (inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS (matA r)) y)).re ≤ 4 * ‖y‖ ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [polyS_matA_quad r y, norm_sq_matA r y, Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨j, hj⟩ _ ↦ ?_
  by_cases hj2 : j < 2 * r
  · have ht0 : 0 ≤ tA r j := by simp only [tA]; positivity
    have ht1 : tA r j ≤ 1 / 3 := by
      simp only [tA]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (j : ℝ) + 1 ≤ 2 * (r : ℝ) := by exact_mod_cast hj2
      linarith
    have hb0 := bump_nonneg ht0 (ht1.trans (by norm_num))
    have hb1 := bump_le_one (tA r j)
    obtain ⟨hdiff_nn, hdiff_le1⟩ := sub_cube_bounds hb0 hb1
    have hcross := two_re_conj_mul_le (y ⟨2 * j, by omega⟩) (y ⟨2 * j + 1, by omega⟩)
    have hre_le : (starRingEnd ℂ (y ⟨2 * j, by omega⟩) * y ⟨2 * j + 1, by omega⟩).re ≤
        (‖y ⟨2 * j, by omega⟩‖ ^ 2 + ‖y ⟨2 * j + 1, by omega⟩‖ ^ 2) / 2 := by
      have := (abs_le.mp hcross).2; linarith
    nlinarith [sq_nonneg ‖y ⟨2 * j, by omega⟩‖, sq_nonneg ‖y ⟨2 * j + 1, by omega⟩‖]
  · have hy1 : y ⟨2 * j, by omega⟩ = 0 := hy0 _ (by dsimp; omega)
    have hy2 : y ⟨2 * j + 1, by omega⟩ = 0 := hy0 _ (by dsimp; omega)
    simp [hy1, hy2]

private lemma polyS_matA_ge6 (r : ℕ) (hr : 0 < r) (y : EuclideanSpace ℂ (Fin (12 * r)))
    (hy0 : ∀ i : Fin (12 * r), ¬ 8 * r ≤ i.val → y i = 0) :
    6 * ‖y‖ ^ 2 ≤ (inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS (matA r)) y)).re := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [polyS_matA_quad r y, norm_sq_matA r y, Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨j, hj⟩ _ ↦ ?_
  by_cases hj4 : 4 * r ≤ j
  · have ht1 : 2 / 3 ≤ tA r j := by
      simp only [tA]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : 4 * (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj4
      linarith
    have ht2 : tA r j ≤ 1 := by
      simp only [tA]; rw [div_le_one (by positivity)]
      have : (j : ℝ) + 1 ≤ 6 * (r : ℝ) := by exact_mod_cast hj
      linarith
    have hb0 := bump_nonneg (by linarith) ht2
    have hb1 := bump_le_one (tA r j)
    obtain ⟨hdiff_nn, hdiff_le1⟩ := sub_cube_bounds hb0 hb1
    have hcross := two_re_conj_mul_le (y ⟨2 * j, by omega⟩) (y ⟨2 * j + 1, by omega⟩)
    have hre_ge : -((‖y ⟨2 * j, by omega⟩‖ ^ 2 + ‖y ⟨2 * j + 1, by omega⟩‖ ^ 2) / 2) ≤
        (starRingEnd ℂ (y ⟨2 * j, by omega⟩) * y ⟨2 * j + 1, by omega⟩).re := by
      have := (abs_le.mp hcross).1; linarith
    nlinarith [sq_nonneg ‖y ⟨2 * j, by omega⟩‖, sq_nonneg ‖y ⟨2 * j + 1, by omega⟩‖]
  · have hy1 : y ⟨2 * j, by omega⟩ = 0 := hy0 _ (by dsimp; omega)
    have hy2 : y ⟨2 * j + 1, by omega⟩ = 0 := hy0 _ (by dsimp; omega)
    simp [hy1, hy2]

private lemma proj_trace_nat {κ : Type*} [Fintype κ] [DecidableEq κ] {Q : Mat κ}
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) : ∃ k : ℕ, Q.trace = (k : ℂ) := by
  refine ⟨(Finset.univ.filter fun i : κ ↦ hQ.eigenvalues i = 1).card, ?_⟩
  rw [hQ.trace_eq_sum_eigenvalues]
  have h01 : ∀ i : κ, hQ.eigenvalues i = 0 ∨ hQ.eigenvalues i = 1 := by
    intro i
    set y := hQ.eigenvectorBasis i
    set d := hQ.eigenvalues i
    have hy_eig : Q *ᵥ y.ofLp = (d : ℂ) • y.ofLp := by
      simpa [RCLike.real_smul_eq_coe_smul] using hQ.mulVec_eigenvectorBasis i
    have hsq : ((d : ℂ) * (d : ℂ)) • y.ofLp = (d : ℂ) • y.ofLp := by
      calc ((d : ℂ) * (d : ℂ)) • y.ofLp
          = (d : ℂ) • (Q *ᵥ y.ofLp) := by rw [hy_eig, smul_smul]
        _ = Q *ᵥ ((d : ℂ) • y.ofLp) := (Matrix.mulVec_smul _ _ _).symm
        _ = (Q * Q) *ᵥ y.ofLp := by rw [← hy_eig, Matrix.mulVec_mulVec]
        _ = (d : ℂ) • y.ofLp := by rw [hQ2, hy_eig]
    have hy_ne : y.ofLp ≠ 0 := by
      intro h0
      have h1 : ‖y‖ = 1 := hQ.eigenvectorBasis.orthonormal.1 i
      have h2 : y = 0 := PiLp.ext fun j ↦ congrFun h0 j
      rw [h2, norm_zero] at h1; norm_num at h1
    have hd_eq : (d : ℂ) * (d : ℂ) = (d : ℂ) := smul_left_injective ℂ hy_ne hsq
    have hd_real : d * d = d := by exact_mod_cast hd_eq
    have : d * (d - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hsum : ∑ i : κ, (hQ.eigenvalues i : ℂ) =
      ∑ i : κ, (if hQ.eigenvalues i = 1 then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by rcases h01 i with h | h <;> simp [h]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  rw [hsum, Finset.sum_boole]

private lemma diag_lt_trace (N K : ℕ) (hK : K ≤ N) :
    (Matrix.diagonal fun i : Fin N ↦ if i.val < K then (1 : ℂ) else 0).trace = (K : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ↓reduceIte, Finset.sum_boole]
  congr 1
  have hbij : (Finset.univ.filter fun i : Fin N ↦ i.val < K) =
      (Finset.univ : Finset (Fin K)).map
        ⟨fun j ↦ ⟨j.val, by omega⟩, fun ⟨a, _⟩ ⟨b, _⟩ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hlt; exact ⟨⟨i, hlt⟩, rfl⟩
    · rintro ⟨⟨j, hj⟩, heq⟩; have hji : j = i := congrArg Fin.val heq; omega
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def eMidEven (r : ℕ) (u : Fin (2 * r)) : Fin (12 * r) := ⟨4 * r + 2 * u.val, by omega⟩
private def eMidOdd (r : ℕ) (u : Fin (2 * r)) : Fin (12 * r) := ⟨4 * r + 2 * u.val + 1, by omega⟩
private def eMidPair (r : ℕ) : Fin (2 * r) × Fin 2 → Fin (12 * r) :=
  fun ⟨w, c⟩ ↦ if c = 0 then eMidEven r w else eMidOdd r w

private lemma eMidEven_inj (r : ℕ) : Function.Injective (eMidEven r) := fun ⟨u, hu⟩ ⟨v, hv⟩ h ↦ by
  have := congrArg Fin.val h; dsimp [eMidEven] at this; exact Fin.ext (by dsimp; omega)

private lemma eMidOdd_inj (r : ℕ) : Function.Injective (eMidOdd r) := fun ⟨u, hu⟩ ⟨v, hv⟩ h ↦ by
  have := congrArg Fin.val h; dsimp [eMidOdd] at this; exact Fin.ext (by dsimp; omega)

private lemma eMidPair_inj (r : ℕ) : Function.Injective (eMidPair r) := by
  rintro ⟨w₁, c₁⟩ ⟨w₂, c₂⟩ h
  rcases (show c₁ = 0 ∨ c₁ = 1 by fin_cases c₁ <;> simp) with rfl | rfl <;>
  rcases (show c₂ = 0 ∨ c₂ = 1 by fin_cases c₂ <;> simp) with rfl | rfl <;>
    simp only [eMidPair, ↓reduceIte, one_ne_zero] at h
  · exact Prod.ext (eMidEven_inj r h) rfl
  · exfalso; have := congrArg Fin.val h; dsimp [eMidEven, eMidOdd] at this; omega
  · exfalso; have := congrArg Fin.val h; dsimp [eMidEven, eMidOdd] at this; omega
  · exact Prod.ext (eMidOdd_inj r h) rfl

private lemma mem_image_eMidPair_of_mid {r : ℕ} {k : Fin (12 * r)}
    (h1 : 4 * r ≤ k.val) (h2 : k.val < 8 * r) :
    k ∈ Finset.univ.image (eMidPair r) := by
  refine Finset.mem_image.mpr ⟨(⟨(k.val - 4 * r) / 2, by omega⟩,
    if k.val % 2 = 0 then 0 else 1), Finset.mem_univ _, ?_⟩
  by_cases hev : k.val % 2 = 0
  · simp only [eMidPair, hev, ↓reduceIte]; exact Fin.ext (by dsimp [eMidEven]; omega)
  · simp only [eMidPair, hev, one_ne_zero, ↓reduceIte]; exact Fin.ext (by dsimp [eMidOdd]; omega)

/-- Embedding `Q₁ ⊕ Q₂` into the plateau coordinates `4r ≤ i < 8r` of `Mat (Fin (12 * r))`. -/
private def embedMid (r : ℕ) (Q₁ Q₂ : Mat (Fin (2 * r))) : Mat (Fin (12 * r)) :=
  Matrix.of fun i j ↦
    if h : 4 * r ≤ i.val ∧ i.val < 8 * r ∧ 4 * r ≤ j.val ∧ j.val < 8 * r then
      if i.val % 2 = 0 ∧ j.val % 2 = 0 then
        Q₁ ⟨(i.val - 4 * r) / 2, by omega⟩ ⟨(j.val - 4 * r) / 2, by omega⟩
      else if i.val % 2 = 1 ∧ j.val % 2 = 1 then
        Q₂ ⟨(i.val - 4 * r) / 2, by omega⟩ ⟨(j.val - 4 * r) / 2, by omega⟩
      else 0
    else 0

private lemma embedMid_eq_zero_of_not_mid_right {r : ℕ} {Q₁ Q₂ : Mat (Fin (2 * r))}
    {i j : Fin (12 * r)} (hj : ¬ (4 * r ≤ j.val ∧ j.val < 8 * r)) :
    embedMid r Q₁ Q₂ i j = 0 := by
  have h : ¬ (4 * r ≤ i.val ∧ i.val < 8 * r ∧ 4 * r ≤ j.val ∧ j.val < 8 * r) :=
    fun h' ↦ hj ⟨h'.2.2.1, h'.2.2.2⟩
  simp only [embedMid, Matrix.of_apply, h, ↓reduceDIte]

private lemma embedMid_eq_zero_of_not_mid_left {r : ℕ} {Q₁ Q₂ : Mat (Fin (2 * r))}
    {i j : Fin (12 * r)} (hi : ¬ (4 * r ≤ i.val ∧ i.val < 8 * r)) :
    embedMid r Q₁ Q₂ i j = 0 := by
  have h : ¬ (4 * r ≤ i.val ∧ i.val < 8 * r ∧ 4 * r ≤ j.val ∧ j.val < 8 * r) :=
    fun h' ↦ hi ⟨h'.1, h'.2.1⟩
  simp only [embedMid, Matrix.of_apply, h, ↓reduceDIte]

private lemma embedMid_isHermitian (r : ℕ) {Q₁ Q₂ : Mat (Fin (2 * r))}
    (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian) : (embedMid r Q₁ Q₂).IsHermitian := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [embedMid, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hM : 4 * r ≤ i ∧ i < 8 * r ∧ 4 * r ≤ j ∧ j < 8 * r
  · simp only [hM, and_self, ↓reduceDIte]
    by_cases hi0 : i % 2 = 0 <;> by_cases hj0 : j % 2 = 0
    · simp only [hi0, hj0, and_self, ↓reduceIte]
      have := congrFun (congrFun hQ₁ ⟨(i - 4 * r) / 2, by omega⟩) ⟨(j - 4 * r) / 2, by omega⟩
      simpa [Matrix.conjTranspose_apply] using this
    · simp only [hi0, hj0, zero_ne_one, and_false, false_and, ↓reduceIte, star_zero]
    · simp only [hi0, hj0, zero_ne_one, and_false, false_and, ↓reduceIte, star_zero]
    · have hi1 : i % 2 = 1 := by omega
      have hj1 : j % 2 = 1 := by omega
      simp only [hi1, hj1, and_self, one_ne_zero, ↓reduceIte]
      have := congrFun (congrFun hQ₂ ⟨(i - 4 * r) / 2, by omega⟩) ⟨(j - 4 * r) / 2, by omega⟩
      simpa [Matrix.conjTranspose_apply] using this
  · have hM' : ¬ (4 * r ≤ j ∧ j < 8 * r ∧ 4 * r ≤ i ∧ i < 8 * r) := fun h ↦
      hM ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    simp only [hM, hM', ↓reduceDIte, star_zero]

private lemma embedMid_idem (r : ℕ) {Q₁ Q₂ : Mat (Fin (2 * r))}
    (hQ₁ : Q₁ * Q₁ = Q₁) (hQ₂ : Q₂ * Q₂ = Q₂) :
    embedMid r Q₁ Q₂ * embedMid r Q₁ Q₂ = embedMid r Q₁ Q₂ := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [Matrix.mul_apply]
  by_cases hM : 4 * r ≤ i ∧ i < 8 * r ∧ 4 * r ≤ j ∧ j < 8 * r
  · by_cases hi0 : i % 2 = 0
    · by_cases hj0 : j % 2 = 0
      · have hrhs : embedMid r Q₁ Q₂ ⟨i, hi⟩ ⟨j, hj⟩ =
            Q₁ ⟨(i - 4 * r) / 2, by omega⟩ ⟨(j - 4 * r) / 2, by omega⟩ := by
          simp only [embedMid, Matrix.of_apply, hM, and_self, ↓reduceDIte, hi0, hj0, ↓reduceIte]
        rw [hrhs]
        have hsub : ∑ k : Fin (12 * r), embedMid r Q₁ Q₂ ⟨i, hi⟩ k * embedMid r Q₁ Q₂ k ⟨j, hj⟩ =
            ∑ k ∈ Finset.univ.image (eMidEven r),
              embedMid r Q₁ Q₂ ⟨i, hi⟩ k * embedMid r Q₁ Q₂ k ⟨j, hj⟩ := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
          by_cases hkM : 4 * r ≤ k ∧ k < 8 * r ∧ k % 2 = 0
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨⟨(k - 4 * r) / 2, by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp [eMidEven]; omega)⟩
          · have h0 : embedMid r Q₁ Q₂ ⟨i, hi⟩ ⟨k, hk⟩ = 0 := by
              simp only [embedMid, Matrix.of_apply]
              by_cases h1 : 4 * r ≤ i ∧ i < 8 * r ∧ 4 * r ≤ k ∧ k < 8 * r
              · have hk0 : ¬ k % 2 = 0 := fun h ↦ hkM ⟨h1.2.2.1, h1.2.2.2, h⟩
                simp only [h1, and_self, ↓reduceDIte, hk0, show ¬ i % 2 = 1 by omega, and_false,
                  false_and, ↓reduceIte]
              · simp only [h1, ↓reduceDIte]
            rw [h0, zero_mul]
        rw [hsub, Finset.sum_image (fun a _ b _ h ↦ eMidEven_inj r h)]
        have hsum : ∑ w : Fin (2 * r),
              embedMid r Q₁ Q₂ ⟨i, hi⟩ (eMidEven r w) * embedMid r Q₁ Q₂ (eMidEven r w) ⟨j, hj⟩ =
            ∑ w : Fin (2 * r),
              Q₁ ⟨(i - 4 * r) / 2, by omega⟩ w * Q₁ w ⟨(j - 4 * r) / 2, by omega⟩ := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hw1 : 4 * r ≤ (eMidEven r w).val ∧ (eMidEven r w).val < 8 * r := by
            dsimp [eMidEven]; omega
          have hw0 : (eMidEven r w).val % 2 = 0 := by dsimp [eMidEven]; omega
          have hwdiv : ((eMidEven r w).val - 4 * r) / 2 = w.val := by dsimp [eMidEven]; omega
          simp only [embedMid, Matrix.of_apply, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2,
            hw1.1, hw1.2, and_self, ↓reduceDIte, hi0, hj0, hw0, ↓reduceIte, hwdiv, Fin.eta]
        rw [hsum]
        have := congrFun (congrFun hQ₁ ⟨(i - 4 * r) / 2, by omega⟩) ⟨(j - 4 * r) / 2, by omega⟩
        simpa [Matrix.mul_apply] using this
      · have hrhs : embedMid r Q₁ Q₂ ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
          simp only [embedMid, Matrix.of_apply, hM, and_self, ↓reduceDIte, hj0,
            show ¬ i % 2 = 1 by omega, and_false, false_and, ↓reduceIte]
        rw [hrhs]
        refine Finset.sum_eq_zero fun ⟨k, hk⟩ _ ↦ ?_
        by_cases hk0 : k % 2 = 0
        · have h0 : embedMid r Q₁ Q₂ ⟨k, hk⟩ ⟨j, hj⟩ = 0 := by
            simp only [embedMid, Matrix.of_apply]
            by_cases h1 : 4 * r ≤ k ∧ k < 8 * r ∧ 4 * r ≤ j ∧ j < 8 * r
            · simp only [h1, and_self, ↓reduceDIte, hj0, show ¬ k % 2 = 1 by omega, and_false,
                false_and, ↓reduceIte]
            · simp only [h1, ↓reduceDIte]
          rw [h0, mul_zero]
        · have h0 : embedMid r Q₁ Q₂ ⟨i, hi⟩ ⟨k, hk⟩ = 0 := by
            simp only [embedMid, Matrix.of_apply]
            by_cases h1 : 4 * r ≤ i ∧ i < 8 * r ∧ 4 * r ≤ k ∧ k < 8 * r
            · simp only [h1, and_self, ↓reduceDIte, hk0, show ¬ i % 2 = 1 by omega, and_false,
                false_and, ↓reduceIte]
            · simp only [h1, ↓reduceDIte]
          rw [h0, zero_mul]
    · have hi1 : i % 2 = 1 := by omega
      by_cases hj1 : j % 2 = 1
      · have hrhs : embedMid r Q₁ Q₂ ⟨i, hi⟩ ⟨j, hj⟩ =
            Q₂ ⟨(i - 4 * r) / 2, by omega⟩ ⟨(j - 4 * r) / 2, by omega⟩ := by
          simp only [embedMid, Matrix.of_apply, hM, and_self, ↓reduceDIte, hi1, hj1,
            one_ne_zero, ↓reduceIte]
        rw [hrhs]
        have hsub : ∑ k : Fin (12 * r), embedMid r Q₁ Q₂ ⟨i, hi⟩ k * embedMid r Q₁ Q₂ k ⟨j, hj⟩ =
            ∑ k ∈ Finset.univ.image (eMidOdd r),
              embedMid r Q₁ Q₂ ⟨i, hi⟩ k * embedMid r Q₁ Q₂ k ⟨j, hj⟩ := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
          by_cases hkM : 4 * r ≤ k ∧ k < 8 * r ∧ k % 2 = 1
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨⟨(k - 4 * r) / 2, by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp [eMidOdd]; omega)⟩
          · have h0 : embedMid r Q₁ Q₂ ⟨i, hi⟩ ⟨k, hk⟩ = 0 := by
              simp only [embedMid, Matrix.of_apply]
              by_cases h1 : 4 * r ≤ i ∧ i < 8 * r ∧ 4 * r ≤ k ∧ k < 8 * r
              · have hk1 : ¬ k % 2 = 1 := fun h ↦ hkM ⟨h1.2.2.1, h1.2.2.2, h⟩
                simp only [h1, and_self, ↓reduceDIte, hi0, hk1, false_and, and_false, ↓reduceIte]
              · simp only [h1, ↓reduceDIte]
            rw [h0, zero_mul]
        rw [hsub, Finset.sum_image (fun a _ b _ h ↦ eMidOdd_inj r h)]
        have hsum : ∑ w : Fin (2 * r),
              embedMid r Q₁ Q₂ ⟨i, hi⟩ (eMidOdd r w) * embedMid r Q₁ Q₂ (eMidOdd r w) ⟨j, hj⟩ =
            ∑ w : Fin (2 * r),
              Q₂ ⟨(i - 4 * r) / 2, by omega⟩ w * Q₂ w ⟨(j - 4 * r) / 2, by omega⟩ := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hw1 : 4 * r ≤ (eMidOdd r w).val ∧ (eMidOdd r w).val < 8 * r := by
            dsimp [eMidOdd]; omega
          have hw1' : (eMidOdd r w).val % 2 = 1 := by dsimp [eMidOdd]; omega
          have hwdiv : ((eMidOdd r w).val - 4 * r) / 2 = w.val := by dsimp [eMidOdd]; omega
          simp only [embedMid, Matrix.of_apply, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2,
            hw1.1, hw1.2, and_self, ↓reduceDIte, hi1, hj1, hw1', one_ne_zero, ↓reduceIte,
            hwdiv, Fin.eta]
        rw [hsum]
        have := congrFun (congrFun hQ₂ ⟨(i - 4 * r) / 2, by omega⟩) ⟨(j - 4 * r) / 2, by omega⟩
        simpa [Matrix.mul_apply] using this
      · have hrhs : embedMid r Q₁ Q₂ ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
          simp only [embedMid, Matrix.of_apply, hM, and_self, ↓reduceDIte, hi0, hj1,
            false_and, and_false, ↓reduceIte]
        rw [hrhs]
        refine Finset.sum_eq_zero fun ⟨k, hk⟩ _ ↦ ?_
        by_cases hk1 : k % 2 = 1
        · have h0 : embedMid r Q₁ Q₂ ⟨k, hk⟩ ⟨j, hj⟩ = 0 := by
            simp only [embedMid, Matrix.of_apply]
            by_cases h1 : 4 * r ≤ k ∧ k < 8 * r ∧ 4 * r ≤ j ∧ j < 8 * r
            · simp only [h1, and_self, ↓reduceDIte, show ¬ k % 2 = 0 by omega, hj1, false_and,
                and_false, ↓reduceIte]
            · simp only [h1, ↓reduceDIte]
          rw [h0, mul_zero]
        · have h0 : embedMid r Q₁ Q₂ ⟨i, hi⟩ ⟨k, hk⟩ = 0 := by
            simp only [embedMid, Matrix.of_apply]
            by_cases h1 : 4 * r ≤ i ∧ i < 8 * r ∧ 4 * r ≤ k ∧ k < 8 * r
            · simp only [h1, and_self, ↓reduceDIte, hi0, hk1, false_and, and_false, ↓reduceIte]
            · simp only [h1, ↓reduceDIte]
          rw [h0, zero_mul]
  · have hrhs : embedMid r Q₁ Q₂ ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
      simp only [embedMid, Matrix.of_apply, hM, ↓reduceDIte]
    rw [hrhs]
    refine Finset.sum_eq_zero fun ⟨k, hk⟩ _ ↦ ?_
    by_cases hiM : 4 * r ≤ i ∧ i < 8 * r
    · have hjM : ¬ (4 * r ≤ j ∧ j < 8 * r) := fun h ↦ hM ⟨hiM.1, hiM.2, h.1, h.2⟩
      rw [embedMid_eq_zero_of_not_mid_right (i := ⟨k, hk⟩) (j := ⟨j, hj⟩) hjM, mul_zero]
    · rw [embedMid_eq_zero_of_not_mid_left (i := ⟨i, hi⟩) (j := ⟨k, hk⟩) hiM, zero_mul]

private lemma embedMid_trace (r : ℕ) (Q₁ Q₂ : Mat (Fin (2 * r))) :
    (embedMid r Q₁ Q₂).trace = Q₁.trace + Q₂.trace := by
  simp only [Matrix.trace, Matrix.diag]
  have hsupp : ∑ i : Fin (12 * r), embedMid r Q₁ Q₂ i i =
      ∑ i ∈ Finset.univ.image (eMidPair r), embedMid r Q₁ Q₂ i i := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun ⟨i, hi⟩ _ hnot ↦ ?_
    have hnotM : ¬ (4 * r ≤ i ∧ i < 8 * r) := fun hM ↦ hnot (mem_image_eMidPair_of_mid hM.1 hM.2)
    exact embedMid_eq_zero_of_not_mid_left hnotM
  rw [hsupp, Finset.sum_image (fun a _ b _ h ↦ eMidPair_inj r h), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, eMidPair, ↓reduceIte, one_ne_zero, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ ↦ ?_
  · have hwM : 4 * r ≤ (eMidEven r w).val ∧ (eMidEven r w).val < 8 * r := by dsimp [eMidEven]; omega
    have hw0 : (eMidEven r w).val % 2 = 0 := by dsimp [eMidEven]; omega
    have hwdiv : ((eMidEven r w).val - 4 * r) / 2 = w.val := by dsimp [eMidEven]; omega
    simp only [embedMid, Matrix.of_apply, hwM.1, hwM.2, and_self, ↓reduceDIte, hw0, ↓reduceIte,
      hwdiv, Fin.eta]
  · have hwM : 4 * r ≤ (eMidOdd r w).val ∧ (eMidOdd r w).val < 8 * r := by dsimp [eMidOdd]; omega
    have hw1 : (eMidOdd r w).val % 2 = 1 := by dsimp [eMidOdd]; omega
    have hwdiv : ((eMidOdd r w).val - 4 * r) / 2 = w.val := by dsimp [eMidOdd]; omega
    simp only [embedMid, Matrix.of_apply, hwM.1, hwM.2, and_self, ↓reduceDIte, hw1,
      one_ne_zero, ↓reduceIte, hwdiv, Fin.eta]

private lemma norm_sub_embedMid_le (r : ℕ) (P' : Mat (Fin (12 * r)))
    (Q₁ Q₂ : Mat (Fin (2 * r))) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h11 : ‖Matrix.of (fun u v ↦ P' (eMidEven r u) (eMidEven r v)) - Q₁‖ ≤ c₁)
    (h22 : ‖Matrix.of (fun u v ↦ P' (eMidOdd r u) (eMidOdd r v)) - Q₂‖ ≤ c₁)
    (h12 : ‖Matrix.of (fun u v ↦ P' (eMidEven r u) (eMidOdd r v))‖ ≤ c₂)
    (h21 : ‖Matrix.of (fun u v ↦ P' (eMidOdd r u) (eMidEven r v))‖ ≤ c₂) :
    let RM : Mat (Fin (12 * r)) :=
      Matrix.diagonal fun i ↦ if 4 * r ≤ i.val ∧ i.val < 8 * r then (1 : ℂ) else 0
    ‖RM * P' * RM - embedMid r Q₁ Q₂‖ ≤ 2 * (c₁ + c₂) := by
  intro RM
  set PM : Mat (Fin (12 * r)) := RM * P' * RM
  set QM : Mat (Fin (12 * r)) := embedMid r Q₁ Q₂
  set P₁₁ : Mat (Fin (2 * r)) := Matrix.of fun u v ↦ P' (eMidEven r u) (eMidEven r v)
  set P₁₂ : Mat (Fin (2 * r)) := Matrix.of fun u v ↦ P' (eMidEven r u) (eMidOdd r v)
  set P₂₁ : Mat (Fin (2 * r)) := Matrix.of fun u v ↦ P' (eMidOdd r u) (eMidEven r v)
  set P₂₂ : Mat (Fin (2 * r)) := Matrix.of fun u v ↦ P' (eMidOdd r u) (eMidOdd r v)
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (PM - QM)‖ ≤ 2 * (c₁ + c₂)
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
  let xe : EuclideanSpace ℂ (Fin (2 * r)) := WithLp.toLp 2 fun u ↦ x (eMidEven r u)
  let xo : EuclideanSpace ℂ (Fin (2 * r)) := WithLp.toLp 2 fun u ↦ x (eMidOdd r u)
  have hxe_le : ‖xe‖ ≤ ‖x‖ := by
    have hsq : ‖xe‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ u : Fin (2 * r), ‖xe u‖ ^ 2
          = ∑ i ∈ Finset.univ.image (eMidEven r), ‖x i‖ ^ 2 := by
            rw [Finset.sum_image (fun a _ b _ h ↦ eMidEven_inj r h)]
        _ ≤ ∑ i : Fin (12 * r), ‖x i‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    nlinarith [norm_nonneg xe, norm_nonneg x]
  have hxo_le : ‖xo‖ ≤ ‖x‖ := by
    have hsq : ‖xo‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ u : Fin (2 * r), ‖xo u‖ ^ 2
          = ∑ i ∈ Finset.univ.image (eMidOdd r), ‖x i‖ ^ 2 := by
            rw [Finset.sum_image (fun a _ b _ h ↦ eMidOdd_inj r h)]
        _ ≤ ∑ i : Fin (12 * r), ‖x i‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    nlinarith [norm_nonneg xo, norm_nonneg x]
  let ye : EuclideanSpace ℂ (Fin (2 * r)) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (P₁₁ - Q₁) xe + Matrix.toEuclideanCLM (𝕜 := ℂ) P₁₂ xo
  let yo : EuclideanSpace ℂ (Fin (2 * r)) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) P₂₁ xe + Matrix.toEuclideanCLM (𝕜 := ℂ) (P₂₂ - Q₂) xo
  have hcoord_e (u : Fin (2 * r)) :
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (PM - QM) x) (eMidEven r u) = ye u := by
    change ∑ k : Fin (12 * r), (PM - QM) (eMidEven r u) k * x k =
      (∑ v : Fin (2 * r), (P₁₁ - Q₁) u v * x (eMidEven r v)) +
      (∑ v : Fin (2 * r), P₁₂ u v * x (eMidOdd r v))
    have hsupp : ∑ k : Fin (12 * r), (PM - QM) (eMidEven r u) k * x k =
        ∑ k ∈ Finset.univ.image (eMidPair r), (PM - QM) (eMidEven r u) k * x k := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
      have hnotM : ¬ (4 * r ≤ k ∧ k < 8 * r) := fun hM ↦ hnot (mem_image_eMidPair_of_mid hM.1 hM.2)
      have hPM0 : PM (eMidEven r u) ⟨k, hk⟩ = 0 := by
        simp only [PM, RM, Matrix.mul_diagonal, hnotM, ↓reduceIte, mul_zero]
      have hQM0 : QM (eMidEven r u) ⟨k, hk⟩ = 0 := embedMid_eq_zero_of_not_mid_right hnotM
      simp only [Matrix.sub_apply, hPM0, hQM0, sub_self, zero_mul]
    rw [hsupp, Finset.sum_image (fun a _ b _ h ↦ eMidPair_inj r h), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, eMidPair, ↓reduceIte, one_ne_zero, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun v _ ↦ ?_
    · have huM : 4 * r ≤ (eMidEven r u).val ∧ (eMidEven r u).val < 8 * r := by dsimp [eMidEven]; omega
      have hvM : 4 * r ≤ (eMidEven r v).val ∧ (eMidEven r v).val < 8 * r := by dsimp [eMidEven]; omega
      have hu0 : (eMidEven r u).val % 2 = 0 := by dsimp [eMidEven]; omega
      have hv0 : (eMidEven r v).val % 2 = 0 := by dsimp [eMidEven]; omega
      have hudiv : ((eMidEven r u).val - 4 * r) / 2 = u.val := by dsimp [eMidEven]; omega
      have hvdiv : ((eMidEven r v).val - 4 * r) / 2 = v.val := by dsimp [eMidEven]; omega
      simp only [PM, QM, embedMid, RM, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.of_apply, huM.1, huM.2, hvM.1, hvM.2, and_self, ↓reduceIte, ↓reduceDIte, hu0, hv0,
        hudiv, hvdiv, Fin.eta, one_mul, mul_one, P₁₁]
    · have huM : 4 * r ≤ (eMidEven r u).val ∧ (eMidEven r u).val < 8 * r := by dsimp [eMidEven]; omega
      have hvM : 4 * r ≤ (eMidOdd r v).val ∧ (eMidOdd r v).val < 8 * r := by dsimp [eMidOdd]; omega
      simp only [PM, QM, embedMid, RM, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.of_apply, huM.1, huM.2, hvM.1, hvM.2, and_self, ↓reduceIte, ↓reduceDIte,
        show ¬ (eMidEven r u).val % 2 = 1 by dsimp [eMidEven]; omega,
        show ¬ (eMidOdd r v).val % 2 = 0 by dsimp [eMidOdd]; omega,
        and_false, false_and, one_mul, mul_one, sub_zero, P₁₂]
  have hcoord_o (u : Fin (2 * r)) :
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (PM - QM) x) (eMidOdd r u) = yo u := by
    change ∑ k : Fin (12 * r), (PM - QM) (eMidOdd r u) k * x k =
      (∑ v : Fin (2 * r), P₂₁ u v * x (eMidEven r v)) +
      (∑ v : Fin (2 * r), (P₂₂ - Q₂) u v * x (eMidOdd r v))
    have hsupp : ∑ k : Fin (12 * r), (PM - QM) (eMidOdd r u) k * x k =
        ∑ k ∈ Finset.univ.image (eMidPair r), (PM - QM) (eMidOdd r u) k * x k := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
      have hnotM : ¬ (4 * r ≤ k ∧ k < 8 * r) := fun hM ↦ hnot (mem_image_eMidPair_of_mid hM.1 hM.2)
      have hPM0 : PM (eMidOdd r u) ⟨k, hk⟩ = 0 := by
        simp only [PM, RM, Matrix.mul_diagonal, hnotM, ↓reduceIte, mul_zero]
      have hQM0 : QM (eMidOdd r u) ⟨k, hk⟩ = 0 := embedMid_eq_zero_of_not_mid_right hnotM
      simp only [Matrix.sub_apply, hPM0, hQM0, sub_self, zero_mul]
    rw [hsupp, Finset.sum_image (fun a _ b _ h ↦ eMidPair_inj r h), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, eMidPair, ↓reduceIte, one_ne_zero, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun v _ ↦ ?_
    · have huM : 4 * r ≤ (eMidOdd r u).val ∧ (eMidOdd r u).val < 8 * r := by dsimp [eMidOdd]; omega
      have hvM : 4 * r ≤ (eMidEven r v).val ∧ (eMidEven r v).val < 8 * r := by dsimp [eMidEven]; omega
      simp only [PM, QM, embedMid, RM, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.of_apply, huM.1, huM.2, hvM.1, hvM.2, and_self, ↓reduceIte, ↓reduceDIte,
        show ¬ (eMidOdd r u).val % 2 = 0 by dsimp [eMidOdd]; omega,
        show ¬ (eMidEven r v).val % 2 = 1 by dsimp [eMidEven]; omega,
        and_false, false_and, one_mul, mul_one, sub_zero, P₂₁]
    · have huM : 4 * r ≤ (eMidOdd r u).val ∧ (eMidOdd r u).val < 8 * r := by dsimp [eMidOdd]; omega
      have hvM : 4 * r ≤ (eMidOdd r v).val ∧ (eMidOdd r v).val < 8 * r := by dsimp [eMidOdd]; omega
      have hu1 : (eMidOdd r u).val % 2 = 1 := by dsimp [eMidOdd]; omega
      have hv1 : (eMidOdd r v).val % 2 = 1 := by dsimp [eMidOdd]; omega
      have hudiv : ((eMidOdd r u).val - 4 * r) / 2 = u.val := by dsimp [eMidOdd]; omega
      have hvdiv : ((eMidOdd r v).val - 4 * r) / 2 = v.val := by dsimp [eMidOdd]; omega
      simp only [PM, QM, embedMid, RM, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.of_apply, huM.1, huM.2, hvM.1, hvM.2, and_self, ↓reduceIte, ↓reduceDIte,
        hu1, hv1, one_ne_zero, hudiv, hvdiv, Fin.eta, one_mul, mul_one, P₂₂]
  have hnorm_sq_out : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (PM - QM) x‖ ^ 2 = ‖ye‖ ^ 2 + ‖yo‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsupp : ∑ i : Fin (12 * r), ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (PM - QM) x) i‖ ^ 2 =
        ∑ i ∈ Finset.univ.image (eMidPair r), ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (PM - QM) x) i‖ ^ 2 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun ⟨i, hi⟩ _ hnot ↦ ?_
      have hnotM : ¬ (4 * r ≤ i ∧ i < 8 * r) := fun hM ↦ hnot (mem_image_eMidPair_of_mid hM.1 hM.2)
      have h0 : (Matrix.toEuclideanCLM (𝕜 := ℂ) (PM - QM) x) ⟨i, hi⟩ = 0 := by
        change ∑ k : Fin (12 * r), (PM - QM) ⟨i, hi⟩ k * x k = 0
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hPM0 : PM ⟨i, hi⟩ k = 0 := by
          simp only [PM, RM, Matrix.mul_diagonal, Matrix.diagonal_mul, hnotM, ↓reduceIte, zero_mul]
        have hQM0 : QM ⟨i, hi⟩ k = 0 := embedMid_eq_zero_of_not_mid_left hnotM
        simp only [Matrix.sub_apply, hPM0, hQM0, sub_self, zero_mul]
      rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [hsupp, Finset.sum_image (fun a _ b _ h ↦ eMidPair_inj r h), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, eMidPair, ↓reduceIte, one_ne_zero, Finset.sum_add_distrib,
      hcoord_e, hcoord_o]
  have hye_bound : ‖ye‖ ≤ (c₁ + c₂) * ‖x‖ := by
    calc ‖ye‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P₁₁ - Q₁) xe‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P₁₂ xo‖ := norm_add_le _ _
      _ ≤ ‖P₁₁ - Q₁‖ * ‖xe‖ + ‖P₁₂‖ * ‖xo‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ c₁ * ‖x‖ + c₂ * ‖x‖ :=
          add_le_add (mul_le_mul h11 hxe_le (norm_nonneg _) hc₁)
            (mul_le_mul h12 hxo_le (norm_nonneg _) hc₂)
      _ = (c₁ + c₂) * ‖x‖ := by ring
  have hyo_bound : ‖yo‖ ≤ (c₁ + c₂) * ‖x‖ := by
    calc ‖yo‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P₂₁ xe‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P₂₂ - Q₂) xo‖ := norm_add_le _ _
      _ ≤ ‖P₂₁‖ * ‖xe‖ + ‖P₂₂ - Q₂‖ * ‖xo‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ c₂ * ‖x‖ + c₁ * ‖x‖ :=
          add_le_add (mul_le_mul h21 hxe_le (norm_nonneg _) hc₂)
            (mul_le_mul h22 hxo_le (norm_nonneg _) hc₁)
      _ = (c₁ + c₂) * ‖x‖ := by ring
  have hsq_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (PM - QM) x‖ ^ 2 ≤
      (2 * (c₁ + c₂) * ‖x‖) ^ 2 := by
    rw [hnorm_sq_out]
    have h1 : ‖ye‖ ^ 2 ≤ ((c₁ + c₂) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hye_bound 2
    have h2 : ‖yo‖ ^ 2 ≤ ((c₁ + c₂) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyo_bound 2
    nlinarith [sq_nonneg ((c₁ + c₂) * ‖x‖)]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (PM - QM) x),
    mul_nonneg (show (0 : ℝ) ≤ 2 * (c₁ + c₂) by linarith) (norm_nonneg x)]

/-- Universal lower bound: for every `r ≥ 1`, `10⁻⁵ ≤ orbitDist (matA r) (matB r)`. -/
private lemma le_orbitDist_matA_matB (r : ℕ) (hr : 0 < r) :
    (1 : ℝ) / 100000 ≤ orbitDist (matA r) (matB r) := by
  have : Nonempty (Fin (12 * r)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  refine le_ciInf fun U ↦ ?_
  by_contra hlt
  push Not at hlt
  set ε : ℝ := 1 / 100000
  set A : Mat (Fin (12 * r)) := matA r
  set B : Mat (Fin (12 * r)) := matB r
  set B' : Mat (Fin (12 * r)) := star (U : Mat (Fin (12 * r))) * B * (U : Mat (Fin (12 * r)))
  have hAB' : ‖A - B'‖ ≤ ε := hlt.le
  have hB'_norm : ‖B'‖ ≤ 11 := by
    have : ‖B'‖ = ‖B‖ := norm_unitary_conj U B
    rw [this]; exact norm_matB_le r hr
  have hCB'_norm : ‖polyC B'‖ ≤ 1 := by
    have : ‖polyC B'‖ = ‖polyC B‖ := by
      simp only [B', polyC_conj, norm_unitary_conj]
    rw [this]; exact norm_polyC_matB_le r hr
  obtain ⟨hN_diff, hS_diff⟩ := poly_lip (norm_matA_le r hr) hB'_norm
    (norm_polyC_matA_le r hr) hCB'_norm hAB'
  -- Exact orthogonal projection `Q_B` of `B` onto `{0, ..., 6r - 2}` (ODD rank `6r - 1`)
  let QB : Mat (Fin (12 * r)) := Matrix.diagonal fun i ↦ if i.val < 6 * r - 1 then (1 : ℂ) else 0
  have hQB_herm : QB.IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [QB, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
      split_ifs <;> simp
    · simp [QB, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hQB_idem : QB * QB = QB := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
  have hQB_star : star QB = QB := by rw [Matrix.star_eq_conjTranspose, hQB_herm.eq]
  have hQB_comm_B : QB * B = B * QB := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [QB, Matrix.diagonal_mul, Matrix.mul_diagonal, B, matB, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; ring
    · simp only [hij, ↓reduceIte]
      by_cases hstep : i % 2 = 1 ∧ i + 1 < 12 * r ∧ j = i + 1
      · rcases hstep with ⟨h1, h2, rfl⟩
        simp only [h1, h2, and_self, ↓reduceIte]
        have hiff : i < 6 * r - 1 ↔ i + 1 < 6 * r - 1 := by omega
        by_cases hlt : i < 6 * r - 1
        · simp only [hlt, hiff.mp hlt, ↓reduceIte, one_mul, mul_one]
        · simp only [hlt, show ¬ i + 1 < 6 * r - 1 from fun h ↦ hlt (hiff.mpr h), ↓reduceIte,
            zero_mul, mul_zero]
      · simp only [hstep, ↓reduceIte, mul_zero, zero_mul]
  have hQB_comm_Bstar : QB * star B = star B * QB := by
    calc QB * star B = star (B * star QB) := by rw [star_mul, star_star]
      _ = star (B * QB) := by rw [hQB_star]
      _ = star (QB * B) := by rw [hQB_comm_B]
      _ = star B * star QB := star_mul _ _
      _ = star B * QB := by rw [hQB_star]
  have hQB_comm_CB : QB * polyC B = polyC B * QB := by
    simp only [polyC, mul_sub, sub_mul]
    have h1 : QB * (star B * B) = star B * B * QB := by
      rw [← mul_assoc, hQB_comm_Bstar, mul_assoc, hQB_comm_B, mul_assoc]
    have h2 : QB * (B * star B) = B * star B * QB := by
      rw [← mul_assoc, hQB_comm_B, mul_assoc, hQB_comm_Bstar, mul_assoc]
    rw [h1, h2]
  have hQB_comm_NB : QB * polyN B = polyN B * QB := by
    simp only [polyN, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]
    congr 1
    have h1 : QB * (B * polyC B) = B * polyC B * QB := by
      rw [← mul_assoc, hQB_comm_B, mul_assoc, hQB_comm_CB, mul_assoc]
    have h2 : QB * (polyC B * B) = polyC B * B * QB := by
      rw [← mul_assoc, hQB_comm_CB, mul_assoc, hQB_comm_B, mul_assoc]
    rw [h1, h2]
  have hQB_comm_SB : QB * polyS B = polyS B * QB := by
    have hQB_comm_NBstar : QB * star (polyN B) = star (polyN B) * QB := by
      calc QB * star (polyN B) = star (polyN B * star QB) := by rw [star_mul, star_star]
        _ = star (polyN B * QB) := by rw [hQB_star]
        _ = star (QB * polyN B) := by rw [hQB_comm_NB]
        _ = star (polyN B) * star QB := star_mul _ _
        _ = star (polyN B) * QB := by rw [hQB_star]
    simp only [polyS, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_sub, sub_mul,
      star_sub, hQB_comm_B, hQB_comm_Bstar, hQB_comm_NB, hQB_comm_NBstar]
  -- Conjugate `Q_B` by `U`: `P' = star U * Q_B * U`
  set P' : Mat (Fin (12 * r)) := star (U : Mat (Fin (12 * r))) * QB * (U : Mat (Fin (12 * r)))
  have hP'_herm : P'.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    simp only [P', star_mul, star_star, mul_assoc, hQB_star]
  have hP'_idem : P' * P' = P' := by
    calc P' * P'
        = star (U : Mat (Fin (12 * r))) * QB *
            ((U : Mat (Fin (12 * r))) * star (U : Mat (Fin (12 * r)))) * QB *
            (U : Mat (Fin (12 * r))) := by
          simp only [P', mul_assoc]
      _ = star (U : Mat (Fin (12 * r))) * (QB * QB) * (U : Mat (Fin (12 * r))) := by
          rw [U.property.2, mul_one]; simp only [mul_assoc]
      _ = P' := by rw [hQB_idem]
  have hP'_norm : ‖P'‖ ≤ 1 := by
    have : ‖P'‖ = ‖QB‖ := norm_unitary_conj U QB
    rw [this, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    split_ifs <;> simp
  have hP'_comm_NB' : P' * polyN B' = polyN B' * P' := by
    rw [show B' = star (U : Mat (Fin (12 * r))) * B * (U : Mat (Fin (12 * r))) from rfl, polyN_conj]
    calc P' * (star (U : Mat (Fin (12 * r))) * polyN B * (U : Mat (Fin (12 * r))))
        = star (U : Mat (Fin (12 * r))) * QB *
            ((U : Mat (Fin (12 * r))) * star (U : Mat (Fin (12 * r)))) * polyN B *
            (U : Mat (Fin (12 * r))) := by
          simp only [P', mul_assoc]
      _ = star (U : Mat (Fin (12 * r))) * (QB * polyN B) * (U : Mat (Fin (12 * r))) := by
          rw [U.property.2, mul_one]; simp only [mul_assoc]
      _ = star (U : Mat (Fin (12 * r))) * (polyN B * QB) * (U : Mat (Fin (12 * r))) := by
          rw [hQB_comm_NB]
      _ = star (U : Mat (Fin (12 * r))) * polyN B *
            ((U : Mat (Fin (12 * r))) * star (U : Mat (Fin (12 * r)))) * QB *
            (U : Mat (Fin (12 * r))) := by
          rw [U.property.2, mul_one]; simp only [mul_assoc]
      _ = (star (U : Mat (Fin (12 * r))) * polyN B * (U : Mat (Fin (12 * r)))) * P' := by
          simp only [P', mul_assoc]
  have hP'_comm_SB' : P' * polyS B' = polyS B' * P' := by
    rw [show B' = star (U : Mat (Fin (12 * r))) * B * (U : Mat (Fin (12 * r))) from rfl, polyS_conj]
    calc P' * (star (U : Mat (Fin (12 * r))) * polyS B * (U : Mat (Fin (12 * r))))
        = star (U : Mat (Fin (12 * r))) * QB *
            ((U : Mat (Fin (12 * r))) * star (U : Mat (Fin (12 * r)))) * polyS B *
            (U : Mat (Fin (12 * r))) := by
          simp only [P', mul_assoc]
      _ = star (U : Mat (Fin (12 * r))) * (QB * polyS B) * (U : Mat (Fin (12 * r))) := by
          rw [U.property.2, mul_one]; simp only [mul_assoc]
      _ = star (U : Mat (Fin (12 * r))) * (polyS B * QB) * (U : Mat (Fin (12 * r))) := by
          rw [hQB_comm_SB]
      _ = star (U : Mat (Fin (12 * r))) * polyS B *
            ((U : Mat (Fin (12 * r))) * star (U : Mat (Fin (12 * r)))) * QB *
            (U : Mat (Fin (12 * r))) := by
          rw [U.property.2, mul_one]; simp only [mul_assoc]
      _ = (star (U : Mat (Fin (12 * r))) * polyS B * (U : Mat (Fin (12 * r)))) * P' := by
          simp only [P', mul_assoc]
  -- Bound `polyS B' ≤ 5` on `ran P'` and `polyS B' ≥ 5` on `ran (1 - P')`
  have hU_iso (x : EuclideanSpace ℂ (Fin (12 * r))) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Mat (Fin (12 * r))) x‖ = ‖x‖ := by
    set v := Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Mat (Fin (12 * r))) x
    have hsq : ‖v‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : inner ℂ v v = inner ℂ x x := by
        calc inner ℂ v v = inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Mat (Fin (12 * r))) x)
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Mat (Fin (12 * r))) x) := rfl
          _ = inner ℂ x ((Matrix.toEuclideanCLM (𝕜 := ℂ) (star (U : Mat (Fin (12 * r)))) *
                Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Mat (Fin (12 * r)))) x) := by
              rw [mul_apply_eq_comp, map_star,
                ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          _ = inner ℂ x x := by rw [← map_mul, U.property.1, map_one]; rfl
      have h2 : (inner ℂ v v).re = ‖v‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v
      have h3 : (inner ℂ x x).re = ‖x‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x
      rw [← h2, ← h3, h1]
    nlinarith [norm_nonneg v, norm_nonneg x]
  have hSB'_inner (x : EuclideanSpace ℂ (Fin (12 * r))) :
      inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS B') x) =
        inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Mat (Fin (12 * r))) x)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS B)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Mat (Fin (12 * r))) x)) := by
    rw [show B' = star (U : Mat (Fin (12 * r))) * B * (U : Mat (Fin (12 * r))) from rfl, polyS_conj]
    simp only [map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hSB'_le5 : ∀ x : EuclideanSpace ℂ (Fin (12 * r)), P' *ᵥ x.ofLp = x.ofLp →
      (inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS B') x)).re ≤ 5 * ‖x‖ ^ 2 := by
    intro x hx
    set v : EuclideanSpace ℂ (Fin (12 * r)) := Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Mat (Fin (12 * r))) x
    have hv_QB : QB *ᵥ v.ofLp = v.ofLp := by
      change QB *ᵥ ((U : Mat (Fin (12 * r))) *ᵥ x.ofLp) = (U : Mat (Fin (12 * r))) *ᵥ x.ofLp
      calc QB *ᵥ ((U : Mat (Fin (12 * r))) *ᵥ x.ofLp)
          = ((U : Mat (Fin (12 * r))) * star (U : Mat (Fin (12 * r))) * QB *
              (U : Mat (Fin (12 * r)))) *ᵥ x.ofLp := by
            rw [U.property.2, one_mul, Matrix.mulVec_mulVec]
        _ = (U : Mat (Fin (12 * r))) *ᵥ (P' *ᵥ x.ofLp) := by
            simp only [P', Matrix.mulVec_mulVec, mul_assoc]
        _ = (U : Mat (Fin (12 * r))) *ᵥ x.ofLp := by rw [hx]
    have hv_zero : ∀ i : Fin (12 * r), ¬ i.val < 6 * r - 1 → v i = 0 := by
      intro i hi
      have h1 := congrFun hv_QB i
      simpa [QB, Matrix.mulVec_diagonal, hi] using h1.symm
    rw [hSB'_inner x, ← hU_iso x]
    exact polyS_matB_le5 r hr v hv_zero
  have hSB'_ge5 : ∀ x : EuclideanSpace ℂ (Fin (12 * r)), (1 - P') *ᵥ x.ofLp = x.ofLp →
      5 * ‖x‖ ^ 2 ≤ (inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS B') x)).re := by
    intro x hx
    set v : EuclideanSpace ℂ (Fin (12 * r)) := Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Mat (Fin (12 * r))) x
    have hv_1QB : (1 - QB) *ᵥ v.ofLp = v.ofLp := by
      change (1 - QB) *ᵥ ((U : Mat (Fin (12 * r))) *ᵥ x.ofLp) = (U : Mat (Fin (12 * r))) *ᵥ x.ofLp
      have hconj : (1 - QB) * (U : Mat (Fin (12 * r))) = (U : Mat (Fin (12 * r))) * (1 - P') := by
        rw [sub_mul, mul_sub, one_mul, mul_one]
        congr 1
        calc QB * (U : Mat (Fin (12 * r)))
            = ((U : Mat (Fin (12 * r))) * star (U : Mat (Fin (12 * r)))) * QB *
                (U : Mat (Fin (12 * r))) := by rw [U.property.2, one_mul]
          _ = (U : Mat (Fin (12 * r))) * P' := by simp only [P', mul_assoc]
      rw [Matrix.mulVec_mulVec, hconj, ← Matrix.mulVec_mulVec, hx]
    have hv_zero : ∀ i : Fin (12 * r), i.val < 6 * r - 1 → v i = 0 := by
      intro i hi
      have h1 := congrFun hv_1QB i
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, QB, Matrix.mulVec_diagonal,
        Pi.sub_apply, hi, ↓reduceIte, one_mul, sub_self] at h1
      exact h1.symm
    rw [hSB'_inner x, ← hU_iso x]
    exact polyS_matB_ge5 r hr v hv_zero
  -- Three coordinate projections `R_L, R_M, R_R` for `A`
  let RL : Mat (Fin (12 * r)) := Matrix.diagonal fun i ↦ if i.val < 4 * r then (1 : ℂ) else 0
  let RM : Mat (Fin (12 * r)) :=
    Matrix.diagonal fun i ↦ if 4 * r ≤ i.val ∧ i.val < 8 * r then (1 : ℂ) else 0
  let RR : Mat (Fin (12 * r)) := Matrix.diagonal fun i ↦ if 8 * r ≤ i.val then (1 : ℂ) else 0
  have hRL_herm : RL.IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [RL, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
      split_ifs <;> simp
    · simp [RL, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hRM_herm : RM.IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [RM, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
      split_ifs <;> simp
    · simp [RM, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hRR_herm : RR.IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [RR, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
      split_ifs <;> simp
    · simp [RR, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hRL_idem : RL * RL = RL := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
  have hRM_idem : RM * RM = RM := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
  have hRR_idem : RR * RR = RR := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
  have hR_sum : RL + RM + RR = 1 := by
    ext i j
    simp only [RL, RM, RR, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases h1 : i.val < 4 * r
      · simp [h1, show ¬ (4 * r ≤ i.val ∧ i.val < 8 * r) by omega, show ¬ 8 * r ≤ i.val by omega]
      · by_cases h2 : i.val < 8 * r
        · simp [h1, show 4 * r ≤ i.val ∧ i.val < 8 * r by omega, show ¬ 8 * r ≤ i.val by omega]
        · simp [h1, show ¬ (4 * r ≤ i.val ∧ i.val < 8 * r) by omega, show 8 * r ≤ i.val by omega]
    · simp [hij]
  have hRL_norm : ‖RL‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by split_ifs <;> simp
  have hRM_norm : ‖RM‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by split_ifs <;> simp
  have hRR_norm : ‖RR‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by split_ifs <;> simp
  have hRL_RM : RL * RM = 0 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> first | omega | simp
    · simp [hij]
  have hRL_RR : RL * RR = 0 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> first | omega | simp
    · simp [hij]
  have hRM_RL : RM * RL = 0 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> first | omega | simp
    · simp [hij]
  have hRM_RR : RM * RR = 0 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> first | omega | simp
    · simp [hij]
  have hRR_RL : RR * RL = 0 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> first | omega | simp
    · simp [hij]
  have hRR_RM : RR * RM = 0 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> first | omega | simp
    · simp [hij]
  -- `RL, RM, RR` commute with `polyS A` and `polyN A`
  have hRL_comm_SA : RL * polyS A = polyS A * RL := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [RL, Matrix.diagonal_mul, Matrix.mul_diagonal, A, polyS_matA, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; ring
    · simp only [hij, ↓reduceIte]
      by_cases h1 : i % 2 = 0 ∧ j = i + 1
      · rcases h1 with ⟨h1a, rfl⟩
        simp only [h1a, and_self, ↓reduceIte]
        have hiff : i < 4 * r ↔ i + 1 < 4 * r := by omega
        by_cases hlt : i < 4 * r
        · simp only [hlt, hiff.mp hlt, ↓reduceIte, one_mul, mul_one]
        · simp only [hlt, show ¬ i + 1 < 4 * r from fun h ↦ hlt (hiff.mpr h), ↓reduceIte,
            zero_mul, mul_zero]
      · by_cases h2 : j % 2 = 0 ∧ i = j + 1
        · rcases h2 with ⟨h2a, rfl⟩
          simp only [h1, h2a, and_self, ↓reduceIte]
          have hiff : j + 1 < 4 * r ↔ j < 4 * r := by omega
          by_cases hlt : j + 1 < 4 * r
          · simp only [hlt, hiff.mp hlt, ↓reduceIte, one_mul, mul_one]
          · simp only [hlt, show ¬ j < 4 * r from fun h ↦ hlt (hiff.mpr h), ↓reduceIte,
              zero_mul, mul_zero]
        · simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
  have hRR_comm_SA : RR * polyS A = polyS A * RR := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [RR, Matrix.diagonal_mul, Matrix.mul_diagonal, A, polyS_matA, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; ring
    · simp only [hij, ↓reduceIte]
      by_cases h1 : i % 2 = 0 ∧ j = i + 1
      · rcases h1 with ⟨h1a, rfl⟩
        simp only [h1a, and_self, ↓reduceIte]
        have hiff : 8 * r ≤ i ↔ 8 * r ≤ i + 1 := by omega
        by_cases hge : 8 * r ≤ i
        · simp only [hge, hiff.mp hge, ↓reduceIte, one_mul, mul_one]
        · simp only [hge, show ¬ 8 * r ≤ i + 1 from fun h ↦ hge (hiff.mpr h), ↓reduceIte,
            zero_mul, mul_zero]
      · by_cases h2 : j % 2 = 0 ∧ i = j + 1
        · rcases h2 with ⟨h2a, rfl⟩
          simp only [h1, h2a, and_self, ↓reduceIte]
          have hiff : 8 * r ≤ j + 1 ↔ 8 * r ≤ j := by omega
          by_cases hge : 8 * r ≤ j + 1
          · simp only [hge, hiff.mp hge, ↓reduceIte, one_mul, mul_one]
          · simp only [hge, show ¬ 8 * r ≤ j from fun h ↦ hge (hiff.mpr h), ↓reduceIte,
              zero_mul, mul_zero]
        · simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
  have hRM_comm_NA : RM * polyN A = polyN A * RM := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [RM, Matrix.diagonal_mul, Matrix.mul_diagonal, A, polyN_matA, Matrix.of_apply]
    by_cases h1 : i % 2 = 0 ∧ j = i + 1
    · rcases h1 with ⟨h1a, rfl⟩
      simp only [h1a, and_self, ↓reduceIte]
      have hiff : (4 * r ≤ i ∧ i < 8 * r) ↔ (4 * r ≤ i + 1 ∧ i + 1 < 8 * r) := by omega
      by_cases hm : 4 * r ≤ i ∧ i < 8 * r
      · simp only [hm, hiff.mp hm, and_self, ↓reduceIte, one_mul, mul_one]
      · simp only [hm, show ¬ (4 * r ≤ i + 1 ∧ i + 1 < 8 * r) from fun h ↦ hm (hiff.mpr h),
          ↓reduceIte, zero_mul, mul_zero]
    · simp only [h1, ↓reduceIte, mul_zero, zero_mul]
  -- Bounds: `polyS A ≤ 4` on `ran RL` and `polyS A ≥ 6` on `ran RR`
  have hSA_RL : ∀ y : EuclideanSpace ℂ (Fin (12 * r)), RL *ᵥ y.ofLp = y.ofLp →
      (inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS A) y)).re ≤ 4 * ‖y‖ ^ 2 := by
    intro y hy
    refine polyS_matA_le4 r hr y fun i hi ↦ ?_
    have := congrFun hy i; simpa [RL, Matrix.mulVec_diagonal, hi] using this.symm
  have hSA_RR : ∀ y : EuclideanSpace ℂ (Fin (12 * r)), RR *ᵥ y.ofLp = y.ofLp →
      6 * ‖y‖ ^ 2 ≤ (inner ℂ y (Matrix.toEuclideanCLM (𝕜 := ℂ) (polyS A) y)).re := by
    intro y hy
    refine polyS_matA_ge6 r hr y fun i hi ↦ ?_
    have := congrFun hy i; simpa [RR, Matrix.mulVec_diagonal, hi] using this.symm
  -- Apply Sylvester bound TWICE: `‖RL * (1 - P')‖ ≤ 486 ε` and `‖RR * P'‖ ≤ 486 ε`!
  have h1P'_herm : (1 - P').IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, star_sub, star_one,
      Matrix.star_eq_conjTranspose, hP'_herm.eq]
  have h1P'_idem : (1 - P') * (1 - P') = 1 - P' := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hP'_idem]; abel
  have h1P'_norm : ‖1 - P'‖ ≤ 1 := by
    have heq : 1 - P' = star (U : Mat (Fin (12 * r))) * (1 - QB) * (U : Mat (Fin (12 * r))) := by
      rw [mul_sub, sub_mul, mul_one, U.property.1]
    rw [heq, norm_unitary_conj]
    have hdiag : 1 - QB = Matrix.diagonal fun i : Fin (12 * r) ↦
        if i.val < 6 * r - 1 then (0 : ℂ) else 1 := by
      ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, QB, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; split_ifs <;> simp
      · simp [hij]
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by split_ifs <;> simp
  have hRL_1P' : ‖RL * (1 - P')‖ ≤ 486 * ε := by
    have hT : RL * (1 - P') = RL * (RL * (1 - P')) * (1 - P') := by
      calc RL * (1 - P') = (RL * RL) * ((1 - P') * (1 - P')) := by rw [hRL_idem, h1P'_idem]
        _ = RL * (RL * (1 - P')) * (1 - P') := by simp only [mul_assoc]
    have hsylv := sylvester_bound (polyS_isHermitian A) (polyS_isHermitian B')
      hRL_herm hRL_idem h1P'_herm h1P'_idem hT (show (4 : ℝ) < 5 by norm_num) hSA_RL hSB'_ge5
    have hcomm_eq : RL * (1 - P') * polyS B' - polyS A * (RL * (1 - P')) =
        RL * (polyS B' - polyS A) * (1 - P') := by
      have h1P'_comm : (1 - P') * polyS B' = polyS B' * (1 - P') := by
        rw [sub_mul, mul_sub, one_mul, mul_one, hP'_comm_SB']
      calc RL * (1 - P') * polyS B' - polyS A * (RL * (1 - P'))
          = RL * ((1 - P') * polyS B') - (polyS A * RL) * (1 - P') := by simp only [mul_assoc]
        _ = RL * (polyS B' * (1 - P')) - (RL * polyS A) * (1 - P') := by
            rw [h1P'_comm, hRL_comm_SA]
        _ = (RL * polyS B' - RL * polyS A) * (1 - P') := by
            rw [sub_mul, mul_assoc RL (polyS B') (1 - P')]
        _ = RL * (polyS B' - polyS A) * (1 - P') := by rw [← mul_sub]
    have hnorm_comm : ‖RL * (1 - P') * polyS B' - polyS A * (RL * (1 - P'))‖ ≤ 486 * ε := by
      rw [hcomm_eq]
      calc ‖RL * (polyS B' - polyS A) * (1 - P')‖
          ≤ ‖RL * (polyS B' - polyS A)‖ * ‖1 - P'‖ := norm_mul_le _ _
        _ ≤ (‖RL‖ * ‖polyS B' - polyS A‖) * ‖1 - P'‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * (486 * ε)) * 1 := by
            have hba : ‖polyS B' - polyS A‖ ≤ 486 * ε := by rw [norm_sub_rev]; exact hS_diff
            exact mul_le_mul (mul_le_mul hRL_norm hba (norm_nonneg _) zero_le_one) h1P'_norm
              (norm_nonneg _) (by positivity)
        _ = 486 * ε := by ring
    linarith
  have hRR_P' : ‖RR * P'‖ ≤ 486 * ε := by
    have hT : P' * RR = P' * (P' * RR) * RR := by
      calc P' * RR = (P' * P') * (RR * RR) := by rw [hP'_idem, hRR_idem]
        _ = P' * (P' * RR) * RR := by simp only [mul_assoc]
    have hsylv := sylvester_bound (polyS_isHermitian B') (polyS_isHermitian A)
      hP'_herm hP'_idem hRR_herm hRR_idem hT (show (5 : ℝ) < 6 by norm_num) hSB'_le5 hSA_RR
    have hcomm_eq : P' * RR * polyS A - polyS B' * (P' * RR) =
        P' * (polyS A - polyS B') * RR := by
      calc P' * RR * polyS A - polyS B' * (P' * RR)
          = P' * (RR * polyS A) - (polyS B' * P') * RR := by simp only [mul_assoc]
        _ = P' * (polyS A * RR) - (P' * polyS B') * RR := by rw [hRR_comm_SA, hP'_comm_SB']
        _ = P' * (polyS A - polyS B') * RR := by rw [mul_sub, sub_mul]; simp only [mul_assoc]
    have hnorm_comm : ‖P' * RR * polyS A - polyS B' * (P' * RR)‖ ≤ 486 * ε := by
      rw [hcomm_eq]
      calc ‖P' * (polyS A - polyS B') * RR‖
          ≤ ‖P' * (polyS A - polyS B')‖ * ‖RR‖ := norm_mul_le _ _
        _ ≤ (‖P'‖ * ‖polyS A - polyS B'‖) * ‖RR‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * (486 * ε)) * 1 :=
            mul_le_mul (mul_le_mul hP'_norm hS_diff (norm_nonneg _) zero_le_one) hRR_norm
              (norm_nonneg _) (by positivity)
        _ = 486 * ε := by ring
    have hstar_eq : ‖RR * P'‖ = ‖P' * RR‖ := by
      have : star (P' * RR) = RR * P' := by
        rw [star_mul, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
          hP'_herm.eq, hRR_herm.eq]
      rw [← this, norm_star]
    linarith
  -- Extract the `2r × 2r` even/odd blocks of `P'` on the plateau `M` (`4r ≤ i < 8r`)
  let eM := eMidEven r
  let oM := eMidOdd r
  have heM_inj : Function.Injective eM := eMidEven_inj r
  have hoM_inj : Function.Injective oM := eMidOdd_inj r
  let P₁₁ : Mat (Fin (2 * r)) := Matrix.of fun u v ↦ P' (eM u) (eM v)
  let P₁₂ : Mat (Fin (2 * r)) := Matrix.of fun u v ↦ P' (eM u) (oM v)
  let P₂₁ : Mat (Fin (2 * r)) := Matrix.of fun u v ↦ P' (oM u) (eM v)
  let P₂₂ : Mat (Fin (2 * r)) := Matrix.of fun u v ↦ P' (oM u) (oM v)
  have hP₁₁_herm : P₁₁.IsHermitian := by
    ext u v; have := congrFun (congrFun hP'_herm (eM u)) (eM v)
    simpa [P₁₁, Matrix.conjTranspose_apply] using this
  have hP₂₂_herm : P₂₂.IsHermitian := by
    ext u v; have := congrFun (congrFun hP'_herm (oM u)) (oM v)
    simpa [P₂₂, Matrix.conjTranspose_apply] using this
  have hP₁₂_star : P₁₂ = star P₂₁ := by
    ext u v; have := congrFun (congrFun hP'_herm (eM u)) (oM v)
    simpa [P₁₂, P₂₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using this.symm
  -- Near-commutation `‖RM * (P' * polyN A - polyN A * P') * RM‖ ≤ 970 ε`
  set CommM : Mat (Fin (12 * r)) := RM * (P' * polyN A - polyN A * P') * RM
  have hCommM_norm : ‖CommM‖ ≤ 970 * ε := by
    have hcomm_A : ‖P' * polyN A - polyN A * P'‖ ≤ 970 * ε := by
      have heq : P' * polyN A - polyN A * P' =
          P' * (polyN A - polyN B') - (polyN A - polyN B') * P' := by
        rw [mul_sub, sub_mul, hP'_comm_NB']; abel
      rw [heq]
      calc ‖P' * (polyN A - polyN B') - (polyN A - polyN B') * P'‖
          ≤ ‖P' * (polyN A - polyN B')‖ + ‖(polyN A - polyN B') * P'‖ := norm_sub_le _ _
        _ ≤ ‖P'‖ * ‖polyN A - polyN B'‖ + ‖polyN A - polyN B'‖ * ‖P'‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ 1 * (485 * ε) + (485 * ε) * 1 :=
            add_le_add (mul_le_mul hP'_norm hN_diff (norm_nonneg _) zero_le_one)
              (mul_le_mul hN_diff hP'_norm (norm_nonneg _) (by positivity))
        _ = 970 * ε := by ring
    calc ‖CommM‖ ≤ ‖RM * (P' * polyN A - polyN A * P')‖ * ‖RM‖ := norm_mul_le _ _
      _ ≤ (‖RM‖ * ‖P' * polyN A - polyN A * P'‖) * ‖RM‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * (970 * ε)) * 1 :=
          mul_le_mul (mul_le_mul hRM_norm hcomm_A (norm_nonneg _) zero_le_one) hRM_norm
            (norm_nonneg _) (by positivity)
      _ = 970 * ε := by ring
  -- On `M`, `polyN A` has entry `1` at `(eM u, oM u)` and `0` elsewhere!
  have hNA_eM (u : Fin (2 * r)) (k : Fin (12 * r)) :
      polyN A (eM u) k = if k = oM u then 1 else 0 := by
    simp only [A, polyN_matA, Matrix.of_apply, eM, oM, eMidEven, eMidOdd]
    have hev : (4 * r + 2 * u.val) % 2 = 0 := by omega
    have ht1 : 1 / 3 ≤ tA r ((4 * r + 2 * u.val) / 2) := by
      simp only [tA]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hdiv : (4 * r + 2 * u.val) / 2 = 2 * r + u.val := by omega
      rw [hdiv]; push_cast; linarith
    have ht2 : tA r ((4 * r + 2 * u.val) / 2) ≤ 2 / 3 := by
      simp only [tA]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hdiv : (4 * r + 2 * u.val) / 2 = 2 * r + u.val := by omega
      rw [hdiv]
      have hu : (u.val : ℝ) + 1 ≤ 2 * (r : ℝ) := by exact_mod_cast u.isLt
      push_cast; linarith
    by_cases hk : k = ⟨4 * r + 2 * u.val + 1, by omega⟩
    · subst hk; simp [hev, bump_eq_one ht1 ht2]
    · have hkval : k.val ≠ 4 * r + 2 * u.val + 1 := fun h ↦ hk (Fin.ext h)
      simp [hk, hkval]
  have hNA_oM_row (u : Fin (2 * r)) (k : Fin (12 * r)) : polyN A (oM u) k = 0 := by
    simp only [A, polyN_matA, Matrix.of_apply, oM, eMidOdd]
    have hnot : ¬ (4 * r + 2 * u.val + 1) % 2 = 0 := by omega
    simp [hnot]
  have hNA_oM_col (v : Fin (2 * r)) (k : Fin (12 * r)) :
      polyN A k (oM v) = if k = eM v then 1 else 0 := by
    simp only [A, polyN_matA, Matrix.of_apply, eM, oM, eMidEven, eMidOdd]
    by_cases hk : k = ⟨4 * r + 2 * v.val, by omega⟩
    · subst hk
      have hev : (4 * r + 2 * v.val) % 2 = 0 := by omega
      have ht1 : 1 / 3 ≤ tA r ((4 * r + 2 * v.val) / 2) := by
        simp only [tA]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hdiv : (4 * r + 2 * v.val) / 2 = 2 * r + v.val := by omega
        rw [hdiv]; push_cast; linarith
      have ht2 : tA r ((4 * r + 2 * v.val) / 2) ≤ 2 / 3 := by
        simp only [tA]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hdiv : (4 * r + 2 * v.val) / 2 = 2 * r + v.val := by omega
        rw [hdiv]
        have hv : (v.val : ℝ) + 1 ≤ 2 * (r : ℝ) := by exact_mod_cast v.isLt
        push_cast; linarith
      simp [hev, bump_eq_one ht1 ht2]
    · have hkval : k.val ≠ 4 * r + 2 * v.val := fun h ↦ hk (Fin.ext h)
      have hnot : ¬ (k.val % 2 = 0 ∧ 4 * r + 2 * v.val + 1 = k.val + 1) := by omega
      simp only [hk, hnot, ↓reduceIte]
  -- Extract `P₂₁` and `P₁₁ - P₂₂` as submatrices of `CommM`!
  have hP₂₁_eq : P₂₁ = Matrix.of fun u v ↦ CommM (oM u) (oM v) := by
    ext u v
    have hRMu : 4 * r ≤ (oM u).val ∧ (oM u).val < 8 * r := by dsimp [oM, eMidOdd]; omega
    have hRMv : 4 * r ≤ (oM v).val ∧ (oM v).val < 8 * r := by dsimp [oM, eMidOdd]; omega
    have hC : CommM (oM u) (oM v) = (P' * polyN A - polyN A * P') (oM u) (oM v) := by
      simp only [CommM, RM, Matrix.mul_diagonal, Matrix.diagonal_mul, hRMu, hRMv, and_self,
        ↓reduceIte, one_mul, mul_one]
    simp only [Matrix.of_apply, P₂₁, hC, Matrix.sub_apply, Matrix.mul_apply]
    have h1 : ∑ k : Fin (12 * r), P' (oM u) k * polyN A k (oM v) = P' (oM u) (eM v) := by
      rw [Finset.sum_eq_single (eM v)]
      · rw [hNA_oM_col]; simp
      · intro k _ hk; rw [hNA_oM_col]; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ k : Fin (12 * r), polyN A (oM u) k * P' k (oM v) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hNA_oM_row, zero_mul]
    rw [h1, h2, sub_zero]
  have hP₁₁_sub_P₂₂_eq : P₁₁ - P₂₂ = Matrix.of fun u v ↦ CommM (eM u) (oM v) := by
    ext u v
    have hRMu : 4 * r ≤ (eM u).val ∧ (eM u).val < 8 * r := by dsimp [eM, eMidEven]; omega
    have hRMv : 4 * r ≤ (oM v).val ∧ (oM v).val < 8 * r := by dsimp [oM, eMidOdd]; omega
    have hC : CommM (eM u) (oM v) = (P' * polyN A - polyN A * P') (eM u) (oM v) := by
      simp only [CommM, RM, Matrix.mul_diagonal, Matrix.diagonal_mul, hRMu, hRMv, and_self,
        ↓reduceIte, one_mul, mul_one]
    simp only [Matrix.sub_apply, Matrix.of_apply, P₁₁, P₂₂, hC, Matrix.mul_apply]
    have h1 : ∑ k : Fin (12 * r), P' (eM u) k * polyN A k (oM v) = P' (eM u) (eM v) := by
      rw [Finset.sum_eq_single (eM v)]
      · rw [hNA_oM_col]; simp
      · intro k _ hk; rw [hNA_oM_col]; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ k : Fin (12 * r), polyN A (eM u) k * P' k (oM v) = P' (oM u) (oM v) := by
      rw [Finset.sum_eq_single (oM u)]
      · rw [hNA_eM]; simp
      · intro k _ hk; rw [hNA_eM]; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
  have hP₂₁_norm : ‖P₂₁‖ ≤ 970 * ε := by
    rw [hP₂₁_eq]; exact (norm_submatrix_le CommM oM oM hoM_inj hoM_inj).trans hCommM_norm
  have hP₁₂_norm : ‖P₁₂‖ ≤ 970 * ε := by
    rw [hP₁₂_star, norm_star]; exact hP₂₁_norm
  have hP₁₁_P₂₂_norm : ‖P₁₁ - P₂₂‖ ≤ 970 * ε := by
    rw [hP₁₁_sub_P₂₂_eq]; exact (norm_submatrix_le CommM eM oM heM_inj hoM_inj).trans hCommM_norm
  -- Almost-idempotency of `P₁₁` and `P₂₂`
  set PM : Mat (Fin (12 * r)) := RM * P' * RM
  have hPM_sq : ‖PM - PM * PM‖ ≤ 2 * (486 * ε) ^ 2 := by
    have heq : PM - PM * PM = (RM * P' * RL) * (RL * P' * RM) + (RM * P' * RR) * (RR * P' * RM) := by
      have h1RM : 1 - RM = RL + RR := by rw [← hR_sum]; abel
      calc PM - PM * PM
          = RM * P' * RM - RM * P' * (RM * RM) * P' * RM := by simp only [PM, mul_assoc]
        _ = RM * (P' * P') * RM - RM * P' * RM * P' * RM := by rw [hP'_idem, hRM_idem]
        _ = RM * P' * (1 - RM) * P' * RM := by simp only [mul_sub, sub_mul, mul_one, mul_assoc]
        _ = RM * P' * (RL + RR) * P' * RM := by rw [h1RM]
        _ = RM * P' * (RL * RL) * P' * RM + RM * P' * (RR * RR) * P' * RM := by
            rw [hRL_idem, hRR_idem, mul_add, add_mul, add_mul]
        _ = (RM * P' * RL) * (RL * P' * RM) + (RM * P' * RR) * (RR * P' * RM) := by
            simp only [mul_assoc]
    have hRL_P'_RM : ‖RL * P' * RM‖ ≤ 486 * ε := by
      have h1 : -(RL * (1 - P')) * RM = RL * P' * RM := by
        calc -(RL * (1 - P')) * RM = -(RL * 1 - RL * P') * RM := by rw [mul_sub]
          _ = (RL * P' - RL) * RM := by rw [mul_one, neg_sub]
          _ = RL * P' * RM - RL * RM := by rw [sub_mul]
          _ = RL * P' * RM := by rw [hRL_RM, sub_zero]
      rw [← h1, neg_mul, norm_neg]
      calc ‖(RL * (1 - P')) * RM‖ ≤ ‖RL * (1 - P')‖ * ‖RM‖ := norm_mul_le _ _
        _ ≤ (486 * ε) * 1 := mul_le_mul hRL_1P' hRM_norm (norm_nonneg _) (by positivity)
        _ = 486 * ε := mul_one _
    have hRM_P'_RL : ‖RM * P' * RL‖ ≤ 486 * ε := by
      have : star (RL * P' * RM) = RM * P' * RL := by
        simp only [star_mul, mul_assoc, Matrix.star_eq_conjTranspose, hRL_herm.eq, hP'_herm.eq,
          hRM_herm.eq]
      rw [← this, norm_star]; exact hRL_P'_RM
    have hRR_P'_RM : ‖RR * P' * RM‖ ≤ 486 * ε := by
      calc ‖RR * P' * RM‖ ≤ ‖RR * P'‖ * ‖RM‖ := norm_mul_le _ _
        _ ≤ (486 * ε) * 1 := mul_le_mul hRR_P' hRM_norm (norm_nonneg _) (by positivity)
        _ = 486 * ε := mul_one _
    have hRM_P'_RR : ‖RM * P' * RR‖ ≤ 486 * ε := by
      have : star (RR * P' * RM) = RM * P' * RR := by
        simp only [star_mul, mul_assoc, Matrix.star_eq_conjTranspose, hRR_herm.eq, hP'_herm.eq,
          hRM_herm.eq]
      rw [← this, norm_star]; exact hRR_P'_RM
    rw [heq]
    calc ‖(RM * P' * RL) * (RL * P' * RM) + (RM * P' * RR) * (RR * P' * RM)‖
        ≤ ‖(RM * P' * RL) * (RL * P' * RM)‖ + ‖(RM * P' * RR) * (RR * P' * RM)‖ := norm_add_le _ _
      _ ≤ ‖RM * P' * RL‖ * ‖RL * P' * RM‖ + ‖RM * P' * RR‖ * ‖RR * P' * RM‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (486 * ε) * (486 * ε) + (486 * ε) * (486 * ε) :=
          add_le_add (mul_le_mul hRM_P'_RL hRL_P'_RM (norm_nonneg _) (by positivity))
            (mul_le_mul hRM_P'_RR hRR_P'_RM (norm_nonneg _) (by positivity))
      _ = 2 * (486 * ε) ^ 2 := by ring
  -- Submatrix entries of `PM * PM` at `(eM, eM)` and `(oM, oM)`
  have hPM_mul_sum (i j : Fin (12 * r)) :
      (PM * PM) i j =
        ∑ w : Fin (2 * r), PM i (eM w) * PM (eM w) j +
        ∑ w : Fin (2 * r), PM i (oM w) * PM (oM w) j := by
    rw [Matrix.mul_apply]
    have hsupp : ∑ k : Fin (12 * r), PM i k * PM k j =
        ∑ k ∈ Finset.univ.image (eMidPair r), PM i k * PM k j := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, hk⟩ _ hnot ↦ ?_
      have hnotM : ¬ (4 * r ≤ k ∧ k < 8 * r) := fun hM ↦ hnot (mem_image_eMidPair_of_mid hM.1 hM.2)
      have h0 : PM i ⟨k, hk⟩ = 0 := by simp [PM, RM, Matrix.mul_diagonal, hnotM]
      rw [h0, zero_mul]
    rw [hsupp, Finset.sum_image (fun a _ b _ h ↦ eMidPair_inj r h), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, eMidPair, ↓reduceIte, one_ne_zero, Finset.sum_add_distrib, eM, oM]
  have hP₁₁_sq_eq : P₁₁ - P₁₁ * P₁₁ =
      Matrix.of (fun u v ↦ (PM - PM * PM) (eM u) (eM v)) + P₁₂ * P₂₁ := by
    ext u v
    have hPMe : ∀ a b : Fin (2 * r), PM (eM a) (eM b) = P' (eM a) (eM b) := fun a b ↦ by
      have ha : 4 * r ≤ (eM a).val ∧ (eM a).val < 8 * r := by dsimp [eM, eMidEven]; omega
      have hb : 4 * r ≤ (eM b).val ∧ (eM b).val < 8 * r := by dsimp [eM, eMidEven]; omega
      simp [PM, RM, Matrix.mul_diagonal, Matrix.diagonal_mul, ha, hb]
    have hPMeo : ∀ a b : Fin (2 * r), PM (eM a) (oM b) = P' (eM a) (oM b) := fun a b ↦ by
      have ha : 4 * r ≤ (eM a).val ∧ (eM a).val < 8 * r := by dsimp [eM, eMidEven]; omega
      have hb : 4 * r ≤ (oM b).val ∧ (oM b).val < 8 * r := by dsimp [oM, eMidOdd]; omega
      simp [PM, RM, Matrix.mul_diagonal, Matrix.diagonal_mul, ha, hb]
    have hPMoe : ∀ a b : Fin (2 * r), PM (oM a) (eM b) = P' (oM a) (eM b) := fun a b ↦ by
      have ha : 4 * r ≤ (oM a).val ∧ (oM a).val < 8 * r := by dsimp [oM, eMidOdd]; omega
      have hb : 4 * r ≤ (eM b).val ∧ (eM b).val < 8 * r := by dsimp [eM, eMidEven]; omega
      simp [PM, RM, Matrix.mul_diagonal, Matrix.diagonal_mul, ha, hb]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, hPM_mul_sum,
      hPMe, hPMeo, hPMoe, Matrix.mul_apply, P₁₁, P₁₂, P₂₁]
    ring
  have hP₂₂_sq_eq : P₂₂ - P₂₂ * P₂₂ =
      Matrix.of (fun u v ↦ (PM - PM * PM) (oM u) (oM v)) + P₂₁ * P₁₂ := by
    ext u v
    have hPMo : ∀ a b : Fin (2 * r), PM (oM a) (oM b) = P' (oM a) (oM b) := fun a b ↦ by
      have ha : 4 * r ≤ (oM a).val ∧ (oM a).val < 8 * r := by dsimp [oM, eMidOdd]; omega
      have hb : 4 * r ≤ (oM b).val ∧ (oM b).val < 8 * r := by dsimp [oM, eMidOdd]; omega
      simp [PM, RM, Matrix.mul_diagonal, Matrix.diagonal_mul, ha, hb]
    have hPMeo : ∀ a b : Fin (2 * r), PM (eM a) (oM b) = P' (eM a) (oM b) := fun a b ↦ by
      have ha : 4 * r ≤ (eM a).val ∧ (eM a).val < 8 * r := by dsimp [eM, eMidEven]; omega
      have hb : 4 * r ≤ (oM b).val ∧ (oM b).val < 8 * r := by dsimp [oM, eMidOdd]; omega
      simp [PM, RM, Matrix.mul_diagonal, Matrix.diagonal_mul, ha, hb]
    have hPMoe : ∀ a b : Fin (2 * r), PM (oM a) (eM b) = P' (oM a) (eM b) := fun a b ↦ by
      have ha : 4 * r ≤ (oM a).val ∧ (oM a).val < 8 * r := by dsimp [oM, eMidOdd]; omega
      have hb : 4 * r ≤ (eM b).val ∧ (eM b).val < 8 * r := by dsimp [eM, eMidEven]; omega
      simp [PM, RM, Matrix.mul_diagonal, Matrix.diagonal_mul, ha, hb]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, hPM_mul_sum,
      hPMo, hPMeo, hPMoe, Matrix.mul_apply, P₂₂, P₁₂, P₂₁]
    ring
  have hP₁₁_sq : ‖P₁₁ - P₁₁ * P₁₁‖ ≤ 1 / 100 := by
    rw [hP₁₁_sq_eq]
    have h1 : ‖Matrix.of (fun u v ↦ (PM - PM * PM) (eM u) (eM v))‖ ≤ 2 * (486 * ε) ^ 2 :=
      (norm_submatrix_le (PM - PM * PM) eM eM heM_inj heM_inj).trans hPM_sq
    have h2 : ‖P₁₂ * P₂₁‖ ≤ (970 * ε) ^ 2 := by
      calc ‖P₁₂ * P₂₁‖ ≤ ‖P₁₂‖ * ‖P₂₁‖ := norm_mul_le _ _
        _ ≤ (970 * ε) * (970 * ε) :=
            mul_le_mul hP₁₂_norm hP₂₁_norm (norm_nonneg _) (by positivity)
        _ = (970 * ε) ^ 2 := by ring
    calc ‖Matrix.of (fun u v ↦ (PM - PM * PM) (eM u) (eM v)) + P₁₂ * P₂₁‖
        ≤ 2 * (486 * ε) ^ 2 + (970 * ε) ^ 2 := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 1 / 100 := by norm_num [ε]
  have hP₂₂_sq : ‖P₂₂ - P₂₂ * P₂₂‖ ≤ 1 / 100 := by
    rw [hP₂₂_sq_eq]
    have h1 : ‖Matrix.of (fun u v ↦ (PM - PM * PM) (oM u) (oM v))‖ ≤ 2 * (486 * ε) ^ 2 :=
      (norm_submatrix_le (PM - PM * PM) oM oM hoM_inj hoM_inj).trans hPM_sq
    have h2 : ‖P₂₁ * P₁₂‖ ≤ (970 * ε) ^ 2 := by
      calc ‖P₂₁ * P₁₂‖ ≤ ‖P₂₁‖ * ‖P₁₂‖ := norm_mul_le _ _
        _ ≤ (970 * ε) * (970 * ε) :=
            mul_le_mul hP₂₁_norm hP₁₂_norm (norm_nonneg _) (by positivity)
        _ = (970 * ε) ^ 2 := by ring
    calc ‖Matrix.of (fun u v ↦ (PM - PM * PM) (oM u) (oM v)) + P₂₁ * P₁₂‖
        ≤ 2 * (486 * ε) ^ 2 + (970 * ε) ^ 2 := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 1 / 100 := by norm_num [ε]
  -- Round `P₁₁` and `P₂₂` to exact orthogonal projections `Q₁, Q₂ : Mat (Fin (2 * r))`
  obtain ⟨Q₁, hQ₁_herm, hQ₁_idem, hQ₁_dist⟩ :=
    exists_proj_near_of_sq_sub_small hP₁₁_herm (by norm_num) (by norm_num) hP₁₁_sq
  obtain ⟨Q₂, hQ₂_herm, hQ₂_idem, hQ₂_dist⟩ :=
    exists_proj_near_of_sq_sub_small hP₂₂_herm (by norm_num) (by norm_num) hP₂₂_sq
  have hQ₁_Q₂_dist : ‖Q₁ - Q₂‖ < 1 := by
    have heq : Q₁ - Q₂ = (Q₁ - P₁₁) + (P₁₁ - P₂₂) + (P₂₂ - Q₂) := by abel
    rw [heq]
    have h1 : ‖Q₁ - P₁₁‖ ≤ 2 * (1 / 100) := by rw [norm_sub_rev]; exact hQ₁_dist
    calc ‖(Q₁ - P₁₁) + (P₁₁ - P₂₂) + (P₂₂ - Q₂)‖
        ≤ ‖(Q₁ - P₁₁) + (P₁₁ - P₂₂)‖ + ‖P₂₂ - Q₂‖ := norm_add_le _ _
      _ ≤ (‖Q₁ - P₁₁‖ + ‖P₁₁ - P₂₂‖) + ‖P₂₂ - Q₂‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (2 * (1 / 100) + 970 * ε) + 2 * (1 / 100) :=
          add_le_add (add_le_add h1 hP₁₁_P₂₂_norm) hQ₂_dist
      _ < 1 := by norm_num [ε]
  have hQ₁_Q₂_tr : Q₁.trace = Q₂.trace :=
    trace_eq_of_proj_norm_sub_lt_one hQ₁_herm hQ₁_idem hQ₂_herm hQ₂_idem hQ₁_Q₂_dist
  -- Assemble the EVEN-rank orthogonal projection `Q = RL ⊕ (Q₁ ⊕ Q₂) ⊕ 0_R`
  let QM : Mat (Fin (12 * r)) := embedMid r Q₁ Q₂
  let Q : Mat (Fin (12 * r)) := RL + QM
  have hQM_herm : QM.IsHermitian := embedMid_isHermitian r hQ₁_herm hQ₂_herm
  have hQM_idem : QM * QM = QM := embedMid_idem r hQ₁_idem hQ₂_idem
  have hRL_QM : RL * QM = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [RL, QM, embedMid, Matrix.diagonal_mul, Matrix.of_apply, Matrix.zero_apply]
    by_cases h1 : i < 4 * r
    · simp only [h1, ↓reduceIte, one_mul,
        show ¬ (4 * r ≤ i ∧ i < 8 * r ∧ 4 * r ≤ j ∧ j < 8 * r) by omega, ↓reduceDIte]
    · simp only [h1, ↓reduceIte, zero_mul]
  have hQM_RL : QM * RL = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [RL, QM, embedMid, Matrix.mul_diagonal, Matrix.of_apply, Matrix.zero_apply]
    by_cases h1 : j < 4 * r
    · simp only [h1, ↓reduceIte, mul_one,
        show ¬ (4 * r ≤ i ∧ i < 8 * r ∧ 4 * r ≤ j ∧ j < 8 * r) by omega, ↓reduceDIte]
    · simp only [h1, ↓reduceIte, mul_zero]
  have hRM_QM : RM * QM = QM := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [RM, Matrix.diagonal_mul]
    by_cases h1 : 4 * r ≤ i ∧ i < 8 * r
    · simp only [h1, and_self, ↓reduceIte, one_mul]
    · simp only [h1, ↓reduceIte, zero_mul]
      exact (embedMid_eq_zero_of_not_mid_left h1).symm
  have hQM_RM : QM * RM = QM := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [RM, Matrix.mul_diagonal]
    by_cases h1 : 4 * r ≤ j ∧ j < 8 * r
    · simp only [h1, and_self, ↓reduceIte, mul_one]
    · simp only [h1, ↓reduceIte, mul_zero]
      exact (embedMid_eq_zero_of_not_mid_right h1).symm
  have hRR_QM : RR * QM = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [RR, QM, embedMid, Matrix.diagonal_mul, Matrix.of_apply, Matrix.zero_apply]
    by_cases h1 : 8 * r ≤ i
    · simp only [h1, ↓reduceIte, one_mul,
        show ¬ (4 * r ≤ i ∧ i < 8 * r ∧ 4 * r ≤ j ∧ j < 8 * r) by omega, ↓reduceDIte]
    · simp only [h1, ↓reduceIte, zero_mul]
  have hQM_RR : QM * RR = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [RR, QM, embedMid, Matrix.mul_diagonal, Matrix.of_apply, Matrix.zero_apply]
    by_cases h1 : 8 * r ≤ j
    · simp only [h1, ↓reduceIte, mul_one,
        show ¬ (4 * r ≤ i ∧ i < 8 * r ∧ 4 * r ≤ j ∧ j < 8 * r) by omega, ↓reduceDIte]
    · simp only [h1, ↓reduceIte, mul_zero]
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, star_add, Matrix.star_eq_conjTranspose,
      Matrix.star_eq_conjTranspose, hRL_herm.eq, hQM_herm.eq]
  have hQ_idem : Q * Q = Q := by
    simp only [Q, mul_add, add_mul, hRL_idem, hQM_idem, hRL_QM, hQM_RL, add_zero, zero_add]
  have hPM_QM_norm : ‖PM - QM‖ ≤ 4 / 100 + 1940 * ε := by
    have h := norm_sub_embedMid_le r P' Q₁ Q₂ (by norm_num) (by positivity)
      hQ₁_dist hQ₂_dist hP₁₂_norm hP₂₁_norm
    calc ‖PM - QM‖ ≤ 2 * (2 * (1 / 100) + 970 * ε) := h
      _ = 4 / 100 + 1940 * ε := by ring
  -- Bound `‖P' - Q‖ < 1` via the 9-block decomposition `P' - Q = (RL+RM+RR)(P'-Q)(RL+RM+RR)`
  have hP'_Q_dist : ‖P' - Q‖ < 1 := by
    have hdecomp : P' - Q =
        RL * (P' - Q) * RL + RL * (P' - Q) * RM + RM * (P' - Q) * RL +
        RL * (P' - Q) * RR + RR * (P' - Q) * RL +
        RR * (P' - Q) * RM + RM * (P' - Q) * RR +
        RR * (P' - Q) * RR + (PM - QM) := by
      have hMM : RM * (P' - Q) * RM = PM - QM := by
        simp only [Q, PM, mul_sub, sub_mul, mul_add, hRM_RL, hRM_QM, hQM_RM, zero_add]
      calc P' - Q = (RL + RM + RR) * (P' - Q) * (RL + RM + RR) := by
            rw [hR_sum, one_mul, mul_one]
        _ = RL * (P' - Q) * RL + RL * (P' - Q) * RM + RM * (P' - Q) * RL +
            RL * (P' - Q) * RR + RR * (P' - Q) * RL +
            RR * (P' - Q) * RM + RM * (P' - Q) * RR +
            RR * (P' - Q) * RR + RM * (P' - Q) * RM := by
            simp only [add_mul, mul_add]; abel
        _ = _ := by rw [hMM]
    have hLL : ‖RL * (P' - Q) * RL‖ ≤ 486 * ε := by
      have heq : RL * (P' - Q) * RL = -(RL * (1 - P')) * RL := by
        simp only [Q, mul_sub, sub_mul, mul_add, hRL_idem, hRL_QM, mul_one, add_zero, neg_sub]
      rw [heq, neg_mul, norm_neg]
      calc ‖(RL * (1 - P')) * RL‖ ≤ ‖RL * (1 - P')‖ * ‖RL‖ := norm_mul_le _ _
        _ ≤ (486 * ε) * 1 := mul_le_mul hRL_1P' hRL_norm (norm_nonneg _) (by positivity)
        _ = 486 * ε := mul_one _
    have hLM : ‖RL * (P' - Q) * RM‖ ≤ 486 * ε := by
      have heq : RL * (P' - Q) * RM = -(RL * (1 - P')) * RM := by
        simp only [Q, mul_sub, sub_mul, mul_add, hRL_idem, hRL_RM, hRL_QM, mul_one, add_zero,
          sub_zero, neg_sub]
      rw [heq, neg_mul, norm_neg]
      calc ‖(RL * (1 - P')) * RM‖ ≤ ‖RL * (1 - P')‖ * ‖RM‖ := norm_mul_le _ _
        _ ≤ (486 * ε) * 1 := mul_le_mul hRL_1P' hRM_norm (norm_nonneg _) (by positivity)
        _ = 486 * ε := mul_one _
    have hML : ‖RM * (P' - Q) * RL‖ ≤ 486 * ε := by
      have : star (RL * (P' - Q) * RM) = RM * (P' - Q) * RL := by
        simp only [star_mul, star_sub, mul_assoc, Matrix.star_eq_conjTranspose,
          hRL_herm.eq, hP'_herm.eq, hQ_herm.eq, hRM_herm.eq]
      rw [← this, norm_star]; exact hLM
    have hLR : ‖RL * (P' - Q) * RR‖ ≤ 486 * ε := by
      have heq : RL * (P' - Q) * RR = -(RL * (1 - P')) * RR := by
        simp only [Q, mul_sub, sub_mul, mul_add, hRL_idem, hRL_RR, hRL_QM, mul_one, add_zero,
          sub_zero, neg_sub]
      rw [heq, neg_mul, norm_neg]
      calc ‖(RL * (1 - P')) * RR‖ ≤ ‖RL * (1 - P')‖ * ‖RR‖ := norm_mul_le _ _
        _ ≤ (486 * ε) * 1 := mul_le_mul hRL_1P' hRR_norm (norm_nonneg _) (by positivity)
        _ = 486 * ε := mul_one _
    have hRL_r : ‖RR * (P' - Q) * RL‖ ≤ 486 * ε := by
      have : star (RL * (P' - Q) * RR) = RR * (P' - Q) * RL := by
        simp only [star_mul, star_sub, mul_assoc, Matrix.star_eq_conjTranspose,
          hRL_herm.eq, hP'_herm.eq, hQ_herm.eq, hRR_herm.eq]
      rw [← this, norm_star]; exact hLR
    have hRM_r : ‖RR * (P' - Q) * RM‖ ≤ 486 * ε := by
      have heq : RR * (P' - Q) * RM = (RR * P') * RM := by
        simp only [Q, mul_sub, mul_add, hRR_RL, hRR_QM, add_zero, sub_zero]
      rw [heq]
      calc ‖(RR * P') * RM‖ ≤ ‖RR * P'‖ * ‖RM‖ := norm_mul_le _ _
        _ ≤ (486 * ε) * 1 := mul_le_mul hRR_P' hRM_norm (norm_nonneg _) (by positivity)
        _ = 486 * ε := mul_one _
    have hMR_r : ‖RM * (P' - Q) * RR‖ ≤ 486 * ε := by
      have : star (RR * (P' - Q) * RM) = RM * (P' - Q) * RR := by
        simp only [star_mul, star_sub, mul_assoc, Matrix.star_eq_conjTranspose,
          hRR_herm.eq, hP'_herm.eq, hQ_herm.eq, hRM_herm.eq]
      rw [← this, norm_star]; exact hRM_r
    have hRR_r : ‖RR * (P' - Q) * RR‖ ≤ 486 * ε := by
      have heq : RR * (P' - Q) * RR = (RR * P') * RR := by
        simp only [Q, mul_sub, mul_add, hRR_RL, hRR_QM, add_zero, sub_zero]
      rw [heq]
      calc ‖(RR * P') * RR‖ ≤ ‖RR * P'‖ * ‖RR‖ := norm_mul_le _ _
        _ ≤ (486 * ε) * 1 := mul_le_mul hRR_P' hRR_norm (norm_nonneg _) (by positivity)
        _ = 486 * ε := mul_one _
    have hnorm9 : ∀ (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : Mat (Fin (12 * r))) (c d : ℝ),
        ‖a₁‖ ≤ c → ‖a₂‖ ≤ c → ‖a₃‖ ≤ c → ‖a₄‖ ≤ c → ‖a₅‖ ≤ c → ‖a₆‖ ≤ c → ‖a₇‖ ≤ c → ‖a₈‖ ≤ c →
        ‖a₉‖ ≤ d → ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉‖ ≤ 8 * c + d := by
      intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ c d h1 h2 h3 h4 h5 h6 h7 h8 h9
      have s2 := (norm_add_le a₁ a₂).trans (add_le_add h1 h2)
      have s3 := (norm_add_le _ a₃).trans (add_le_add s2 h3)
      have s4 := (norm_add_le _ a₄).trans (add_le_add s3 h4)
      have s5 := (norm_add_le _ a₅).trans (add_le_add s4 h5)
      have s6 := (norm_add_le _ a₆).trans (add_le_add s5 h6)
      have s7 := (norm_add_le _ a₇).trans (add_le_add s6 h7)
      have s8 := (norm_add_le _ a₈).trans (add_le_add s7 h8)
      have s9 := (norm_add_le _ a₉).trans (add_le_add s8 h9)
      linarith
    rw [hdecomp]
    calc ‖RL * (P' - Q) * RL + RL * (P' - Q) * RM + RM * (P' - Q) * RL +
          RL * (P' - Q) * RR + RR * (P' - Q) * RL +
          RR * (P' - Q) * RM + RM * (P' - Q) * RR +
          RR * (P' - Q) * RR + (PM - QM)‖
        ≤ 8 * (486 * ε) + (4 / 100 + 1940 * ε) :=
          hnorm9 _ _ _ _ _ _ _ _ _ _ _ hLL hLM hML hLR hRL_r hRM_r hMR_r hRR_r hPM_QM_norm
      _ < 1 := by norm_num [ε]
  -- Contradiction: `P'.trace = 6r - 1` (ODD) equals `Q.trace = 4r + 2 k₁` (EVEN)!
  have htr_eq : P'.trace = Q.trace :=
    trace_eq_of_proj_norm_sub_lt_one hP'_herm hP'_idem hQ_herm hQ_idem hP'_Q_dist
  have htr_P' : P'.trace = ((6 * r - 1 : ℕ) : ℂ) := by
    calc P'.trace = (star (U : Mat (Fin (12 * r))) * QB * (U : Mat (Fin (12 * r)))).trace := rfl
      _ = ((U : Mat (Fin (12 * r))) * (star (U : Mat (Fin (12 * r))) * QB)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((U : Mat (Fin (12 * r))) * star (U : Mat (Fin (12 * r))) * QB).trace := by
          rw [Matrix.mul_assoc]
      _ = QB.trace := by rw [U.property.2, one_mul]
      _ = ((6 * r - 1 : ℕ) : ℂ) := diag_lt_trace (12 * r) (6 * r - 1) (by omega)
  have htr_RL : RL.trace = ((4 * r : ℕ) : ℂ) := diag_lt_trace (12 * r) (4 * r) (by omega)
  have htr_QM : QM.trace = Q₁.trace + Q₂.trace := embedMid_trace r Q₁ Q₂
  obtain ⟨k₁, hk₁⟩ := proj_trace_nat hQ₁_herm hQ₁_idem
  have htr_Q : Q.trace = ((4 * r + 2 * k₁ : ℕ) : ℂ) := by
    simp only [Q, Matrix.trace_add, htr_RL, htr_QM, ← hQ₁_Q₂_tr, hk₁]
    push_cast; ring
  rw [htr_P', htr_Q] at htr_eq
  have hnat : 6 * r - 1 = 4 * r + 2 * k₁ := Nat.cast_injective htr_eq
  omega

/-! ### Main Theorem (Marcoux–Zhang Theorem 5.1) -/

/-- Marcoux and Zhang, Theorem 5.1. Some pairs of complex matrices have strictly closer
unitary orbits after a finite repetition. -/
theorem unitary_orbit_amplification.variants.strict_decrease :
    ∃ n > 0, ∃ k > 0, ∃ A B : Mat (Fin n),
      orbitDist (amplify k A) (amplify k B) < orbitDist A B := by
  let r : ℕ := 1000000
  have hr : 0 < r := by norm_num [r]
  refine ⟨12 * r, by omega, 2, by norm_num, matA r, matB r, ?_⟩
  have hup := orbitDist_amplify_two_le r hr
  have hlo := le_orbitDist_matA_matB r hr
  have hgap : 13 / (12 * (r : ℝ)) < 1 / 100000 := by norm_num [r]
  linarith

end UnitaryOrbitAmplification
