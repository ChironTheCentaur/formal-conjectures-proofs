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

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Deligne's Theorem for Finite Locally Free Commutative Group Schemes

This file proves `FiniteLocallyFreeGroupSchemeExponent.killed_by_rank.variants.commutative`
(Deligne's theorem; see [SGA 3], Exp. VIIA, Rem. 8.5.3 and [TO70], p. 4):
every finite locally free *commutative* group scheme of rank `n` over an arbitrary commutative ring
`R` is killed by `n`.

## Proof Outline (Deligne / Tate–Oort, Characteristic-Free)

1. **Symmetric-tensor norm (`normMap`)**: Given a commutative `S`-algebra `T` that is free of rank
   `n` with `S`-basis `b : Module.Basis (Fin n) S T`, define for any `v : Fin n → T` the `S`-linear
   functional `evalV b v : (⨂[S] _ : Fin n, T) →ₗ[S] S` sending `⨂ₜ t ↦ b.det (fun j => t j * v j)`,
   and set `normMap b := evalV b b`.
   When `α ∈ ⨂[S] _ : Fin n, T` is `S_n`-invariant, expanding `α` in the tensor basis and pairing
   opposite transpositions proves `v ↦ evalV b v α` is alternating in *every* characteristic
   (including characteristic `2`). Hence `evalV b v α = normMap b α * b.det v`, yielding:
   - multiplicativity `normMap b (mulTensor α β) = normMap b α * normMap b β` for symmetric `α`,
   - invariance `normMap b (τ^{⊗ n} α) = normMap b α` for every `τ : T ≃ₐ[S] T`,
   - diagonal evaluation `normMap b (⨂ₜ j, algebraMap S T (s j)) = ∏ j, s j`.
2. **Iterated comultiplication (`iterComul`)**: Recursively define
   `iterComul m : A →ₗ[R] (⨂[R] _ : Fin m, A)`. Cocommutativity and coassociativity imply
   `S_m`-invariance, multiplicativity, and the 4-factor middle-swap identity.
3. **Norm homomorphism and translation cancellation (`deligne_free_baseChange`)**:
   For `T := S ⊗[R] A` equipped with an `S`-basis of length `n`, the norm induces a monoid
   homomorphism `Nm : WithConv (A →ₐ[R] T) →* WithConv (A →ₐ[R] S)` satisfying
   `Nm (includeLeft ∘ x) = (toConv x) ^ n`. Translation by `x` defines an `S`-algebra automorphism
   `τ_x : T ≃ₐ[S] T` carrying `includeRight ↦ (includeLeft ∘ x) * includeRight`, so
   `(toConv x) ^ n * Nm includeRight = Nm includeRight`. Cancelling `Nm includeRight` via the
   antipode gives `(toConv x) ^ n = 1`.
4. **Stalkwise reduction**: If `d := (toConv (AlgHom.id R A) ^ n) a - algebraMap R A (counit a) ≠ 0`,
   its `R`-annihilator lies in a maximal ideal `p`. Base-changing to `S := Rₚ ⊗[R] A` yields a free
   `S`-module `S ⊗[R] A` of rank `n`, so `deligne_free_baseChange` kills `includeRight d`,
   contradicting `d ≠ 0` in `LocalizedModule p.asIdeal.primeCompl A`.
-/

@[expose] public section

namespace FiniteLocallyFreeGroupSchemeExponent

open WithConv
open scoped TensorProduct

universe u v

/-- The group scheme `Spec A` of a commutative Hopf algebra `A` over `R` is killed by `m` when
the `m`-th convolution power of `AlgHom.id R A` is the convolution unit.

The convolution power of `AlgHom.id R A` is the coordinate map of the pointwise power map
`x ↦ x ^ m`, and `1` is the constant map at the identity section. -/
def IsKilledBy (R : Type u) [CommRing R] (A : Type v) [CommRing A] [HopfAlgebra R A]
    (m : ℕ) : Prop :=
  toConv (AlgHom.id R A) ^ m = 1

/-! ### Section 1: Symmetric-Tensor Norm on Free Algebras of Rank `n` -/

section TensorNorm

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]

/-- `S_n`-invariance of an element of the `n`-fold tensor power `⨂[S] (_ : Fin n), T`. -/
private def IsSymmTensor {n : ℕ} (α : ⨂[S] (_ : Fin n), T) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), PiTensorProduct.reindex S (fun _ : Fin n => T) σ α = α

/-- Componentwise bilinear multiplication on `⨂[S] (_ : Fin n), T`. -/
private noncomputable def mulTensor (S T : Type*) [CommRing S] [CommRing T] [Algebra S T] (n : ℕ) :
    (⨂[S] (_ : Fin n), T) →ₗ[S] (⨂[S] (_ : Fin n), T) →ₗ[S] (⨂[S] (_ : Fin n), T) :=
  PiTensorProduct.map₂ (fun _ : Fin n => LinearMap.mul S T)

private lemma mulTensor_tprod (n : ℕ) (f g : Fin n → T) :
    mulTensor S T n (⨂ₜ[S] i, f i) (⨂ₜ[S] i, g i) = ⨂ₜ[S] i, (f i * g i) :=
  PiTensorProduct.map₂_tprod_tprod (fun _ : Fin n => LinearMap.mul S T) f g

/-- The identity pure tensor `⨂ₜ (_ : Fin n), (1 : T)`. -/
private noncomputable def oneTensor (S T : Type*) [CommRing S] [CommRing T] [Algebra S T] (n : ℕ) :
    ⨂[S] (_ : Fin n), T :=
  ⨂ₜ[S] (_ : Fin n), (1 : T)

/-- For fixed `v : Fin n → T`, the `S`-linear map `⨂[S] (_ : Fin n), T →ₗ[S] S` sending
`⨂ₜ j, t j` to `b.det (fun j => t j * v j)`. -/
private noncomputable def evalV {n : ℕ} (b : Module.Basis (Fin n) S T) (v : Fin n → T) :
    (⨂[S] (_ : Fin n), T) →ₗ[S] S :=
  PiTensorProduct.lift
    (b.det.toMultilinearMap.compLinearMap (fun j => LinearMap.mulRight S (v j)))

private lemma evalV_tprod {n : ℕ} (b : Module.Basis (Fin n) S T) (v t : Fin n → T) :
    evalV b v (⨂ₜ[S] j, t j) = b.det (fun j => t j * v j) :=
  PiTensorProduct.lift.tprod t

/-- The canonical norm functional `normMap b : (⨂[S] _ : Fin n, T) →ₗ[S] S`, given by
evaluating `evalV b` at the basis `b` itself. -/
private noncomputable def normMap {n : ℕ} (b : Module.Basis (Fin n) S T) :
    (⨂[S] (_ : Fin n), T) →ₗ[S] S :=
  evalV b b

private lemma normMap_tprod {n : ℕ} (b : Module.Basis (Fin n) S T) (t : Fin n → T) :
    normMap b (⨂ₜ[S] j, t j) = b.det (fun j => t j * b j) :=
  evalV_tprod b b t

private lemma normMap_oneTensor {n : ℕ} (b : Module.Basis (Fin n) S T) :
    normMap b (oneTensor S T n) = 1 := by
  rw [oneTensor, normMap_tprod]
  simp only [one_mul]
  exact b.det_self

private lemma normMap_algebraMap_tprod {n : ℕ} (b : Module.Basis (Fin n) S T) (s : Fin n → S) :
    normMap b (⨂ₜ[S] j, algebraMap S T (s j)) = ∏ j : Fin n, s j := by
  rw [normMap_tprod]
  have hfun : (fun j : Fin n => algebraMap S T (s j) * b j) = (fun j => s j • b j) := by
    ext j; exact (Algebra.smul_def (s j) (b j)).symm
  rw [hfun]
  have hsmul := b.det.toMultilinearMap.map_smul_univ s b
  simpa [b.det_self] using hsmul

/-- `evalV b · α` is multilinear in `v` for any tensor `α`. -/
private noncomputable def evalVMultilinear {n : ℕ} (b : Module.Basis (Fin n) S T)
    (α : ⨂[S] (_ : Fin n), T) : MultilinearMap S (fun _ : Fin n => T) S where
  toFun v := evalV b v α
  map_update_add' := fun {inst} v i x y => by
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    induction α using PiTensorProduct.induction_on with
    | smul_tprod r t =>
      simp only [map_smul, evalV_tprod, smul_eq_mul, ← mul_add]
      congr 1
      have hupd : (fun j => t j * Function.update v i (x + y) j) =
          Function.update (fun j => t j * v j) i (t i * x + t i * y) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [mul_add]
        · simp [Function.update_of_ne hj]
      have h1 : (fun j => t j * Function.update v i x j) =
          Function.update (fun j => t j * v j) i (t i * x) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      have h2 : (fun j => t j * Function.update v i y j) =
          Function.update (fun j => t j * v j) i (t i * y) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      rw [hupd, h1, h2]
      exact b.det.map_update_add (fun j => t j * v j) i (t i * x) (t i * y)
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, hx₁, hx₂]
      abel
  map_update_smul' := fun {inst} v i c x => by
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    induction α using PiTensorProduct.induction_on with
    | smul_tprod r t =>
      simp only [map_smul, evalV_tprod, smul_eq_mul]
      have hupd : (fun j => t j * Function.update v i (c • x) j) =
          Function.update (fun j => t j * v j) i (c • (t i * x)) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      have h1 : (fun j => t j * Function.update v i x j) =
          Function.update (fun j => t j * v j) i (t i * x) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      rw [hupd, h1, b.det.map_update_smul, smul_eq_mul]
      ring
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, hx₁, hx₂, smul_add]

/-- Core characteristic-free alternating lemma: if `α` is `S_n`-invariant, then
`evalV b v α = 0` whenever `v p = v q` with `p ≠ q`. Works in every characteristic,
including characteristic `2`. -/
private lemma evalV_eq_zero_of_eq {n : ℕ} (b : Module.Basis (Fin n) S T)
    {α : ⨂[S] (_ : Fin n), T} (hα : IsSymmTensor α)
    {v : Fin n → T} {p q : Fin n} (hv : v p = v q) (hpq : p ≠ q) :
    evalV b v α = 0 := by
  classical
  let B : Module.Basis (Fin n → Fin n) S (⨂[S] (_ : Fin n), T) :=
    _root_.Basis.piTensorProduct (fun _ : Fin n => b)
  let τ : Equiv.Perm (Fin n) := Equiv.swap p q
  have hτ_symm : τ.symm = τ := Equiv.symm_swap p q
  have hτ_invol : ∀ f : Fin n → Fin n, (f ∘ τ) ∘ τ = f := fun f => by
    ext j; simp [τ]
  have hB_reindex : ∀ f : Fin n → Fin n,
      PiTensorProduct.reindex S (fun _ : Fin n => T) τ (B f) = B (f ∘ τ) := fun f => by
    simp only [B, _root_.Basis.piTensorProduct_apply, PiTensorProduct.reindex_tprod, hτ_symm,
      Function.comp_apply]
  -- Expand α in the tensor basis B
  let c : (Fin n → Fin n) → S := fun f => B.repr α f
  have hα_sum : α = ∑ f : Fin n → Fin n, c f • B f := by
    have h := (B.sum_repr α).symm
    simp [c]
  -- Symmetry of α implies c (f ∘ τ) = c f for every index tuple f
  have hc_symm : ∀ f : Fin n → Fin n, c (f ∘ τ) = c f := by
    intro f
    have h1 : PiTensorProduct.reindex S (fun _ : Fin n => T) τ α =
        ∑ g : Fin n → Fin n, c g • B (g ∘ τ) := by
      conv_lhs => rw [hα_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_smul, hB_reindex g]
    have h2 : ∑ g : Fin n → Fin n, c g • B (g ∘ τ) =
        ∑ g : Fin n → Fin n, c (g ∘ τ) • B g := by
      refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl (Fin n))) _ _ fun g => ?_
      have : (Equiv.arrowCongr τ (Equiv.refl (Fin n)) g) = g ∘ τ.symm := rfl
      rw [this, hτ_symm, hτ_invol g]
    have hα_eq : ∑ g : Fin n → Fin n, c (g ∘ τ) • B g = α := by
      rw [← h2, ← h1, hα τ]
    have hrepr := congrArg (fun x => B.repr x f) hα_eq
    simp only [map_sum, map_smul, B.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
    exact hrepr
  -- Define g f = evalV b v (B f)
  let g : (Fin n → Fin n) → S := fun f => b.det (fun j => b (f j) * v j)
  have heval_sum : evalV b v α = ∑ f : Fin n → Fin n, c f * g f := by
    conv_lhs => rw [hα_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, smul_eq_mul]
    simp [B, g, _root_.Basis.piTensorProduct_apply, evalV_tprod]
  -- On the diagonal f p = f q, g f = 0
  have hg_diag : ∀ f : Fin n → Fin n, f p = f q → g f = 0 := by
    intro f hfpq
    exact b.det.map_eq_zero_of_eq (fun j => b (f j) * v j) (by simp [hfpq, hv]) hpq
  -- Under swapping p and q, g (f ∘ τ) = -g f
  have hv_τ : ∀ j : Fin n, v (τ j) = v j := by
    intro j
    by_cases hjp : j = p
    · subst hjp; simp [τ, hv]
    · by_cases hjq : j = q
      · subst hjq; simp [τ, hv]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hjp hjq]
  have hg_swap : ∀ f : Fin n → Fin n, g (f ∘ τ) = -g f := by
    intro f
    have hcomp : (fun j => b ((f ∘ τ) j) * v j) = (fun j => b (f j) * v j) ∘ τ := by
      ext j; simp only [Function.comp_apply, hv_τ j]
    dsimp only [g]
    rw [hcomp]
    exact b.det.map_swap (fun j => b (f j) * v j) hpq
  -- Partition Finset.univ into f p < f q, f p = f q, and f q < f p
  let L : Finset (Fin n → Fin n) := Finset.univ.filter (fun f => f p < f q)
  let E : Finset (Fin n → Fin n) := Finset.univ.filter (fun f => f p = f q)
  let U : Finset (Fin n → Fin n) := Finset.univ.filter (fun f => f q < f p)
  have hpart : Finset.univ = (L ∪ U) ∪ E := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, L, U, E,
      true_iff]
    rcases lt_trichotomy (f p) (f q) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdisj_LU : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro f hL hU
    exact lt_asymm (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hU).2
  have hdisj_LUE : Disjoint (L ∪ U) E := by
    rw [Finset.disjoint_left]
    intro f hLU hE
    have h3 := (Finset.mem_filter.mp hE).2
    rcases Finset.mem_union.mp hLU with hL | hU
    · exact ne_of_lt (Finset.mem_filter.mp hL).2 h3
    · exact ne_of_gt (Finset.mem_filter.mp hU).2 h3
  have hsumE : ∑ f ∈ E, c f * g f = 0 := by
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [hg_diag f (Finset.mem_filter.mp hf).2, mul_zero]
  have hsumU : ∑ f ∈ U, c f * g f = -(∑ f ∈ L, c f * g f) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun f _ => f ∘ τ) ?_ ?_ ?_ ?_
    · intro f hf
      have hfpq := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [τ] using hfpq
    · intro f₁ _ f₂ _ heq
      have := congrArg (fun h => h ∘ τ) heq
      simpa only [hτ_invol] using this
    · intro f hf
      have hfpq := (Finset.mem_filter.mp hf).2
      refine ⟨f ∘ τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hτ_invol f⟩
      simpa [τ] using hfpq
    · intro f _
      rw [hc_symm f, hg_swap f, mul_neg, neg_neg]
  rw [heval_sum, hpart, Finset.sum_union hdisj_LUE, Finset.sum_union hdisj_LU, hsumE, hsumU,
    add_neg_cancel, zero_add]

/-- Every symmetric tensor `α` induces an alternating map `v ↦ evalV b v α`. -/
private noncomputable def evalVAlt {n : ℕ} (b : Module.Basis (Fin n) S T)
    {α : ⨂[S] (_ : Fin n), T} (hα : IsSymmTensor α) : T [⋀^Fin n]→ₗ[S] S where
  toMultilinearMap := evalVMultilinear b α
  map_eq_zero_of_eq' _ _ _ hv hpq := evalV_eq_zero_of_eq b hα hv hpq

/-- Fundamental evaluation identity: for symmetric `α`, `evalV b v α = normMap b α * b.det v`. -/
private lemma evalV_eq_normMap_mul_det {n : ℕ} (b : Module.Basis (Fin n) S T)
    {α : ⨂[S] (_ : Fin n), T} (hα : IsSymmTensor α) (v : Fin n → T) :
    evalV b v α = normMap b α * b.det v := by
  have heq := (evalVAlt b hα).eq_smul_basis_det b
  have hval := congrArg (fun f : T [⋀^Fin n]→ₗ[S] S => f v) heq
  simpa [evalVAlt, evalVMultilinear, normMap, smul_eq_mul] using hval

private lemma evalV_mulTensor_tprod_right {n : ℕ} (b : Module.Basis (Fin n) S T)
    (v s : Fin n → T) (α : ⨂[S] (_ : Fin n), T) :
    evalV b v (mulTensor S T n α (⨂ₜ[S] j, s j)) = evalV b (fun j => s j * v j) α := by
  induction α using PiTensorProduct.induction_on with
  | smul_tprod r t =>
    simp only [map_smul, LinearMap.smul_apply, mulTensor_tprod, evalV_tprod, smul_eq_mul]
    congr 1
    have : (fun j => t j * s j * v j) = (fun j => t j * (s j * v j)) := by
      ext j; exact mul_assoc _ _ _
    rw [this]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂]

/-- Multiplicativity of `normMap` whenever the left factor is symmetric. -/
private lemma normMap_mulTensor {n : ℕ} (b : Module.Basis (Fin n) S T)
    {α : ⨂[S] (_ : Fin n), T} (hα : IsSymmTensor α) (β : ⨂[S] (_ : Fin n), T) :
    normMap b (mulTensor S T n α β) = normMap b α * normMap b β := by
  induction β using PiTensorProduct.induction_on with
  | smul_tprod r s =>
    simp only [map_smul, normMap, smul_eq_mul]
    rw [evalV_mulTensor_tprod_right, evalV_eq_normMap_mul_det b hα, evalV_tprod]
    dsimp only [normMap]
    ring
  | add y₁ y₂ hy₁ hy₂ =>
    simp only [map_add, hy₁, hy₂, mul_add]

/-- `S_n`-invariance is preserved by `PiTensorProduct.map (fun _ => f)`. -/
private lemma isSymmTensor_map {n : ℕ} (f : T →ₗ[S] T)
    {α : ⨂[S] (_ : Fin n), T} (hα : IsSymmTensor α) :
    IsSymmTensor (PiTensorProduct.map (fun _ : Fin n => f) α) := by
  intro σ
  have hcomm := PiTensorProduct.map_reindex (fun _ : Fin n => f) σ α
  rw [← hcomm, hα σ]

/-- `normMap` is invariant under every `S`-algebra automorphism `τ : T ≃ₐ[S] T`. -/
private lemma normMap_map_algEquiv {n : ℕ} (b : Module.Basis (Fin n) S T)
    (τ : T ≃ₐ[S] T) {α : ⨂[S] (_ : Fin n), T} (hα : IsSymmTensor α) :
    normMap b (PiTensorProduct.map (fun _ : Fin n => τ.toLinearMap) α) = normMap b α := by
  have h1 : evalV b (fun j => τ (b j))
      (PiTensorProduct.map (fun _ : Fin n => τ.toLinearMap) α) =
      normMap b (PiTensorProduct.map (fun _ : Fin n => τ.toLinearMap) α) *
        LinearMap.det τ.toLinearMap := by
    rw [evalV_eq_normMap_mul_det b (isSymmTensor_map τ.toLinearMap hα)]
    have hdet : b.det (fun j => τ (b j)) = LinearMap.det τ.toLinearMap := by
      simpa [Function.comp_def, b.det_self] using b.det_comp τ.toLinearMap b
    rw [hdet]
  have h2 : ∀ x : ⨂[S] (_ : Fin n), T,
      evalV b (fun j => τ (b j)) (PiTensorProduct.map (fun _ : Fin n => τ.toLinearMap) x) =
      LinearMap.det τ.toLinearMap * normMap b x := by
    intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r t =>
      simp only [map_smul, PiTensorProduct.map_tprod, evalV_tprod, normMap_tprod, smul_eq_mul]
      have hmul : (fun j => τ.toLinearMap (t j) * τ (b j)) =
          τ.toLinearMap ∘ (fun j => t j * b j) := by
        ext j; exact (map_mul τ (t j) (b j)).symm
      rw [hmul, b.det_comp τ.toLinearMap]
      ring
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, hx₁, hx₂, mul_add]
  have heq : normMap b (PiTensorProduct.map (fun _ : Fin n => τ.toLinearMap) α) *
      LinearMap.det τ.toLinearMap = normMap b α * LinearMap.det τ.toLinearMap := by
    rw [← h1, h2 α, mul_comm]
  have hunit : IsUnit (LinearMap.det τ.toLinearMap) :=
    LinearEquiv.isUnit_det' τ.toLinearEquiv
  exact hunit.mul_right_cancel heq

end TensorNorm

/-! ### Section 2: Iterated Comultiplication and Cocommutative Coalgebra Identities -/

section IteratedComul

/-- Equivalence `Fin m ⊕ Unit ≃ Fin (m + 1)` placing `Unit` at `Fin.last m`. -/
private def snocEquiv (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ => Fin.last m)
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by
    cases x with
    | inl i => simp
    | inr u => cases u; simp
  right_inv j := by
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i; simp

@[simp]
private lemma snocEquiv_symm_apply {α : Type*} {m : ℕ} (f : Fin m → α) (a : α) (j : Fin (m + 1)) :
    Sum.elim f (fun _ => a) ((snocEquiv m).symm j) = Fin.lastCases a f j := by
  refine Fin.lastCases ?_ ?_ j
  · simp [snocEquiv]
  · intro i; simp [snocEquiv]

/-- Canonical `R`-linear equivalence `(⨂[R] _ : Fin m, M) ⊗[R] M ≃ₗ[R] (⨂[R] _ : Fin (m + 1), M)`. -/
private noncomputable def joinLast (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (m : ℕ) :
    (⨂[R] (_ : Fin m), M) ⊗[R] M ≃ₗ[R] (⨂[R] (_ : Fin (m + 1)), M) :=
  (TensorProduct.congr (LinearEquiv.refl R _)
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Unit => M) ()).symm) ≪≫ₗ
    PiTensorProduct.tmulEquiv R M ≪≫ₗ
    PiTensorProduct.reindex R (fun _ => M) (snocEquiv m)

private lemma joinLast_tprod {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (m : ℕ) (f : Fin m → M) (a : M) :
    joinLast R M m ((⨂ₜ[R] i, f i) ⊗ₜ[R] a) = ⨂ₜ[R] j : Fin (m + 1), Fin.lastCases a f j := by
  dsimp only [joinLast, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  rw [PiTensorProduct.subsingletonEquiv_symm_apply', PiTensorProduct.tmulEquiv_apply,
    PiTensorProduct.reindex_tprod]
  exact congrArg (PiTensorProduct.tprod R) (funext fun j => snocEquiv_symm_apply f a j)

/-- `R`-linear `joinLast` into an `S`-tensor power when `IsScalarTower R S T`. -/
private noncomputable def joinLastR (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] (m : ℕ) :
    (⨂[S] (_ : Fin m), T) ⊗[R] T →ₗ[R] (⨂[S] (_ : Fin (m + 1)), T) :=
  TensorProduct.lift <|
    LinearMap.mk₂ R (fun u t => joinLast S T m (u ⊗ₜ[S] t))
      (fun u₁ u₂ t => by simp [TensorProduct.add_tmul])
      (fun r u t => by
        rw [← algebraMap_smul S r u, ← TensorProduct.smul_tmul', map_smul, algebraMap_smul])
      (fun u t₁ t₂ => by simp [TensorProduct.tmul_add])
      (fun r u t => by
        rw [← algebraMap_smul S r t, TensorProduct.tmul_smul, map_smul, algebraMap_smul])

private lemma joinLastR_tmul {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] (m : ℕ)
    (u : ⨂[S] (_ : Fin m), T) (t : T) :
    joinLastR R S T m (u ⊗ₜ[R] t) = joinLast S T m (u ⊗ₜ[S] t) := rfl

private lemma joinLastR_tprod {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] (m : ℕ)
    (f : Fin m → T) (t : T) :
    joinLastR R S T m ((⨂ₜ[S] i, f i) ⊗ₜ[R] t) = ⨂ₜ[S] j : Fin (m + 1), Fin.lastCases t f j :=
  joinLast_tprod m f t

private lemma joinLast_mulTensor {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]
    (m : ℕ) (u v : ⨂[S] (_ : Fin m), T) (a b : T) :
    joinLast S T m (mulTensor S T m u v ⊗ₜ[S] (a * b)) =
      mulTensor S T (m + 1) (joinLast S T m (u ⊗ₜ[S] a)) (joinLast S T m (v ⊗ₜ[S] b)) := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r₁ f =>
    induction v using PiTensorProduct.induction_on with
    | smul_tprod r₂ g =>
      have hL : mulTensor S T m (r₁ • ⨂ₜ[S] i, f i) (r₂ • ⨂ₜ[S] i, g i) =
          r₂ • r₁ • ⨂ₜ[S] i, (f i * g i) := by
        rw [map_smul, map_smul, LinearMap.smul_apply, mulTensor_tprod]
      have hR1 : joinLast S T m ((r₁ • ⨂ₜ[S] i, f i) ⊗ₜ[S] a) =
          r₁ • ⨂ₜ[S] j : Fin (m + 1), Fin.lastCases a f j := by
        rw [← TensorProduct.smul_tmul', map_smul, joinLast_tprod]
      have hR2 : joinLast S T m ((r₂ • ⨂ₜ[S] i, g i) ⊗ₜ[S] b) =
          r₂ • ⨂ₜ[S] j : Fin (m + 1), Fin.lastCases b g j := by
        rw [← TensorProduct.smul_tmul', map_smul, joinLast_tprod]
      rw [hL, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, map_smul,
        joinLast_tprod, hR1, hR2, map_smul, map_smul, LinearMap.smul_apply, mulTensor_tprod]
      congr 2
      exact congrArg (PiTensorProduct.tprod S) (funext fun j =>
        Fin.lastCases (by simp) (fun i => by simp) j)
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [map_add, TensorProduct.add_tmul, hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hu₁, hu₂]

/-- Base-changed `m`-fold tensor power map `⨂[R] A →ₗ[R] ⨂[S] T` induced by `g : A →ₗ[R] T`. -/
private noncomputable def tensorMap {R S A T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup A] [Module R A] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (m : ℕ) (g : A →ₗ[R] T) :
    (⨂[R] (_ : Fin m), A) →ₗ[R] (⨂[S] (_ : Fin m), T) :=
  PiTensorProduct.lift
    { toFun := fun f => ⨂ₜ[S] i, g (f i)
      map_update_add' := fun {inst} f i x y => by
        have h : (fun j => g (@Function.update _ _ inst f i (x + y) j)) =
            Function.update (fun j => g (f j)) i (g x + g y) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        have h1 : (fun j => g (@Function.update _ _ inst f i x j)) =
            Function.update (fun j => g (f j)) i (g x) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        have h2 : (fun j => g (@Function.update _ _ inst f i y j)) =
            Function.update (fun j => g (f j)) i (g y) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        rw [h, h1, h2]
        exact (PiTensorProduct.tprod S).map_update_add (fun j => g (f j)) i (g x) (g y)
      map_update_smul' := fun {inst} f i r x => by
        have h : (fun j => g (@Function.update _ _ inst f i (r • x) j)) =
            Function.update (fun j => g (f j)) i ((algebraMap R S r) • g x) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [algebraMap_smul]
          · simp [Function.update_of_ne hj]
        have h1 : (fun j => g (@Function.update _ _ inst f i x j)) =
            Function.update (fun j => g (f j)) i (g x) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        rw [h, h1]
        have hm := (PiTensorProduct.tprod S).map_update_smul (fun j => g (f j)) i
          (algebraMap R S r) (g x)
        rw [hm, algebraMap_smul] }

private lemma tensorMap_tprod {R S A T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup A] [Module R A] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (m : ℕ) (g : A →ₗ[R] T) (f : Fin m → A) :
    tensorMap (S := S) m g (⨂ₜ[R] i, f i) = ⨂ₜ[S] i, g (f i) :=
  PiTensorProduct.lift.tprod f

private lemma tensorMap_reindex {R S A T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup A] [Module R A] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (m : ℕ) (g : A →ₗ[R] T) (σ : Equiv.Perm (Fin m)) (α : ⨂[R] (_ : Fin m), A) :
    PiTensorProduct.reindex S (fun _ : Fin m => T) σ (tensorMap (S := S) m g α) =
      tensorMap (S := S) m g (PiTensorProduct.reindex R (fun _ : Fin m => A) σ α) := by
  induction α using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    calc PiTensorProduct.reindex S (fun _ : Fin m => T) σ
          (tensorMap (S := S) m g (r • ⨂ₜ[R] i, f i))
        = PiTensorProduct.reindex S (fun _ : Fin m => T) σ
          (algebraMap R S r • ⨂ₜ[S] i, g (f i)) := by
            rw [map_smul, tensorMap_tprod, algebraMap_smul]
      _ = algebraMap R S r • ⨂ₜ[S] i, g (f (σ.symm i)) := by
            rw [map_smul, PiTensorProduct.reindex_tprod]
      _ = r • ⨂ₜ[S] i, g (f (σ.symm i)) := algebraMap_smul S r _
      _ = tensorMap (S := S) m g (PiTensorProduct.reindex R (fun _ : Fin m => A) σ
          (r • ⨂ₜ[R] i, f i)) := by
            rw [map_smul, PiTensorProduct.reindex_tprod, map_smul, tensorMap_tprod]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, hx₁, hx₂]

private lemma tensorMap_joinLast {R S A T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup A] [Module R A] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (m : ℕ) (g : A →ₗ[R] T) (x : (⨂[R] (_ : Fin m), A) ⊗[R] A) :
    tensorMap (S := S) (m + 1) g (joinLast R A m x) =
      joinLastR R S T m (TensorProduct.map (tensorMap (S := S) m g) g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul u a =>
    induction u using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul,
        joinLast_tprod, tensorMap_tprod, TensorProduct.map_tmul, tensorMap_tprod, joinLastR_tprod]
      congr 1
      exact congrArg (PiTensorProduct.tprod S) (funext fun j =>
        Fin.lastCases (by simp) (fun i => by simp) j)
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, hx₁, hx₂]

private lemma tensorMap_mulTensor {R S A T : Type*} [CommRing R] [CommRing S] [CommRing A]
    [CommRing T] [Algebra R A] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (m : ℕ) (g : A →ₐ[R] T) (α β : ⨂[R] (_ : Fin m), A) :
    tensorMap (S := S) m g.toLinearMap (mulTensor R A m α β) =
      mulTensor S T m (tensorMap (S := S) m g.toLinearMap α)
        (tensorMap (S := S) m g.toLinearMap β) := by
  induction α using PiTensorProduct.induction_on with
  | smul_tprod r₁ f =>
    induction β using PiTensorProduct.induction_on with
    | smul_tprod r₂ h =>
      have hL : mulTensor R A m (r₁ • ⨂ₜ[R] i, f i) (r₂ • ⨂ₜ[R] i, h i) =
          r₂ • r₁ • ⨂ₜ[R] i, (f i * h i) := by
        rw [map_smul, map_smul, LinearMap.smul_apply, mulTensor_tprod]
      have hR1 : tensorMap (S := S) m g.toLinearMap (r₁ • ⨂ₜ[R] i, f i) =
          algebraMap R S r₁ • ⨂ₜ[S] i, g (f i) := by
        rw [map_smul, tensorMap_tprod, algebraMap_smul]; rfl
      have hR2 : tensorMap (S := S) m g.toLinearMap (r₂ • ⨂ₜ[R] i, h i) =
          algebraMap R S r₂ • ⨂ₜ[S] i, g (h i) := by
        rw [map_smul, tensorMap_tprod, algebraMap_smul]; rfl
      rw [hL, map_smul, map_smul, tensorMap_tprod, hR1, hR2, map_smul, map_smul,
        LinearMap.smul_apply, mulTensor_tprod, algebraMap_smul, algebraMap_smul]
      congr 2
      exact congrArg (PiTensorProduct.tprod S) (funext fun i => map_mul g (f i) (h i))
    | add β₁ β₂ hβ₁ hβ₂ =>
      simp only [map_add, hβ₁, hβ₂]
  | add α₁ α₂ hα₁ hα₂ =>
    simp only [map_add, LinearMap.add_apply, hα₁, hα₂]

private lemma tensorMap_oneTensor {R S A T : Type*} [CommRing R] [CommRing S] [CommRing A]
    [CommRing T] [Algebra R A] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (m : ℕ) (g : A →ₐ[R] T) :
    tensorMap (S := S) m g.toLinearMap (oneTensor R A m) = oneTensor S T m := by
  simp only [oneTensor, tensorMap_tprod, AlgHom.toLinearMap_apply, map_one]

private lemma map_comp_tensorMap {R S A T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup A] [Module R A] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (m : ℕ) (τ : T →ₗ[S] T) (g : A →ₗ[R] T) (α : ⨂[R] (_ : Fin m), A) :
    PiTensorProduct.map (fun _ : Fin m => τ) (tensorMap (S := S) m g α) =
      tensorMap (S := S) m ((τ.restrictScalars R).comp g) α := by
  induction α using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    calc PiTensorProduct.map (fun _ : Fin m => τ) (tensorMap (S := S) m g (r • ⨂ₜ[R] i, f i))
        = PiTensorProduct.map (fun _ : Fin m => τ) (algebraMap R S r • ⨂ₜ[S] i, g (f i)) := by
            rw [map_smul, tensorMap_tprod, algebraMap_smul]
      _ = algebraMap R S r • ⨂ₜ[S] i, τ (g (f i)) := by
            rw [map_smul, PiTensorProduct.map_tprod]
      _ = r • ⨂ₜ[S] i, τ (g (f i)) := algebraMap_smul S r _
      _ = tensorMap (S := S) m ((τ.restrictScalars R).comp g) (r • ⨂ₜ[R] i, f i) := by
            rw [map_smul, tensorMap_tprod]; rfl
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, hx₁, hx₂]

/-- Iterated comultiplication `Δ^{(m)} : A →ₗ[R] ⨂[R] (_ : Fin m), A`. -/
private noncomputable def iterComul (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    [Coalgebra R A] : (m : ℕ) → A →ₗ[R] (⨂[R] (_ : Fin m), A)
  | 0 => (PiTensorProduct.isEmptyEquiv (Fin 0) (R := R) (s := fun _ : Fin 0 => A)).symm.toLinearMap ∘ₗ
      Coalgebra.counit
  | m + 1 => (joinLast R A m).toLinearMap ∘ₗ (iterComul R A m).rTensor A ∘ₗ Coalgebra.comul

private lemma iterComul_zero_apply {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Coalgebra R A] (a : A) :
    iterComul R A 0 a = Coalgebra.counit (R := R) a • (⨂ₜ[R] i : Fin 0, Fin.elim0 i) := by
  simp only [iterComul, LinearMap.comp_apply, LinearEquiv.coe_coe]
  apply (PiTensorProduct.isEmptyEquiv (Fin 0) (R := R) (s := fun _ : Fin 0 => A)).injective
  simp [PiTensorProduct.isEmptyEquiv_apply_tprod]

private lemma iterComul_succ_apply {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Coalgebra R A] (m : ℕ) (a : A) :
    iterComul R A (m + 1) a =
      joinLast R A m ((iterComul R A m).rTensor A (Coalgebra.comul a)) := rfl

private lemma iterComul_one {R A : Type*} [CommRing R] [CommRing A] [Bialgebra R A] :
    ∀ m : ℕ, iterComul R A m 1 = oneTensor R A m
  | 0 => by
    rw [iterComul_zero_apply, Bialgebra.counit_one, one_smul]
    exact congrArg (PiTensorProduct.tprod R) (funext fun i => Fin.elim0 i)
  | m + 1 => by
    rw [iterComul_succ_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      LinearMap.rTensor_tmul, iterComul_one m, oneTensor, joinLast_tprod]
    exact congrArg (PiTensorProduct.tprod R) (funext fun j =>
      Fin.lastCases (by simp) (fun i => by simp) j)

private lemma iterComul_mul {R A : Type*} [CommRing R] [CommRing A] [Bialgebra R A] :
    ∀ (m : ℕ) (a b : A),
      iterComul R A m (a * b) = mulTensor R A m (iterComul R A m a) (iterComul R A m b)
  | 0, a, b => by
    rw [iterComul_zero_apply, iterComul_zero_apply, iterComul_zero_apply, Bialgebra.counit_mul]
    simp only [map_smul, LinearMap.smul_apply, mulTensor_tprod, smul_smul]
    congr 1
    · exact mul_comm _ _
    · exact congrArg (PiTensorProduct.tprod R (s := fun _ : Fin 0 => A)) (funext fun i => Fin.elim0 i)
  | m + 1, a, b => by
    rw [iterComul_succ_apply, iterComul_succ_apply, iterComul_succ_apply, Bialgebra.comul_mul]
    suffices h : ∀ x y : A ⊗[R] A,
        joinLast R A m ((iterComul R A m).rTensor A (x * y)) =
          mulTensor R A (m + 1) (joinLast R A m ((iterComul R A m).rTensor A x))
            (joinLast R A m ((iterComul R A m).rTensor A y)) from
      h (Coalgebra.comul a) (Coalgebra.comul b)
    intro x y
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      induction y using TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.rTensor_tmul, iterComul_mul m a₁ b₁, joinLast_mulTensor]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [mul_add, map_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [add_mul, map_add, LinearMap.add_apply, hx₁, hx₂]

/-- Generating principle for `Equiv.Perm (Fin (m + 1))`: any predicate closed under multiplication
that holds on the stabilizer of `Fin.last m` and on a single swap `Equiv.swap i₀ (Fin.last m)`
holds on all of `Equiv.Perm (Fin (m + 1))`. -/
private lemma perm_fin_succ_induction {m : ℕ} {i₀ : Fin (m + 1)} (hi₀ : i₀ ≠ Fin.last m)
    {P : Equiv.Perm (Fin (m + 1)) → Prop}
    (hmul : ∀ σ τ, P σ → P τ → P (σ * τ))
    (hstab : ∀ σ, σ (Fin.last m) = Fin.last m → P σ)
    (hswap : P (Equiv.swap i₀ (Fin.last m))) :
    ∀ σ : Equiv.Perm (Fin (m + 1)), P σ := by
  intro σ
  set j := σ (Fin.last m)
  by_cases hj : j = Fin.last m
  · exact hstab σ hj
  · let ρ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i₀ j
    have hρ : P ρ := hstab ρ (Equiv.swap_apply_of_ne_of_ne hi₀.symm (Ne.symm hj))
    have hswap_j : Equiv.swap j (Fin.last m) = ρ * Equiv.swap i₀ (Fin.last m) * ρ := by
      ext k
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, ρ, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have hPj : P (Equiv.swap j (Fin.last m)) := by
      rw [hswap_j]
      exact hmul _ _ (hmul _ _ hρ hswap) hρ
    let σ' : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m) * σ
    have hσ' : P σ' := hstab σ' (by simp [σ', j])
    have hσ_eq : σ = Equiv.swap j (Fin.last m) * σ' := by
      simp [σ', ← mul_assoc]
    rw [hσ_eq]
    exact hmul _ _ hPj hσ'

/-- `iterComul m a` is `S_m`-invariant whenever `A` is cocommutative. -/
private lemma iterComul_isSymm {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Coalgebra R A] [Coalgebra.IsCocomm R A] :
    ∀ (m : ℕ) (a : A) (σ : Equiv.Perm (Fin m)),
      PiTensorProduct.reindex R (fun _ : Fin m => A) σ (iterComul R A m a) = iterComul R A m a
  | 0, a, σ => by
    have hσ : σ = Equiv.refl _ := Subsingleton.elim _ _
    rw [hσ, PiTensorProduct.reindex_refl, LinearEquiv.refl_apply]
  | 1, a, σ => by
    have hσ : σ = Equiv.refl _ := Subsingleton.elim _ _
    rw [hσ, PiTensorProduct.reindex_refl, LinearEquiv.refl_apply]
  | k + 2, a, σ => by
    let m := k + 1
    let i₀ : Fin (m + 1) := Fin.castSucc (Fin.last k)
    have hi₀ : i₀ ≠ Fin.last m := Fin.castSucc_ne_last (Fin.last k)
    refine perm_fin_succ_induction hi₀
      (P := fun τ => PiTensorProduct.reindex R (fun _ : Fin (m + 1) => A) τ
        (iterComul R A (m + 1) a) = iterComul R A (m + 1) a) ?_ ?_ ?_ σ
    · intro τ₁ τ₂ h₁ h₂
      have hmul : τ₁ * τ₂ = τ₂.trans τ₁ := rfl
      rw [hmul, ← PiTensorProduct.reindex_trans, LinearEquiv.trans_apply, h₂, h₁]
    · -- Stabilizer of Fin.last m: restrict to Equiv.Perm (Fin m) and use IH
      intro τ hτ
      have hτ_symm : τ.symm (Fin.last m) = Fin.last m :=
        τ.injective (by simp [hτ])
      let τ₀ : Equiv.Perm (Fin m) :=
        { toFun := fun i => (τ i.castSucc).castPred (fun h =>
            Fin.castSucc_ne_last i (τ.injective (h.trans hτ.symm)))
          invFun := fun i => (τ.symm i.castSucc).castPred (fun h =>
            Fin.castSucc_ne_last i (τ.symm.injective (h.trans hτ_symm.symm)))
          left_inv := fun i => by
            apply Fin.castSucc_injective
            simp only [Fin.castSucc_castPred, Equiv.symm_apply_apply]
          right_inv := fun i => by
            apply Fin.castSucc_injective
            simp only [Fin.castSucc_castPred, Equiv.apply_symm_apply] }
      have hτ_comm : ∀ x : (⨂[R] (_ : Fin m), A) ⊗[R] A,
          PiTensorProduct.reindex R (fun _ : Fin (m + 1) => A) τ (joinLast R A m x) =
            joinLast R A m ((PiTensorProduct.reindex R (fun _ : Fin m => A) τ₀).toLinearMap.rTensor A x) := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul u b =>
          induction u using PiTensorProduct.induction_on with
          | smul_tprod r f =>
            rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul,
              joinLast_tprod, PiTensorProduct.reindex_tprod, LinearMap.rTensor_tmul,
              LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod, joinLast_tprod]
            congr 1
            refine congrArg (PiTensorProduct.tprod R) (funext fun j => ?_)
            refine Fin.lastCases ?_ ?_ j
            · simp [hτ_symm]
            · intro i
              have hne : τ.symm i.castSucc ≠ Fin.last m := fun h =>
                Fin.castSucc_ne_last i (τ.symm.injective (h.trans hτ_symm.symm))
              have hcast : (τ₀.symm i).castSucc = τ.symm i.castSucc :=
                Fin.castSucc_castPred (τ.symm i.castSucc) hne
              rw [← hcast, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          | add u₁ u₂ hu₁ hu₂ =>
            simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]
        | add x₁ x₂ hx₁ hx₂ =>
          simp only [map_add, hx₁, hx₂]
      rw [iterComul_succ_apply, hτ_comm]
      congr 1
      have hcomp : (PiTensorProduct.reindex R (fun _ : Fin m => A) τ₀).toLinearMap.rTensor A ∘ₗ
          (iterComul R A m).rTensor A = (iterComul R A m).rTensor A := by
        rw [← LinearMap.rTensor_comp]
        congr 1
        ext b
        exact iterComul_isSymm m b τ₀
      exact congrArg (fun f : A ⊗[R] A →ₗ[R] (⨂[R] (_ : Fin m), A) ⊗[R] A =>
        f (Coalgebra.comul a)) hcomp
    · -- Swap of the last two slots i₀ = k and Fin.last (k + 1)
      let τ := Equiv.swap i₀ (Fin.last m)
      let join2 : (⨂[R] (_ : Fin k), A) ⊗[R] (A ⊗[R] A) →ₗ[R] (⨂[R] (_ : Fin (k + 2)), A) :=
        (joinLast R A (k + 1)).toLinearMap ∘ₗ
          (joinLast R A k).toLinearMap.rTensor A ∘ₗ
          (TensorProduct.assoc R (⨂[R] (_ : Fin k), A) A A).symm.toLinearMap
      have hiter2 : iterComul R A (k + 2) a =
          join2 ((iterComul R A k).rTensor (A ⊗[R] A) (Coalgebra.comul.lTensor A (Coalgebra.comul a))) := by
        have hassoc : (TensorProduct.assoc R (⨂[R] (_ : Fin k), A) A A).symm.toLinearMap ∘ₗ
            (iterComul R A k).rTensor (A ⊗[R] A) =
            ((iterComul R A k).rTensor A).rTensor A ∘ₗ
            (TensorProduct.assoc R A A A).symm.toLinearMap := by
          ext x y z
          simp
        have hstep : (joinLast R A (k + 1)).toLinearMap ∘ₗ
            (joinLast R A k).toLinearMap.rTensor A ∘ₗ
            ((iterComul R A k).rTensor A).rTensor A ∘ₗ
            Coalgebra.comul.rTensor A ∘ₗ Coalgebra.comul =
            join2 ∘ₗ (iterComul R A k).rTensor (A ⊗[R] A) ∘ₗ
            Coalgebra.comul.lTensor A ∘ₗ Coalgebra.comul := by
          dsimp only [join2]
          calc (joinLast R A (k + 1)).toLinearMap ∘ₗ
                (joinLast R A k).toLinearMap.rTensor A ∘ₗ
                ((iterComul R A k).rTensor A).rTensor A ∘ₗ
                Coalgebra.comul.rTensor A ∘ₗ Coalgebra.comul
              = (joinLast R A (k + 1)).toLinearMap ∘ₗ
                (joinLast R A k).toLinearMap.rTensor A ∘ₗ
                ((iterComul R A k).rTensor A).rTensor A ∘ₗ
                ((TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
                  Coalgebra.comul.lTensor A ∘ₗ Coalgebra.comul) := by
                rw [Coalgebra.coassoc_symm]
            _ = (joinLast R A (k + 1)).toLinearMap ∘ₗ
                (joinLast R A k).toLinearMap.rTensor A ∘ₗ
                (((iterComul R A k).rTensor A).rTensor A ∘ₗ
                  (TensorProduct.assoc R A A A).symm.toLinearMap) ∘ₗ
                Coalgebra.comul.lTensor A ∘ₗ Coalgebra.comul := by
                simp only [LinearMap.comp_assoc]
            _ = (joinLast R A (k + 1)).toLinearMap ∘ₗ
                (joinLast R A k).toLinearMap.rTensor A ∘ₗ
                ((TensorProduct.assoc R (⨂[R] (_ : Fin k), A) A A).symm.toLinearMap ∘ₗ
                  (iterComul R A k).rTensor (A ⊗[R] A)) ∘ₗ
                Coalgebra.comul.lTensor A ∘ₗ Coalgebra.comul := by
                rw [← hassoc]
            _ = _ := by simp only [LinearMap.comp_assoc]
        have hLHS : iterComul R A (k + 2) a =
            ((joinLast R A (k + 1)).toLinearMap ∘ₗ
            (joinLast R A k).toLinearMap.rTensor A ∘ₗ
            ((iterComul R A k).rTensor A).rTensor A ∘ₗ
            Coalgebra.comul.rTensor A ∘ₗ Coalgebra.comul) a := by
          simp only [iterComul, LinearMap.rTensor_comp, LinearMap.comp_apply]
        rw [hLHS, hstep]
        rfl
      have hswap_join2 : ∀ x : (⨂[R] (_ : Fin k), A) ⊗[R] (A ⊗[R] A),
          PiTensorProduct.reindex R (fun _ : Fin (k + 2) => A) τ (join2 x) =
            join2 ((TensorProduct.comm R A A).toLinearMap.lTensor _ x) := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul u y =>
          induction y using TensorProduct.inductionOn with
          | tmul b c =>
            induction u using PiTensorProduct.induction_on with
            | smul_tprod r f =>
              rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul]
              congr 1
              simp only [join2, LinearMap.comp_apply, LinearEquiv.coe_coe,
                TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
                TensorProduct.comm_tmul, joinLast_tprod, PiTensorProduct.reindex_tprod]
              refine congrArg (PiTensorProduct.tprod R) (funext fun j => ?_)
              refine Fin.lastCases ?_ ?_ j
              · have h1 : τ.symm (Fin.last (k + 1)) = i₀ := by simp [τ, m]
                rw [h1]
                simp [i₀, m]
              · intro j₁
                refine Fin.lastCases ?_ ?_ j₁
                · have h2 : τ.symm (Fin.castSucc (Fin.last k)) = Fin.last (k + 1) := by
                    simp [τ, i₀, m]
                  rw [h2]
                  simp
                · intro j₂
                  have hne1 : j₂.castSucc.castSucc ≠ i₀ := fun h =>
                    Fin.castSucc_ne_last j₂ (Fin.castSucc_injective _ h)
                  have hne2 : j₂.castSucc.castSucc ≠ Fin.last m := Fin.castSucc_ne_last _
                  have h3 : τ.symm j₂.castSucc.castSucc = j₂.castSucc.castSucc := by
                    simp [τ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                  rw [h3]
                  simp
            | add u₁ u₂ hu₁ hu₂ =>
              simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]
          | add y₁ y₂ hy₁ hy₂ =>
            simp only [TensorProduct.tmul_add, map_add, hy₁, hy₂]
        | add x₁ x₂ hx₁ hx₂ =>
          simp only [map_add, hx₁, hx₂]
      rw [hiter2, hswap_join2]
      congr 1
      have hcomm_l : (TensorProduct.comm R A A).toLinearMap.lTensor (⨂[R] (_ : Fin k), A) ∘ₗ
          (iterComul R A k).rTensor (A ⊗[R] A) ∘ₗ Coalgebra.comul.lTensor A =
          (iterComul R A k).rTensor (A ⊗[R] A) ∘ₗ Coalgebra.comul.lTensor A := by
        have h1 : (TensorProduct.comm R A A).toLinearMap.lTensor (⨂[R] (_ : Fin k), A) ∘ₗ
            (iterComul R A k).rTensor (A ⊗[R] A) =
            (iterComul R A k).rTensor (A ⊗[R] A) ∘ₗ
            (TensorProduct.comm R A A).toLinearMap.lTensor A := by
          ext x y; simp
        rw [← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, ← LinearMap.lTensor_comp,
          Coalgebra.IsCocomm.comm_comp_comul]
      exact congrArg (fun f : A ⊗[R] A →ₗ[R] (⨂[R] (_ : Fin k), A) ⊗[R] (A ⊗[R] A) =>
        f (Coalgebra.comul a)) hcomm_l

/-- 4-factor middle-swap invariance for cocommutative coalgebras:
`tensorTensorTensorComm ∘ (comul ⊗ comul) ∘ comul = (comul ⊗ comul) ∘ comul`. -/
private lemma comul_four_mid_swap {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Coalgebra R A] [Coalgebra.IsCocomm R A] :
    (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.comul (R := R) (A := A)) Coalgebra.comul ∘ₗ Coalgebra.comul =
    TensorProduct.map (Coalgebra.comul (R := R) (A := A)) Coalgebra.comul ∘ₗ Coalgebra.comul := by
  let e : (A ⊗[R] A) ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] ((A ⊗[R] A) ⊗[R] A) :=
    TensorProduct.assoc R A A (A ⊗[R] A) ≪≫ₗ
      ((TensorProduct.assoc R A A A).symm.lTensor A)
  have he_comm : e.toLinearMap ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap =
      ((TensorProduct.comm R A A).toLinearMap.rTensor A).lTensor A ∘ₗ e.toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | tmul c d => simp [e]
      | add y₁ y₂ hy₁ hy₂ => simp only [TensorProduct.tmul_add, map_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [TensorProduct.add_tmul, map_add, hx₁, hx₂]
  have he_comul : e.toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.comul (R := R) (A := A)) Coalgebra.comul ∘ₗ Coalgebra.comul =
      (Coalgebra.comul.rTensor A ∘ₗ Coalgebra.comul).lTensor A ∘ₗ Coalgebra.comul := by
    have hmap : TensorProduct.map (Coalgebra.comul (R := R) (A := A)) Coalgebra.comul =
        Coalgebra.comul.lTensor (A ⊗[R] A) ∘ₗ Coalgebra.comul.rTensor A := by
      apply TensorProduct.ext'
      intro a b; simp
    have hassoc_l : (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
        Coalgebra.comul.lTensor (A ⊗[R] A) =
        (Coalgebra.comul.lTensor A).lTensor A ∘ₗ (TensorProduct.assoc R A A A).toLinearMap := by
      apply TensorProduct.ext'
      intro x c
      induction x using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
          TensorProduct.assoc_tmul]
      | add x₁ x₂ hx₁ hx₂ => simp only [TensorProduct.add_tmul, map_add, hx₁, hx₂]
    have hl : ((TensorProduct.assoc R A A A).symm.lTensor A).toLinearMap =
        (TensorProduct.assoc R A A A).symm.toLinearMap.lTensor A := rfl
    dsimp only [e]
    rw [hmap]
    calc ((TensorProduct.assoc R A A A).symm.lTensor A).toLinearMap ∘ₗ
          (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
          (Coalgebra.comul.lTensor (A ⊗[R] A) ∘ₗ Coalgebra.comul.rTensor A) ∘ₗ Coalgebra.comul
        = ((TensorProduct.assoc R A A A).symm.lTensor A).toLinearMap ∘ₗ
          ((TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
            Coalgebra.comul.lTensor (A ⊗[R] A)) ∘ₗ
          Coalgebra.comul.rTensor A ∘ₗ Coalgebra.comul := by
            simp only [LinearMap.comp_assoc]
      _ = ((TensorProduct.assoc R A A A).symm.lTensor A).toLinearMap ∘ₗ
          (Coalgebra.comul.lTensor A).lTensor A ∘ₗ
          ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
            Coalgebra.comul.rTensor A ∘ₗ Coalgebra.comul) := by
            rw [hassoc_l]; simp only [LinearMap.comp_assoc]
      _ = ((TensorProduct.assoc R A A A).symm.lTensor A).toLinearMap ∘ₗ
          (Coalgebra.comul.lTensor A).lTensor A ∘ₗ
          Coalgebra.comul.lTensor A ∘ₗ Coalgebra.comul := by
            rw [Coalgebra.coassoc]
      _ = ((TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
            Coalgebra.comul.lTensor A ∘ₗ Coalgebra.comul).lTensor A ∘ₗ Coalgebra.comul := by
            rw [hl]
            simp only [LinearMap.lTensor_comp, LinearMap.comp_assoc]
      _ = (Coalgebra.comul.rTensor A ∘ₗ Coalgebra.comul).lTensor A ∘ₗ Coalgebra.comul := by
            rw [Coalgebra.coassoc_symm]
  apply LinearMap.ext
  intro a
  apply e.injective
  have hchain : e.toLinearMap ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.comul (R := R) (A := A)) Coalgebra.comul ∘ₗ Coalgebra.comul =
      e.toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.comul (R := R) (A := A)) Coalgebra.comul ∘ₗ Coalgebra.comul := by
    calc e.toLinearMap ∘ₗ
          (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap ∘ₗ
          TensorProduct.map Coalgebra.comul Coalgebra.comul ∘ₗ Coalgebra.comul
        = (e.toLinearMap ∘ₗ (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap) ∘ₗ
          TensorProduct.map Coalgebra.comul Coalgebra.comul ∘ₗ Coalgebra.comul := by
            simp only [LinearMap.comp_assoc]
      _ = (((TensorProduct.comm R A A).toLinearMap.rTensor A).lTensor A ∘ₗ e.toLinearMap) ∘ₗ
          TensorProduct.map Coalgebra.comul Coalgebra.comul ∘ₗ Coalgebra.comul := by
            rw [he_comm]
      _ = ((TensorProduct.comm R A A).toLinearMap.rTensor A).lTensor A ∘ₗ
          (e.toLinearMap ∘ₗ TensorProduct.map Coalgebra.comul Coalgebra.comul ∘ₗ Coalgebra.comul) := by
            simp only [LinearMap.comp_assoc]
      _ = ((TensorProduct.comm R A A).toLinearMap.rTensor A).lTensor A ∘ₗ
          (Coalgebra.comul.rTensor A ∘ₗ Coalgebra.comul).lTensor A ∘ₗ Coalgebra.comul := by
            rw [he_comul]
      _ = (((TensorProduct.comm R A A).toLinearMap ∘ₗ Coalgebra.comul).rTensor A ∘ₗ
            Coalgebra.comul).lTensor A ∘ₗ Coalgebra.comul := by
            simp only [LinearMap.rTensor_comp, LinearMap.lTensor_comp, LinearMap.comp_assoc]
      _ = (Coalgebra.comul.rTensor A ∘ₗ Coalgebra.comul).lTensor A ∘ₗ Coalgebra.comul := by
            rw [Coalgebra.IsCocomm.comm_comp_comul]
      _ = e.toLinearMap ∘ₗ TensorProduct.map Coalgebra.comul Coalgebra.comul ∘ₗ Coalgebra.comul :=
            he_comul.symm
  exact congrArg (fun l => l a) hchain

/-- Helper bilinear lift `(a₁ ⊗ₜ a₂) ↦ mulTensor (tensorMap m f (iterComul m a₁)) (tensorMap m g (iterComul m a₂))`. -/
private noncomputable def pairMul {R S A T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup A] [Module R A] [Coalgebra R A]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (m : ℕ) (f g : A →ₗ[R] T) :
    (A ⊗[R] A) →ₗ[R] (⨂[S] (_ : Fin m), T) :=
  TensorProduct.lift <|
    LinearMap.mk₂ R
      (fun a₁ a₂ => mulTensor S T m
        (tensorMap (S := S) m f (iterComul R A m a₁))
        (tensorMap (S := S) m g (iterComul R A m a₂)))
      (fun a₁ a₁' a₂ => by simp)
      (fun r a₁ a₂ => by
        simp only [map_smul, ← algebraMap_smul S r, LinearMap.smul_apply])
      (fun a₁ a₂ a₂' => by simp)
      (fun r a₁ a₂ => by
        simp only [map_smul, ← algebraMap_smul S r])

private lemma pairMul_tmul {R S A T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup A] [Module R A] [Coalgebra R A]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (m : ℕ) (f g : A →ₗ[R] T) (a₁ a₂ : A) :
    pairMul (S := S) m f g (a₁ ⊗ₜ[R] a₂) =
      mulTensor S T m
        (tensorMap (S := S) m f (iterComul R A m a₁))
        (tensorMap (S := S) m g (iterComul R A m a₂)) := rfl

/-- Key coalgebra convolution identity:
`tensorMap m (f * g) (iterComul m a) = pairMul m f g (comul a)`. -/
private lemma tensorMap_convMul {R S A T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup A] [Module R A] [Coalgebra R A] [Coalgebra.IsCocomm R A]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (f g : A →ₗ[R] T) :
    ∀ (m : ℕ) (a : A),
      tensorMap (S := S) m ((toConv f * toConv g).ofConv) (iterComul R A m a) =
        pairMul (S := S) m f g (Coalgebra.comul a)
  | 0, a => by
    rw [iterComul_zero_apply, map_smul, tensorMap_tprod]
    have h0 : ∀ x : A ⊗[R] A,
        pairMul (S := S) 0 f g x =
          (LinearMap.mul' R R (TensorProduct.map Coalgebra.counit Coalgebra.counit x)) •
            (⨂ₜ[S] i : Fin 0, Fin.elim0 i) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a₁ a₂ =>
        have h1 : tensorMap (S := S) 0 f (iterComul R A 0 a₁) =
            algebraMap R S (Coalgebra.counit a₁) • (⨂ₜ[S] i : Fin 0, f (Fin.elim0 i)) := by
          rw [iterComul_zero_apply, map_smul, tensorMap_tprod, algebraMap_smul]
        have h2 : tensorMap (S := S) 0 g (iterComul R A 0 a₂) =
            algebraMap R S (Coalgebra.counit a₂) • (⨂ₜ[S] i : Fin 0, g (Fin.elim0 i)) := by
          rw [iterComul_zero_apply, map_smul, tensorMap_tprod, algebraMap_smul]
        rw [pairMul_tmul, h1, h2, map_smul, map_smul, LinearMap.smul_apply, mulTensor_tprod,
          smul_smul, ← map_mul, mul_comm (Coalgebra.counit a₂), algebraMap_smul,
          TensorProduct.map_tmul, LinearMap.mul'_apply]
        congr 1
        exact congrArg (PiTensorProduct.tprod S) (funext fun i => Fin.elim0 i)
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, add_smul, hx₁, hx₂]
    rw [h0 (Coalgebra.comul a)]
    have hcounit : LinearMap.mul' R R
        (TensorProduct.map Coalgebra.counit Coalgebra.counit (Coalgebra.comul a)) =
        Coalgebra.counit (R := R) a := by
      have h := congrArg
        (fun l : R ⊗[R] A →ₗ[R] R => l (Coalgebra.counit.rTensor A (Coalgebra.comul a)))
        (show LinearMap.mul' R R ∘ₗ Coalgebra.counit.lTensor R =
            (TensorProduct.lid R R).toLinearMap ∘ₗ Coalgebra.counit.lTensor R by
          apply TensorProduct.ext'; intro r b; simp)
      have h1 : LinearMap.mul' R R
          (TensorProduct.map Coalgebra.counit Coalgebra.counit (Coalgebra.comul a)) =
          (LinearMap.mul' R R ∘ₗ Coalgebra.counit.lTensor R)
            (Coalgebra.counit.rTensor A (Coalgebra.comul a)) := by
        have hm : TensorProduct.map (Coalgebra.counit (R := R) (A := A)) Coalgebra.counit =
            Coalgebra.counit.lTensor R ∘ₗ Coalgebra.counit.rTensor A := by
          apply TensorProduct.ext'; intro x y; simp
        rw [hm]; rfl
      rw [h1, h]
      have hr := congrArg (fun l : A →ₗ[R] R ⊗[R] A => l a)
        (Coalgebra.rTensor_counit_comp_comul (R := R) (A := A))
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at hr
      rw [hr]
      simp
    rw [hcounit]
    congr 1
    exact congrArg (PiTensorProduct.tprod S) (funext fun i => Fin.elim0 i)
  | m + 1, a => by
    let h : A →ₗ[R] T := (toConv f * toConv g).ofConv
    have hlhs : tensorMap (S := S) (m + 1) h (iterComul R A (m + 1) a) =
        (joinLastR R S T m ∘ₗ
          TensorProduct.map (pairMul (S := S) m f g) (LinearMap.mul' R T ∘ₗ TensorProduct.map f g) ∘ₗ
          TensorProduct.map Coalgebra.comul Coalgebra.comul ∘ₗ Coalgebra.comul) a := by
      rw [iterComul_succ_apply, tensorMap_joinLast]
      have hcomp : TensorProduct.map (tensorMap (S := S) m h) h ∘ₗ (iterComul R A m).rTensor A =
          TensorProduct.map (pairMul (S := S) m f g) (LinearMap.mul' R T ∘ₗ TensorProduct.map f g) ∘ₗ
          TensorProduct.map Coalgebra.comul Coalgebra.comul := by
        apply TensorProduct.ext'
        intro a₁ a₂
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
        rw [tensorMap_convMul f g m a₁]
        rfl
      exact congrArg (fun l : A ⊗[R] A →ₗ[R] (⨂[S] (_ : Fin m), T) ⊗[R] T =>
        joinLastR R S T m (l (Coalgebra.comul a))) hcomp
    have hrhs : pairMul (S := S) (m + 1) f g (Coalgebra.comul a) =
        (joinLastR R S T m ∘ₗ
          TensorProduct.map (pairMul (S := S) m f g) (LinearMap.mul' R T ∘ₗ TensorProduct.map f g) ∘ₗ
          (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap ∘ₗ
          TensorProduct.map Coalgebra.comul Coalgebra.comul ∘ₗ Coalgebra.comul) a := by
      suffices heq : pairMul (S := S) (m + 1) f g =
          joinLastR R S T m ∘ₗ
            TensorProduct.map (pairMul (S := S) m f g) (LinearMap.mul' R T ∘ₗ TensorProduct.map f g) ∘ₗ
            (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap ∘ₗ
            TensorProduct.map Coalgebra.comul Coalgebra.comul from
        congrArg (fun l => l (Coalgebra.comul a)) heq
      apply TensorProduct.ext'
      intro a₁ a₂
      simp only [LinearMap.comp_apply, pairMul_tmul, iterComul_succ_apply, tensorMap_joinLast,
        TensorProduct.map_tmul]
      suffices hxy : ∀ u₁ u₂ : A ⊗[R] A,
          mulTensor S T (m + 1)
            (joinLastR R S T m (TensorProduct.map (tensorMap (S := S) m f) f
              ((iterComul R A m).rTensor A u₁)))
            (joinLastR R S T m (TensorProduct.map (tensorMap (S := S) m g) g
              ((iterComul R A m).rTensor A u₂))) =
          joinLastR R S T m
            (TensorProduct.map (pairMul (S := S) m f g) (LinearMap.mul' R T ∘ₗ TensorProduct.map f g)
              (TensorProduct.tensorTensorTensorComm R A A A A (u₁ ⊗ₜ[R] u₂))) from
        hxy (Coalgebra.comul a₁) (Coalgebra.comul a₂)
      intro u₁ u₂
      induction u₁ using TensorProduct.inductionOn with
      | tmul x₁ y₁ =>
        induction u₂ using TensorProduct.inductionOn with
        | tmul x₂ y₂ =>
          simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul,
            TensorProduct.tensorTensorTensorComm_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
            pairMul_tmul, joinLastR_tmul]
          exact (joinLast_mulTensor m _ _ (f y₁) (g y₂)).symm
        | add v₁ v₂ hv₁ hv₂ =>
          simp only [TensorProduct.tmul_add, map_add, hv₁, hv₂]
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hv₁, hv₂]
    rw [hlhs, hrhs]
    have hmid := congrArg (fun l =>
      (joinLastR R S T m ∘ₗ
        TensorProduct.map (pairMul (S := S) m f g) (LinearMap.mul' R T ∘ₗ TensorProduct.map f g))
        (l a)) (comul_four_mid_swap (R := R) (A := A))
    exact hmid.symm

/-- Product evaluation map `⨂[R] (_ : Fin m), A →ₗ[R] S` sending `⨂ₜ i, f i ↦ ∏ i, x (f i)`. -/
private noncomputable def prodEval {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] (m : ℕ) (x : A →ₗ[R] S) :
    (⨂[R] (_ : Fin m), A) →ₗ[R] S :=
  PiTensorProduct.lift <|
    (MultilinearMap.mkPiAlgebraFin R m S).compLinearMap (fun _ => x)

private lemma prodEval_tprod {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] (m : ℕ) (x : A →ₗ[R] S) (f : Fin m → A) :
    prodEval m x (⨂ₜ[R] i, f i) = ∏ i : Fin m, x (f i) := by
  simp [prodEval, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply,
    List.prod_ofFn]

private lemma prodEval_iterComul_eq_pow {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [Bialgebra R A] (x : A →ₐ[R] S) :
    ∀ (m : ℕ) (a : A), prodEval m x.toLinearMap (iterComul R A m a) = (toConv x ^ m).ofConv a
  | 0, a => by
    rw [iterComul_zero_apply, map_smul, prodEval_tprod, Finset.univ_eq_empty, Finset.prod_empty,
      Algebra.smul_def, mul_one, pow_zero]
    rfl
  | m + 1, a => by
    rw [iterComul_succ_apply, pow_succ]
    have hstep : prodEval (m + 1) x.toLinearMap ∘ₗ (joinLast R A m).toLinearMap =
        LinearMap.mul' R S ∘ₗ TensorProduct.map (prodEval m x.toLinearMap) x.toLinearMap := by
      apply TensorProduct.ext'
      intro u b
      induction u using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← TensorProduct.smul_tmul',
          map_smul, map_smul, joinLast_tprod, prodEval_tprod,
          LinearMap.comp_apply, map_smul, map_smul, TensorProduct.map_tmul, prodEval_tprod,
          LinearMap.mul'_apply]
        congr 1
        rw [Fin.prod_univ_castSucc]
        simp
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]
    have heval : prodEval (m + 1) x.toLinearMap
        (joinLast R A m ((iterComul R A m).rTensor A (Coalgebra.comul a))) =
        (LinearMap.mul' R S ∘ₗ
          TensorProduct.map (prodEval m x.toLinearMap ∘ₗ iterComul R A m) x.toLinearMap)
          (Coalgebra.comul a) := by
      have hc : (prodEval (m + 1) x.toLinearMap ∘ₗ (joinLast R A m).toLinearMap) ∘ₗ
          (iterComul R A m).rTensor A =
          LinearMap.mul' R S ∘ₗ
            TensorProduct.map (prodEval m x.toLinearMap ∘ₗ iterComul R A m) x.toLinearMap := by
        rw [hstep, LinearMap.comp_assoc]
        congr 1
        apply TensorProduct.ext'
        intro b c; simp
      exact congrArg (fun l => l (Coalgebra.comul a)) hc
    rw [heval]
    have hpow_lin : prodEval m x.toLinearMap ∘ₗ iterComul R A m = (toConv x ^ m).ofConv.toLinearMap := by
      ext b
      exact prodEval_iterComul_eq_pow x m b
    rw [hpow_lin]
    have hmul := congrArg (fun l : WithConv (A →ₗ[R] S) => l.ofConv a)
      (AlgHom.toLinearMap_convMul (toConv x ^ m) (toConv x))
    exact hmul.symm

end IteratedComul

/-! ### Section 3: The Norm Homomorphism and Deligne's Theorem for Free Base Change -/

section FreeBaseChange

/-- Post-composition by an `R`-algebra homomorphism is a monoid homomorphism on convolution
monoids. -/
private def postCompMonoidHom {R A B C : Type*} [CommRing R] [CommRing A] [Bialgebra R A]
    [CommRing B] [Algebra R B] [CommRing C] [Algebra R C] (h : B →ₐ[R] C) :
    WithConv (A →ₐ[R] B) →* WithConv (A →ₐ[R] C) where
  toFun f := toConv (h.comp f.ofConv)
  map_one' := by
    apply WithConv.ext
    ext a
    simp [AlgHom.convOne_def]
  map_mul' f g := congrArg toConv (AlgHom.comp_convMul_distrib h f g)

/-- Left convolution inverse via the Hopf antipode, valid for any commutative `R`-algebra `C`. -/
private lemma conv_comp_antipode_mul {R A C : Type*} [CommRing R] [CommRing A]
    [HopfAlgebra R A] [CommRing C] [Algebra R C] (f : A →ₐ[R] C) :
    toConv (f.comp (HopfAlgebra.antipodeAlgHom R A)) * toConv f = 1 := by
  have h := congrArg (postCompMonoidHom f) (AlgHom.antipode_id_cancel (R := R) (A := A))
  rw [map_mul, map_one] at h
  simpa [postCompMonoidHom] using h

/-- Right convolution inverse via the Hopf antipode, valid for any commutative `R`-algebra `C`. -/
private lemma conv_mul_comp_antipode {R A C : Type*} [CommRing R] [CommRing A]
    [HopfAlgebra R A] [CommRing C] [Algebra R C] (f : A →ₐ[R] C) :
    toConv f * toConv (f.comp (HopfAlgebra.antipodeAlgHom R A)) = 1 := by
  have h := congrArg (postCompMonoidHom f) (AlgHom.id_antipode_cancel (R := R) (A := A))
  rw [map_mul, map_one] at h
  simpa [postCompMonoidHom] using h

/-- The `R`-algebra homomorphism `A →ₐ[R] S` induced by `normMap b` and `g : A →ₐ[R] T`. -/
private noncomputable def normAlgHom {R S A T : Type*} {n : ℕ}
    [CommRing R] [CommRing S] [CommRing A] [CommRing T]
    [Bialgebra R A] [Coalgebra.IsCocomm R A]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (b : Module.Basis (Fin n) S T) (g : A →ₐ[R] T) : A →ₐ[R] S :=
  AlgHom.ofLinearMap
    (((normMap b).restrictScalars R).comp
      ((tensorMap (S := S) n g.toLinearMap).comp (iterComul R A n)))
    (by
      simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, iterComul_one,
        tensorMap_oneTensor, normMap_oneTensor])
    (fun a₁ a₂ => by
      simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, iterComul_mul,
        tensorMap_mulTensor]
      have hsymm : IsSymmTensor (S := S) (tensorMap (S := S) n g.toLinearMap (iterComul R A n a₁)) := by
        intro σ
        rw [tensorMap_reindex, iterComul_isSymm]
      exact normMap_mulTensor b hsymm _)

/-- The norm induces a monoid homomorphism `WithConv (A →ₐ[R] T) →* WithConv (A →ₐ[R] S)`. -/
private noncomputable def normMonoidHom {R S A T : Type*} {n : ℕ}
    [CommRing R] [CommRing S] [CommRing A] [CommRing T]
    [Bialgebra R A] [Coalgebra.IsCocomm R A]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (b : Module.Basis (Fin n) S T) :
    WithConv (A →ₐ[R] T) →* WithConv (A →ₐ[R] S) where
  toFun g := toConv (normAlgHom b g.ofConv)
  map_one' := by
    apply WithConv.ext
    ext a
    change normMap b (tensorMap (S := S) n ((1 : WithConv (A →ₐ[R] T)).ofConv).toLinearMap
        (iterComul R A n a)) = algebraMap R S (Coalgebra.counit a)
    have h1_eq : (1 : WithConv (A →ₐ[R] T)).ofConv =
        ((Algebra.ofId S T).restrictScalars R).comp
          ((Algebra.ofId R S).comp (Bialgebra.counitAlgHom R A)) := by
      ext c
      simp [AlgHom.convOne_def, IsScalarTower.algebraMap_apply R S T]
    rw [h1_eq]
    have hnorm : ∀ α : ⨂[R] (_ : Fin n), A,
        normMap b (tensorMap (S := S) n
          (((Algebra.ofId S T).restrictScalars R).comp
            ((Algebra.ofId R S).comp (Bialgebra.counitAlgHom R A))).toLinearMap α) =
          prodEval n (((Algebra.ofId R S).comp (Bialgebra.counitAlgHom R A)).toLinearMap) α := by
      intro α
      induction α using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        simp only [map_smul, tensorMap_tprod, prodEval_tprod, AlgHom.toLinearMap_apply,
          AlgHom.comp_apply, Algebra.ofId_apply]
        rw [← algebraMap_smul S r, map_smul, algebraMap_smul]
        congr 1
        exact normMap_algebraMap_tprod b _
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, hx₁, hx₂]
    rw [hnorm, prodEval_iterComul_eq_pow]
    have h1 : toConv ((Algebra.ofId R S).comp (Bialgebra.counitAlgHom R A)) =
        (1 : WithConv (A →ₐ[R] S)) := rfl
    rw [h1, one_pow]
    rfl
  map_mul' f g := by
    apply WithConv.ext
    ext a
    change normMap b (tensorMap (S := S) n ((f * g).ofConv).toLinearMap (iterComul R A n a)) =
      (toConv (normAlgHom b f.ofConv) * toConv (normAlgHom b g.ofConv)) a
    have hfg : ((f * g).ofConv).toLinearMap =
        (toConv f.ofConv.toLinearMap * toConv g.ofConv.toLinearMap).ofConv :=
      congrArg WithConv.ofConv (AlgHom.toLinearMap_convMul f g)
    rw [hfg, tensorMap_convMul f.ofConv.toLinearMap g.ofConv.toLinearMap n a]
    have hpair : ∀ x : A ⊗[R] A,
        normMap b (pairMul (S := S) n f.ofConv.toLinearMap g.ofConv.toLinearMap x) =
          LinearMap.mul' R S
            (TensorProduct.map (normAlgHom b f.ofConv).toLinearMap
              (normAlgHom b g.ofConv).toLinearMap x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a₁ a₂ =>
        rw [pairMul_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
        have hsymm : IsSymmTensor (S := S)
            (tensorMap (S := S) n f.ofConv.toLinearMap (iterComul R A n a₁)) := by
          intro σ
          rw [tensorMap_reindex, iterComul_isSymm]
        exact normMap_mulTensor b hsymm _
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, hx₁, hx₂]
    rw [hpair (Coalgebra.comul a)]
    have hmul := congrArg (fun l : WithConv (A →ₗ[R] S) => l.ofConv a)
      (AlgHom.toLinearMap_convMul (toConv (normAlgHom b f.ofConv)) (toConv (normAlgHom b g.ofConv)))
    exact hmul.symm

/-- On an `S`-scalar point `(Algebra.ofId S T).restrictScalars R ∘ x`, `normMonoidHom` computes the
`n`-th convolution power `(toConv x) ^ n`. -/
private lemma normMonoidHom_algebraMap_comp {R S A T : Type*} {n : ℕ}
    [CommRing R] [CommRing S] [CommRing A] [CommRing T]
    [Bialgebra R A] [Coalgebra.IsCocomm R A]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (b : Module.Basis (Fin n) S T) (x : A →ₐ[R] S) :
    normMonoidHom b (toConv (((Algebra.ofId S T).restrictScalars R).comp x)) = toConv x ^ n := by
  apply WithConv.ext
  ext a
  change normMap b (tensorMap (S := S) n
      (((Algebra.ofId S T).restrictScalars R).comp x).toLinearMap (iterComul R A n a)) =
    (toConv x ^ n).ofConv a
  have hnorm : ∀ α : ⨂[R] (_ : Fin n), A,
      normMap b (tensorMap (S := S) n
        (((Algebra.ofId S T).restrictScalars R).comp x).toLinearMap α) =
        prodEval n x.toLinearMap α := by
    intro α
    induction α using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      simp only [map_smul, tensorMap_tprod, prodEval_tprod, AlgHom.toLinearMap_apply,
        AlgHom.comp_apply]
      rw [← algebraMap_smul S r, map_smul, algebraMap_smul]
      congr 1
      exact normMap_algebraMap_tprod b (fun j => x (f j))
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, hx₁, hx₂]
  rw [hnorm, prodEval_iterComul_eq_pow]

/-- `normMonoidHom` is invariant under post-composition by any `S`-algebra automorphism
`τ : T ≃ₐ[S] T`. -/
private lemma normMonoidHom_algEquiv_comp {R S A T : Type*} {n : ℕ}
    [CommRing R] [CommRing S] [CommRing A] [CommRing T]
    [Bialgebra R A] [Coalgebra.IsCocomm R A]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (b : Module.Basis (Fin n) S T) (τ : T ≃ₐ[S] T) (g : A →ₐ[R] T) :
    normMonoidHom b (toConv ((τ.toAlgHom.restrictScalars R).comp g)) =
      normMonoidHom b (toConv g) := by
  apply WithConv.ext
  ext a
  change normMap b (tensorMap (S := S) n ((τ.toAlgHom.restrictScalars R).comp g).toLinearMap
      (iterComul R A n a)) =
    normMap b (tensorMap (S := S) n g.toLinearMap (iterComul R A n a))
  have hlin : ((τ.toAlgHom.restrictScalars R).comp g).toLinearMap =
      (τ.toLinearMap.restrictScalars R).comp g.toLinearMap := rfl
  rw [hlin, ← map_comp_tensorMap]
  have hsymm : IsSymmTensor (S := S)
      (tensorMap (S := S) n g.toLinearMap (iterComul R A n a)) := by
    intro σ
    rw [tensorMap_reindex, iterComul_isSymm]
  exact normMap_map_algEquiv b τ hsymm

/-- Deligne's theorem over any base-change ring `S` where `S ⊗[R] A` is a free `S`-module of rank
`n`: every `S`-point `x : A →ₐ[R] S` satisfies `(toConv x) ^ n = 1`. -/
private theorem deligne_free_baseChange {R S A : Type*} {n : ℕ}
    [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [HopfAlgebra R A] [Coalgebra.IsCocomm R A]
    (b : Module.Basis (Fin n) S (S ⊗[R] A)) (x : A →ₐ[R] S) :
    toConv x ^ n = 1 := by
  let T := S ⊗[R] A
  let incL : S →ₐ[R] T := (Algebra.ofId S T).restrictScalars R
  let incR : A →ₐ[R] T := Algebra.TensorProduct.includeRight
  let xT : A →ₐ[R] T := incL.comp x
  let xTInv : A →ₐ[R] T := xT.comp (HopfAlgebra.antipodeAlgHom R A)
  -- Translation by x and its inverse in the convolution monoid WithConv (A →ₐ[R] T)
  let ux : A →ₐ[R] T := (toConv xT * toConv incR).ofConv
  let uxInv : A →ₐ[R] T := (toConv xTInv * toConv incR).ofConv
  let φ : T →ₐ[S] T := AlgHom.liftEquiv R S A T ux
  let ψ : T →ₐ[S] T := AlgHom.liftEquiv R S A T uxInv
  have hφ_incL : (φ.restrictScalars R).comp incL = incL := by
    ext s; simp [φ, incL]
  have hψ_incL : (ψ.restrictScalars R).comp incL = incL := by
    ext s; simp [ψ, incL]
  have hφ_incR : (φ.restrictScalars R).comp incR = ux :=
    (AlgHom.liftEquiv R S A T).symm_apply_apply ux
  have hψ_incR : (ψ.restrictScalars R).comp incR = uxInv :=
    (AlgHom.liftEquiv R S A T).symm_apply_apply uxInv
  have hψφ : ψ.comp φ = AlgHom.id S T := by
    apply Algebra.TensorProduct.ext_ring
    apply WithConv.toConv_injective
    have hcomp : ((ψ.comp φ).restrictScalars R).comp incR =
        (ψ.restrictScalars R).comp ((φ.restrictScalars R).comp incR) := rfl
    rw [hcomp, hφ_incR]
    change postCompMonoidHom (ψ.restrictScalars R) (toConv xT * toConv incR) = toConv incR
    rw [map_mul]
    have h1 : postCompMonoidHom (ψ.restrictScalars R) (toConv xT) = toConv xT := by
      apply congrArg toConv
      change (ψ.restrictScalars R).comp (incL.comp x) = incL.comp x
      rw [← AlgHom.comp_assoc, hψ_incL]
    have h2 : postCompMonoidHom (ψ.restrictScalars R) (toConv incR) =
        toConv xTInv * toConv incR := by
      change toConv ((ψ.restrictScalars R).comp incR) = _
      rw [hψ_incR]
    rw [h1, h2, ← mul_assoc, conv_mul_comp_antipode xT, one_mul]
  have hφψ : φ.comp ψ = AlgHom.id S T := by
    apply Algebra.TensorProduct.ext_ring
    apply WithConv.toConv_injective
    have hcomp : ((φ.comp ψ).restrictScalars R).comp incR =
        (φ.restrictScalars R).comp ((ψ.restrictScalars R).comp incR) := rfl
    rw [hcomp, hψ_incR]
    change postCompMonoidHom (φ.restrictScalars R) (toConv xTInv * toConv incR) = toConv incR
    rw [map_mul]
    have h1 : postCompMonoidHom (φ.restrictScalars R) (toConv xTInv) = toConv xTInv := by
      apply congrArg toConv
      change (φ.restrictScalars R).comp ((incL.comp x).comp (HopfAlgebra.antipodeAlgHom R A)) = _
      rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hφ_incL]
    have h2 : postCompMonoidHom (φ.restrictScalars R) (toConv incR) =
        toConv xT * toConv incR := by
      change toConv ((φ.restrictScalars R).comp incR) = _
      rw [hφ_incR]
    rw [h1, h2, ← mul_assoc, conv_comp_antipode_mul xT, one_mul]
  let τ : T ≃ₐ[S] T := AlgEquiv.ofAlgHom φ ψ hφψ hψφ
  have hτ_incR : (τ.toAlgHom.restrictScalars R).comp incR = ux := hφ_incR
  -- Apply normMonoidHom to ux = τ ∘ incR = xT * incR and cancel normMonoidHom (toConv incR)
  set g : WithConv (A →ₐ[R] S) := normMonoidHom b (toConv incR)
  have hmul_eq : toConv x ^ n * g = g := by
    calc toConv x ^ n * g
        = normMonoidHom b (toConv xT) * normMonoidHom b (toConv incR) := by
            rw [normMonoidHom_algebraMap_comp b x]
      _ = normMonoidHom b (toConv ux) := by
            rw [← map_mul]
      _ = normMonoidHom b (toConv ((τ.toAlgHom.restrictScalars R).comp incR)) := by
            rw [hτ_incR]
      _ = g := normMonoidHom_algEquiv_comp b τ incR
  let gInv : WithConv (A →ₐ[R] S) :=
    toConv (g.ofConv.comp (HopfAlgebra.antipodeAlgHom R A))
  have hg_inv : g * gInv = 1 := conv_mul_comp_antipode g.ofConv
  calc toConv x ^ n
      = toConv x ^ n * 1 := (mul_one _).symm
    _ = toConv x ^ n * (g * gInv) := by rw [hg_inv]
    _ = (toConv x ^ n * g) * gInv := (mul_assoc _ _ _).symm
    _ = g * gInv := by rw [hmul_eq]
    _ = 1 := hg_inv

end FreeBaseChange

/-! ### Section 4: Stalkwise Reduction and Main Theorem -/

/--
Deligne's theorem: a finite locally free *commutative* group scheme of rank $n$ over any
commutative ring is killed by $n$. Commutativity of the group scheme is cocommutativity of its
coordinate Hopf algebra. See [SGA 3], Exp. VIIA, Rem. 8.5.3 and [TO70], p. 4.
-/
theorem killed_by_rank.variants.commutative (n : ℕ+) (R : Type*) [CommRing R] (A : Type*)
    [CommRing A] [HopfAlgebra R A] [Coalgebra.IsCocomm R A] [Module.Finite R A]
    [Module.Projective R A]
    (hn : Module.rankAtStalk (R := R) A = fun _ ↦ (n : ℕ)) :
    IsKilledBy R A n := by
  apply WithConv.ext
  ext a
  set d : A := (toConv (AlgHom.id R A) ^ (n : ℕ)).ofConv a -
      (1 : WithConv (A →ₐ[R] A)).ofConv a
  suffices hd : d = 0 from sub_eq_zero.mp hd
  by_contra hd_ne
  -- Annihilator ideal of d in R is proper, hence contained in a maximal (thus prime) ideal
  let I : Ideal R :=
    { carrier := { r : R | r • d = 0 }
      add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [add_smul, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c r hr => by
        simp only [Set.mem_ofPred_eq] at hr ⊢
        rw [smul_eq_mul, mul_smul, hr, smul_zero] }
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop.symm ▸ Submodule.mem_top
    simp only [I, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, one_smul] at h1
    exact hd_ne h1
  obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hI_ne_top
  let p : PrimeSpectrum R := ⟨m, hm_max.isPrime⟩
  let Rₚ := Localization.AtPrime p.asIdeal
  let S := Rₚ ⊗[R] A
  -- Show Rₚ ⊗[R] A is a free Rₚ-module of rank n
  have hfree : Module.Free Rₚ S := by
    have hmem : p ∈ Module.freeLocus R A := by
      rw [Module.freeLocus_eq_univ]
      exact Set.mem_univ p
    exact (Module.mem_freeLocus_iff_tensor p Rₚ).mp hmem
  have hfinrank : Module.finrank Rₚ S = (n : ℕ) := by
    have h := congrFun hn p
    rw [Module.rankAtStalk_eq_finrank_tensorProduct p] at h
    exact h
  have : Module.Free Rₚ S := hfree
  let ι := Module.Free.ChooseBasisIndex Rₚ S
  let bRaw : Module.Basis ι Rₚ S := Module.Free.chooseBasis Rₚ S
  have hcard : Fintype.card ι = (n : ℕ) := by
    rw [← Module.finrank_eq_card_basis bRaw, hfinrank]
  let b₀ : Module.Basis (Fin (n : ℕ)) Rₚ S := bRaw.reindex (Fintype.equivFinOfCardEq hcard)
  -- Base-change b₀ along Rₚ → S to obtain an S-basis of S ⊗[R] A
  let b₁ : Module.Basis (Fin (n : ℕ)) S (S ⊗[Rₚ] S) := Algebra.TensorProduct.basis S b₀
  let eCancel : S ⊗[Rₚ] S ≃ₗ[S] S ⊗[R] A :=
    (Algebra.TensorProduct.cancelBaseChange R Rₚ S S A).toLinearEquiv
  let b : Module.Basis (Fin (n : ℕ)) S (S ⊗[R] A) := b₁.map eCancel
  -- Apply Deligne's theorem to the tautological map x : A →ₐ[R] S = Rₚ ⊗[R] A
  let x : A →ₐ[R] S := Algebra.TensorProduct.includeRight
  have hx_pow : toConv x ^ (n : ℕ) = 1 := deligne_free_baseChange b x
  have hxd : x d = 0 := by
    have hpost : postCompMonoidHom x (toConv (AlgHom.id R A) ^ (n : ℕ)) = toConv x ^ (n : ℕ) := by
      rw [map_pow]
      rfl
    have h1 : x ((toConv (AlgHom.id R A) ^ (n : ℕ)).ofConv a) =
        ((toConv x ^ (n : ℕ)).ofConv) a :=
      congrArg (fun f : WithConv (A →ₐ[R] S) => f.ofConv a) hpost
    have h2 : x ((1 : WithConv (A →ₐ[R] A)).ofConv a) =
        ((1 : WithConv (A →ₐ[R] S)).ofConv) a := by
      change x (algebraMap R A (Coalgebra.counit a)) = algebraMap R S (Coalgebra.counit a)
      exact x.commutes _
    dsimp only [d]
    rw [map_sub, h1, h2, hx_pow, sub_self]
  -- Pull back x d = 1 ⊗ₜ d = 0 to LocalizedModule p.asIdeal.primeCompl A
  have hloc : LocalizedModule.mk d (1 : p.asIdeal.primeCompl) = 0 := by
    have he := congrArg (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl A).symm hxd
    rw [map_zero] at he
    have htmul : (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl A).symm (x d) =
        LocalizedModule.mk d (1 : p.asIdeal.primeCompl) :=
      LocalizedModule.equivTensorProduct_symm_apply_tmul_one p.asIdeal.primeCompl d
    exact htmul.symm.trans he
  have hzero : LocalizedModule.mk d (1 : p.asIdeal.primeCompl) =
      LocalizedModule.mk (0 : A) (1 : p.asIdeal.primeCompl) :=
    hloc.trans (LocalizedModule.zero_mk (1 : p.asIdeal.primeCompl)).symm
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hzero
  simp only [one_smul, smul_zero] at hu
  have huI : (u : R) ∈ I := hu
  exact u.2 (hIm huI)

end FiniteLocallyFreeGroupSchemeExponent
