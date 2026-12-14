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

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.Quotient
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free

/-!
# Finite Group Schemes over Fields and Reduced Rings Are Killed by Their Rank

This file proves two theorems from SGA 3, Exp. VIIA:
- `FiniteLocallyFreeGroupSchemeExponent.killed_by_rank.variants.field` (SGA 3, Exp. VIIA, Prop. 8.5):
  every finite group scheme of rank `n` over a field `k` (not assumed commutative) is killed by `n`.
- `FiniteLocallyFreeGroupSchemeExponent.killed_by_rank.variants.reduced_base`
  (SGA 3, Exp. VIIA, Cor. 8.5.2): every finite locally free group scheme of rank `n` over a reduced
  commutative ring `R` is killed by `n`.

## Proof Outline

1. **Base change compatibility**: For any commutative `R`-algebra `S`, the `m`-th convolution power
   of `id` on `S ⊗[R] A` restricts on `1 ⊗ a` to `1 ⊗ ((toConv id_A) ^ m a)`.
2. **Local finite-dimensional commutative Hopf algebras over an algebraically closed field `k`**:
   - *Characteristic 0 (Cartier's theorem)*: If `I := ker ε ≠ ⊥`, picking a nonzero derivation
     `D : B → k` at `ε` and forming the left-invariant derivation `δ = (id ⊗ D) ∘ Δ` yields a unit
     `δ x₀` and `0 = δ (x₀ ^ m) = m x₀ ^ (m - 1) δ x₀`, contradicting minimal nilpotency index `m`.
     Hence `I = ⊥` and `dim_k B = 1`.
   - *Characteristic `p > 0`*:
     - In the convolution ring `WithConv (B →ₗ[k] B)`, `id = 1 + N` with `N(b) ∈ I` gives
       `id ^ p = 1 + N ^ p`, hence `(toConv id) ^ (p ^ r)` maps `I` into `I ^ (p ^ r)`.
     - By strong induction on `dim_k B`, `dim_k B` is a power of `p`: the Frobenius image
       `B₁ = {x ^ p : x ∈ B}` is a local Hopf subalgebra of strictly smaller dimension (when `I ≠ ⊥`),
       and lifting a `k`-basis `x₁, …, xₛ` of `I / (I² + I₁ B)` gives a free `B₁`-basis
       `{∏ xᵢ ^ aᵢ : 0 ≤ aᵢ < p}` of `B` via left-invariant `B₁`-linear derivations `∂ᵢ` with
       `∂ᵢ(xⱼ) = δᵢⱼ`.
     - Since `I ^ (dim_k B) = ⊥`, `dim_k B = p ^ r` immediately gives `(toConv id) ^ (p ^ r) = 1`.
3. **General finite-dimensional commutative Hopf algebra over a field `k`**:
   Base-change to `AlgebraicClosure k`, decompose the Artinian ring `A` into local factors indexed
   by the finite group `G(k) = WithConv (A →ₐ[k] k)` of order `m`, use left translations to see
   all local factors have the same dimension `d` (`n = m * d`), verify `Ideal.span {1 - e₁}` is a
   Hopf ideal with local quotient `A₀` of dimension `d`, and apply Lagrange's theorem on `G(k)` to
   factor `(toConv id_A) ^ m` through `A₀`.
4. **Reduced base ring `R`**: Split the finite projective `R`-module `A` into `Fin k → R`. Any
   nonzero discrepancy `d ∈ A` has a nonzero coordinate `r ∈ R`, which avoids some prime ideal `p`
   since `R` is reduced, hence remains nonzero in `FractionRing (R ⧸ p) ⊗[R] A`, contradicting
   the field case.
-/

@[expose] public section

namespace FiniteLocallyFreeGroupSchemeExponent

open Coalgebra Bialgebra HopfAlgebra WithConv
open scoped TensorProduct

universe u v

/-- The group scheme `Spec A` of a commutative Hopf algebra `A` over `R` is killed by `m` when
the `m`-th convolution power of `AlgHom.id R A` is the convolution unit.

The convolution power of `AlgHom.id R A` is the coordinate map of the pointwise power map
`x ↦ x ^ m`, and `1` is the constant map at the identity section. -/
def IsKilledBy (R : Type u) [CommRing R] (A : Type v) [CommRing A] [HopfAlgebra R A]
    (m : ℕ) : Prop :=
  toConv (AlgHom.id R A) ^ m = 1

/-! ### Section 1: Convolution Power Identities and Base Change -/

section ConvHelpers

private lemma algHom_comp_convPow {R C A B : Type*} [CommRing R]
    [CommRing C] [Bialgebra R C] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (h : A →ₐ[R] B) (f : WithConv (C →ₐ[R] A)) (m : ℕ) :
    h.comp (f ^ m).ofConv = (toConv (h.comp f.ofConv) ^ m).ofConv := by
  induction m with
  | zero =>
    ext c
    simp [AlgHom.convOne_def]
  | succ k ih =>
    rw [pow_succ, pow_succ, AlgHom.comp_convMul_distrib, ih]

private lemma convPow_comp_bialgHom {R B C A : Type*} [CommRing R]
    [CommRing B] [Bialgebra R B] [CommRing C] [Bialgebra R C] [CommRing A] [Algebra R A]
    (f : WithConv (C →ₐ[R] A)) (h : B →ₐc[R] C) (m : ℕ) :
    (f ^ m).ofConv.comp h.toAlgHom = (toConv (f.ofConv.comp h.toAlgHom) ^ m).ofConv := by
  induction m with
  | zero =>
    ext b
    simp [AlgHom.convOne_def]
  | succ k ih =>
    rw [pow_succ, pow_succ, AlgHom.convMul_comp_bialgHom_distrib, ih]

private lemma convPow_apply_baseChange {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [HopfAlgebra R A] (m : ℕ) (a : A) :
    (toConv (AlgHom.id S (S ⊗[R] A)) ^ m).ofConv (1 ⊗ₜ[R] a) =
      1 ⊗ₜ[R] ((toConv (AlgHom.id R A) ^ m).ofConv a) := by
  induction m generalizing a with
  | zero =>
    have h0 : Coalgebra.counit (R := S) ((1 : S) ⊗ₜ[R] a) =
        Coalgebra.counit (R := R) a • (1 : S) := by simp
    simp only [pow_zero, AlgHom.convOne_def, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
      Algebra.ofId_apply, h0, Algebra.algebraMap_eq_smul_one]
    rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      TensorProduct.smul_tmul]
  | succ k ih =>
    rw [pow_succ, pow_succ, AlgHom.convMul_apply, AlgHom.convMul_apply]
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := R) a)
    have hcomul : Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[R] a) =
        ∑ q ∈ s, ((1 : S) ⊗ₜ[R] q.1) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] q.2) := by
      simp [hs, TensorProduct.tmul_sum, map_sum]
    rw [hcomul, hs, map_sum, map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
      AlgHom.id_apply, AlgHom.id_apply, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private lemma isKilledBy_of_baseChange_injective {R S A : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing A] [HopfAlgebra R A] {m : ℕ}
    (hinj : Function.Injective (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)))
    (hkill : IsKilledBy S (S ⊗[R] A) m) : IsKilledBy R A m := by
  apply WithConv.ext
  ext a
  apply hinj
  change 1 ⊗ₜ[R] ((toConv (AlgHom.id R A) ^ m).ofConv a) =
    1 ⊗ₜ[R] ((1 : WithConv (A →ₐ[R] A)).ofConv a)
  rw [← convPow_apply_baseChange (R := R) (S := S) m a]
  have h1 := congrArg (fun f : WithConv ((S ⊗[R] A) →ₐ[S] (S ⊗[R] A)) => f.ofConv (1 ⊗ₜ[R] a)) hkill
  rw [h1]
  have h0 : Coalgebra.counit (R := S) ((1 : S) ⊗ₜ[R] a) =
      Coalgebra.counit (R := R) a • (1 : S) := by simp
  simp only [AlgHom.convOne_def, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
    Algebra.ofId_apply, h0, Algebra.algebraMap_eq_smul_one]
  rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    TensorProduct.smul_tmul]

end ConvHelpers

/-! ### Section 2: Local Finite-Dimensional Commutative Hopf Algebras over Algebraically Closed Fields -/

section LocalHopf

variable {k : Type*} [Field k]

/-- Augmentation ideal `ker ε` of a commutative Hopf algebra over `k`. -/
private def augIdeal (k B : Type*) [Field k] [CommRing B] [HopfAlgebra k B] : Ideal B :=
  RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom

private lemma mem_augIdeal {B : Type*} [CommRing B] [HopfAlgebra k B] {x : B} :
    x ∈ augIdeal k B ↔ Coalgebra.counit (R := k) x = 0 :=
  Iff.rfl

private lemma augIdeal_isMaximal (B : Type*) [CommRing B] [HopfAlgebra k B] :
    (augIdeal k B).IsMaximal := by
  have hsurj : Function.Surjective (Bialgebra.counitAlgHom k B).toRingHom := by
    intro c
    exact ⟨algebraMap k B c, by simp⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

private lemma augIdeal_eq_maximalIdeal (B : Type*) [CommRing B] [HopfAlgebra k B] [IsLocalRing B] :
    augIdeal k B = IsLocalRing.maximalIdeal B :=
  IsLocalRing.eq_maximalIdeal (augIdeal_isMaximal B)

private lemma nontrivial_of_hopfAlgebra (B : Type*) [CommRing B] [HopfAlgebra k B] :
    Nontrivial B := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have hc := congrArg (Coalgebra.counit (R := k)) h
  rw [map_zero, Bialgebra.counit_one] at hc
  exact zero_ne_one hc

private lemma isUnit_of_counit_ne_zero {B : Type*} [CommRing B] [HopfAlgebra k B] [IsLocalRing B]
    {x : B} (hx : Coalgebra.counit (R := k) x ≠ 0) : IsUnit x := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← augIdeal_eq_maximalIdeal (k := k) B, mem_augIdeal (k := k)]
  exact hx

private lemma sub_counit_mem_augIdeal {B : Type*} [CommRing B] [HopfAlgebra k B] (x : B) :
    x - algebraMap k B (Coalgebra.counit (R := k) x) ∈ augIdeal k B := by
  rw [mem_augIdeal, map_sub, Bialgebra.counit_algebraMap, sub_self]

/-- In a local finite-dimensional commutative Hopf algebra `B` over `k`, `I ^ (finrank k B) = ⊥`. -/
private lemma augIdeal_pow_finrank_eq_bot (B : Type*) [CommRing B] [HopfAlgebra k B]
    [Module.Finite k B] [IsLocalRing B] :
    augIdeal k B ^ Module.finrank k B = ⊥ := by
  have : IsArtinianRing B := IsArtinianRing.of_finite k B
  have hnil : IsNilpotent (augIdeal k B) := by
    have hjac : Ideal.jacobson (⊥ : Ideal B) = augIdeal k B := by
      rw [Ideal.jacobson, eq_comm]
      apply le_antisymm
      · refine le_sInf fun M hM => ?_
        rw [augIdeal_eq_maximalIdeal B]
        exact (IsLocalRing.eq_maximalIdeal hM.2).ge
      · exact sInf_le ⟨bot_le, augIdeal_isMaximal B⟩
    rw [← hjac]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨N, hN⟩ := hnil
  have hchain : ∀ j : ℕ, augIdeal k B ^ j = augIdeal k B ^ (j + 1) → augIdeal k B ^ j = ⊥ := by
    intro j heq
    have hstep : ∀ t : ℕ, augIdeal k B ^ j = augIdeal k B ^ (j + t) := by
      intro t
      induction t with
      | zero => simp
      | succ m ih =>
        rw [← Nat.add_assoc, pow_succ, ← ih, ← pow_succ, heq]
    have h1 := hstep N
    rw [pow_add, hN, mul_zero] at h1
    exact h1
  have hdrop : ∀ j : ℕ, augIdeal k B ^ j ≠ ⊥ →
      Module.finrank k ((augIdeal k B ^ j).restrictScalars k) ≤ Module.finrank k B - j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      exact Submodule.finrank_le _
    | succ m ih =>
      intro hne
      have hm_ne : augIdeal k B ^ m ≠ ⊥ := by
        intro hbot
        apply hne
        rw [pow_succ, hbot, Ideal.bot_mul]
      have hle : (augIdeal k B ^ (m + 1)).restrictScalars k ≤ (augIdeal k B ^ m).restrictScalars k :=
        Ideal.pow_le_pow_right (Nat.le_succ m)
      have hne_eq : (augIdeal k B ^ (m + 1)).restrictScalars k ≠ (augIdeal k B ^ m).restrictScalars k := by
        intro hEq
        apply hm_ne
        exact hchain m (Submodule.ext (fun x => by
          have := congrArg (fun S : Submodule k B => x ∈ S) hEq.symm
          exact iff_of_eq this))
      have hlt : Module.finrank k ((augIdeal k B ^ (m + 1)).restrictScalars k) <
          Module.finrank k ((augIdeal k B ^ m).restrictScalars k) :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne_eq)
      have hih := ih hm_ne
      omega
  by_contra hne
  have hle := hdrop (Module.finrank k B) hne
  rw [Nat.sub_self] at hle
  have h0 : Module.finrank k ((augIdeal k B ^ Module.finrank k B).restrictScalars k) = 0 :=
    Nat.eq_zero_of_le_zero hle
  have hbot_sub : (augIdeal k B ^ Module.finrank k B).restrictScalars k = ⊥ :=
    Submodule.finrank_eq_zero.mp h0
  apply hne
  ext x
  have := congrArg (fun S : Submodule k B => x ∈ S) hbot_sub
  simpa using this

private lemma augIdeal_eq_bot_iff_finrank_one (B : Type*) [CommRing B] [HopfAlgebra k B]
    [Module.Finite k B] :
    augIdeal k B = ⊥ ↔ Module.finrank k B = 1 := by
  have hker_dim : Module.finrank k ((augIdeal k B).restrictScalars k) + 1 = Module.finrank k B := by
    have hsurj : Function.Surjective (Bialgebra.counitAlgHom k B).toLinearMap := by
      intro c
      exact ⟨algebraMap k B c, by simp⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker (Bialgebra.counitAlgHom k B).toLinearMap
    have hrange : LinearMap.range (Bialgebra.counitAlgHom k B).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top, Module.finrank_self, add_comm] at h1
    exact h1
  constructor
  · intro hbot
    have hsub : (augIdeal k B).restrictScalars k = ⊥ := by
      ext x; simp [hbot]
    rw [hsub, finrank_bot, zero_add] at hker_dim
    exact hker_dim.symm
  · intro h1
    have h0 : Module.finrank k ((augIdeal k B).restrictScalars k) = 0 := by omega
    have hsub : (augIdeal k B).restrictScalars k = ⊥ := Submodule.finrank_eq_zero.mp h0
    ext x
    have := congrArg (fun S : Submodule k B => x ∈ S) hsub
    simpa using this

/-- Left-invariant derivation `δ = (id ⊗ D) ∘ Δ` induced by a linear functional `D : B →ₗ[k] k`
vanishing on `1` and `I²`. -/
private noncomputable def leftInvDer {B : Type*} [CommRing B] [HopfAlgebra k B]
    (D : B →ₗ[k] k) : B →ₗ[k] B :=
  (TensorProduct.rid k B).toLinearMap ∘ₗ (LinearMap.lTensor B D) ∘ₗ Coalgebra.comul

private lemma counit_leftInvDer {B : Type*} [CommRing B] [HopfAlgebra k B]
    (D : B →ₗ[k] k) (b : B) :
    Coalgebra.counit (R := k) (leftInvDer D b) = D b := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) b)
  have h1 : leftInvDer D b = ∑ p ∈ s, D p.2 • p.1 := by
    simp only [leftInvDer, LinearMap.comp_apply, hs, map_sum, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul]
  have h2 : ∑ p ∈ s, Coalgebra.counit (R := k) p.1 • p.2 = b := by
    have hl := congrArg (TensorProduct.lid k B)
      (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := B)) b)
    simp only [LinearMap.comp_apply, hs, map_sum, LinearMap.rTensor_tmul, TensorProduct.mk_apply,
      TensorProduct.lid_tmul, one_smul] at hl
    exact hl
  rw [h1, map_sum]
  calc ∑ p ∈ s, Coalgebra.counit (R := k) (D p.2 • p.1)
      = ∑ p ∈ s, D p.2 * Coalgebra.counit (R := k) p.1 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [map_smul, smul_eq_mul]
    _ = ∑ p ∈ s, Coalgebra.counit (R := k) p.1 * D p.2 := by
          refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    _ = D (∑ p ∈ s, Coalgebra.counit (R := k) p.1 • p.2) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul]
    _ = D b := by rw [h2]

private lemma functional_leibniz {B : Type*} [CommRing B] [HopfAlgebra k B]
    (D : B →ₗ[k] k) (hD1 : D 1 = 0) (hD2 : ∀ z ∈ augIdeal k B ^ 2, D z = 0) (a b : B) :
    D (a * b) = Coalgebra.counit (R := k) a * D b + D a * Coalgebra.counit (R := k) b := by
  set a' := a - algebraMap k B (Coalgebra.counit (R := k) a)
  set b' := b - algebraMap k B (Coalgebra.counit (R := k) b)
  have ha' : a' ∈ augIdeal k B := sub_counit_mem_augIdeal a
  have hb' : b' ∈ augIdeal k B := sub_counit_mem_augIdeal b
  have hab' : a' * b' ∈ augIdeal k B ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul ha' hb'
  have hdecomp : a * b =
      algebraMap k B (Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) b) +
      Coalgebra.counit (R := k) a • b' +
      Coalgebra.counit (R := k) b • a' +
      a' * b' := by
    simp only [a', b', map_mul, Algebra.smul_def]
    ring
  have hDalg : ∀ c : k, D (algebraMap k B c) = 0 := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hD1, smul_zero]
  have hDa' : D a' = D a := by
    simp only [a', map_sub, hDalg, sub_zero]
  have hDb' : D b' = D b := by
    simp only [b', map_sub, hDalg, sub_zero]
  rw [hdecomp, map_add, map_add, map_add, hDalg, map_smul, map_smul, hD2 _ hab',
    hDa', hDb', smul_eq_mul, smul_eq_mul, zero_add, add_zero, mul_comm (Coalgebra.counit b)]

private lemma leftInvDer_mul {B : Type*} [CommRing B] [HopfAlgebra k B]
    (D : B →ₗ[k] k) (hD1 : D 1 = 0) (hD2 : ∀ z ∈ augIdeal k B ^ 2, D z = 0) (a b : B) :
    leftInvDer D (a * b) = a * leftInvDer D b + leftInvDer D a * b := by
  obtain ⟨s₁, h₁⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) a)
  obtain ⟨s₂, h₂⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) b)
  have hcomul_ab : Coalgebra.comul (R := k) (a * b) =
      ∑ p ∈ s₁, ∑ q ∈ s₂, (p.1 * q.1) ⊗ₜ[k] (p.2 * q.2) := by
    rw [Bialgebra.comul_mul, h₁, h₂, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
  have hA_eq : ∑ p ∈ s₁, Coalgebra.counit (R := k) p.2 • p.1 = a := by
    have hr := congrArg (TensorProduct.rid k B)
      (LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := k) (A := B)) a)
    simp only [LinearMap.comp_apply, h₁, map_sum, LinearMap.lTensor_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply, TensorProduct.rid_tmul, one_smul] at hr
    exact hr
  have hB_eq : ∑ q ∈ s₂, Coalgebra.counit (R := k) q.2 • q.1 = b := by
    have hr := congrArg (TensorProduct.rid k B)
      (LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := k) (A := B)) b)
    simp only [LinearMap.comp_apply, h₂, map_sum, LinearMap.lTensor_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply, TensorProduct.rid_tmul, one_smul] at hr
    exact hr
  have hDa : leftInvDer D a = ∑ p ∈ s₁, D p.2 • p.1 := by
    simp only [leftInvDer, LinearMap.comp_apply, h₁, map_sum, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul]
  have hDb : leftInvDer D b = ∑ q ∈ s₂, D q.2 • q.1 := by
    simp only [leftInvDer, LinearMap.comp_apply, h₂, map_sum, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul]
  have hDab : leftInvDer D (a * b) =
      ∑ p ∈ s₁, ∑ q ∈ s₂, D (p.2 * q.2) • (p.1 * q.1) := by
    simp only [leftInvDer, LinearMap.comp_apply, hcomul_ab, map_sum, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul]
  rw [hDab]
  have hsplit : ∑ p ∈ s₁, ∑ q ∈ s₂, D (p.2 * q.2) • (p.1 * q.1) =
      (∑ p ∈ s₁, ∑ q ∈ s₂, (Coalgebra.counit (R := k) p.2 • p.1) * (D q.2 • q.1)) +
      (∑ p ∈ s₁, ∑ q ∈ s₂, (D p.2 • p.1) * (Coalgebra.counit (R := k) q.2 • q.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [functional_leibniz D hD1 hD2, add_smul, smul_mul_smul_comm, smul_mul_smul_comm]
  rw [hsplit]
  congr 1
  · rw [← hA_eq, hDb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
  · rw [hDa, ← hB_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm

private lemma der_pow {B : Type*} [CommRing B] [Algebra k B] (δ : B →ₗ[k] B)
    (hder : ∀ a b : B, δ (a * b) = a * δ b + δ a * b) (x : B) :
    ∀ m : ℕ, δ (x ^ (m + 1)) = ((m + 1 : ℕ) : B) * x ^ m * δ x
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, hder, der_pow δ hder x m]
    push_cast
    ring

/-- Cartier's theorem in characteristic `0`: every local finite-dimensional commutative Hopf algebra
over a field of characteristic `0` is trivial (`I = ⊥`). -/
private lemma local_charZero_augIdeal_eq_bot (B : Type*) [CommRing B] [HopfAlgebra k B]
    [Module.Finite k B] [IsLocalRing B] [CharZero k] :
    augIdeal k B = ⊥ := by
  classical
  by_contra hne
  have hnil : augIdeal k B ^ Module.finrank k B = ⊥ := augIdeal_pow_finrank_eq_bot B
  have hfin_pos : 0 < Module.finrank k B := Module.finrank_pos
  have hne2 : augIdeal k B ≠ augIdeal k B ^ 2 := by
    intro heq
    have hstep : ∀ t : ℕ, augIdeal k B = augIdeal k B ^ (t + 1) := by
      intro t
      induction t with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ← ih, ← sq]
        exact heq
    have h1 := hstep (Module.finrank k B - 1)
    rw [Nat.sub_add_cancel hfin_pos, hnil] at h1
    exact hne h1
  have hsub2 : augIdeal k B ^ 2 ≤ augIdeal k B := by
    rw [sq]
    exact Ideal.mul_le_left
  obtain ⟨x₀, hx₀I, hx₀not2⟩ : ∃ x₀ ∈ augIdeal k B, x₀ ∉ augIdeal k B ^ 2 := by
    by_contra hall
    push Not at hall
    exact hne2 (le_antisymm hall hsub2)
  -- Build a k-linear functional D : B →ₗ[k] k vanishing on 1 and I^2 with D x₀ = 1
  let Isub : Submodule k B := (augIdeal k B).restrictScalars k
  let I2sub : Submodule k B := (augIdeal k B ^ 2).restrictScalars k
  let Q := Isub ⧸ (I2sub.comap Isub.subtype)
  let q₀ : Q := Submodule.Quotient.mk ⟨x₀, hx₀I⟩
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    exact hx₀not2 h0
  let bQ := Module.Basis.ofVectorSpace k Q
  have hrepr_ne : bQ.repr q₀ ≠ 0 := fun h => hq₀_ne (bQ.repr.injective (by simpa using h))
  obtain ⟨idx, hidx⟩ : ∃ idx, bQ.repr q₀ idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr_ne (Finsupp.ext hall)
  let f₀ : Q →ₗ[k] k :=
    ((bQ.repr q₀ idx)⁻¹ • (Finsupp.lapply idx ∘ₗ bQ.repr.toLinearMap))
  have hf₀_q₀ : f₀ q₀ = 1 := by
    simp only [f₀, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply, smul_eq_mul, inv_mul_cancel₀ hidx]
  let projI : B →ₗ[k] Isub :=
    { toFun := fun b => ⟨b - algebraMap k B (Coalgebra.counit (R := k) b),
        sub_counit_mem_augIdeal b⟩
      map_add' := fun a b => Subtype.ext (by simp [map_add]; ring)
      map_smul' := fun c a => Subtype.ext (by
        change c • a - algebraMap k B (Coalgebra.counit (R := k) (c • a)) =
          c • (a - algebraMap k B (Coalgebra.counit (R := k) a))
        rw [map_smul, smul_eq_mul, map_mul, smul_sub]
        simp only [Algebra.smul_def]) }
  let D : B →ₗ[k] k := f₀ ∘ₗ Submodule.mkQ (I2sub.comap Isub.subtype) ∘ₗ projI
  have hD1 : D 1 = 0 := by
    have : projI 1 = 0 := Subtype.ext (by simp [projI])
    simp [D, this]
  have hD2 : ∀ z ∈ augIdeal k B ^ 2, D z = 0 := by
    intro z hz
    have hzI : z ∈ augIdeal k B := hsub2 hz
    have hproj : projI z = ⟨z, hzI⟩ := Subtype.ext (by simp [projI, mem_augIdeal.mp hzI])
    simp only [D, LinearMap.comp_apply, hproj]
    have hmk : Submodule.mkQ (I2sub.comap Isub.subtype) ⟨z, hzI⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hz
    rw [hmk, map_zero]
  have hDx₀ : D x₀ = 1 := by
    have hproj : projI x₀ = ⟨x₀, hx₀I⟩ := Subtype.ext (by simp [projI, mem_augIdeal.mp hx₀I])
    simp only [D, LinearMap.comp_apply, hproj]
    exact hf₀_q₀
  let δ := leftInvDer D
  have hδ_mul : ∀ a b, δ (a * b) = a * δ b + δ a * b := leftInvDer_mul D hD1 hD2
  have hδx₀_unit : IsUnit (δ x₀) := by
    apply isUnit_of_counit_ne_zero (k := k)
    rw [counit_leftInvDer, hDx₀]
    exact one_ne_zero
  -- Pick minimal m ≥ 1 such that x₀ ^ m = 0
  have hex_nil : ∃ m : ℕ, 0 < m ∧ x₀ ^ m = 0 := by
    refine ⟨Module.finrank k B, hfin_pos, ?_⟩
    have hmem : x₀ ^ Module.finrank k B ∈ augIdeal k B ^ Module.finrank k B :=
      Ideal.pow_mem_pow hx₀I _
    rw [hnil] at hmem
    exact Ideal.mem_bot.mp hmem
  set m := Nat.find hex_nil
  have hm : 0 < m ∧ x₀ ^ m = 0 := Nat.find_spec hex_nil
  have hx₀_ne : x₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hDx₀
    exact zero_ne_one hDx₀
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    rw [hm1, pow_one] at hm
    exact hx₀_ne hm.2
  have hm_pred_ne : x₀ ^ (m - 1) ≠ 0 := by
    intro h0
    exact Nat.find_min hex_nil (by omega : m - 1 < Nat.find hex_nil) ⟨by omega, h0⟩
  have hder0 : δ (x₀ ^ m) = 0 := by rw [hm.2, map_zero]
  have hpow_eq : m = (m - 1) + 1 := by omega
  rw [hpow_eq, der_pow δ hδ_mul x₀ (m - 1)] at hder0
  have hm_unit : IsUnit ((m : k)) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr (by omega))
  have hmB_unit : IsUnit (((m - 1 + 1 : ℕ) : B)) := by
    rw [← hpow_eq]
    have : (m : B) = algebraMap k B (m : k) := by simp
    rw [this]
    exact hm_unit.map (algebraMap k B)
  have hprod_unit : IsUnit (((m - 1 + 1 : ℕ) : B) * δ x₀) := hmB_unit.mul hδx₀_unit
  have hrew : ((m - 1 + 1 : ℕ) : B) * x₀ ^ (m - 1) * δ x₀ =
      (((m - 1 + 1 : ℕ) : B) * δ x₀) * x₀ ^ (m - 1) := by ring
  rw [hrew] at hder0
  exact hm_pred_ne (hprod_unit.mul_right_eq_zero.mp hder0)

/-! #### Characteristic `p > 0`: `p`-th convolution power filtration and Frobenius subalgebra -/

section CharPCase

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

private lemma convPow_prime_mem_augIdeal_pow {B : Type*} [CommRing B] [HopfAlgebra k B]
    (x : B) (hx : x ∈ augIdeal k B) :
    (toConv (AlgHom.id k B) ^ p).ofConv x ∈ augIdeal k B ^ p := by
  have : Nontrivial B := nontrivial_of_hopfAlgebra (k := k) B
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have hcast_all : ∀ (n : ℕ) (b : B), ((n : WithConv (B →ₗ[k] B)).ofConv) b =
      (n : B) * algebraMap k B (Coalgebra.counit (R := k) b) := by
    intro n
    induction n with
    | zero => intro b; simp
    | succ m ih =>
      intro b
      rw [Nat.cast_succ, Nat.cast_succ]
      change ((m : WithConv (B →ₗ[k] B)).ofConv + (1 : WithConv (B →ₗ[k] B)).ofConv) b = _
      rw [LinearMap.add_apply, ih b, LinearMap.convOne_apply]
      ring
  have : CharP (WithConv (B →ₗ[k] B)) p := by
    constructor
    intro n
    constructor
    · intro h
      have h1 := LinearMap.congr_fun (congrArg WithConv.ofConv h) 1
      rw [hcast_all n 1, Bialgebra.counit_one, map_one, mul_one] at h1
      exact (CharP.cast_eq_zero_iff B p n).mp h1
    · intro hdvd
      apply WithConv.ext
      ext b
      rw [hcast_all n b, (CharP.cast_eq_zero_iff B p n).mpr hdvd, zero_mul]
      rfl
  let N : WithConv (B →ₗ[k] B) := toConv LinearMap.id - 1
  have hN_mem : ∀ b : B, N.ofConv b ∈ augIdeal k B := fun b => sub_counit_mem_augIdeal b
  have hN_pow_mem : ∀ m : ℕ, ∀ b : B, (N ^ m).ofConv b ∈ augIdeal k B ^ m := by
    intro m
    induction m with
    | zero =>
      intro b
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ r ih =>
      intro b
      obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) b)
      have happ : ((N ^ r) * N).ofConv b = ∑ q ∈ s, (N ^ r).ofConv q.1 * N.ofConv q.2 := by
        simp [LinearMap.convMul_def, hs, map_sum]
      rw [pow_succ N r, happ, pow_succ]
      exact Ideal.sum_mem _ fun q _ => Ideal.mul_mem_mul (ih q.1) (hN_mem q.2)
  have hid_eq : (toConv (LinearMap.id : B →ₗ[k] B)) = 1 + N := by
    simp [N]
  have hpow_lin : (toConv (LinearMap.id : B →ₗ[k] B) ^ p) = 1 + N ^ p := by
    rw [hid_eq, add_pow_char_of_commute p (Commute.one_left N), one_pow]
  have hlin_eq : (toConv (AlgHom.id k B) ^ p).ofConv x =
      (toConv (LinearMap.id : B →ₗ[k] B) ^ p).ofConv x := by
    have h := AlgHom.toLinearMap_convPow (toConv (AlgHom.id k B)) p
    exact LinearMap.congr_fun (congrArg WithConv.ofConv h) x
  rw [hlin_eq, hpow_lin]
  change (1 : WithConv (B →ₗ[k] B)).ofConv x + (N ^ p).ofConv x ∈ augIdeal k B ^ p
  have h1x : (1 : WithConv (B →ₗ[k] B)).ofConv x = 0 := by
    change algebraMap k B (Coalgebra.counit (R := k) x) = 0
    rw [mem_augIdeal.mp hx, map_zero]
  rw [h1x, zero_add]
  exact hN_pow_mem p x

private lemma convPow_prime_pow_mem_augIdeal_pow {B : Type*} [CommRing B] [HopfAlgebra k B]
    (r : ℕ) : ∀ x ∈ augIdeal k B,
    (toConv (AlgHom.id k B) ^ (p ^ r)).ofConv x ∈ augIdeal k B ^ (p ^ r) := by
  induction r with
  | zero =>
    intro x hx
    simpa using hx
  | succ m ih =>
    intro x hx
    set ψ : B →ₐ[k] B := (toConv (AlgHom.id k B) ^ p).ofConv
    have hcomp : (toConv (AlgHom.id k B) ^ (p ^ (m + 1))).ofConv =
        ψ.comp ((toConv (AlgHom.id k B) ^ (p ^ m)).ofConv) := by
      rw [pow_succ', pow_mul]
      have h1 := algHom_comp_convPow ψ (toConv (AlgHom.id k B)) (p ^ m)
      have h2 : ψ.comp (AlgHom.id k B) = ψ := AlgHom.comp_id ψ
      rw [h2] at h1
      exact h1.symm
    have hψ_pow : ∀ t : ℕ, ∀ z ∈ augIdeal k B ^ t, ψ z ∈ augIdeal k B ^ (p * t) := by
      intro t
      induction t with
      | zero =>
        intro z _
        rw [Nat.mul_zero, pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
      | succ s ihs =>
        intro z hz
        rw [pow_succ] at hz
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro a ha b hb
          rw [map_mul, Nat.mul_succ, pow_add]
          exact Ideal.mul_mem_mul (ihs a ha) (convPow_prime_mem_augIdeal_pow p b hb)
        · intro a b ha hb
          rw [map_add]
          exact Ideal.add_mem _ ha hb
    rw [hcomp, AlgHom.comp_apply]
    have hxm : (toConv (AlgHom.id k B) ^ (p ^ m)).ofConv x ∈ augIdeal k B ^ (p ^ m) := ih x hx
    rw [pow_succ']
    exact hψ_pow (p ^ m) _ hxm

/-- The Frobenius `k`-subalgebra `{x ^ p : x ∈ B}` of a commutative `k`-algebra `B` over an
algebraically closed field `k` of characteristic `p`. -/
private def frobSubalgebra [IsAlgClosed k] (B : Type*) [CommRing B] [HopfAlgebra k B] :
    Subalgebra k B where
  carrier := Set.range (fun x : B => x ^ p)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, mul_pow x y p⟩
  one_mem' := ⟨1, one_pow p⟩
  add_mem' := by
    have : Nontrivial B := nontrivial_of_hopfAlgebra (k := k) B
    have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, add_pow_char x y p⟩
  zero_mem' := ⟨0, zero_pow hp.out.ne_zero⟩
  algebraMap_mem' c := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
    exact ⟨algebraMap k B r, by dsimp; rw [← map_pow, hr]⟩

private lemma frobSubalgebra_local [IsAlgClosed k] (B : Type*) [CommRing B] [HopfAlgebra k B]
    [IsLocalRing B] : IsLocalRing (frobSubalgebra (k := k) p B) := by
  let B₁ := frobSubalgebra (k := k) p B
  have : Nontrivial B₁ := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hunit_iff : ∀ y : B₁, IsUnit y ↔ IsUnit (y.1 : B) := by
    intro y
    constructor
    · intro hy
      exact hy.map B₁.val
    · intro hy
      obtain ⟨x, hx⟩ := y.2
      dsimp only at hx
      have hx_unit : IsUnit x := (isUnit_pow_iff hp.out.ne_zero).mp (hx.symm ▸ hy)
      obtain ⟨u, hu⟩ := hx_unit
      let inv : B₁ := ⟨(u⁻¹ : Bˣ) ^ p, (u⁻¹ : Bˣ), rfl⟩
      refine isUnit_iff_exists_inv.mpr ⟨inv, Subtype.ext ?_⟩
      change y.1 * ((u⁻¹ : Bˣ) : B) ^ p = 1
      rw [← hx, ← mul_pow, ← hu, Units.mul_inv, one_pow]
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb hab
  rw [mem_nonunits_iff, hunit_iff] at ha hb
  rw [hunit_iff] at hab
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hab).elim ha hb

/-- Equip `frobSubalgebra p B` with a `HopfAlgebra k` structure induced from `B`. -/
@[instance_reducible]
private noncomputable def frobHopfAlgebra [IsAlgClosed k] (B : Type*) [CommRing B]
    [HopfAlgebra k B] : HopfAlgebra k (frobSubalgebra (k := k) p B) := by
  let B₁ := frobSubalgebra (k := k) p B
  let ι : B₁ →ₐ[k] B := B₁.val
  have hι_inj : Function.Injective ι.toLinearMap := Subtype.val_injective
  have hι2_inj : Function.Injective (TensorProduct.map ι.toLinearMap ι.toLinearMap) := by
    have h1 : Function.Injective (LinearMap.rTensor B₁ ι.toLinearMap) :=
      Module.Flat.rTensor_preserves_injective_linearMap ι.toLinearMap hι_inj
    have h2 : Function.Injective (LinearMap.lTensor B ι.toLinearMap) :=
      Module.Flat.lTensor_preserves_injective_linearMap ι.toLinearMap hι_inj
    have hcomp : TensorProduct.map ι.toLinearMap ι.toLinearMap =
        LinearMap.lTensor B ι.toLinearMap ∘ₗ LinearMap.rTensor B₁ ι.toLinearMap := by
      ext a b; rfl
    rw [hcomp]
    exact h2.comp h1
  have hι3_inj : Function.Injective
      (TensorProduct.map ι.toLinearMap (TensorProduct.map ι.toLinearMap ι.toLinearMap)) := by
    have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := B₁ ⊗[k] B₁) ι.toLinearMap hι_inj
    have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := B)
      (TensorProduct.map ι.toLinearMap ι.toLinearMap) hι2_inj
    have hcomp : TensorProduct.map ι.toLinearMap (TensorProduct.map ι.toLinearMap ι.toLinearMap) =
        LinearMap.lTensor B (TensorProduct.map ι.toLinearMap ι.toLinearMap) ∘ₗ
          LinearMap.rTensor (B₁ ⊗[k] B₁) ι.toLinearMap := by
      ext a b c; rfl
    rw [hcomp]
    exact h2.comp h1
  have hι3'_inj : Function.Injective
      (TensorProduct.map (TensorProduct.map ι.toLinearMap ι.toLinearMap) ι.toLinearMap) := by
    have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := B₁)
      (TensorProduct.map ι.toLinearMap ι.toLinearMap) hι2_inj
    have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := B ⊗[k] B)
      ι.toLinearMap hι_inj
    have hcomp : TensorProduct.map (TensorProduct.map ι.toLinearMap ι.toLinearMap) ι.toLinearMap =
        LinearMap.lTensor (B ⊗[k] B) ι.toLinearMap ∘ₗ
          LinearMap.rTensor B₁ (TensorProduct.map ι.toLinearMap ι.toLinearMap) := by
      ext a b c; rfl
    rw [hcomp]
    exact h2.comp h1
  -- Pick a k-linear retraction r : B →ₗ[k] B₁ with r ∘ ι = id
  have hex_r : ∃ g : B →ₗ[k] B₁, g.comp ι.toLinearMap = LinearMap.id :=
    ι.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hι_inj)
  let r : B →ₗ[k] B₁ := Classical.choose hex_r
  have hr : r.comp ι.toLinearMap = LinearMap.id := Classical.choose_spec hex_r
  have hNtB : Nontrivial B := nontrivial_of_hopfAlgebra (k := k) B
  have hCharB : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have hNtBB : Nontrivial (B ⊗[k] B) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have hc := congrArg (Algebra.TensorProduct.lift (Bialgebra.counitAlgHom k B)
      (Bialgebra.counitAlgHom k B) (fun _ _ => mul_comm _ _)) h
    rw [map_zero, map_one] at hc
    exact zero_ne_one hc
  have hCharBB : CharP (B ⊗[k] B) p :=
    charP_of_injective_algebraMap (algebraMap k (B ⊗[k] B)).injective p
  -- Δ(B₁) lands in range(ι ⊗ ι)
  have hcomul_range : ∀ y : B₁, ∃ z : B₁ ⊗[k] B₁,
      TensorProduct.map ι.toLinearMap ι.toLinearMap z = Coalgebra.comul (R := k) (ι y) := by
    intro y
    obtain ⟨x, hx⟩ := y.2
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) x)
    refine ⟨∑ q ∈ s, (⟨q.1 ^ p, q.1, rfl⟩ : B₁) ⊗ₜ[k] (⟨q.2 ^ p, q.2, rfl⟩ : B₁), ?_⟩
    have h1 : Coalgebra.comul (R := k) (ι y) = (Coalgebra.comul (R := k) x) ^ p := by
      change (Bialgebra.comulAlgHom k B) y.1 = ((Bialgebra.comulAlgHom k B) x) ^ p
      dsimp only at hx
      rw [← hx, map_pow]
    rw [h1, hs, sum_pow_char]
    simp only [map_sum, TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    change (q.1 ^ p) ⊗ₜ[k] (q.2 ^ p) = (q.1 ⊗ₜ[k] q.2) ^ p
    rw [Algebra.TensorProduct.tmul_pow]
  -- S(B₁) ⊆ B₁
  have hantipode_mem : ∀ y : B₁, HopfAlgebra.antipode k (ι y) ∈ B₁ := by
    intro y
    obtain ⟨x, hx⟩ := y.2
    refine ⟨HopfAlgebra.antipode k x, ?_⟩
    change (HopfAlgebra.antipodeAlgHom k B x) ^ p = HopfAlgebra.antipodeAlgHom k B y.1
    rw [← hx, map_pow]
  let comulLin : B₁ →ₗ[k] B₁ ⊗[k] B₁ :=
    TensorProduct.map r r ∘ₗ Coalgebra.comul ∘ₗ ι.toLinearMap
  have hι2_comul : ∀ y : B₁,
      TensorProduct.map ι.toLinearMap ι.toLinearMap (comulLin y) =
        Coalgebra.comul (R := k) (ι y) := by
    intro y
    obtain ⟨z, hz⟩ := hcomul_range y
    have hrz : TensorProduct.map r r (TensorProduct.map ι.toLinearMap ι.toLinearMap z) = z := by
      have hc : (TensorProduct.map r r ∘ₗ TensorProduct.map ι.toLinearMap ι.toLinearMap) z = z := by
        rw [← TensorProduct.map_comp, hr, TensorProduct.map_id, LinearMap.id_apply]
      exact hc
    change TensorProduct.map ι.toLinearMap ι.toLinearMap
      (TensorProduct.map r r (Coalgebra.comul (R := k) (ι y))) = _
    rw [← hz, hrz]
  let comulHom : B₁ →ₐ[k] B₁ ⊗[k] B₁ :=
    AlgHom.ofLinearMap comulLin
      (hι2_inj (by
        rw [hι2_comul, map_one, Bialgebra.comul_one]
        rfl))
      (fun a b => hι2_inj (by
        rw [hι2_comul, map_mul, Bialgebra.comul_mul]
        have hmul : TensorProduct.map ι.toLinearMap ι.toLinearMap (comulLin a * comulLin b) =
            TensorProduct.map ι.toLinearMap ι.toLinearMap (comulLin a) *
              TensorProduct.map ι.toLinearMap ι.toLinearMap (comulLin b) :=
          map_mul (Algebra.TensorProduct.map ι ι) (comulLin a) (comulLin b)
        rw [hmul, hι2_comul, hι2_comul]))
  let counitHom : B₁ →ₐ[k] k := (Bialgebra.counitAlgHom k B).comp ι
  let hBialg : Bialgebra k B₁ :=
    Bialgebra.ofAlgHom comulHom counitHom
      (by
        ext y
        apply hι3_inj
        have hL : (TensorProduct.map ι.toLinearMap
            (TensorProduct.map ι.toLinearMap ι.toLinearMap))
            (((TensorProduct.assoc k B₁ B₁ B₁).toLinearMap ∘ₗ
              LinearMap.rTensor B₁ comulHom.toLinearMap ∘ₗ comulHom.toLinearMap) y) =
            ((TensorProduct.assoc k B B B).toLinearMap ∘ₗ
              LinearMap.rTensor B Coalgebra.comul ∘ₗ Coalgebra.comul) (ι y) := by
          have hassoc : (TensorProduct.map ι.toLinearMap
              (TensorProduct.map ι.toLinearMap ι.toLinearMap)) ∘ₗ
              (TensorProduct.assoc k B₁ B₁ B₁).toLinearMap =
              (TensorProduct.assoc k B B B).toLinearMap ∘ₗ
                TensorProduct.map (TensorProduct.map ι.toLinearMap ι.toLinearMap) ι.toLinearMap := by
            ext a b c; rfl
          have hr1 : TensorProduct.map (TensorProduct.map ι.toLinearMap ι.toLinearMap) ι.toLinearMap
              (LinearMap.rTensor B₁ comulHom.toLinearMap (comulHom y)) =
              LinearMap.rTensor B Coalgebra.comul
                (TensorProduct.map ι.toLinearMap ι.toLinearMap (comulHom y)) := by
            have hcmp : TensorProduct.map (TensorProduct.map ι.toLinearMap ι.toLinearMap) ι.toLinearMap ∘ₗ
                LinearMap.rTensor B₁ comulHom.toLinearMap =
                LinearMap.rTensor B Coalgebra.comul ∘ₗ
                  TensorProduct.map ι.toLinearMap ι.toLinearMap := by
              refine TensorProduct.ext' fun a b => ?_
              simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
              exact congrArg (· ⊗ₜ[k] ι b) (hι2_comul a)
            exact LinearMap.congr_fun hcmp (comulHom y)
          calc (TensorProduct.map ι.toLinearMap (TensorProduct.map ι.toLinearMap ι.toLinearMap))
                (((TensorProduct.assoc k B₁ B₁ B₁).toLinearMap ∘ₗ
                  LinearMap.rTensor B₁ comulHom.toLinearMap ∘ₗ comulHom.toLinearMap) y)
              = ((TensorProduct.assoc k B B B).toLinearMap ∘ₗ
                  TensorProduct.map (TensorProduct.map ι.toLinearMap ι.toLinearMap) ι.toLinearMap)
                  (LinearMap.rTensor B₁ comulHom.toLinearMap (comulHom y)) :=
                LinearMap.congr_fun hassoc _
            _ = (TensorProduct.assoc k B B B).toLinearMap
                  (LinearMap.rTensor B Coalgebra.comul
                    (TensorProduct.map ι.toLinearMap ι.toLinearMap (comulHom y))) := by
                simp only [LinearMap.comp_apply, hr1]
            _ = _ := by
                simp only [LinearMap.comp_apply]
                exact congrArg (fun z => (TensorProduct.assoc k B B B) (LinearMap.rTensor B Coalgebra.comul z))
                  (hι2_comul y)
        have hR : (TensorProduct.map ι.toLinearMap
            (TensorProduct.map ι.toLinearMap ι.toLinearMap))
            ((LinearMap.lTensor B₁ comulHom.toLinearMap ∘ₗ comulHom.toLinearMap) y) =
            (LinearMap.lTensor B Coalgebra.comul ∘ₗ Coalgebra.comul) (ι y) := by
          have hl1 : TensorProduct.map ι.toLinearMap (TensorProduct.map ι.toLinearMap ι.toLinearMap) ∘ₗ
              LinearMap.lTensor B₁ comulHom.toLinearMap =
              LinearMap.lTensor B Coalgebra.comul ∘ₗ
                TensorProduct.map ι.toLinearMap ι.toLinearMap := by
            refine TensorProduct.ext' fun a b => ?_
            simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
            exact congrArg (ι a ⊗ₜ[k] ·) (hι2_comul b)
          calc _ = (LinearMap.lTensor B Coalgebra.comul ∘ₗ
              TensorProduct.map ι.toLinearMap ι.toLinearMap) (comulHom y) :=
                LinearMap.congr_fun hl1 (comulHom y)
            _ = _ := congrArg (LinearMap.lTensor B Coalgebra.comul) (hι2_comul y)
        change (TensorProduct.map ι.toLinearMap (TensorProduct.map ι.toLinearMap ι.toLinearMap))
            (((TensorProduct.assoc k B₁ B₁ B₁).toLinearMap ∘ₗ
              LinearMap.rTensor B₁ comulHom.toLinearMap ∘ₗ comulHom.toLinearMap) y) =
          (TensorProduct.map ι.toLinearMap (TensorProduct.map ι.toLinearMap ι.toLinearMap))
            ((LinearMap.lTensor B₁ comulHom.toLinearMap ∘ₗ comulHom.toLinearMap) y)
        rw [hL, hR]
        exact LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := B)) (ι y))
      (by
        ext y
        apply (TensorProduct.lid k B₁).injective
        apply hι_inj
        have hL : ι.toLinearMap ((TensorProduct.lid k B₁)
            (((Algebra.TensorProduct.map counitHom (AlgHom.id k B₁)).comp comulHom) y)) =
            (TensorProduct.lid k B)
              ((LinearMap.rTensor B Coalgebra.counit ∘ₗ Coalgebra.comul) (ι y)) := by
          have hcmp : ι.toLinearMap ∘ₗ (TensorProduct.lid k B₁).toLinearMap ∘ₗ
              LinearMap.rTensor B₁ counitHom.toLinearMap =
              (TensorProduct.lid k B).toLinearMap ∘ₗ LinearMap.rTensor B Coalgebra.counit ∘ₗ
                TensorProduct.map ι.toLinearMap ι.toLinearMap := by
            refine TensorProduct.ext' fun a b => ?_
            simp [counitHom]
          change (ι.toLinearMap ∘ₗ (TensorProduct.lid k B₁).toLinearMap ∘ₗ
              LinearMap.rTensor B₁ counitHom.toLinearMap) (comulHom y) = _
          rw [hcmp]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          exact congrArg (fun z => (TensorProduct.lid k B) (LinearMap.rTensor B Coalgebra.counit z))
            (hι2_comul y)
        rw [hL]
        have hB := congrArg (TensorProduct.lid k B)
          (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := B)) (ι y))
        simp at hB ⊢)
      (by
        ext y
        apply (TensorProduct.rid k B₁).injective
        apply hι_inj
        have hL : ι.toLinearMap ((TensorProduct.rid k B₁)
            (((Algebra.TensorProduct.map (AlgHom.id k B₁) counitHom).comp comulHom) y)) =
            (TensorProduct.rid k B)
              ((LinearMap.lTensor B Coalgebra.counit ∘ₗ Coalgebra.comul) (ι y)) := by
          have hcmp : ι.toLinearMap ∘ₗ (TensorProduct.rid k B₁).toLinearMap ∘ₗ
              LinearMap.lTensor B₁ counitHom.toLinearMap =
              (TensorProduct.rid k B).toLinearMap ∘ₗ LinearMap.lTensor B Coalgebra.counit ∘ₗ
                TensorProduct.map ι.toLinearMap ι.toLinearMap := by
            refine TensorProduct.ext' fun a b => ?_
            simp [counitHom]
          change (ι.toLinearMap ∘ₗ (TensorProduct.rid k B₁).toLinearMap ∘ₗ
              LinearMap.lTensor B₁ counitHom.toLinearMap) (comulHom y) = _
          rw [hcmp]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          exact congrArg (fun z => (TensorProduct.rid k B) (LinearMap.lTensor B Coalgebra.counit z))
            (hι2_comul y)
        rw [hL]
        have hB := congrArg (TensorProduct.rid k B)
          (LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := k) (A := B)) (ι y))
        simp at hB ⊢)
  let S_lin : B₁ →ₗ[k] B₁ :=
    { toFun := fun y => ⟨HopfAlgebra.antipode k (ι y), hantipode_mem y⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun c a => Subtype.ext (by simp) }
  exact
    { toBialgebra := hBialg
      antipode := S_lin
      mul_antipode_rTensor_comul := by
        ext y
        have hcmp : ι.toLinearMap ∘ₗ LinearMap.mul' k B₁ ∘ₗ LinearMap.rTensor B₁ S_lin =
            LinearMap.mul' k B ∘ₗ LinearMap.rTensor B (HopfAlgebra.antipode k) ∘ₗ
              TensorProduct.map ι.toLinearMap ι.toLinearMap := by
          refine TensorProduct.ext' fun a b => ?_
          simp [S_lin]
          rfl
        change (ι.toLinearMap ∘ₗ LinearMap.mul' k B₁ ∘ₗ LinearMap.rTensor B₁ S_lin) (comulHom y) = _
        rw [hcmp, LinearMap.comp_apply, LinearMap.comp_apply]
        have hc : TensorProduct.map ι.toLinearMap ι.toLinearMap (comulHom y) =
            Coalgebra.comul (R := k) (ι y) := hι2_comul y
        rw [hc]
        exact LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := B)) (ι y)
      mul_antipode_lTensor_comul := by
        ext y
        have hcmp : ι.toLinearMap ∘ₗ LinearMap.mul' k B₁ ∘ₗ LinearMap.lTensor B₁ S_lin =
            LinearMap.mul' k B ∘ₗ LinearMap.lTensor B (HopfAlgebra.antipode k) ∘ₗ
              TensorProduct.map ι.toLinearMap ι.toLinearMap := by
          refine TensorProduct.ext' fun a b => ?_
          simp [S_lin]
          rfl
        change (ι.toLinearMap ∘ₗ LinearMap.mul' k B₁ ∘ₗ LinearMap.lTensor B₁ S_lin) (comulHom y) = _
        rw [hcmp, LinearMap.comp_apply, LinearMap.comp_apply]
        have hc : TensorProduct.map ι.toLinearMap ι.toLinearMap (comulHom y) =
            Coalgebra.comul (R := k) (ι y) := hι2_comul y
        rw [hc]
        exact LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := B)) (ι y) }

/-- Iterated differentiation operator `dOp₀^{a₀} ∘ … ∘ dOp_{t-1}^{a_{t-1}}`. -/
private noncomputable def diffPrefix {B : Type*} [CommRing B] [Algebra k B] {s : ℕ}
    (dOp : Fin s → (B →ₗ[k] B)) (a : Fin s → ℕ) : (t : ℕ) → t ≤ s → (B →ₗ[k] B)
  | 0, _ => LinearMap.id
  | t + 1, ht => ((dOp ⟨t, ht⟩) ^ (a ⟨t, ht⟩)) ∘ₗ diffPrefix dOp a t (Nat.le_of_succ_le ht)

private lemma diffPrefix_map_mul_left {B : Type*} [CommRing B] [Algebra k B] {s : ℕ}
    (dOp : Fin s → (B →ₗ[k] B)) (a : Fin s → ℕ) {c : B}
    (hc : ∀ i (b : B), dOp i (c * b) = c * dOp i b) :
    ∀ (t : ℕ) (ht : t ≤ s) (b : B),
      diffPrefix dOp a t ht (c * b) = c * diffPrefix dOp a t ht b
  | 0, _, _ => rfl
  | t + 1, ht, b => by
    simp only [diffPrefix, LinearMap.comp_apply]
    rw [diffPrefix_map_mul_left dOp a hc t (Nat.le_of_succ_le ht) b]
    have hpow : ∀ m (y : B), ((dOp ⟨t, ht⟩) ^ m) (c * y) = c * ((dOp ⟨t, ht⟩) ^ m) y := by
      intro m
      induction m with
      | zero => intro y; rfl
      | succ m ih =>
        intro y
        rw [pow_succ', Module.End.mul_apply, ih, hc, Module.End.mul_apply]
    exact hpow _ _

private lemma der_pow_self {B : Type*} [CommRing B] [Algebra k B]
    (δ : B →ₗ[k] B) (hder : ∀ a b : B, δ (a * b) = a * δ b + δ a * b) {x : B} (hx : δ x = 1) :
    ∀ m n : ℕ, (δ ^ m) (x ^ n) =
      if n < m then 0 else ((Nat.descFactorial n m : ℕ) : B) * x ^ (n - m) := by
  intro m
  induction m with
  | zero =>
    intro n
    simp
  | succ m ih =>
    intro n
    rw [pow_succ', Module.End.mul_apply, ih]
    split_ifs with h1 h2 h3
    · rw [map_zero]
    · omega
    · have hnm : n = m := by omega
      subst hnm
      simp only [Nat.sub_self, pow_zero, mul_one]
      have hconst : δ ((Nat.descFactorial n n : ℕ) : B) = 0 := by
        have h1 : ((Nat.descFactorial n n : ℕ) : B) = algebraMap k B (Nat.descFactorial n n : k) := by
          simp
        rw [h1, Algebra.algebraMap_eq_smul_one, map_smul]
        have hδ1 : δ 1 = 0 := by
          have := hder 1 1
          simp only [mul_one, one_mul] at this
          have h0 : δ 1 + δ 1 - δ 1 = δ 1 - δ 1 := congrArg (· - δ 1) this.symm
          simpa using h0
        rw [hδ1, smul_zero]
      exact hconst
    · have hge : m + 1 ≤ n := by omega
      have hpos : n - m = (n - (m + 1)) + 1 := by omega
      have hconst : ∀ r : ℕ, δ ((r : B) * x ^ (n - m)) = (r : B) * δ (x ^ (n - m)) := by
        intro r
        have : (r : B) * x ^ (n - m) = (r : k) • x ^ (n - m) := by
          rw [Algebra.smul_def]; simp
        rw [this, map_smul, Algebra.smul_def]; simp
      rw [hconst, hpos, der_pow δ hder x (n - (m + 1)), hx, mul_one]
      have hdesc : Nat.descFactorial n (m + 1) = Nat.descFactorial n m * (n - m) := by
        rw [Nat.descFactorial_succ, mul_comm]
      rw [hdesc, hpos]
      push_cast
      ring

private lemma der_iter_mul_const {B : Type*} [CommRing B] [Algebra k B]
    (δ : B →ₗ[k] B) (hder : ∀ a b : B, δ (a * b) = a * δ b + δ a * b) {y : B} (hy : δ y = 0) :
    ∀ m (b : B), (δ ^ m) (b * y) = ((δ ^ m) b) * y := by
  intro m
  induction m with
  | zero => intro b; rfl
  | succ m ih =>
    intro b
    rw [pow_succ', Module.End.mul_apply, ih, hder, hy, mul_zero, zero_add, Module.End.mul_apply]

private lemma der_prod_zero {B : Type*} [CommRing B] [Algebra k B] {ι : Type*}
    (δ : B →ₗ[k] B) (hder : ∀ a b : B, δ (a * b) = a * δ b + δ a * b)
    (S : Finset ι) (f : ι → B) (hf : ∀ i ∈ S, δ (f i) = 0) :
    δ (∏ i ∈ S, f i) = 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    have h := hder 1 1
    simp only [mul_one, one_mul] at h
    have h0 : δ 1 + δ 1 - δ 1 = δ 1 - δ 1 := congrArg (· - δ 1) h.symm
    simpa using h0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hder, hf a (Finset.mem_insert_self a s),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    ring

private lemma diffPrefix_prod {B : Type*} [CommRing B] [Algebra k B] {s : ℕ}
    (dOp : Fin s → (B →ₗ[k] B)) (x : Fin s → B)
    (hder : ∀ i (a b : B), dOp i (a * b) = a * dOp i b + dOp i a * b)
    (hδ : ∀ i j : Fin s, dOp i (x j) = if i = j then 1 else 0)
    (a b : Fin s → ℕ) :
    ∀ (t : ℕ) (ht : t ≤ s),
      diffPrefix dOp a t ht (∏ j : Fin s, x j ^ b j) =
        if ∃ j : Fin s, j.1 < t ∧ b j < a j then 0
        else (∏ j ∈ Finset.univ.filter (fun j : Fin s => j.1 < t),
          ((Nat.descFactorial (b j) (a j) : ℕ) : B)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin s => t ≤ j.1), x j ^ b j) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin s => j.1 < t), x j ^ (b j - a j)) := by
  intro t
  induction t with
  | zero =>
    intro ht
    simp [diffPrefix]
  | succ t ih =>
    intro ht
    have ht' : t ≤ s := Nat.le_of_succ_le ht
    let idx : Fin s := ⟨t, ht⟩
    simp only [diffPrefix, LinearMap.comp_apply, ih ht']
    by_cases hprev : ∃ j : Fin s, j.1 < t ∧ b j < a j
    · have hnow : ∃ j : Fin s, j.1 < t + 1 ∧ b j < a j := by
        obtain ⟨j, hj1, hj2⟩ := hprev
        exact ⟨j, Nat.lt_succ_of_lt hj1, hj2⟩
      simp only [hprev, hnow, ↓reduceIte, map_zero]
    · simp only [hprev, ↓reduceIte]
      let S_lt := Finset.univ.filter (fun j : Fin s => j.1 < t)
      let S_ge := Finset.univ.filter (fun j : Fin s => t ≤ j.1)
      let S_gt := Finset.univ.filter (fun j : Fin s => t + 1 ≤ j.1)
      have hidx_mem : idx ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl t⟩
      have hS_ge_eq : S_ge.erase idx = S_gt := by
        ext j
        simp only [S_ge, S_gt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_eq, Fin.ext_iff]
        change (j.1 ≠ t ∧ t ≤ j.1) ↔ t + 1 ≤ j.1
        omega
      have hprod_split : ∏ j ∈ S_ge, x j ^ b j = x idx ^ b idx * ∏ j ∈ S_gt, x j ^ b j := by
        rw [← hS_ge_eq, ← Finset.mul_prod_erase S_ge (fun j => x j ^ b j) hidx_mem]
      have hzero_other : ∀ j : Fin s, j ≠ idx → ∀ n : ℕ, dOp idx (x j ^ n) = 0 := by
        intro j hji n
        cases n with
        | zero =>
          have h := hder idx 1 1
          simp only [mul_one, one_mul] at h
          have h0 : dOp idx 1 + dOp idx 1 - dOp idx 1 = dOp idx 1 - dOp idx 1 :=
            congrArg (· - dOp idx 1) h.symm
          simpa using h0
        | succ m =>
          rw [der_pow (dOp idx) (hder idx) (x j) m, hδ idx j]
          simp [hji.symm]
      let C_other : B :=
        (∏ j ∈ S_lt, ((Nat.descFactorial (b j) (a j) : ℕ) : B)) *
        (∏ j ∈ S_gt, x j ^ b j) *
        (∏ j ∈ S_lt, x j ^ (b j - a j))
      have hdOp_C : dOp idx C_other = 0 := by
        have h1 : dOp idx (∏ j ∈ S_lt, ((Nat.descFactorial (b j) (a j) : ℕ) : B)) = 0 := by
          apply der_prod_zero (dOp idx) (hder idx)
          intro j _
          have hnat : ((Nat.descFactorial (b j) (a j) : ℕ) : B) =
              algebraMap k B (Nat.descFactorial (b j) (a j) : k) := by simp
          rw [hnat, Algebra.algebraMap_eq_smul_one, map_smul]
          have h1' := hder idx 1 1
          simp only [mul_one, one_mul] at h1'
          have h0 : dOp idx 1 + dOp idx 1 - dOp idx 1 = dOp idx 1 - dOp idx 1 :=
            congrArg (· - dOp idx 1) h1'.symm
          have hδ1 : dOp idx 1 = 0 := by simpa using h0
          rw [hδ1, smul_zero]
        have h2 : dOp idx (∏ j ∈ S_gt, x j ^ b j) = 0 := by
          apply der_prod_zero (dOp idx) (hder idx)
          intro j hj
          have hne : j ≠ idx := by
            intro heq; subst heq
            have := (Finset.mem_filter.mp hj).2
            dsimp [idx] at this
            omega
          exact hzero_other j hne (b j)
        have h3 : dOp idx (∏ j ∈ S_lt, x j ^ (b j - a j)) = 0 := by
          apply der_prod_zero (dOp idx) (hder idx)
          intro j hj
          have hne : j ≠ idx := by
            intro heq; subst heq
            have := (Finset.mem_filter.mp hj).2
            dsimp [idx] at this
            omega
          exact hzero_other j hne (b j - a j)
        simp only [C_other, hder idx, h1, h2, h3]
        ring
      have hrew : (∏ j ∈ S_lt, ((Nat.descFactorial (b j) (a j) : ℕ) : B)) *
          (∏ j ∈ S_ge, x j ^ b j) * (∏ j ∈ S_lt, x j ^ (b j - a j)) =
          (x idx ^ b idx) * C_other := by
        rw [hprod_split]
        dsimp only [C_other]
        ring
      rw [hrew, der_iter_mul_const (dOp idx) (hder idx) hdOp_C,
        der_pow_self (dOp idx) (hder idx) (by simp [hδ])]
      by_cases hcur : b idx < a idx
      · have hnow : ∃ j : Fin s, j.1 < t + 1 ∧ b j < a j := ⟨idx, Nat.lt_succ_self t, hcur⟩
        change (if b idx < a idx then 0 else _) * C_other = if ∃ j : Fin s, j.1 < t + 1 ∧ b j < a j then 0 else _
        simp only [hcur, hnow, ↓reduceIte, zero_mul]
      · have hnotnow : ¬ ∃ j : Fin s, j.1 < t + 1 ∧ b j < a j := by
          rintro ⟨j, hj1, hj2⟩
          by_cases hjt : j.1 < t
          · exact hprev ⟨j, hjt, hj2⟩
          · have hjeq : j = idx := Fin.ext (by dsimp [idx]; omega)
            subst hjeq
            exact hcur hj2
        change (if b idx < a idx then 0 else _) * C_other = if ∃ j : Fin s, j.1 < t + 1 ∧ b j < a j then 0 else _
        simp only [hcur, hnotnow, ↓reduceIte]
        have hS_lt_succ : Finset.univ.filter (fun j : Fin s => j.1 < t + 1) =
            insert idx S_lt := by
          ext j
          simp only [S_lt, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
            idx, Fin.ext_iff]
          omega
        have hidx_notMem : idx ∉ S_lt := by
          simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, idx]
          omega
        rw [hS_lt_succ, Finset.prod_insert hidx_notMem, Finset.prod_insert hidx_notMem]
        dsimp only [C_other, S_gt]
        ring

/-- Every local finite-dimensional commutative Hopf algebra over an algebraically closed field of
characteristic `p > 0` has dimension a power of `p`. -/
private lemma local_charP_finrank_eq_prime_pow [IsAlgClosed k] :
    ∀ (d : ℕ) (B : Type v) [CommRing B] [HopfAlgebra k B] [Module.Finite k B] [IsLocalRing B],
      Module.finrank k B = d → ∃ r : ℕ, d = p ^ r := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro B _ _ _ _ hd
    by_cases hIbot : augIdeal k B = ⊥
    · have hd1 : d = 1 := hd ▸ (augIdeal_eq_bot_iff_finrank_one B).mp hIbot
      exact ⟨0, by rw [hd1, pow_zero]⟩
    · let B₁ := frobSubalgebra (k := k) p B
      let _ : HopfAlgebra k B₁ := frobHopfAlgebra p B
      have hB₁_loc : IsLocalRing B₁ := frobSubalgebra_local p B
      have hB₁_fin : Module.Finite k B₁ :=
        Module.Finite.of_injective B₁.val.toLinearMap Subtype.val_injective
      have hCharB : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
      -- Prove finrank k B₁ < d (otherwise B₁ = ⊤ implies Frobenius is surjective, contradicting I ≠ ⊥)
      have hB₁_lt : Module.finrank k B₁ < d := by
        rw [← hd]
        have hle : Module.finrank k B₁ ≤ Module.finrank k B := Submodule.finrank_le B₁.toSubmodule
        refine lt_of_le_of_ne hle ?_
        intro heq
        have htop : B₁.toSubmodule = ⊤ :=
          Submodule.eq_top_of_finrank_eq heq
        have hsurj : ∀ y : B, ∃ x : B, x ^ p = y := by
          intro y
          have hy : y ∈ B₁.toSubmodule := htop.symm ▸ Submodule.mem_top
          exact hy
        have hiter : ∀ t (y : B), ∃ x : B, x ^ (p ^ t) = y := by
          intro t
          induction t with
          | zero => intro y; exact ⟨y, by simp⟩
          | succ m ihm =>
            intro y
            obtain ⟨z, hz⟩ := ihm y
            obtain ⟨x, hx⟩ := hsurj z
            exact ⟨x, by rw [pow_succ', pow_mul, hx, hz]⟩
        apply hIbot
        rw [eq_bot_iff]
        intro y hyI
        obtain ⟨x, hx⟩ := hiter d y
        have hxI : x ∈ augIdeal k B := by
          rw [mem_augIdeal]
          have h0 : (Coalgebra.counit (R := k) x) ^ (p ^ d) = 0 := by
            change ((Bialgebra.counitAlgHom k B) x) ^ (p ^ d) = 0
            rw [← map_pow, hx]
            exact mem_augIdeal.mp hyI
          exact eq_zero_of_pow_eq_zero h0
        have hd_le : d ≤ p ^ d := by
          have hp2 : 2 ≤ p := hp.out.two_le
          calc d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
            _ ≤ p ^ d := Nat.pow_le_pow_left hp2 d
        have hnil : augIdeal k B ^ d = ⊥ := hd ▸ augIdeal_pow_finrank_eq_bot B
        have hy0 : y = 0 := by
          have hmem : x ^ (p ^ d) ∈ augIdeal k B ^ d :=
            Ideal.pow_le_pow_right hd_le (Ideal.pow_mem_pow hxI (p ^ d))
          rw [hx, hnil] at hmem
          exact Ideal.mem_bot.mp hmem
        exact Ideal.mem_bot.mpr hy0
      -- By strong induction, finrank k B₁ = p ^ r'
      obtain ⟨r', hr'⟩ := ih (Module.finrank k B₁) hB₁_lt B₁ rfl
      -- Lift a k-basis of I / (I^2 + I₁ B) to x : Fin s → B
      let I : Ideal B := augIdeal k B
      let I₁ : Ideal B₁ := augIdeal k B₁
      let J : Ideal B := Ideal.span (B₁.val '' (I₁ : Set B₁))
      have hJ_le_I : J ≤ I := by
        rw [Ideal.span_le]
        rintro _ ⟨a, ha, rfl⟩
        exact ha
      have hI2J_le_I : I ^ 2 + J ≤ I := sup_le (by rw [sq]; exact Ideal.mul_le_left) hJ_le_I
      let Isub : Submodule k B := I.restrictScalars k
      let Ksub : Submodule k B := (I ^ 2 + J).restrictScalars k
      let Q := Isub ⧸ (Ksub.comap Isub.subtype)
      let s := Module.finrank k Q
      let bQ : Module.Basis (Fin s) k Q := Module.finBasis k Q
      have hlift : ∀ i : Fin s, ∃ y : Isub, Submodule.mkQ (Ksub.comap Isub.subtype) y = bQ i :=
        fun i => Submodule.Quotient.mk_surjective _ (bQ i)
      let xSub : Fin s → Isub := fun i => Classical.choose (hlift i)
      let x : Fin s → B := fun i => (xSub i).1
      have hxI : ∀ i : Fin s, x i ∈ I := fun i => (xSub i).2
      have hxQ : ∀ i : Fin s, Submodule.mkQ (Ksub.comap Isub.subtype) (xSub i) = bQ i :=
        fun i => Classical.choose_spec (hlift i)
      -- Monomials ∏ i, x i ^ (a i) indexed by Fin s → Fin p
      let mon : (Fin s → Fin p) → B := fun a => ∏ i : Fin s, x i ^ (a i : ℕ)
      -- Part 1: Spanning over B₁
      let M : Submodule B₁ B := Submodule.span B₁ (Set.range mon)
      have h1_mem_M : (1 : B) ∈ M := by
        apply Submodule.subset_span
        refine ⟨fun _ => ⟨0, hp.out.pos⟩, ?_⟩
        simp [mon]
      have hxi_mem_M : ∀ i : Fin s, x i ∈ M := by
        intro i
        apply Submodule.subset_span
        let e : Fin s → Fin p := fun j => if j = i then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩
        refine ⟨e, ?_⟩
        dsimp only [mon, e]
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hM_mul : ∀ u ∈ M, ∀ v ∈ M, u * v ∈ M := by
        intro u hu v hv
        refine Submodule.span_induction (p := fun u _ => u * v ∈ M) ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨a, rfl⟩
          refine Submodule.span_induction (p := fun v _ => mon a * v ∈ M) ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨b, rfl⟩
            let q : Fin s → ℕ := fun i => ((a i : ℕ) + (b i : ℕ)) / p
            let r : Fin s → Fin p := fun i => ⟨((a i : ℕ) + (b i : ℕ)) % p, Nat.mod_lt _ hp.out.pos⟩
            let c : B₁ := ⟨∏ i : Fin s, (x i ^ q i) ^ p, ∏ i : Fin s, x i ^ q i, by
              rw [Finset.prod_pow]⟩
            have hprod : mon a * mon b = c • mon r := by
              change (∏ i : Fin s, x i ^ (a i : ℕ)) * (∏ i : Fin s, x i ^ (b i : ℕ)) =
                (∏ i : Fin s, (x i ^ q i) ^ p) * (∏ i : Fin s, x i ^ (r i : ℕ))
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [← pow_add, ← pow_mul, ← pow_add]
              congr 1
              dsimp only [q, r]
              rw [mul_comm, Nat.div_add_mod]
            rw [hprod]
            exact M.smul_mem c (Submodule.subset_span ⟨r, rfl⟩)
          · rw [mul_zero]; exact M.zero_mem
          · intro v₁ v₂ _ _ h₁ h₂; rw [mul_add]; exact M.add_mem h₁ h₂
          · intro c v₁ _ h₁
            change mon a * (c.1 * v₁) ∈ M
            have : mon a * (c.1 * v₁) = c • (mon a * v₁) := by
              change mon a * (c.1 * v₁) = c.1 * (mon a * v₁); ring
            rw [this]
            exact M.smul_mem c h₁
        · rw [zero_mul]; exact M.zero_mem
        · intro u₁ u₂ _ _ h₁ h₂; rw [add_mul]; exact M.add_mem h₁ h₂
        · intro c u₁ _ h₁
          change (c.1 * u₁) * v ∈ M
          have : (c.1 * u₁) * v = c • (u₁ * v) := by
            change (c.1 * u₁) * v = c.1 * (u₁ * v); ring
          rw [this]
          exact M.smul_mem c h₁
      have hM_step1 : ∀ y ∈ I, ∃ m ∈ M, m ∈ I ∧ y - m ∈ I ^ 2 := by
        intro y hy
        let qy : Q := Submodule.mkQ (Ksub.comap Isub.subtype) ⟨y, hy⟩
        let m₀ : B := ∑ i : Fin s, (bQ.repr qy i) • x i
        have hm₀M : m₀ ∈ M := by
          refine M.sum_mem fun i _ => ?_
          have hsmul : (bQ.repr qy i) • x i =
              (algebraMap k B₁ (bQ.repr qy i)) • x i := by
            change (bQ.repr qy i) • x i = (algebraMap k B (bQ.repr qy i)) * x i
            rw [Algebra.smul_def]
          rw [hsmul]
          exact M.smul_mem _ (hxi_mem_M i)
        have hm₀I : m₀ ∈ I := I.sum_mem fun i _ => by
          rw [Algebra.smul_def]
          exact I.mul_mem_left _ (hxI i)
        have hdiff_mem : y - m₀ ∈ I ^ 2 + J := by
          have hqeq : Submodule.mkQ (Ksub.comap Isub.subtype) ⟨y - m₀, I.sub_mem hy hm₀I⟩ = 0 := by
            have hsub : (⟨y - m₀, I.sub_mem hy hm₀I⟩ : Isub) =
                ⟨y, hy⟩ - ∑ i : Fin s, (bQ.repr qy i) • xSub i := by
              apply Subtype.ext
              simp only [AddSubgroupClass.coe_sub, Submodule.coe_sum, SetLike.val_smul, m₀, x]
            rw [hsub, map_sub, map_sum]
            simp only [map_smul, hxQ]
            rw [Module.Basis.sum_repr bQ qy, sub_self]
          exact (Submodule.Quotient.mk_eq_zero (Ksub.comap Isub.subtype)).mp hqeq
        rw [Submodule.add_eq_sup, Submodule.mem_sup] at hdiff_mem
        obtain ⟨u, huI2, w, hwJ, huw⟩ := hdiff_mem
        -- Decompose w ∈ J = span (I₁) into m₁ ∈ M ∩ I plus I²
        have hw_split : ∃ m₁ ∈ M, m₁ ∈ I ∧ w - m₁ ∈ I ^ 2 := by
          refine Submodule.span_induction (p := fun w _ => ∃ m₁ ∈ M, m₁ ∈ I ∧ w - m₁ ∈ I ^ 2)
            ?_ ?_ ?_ ?_ hwJ
          · rintro _ ⟨a, ha, rfl⟩
            refine ⟨a.1, ?_, ha, by simp⟩
            have : (a.1 : B) = a • (1 : B) := by change a.1 = a.1 * 1; rw [mul_one]
            rw [this]
            exact M.smul_mem a h1_mem_M
          · exact ⟨0, M.zero_mem, I.zero_mem, by simp⟩
          · rintro w₁ w₂ _ _ ⟨m₁, hm₁M, hm₁I, h₁⟩ ⟨m₂, hm₂M, hm₂I, h₂⟩
            refine ⟨m₁ + m₂, M.add_mem hm₁M hm₂M, I.add_mem hm₁I hm₂I, ?_⟩
            have : w₁ + w₂ - (m₁ + m₂) = (w₁ - m₁) + (w₂ - m₂) := by ring
            rw [this]
            exact Ideal.add_mem _ h₁ h₂
          · rintro r w₁ _ ⟨m₁, hm₁M, hm₁I, h₁⟩
            let c := Coalgebra.counit (R := k) r
            let r' := r - algebraMap k B c
            have hr'I : r' ∈ I := sub_counit_mem_augIdeal r
            have hc_smul : c • m₁ ∈ M := by
              have : c • m₁ = (algebraMap k B₁ c) • m₁ := by
                change c • m₁ = (algebraMap k B c) * m₁; rw [Algebra.smul_def]
              rw [this]
              exact M.smul_mem _ hm₁M
            refine ⟨c • m₁, hc_smul, by rw [Algebra.smul_def]; exact I.mul_mem_left _ hm₁I, ?_⟩
            have hdecomp : r * w₁ - c • m₁ = r * (w₁ - m₁) + r' * m₁ := by
              simp only [r', Algebra.smul_def]
              ring
            change r * w₁ - c • m₁ ∈ I ^ 2
            rw [hdecomp]
            exact Ideal.add_mem _ (Ideal.mul_mem_left _ r h₁) (by rw [sq]; exact Ideal.mul_mem_mul hr'I hm₁I)
        obtain ⟨m₁, hm₁M, hm₁I, hw1⟩ := hw_split
        refine ⟨m₀ + m₁, M.add_mem hm₀M hm₁M, I.add_mem hm₀I hm₁I, ?_⟩
        have heq : y - (m₀ + m₁) = u + (w - m₁) := by
          have : y - m₀ = u + w := huw.symm
          linear_combination this
        rw [heq]
        exact Ideal.add_mem _ huI2 hw1
      have hM_step_pow : ∀ t : ℕ, 1 ≤ t → ∀ z ∈ I ^ t, ∃ m ∈ M, z - m ∈ I ^ (t + 1) := by
        intro t ht
        induction t with
        | zero => omega
        | succ t ih =>
          by_cases ht0 : t = 0
          · subst ht0
            intro z hz
            rw [pow_one] at hz
            obtain ⟨m, hmM, _, hm2⟩ := hM_step1 z hz
            exact ⟨m, hmM, hm2⟩
          · intro z hz
            rw [pow_succ'] at hz
            refine Submodule.mul_induction_on hz ?_ ?_
            · intro u hu v hv
              obtain ⟨m₁, hm₁M, hm₁I, hm₁2⟩ := hM_step1 u hu
              obtain ⟨m₂, hm₂M, hm₂t⟩ := ih (by omega) v hv
              refine ⟨m₁ * m₂, hM_mul m₁ hm₁M m₂ hm₂M, ?_⟩
              have heq : u * v - m₁ * m₂ = (u - m₁) * v + m₁ * (v - m₂) := by ring
              rw [heq]
              have h1 : (u - m₁) * v ∈ I ^ (t + 2) := by
                have : t + 2 = 2 + t := by omega
                rw [this, pow_add]
                exact Ideal.mul_mem_mul hm₁2 hv
              have h2 : m₁ * (v - m₂) ∈ I ^ (t + 2) := by
                rw [pow_succ']
                exact Ideal.mul_mem_mul hm₁I hm₂t
              exact Ideal.add_mem _ h1 h2
            · intro a b ⟨m₁, hm₁M, h₁⟩ ⟨m₂, hm₂M, h₂⟩
              refine ⟨m₁ + m₂, M.add_mem hm₁M hm₂M, ?_⟩
              have : a + b - (m₁ + m₂) = (a - m₁) + (b - m₂) := by ring
              rw [this]
              exact Ideal.add_mem _ h₁ h₂
      have hM_iter : ∀ t : ℕ, ∀ y ∈ I, ∃ m ∈ M, y - m ∈ I ^ (t + 1) := by
        intro t
        induction t with
        | zero =>
          intro y hy
          exact ⟨0, M.zero_mem, by simpa [pow_one] using hy⟩
        | succ t ih =>
          intro y hy
          obtain ⟨m₁, hm₁M, h₁⟩ := ih y hy
          obtain ⟨m₂, hm₂M, h₂⟩ := hM_step_pow (t + 1) (Nat.succ_pos t) (y - m₁) h₁
          refine ⟨m₁ + m₂, M.add_mem hm₁M hm₂M, ?_⟩
          have : y - (m₁ + m₂) = (y - m₁) - m₂ := by ring
          rw [this]
          exact h₂
      have hM_top : M = ⊤ := by
        rw [eq_top_iff]
        intro b _
        set y := b - algebraMap k B (Coalgebra.counit (R := k) b)
        have hyI : y ∈ I := sub_counit_mem_augIdeal b
        obtain ⟨m, hmM, hm_nil⟩ := hM_iter d y hyI
        have hId : I ^ (d + 1) = ⊥ := by
          have hId0 : I ^ d = ⊥ := by
            rw [← hd]
            exact augIdeal_pow_finrank_eq_bot B
          rw [pow_succ, hId0, Ideal.bot_mul]
        rw [hId, Ideal.mem_bot] at hm_nil
        have hym : y = m := sub_eq_zero.mp hm_nil
        have hb : b = (algebraMap k B₁ (Coalgebra.counit (R := k) b)) • (1 : B) + m := by
          change b = algebraMap k B (Coalgebra.counit (R := k) b) * 1 + m
          rw [mul_one, ← hym]
          dsimp only [y]
          ring
        rw [hb]
        exact M.add_mem (M.smul_mem _ h1_mem_M) hmM
      -- Part 2: B₁-linear independence of mon via left-invariant derivations dOp
      let projI : B →ₗ[k] Isub :=
        { toFun := fun b => ⟨b - algebraMap k B (Coalgebra.counit (R := k) b),
            sub_counit_mem_augIdeal b⟩
          map_add' := fun a b => Subtype.ext (by simp [map_add]; ring)
          map_smul' := fun c a => Subtype.ext (by
            change c • a - algebraMap k B (Coalgebra.counit (R := k) (c • a)) =
              c • (a - algebraMap k B (Coalgebra.counit (R := k) a))
            rw [map_smul, smul_eq_mul, map_mul, smul_sub]
            simp only [Algebra.smul_def]) }
      let D : Fin s → (B →ₗ[k] k) := fun i =>
        Finsupp.lapply i ∘ₗ bQ.repr.toLinearMap ∘ₗ Submodule.mkQ (Ksub.comap Isub.subtype) ∘ₗ projI
      have hD1 : ∀ i, D i 1 = 0 := fun i => by
        have h0 : projI 1 = 0 := Subtype.ext (by simp [projI])
        simp [D, h0]
      have hD2 : ∀ i, ∀ z ∈ I ^ 2, D i z = 0 := by
        intro i z hz
        have hzK : z ∈ I ^ 2 + J := Submodule.mem_sup_left hz
        have hzI : z ∈ I := hI2J_le_I hzK
        have hproj : projI z = ⟨z, hzI⟩ := Subtype.ext (by simp [projI, mem_augIdeal.mp hzI])
        simp only [D, LinearMap.comp_apply, hproj]
        have hmk : Submodule.mkQ (Ksub.comap Isub.subtype) ⟨z, hzI⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hzK
        rw [hmk, map_zero, map_zero]
      have hDx : ∀ i j : Fin s, D i (x j) = if i = j then 1 else 0 := by
        intro i j
        have hproj : projI (x j) = xSub j :=
          Subtype.ext (by simp [projI, mem_augIdeal.mp (hxI j), x])
        simp only [D, LinearMap.comp_apply, hproj, hxQ, LinearEquiv.coe_coe,
          Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      let δ : Fin s → (B →ₗ[k] B) := fun i => leftInvDer (D i)
      have hδ_mul : ∀ i a b, δ i (a * b) = a * δ i b + δ i a * b :=
        fun i => leftInvDer_mul (D i) (hD1 i) (hD2 i)
      have hδ_B1 : ∀ i (c : B₁) (b : B), δ i (c.1 * b) = c.1 * δ i b := by
        intro i c b
        obtain ⟨y, hy⟩ := c.2
        rw [hδ_mul, ← hy]
        have hpy : δ i (y ^ p) = 0 := by
          have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.pos).symm
          rw [hp1, der_pow (δ i) (hδ_mul i) y (p - 1), ← hp1]
          have hp0 : (p : B) = 0 := CharP.cast_eq_zero B p
          rw [hp0, zero_mul, zero_mul]
        rw [hpy, zero_mul, add_zero]
      -- Invert the matrix U_{ij} = δ_i (x_j) over the local ring B
      let U : Matrix (Fin s) (Fin s) B := Matrix.of fun i j => δ i (x j)
      have hU_counit : (Bialgebra.counitAlgHom k B).toRingHom.mapMatrix U = 1 := by
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, U, Matrix.of_apply, δ,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Bialgebra.counitAlgHom_apply,
          counit_leftInvDer, hDx, Matrix.one_apply]
      have hU_det_unit : IsUnit U.det := by
        apply isUnit_of_counit_ne_zero (k := k)
        change (Bialgebra.counitAlgHom k B).toRingHom U.det ≠ 0
        have hdet : (Bialgebra.counitAlgHom k B).toRingHom U.det =
            ((Bialgebra.counitAlgHom k B).toRingHom.mapMatrix U).det :=
          RingHom.map_det (Bialgebra.counitAlgHom k B).toRingHom U
        rw [hdet, hU_counit, Matrix.det_one]
        exact one_ne_zero
      have hU_inv : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU_det_unit
      let dOp : Fin s → (B →ₗ[k] B) := fun i =>
        ∑ r : Fin s, LinearMap.mulLeft k (U⁻¹ i r) ∘ₗ δ r
      have hdOp_mul : ∀ i a b, dOp i (a * b) = a * dOp i b + dOp i a * b := by
        intro i a b
        simp only [dOp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, hδ_mul]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hdOp_B1 : ∀ i (c : B₁) (b : B), dOp i (c.1 * b) = c.1 * dOp i b := by
        intro i c b
        simp only [dOp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, hδ_B1]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hdOp_x : ∀ i j : Fin s, dOp i (x j) = if i = j then 1 else 0 := by
        intro i j
        have h1 : (U⁻¹ * U) i j = (1 : Matrix (Fin s) (Fin s) B) i j :=
          congrArg (fun M : Matrix (Fin s) (Fin s) B => M i j) hU_inv
        simp only [Matrix.mul_apply, U, Matrix.of_apply, Matrix.one_apply] at h1
        simpa [dOp] using h1
      have hli : LinearIndependent B₁ mon := by
        classical
        rw [linearIndependent_iff']
        intro S g hsum a haS
        by_contra hga
        let T := S.filter (fun b => g b ≠ 0)
        have haT : a ∈ T := Finset.mem_filter.mpr ⟨haS, hga⟩
        have hTne : T.Nonempty := ⟨a, haT⟩
        obtain ⟨a₀, ha₀T, ha₀max⟩ := Finset.exists_max_image T (fun b => ∑ j : Fin s, (b j : ℕ)) hTne
        have hga₀ : g a₀ ≠ 0 := (Finset.mem_filter.mp ha₀T).2
        have hsumT : ∑ b ∈ T, (g b : B) * mon b = 0 := by
          have hsum' : ∑ b ∈ S, (g b : B) * mon b = 0 := hsum
          rw [← hsum']
          apply Finset.sum_subset (Finset.filter_subset _ S)
          intro b hbS hbT
          have hg0 : g b = 0 := by
            by_contra hne
            exact hbT (Finset.mem_filter.mpr ⟨hbS, hne⟩)
          simp [hg0]
        let D_op := diffPrefix dOp (fun j => (a₀ j : ℕ)) s (le_refl s)
        have hD_zero : D_op (∑ b ∈ T, (g b : B) * mon b) = 0 := by
          rw [hsumT, map_zero]
        rw [map_sum] at hD_zero
        have hterm : ∀ b ∈ T, D_op ((g b : B) * mon b) =
            if b = a₀ then (g a₀ : B) * (∏ j : Fin s, ((a₀ j : ℕ).factorial : B)) else 0 := by
          intro b hbT
          rw [diffPrefix_map_mul_left dOp _ (fun i x' => hdOp_B1 i (g b) x') s (le_refl s) (mon b)]
          dsimp only [mon]
          rw [diffPrefix_prod dOp x hdOp_mul hdOp_x _ _ s (le_refl s)]
          by_cases hba : b = a₀
          · subst hba
            have hno : ¬ ∃ j : Fin s, j.1 < s ∧ (b j : ℕ) < (b j : ℕ) := by
              rintro ⟨j, _, hlt⟩; exact lt_irrefl _ hlt
            simp only [hno, ↓reduceIte]
            have hflt1 : Finset.univ.filter (fun j : Fin s => j.1 < s) = Finset.univ := by
              ext j; simp
            have hflt2 : Finset.univ.filter (fun j : Fin s => s ≤ j.1) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_le]; exact j.2
            rw [hflt1, hflt2, Finset.prod_empty, mul_one]
            simp only [Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one,
              Nat.descFactorial_self]
          · simp only [hba, ↓reduceIte]
            have hle_sum : ∑ j : Fin s, (b j : ℕ) ≤ ∑ j : Fin s, (a₀ j : ℕ) := ha₀max b hbT
            have hex_lt : ∃ j : Fin s, j.1 < s ∧ (b j : ℕ) < (a₀ j : ℕ) := by
              by_contra hall
              push Not at hall
              have hge : ∀ j : Fin s, (a₀ j : ℕ) ≤ (b j : ℕ) := fun j => hall j j.2
              have heq_all : ∀ j : Fin s, (b j : ℕ) = (a₀ j : ℕ) := by
                intro j
                by_contra hne
                have hgt : (a₀ j : ℕ) < (b j : ℕ) := lt_of_le_of_ne (hge j) (Ne.symm hne)
                have hlt_sum : ∑ i : Fin s, (a₀ i : ℕ) < ∑ i : Fin s, (b i : ℕ) :=
                  Finset.sum_lt_sum (fun i _ => hge i) ⟨j, Finset.mem_univ j, hgt⟩
                omega
              apply hba
              ext j
              exact heq_all j
            simp only [hex_lt, ↓reduceIte, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' T a₀] at hD_zero
        simp only [ha₀T, ↓reduceIte] at hD_zero
        have hfac_ne : (∏ j : Fin s, ((a₀ j : ℕ).factorial : k)) ≠ 0 := by
          have hnot_dvd : ∀ m : ℕ, m < p → ¬ p ∣ m.factorial := by
            intro m
            induction m with
            | zero => intro _; rw [Nat.factorial_zero]; exact hp.out.not_dvd_one
            | succ m ih =>
              intro hm hdvd
              rw [Nat.factorial_succ] at hdvd
              rcases hp.out.dvd_mul.mp hdvd with h1 | h2
              · exact absurd (Nat.le_of_dvd (Nat.succ_pos m) h1) (by omega)
              · exact ih (by omega) h2
          rw [Finset.prod_ne_zero_iff]
          intro j _
          rw [Ne, CharP.cast_eq_zero_iff k p]
          exact hnot_dvd (a₀ j).1 (a₀ j).2
        have hfac_unit : IsUnit (∏ j : Fin s, ((a₀ j : ℕ).factorial : B)) := by
          have : (∏ j : Fin s, ((a₀ j : ℕ).factorial : B)) =
              algebraMap k B (∏ j : Fin s, ((a₀ j : ℕ).factorial : k)) := by
            simp [map_prod]
          rw [this]
          exact (Ne.isUnit hfac_ne).map (algebraMap k B)
        have hga₀_val : (g a₀ : B) = 0 := hfac_unit.mul_left_eq_zero.mp hD_zero
        exact hga₀ (Subtype.ext hga₀_val)
      -- Assemble the free B₁-basis of B of cardinality p ^ s
      let bB₁ : Module.Basis (Fin s → Fin p) B₁ B :=
        Module.Basis.mk hli (le_of_eq hM_top.symm)
      have _ : Module.Free B₁ B := Module.Free.of_basis bB₁
      have hfin_B₁_B : Module.finrank B₁ B = p ^ s := by
        rw [Module.finrank_eq_card_basis bB₁]
        simp
      have hmul : Module.finrank k B₁ * Module.finrank B₁ B = Module.finrank k B :=
        Module.finrank_mul_finrank k B₁ B
      refine ⟨r' + s, ?_⟩
      rw [← hd, ← hmul, hr', hfin_B₁_B, pow_add]

end CharPCase

/-- Every local finite-dimensional commutative Hopf algebra `B` over an algebraically closed field
`k` is killed by its dimension `Module.finrank k B`. -/
private lemma local_isKilledBy_finrank [IsAlgClosed k] (B : Type v) [CommRing B]
    [HopfAlgebra k B] [Module.Finite k B] [IsLocalRing B] :
    IsKilledBy k B (Module.finrank k B) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    obtain ⟨r, hr⟩ := local_charP_finrank_eq_prime_pow p (Module.finrank k B) B rfl
    apply WithConv.ext
    ext x
    set y := x - algebraMap k B (Coalgebra.counit (R := k) x)
    have hyI : y ∈ augIdeal k B := sub_counit_mem_augIdeal x
    have hy_mem : (toConv (AlgHom.id k B) ^ Module.finrank k B).ofConv y ∈
        augIdeal k B ^ Module.finrank k B := by
      rw [hr]
      exact convPow_prime_pow_mem_augIdeal_pow p r y hyI
    rw [augIdeal_pow_finrank_eq_bot B, Ideal.mem_bot] at hy_mem
    have hsplit : x = algebraMap k B (Coalgebra.counit (R := k) x) + y := by
      dsimp only [y]; ring
    rw [hsplit, map_add, hy_mem, add_zero, AlgHom.commutes]
    change algebraMap k B (Coalgebra.counit (R := k) x) =
      algebraMap k B (Coalgebra.counit (R := k) (algebraMap k B (Coalgebra.counit (R := k) x) + y))
    rw [map_add, Bialgebra.counit_algebraMap, mem_augIdeal.mp hyI, add_zero]
  · have : CharZero k := CharP.charP_to_charZero k
    have hIbot : augIdeal k B = ⊥ := local_charZero_augIdeal_eq_bot B
    have hd1 : Module.finrank k B = 1 := (augIdeal_eq_bot_iff_finrank_one B).mp hIbot
    rw [hd1]
    apply WithConv.ext
    ext x
    have hy : x - algebraMap k B (Coalgebra.counit (R := k) x) = 0 := by
      have hmem := sub_counit_mem_augIdeal (k := k) x
      rw [hIbot, Ideal.mem_bot] at hmem
      exact hmem
    rw [pow_one]
    exact sub_eq_zero.mp hy

end LocalHopf

/-! ### Section 3: Arbitrary Finite-Dimensional Commutative Hopf Algebras over a Field -/

section FieldCase

private lemma algClosed_field_killed_by_rank {k : Type u} [Field k] [IsAlgClosed k]
    (A : Type v) [CommRing A] [HopfAlgebra k A] [Module.Finite k A] :
    IsKilledBy k A (Module.finrank k A) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have hnil : IsNilpotent (nilradical A) := IsArtinianRing.isNilpotent_nilradical
  obtain ⟨N, hN_nil⟩ := hnil
  -- Artinian CRT decomposition A ≃ₐ[A] ∏ m : MaximalSpectrum A, A ⧸ m.asIdeal ^ N
  let ePiA : A ≃ₐ[A] ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal ^ N :=
    ((AlgEquiv.quotientBot A A).symm.trans
      (Ideal.quotientEquivAlgOfEq A hN_nil.symm)).trans
      (IsArtinianRing.quotNilradicalPowEquivPi A N)
  have hePiA_apply : ∀ (a : A) (m : MaximalSpectrum A), ePiA a m = Ideal.Quotient.mk (m.asIdeal ^ N) a :=
    fun _ _ => rfl
  -- Each maximal ideal m gives a unique k-algebra hom A →ₐ[k] k with ker = m.asIdeal
  have hres_bij : ∀ m : MaximalSpectrum A, Function.Bijective (algebraMap k (A ⧸ m.asIdeal)) := by
    intro m
    let _ : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    have : Module.Finite k (A ⧸ m.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ k m.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    have : Algebra.IsIntegral k (A ⧸ m.asIdeal) := Algebra.IsIntegral.of_finite k _
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  let toPoint : MaximalSpectrum A → WithConv (A →ₐ[k] k) := fun m =>
    toConv ((AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m.asIdeal)) (hres_bij m)).symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ k m.asIdeal))
  let ofPoint : WithConv (A →ₐ[k] k) → MaximalSpectrum A := fun g =>
    ⟨RingHom.ker g.ofConv.toRingHom,
      RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨algebraMap k A c, by simp⟩)⟩
  have hto_ker : ∀ m : MaximalSpectrum A,
      RingHom.ker (toPoint m).ofConv.toRingHom = m.asIdeal := by
    intro m
    ext a
    simp only [toPoint, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgEquiv.coe_toAlgHom,
      EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hBijPoint : Function.LeftInverse ofPoint toPoint ∧ Function.RightInverse ofPoint toPoint := by
    constructor
    · intro m
      exact MaximalSpectrum.ext (hto_ker m)
    · intro g
      apply WithConv.ext
      ext a
      have hker : a - algebraMap k A (g.ofConv a) ∈ (ofPoint g).asIdeal := by
        show g.ofConv (a - algebraMap k A (g.ofConv a)) = 0
        simp
      have hzero : (toPoint (ofPoint g)).ofConv (a - algebraMap k A (g.ofConv a)) = 0 := by
        have : a - algebraMap k A (g.ofConv a) ∈ RingHom.ker (toPoint (ofPoint g)).ofConv.toRingHom := by
          rw [hto_ker]
          exact hker
        exact this
      rw [map_sub, AlgHom.commutes] at hzero
      exact sub_eq_zero.mp hzero
  let equivPoint : MaximalSpectrum A ≃ WithConv (A →ₐ[k] k) :=
    ⟨toPoint, ofPoint, hBijPoint.1, hBijPoint.2⟩
  let : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let : Fintype (WithConv (A →ₐ[k] k)) := Fintype.ofEquiv _ equivPoint
  let : DecidableEq (MaximalSpectrum A) := Classical.decEq _
  let : DecidableEq (WithConv (A →ₐ[k] k)) := Classical.decEq _
  -- Primitive orthogonal idempotents e g ∈ A
  let e : WithConv (A →ₐ[k] k) → A := fun g => ePiA.symm (Pi.single (ofPoint g) 1)
  have he_pi : ∀ g h : WithConv (A →ₐ[k] k),
      ePiA (e g) (ofPoint h) = if h = g then 1 else 0 := by
    intro g h
    simp only [e, AlgEquiv.apply_symm_apply]
    by_cases hhg : h = g
    · subst hhg; simp
    · have hne : ofPoint h ≠ ofPoint g := fun heq => hhg (equivPoint.symm.injective heq)
      simp [hhg, hne]
  have he_sum : ∑ g : WithConv (A →ₐ[k] k), e g = 1 := by
    apply ePiA.injective
    ext m
    obtain ⟨g₀, rfl⟩ := equivPoint.symm.surjective m
    rw [map_sum, map_one, Pi.one_apply, Finset.sum_apply]
    have hsum : ∑ g : WithConv (A →ₐ[k] k), ePiA (e g) (ofPoint g₀) =
        ∑ g : WithConv (A →ₐ[k] k), if g = g₀ then (1 : A ⧸ (ofPoint g₀).asIdeal ^ N) else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [he_pi]
      by_cases h : g₀ = g
      · simp [h]
      · simp [h, eq_comm]
    change ∑ g : WithConv (A →ₐ[k] k), ePiA (e g) (ofPoint g₀) = 1
    rw [hsum, Finset.sum_ite_eq' Finset.univ g₀]
    simp
  have he_mul : ∀ g h : WithConv (A →ₐ[k] k), e g * e h = if g = h then e g else 0 := by
    intro g h
    apply ePiA.injective
    ext m
    have hm : m = ofPoint (toPoint m) := (hBijPoint.1 m).symm
    rw [hm, map_mul, Pi.mul_apply, he_pi, he_pi]
    by_cases hgh : g = h
    · subst hgh
      simp only [↓reduceIte, he_pi]
      split_ifs <;> simp
    · simp only [hgh, ↓reduceIte, map_zero, Pi.zero_apply]
      split_ifs with h1 h2
      · exact (hgh (h1.symm.trans h2)).elim
      · simp
      · simp
      · simp
  have he_eval : ∀ g h : WithConv (A →ₐ[k] k), h.ofConv (e g) = if h = g then 1 else 0 := by
    intro g h
    have h1 : Ideal.Quotient.mk ((ofPoint h).asIdeal ^ N) (e g) = if h = g then 1 else 0 := by
      rw [← hePiA_apply, he_pi]
    have hpow_le : (ofPoint h).asIdeal ^ N ≤ (ofPoint h).asIdeal := by
      cases N with
      | zero =>
        exfalso
        have h10 : (1 : A) = 0 := by
          have : (1 : A) ∈ (⊥ : Ideal A) := by
            rw [← Ideal.zero_eq_bot, ← hN_nil, pow_zero, Ideal.one_eq_top]
            exact Submodule.mem_top
          exact Ideal.mem_bot.mp this
        have hc : Coalgebra.counit (R := k) (1 : A) = 0 := by rw [h10, map_zero]
        rw [Bialgebra.counit_one] at hc
        exact one_ne_zero hc
      | succ M =>
        exact Ideal.pow_le_self (Nat.succ_ne_zero M)
    by_cases hhg : h = g
    · subst hhg
      simp only [↓reduceIte] at h1 ⊢
      have hmem : e h - 1 ∈ (ofPoint h).asIdeal := hpow_le (Ideal.Quotient.eq.mp h1)
      have h0 : h.ofConv (e h - 1) = 0 := hmem
      rw [map_sub, map_one] at h0
      exact sub_eq_zero.mp h0
    · simp only [hhg, ↓reduceIte] at h1 ⊢
      have hmem : e g ∈ (ofPoint h).asIdeal := hpow_le (Ideal.Quotient.eq_zero_iff_mem.mp h1)
      exact hmem
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, pow_zero] at hN_nil
    have h10 : (1 : A) = 0 := by
      have : (1 : A) ∈ (⊥ : Ideal A) := by
        rw [← Ideal.zero_eq_bot, ← hN_nil, Ideal.one_eq_top]
        exact Submodule.mem_top
      exact Ideal.mem_bot.mp this
    have hc : Coalgebra.counit (R := k) (1 : A) = 0 := by rw [h10, map_zero]
    rw [Bialgebra.counit_one] at hc
    exact one_ne_zero hc
  -- Nilpotency of e g * x for x ∈ ker g
  have he_ker_nil : ∀ (g : WithConv (A →ₐ[k] k)) (x : A), g.ofConv x = 0 → (e g * x) ^ N = 0 := by
    intro g x hx
    apply ePiA.injective
    ext m
    have hm : m = ofPoint (toPoint m) := (hBijPoint.1 m).symm
    rw [hm, map_pow, map_mul, map_zero, Pi.pow_apply, Pi.mul_apply, Pi.zero_apply, he_pi]
    by_cases htg : toPoint m = g
    · subst htg
      simp only [↓reduceIte, one_mul, hePiA_apply, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hx N
    · simp only [htg, ↓reduceIte, zero_mul, zero_pow (Nat.ne_of_gt hN_pos)]
  -- Left translation automorphism τ g : A ≃ₐ[k] A for each g ∈ G(k)
  let translHom : WithConv (A →ₐ[k] k) → (A →ₐ[k] A) := fun g =>
    (toConv ((Algebra.ofId k A).comp g.ofConv) * toConv (AlgHom.id k A)).ofConv
  have htransl_eval : ∀ g h : WithConv (A →ₐ[k] k),
      h.ofConv.comp (translHom g) = (g * h).ofConv := by
    intro g h
    dsimp only [translHom]
    rw [AlgHom.comp_convMul_distrib]
    congr 2
    ext a; simp
  have htransl_comp : ∀ g₁ g₂ : WithConv (A →ₐ[k] k),
      (translHom g₂).comp (translHom g₁) = translHom (g₁ * g₂) := by
    intro g₁ g₂
    dsimp only [translHom]
    rw [AlgHom.comp_convMul_distrib]
    have h1 : (translHom g₂).comp ((Algebra.ofId k A).comp g₁.ofConv) =
        (Algebra.ofId k A).comp g₁.ofConv := by
      ext a; simp
    have h2 : (translHom g₂).comp (AlgHom.id k A) = translHom g₂ := AlgHom.comp_id _
    rw [h1, h2]
    dsimp only [translHom]
    have h3 : toConv ((Algebra.ofId k A).comp g₁.ofConv) *
        (toConv ((Algebra.ofId k A).comp g₂.ofConv) * toConv (AlgHom.id k A)) =
        (toConv ((Algebra.ofId k A).comp g₁.ofConv) *
          toConv ((Algebra.ofId k A).comp g₂.ofConv)) * toConv (AlgHom.id k A) :=
      (mul_assoc _ _ _).symm
    rw [h3]
    congr 2
    apply WithConv.ext
    rw [← AlgHom.comp_convMul_distrib]
  have htransl_one : translHom 1 = AlgHom.id k A := by
    dsimp only [translHom]
    have h1 : toConv ((Algebra.ofId k A).comp (1 : WithConv (A →ₐ[k] k)).ofConv) = 1 := by
      apply WithConv.ext
      ext a
      simp [AlgHom.convOne_def]
    rw [h1, one_mul]
  let translEquiv : WithConv (A →ₐ[k] k) → (A ≃ₐ[k] A) := fun g =>
    AlgEquiv.ofAlgHom (translHom g) (translHom g⁻¹)
      (by rw [htransl_comp, inv_mul_cancel, htransl_one])
      (by rw [htransl_comp, mul_inv_cancel, htransl_one])
  -- All local factors A ⧸ (ofPoint g).asIdeal ^ N have the same k-dimension d
  let d := Module.finrank k (A ⧸ (ofPoint 1).asIdeal ^ N)
  have hfactor_dim : ∀ g : WithConv (A →ₐ[k] k),
      Module.finrank k (A ⧸ (ofPoint g).asIdeal ^ N) = d := by
    intro g
    have hker1 : (ofPoint 1).asIdeal.comap (translEquiv g).toRingHom = (ofPoint g).asIdeal := by
      ext a
      change (1 : WithConv (A →ₐ[k] k)).ofConv (translHom g a) = 0 ↔ g.ofConv a = 0
      have h := AlgHom.congr_fun (htransl_eval g 1) a
      simp only [AlgHom.comp_apply, mul_one] at h
      rw [h]
    have hmap1 : Ideal.map (translEquiv g).toAlgHom.toRingHom (ofPoint g).asIdeal =
        (ofPoint 1).asIdeal := by
      ext a
      rw [Ideal.mem_map_iff_of_surjective (translEquiv g).toAlgHom.toRingHom
        (translEquiv g).surjective]
      constructor
      · rintro ⟨b, hb, rfl⟩
        rw [← hker1] at hb
        exact hb
      · intro ha
        refine ⟨(translEquiv g).symm a, ?_, (translEquiv g).apply_symm_apply a⟩
        rw [← hker1]
        show (translEquiv g) ((translEquiv g).symm a) ∈ (ofPoint 1).asIdeal
        simpa using ha
    have hmapN : Ideal.map (translEquiv g).toRingHom ((ofPoint g).asIdeal ^ N) =
        (ofPoint 1).asIdeal ^ N := by
      rw [Ideal.map_pow]
      exact congrArg (· ^ N) hmap1
    let eqv : (A ⧸ (ofPoint g).asIdeal ^ N) ≃ₐ[k] (A ⧸ (ofPoint 1).asIdeal ^ N) :=
      Ideal.quotientEquivAlg ((ofPoint g).asIdeal ^ N) ((ofPoint 1).asIdeal ^ N) (translEquiv g)
        hmapN.symm
    exact LinearEquiv.finrank_eq eqv.toLinearEquiv
  let m := Fintype.card (WithConv (A →ₐ[k] k))
  have hfin_eq : Module.finrank k A = m * d := by
    let ePiK : A ≃ₗ[k] ∀ m' : MaximalSpectrum A, A ⧸ m'.asIdeal ^ N :=
      { toFun := ePiA
        invFun := ePiA.symm
        left_inv := ePiA.left_inv
        right_inv := ePiA.right_inv
        map_add' := fun x y => map_add ePiA x y
        map_smul' := fun c x => by
          ext m'
          change Ideal.Quotient.mk (m'.asIdeal ^ N) (c • x) =
            c • Ideal.Quotient.mk (m'.asIdeal ^ N) x
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          rfl }
    rw [LinearEquiv.finrank_eq ePiK, Module.finrank_pi_fintype]
    have hsum : ∑ m' : MaximalSpectrum A, Module.finrank k (A ⧸ m'.asIdeal ^ N) =
        ∑ g : WithConv (A →ₐ[k] k), Module.finrank k (A ⧸ (ofPoint g).asIdeal ^ N) := by
      refine Fintype.sum_equiv equivPoint _ _ fun m' => ?_
      change Module.finrank k (A ⧸ m'.asIdeal ^ N) =
        Module.finrank k (A ⧸ (ofPoint (toPoint m')).asIdeal ^ N)
      rw [hBijPoint.1 m']
    rw [hsum]
    simp only [hfactor_dim, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rfl
  -- Step 3: Prove I₀ := Ideal.span {1 - e 1} is a Hopf ideal of A
  have hcomul_e1 : ∀ g h : WithConv (A →ₐ[k] k),
      (e g ⊗ₜ[k] e h) * Coalgebra.comul (R := k) (e 1) =
        if g * h = 1 then e g ⊗ₜ[k] e h else 0 := by
    intro g h
    set p_gh : A ⊗[k] A := e g ⊗ₜ[k] e h
    set u : A ⊗[k] A := p_gh * Coalgebra.comul (R := k) (e 1)
    have hp_idem : p_gh * p_gh = p_gh := by
      simp only [p_gh, Algebra.TensorProduct.tmul_mul_tmul, he_mul, ↓reduceIte]
    have he1_idem : e 1 * e 1 = e 1 := by simp [he_mul]
    have hu_idem : u * u = u := by
      have hc_idem : Coalgebra.comul (R := k) (e 1) * Coalgebra.comul (R := k) (e 1) =
          Coalgebra.comul (R := k) (e 1) := by
        rw [← Bialgebra.comul_mul, he1_idem]
      dsimp only [u]
      calc (p_gh * Coalgebra.comul (e 1)) * (p_gh * Coalgebra.comul (e 1))
          = (p_gh * p_gh) * (Coalgebra.comul (e 1) * Coalgebra.comul (e 1)) := by ring
        _ = p_gh * Coalgebra.comul (e 1) := by rw [hp_idem, hc_idem]
    -- The ideal K_gh = (e g * ker g) ⊗ A + A ⊗ (e h * ker h) is nilpotent in A ⊗ A
    -- and p_gh * z - (g * h)(e 1) • p_gh ∈ K_gh
    let evalGH : (A ⊗[k] A) →ₐ[k] k :=
      Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => mul_comm _ _)
    have hevalGH_comul : evalGH (Coalgebra.comul (R := k) (e 1)) = (g * h).ofConv (e 1) := by
      rw [AlgHom.convMul_apply]
    have hker_nil_tensor : ∀ z : A ⊗[k] A, evalGH z = 0 → (p_gh * z) ^ (2 * N) = 0 := by
      intro z hz
      obtain ⟨s, hs⟩ := TensorProduct.exists_finset z
      let a' : A × A → A := fun q => q.1 - algebraMap k A (g.ofConv q.1)
      let b' : A × A → A := fun q => q.2 - algebraMap k A (h.ofConv q.2)
      have ha'0 : ∀ q, g.ofConv (a' q) = 0 := fun q => by simp [a']
      have hb'0 : ∀ q, h.ofConv (b' q) = 0 := fun q => by simp [b']
      have hz_decomp : z =
          (∑ q ∈ s, a' q ⊗ₜ[k] q.2) +
          (∑ q ∈ s, algebraMap k A (g.ofConv q.1) ⊗ₜ[k] b' q) := by
        have hconst : ∑ q ∈ s, g.ofConv q.1 * h.ofConv q.2 = 0 := by
          rw [← hz, hs, map_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          exact (Algebra.TensorProduct.lift_tmul g.ofConv h.ofConv _ q.1 q.2).symm
        have hstep : z = ∑ q ∈ s, (a' q ⊗ₜ[k] q.2 +
            algebraMap k A (g.ofConv q.1) ⊗ₜ[k] b' q +
            (g.ofConv q.1 * h.ofConv q.2) • ((1 : A) ⊗ₜ[k] (1 : A))) := by
          rw [hs]
          refine Finset.sum_congr rfl fun q _ => ?_
          have h1 : q.1 = a' q + algebraMap k A (g.ofConv q.1) := by dsimp [a']; ring
          have h2 : q.2 = b' q + algebraMap k A (h.ofConv q.2) := by dsimp [b']; ring
          have h3 : algebraMap k A (g.ofConv q.1) ⊗ₜ[k] algebraMap k A (h.ofConv q.2) =
              (g.ofConv q.1 * h.ofConv q.2) • ((1 : A) ⊗ₜ[k] (1 : A)) := by
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
              smul_smul, mul_comm, TensorProduct.smul_tmul']
          calc q.1 ⊗ₜ[k] q.2
              = (a' q + algebraMap k A (g.ofConv q.1)) ⊗ₜ[k] q.2 := by rw [← h1]
            _ = a' q ⊗ₜ[k] q.2 + algebraMap k A (g.ofConv q.1) ⊗ₜ[k] q.2 :=
                  TensorProduct.add_tmul _ _ _
            _ = a' q ⊗ₜ[k] q.2 +
                  algebraMap k A (g.ofConv q.1) ⊗ₜ[k] (b' q + algebraMap k A (h.ofConv q.2)) := by
                  rw [← h2]
            _ = a' q ⊗ₜ[k] q.2 +
                  (algebraMap k A (g.ofConv q.1) ⊗ₜ[k] b' q +
                    algebraMap k A (g.ofConv q.1) ⊗ₜ[k] algebraMap k A (h.ofConv q.2)) := by
                  rw [TensorProduct.tmul_add]
            _ = a' q ⊗ₜ[k] q.2 + algebraMap k A (g.ofConv q.1) ⊗ₜ[k] b' q +
                  (g.ofConv q.1 * h.ofConv q.2) • ((1 : A) ⊗ₜ[k] (1 : A)) := by
                  rw [h3, add_assoc]
        rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, hconst,
          zero_smul, add_zero]
      -- Ig := (e g) ⊓ ker g has Ig ^ N = ⊥, so (map includeLeft Ig) ^ N = ⊥!
      let Ig : Ideal A := Ideal.span {e g} ⊓ (ofPoint g).asIdeal
      let Ih : Ideal A := Ideal.span {e h} ⊓ (ofPoint h).asIdeal
      have hIg_nil : Ig ^ N = ⊥ := by
        rw [eq_bot_iff]
        intro w hw
        have hw1 : w ∈ Ideal.span {e g} := Ideal.pow_le_self (Nat.ne_of_gt hN_pos)
          (Ideal.pow_right_mono inf_le_left N hw)
        have hw2 : w ∈ (ofPoint g).asIdeal ^ N := Ideal.pow_right_mono inf_le_right N hw
        rw [Ideal.mem_bot]
        apply ePiA.injective
        ext m
        have hm : m = ofPoint (toPoint m) := (hBijPoint.1 m).symm
        rw [hm, map_zero, Pi.zero_apply]
        by_cases htg : toPoint m = g
        · subst htg
          rw [hePiA_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact hw2
        · rw [Ideal.mem_span_singleton] at hw1
          obtain ⟨r, rfl⟩ := hw1
          simp [he_pi, htg]
      have hIh_nil : Ih ^ N = ⊥ := by
        rw [eq_bot_iff]
        intro w hw
        have hw1 : w ∈ Ideal.span {e h} := Ideal.pow_le_self (Nat.ne_of_gt hN_pos)
          (Ideal.pow_right_mono inf_le_left N hw)
        have hw2 : w ∈ (ofPoint h).asIdeal ^ N := Ideal.pow_right_mono inf_le_right N hw
        rw [Ideal.mem_bot]
        apply ePiA.injective
        ext m
        have hm : m = ofPoint (toPoint m) := (hBijPoint.1 m).symm
        rw [hm, map_zero, Pi.zero_apply]
        by_cases hth : toPoint m = h
        · subst hth
          rw [hePiA_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact hw2
        · rw [Ideal.mem_span_singleton] at hw1
          obtain ⟨r, rfl⟩ := hw1
          simp [he_pi, hth]
      let incL : A →+* A ⊗[k] A :=
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := A)).toRingHom
      let incR : A →+* A ⊗[k] A :=
        (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toRingHom
      have hS1_mem : p_gh * (∑ q ∈ s, a' q ⊗ₜ[k] q.2) ∈ Ideal.map incL Ig := by
        rw [Finset.mul_sum]
        refine Ideal.sum_mem _ fun q _ => ?_
        have hmul : p_gh * (a' q ⊗ₜ[k] q.2) =
            incL (e g * a' q) * (1 ⊗ₜ[k] (e h * q.2)) := by
          simp [p_gh, incL, Algebra.TensorProduct.includeLeft_apply]
        rw [hmul]
        refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem incL ?_)
        refine ⟨Ideal.mem_span_singleton.mpr ⟨a' q, rfl⟩, ?_⟩
        show g.ofConv (e g * a' q) = 0
        rw [map_mul, ha'0 q, mul_zero]
      have hS2_mem : p_gh * (∑ q ∈ s, algebraMap k A (g.ofConv q.1) ⊗ₜ[k] b' q) ∈
          Ideal.map incR Ih := by
        rw [Finset.mul_sum]
        refine Ideal.sum_mem _ fun q _ => ?_
        have hmul : p_gh * (algebraMap k A (g.ofConv q.1) ⊗ₜ[k] b' q) =
            ((e g * algebraMap k A (g.ofConv q.1)) ⊗ₜ[k] 1) * incR (e h * b' q) := by
          simp [p_gh, incR]
        rw [hmul]
        refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem incR ?_)
        refine ⟨Ideal.mem_span_singleton.mpr ⟨b' q, rfl⟩, ?_⟩
        show h.ofConv (e h * b' q) = 0
        rw [map_mul, hb'0 q, mul_zero]
      have hS1_nil : (p_gh * (∑ q ∈ s, a' q ⊗ₜ[k] q.2)) ^ N = 0 := by
        have hpow : (p_gh * (∑ q ∈ s, a' q ⊗ₜ[k] q.2)) ^ N ∈ Ideal.map incL Ig ^ N :=
          Ideal.pow_mem_pow hS1_mem N
        rw [← Ideal.map_pow, hIg_nil, Ideal.map_bot, Ideal.mem_bot] at hpow
        exact hpow
      have hS2_nil : (p_gh * (∑ q ∈ s, algebraMap k A (g.ofConv q.1) ⊗ₜ[k] b' q)) ^ N = 0 := by
        have hpow : (p_gh * (∑ q ∈ s, algebraMap k A (g.ofConv q.1) ⊗ₜ[k] b' q)) ^ N ∈
            Ideal.map incR Ih ^ N :=
          Ideal.pow_mem_pow hS2_mem N
        rw [← Ideal.map_pow, hIh_nil, Ideal.map_bot, Ideal.mem_bot] at hpow
        exact hpow
      rw [hz_decomp, mul_add, add_pow]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_le : j ≤ 2 * N := Finset.mem_range_succ_iff.mp hj
      by_cases hjN : N ≤ j
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjN
        rw [pow_add, hS1_nil, zero_mul, zero_mul, zero_mul]
      · have h2N : N ≤ 2 * N - j := by omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h2N
        rw [ht, pow_add, hS2_nil, zero_mul, mul_zero, zero_mul]
    -- An idempotent u = p_gh * Δ(e 1) with u or p_gh - u nilpotent must be 0 or p_gh
    by_cases hgh1 : g * h = 1
    · simp only [hgh1, ↓reduceIte]
      have heval0 : evalGH (1 - Coalgebra.comul (R := k) (e 1)) = 0 := by
        simp [hevalGH_comul, he_eval, hgh1]
      have hnil_sub : (p_gh - u) ^ (2 * N) = 0 := by
        have : p_gh - u = p_gh * (1 - Coalgebra.comul (R := k) (e 1)) := by dsimp [u]; ring
        rw [this]
        exact hker_nil_tensor _ heval0
      have hidem_sub : (p_gh - u) * (p_gh - u) = p_gh - u := by
        have hpu : p_gh * u = u := by
          dsimp only [u]; rw [← mul_assoc, hp_idem]
        calc (p_gh - u) * (p_gh - u) = p_gh * p_gh - p_gh * u - p_gh * u + u * u := by ring
          _ = p_gh - u - u + u := by rw [hp_idem, hpu, hu_idem]
          _ = p_gh - u := by ring
      have hpow_idem : ∀ t : ℕ, 0 < t → (p_gh - u) ^ t = p_gh - u := by
        intro t ht
        induction t with
        | zero => omega
        | succ t ih =>
          cases t with
          | zero => simp
          | succ t' => rw [pow_succ, ih (Nat.succ_pos t'), hidem_sub]
      have h0 : p_gh - u = 0 := by
        rw [← hpow_idem (2 * N) (by omega), hnil_sub]
      exact (sub_eq_zero.mp h0).symm
    · simp only [hgh1, ↓reduceIte]
      have heval0 : evalGH (Coalgebra.comul (R := k) (e 1)) = 0 := by
        simp [hevalGH_comul, he_eval, hgh1]
      have hnil_u : u ^ (2 * N) = 0 := hker_nil_tensor _ heval0
      have hpow_idem : ∀ t : ℕ, 0 < t → u ^ t = u := by
        intro t ht
        induction t with
        | zero => omega
        | succ t ih =>
          cases t with
          | zero => simp
          | succ t' => rw [pow_succ, ih (Nat.succ_pos t'), hu_idem]
      rw [← hpow_idem (2 * N) (by omega), hnil_u]
  -- Deduce S(e 1) = e 1
  have hS_e1 : HopfAlgebra.antipode k (e 1) = e 1 := by
    have hmul_S : ∀ g : WithConv (A →ₐ[k] k),
        e g * HopfAlgebra.antipode k (e 1) = if g = 1 then e g else 0 := by
      intro g
      set u := e g * HopfAlgebra.antipode k (e 1)
      have heg_idem : e g * e g = e g := by simp [he_mul]
      have hSe1_idem : HopfAlgebra.antipode k (e 1) * HopfAlgebra.antipode k (e 1) =
          HopfAlgebra.antipode k (e 1) := by
        change HopfAlgebra.antipodeAlgHom k A (e 1) * HopfAlgebra.antipodeAlgHom k A (e 1) =
          HopfAlgebra.antipodeAlgHom k A (e 1)
        rw [← map_mul, he_mul]
        simp
      have hu_idem : u * u = u := by
        dsimp only [u]
        calc (e g * HopfAlgebra.antipode k (e 1)) * (e g * HopfAlgebra.antipode k (e 1))
            = (e g * e g) * (HopfAlgebra.antipode k (e 1) * HopfAlgebra.antipode k (e 1)) := by ring
          _ = e g * HopfAlgebra.antipode k (e 1) := by rw [heg_idem, hSe1_idem]
      have hgS : g.ofConv (HopfAlgebra.antipode k (e 1)) = (g⁻¹).ofConv (e 1) := rfl
      by_cases hg1 : g = 1
      · subst hg1
        simp only [↓reduceIte]
        have hker : (1 : WithConv (A →ₐ[k] k)).ofConv (1 - HopfAlgebra.antipode k (e 1)) = 0 := by
          rw [map_sub, map_one, hgS, inv_one]
          have he1 : (1 : WithConv (A →ₐ[k] k)).ofConv (e 1) = 1 := by simp [he_eval]
          rw [he1, sub_self]
        have hnil_sub : (e 1 - u) ^ N = 0 := by
          have : e 1 - u = e 1 * (1 - HopfAlgebra.antipode k (e 1)) := by dsimp [u]; ring
          rw [this]
          exact he_ker_nil 1 _ hker
        have hidem_sub : (e 1 - u) * (e 1 - u) = e 1 - u := by
          have hegu : e 1 * u = u := by dsimp [u]; rw [← mul_assoc, heg_idem]
          calc (e 1 - u) * (e 1 - u) = e 1 * e 1 - e 1 * u - e 1 * u + u * u := by ring
            _ = e 1 - u - u + u := by rw [heg_idem, hegu, hu_idem]
            _ = e 1 - u := by ring
        have hpow_idem : ∀ t : ℕ, 0 < t → (e 1 - u) ^ t = e 1 - u := by
          intro t ht
          induction t with
          | zero => omega
          | succ t ih =>
            cases t with
            | zero => simp
            | succ t' => rw [pow_succ, ih (Nat.succ_pos t'), hidem_sub]
        have h0 : e 1 - u = 0 := by rw [← hpow_idem N hN_pos, hnil_sub]
        exact (sub_eq_zero.mp h0).symm
      · simp only [hg1, ↓reduceIte]
        have hker : g.ofConv (HopfAlgebra.antipode k (e 1)) = 0 := by
          rw [hgS, he_eval]
          simp [hg1]
        have hnil_u : u ^ N = 0 := he_ker_nil g _ hker
        have hpow_idem : ∀ t : ℕ, 0 < t → u ^ t = u := by
          intro t ht
          induction t with
          | zero => omega
          | succ t ih =>
            cases t with
            | zero => simp
            | succ t' => rw [pow_succ, ih (Nat.succ_pos t'), hu_idem]
        rw [← hpow_idem N hN_pos, hnil_u]
    calc HopfAlgebra.antipode k (e 1)
        = (∑ g : WithConv (A →ₐ[k] k), e g) * HopfAlgebra.antipode k (e 1) := by
            rw [he_sum, one_mul]
      _ = ∑ g : WithConv (A →ₐ[k] k), e g * HopfAlgebra.antipode k (e 1) := Finset.sum_mul _ _ _
      _ = ∑ g : WithConv (A →ₐ[k] k), if g = 1 then e g else 0 :=
            Finset.sum_congr rfl fun g _ => hmul_S g
      _ = e 1 := by simp
  let I₀ : Ideal A := Ideal.span {1 - e 1}
  have hI₀_coideal : (I₀.restrictScalars k).IsCoideal := by
    rw [Submodule.isCoideal_iff]
    constructor
    · intro x hx
      change x ∈ I₀ at hx
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      have he1_counit : Coalgebra.counit (R := k) (e 1) = 1 := by
        simpa [AlgHom.convOne_def] using he_eval 1 1
      change (Bialgebra.counitAlgHom k A) ((1 - e 1) * r) = 0
      rw [map_mul, map_sub, map_one]
      change (1 - Coalgebra.counit (R := k) (e 1)) * _ = 0
      rw [he1_counit, sub_self, zero_mul]
    · intro x hx
      change x ∈ I₀ at hx
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      have hmk_mul_e1 : ∀ a : A, (I₀.restrictScalars k).mkQ (e 1 * a) =
          (I₀.restrictScalars k).mkQ a := by
        intro a
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have : e 1 * a - a = -((1 - e 1) * a) := by ring
        rw [this]
        exact I₀.neg_mem (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)
      have hmap_mul_e1 : ∀ z : A ⊗[k] A,
          TensorProduct.map (I₀.restrictScalars k).mkQ (I₀.restrictScalars k).mkQ
              ((e 1 ⊗ₜ[k] e 1) * z) =
            TensorProduct.map (I₀.restrictScalars k).mkQ (I₀.restrictScalars k).mkQ z := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, hmk_mul_e1]
        | add z₁ z₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
      rw [← hmap_mul_e1]
      have h0 : (e 1 ⊗ₜ[k] e 1) * Coalgebra.comul (R := k) ((1 - e 1) * r) = 0 := by
        rw [Bialgebra.comul_mul, map_sub, Bialgebra.comul_one]
        have h1 : (e 1 ⊗ₜ[k] e 1) * (1 - Coalgebra.comul (R := k) (e 1)) = 0 := by
          rw [mul_sub, mul_one, hcomul_e1 1 1]
          simp
        calc (e 1 ⊗ₜ[k] e 1) * ((1 - Coalgebra.comul (R := k) (e 1)) * Coalgebra.comul (R := k) r)
            = ((e 1 ⊗ₜ[k] e 1) * (1 - Coalgebra.comul (R := k) (e 1))) *
                Coalgebra.comul (R := k) r := (mul_assoc _ _ _).symm
          _ = 0 := by rw [h1, zero_mul]
      rw [h0, map_zero]
  have hI₀_hopf : Ideal.IsHopfIdeal k I₀ :=
    { toIsCoideal := hI₀_coideal
      antipode_mem := by
        intro x hx
        rw [Ideal.mem_span_singleton] at hx ⊢
        obtain ⟨r, rfl⟩ := hx
        refine ⟨HopfAlgebra.antipode k r, ?_⟩
        change HopfAlgebra.antipodeAlgHom k A ((1 - e 1) * r) = _
        rw [map_mul, map_sub, map_one]
        change (1 - HopfAlgebra.antipode k (e 1)) * HopfAlgebra.antipode k r = _
        rw [hS_e1] }
  let A₀ := A ⧸ I₀
  -- A₀ ≃ₐ[k] A ⧸ (ofPoint 1).asIdeal ^ N, hence A₀ is local of finrank d
  have hI₀_eq_pow : I₀ = (ofPoint 1).asIdeal ^ N := by
    ext x
    constructor
    · intro hx
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      have h1 : ePiA ((1 - e 1) * r) (ofPoint 1) = 0 := by
        simp [he_pi]
      rw [hePiA_apply, Ideal.Quotient.eq_zero_iff_mem] at h1
      exact h1
    · intro hx
      have he1x : e 1 * x = 0 := by
        apply ePiA.injective
        ext m'
        have hm : m' = ofPoint (toPoint m') := (hBijPoint.1 m').symm
        rw [hm, map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, he_pi]
        by_cases h1 : toPoint m' = 1
        · rw [h1]
          simp only [↓reduceIte, one_mul, hePiA_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact hx
        · simp [h1]
      have hx_eq : x = (1 - e 1) * x := by
        calc x = x - 0 := (sub_zero x).symm
          _ = x - e 1 * x := by rw [he1x]
          _ = (1 - e 1) * x := by ring
      rw [Ideal.mem_span_singleton]
      exact ⟨x, hx_eq⟩
  have hA₀_finrank : Module.finrank k A₀ = d := by
    let eqv : A₀ ≃ₐ[k] (A ⧸ (ofPoint 1).asIdeal ^ N) :=
      Ideal.quotientEquivAlgOfEq k hI₀_eq_pow
    exact LinearEquiv.finrank_eq eqv.toLinearEquiv
  have hA₀_local : IsLocalRing A₀ := by
    have hnt : Nontrivial A₀ := by
      refine ⟨⟨0, 1, fun h => ?_⟩⟩
      have hc : Coalgebra.counit (R := k) (0 : A₀) = Coalgebra.counit (R := k) (1 : A₀) :=
        congrArg _ h
      rw [map_zero, Bialgebra.counit_one] at hc
      exact zero_ne_one hc
    have hunit_iff : ∀ y : A₀, IsUnit y ↔ Coalgebra.counit (R := k) y ≠ 0 := by
      intro y
      constructor
      · intro hy
        exact (hy.map (Bialgebra.counitAlgHom k A₀).toRingHom).ne_zero
      · intro hy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        set c := Coalgebra.counit (R := k) a
        have hc_ne : c ≠ 0 := hy
        set a' := a - algebraMap k A c
        have ha'0 : (1 : WithConv (A →ₐ[k] k)).ofConv a' = 0 := by
          change Coalgebra.counit (R := k) (a - algebraMap k A c) = 0
          simp [c]
        have ha'_nil : (Ideal.Quotient.mk I₀ a') ^ N = 0 := by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hI₀_eq_pow]
          exact Ideal.pow_mem_pow ha'0 N
        have ha_eq : Ideal.Quotient.mk I₀ a =
            Ideal.Quotient.mk I₀ a' + algebraMap k A₀ c := by
          have : a = a' + algebraMap k A c := by dsimp [a']; ring
          conv_lhs => rw [this]
          rw [map_add]
          rfl
        rw [ha_eq]
        exact IsNilpotent.isUnit_add_right_of_commute ⟨N, ha'_nil⟩
          ((Ne.isUnit hc_ne).map (algebraMap k A₀)) (Commute.all _ _)
    refine IsLocalRing.of_nonunits_add ?_
    intro u v hu hv huv
    rw [mem_nonunits_iff, hunit_iff] at hu hv
    rw [hunit_iff] at huv
    push Not at hu hv
    rw [map_add, hu, hv, add_zero] at huv
    exact huv rfl
  have hA₀_finite : Module.Finite k A₀ :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k I₀).toLinearMap Ideal.Quotient.mk_surjective
  have hA₀_killed : IsKilledBy k A₀ d := hA₀_finrank ▸ local_isKilledBy_finrank A₀
  -- Step 4: Lagrange's theorem on G(k) forces φ = (toConv id_A)^m to kill 1 - e 1, hence factor via A₀
  let φ : WithConv (A →ₐ[k] A) := toConv (AlgHom.id k A) ^ m
  have hφ_eval : ∀ g : WithConv (A →ₐ[k] k), g.ofConv.comp φ.ofConv =
      (1 : WithConv (A →ₐ[k] k)).ofConv := by
    intro g
    dsimp only [φ]
    rw [algHom_comp_convPow]
    have h1 : g.ofConv.comp (AlgHom.id k A) = g.ofConv := AlgHom.comp_id _
    rw [h1]
    have hlag : g ^ m = 1 := pow_card_eq_one (x := g)
    exact congrArg WithConv.ofConv hlag
  have hφ_e1 : φ.ofConv (1 - e 1) = 0 := by
    have hmul : ∀ g : WithConv (A →ₐ[k] k), e g * φ.ofConv (1 - e 1) = 0 := by
      intro g
      set u := e g * φ.ofConv (1 - e 1)
      have heg_idem : e g * e g = e g := by simp [he_mul]
      have h1e1_idem : (1 - e 1) * (1 - e 1) = 1 - e 1 := by
        have h : e 1 * e 1 = e 1 := by simp [he_mul]
        calc (1 - e 1) * (1 - e 1) = 1 - 2 * e 1 + e 1 * e 1 := by ring
          _ = 1 - 2 * e 1 + e 1 := by rw [h]
          _ = 1 - e 1 := by ring
      have hu_idem : u * u = u := by
        dsimp only [u]
        calc (e g * φ.ofConv (1 - e 1)) * (e g * φ.ofConv (1 - e 1))
            = (e g * e g) * φ.ofConv ((1 - e 1) * (1 - e 1)) := by rw [map_mul]; ring
          _ = e g * φ.ofConv (1 - e 1) := by rw [heg_idem, h1e1_idem]
      have hg_zero : g.ofConv (φ.ofConv (1 - e 1)) = 0 := by
        have h1 := AlgHom.congr_fun (hφ_eval g) (1 - e 1)
        simp only [AlgHom.comp_apply] at h1
        rw [h1, map_sub, map_one]
        have he1 : (1 : WithConv (A →ₐ[k] k)).ofConv (e 1) = 1 := by simp [he_eval]
        rw [he1, sub_self]
      have hnil_u : u ^ N = 0 := he_ker_nil g _ hg_zero
      have hpow_idem : ∀ t : ℕ, 0 < t → u ^ t = u := by
        intro t ht
        induction t with
        | zero => omega
        | succ t ih =>
          cases t with
          | zero => simp
          | succ t' => rw [pow_succ, ih (Nat.succ_pos t'), hu_idem]
      rw [← hpow_idem N hN_pos, hnil_u]
    calc φ.ofConv (1 - e 1)
        = (∑ g : WithConv (A →ₐ[k] k), e g) * φ.ofConv (1 - e 1) := by rw [he_sum, one_mul]
      _ = ∑ g : WithConv (A →ₐ[k] k), e g * φ.ofConv (1 - e 1) := Finset.sum_mul _ _ _
      _ = ∑ _g : WithConv (A →ₐ[k] k), 0 := Finset.sum_congr rfl fun g _ => hmul g
      _ = 0 := Finset.sum_const_zero
  let φ₀ : A₀ →ₐ[k] A :=
    Ideal.Quotient.liftₐ I₀ φ.ofConv fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [map_mul, hφ_e1, zero_mul]
  let π : A →ₐc[k] A₀ := Bialgebra.Quotient.mkBialgHom I₀
  have hφ_fac : φ.ofConv = φ₀.comp π.toAlgHom := by
    ext a
    rfl
  -- Conclude (toConv id_A)^(m * d) = φ^d = φ₀ ∘ (toConv id_{A₀})^d ∘ π = 1
  rw [IsKilledBy, hfin_eq, pow_mul]
  apply WithConv.ext
  change (φ ^ d).ofConv = (1 : WithConv (A →ₐ[k] A)).ofConv
  have h1 : (φ ^ d).ofConv = (toConv (φ₀.comp π.toAlgHom) ^ d).ofConv := by
    rw [← hφ_fac]
  rw [h1, ← convPow_comp_bialgHom (toConv φ₀) π d]
  have h2 : φ₀ = φ₀.comp (AlgHom.id k A₀) := (AlgHom.comp_id φ₀).symm
  have h3 : (toConv φ₀ ^ d).ofConv = φ₀.comp ((toConv (AlgHom.id k A₀) ^ d).ofConv) := by
    conv_lhs => rw [h2]
    exact (algHom_comp_convPow φ₀ (toConv (AlgHom.id k A₀)) d).symm
  rw [h3, hA₀_killed]
  ext a
  simp [AlgHom.convOne_def, π]

/--
Over a field the answer is affirmative: a finite group scheme of rank $n$ over a field is killed
by $n$. This is [SGA 3], Exp. VIIA, Prop. 8.5.
-/
theorem killed_by_rank.variants.field (n : ℕ+) (k : Type*) [Field k] (A : Type*) [CommRing A]
    [HopfAlgebra k A] [Module.Finite k A] (hn : Module.finrank k A = (n : ℕ)) :
    IsKilledBy k A n := by
  let K := AlgebraicClosure k
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A)) := by
    intro a b hab
    have h1 : LinearMap.rTensor A (Algebra.linearMap k K) (1 ⊗ₜ[k] a) =
        LinearMap.rTensor A (Algebra.linearMap k K) (1 ⊗ₜ[k] b) := hab
    have hr_inj : Function.Injective (LinearMap.rTensor A (Algebra.linearMap k K)) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap k K).injective
    have h2 : (1 : k) ⊗ₜ[k] a = (1 : k) ⊗ₜ[k] b := hr_inj h1
    exact (TensorProduct.lid k A).symm.injective h2
  have hfin_K : Module.finrank K (K ⊗[k] A) = (n : ℕ) := by
    let b := Module.finBasis k A
    let bK := Algebra.TensorProduct.basis K b
    rw [Module.finrank_eq_card_basis bK, Fintype.card_fin, hn]
  have hkill_K : IsKilledBy K (K ⊗[k] A) n :=
    hfin_K ▸ algClosed_field_killed_by_rank (k := K) (K ⊗[k] A)
  exact isKilledBy_of_baseChange_injective hinj hkill_K

end FieldCase

/-! ### Section 4: Reduced Base Ring (SGA 3, Exp. VIIA, Cor. 8.5.2) -/

section ReducedBaseCase

/--
Over a reduced base ring the answer is affirmative: every finite locally free group scheme of
rank $n$ over a reduced commutative ring is killed by $n$. This is [SGA 3], Exp. VIIA, Cor. 8.5.2,
deduced there from the case of a field.
-/
theorem killed_by_rank.variants.reduced_base (n : ℕ+) (R : Type*) [CommRing R] [IsReduced R]
    (A : Type*) [CommRing A] [HopfAlgebra R A] [Module.Finite R A] [Module.Projective R A]
    (hn : Module.rankAtStalk (R := R) A = fun _ ↦ (n : ℕ)) :
    IsKilledBy R A n := by
  apply WithConv.ext
  ext a
  set d : A := (toConv (AlgHom.id R A) ^ (n : ℕ)).ofConv a -
      (1 : WithConv (A →ₐ[R] A)).ofConv a
  suffices hd : d = 0 from sub_eq_zero.mp hd
  by_contra hd_ne
  -- Split the finite projective R-module A into a finite free module Fin k → R
  obtain ⟨k, f, hf_surj⟩ := Module.Finite.exists_fin' R A
  obtain ⟨j, hj_split⟩ := Module.projective_lifting_property f (LinearMap.id : A →ₗ[R] A) hf_surj
  have hjd_ne : j d ≠ 0 := by
    intro h0
    apply hd_ne
    have := LinearMap.congr_fun hj_split d
    simp only [LinearMap.comp_apply, LinearMap.id_apply, h0, map_zero] at this
    exact this.symm
  obtain ⟨i, hi_ne⟩ : ∃ i : Fin k, j d i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hjd_ne (funext hall)
  -- Since R is reduced, j d i is not nilpotent, so it avoids some prime ideal p of R
  have hnot_nil : ¬ IsNilpotent (j d i) := fun hnil => hi_ne (IsReduced.eq_zero _ hnil)
  have hnot_mem_nil : j d i ∉ nilradical R := hnot_nil
  rw [nilradical_eq_sInf, Ideal.mem_sInf] at hnot_mem_nil
  push Not at hnot_mem_nil
  obtain ⟨p, hp_prime, hr_not_p⟩ := hnot_mem_nil
  let _ : p.IsPrime := hp_prime
  -- Base change to the residue field K = FractionRing (R ⧸ p)
  let K := FractionRing (R ⧸ p)
  have hmap_r_ne : algebraMap R K (j d i) ≠ 0 := by
    have hq_ne : Ideal.Quotient.mk p (j d i) ≠ 0 := by
      intro h0
      exact hr_not_p (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hcomp : algebraMap R K (j d i) =
        algebraMap (R ⧸ p) K (Ideal.Quotient.mk p (j d i)) := rfl
    rw [hcomp]
    intro h0
    exact hq_ne (IsFractionRing.injective (R ⧸ p) K (by simpa using h0))
  -- Show 1 ⊗ₜ d ≠ 0 in K ⊗[R] A via the R-bilinear map (c, x) ↦ c * algebraMap R K (j x i)
  have h1d_ne : (1 : K) ⊗ₜ[R] d ≠ 0 := by
    intro h0
    let bilin : K →ₗ[R] A →ₗ[R] K :=
      { toFun := fun c =>
          { toFun := fun x => c * algebraMap R K (j x i)
            map_add' := fun x y => by simp [map_add, mul_add]
            map_smul' := fun r x => by
              simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
              rw [Algebra.smul_def]
              ring }
        map_add' := fun c₁ c₂ => by ext x; simp [add_mul]
        map_smul' := fun r c => by
          ext x
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [Algebra.smul_def, Algebra.smul_def]
          ring }
    let liftMap : (K ⊗[R] A) →ₗ[R] K := TensorProduct.lift bilin
    have heval : liftMap ((1 : K) ⊗ₜ[R] d) = algebraMap R K (j d i) := by
      simp [liftMap, bilin]
    rw [h0, map_zero] at heval
    exact hmap_r_ne heval.symm
  -- Show Module.finrank K (K ⊗[R] A) = n via localization at p
  let pSpec : PrimeSpectrum R := ⟨p, hp_prime⟩
  let Rₚ := Localization.AtPrime p
  have hfree : Module.Free Rₚ (Rₚ ⊗[R] A) := by
    have hmem : pSpec ∈ Module.freeLocus R A := by
      rw [Module.freeLocus_eq_univ]
      exact Set.mem_univ pSpec
    exact (Module.mem_freeLocus_iff_tensor pSpec Rₚ).mp hmem
  have hfinrank_p : Module.finrank Rₚ (Rₚ ⊗[R] A) = (n : ℕ) := by
    have h := congrFun hn pSpec
    rw [Module.rankAtStalk_eq_finrank_tensorProduct pSpec] at h
    exact h
  let fRpK : Rₚ →+* K :=
    IsLocalization.lift (M := p.primeCompl) (g := algebraMap R K) fun ⟨u, hu⟩ => by
      apply Ne.isUnit
      intro h0
      have hq0 : Ideal.Quotient.mk p u = 0 :=
        IsFractionRing.injective (R ⧸ p) K (by rw [map_zero]; exact h0)
      exact hu (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  let _ : Algebra Rₚ K := fRpK.toAlgebra
  have htower : IsScalarTower R Rₚ K := IsScalarTower.of_algebraMap_eq' (by
    ext r
    change algebraMap R K r = fRpK (algebraMap R Rₚ r)
    exact (IsLocalization.lift_eq (M := p.primeCompl) _ r).symm)
  have hfinrank_K : Module.finrank K (K ⊗[R] A) = (n : ℕ) := by
    have _ : Module.Free Rₚ (Rₚ ⊗[R] A) := hfree
    let ι := Module.Free.ChooseBasisIndex Rₚ (Rₚ ⊗[R] A)
    let bRaw : Module.Basis ι Rₚ (Rₚ ⊗[R] A) := Module.Free.chooseBasis Rₚ (Rₚ ⊗[R] A)
    have hcard : Fintype.card ι = (n : ℕ) := by
      rw [← Module.finrank_eq_card_basis bRaw, hfinrank_p]
    let b₀ : Module.Basis (Fin (n : ℕ)) Rₚ (Rₚ ⊗[R] A) :=
      bRaw.reindex (Fintype.equivFinOfCardEq hcard)
    let b₁ : Module.Basis (Fin (n : ℕ)) K (K ⊗[Rₚ] (Rₚ ⊗[R] A)) :=
      Algebra.TensorProduct.basis K b₀
    let eCancel : K ⊗[Rₚ] (Rₚ ⊗[R] A) ≃ₗ[K] K ⊗[R] A :=
      (Algebra.TensorProduct.cancelBaseChange R Rₚ K K A).toLinearEquiv
    let bK : Module.Basis (Fin (n : ℕ)) K (K ⊗[R] A) := b₁.map eCancel
    rw [Module.finrank_eq_card_basis bK, Fintype.card_fin]
  have hkill_K : IsKilledBy K (K ⊗[R] A) n :=
    killed_by_rank.variants.field n K (K ⊗[R] A) hfinrank_K
  have h1d_zero : (1 : K) ⊗ₜ[R] d = 0 := by
    dsimp only [d]
    rw [TensorProduct.tmul_sub, ← convPow_apply_baseChange (R := R) (S := K) (n : ℕ) a]
    have h1 := congrArg
      (fun g : WithConv ((K ⊗[R] A) →ₐ[K] (K ⊗[R] A)) => g.ofConv ((1 : K) ⊗ₜ[R] a)) hkill_K
    rw [h1]
    have h0 : Coalgebra.counit (R := K) ((1 : K) ⊗ₜ[R] a) =
        Coalgebra.counit (R := R) a • (1 : K) := by simp
    simp only [AlgHom.convOne_def, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
      Algebra.ofId_apply, h0, Algebra.algebraMap_eq_smul_one]
    rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      TensorProduct.smul_tmul, sub_self]
  exact h1d_ne h1d_zero

end ReducedBaseCase

end FiniteLocallyFreeGroupSchemeExponent
