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

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Noether's Problem for Four Indeterminates

We prove that Noether's problem has a positive solution for every subgroup of `S_4` permuting
four indeterminates over an arbitrary base field `K` (of any characteristic, including
characteristics `2` and `3`).

The proof classifies all subgroups of `Equiv.Perm (Fin 4)` into their `11` conjugacy classes
and constructs explicit pure-transcendence bases for each fixed field. For the four subgroups
containing the normal Klein four-group `V_4` (`V_4`, `D_4`, `A_4`, `S_4`), we construct an
`S_4`-equivariant transcendence basis for `K(x_0, x_1, x_2, x_3)^{V_4}` in both `char K ≠ 2`
and `char K = 2`, reducing `D_4`, `A_4`, and `S_4` directly to the subgroups `⟨(1 2)⟩`,
`⟨(0 1 2)⟩`, and `S_3` of `S_4 / V_4 ≅ S_3`.
-/

@[expose] public section

namespace NoetherProblem

/--
A rational field extension is a field extension `L/K` isomorphic
to a field of rational functions (in some arbitrary number of indeterminates.)
-/
class IsRationalExtension (K L ι : Type*)
    [Field K] [Field L] [Algebra K L] where
  pure_transcendental :
    Nonempty (L ≃ₐ[K] ((FractionRing (MvPolynomial ι K))))

/--
We say that a rational extension `L` of `K` in the indeterminates `ι` has the _Noether Property_
if, for every identification of `L` with the rational function field `K(X_i : i ∈ ι)`, the fixed
field `L^H` of every group `H` of `K`-automorphisms of `L` permuting the indeterminates `X_i` is
again a rational extension of `K`. Such a group `H` is necessarily finite.
-/
def HasNoetherProperty (K L ι : Type) [Field K] [Field L] [Fintype ι]
    [Algebra K L] [IsRationalExtension K L ι] : Prop :=
  ∀ (e : L ≃ₐ[K] FractionRing (MvPolynomial ι K)) (H : Subgroup (L ≃ₐ[K] L)),
    (∀ h ∈ H, ∃ σ : Equiv.Perm ι, h = (AlgEquiv.autCongr e).symm
      (IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K σ))) →
    ∃ ι' : Type, IsRationalExtension K (IntermediateField.fixedField H) ι'

section Helpers

open Polynomial
open scoped IntermediateField

/-- The canonical rational function field in `n` variables over `K`. -/
private abbrev RatField (K : Type) [Field K] (n : ℕ) : Type :=
  FractionRing (MvPolynomial (Fin n) K)

/-- The `i`-th coordinate variable in `RatField K n`. -/
private noncomputable def var {K : Type} [Field K] {n : ℕ} (i : Fin n) : RatField K n :=
  algebraMap (MvPolynomial (Fin n) K) (RatField K n) (MvPolynomial.X i)

/-- The canonical group homomorphism `Equiv.Perm (Fin n) →* (RatField K n ≃ₐ[K] RatField K n)`. -/
private noncomputable def permAction (K : Type) [Field K] (n : ℕ) :
    Equiv.Perm (Fin n) →* (RatField K n ≃ₐ[K] RatField K n) where
  toFun σ := IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K σ)
  map_one' := by
    ext x
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n) K) x
    simp [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  map_mul' σ τ := by
    ext x
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n) K) x
    simp only [AlgEquiv.mul_apply, map_div₀, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
    have hren : MvPolynomial.renameEquiv K (σ * τ) =
        (MvPolynomial.renameEquiv K τ).trans (MvPolynomial.renameEquiv K σ) := by
      rw [MvPolynomial.renameEquiv_trans]; rfl
    congr 1
    · congr 1; rw [hren]; rfl
    · congr 1; rw [hren]; rfl

@[simp]
private lemma permAction_var {K : Type} [Field K] {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAction K n σ (var i) = var (σ i) := by
  simp [permAction, var, IsFractionRing.algEquivOfAlgEquiv_algebraMap]

private lemma permAction_injective (K : Type) [Field K] (n : ℕ) :
    Function.Injective (permAction K n) := by
  intro σ τ h
  ext i
  have h1 : permAction K n σ (var i) = permAction K n τ (var i) := by rw [h]
  rw [permAction_var, permAction_var] at h1
  have h2 : (MvPolynomial.X (σ i) : MvPolynomial (Fin n) K) = MvPolynomial.X (τ i) :=
    IsFractionRing.injective (MvPolynomial (Fin n) K) (RatField K n) h1
  have h3 := congr_arg (MvPolynomial.eval (fun k : Fin n => if k = σ i then (1 : K) else 0)) h2
  simp only [MvPolynomial.eval_X, ↓reduceIte] at h3
  by_contra hne
  have hne' : τ i ≠ σ i := fun heq => hne (congr_arg Fin.val heq.symm)
  simp only [hne', ↓reduceIte] at h3
  exact one_ne_zero h3

/-- If `g` fixes `a`, then every element of `Subgroup.zpowers g` fixes `a`. -/
private lemma permAction_zpowers_fix {K : Type} [Field K] {n : ℕ}
    (g : Equiv.Perm (Fin n)) (a : RatField K n) (hg : permAction K n g a = a) :
    ∀ σ ∈ Subgroup.zpowers g, permAction K n σ a = a := by
  let stab : Subgroup (Equiv.Perm (Fin n)) :=
    { carrier := {τ | permAction K n τ a = a}
      mul_mem' := by
        intro u v hu hv
        show permAction K n (u * v) a = a
        rw [map_mul, AlgEquiv.mul_apply, hv, hu]
      one_mem' := by
        show permAction K n 1 a = a
        rw [map_one]; rfl
      inv_mem' := by
        intro u hu
        show permAction K n u⁻¹ a = a
        have h1 : permAction K n u⁻¹ (permAction K n u a) = a := by
          rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        rwa [hu] at h1 }
  have hle : Subgroup.zpowers g ≤ stab := Subgroup.zpowers_le.mpr hg
  exact fun σ hσ => hle hσ

/-- Transport a fixed field along an algebra equivalence. -/
private noncomputable def fixedFieldCongr {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] (φ : L ≃ₐ[K] M) (H : Subgroup (L ≃ₐ[K] L)) :
    IntermediateField.fixedField H ≃ₐ[K]
      IntermediateField.fixedField (H.map (AlgEquiv.autCongr φ).toMonoidHom) where
  toFun x := ⟨φ x.1, by
    rw [IntermediateField.mem_fixedField_iff]
    rintro g ⟨h, hh, rfl⟩
    change (φ.symm.trans (h.trans φ)) (φ x.1) = φ x.1
    simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    have hx := (IntermediateField.mem_fixedField_iff H x.1).mp x.2 h hh
    rw [hx]⟩
  invFun y := ⟨φ.symm y.1, by
    rw [IntermediateField.mem_fixedField_iff]
    intro h hh
    have hy := (IntermediateField.mem_fixedField_iff _ y.1).mp y.2 (AlgEquiv.autCongr φ h)
      ⟨h, hh, rfl⟩
    change φ (h (φ.symm y.1)) = y.1 at hy
    exact φ.injective (by simpa using hy)⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul φ _ _)
  map_add' _ _ := Subtype.ext (map_add φ _ _)
  commutes' c := Subtype.ext (φ.commutes c)

/-- Reduce `HasNoetherProperty` for `ι` of cardinality `n` to subgroups of `Equiv.Perm (Fin n)`. -/
private lemma hasNoetherProperty_of_perm {K L ι : Type} [Field K] [Field L] [Fintype ι]
    [Algebra K L] [IsRationalExtension K L ι] {n : ℕ} (hι : Fintype.card ι = n)
    (hmain : ∀ G : Subgroup (Equiv.Perm (Fin n)),
      Nonempty (IntermediateField.fixedField (G.map (permAction K n)) ≃ₐ[K] RatField K n)) :
    HasNoetherProperty K L ι := by
  intro e H hH
  let α : ι ≃ Fin n := Fintype.equivFinOfCardEq hι
  let ψ : FractionRing (MvPolynomial ι K) ≃ₐ[K] RatField K n :=
    IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K α)
  let φ : L ≃ₐ[K] RatField K n := e.trans ψ
  let H' : Subgroup (RatField K n ≃ₐ[K] RatField K n) :=
    H.map (AlgEquiv.autCongr φ).toMonoidHom
  have hle : H' ≤ (permAction K n).range := by
    rintro g ⟨h, hh, rfl⟩
    obtain ⟨σ, rfl⟩ := hH h hh
    refine ⟨α.permCongr σ, ?_⟩
    have hcomp : AlgEquiv.autCongr φ ((AlgEquiv.autCongr e).symm
        (IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K σ))) =
        AlgEquiv.autCongr ψ
          (IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K σ)) := by
      have htr : AlgEquiv.autCongr φ = (AlgEquiv.autCongr e).trans (AlgEquiv.autCongr ψ) :=
        (AlgEquiv.autCongr_trans e ψ).symm
      rw [htr, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    simp only [MulEquiv.coe_toMonoidHom]
    rw [hcomp]
    ext x
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n) K) x
    have hψ_symm : ψ.symm =
        IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K α.symm) := by
      simp [ψ, IsFractionRing.algEquivOfAlgEquiv_symm, MvPolynomial.renameEquiv_symm]
    change permAction K n (α.permCongr σ) _ =
      ψ (IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K σ) (ψ.symm _))
    simp only [permAction, MonoidHom.coe_mk, OneHom.coe_mk, map_div₀, hψ_symm, ψ,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap]
    have hr : MvPolynomial.renameEquiv K (α.permCongr σ) =
        ((MvPolynomial.renameEquiv K α.symm).trans
          (MvPolynomial.renameEquiv K σ)).trans
          (MvPolynomial.renameEquiv K α) := by
      rw [MvPolynomial.renameEquiv_trans, MvPolynomial.renameEquiv_trans]; rfl
    congr 1
    · congr 1; rw [hr]; rfl
    · congr 1; rw [hr]; rfl
  let G : Subgroup (Equiv.Perm (Fin n)) := H'.comap (permAction K n)
  have hmap : G.map (permAction K n) = H' := Subgroup.map_comap_eq_self hle
  obtain ⟨eqv⟩ := hmain G
  refine ⟨Fin n, ⟨⟨(fixedFieldCongr φ H).trans
    ((IntermediateField.equivOfEq (by rw [hmap])).trans eqv)⟩⟩⟩

/-- Conjugate subgroups of `Equiv.Perm (Fin n)` have isomorphic fixed fields. -/
private lemma fixedField_congr_conj {K : Type} [Field K] {n : ℕ}
    (G₁ G₂ : Subgroup (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n))
    (hconj : G₂ = G₁.map (MulAut.conj τ).toMonoidHom) :
    Nonempty (IntermediateField.fixedField (G₁.map (permAction K n)) ≃ₐ[K]
      IntermediateField.fixedField (G₂.map (permAction K n))) := by
  let ψ : RatField K n ≃ₐ[K] RatField K n := permAction K n τ
  have hmap : (G₁.map (permAction K n)).map (AlgEquiv.autCongr ψ).toMonoidHom =
      G₂.map (permAction K n) := by
    rw [hconj, Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext σ x
    change ψ (permAction K n σ (ψ.symm x)) = permAction K n (τ * σ * τ⁻¹) x
    have hsymm : ψ.symm = permAction K n τ⁻¹ := by
      change (permAction K n τ)⁻¹ = permAction K n τ⁻¹
      exact (map_inv (permAction K n) τ).symm
    rw [hsymm, map_mul, map_mul]
    rfl
  exact ⟨(fixedFieldCongr ψ (G₁.map (permAction K n))).trans
    (IntermediateField.equivOfEq (congr_arg IntermediateField.fixedField hmap))⟩

/-- Artin's theorem for finite subgroups of field automorphisms. -/
private lemma finrank_fixedField_eq_card_of_finite {K F : Type*} [Field K] [Field F]
    [Algebra K F] (H : Subgroup (F ≃ₐ[K] F)) [Finite H] :
    Module.finrank (IntermediateField.fixedField H) F = Nat.card H := by
  have := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card H F

/-- If `E ≤ M`, `FiniteDimensional E F`, and `[F : E] ≤ [F : M]` with `0 < [F : M]`, then `E = M`. -/
private lemma eq_of_le_of_finrank_le {K F : Type*} [Field K] [Field F] [Algebra K F]
    {E M : IntermediateField K F} (hEM : E ≤ M) [FiniteDimensional E F]
    (hfin : Module.finrank E F ≤ Module.finrank M F) (hpos : 0 < Module.finrank M F) :
    E = M := by
  let : Algebra E M := (IntermediateField.inclusion hEM).toAlgebra
  have : IsScalarTower E M F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional M F := Module.Finite.of_restrictScalars_finite E M F
  have : FiniteDimensional E M :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom E M F).toLinearMap
      (FaithfulSMul.algebraMap_injective M F)
  have hmul : Module.finrank E M * Module.finrank M F = Module.finrank E F :=
    Module.finrank_mul_finrank E M F
  have hle1 : Module.finrank E M ≤ 1 := by
    have : Module.finrank E M * Module.finrank M F ≤ 1 * Module.finrank M F := by
      simpa [hmul] using hfin
    exact Nat.le_of_mul_le_mul_right this hpos
  have hge1 : 1 ≤ Module.finrank E M := Module.finrank_pos
  have heq1 : Module.finrank E M = 1 := le_antisymm hle1 hge1
  have hbot : (⊥ : IntermediateField E M) = ⊤ :=
    (IntermediateField.bot_eq_top_iff_finrank_eq_one).mpr heq1
  refine le_antisymm hEM fun x hx => ?_
  have hmem : (⟨x, hx⟩ : M) ∈ (⊥ : IntermediateField E M) := by
    rw [hbot]; trivial
  rw [IntermediateField.mem_bot] at hmem
  obtain ⟨c, hc⟩ := hmem
  have : (c : F) = x := congr_arg Subtype.val hc
  rw [← this]
  exact c.2

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- If `u : Fin n → RatField K n` generates an intermediate field `E` over which `RatField K n`
is finite-dimensional, then `u` is algebraically independent over `K`. -/
private lemma algebraicIndependent_of_finiteDimensional {K : Type} [Field K] {n : ℕ}
    (u : Fin n → RatField K n)
    [hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range u)) (RatField K n)] :
    AlgebraicIndependent K u := by
  classical
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range u)) (RatField K n) :=
    Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range u)) (RatField K n) :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin K (Set.range u))
      (IntermediateField.adjoin K (Set.range u)) (RatField K n)
  obtain ⟨t, htsub, ht⟩ := exists_isTranscendenceBasis_subset (R := K) (A := RatField K n)
    (Set.range u)
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) K) (RatField K n) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin n) K))
  have hx : IsTranscendenceBasis K
      (algebraMap (MvPolynomial (Fin n) K) (RatField K n) ∘
        (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) :=
    (IsTranscendenceBasis.mvPolynomial (Fin n) K).algebraMap_comp
  have hcard : Cardinal.mk t = Cardinal.mk (Fin n) := ht.cardinalMk_eq hx
  have hfin_range : (Set.range u).Finite := Set.finite_range u
  have hfin_t : t.Finite := hfin_range.subset htsub
  let : Fintype t := hfin_t.fintype
  have ht_card : Fintype.card t = n := by
    have h1 : (Fintype.card t : Cardinal.{0}) = (n : Cardinal.{0}) := by
      simpa [Cardinal.mk_fintype] using hcard
    exact_mod_cast h1
  let s : Finset (RatField K n) := Finset.univ.image u
  have hs_coe : (s : Set (RatField K n)) = Set.range u := by
    ext x; simp [s]
  have hs_le : s.card ≤ n := by
    simpa using Finset.card_image_le (f := u) (s := Finset.univ)
  let tfin : Finset (RatField K n) := hfin_t.toFinset
  have htfin_sub : tfin ⊆ s := by
    intro x hx'
    have hx_t : x ∈ t := hfin_t.mem_toFinset.mp hx'
    have hx_r : x ∈ Set.range u := htsub hx_t
    rw [← hs_coe] at hx_r
    exact Finset.mem_coe.mp hx_r
  have htfin_card : tfin.card = n := by
    rw [Set.Finite.card_toFinset]
    exact ht_card
  have hle_s : n ≤ s.card := le_of_eq_of_le htfin_card.symm (Finset.card_le_card htfin_sub)
  have hs_card : s.card = n := le_antisymm hs_le hle_s
  have htfin_eq : tfin = s := Finset.eq_of_subset_of_card_le htfin_sub (by rw [hs_card, htfin_card])
  have ht_eq : t = Set.range u := by
    rw [← hs_coe, ← htfin_eq]
    ext x; simp [tfin]
  have hu_inj : Function.Injective u := by
    have hcard_eq : (Finset.univ.image u).card = (Finset.univ : Finset (Fin n)).card := by
      simpa [s] using hs_card
    have hinjOn := Finset.card_image_iff.mp hcard_eq
    intro a b hab
    exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hind_range : AlgebraicIndependent K ((↑) : Set.range u → RatField K n) := by
    subst ht_eq
    exact ht.1
  exact (algebraicIndependent_subtype_range hu_inj).mp hind_range

/-- Master Criterion (with explicit generator map): if `u : Fin n → RatField K n` is fixed by `G`
and `RatField K n` is finite-dimensional over `K(u)` of degree `≤ |G|`, then there is an
equivalence `φ : fixedField (G.map permAction) ≃ₐ[K] RatField K n` sending `var i ↦ u i` under
`φ.symm`. -/
private lemma rational_of_generators_equiv {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → RatField K n)
    (hfix : ∀ i : Fin n, ∀ σ ∈ G, permAction K n σ (u i) = u i)
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range u)) (RatField K n))
    (hdeg : Module.finrank (IntermediateField.adjoin K (Set.range u)) (RatField K n) ≤ Nat.card G) :
    ∃ φ : IntermediateField.fixedField (G.map (permAction K n)) ≃ₐ[K] RatField K n,
      ∀ i : Fin n, (φ.symm (var i) : RatField K n) = u i := by
  let E := IntermediateField.adjoin K (Set.range u)
  let H := G.map (permAction K n)
  let M := IntermediateField.fixedField H
  have hEM : E ≤ M := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    change u i ∈ IntermediateField.fixedField H
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨σ, hσ, rfl⟩
    exact hfix i σ hσ
  have heqvGH : G ≃* H := Subgroup.equivMapOfInjective G (permAction K n) (permAction_injective K n)
  have : Finite H := Finite.of_equiv G heqvGH.toEquiv
  have hcardH : Nat.card H = Nat.card G := (Nat.card_congr heqvGH.toEquiv).symm
  have hfinM : Module.finrank M (RatField K n) = Nat.card G := by
    rw [finrank_fixedField_eq_card_of_finite H, hcardH]
  have hposG : 0 < Nat.card G := Nat.card_pos
  have hEq : E = M := eq_of_le_of_finrank_le hEM (hfinM ▸ hdeg) (hfinM ▸ hposG)
  have hind : AlgebraicIndependent K u := algebraicIndependent_of_finiteDimensional u
  refine ⟨(IntermediateField.equivOfEq hEq.symm).trans hind.aevalEquivField.symm, fun i => ?_⟩
  change ((hind.aevalEquivField (var i)) : RatField K n) = u i
  dsimp only [var]
  rw [hind.aevalEquivField_algebraMap_apply_coe]
  simp

/-- Master Criterion: if `u : Fin n → RatField K n` is fixed by `G` and `RatField K n` is
finite-dimensional over `K(u)` of degree `≤ |G|`, then `fixedField (G.map permAction) ≃ₐ[K] RatField K n`. -/
private lemma rational_of_generators {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → RatField K n)
    (hfix : ∀ i : Fin n, ∀ σ ∈ G, permAction K n σ (u i) = u i)
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range u)) (RatField K n))
    (hdeg : Module.finrank (IntermediateField.adjoin K (Set.range u)) (RatField K n) ≤ Nat.card G) :
    Nonempty (IntermediateField.fixedField (G.map (permAction K n)) ≃ₐ[K] RatField K n) :=
  let ⟨φ, _⟩ := rational_of_generators_equiv G u hfix hfd hdeg
  ⟨φ⟩

/-- Quotient reduction: if `N ≤ G` and `φ : fixedField N ≃ₐ[K] RatField K n` satisfies
`φ.symm (var i) = u i`, and the action of `G` on `u` matches the permutation action of `Q`, then
`fixedField G ≃ₐ[K] fixedField Q`. -/
private lemma fixedField_quotient_equiv {K : Type} [Field K] {n : ℕ}
    (N G Q : Subgroup (Equiv.Perm (Fin n))) (hNG : N ≤ G)
    (u : Fin n → RatField K n)
    (φ : IntermediateField.fixedField (N.map (permAction K n)) ≃ₐ[K] RatField K n)
    (hφ : ∀ i : Fin n, (φ.symm (var i) : RatField K n) = u i)
    (hGQ : ∀ g ∈ G, ∃ q ∈ Q, ∀ i : Fin n, permAction K n g (u i) = u (q i))
    (hQG : ∀ q ∈ Q, ∃ g ∈ G, ∀ i : Fin n, permAction K n g (u i) = u (q i)) :
    Nonempty (IntermediateField.fixedField (G.map (permAction K n)) ≃ₐ[K]
      IntermediateField.fixedField (Q.map (permAction K n))) := by
  have hact : ∀ (g q : Equiv.Perm (Fin n)),
      (∀ i : Fin n, permAction K n g (u i) = u (q i)) →
      ∀ y : RatField K n,
        permAction K n g (φ.symm y : RatField K n) =
          (φ.symm (permAction K n q y) : RatField K n) := by
    intro g q hq y
    let f₁ : RatField K n →ₐ[K] RatField K n :=
      (permAction K n g).toAlgHom.comp ((IntermediateField.val _).comp φ.symm.toAlgHom)
    let f₂ : RatField K n →ₐ[K] RatField K n :=
      (IntermediateField.val _).comp (φ.symm.toAlgHom.comp (permAction K n q).toAlgHom)
    change f₁ y = f₂ y
    obtain ⟨p, d, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n) K) y
    rw [map_div₀, map_div₀]
    have hpoly : ∀ r : MvPolynomial (Fin n) K,
        f₁ (algebraMap (MvPolynomial (Fin n) K) (RatField K n) r) =
          f₂ (algebraMap (MvPolynomial (Fin n) K) (RatField K n) r) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
        have hc : algebraMap (MvPolynomial (Fin n) K) (RatField K n) (MvPolynomial.C c) =
            algebraMap K (RatField K n) c := by
          rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) (RatField K n)]; rfl
        rw [hc, f₁.commutes, f₂.commutes]
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
      | mul_X p₁ i hp₁ =>
        rw [map_mul, map_mul, map_mul, hp₁]
        congr 1
        change permAction K n g (φ.symm (var i) : RatField K n) =
          (φ.symm (permAction K n q (var i)) : RatField K n)
        rw [permAction_var, hφ i, hφ (q i), hq i]
    rw [hpoly p, hpoly d]
  have hle : IntermediateField.fixedField (G.map (permAction K n)) ≤
      IntermediateField.fixedField (N.map (permAction K n)) := by
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    rintro _ ⟨σ, hσ, rfl⟩
    exact hx _ ⟨σ, hNG hσ, rfl⟩
  refine ⟨{
    toFun := fun x => ⟨φ ⟨x.1, hle x.2⟩, by
      rw [IntermediateField.mem_fixedField_iff]
      rintro _ ⟨q, hqQ, rfl⟩
      obtain ⟨g, hgG, hgq⟩ := hQG q hqQ
      have h1 := hact g q hgq (φ ⟨x.1, hle x.2⟩)
      have h2 : (φ.symm (φ ⟨x.1, hle x.2⟩) : RatField K n) = x.1 := by
        rw [φ.symm_apply_apply]
      rw [h2] at h1
      have h3 : permAction K n g x.1 = x.1 :=
        (IntermediateField.mem_fixedField_iff _ x.1).mp x.2 _ ⟨g, hgG, rfl⟩
      rw [h3] at h1
      have h4 : φ.symm (permAction K n q (φ ⟨x.1, hle x.2⟩)) = ⟨x.1, hle x.2⟩ :=
        Subtype.ext h1.symm
      simpa using congr_arg φ h4⟩
    invFun := fun y => ⟨(φ.symm y.1 : RatField K n), by
      rw [IntermediateField.mem_fixedField_iff]
      rintro _ ⟨g, hgG, rfl⟩
      obtain ⟨q, hqQ, hgq⟩ := hGQ g hgG
      rw [hact g q hgq y.1]
      have hy : permAction K n q y.1 = y.1 :=
        (IntermediateField.mem_fixedField_iff _ y.1).mp y.2 _ ⟨q, hqQ, rfl⟩
      rw [hy]⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun y => Subtype.ext (by simp)
    map_mul' := fun x₁ x₂ => Subtype.ext (by exact map_mul φ ⟨x₁.1, hle x₁.2⟩ ⟨x₂.1, hle x₂.2⟩)
    map_add' := fun x₁ x₂ => Subtype.ext (by exact map_add φ ⟨x₁.1, hle x₁.2⟩ ⟨x₂.1, hle x₂.2⟩)
    commutes' := fun c => Subtype.ext (φ.commutes c) }⟩

/-- An intermediate field `L` over `E` in `RatField K n` containing `K` and all variables is `⊤`. -/
private lemma eq_top_of_var_mem {K : Type} [Field K] {n : ℕ}
    {E : Type*} [Field E] [Algebra E (RatField K n)]
    (L : IntermediateField E (RatField K n))
    (hK : ∀ c : K, algebraMap K (RatField K n) c ∈ L)
    (hvar : ∀ i : Fin n, var i ∈ L) : L = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n) K) x
  have hmem : ∀ r : MvPolynomial (Fin n) K,
      algebraMap (MvPolynomial (Fin n) K) (RatField K n) r ∈ L := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      have : algebraMap (MvPolynomial (Fin n) K) (RatField K n) (MvPolynomial.C c) =
          algebraMap K (RatField K n) c := by
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) (RatField K n)]
        rfl
      rw [this]
      exact hK c
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add]
      exact L.add_mem hp₁ hp₂
    | mul_X p₁ i hp₁ =>
      rw [map_mul]
      exact L.mul_mem hp₁ (hvar i)
  exact L.div_mem (hmem p) (hmem q)

/-- Degree bound for adjoining a root of a monic polynomial. -/
private lemma finite_and_finrank_adjoin_simple_le
    {E F : Type*} [Field E] [Field F] [Algebra E F]
    (a : F) (p : Polynomial E) (hp : p.Monic) (hroot : Polynomial.aeval a p = 0) :
    FiniteDimensional E E⟮a⟯ ∧ Module.finrank E E⟮a⟯ ≤ p.natDegree := by
  have hint : IsIntegral E a := ⟨p, hp, hroot⟩
  refine ⟨IntermediateField.adjoin.finiteDimensional hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd E a hroot) hp.ne_zero

/-- If `E⟮a⟯ = ⊤` and `a` satisfies a monic polynomial of degree `≤ d`, then `[F : E] ≤ d`. -/
private lemma finite_and_finrank_le_of_adjoin_eq_top
    {E F : Type*} [Field E] [Field F] [Algebra E F]
    (a : F) (p : Polynomial E) (hp : p.Monic) (hroot : Polynomial.aeval a p = 0)
    (htop : E⟮a⟯ = ⊤) :
    FiniteDimensional E F ∧ Module.finrank E F ≤ p.natDegree := by
  obtain ⟨hfd, hle⟩ := finite_and_finrank_adjoin_simple_le a p hp hroot
  let eqv : E⟮a⟯ ≃ₗ[E] F :=
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
  refine ⟨Module.Finite.equiv eqv, ?_⟩
  rw [← LinearEquiv.finrank_eq eqv]
  exact hle

/-- Monic quadratic helper: `X^2 + C b * X + C c` is monic of `natDegree ≤ 2`. -/
private lemma monic_quad {E : Type*} [Field E] (b c : E) :
    (X ^ 2 + C b * X + C c : Polynomial E).Monic ∧
      (X ^ 2 + C b * X + C c : Polynomial E).natDegree ≤ 2 := by
  have h1 : (C b * X : Polynomial E).degree ≤ (1 : ℕ) := by
    simpa using degree_C_mul_X_pow_le (1 : ℕ) b
  have hlt : (C b * X + C c : Polynomial E).degree < (X ^ 2 : Polynomial E).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt h1 (WithBot.coe_lt_coe.mpr (by decide))
    · exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (by decide))
  have hmon : (X ^ 2 + (C b * X + C c) : Polynomial E).Monic :=
    (monic_X_pow 2).add_of_left hlt
  have hdeg : (X ^ 2 + (C b * X + C c) : Polynomial E).natDegree ≤ 2 := by
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  simpa [add_assoc] using And.intro hmon hdeg

/-- Monic cubic helper: `X^3 + C a * X^2 + C b * X + C c` is monic of `natDegree ≤ 3`. -/
private lemma monic_cubic {E : Type*} [Field E] (a b c : E) :
    (X ^ 3 + C a * X ^ 2 + C b * X + C c : Polynomial E).Monic ∧
      (X ^ 3 + C a * X ^ 2 + C b * X + C c : Polynomial E).natDegree ≤ 3 := by
  have h1 : (C b * X : Polynomial E).degree ≤ (1 : ℕ) := by
    simpa using degree_C_mul_X_pow_le (1 : ℕ) b
  have h2 : (C a * X ^ 2 : Polynomial E).degree ≤ (2 : ℕ) :=
    degree_C_mul_X_pow_le (2 : ℕ) a
  have hlt : (C a * X ^ 2 + C b * X + C c : Polynomial E).degree <
      (X ^ 3 : Polynomial E).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt h2 (WithBot.coe_lt_coe.mpr (by decide))
      · exact lt_of_le_of_lt h1 (WithBot.coe_lt_coe.mpr (by decide))
    · exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (by decide))
  have hmon : (X ^ 3 + (C a * X ^ 2 + C b * X + C c) : Polynomial E).Monic :=
    (monic_X_pow 3).add_of_left hlt
  have hdeg : (X ^ 3 + (C a * X ^ 2 + C b * X + C c) : Polynomial E).natDegree ≤ 3 := by
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  simpa [add_assoc] using And.intro hmon hdeg

/-- Monic quartic helper: `X^4 + C a * X^3 + C b * X^2 + C c * X + C d` is monic of degree `≤ 4`. -/
private lemma monic_quartic {E : Type*} [Field E] (a b c d : E) :
    (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : Polynomial E).Monic ∧
      (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : Polynomial E).natDegree ≤ 4 := by
  have h1 : (C c * X : Polynomial E).degree ≤ (1 : ℕ) := by
    simpa using degree_C_mul_X_pow_le (1 : ℕ) c
  have h2 : (C b * X ^ 2 : Polynomial E).degree ≤ (2 : ℕ) :=
    degree_C_mul_X_pow_le (2 : ℕ) b
  have h3 : (C a * X ^ 3 : Polynomial E).degree ≤ (3 : ℕ) :=
    degree_C_mul_X_pow_le (3 : ℕ) a
  have hlt : (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : Polynomial E).degree <
      (X ^ 4 : Polynomial E).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt h3 (WithBot.coe_lt_coe.mpr (by decide))
        · exact lt_of_le_of_lt h2 (WithBot.coe_lt_coe.mpr (by decide))
      · exact lt_of_le_of_lt h1 (WithBot.coe_lt_coe.mpr (by decide))
    · exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (by decide))
  have hmon : (X ^ 4 + (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) : Polynomial E).Monic :=
    (monic_X_pow 4).add_of_left hlt
  have hdeg : (X ^ 4 + (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) : Polynomial E).natDegree ≤ 4 := by
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  simpa [add_assoc] using And.intro hmon hdeg

/-- A polynomial in `MvPolynomial (Fin 4) K` evaluating to a nonzero value maps to a nonzero
element of `RatField K 4`. -/
private lemma algebraMap_ne_zero_of_eval4 {K : Type} [Field K]
    (P : MvPolynomial (Fin 4) K) (v : Fin 4 → K) (hv : MvPolynomial.eval v P ≠ 0) :
    algebraMap (MvPolynomial (Fin 4) K) (RatField K 4) P ≠ 0 := by
  intro h
  have hP : P = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 4) K) (RatField K 4) (by simpa using h)
  rw [hP, map_zero] at hv
  exact hv rfl

/-- Trivial subgroup `⊥` has rational fixed field `RatField K n`. -/
private lemma rational_bot (K : Type) [Field K] (n : ℕ) :
    Nonempty (IntermediateField.fixedField
      ((⊥ : Subgroup (Equiv.Perm (Fin n))).map (permAction K n)) ≃ₐ[K] RatField K n) := by
  rw [Subgroup.map_bot, IntermediateField.fixedField_bot]
  exact ⟨IntermediateField.topEquiv⟩

/-! ### Canonical permutations and subgroups of `Equiv.Perm (Fin 4)` -/

private def swap01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
private def swap12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
private def swap02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
private def swap23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
private def swap03 : Equiv.Perm (Fin 4) := Equiv.swap 0 3
private def swap13 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
private def dswap01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def dswap02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def dswap03 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
private def cycle3_4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
private def cycle4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨v, hv⟩
  interval_cases v <;> simp

private lemma subS3_cases (σ : Equiv.Perm (Fin 4)) (h3 : σ 3 = 3) :
    σ = 1 ∨ σ = swap01 ∨ σ = swap12 ∨ σ = swap02 ∨ σ = cycle3_4 ∨ σ = cycle3_4⁻¹ := by
  have hne : ∀ {a b : Fin 4}, a ≠ b → σ a ≠ σ b := fun h hab => h (σ.injective hab)
  have h03 : σ 0 ≠ 3 := h3 ▸ hne (by decide)
  have h13 : σ 1 ≠ 3 := h3 ▸ hne (by decide)
  have h23 : σ 2 ≠ 3 := h3 ▸ hne (by decide)
  have h01 : σ 0 ≠ σ 1 := hne (by decide)
  have h02 : σ 0 ≠ σ 2 := hne (by decide)
  have h12 : σ 1 ≠ σ 2 := hne (by decide)
  rcases fin4_cases (σ 0) with h0 | h0 | h0 | h0 <;>
  rcases fin4_cases (σ 1) with h1 | h1 | h1 | h1 <;>
  rcases fin4_cases (σ 2) with h2 | h2 | h2 | h2
  all_goals first
    | exact absurd h0 h03
    | exact absurd h1 h13
    | exact absurd h2 h23
    | exact absurd (h0.trans h1.symm) h01
    | exact absurd (h0.trans h2.symm) h02
    | exact absurd (h1.trans h2.symm) h12
    | (left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide) | (rw [h3]; decide))
    | (right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide) | (rw [h3]; decide))
    | (right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide) | (rw [h3]; decide))
    | (right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide) | (rw [h3]; decide))
    | (right; right; right; right; left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide) | (rw [h3]; decide))
    | (right; right; right; right; right; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide) | (rw [h3]; decide))

/-- Every permutation in `S_4` factors as `v * s` with `v ∈ V_4` and `s ∈ S_3`. -/
private lemma perm4_factor (σ : Equiv.Perm (Fin 4)) :
    ∃ v : Equiv.Perm (Fin 4), (v = 1 ∨ v = dswap01 ∨ v = dswap02 ∨ v = dswap03) ∧
      ∃ s : Equiv.Perm (Fin 4),
        (s = 1 ∨ s = swap01 ∨ s = swap12 ∨ s = swap02 ∨ s = cycle3_4 ∨ s = cycle3_4⁻¹) ∧
        σ = v * s := by
  rcases fin4_cases (σ 3) with h3 | h3 | h3 | h3
  · refine ⟨dswap03, Or.inr (Or.inr (Or.inr rfl)), dswap03 * σ, ?_, ?_⟩
    · have hs : (dswap03 * σ) 3 = 3 := by change dswap03 (σ 3) = 3; rw [h3]; decide
      exact subS3_cases (dswap03 * σ) hs
    · have hsq : dswap03 * dswap03 = 1 := by decide
      rw [← mul_assoc, hsq, one_mul]
  · refine ⟨dswap02, Or.inr (Or.inr (Or.inl rfl)), dswap02 * σ, ?_, ?_⟩
    · have hs : (dswap02 * σ) 3 = 3 := by change dswap02 (σ 3) = 3; rw [h3]; decide
      exact subS3_cases (dswap02 * σ) hs
    · have hsq : dswap02 * dswap02 = 1 := by decide
      rw [← mul_assoc, hsq, one_mul]
  · refine ⟨dswap01, Or.inr (Or.inl rfl), dswap01 * σ, ?_, ?_⟩
    · have hs : (dswap01 * σ) 3 = 3 := by change dswap01 (σ 3) = 3; rw [h3]; decide
      exact subS3_cases (dswap01 * σ) hs
    · have hsq : dswap01 * dswap01 = 1 := by decide
      rw [← mul_assoc, hsq, one_mul]
  · exact ⟨1, Or.inl rfl, σ, subS3_cases σ h3, (one_mul σ).symm⟩

/-- Non-normal Klein four-group `⟨(0 1), (2 3)⟩` in `S_4`. -/
private def subV4' : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0)}
  mul_mem' := by
    intro a b ha hb
    change (a (b 0) = 0 ∧ a (b 1) = 1) ∨ (a (b 0) = 1 ∧ a (b 1) = 0)
    rcases ha with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;> rcases hb with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;>
      simp [ha0, ha1, hb0, hb1]
  one_mem' := Or.inl ⟨rfl, rfl⟩
  inv_mem' := by
    intro a ha
    change (a⁻¹ 0 = 0 ∧ a⁻¹ 1 = 1) ∨ (a⁻¹ 0 = 1 ∧ a⁻¹ 1 = 0)
    rcases ha with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
    · left
      exact ⟨(Equiv.symm_apply_eq a).mpr ha0.symm, (Equiv.symm_apply_eq a).mpr ha1.symm⟩
    · right
      exact ⟨(Equiv.symm_apply_eq a).mpr ha1.symm, (Equiv.symm_apply_eq a).mpr ha0.symm⟩

/-- Normal Klein four-group `V_4 = {1, (0 1)(2 3), (0 2)(1 3), (0 3)(1 2)}` in `S_4`. -/
private def subV4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | σ = 1 ∨ σ = dswap01 ∨ σ = dswap02 ∨ σ = dswap03}
  mul_mem' := by
    intro a b ha hb
    change a * b = 1 ∨ a * b = dswap01 ∨ a * b = dswap02 ∨ a * b = dswap03
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  one_mem' := Or.inl rfl
  inv_mem' := by
    intro a ha
    change a⁻¹ = 1 ∨ a⁻¹ = dswap01 ∨ a⁻¹ = dswap02 ∨ a⁻¹ = dswap03
    rcases ha with rfl | rfl | rfl | rfl <;> decide

/-- Point stabilizer `S_3 = {σ ∈ S_4 | σ 3 = 3}` in `S_4`. -/
private def subS3 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | σ 3 = 3}
  mul_mem' := by intro a b ha hb; change a (b 3) = 3; rw [hb, ha]
  one_mem' := rfl
  inv_mem' := by intro a ha; change a⁻¹ 3 = 3; exact (Equiv.symm_apply_eq a).mpr ha.symm

/-- Dihedral Sylow 2-subgroup `D_4 = C_{S_4}((0 1)(2 3))` in `S_4`. -/
private def subD4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | σ * dswap01 = dswap01 * σ}
  mul_mem' := by
    intro a b ha hb
    change a * b * dswap01 = dswap01 * (a * b)
    calc
      a * b * dswap01 = a * (b * dswap01) := mul_assoc _ _ _
      _ = a * (dswap01 * b) := by rw [hb]
      _ = a * dswap01 * b := (mul_assoc _ _ _).symm
      _ = dswap01 * a * b := by rw [ha]
      _ = dswap01 * (a * b) := mul_assoc _ _ _
  one_mem' := by change 1 * dswap01 = dswap01 * 1; simp
  inv_mem' := by
    intro a ha
    change a⁻¹ * dswap01 = dswap01 * a⁻¹
    have h1 : a⁻¹ * (a * dswap01) * a⁻¹ = a⁻¹ * (dswap01 * a) * a⁻¹ := by rw [ha]
    simpa [mul_assoc] using h1.symm

/-- Alternating group `A_4 = {σ ∈ S_4 | sign σ = 1}`. -/
private def subA4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | Equiv.Perm.sign σ = 1}
  mul_mem' := by intro a b ha hb; change Equiv.Perm.sign (a * b) = 1; rw [map_mul, ha, hb, mul_one]
  one_mem' := map_one _
  inv_mem' := by intro a ha; change Equiv.Perm.sign a⁻¹ = 1; rw [map_inv, ha, inv_one]

private lemma sign_dswap01 : Equiv.Perm.sign dswap01 = 1 := by
  simp [dswap01, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]

private lemma sign_dswap02 : Equiv.Perm.sign dswap02 = 1 := by
  simp [dswap02, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]

private lemma sign_dswap03 : Equiv.Perm.sign dswap03 = 1 := by
  simp [dswap03, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]

private lemma sign_swap01 : Equiv.Perm.sign swap01 = -1 :=
  Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)

private lemma sign_swap12 : Equiv.Perm.sign swap12 = -1 :=
  Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)

private lemma sign_swap02 : Equiv.Perm.sign swap02 = -1 :=
  Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2)

private lemma sign_cycle3_4 : Equiv.Perm.sign cycle3_4 = 1 := by
  simp [cycle3_4, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]

private lemma sign_cycle3_4_inv : Equiv.Perm.sign cycle3_4⁻¹ = 1 := by
  rw [map_inv, sign_cycle3_4, inv_one]

private lemma mem_subA4_iff (σ : Equiv.Perm (Fin 4)) :
    σ ∈ subA4 ↔ ∃ v : Equiv.Perm (Fin 4),
      (v = 1 ∨ v = dswap01 ∨ v = dswap02 ∨ v = dswap03) ∧
      ∃ s : Equiv.Perm (Fin 4), (s = 1 ∨ s = cycle3_4 ∨ s = cycle3_4⁻¹) ∧ σ = v * s := by
  constructor
  · intro hσ
    obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor σ
    have hv1 : Equiv.Perm.sign v = 1 := by
      rcases hv with rfl | rfl | rfl | rfl
      · exact map_one _
      · exact sign_dswap01
      · exact sign_dswap02
      · exact sign_dswap03
    have hs1 : Equiv.Perm.sign s = 1 := by
      have hm : Equiv.Perm.sign (v * s) = 1 := hσ
      rw [map_mul, hv1, one_mul] at hm
      exact hm
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨v, hv, 1, Or.inl rfl, rfl⟩
    · rw [sign_swap01] at hs1; exact absurd hs1 (by decide)
    · rw [sign_swap12] at hs1; exact absurd hs1 (by decide)
    · rw [sign_swap02] at hs1; exact absurd hs1 (by decide)
    · exact ⟨v, hv, cycle3_4, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨v, hv, cycle3_4⁻¹, Or.inr (Or.inr rfl), rfl⟩
  · rintro ⟨v, hv, s, hs, rfl⟩
    change Equiv.Perm.sign (v * s) = 1
    rw [map_mul]
    have hv1 : Equiv.Perm.sign v = 1 := by
      rcases hv with rfl | rfl | rfl | rfl
      · exact map_one _
      · exact sign_dswap01
      · exact sign_dswap02
      · exact sign_dswap03
    have hs1 : Equiv.Perm.sign s = 1 := by
      rcases hs with rfl | rfl | rfl
      · exact map_one _
      · exact sign_cycle3_4
      · exact sign_cycle3_4_inv
    rw [hv1, hs1, mul_one]

private lemma card_subgroup_eq_finset {α : Type*} [Group α] [DecidableEq α]
    (H : Subgroup α) (S : Finset α) (hmem : ∀ x, x ∈ H ↔ x ∈ S) :
    Nat.card H = S.card := by
  have heqv : H ≃ S :=
    { toFun := fun x => ⟨x.1, (hmem x.1).mp x.2⟩
      invFun := fun y => ⟨y.1, (hmem y.1).mpr y.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma card_subV4' : Nat.card subV4' = 4 := by
  let S : Finset (Equiv.Perm (Fin 4)) := {1, swap01, swap23, dswap01}
  have hS : S.card = 4 := by decide
  refine (card_subgroup_eq_finset subV4' S fun σ => ?_).trans hS
  constructor
  · intro hσ
    change (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) at hσ
    obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor σ
    rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hσ (by decide) | (simp only [S, Finset.mem_insert, Finset.mem_singleton]; decide)
  · intro hσ
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hσ
    change (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0)
    rcases hσ with rfl | rfl | rfl | rfl <;> decide

private lemma card_subV4 : Nat.card subV4 = 4 := by
  let S : Finset (Equiv.Perm (Fin 4)) := {1, dswap01, dswap02, dswap03}
  have hS : S.card = 4 := by decide
  refine (card_subgroup_eq_finset subV4 S fun σ => ?_).trans hS
  simp only [S, Finset.mem_insert, Finset.mem_singleton]; rfl

private lemma card_subS3 : Nat.card subS3 = 6 := by
  let S : Finset (Equiv.Perm (Fin 4)) := {1, swap01, swap12, swap02, cycle3_4, cycle3_4⁻¹}
  have hS : S.card = 6 := by decide
  refine (card_subgroup_eq_finset subS3 S fun σ => ?_).trans hS
  constructor
  · intro hσ
    have hc := subS3_cases σ hσ
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    exact hc
  · intro hσ
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hσ
    change σ 3 = 3
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma card_subD4 : Nat.card subD4 = 8 := by
  let S : Finset (Equiv.Perm (Fin 4)) :=
    {1, dswap01, dswap02, dswap03, swap01, dswap01 * swap01, dswap02 * swap01, dswap03 * swap01}
  have hS : S.card = 8 := by decide
  refine (card_subgroup_eq_finset subD4 S fun σ => ?_).trans hS
  constructor
  · intro hσ
    change σ * dswap01 = dswap01 * σ at hσ
    obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor σ
    rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hσ (by decide) | (simp only [S, Finset.mem_insert, Finset.mem_singleton]; decide)
  · intro hσ
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hσ
    change σ * dswap01 = dswap01 * σ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma card_subA4 : Nat.card subA4 = 12 := by
  let S : Finset (Equiv.Perm (Fin 4)) :=
    {1, dswap01, dswap02, dswap03,
      cycle3_4, dswap01 * cycle3_4, dswap02 * cycle3_4, dswap03 * cycle3_4,
      cycle3_4⁻¹, dswap01 * cycle3_4⁻¹, dswap02 * cycle3_4⁻¹, dswap03 * cycle3_4⁻¹}
  have hS : S.card = 12 := by decide
  refine (card_subgroup_eq_finset subA4 S fun σ => ?_).trans hS
  rw [mem_subA4_iff]
  constructor
  · rintro ⟨v, hv, s, hs, rfl⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> decide
  · intro hσ
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp⟩
    · exact ⟨dswap01, Or.inr (Or.inl rfl), 1, Or.inl rfl, by simp⟩
    · exact ⟨dswap02, Or.inr (Or.inr (Or.inl rfl)), 1, Or.inl rfl, by simp⟩
    · exact ⟨dswap03, Or.inr (Or.inr (Or.inr rfl)), 1, Or.inl rfl, by simp⟩
    · exact ⟨1, Or.inl rfl, cycle3_4, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨dswap01, Or.inr (Or.inl rfl), cycle3_4, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨dswap02, Or.inr (Or.inr (Or.inl rfl)), cycle3_4, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨dswap03, Or.inr (Or.inr (Or.inr rfl)), cycle3_4, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨1, Or.inl rfl, cycle3_4⁻¹, Or.inr (Or.inr rfl), by simp⟩
    · exact ⟨dswap01, Or.inr (Or.inl rfl), cycle3_4⁻¹, Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨dswap02, Or.inr (Or.inr (Or.inl rfl)), cycle3_4⁻¹, Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨dswap03, Or.inr (Or.inr (Or.inr rfl)), cycle3_4⁻¹, Or.inr (Or.inr rfl), rfl⟩

/-! ### Rationality of Fixed Fields for the 11 Conjugacy Classes in `S_4` -/

/-- Class 2: transposition `⟨(0 1)⟩` in `S_4`. -/
private lemma rational_swap01_four (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      ((Subgroup.zpowers swap01).map (permAction K 4)) ≃ₐ[K] RatField K 4) := by
  let x0 : RatField K 4 := var 0
  let x1 : RatField K 4 := var 1
  let x2 : RatField K 4 := var 2
  let x3 : RatField K 4 := var 3
  let u : Fin 4 → RatField K 4 := ![x0 + x1, x0 * x1, x2, x3]
  let E := IntermediateField.adjoin K (Set.range u)
  have hu0 : x0 + x1 ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have hu1 : x0 * x1 ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have hu2 : x2 ∈ E := IntermediateField.subset_adjoin K _ ⟨2, rfl⟩
  have hu3 : x3 ∈ E := IntermediateField.subset_adjoin K _ ⟨3, rfl⟩
  have hfix : ∀ i : Fin 4, ∀ σ ∈ Subgroup.zpowers swap01,
      permAction K 4 σ (u i) = u i := by
    have h0 : swap01 0 = 1 := by decide
    have h1 : swap01 1 = 0 := by decide
    have h2 : swap01 2 = 2 := by decide
    have h3 : swap01 3 = 3 := by decide
    intro i
    apply permAction_zpowers_fix
    match i with
    | 0 => change permAction K 4 swap01 (x0 + x1) = x0 + x1; simp [x0, x1, h0, h1]; ring
    | 1 => change permAction K 4 swap01 (x0 * x1) = x0 * x1; simp [x0, x1, h0, h1]; ring
    | 2 => change permAction K 4 swap01 x2 = x2; simp [x2, h2]
    | 3 => change permAction K 4 swap01 x3 = x3; simp [x3, h3]
  let b : E := -⟨x0 + x1, hu0⟩
  let c : E := ⟨x0 * x1, hu1⟩
  let p : Polynomial E := X ^ 2 + C b * X + C c
  have ⟨hmon, hdeg⟩ := monic_quad b c
  have hroot : Polynomial.aeval x0 p = 0 := by
    simp [p, b, c, map_add, map_mul, map_pow]; ring
  have htop : E⟮x0⟯ = ⊤ := by
    apply eq_top_of_var_mem _ (fun c => (E⟮x0⟯).algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩)
    intro i
    match i with
    | 0 => exact IntermediateField.mem_adjoin_simple_self E x0
    | 1 =>
      have hx1 : x1 = algebraMap E (RatField K 4) ⟨x0 + x1, hu0⟩ - x0 := by
        change x1 = (x0 + x1) - x0; ring
      rw [show var (1 : Fin 4) = x1 from rfl, hx1]
      exact (E⟮x0⟯).sub_mem ((E⟮x0⟯).algebraMap_mem _) (IntermediateField.mem_adjoin_simple_self E x0)
    | 2 => exact (E⟮x0⟯).algebraMap_mem ⟨x2, hu2⟩
    | 3 => exact (E⟮x0⟯).algebraMap_mem ⟨x3, hu3⟩
  obtain ⟨hfd, hfin⟩ := finite_and_finrank_le_of_adjoin_eq_top x0 p hmon hroot htop
  have hcard : Nat.card (Subgroup.zpowers swap01) = 2 := by
    rw [Nat.card_zpowers]
    have hpow : swap01 ^ 2 = 1 := by decide
    have hne1 : swap01 ≠ 1 := by decide
    have hdvd : orderOf swap01 ∣ 2 := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf swap01 := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hne_one : orderOf swap01 ≠ 1 := fun h1 => hne1 (orderOf_eq_one_iff.mp h1)
    have hle2 : orderOf swap01 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  exact rational_of_generators _ u hfix hfd (by rw [hcard]; exact le_trans hfin hdeg)

/-- Class 3: double transposition `⟨(0 1)(2 3)⟩` in `S_4` (characteristic-free). -/
private lemma rational_dswap01_four (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      ((Subgroup.zpowers dswap01).map (permAction K 4)) ≃ₐ[K] RatField K 4) := by
  let x0 : RatField K 4 := var 0
  let x1 : RatField K 4 := var 1
  let x2 : RatField K 4 := var 2
  let x3 : RatField K 4 := var 3
  have hx01 : x0 - x1 ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 0) - algebraMap _ _ (MvPolynomial.X 1) ≠ 0
    rw [← map_sub]
    exact algebraMap_ne_zero_of_eval4 _ ![1, 0, 0, 0] (by simp)
  let u : Fin 4 → RatField K 4 := ![x0 + x1, x0 * x1, x2 + x3, x0 * x2 + x1 * x3]
  let E := IntermediateField.adjoin K (Set.range u)
  have hu0 : x0 + x1 ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have hu1 : x0 * x1 ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have hu2 : x2 + x3 ∈ E := IntermediateField.subset_adjoin K _ ⟨2, rfl⟩
  have hu3 : x0 * x2 + x1 * x3 ∈ E := IntermediateField.subset_adjoin K _ ⟨3, rfl⟩
  have hfix : ∀ i : Fin 4, ∀ σ ∈ Subgroup.zpowers dswap01,
      permAction K 4 σ (u i) = u i := by
    have h0 : dswap01 0 = 1 := by decide
    have h1 : dswap01 1 = 0 := by decide
    have h2 : dswap01 2 = 3 := by decide
    have h3 : dswap01 3 = 2 := by decide
    intro i
    apply permAction_zpowers_fix
    match i with
    | 0 => change permAction K 4 dswap01 (x0 + x1) = x0 + x1; simp [x0, x1, h0, h1]; ring
    | 1 => change permAction K 4 dswap01 (x0 * x1) = x0 * x1; simp [x0, x1, h0, h1]; ring
    | 2 => change permAction K 4 dswap01 (x2 + x3) = x2 + x3; simp [x2, x3, h2, h3]; ring
    | 3 =>
      change permAction K 4 dswap01 (x0 * x2 + x1 * x3) = x0 * x2 + x1 * x3
      simp [x0, x1, x2, x3, h0, h1, h2, h3]; ring
  let b : E := -⟨x0 + x1, hu0⟩
  let c : E := ⟨x0 * x1, hu1⟩
  let p : Polynomial E := X ^ 2 + C b * X + C c
  have ⟨hmon, hdeg⟩ := monic_quad b c
  have hroot : Polynomial.aeval x0 p = 0 := by
    simp [p, b, c, map_add, map_mul, map_pow]; ring
  have htop : E⟮x0⟯ = ⊤ := by
    have hx0_mem : x0 ∈ E⟮x0⟯ := IntermediateField.mem_adjoin_simple_self E x0
    have hx1_mem : x1 ∈ E⟮x0⟯ := by
      have hx1 : x1 = (x0 + x1) - x0 := by ring
      rw [hx1]
      exact (E⟮x0⟯).sub_mem ((E⟮x0⟯).algebraMap_mem ⟨x0 + x1, hu0⟩) hx0_mem
    have hx2_mem : x2 ∈ E⟮x0⟯ := by
      have hx2 : x2 = ((x0 * x2 + x1 * x3) - x1 * (x2 + x3)) / (x0 - x1) := by
        field_simp [hx01]; ring
      rw [hx2]
      exact (E⟮x0⟯).div_mem
        ((E⟮x0⟯).sub_mem ((E⟮x0⟯).algebraMap_mem ⟨x0 * x2 + x1 * x3, hu3⟩)
          ((E⟮x0⟯).mul_mem hx1_mem ((E⟮x0⟯).algebraMap_mem ⟨x2 + x3, hu2⟩)))
        ((E⟮x0⟯).sub_mem hx0_mem hx1_mem)
    have hx3_mem : x3 ∈ E⟮x0⟯ := by
      have hx3 : x3 = (x2 + x3) - x2 := by ring
      rw [hx3]
      exact (E⟮x0⟯).sub_mem ((E⟮x0⟯).algebraMap_mem ⟨x2 + x3, hu2⟩) hx2_mem
    apply eq_top_of_var_mem _ (fun c => (E⟮x0⟯).algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩)
    intro i
    match i with
    | 0 => exact hx0_mem
    | 1 => exact hx1_mem
    | 2 => exact hx2_mem
    | 3 => exact hx3_mem
  obtain ⟨hfd, hfin⟩ := finite_and_finrank_le_of_adjoin_eq_top x0 p hmon hroot htop
  have hcard : Nat.card (Subgroup.zpowers dswap01) = 2 := by
    rw [Nat.card_zpowers]
    have hpow : dswap01 ^ 2 = 1 := by decide
    have hne1 : dswap01 ≠ 1 := by decide
    have hdvd : orderOf dswap01 ∣ 2 := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf dswap01 := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hne_one : orderOf dswap01 ≠ 1 := fun h1 => hne1 (orderOf_eq_one_iff.mp h1)
    have hle2 : orderOf dswap01 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  exact rational_of_generators _ u hfix hfd (by rw [hcard]; exact le_trans hfin hdeg)

/-- Class 4: 3-cycle `⟨(0 1 2)⟩` in `S_4` (characteristic-free). -/
private lemma rational_cycle3_four (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      ((Subgroup.zpowers cycle3_4).map (permAction K 4)) ≃ₐ[K] RatField K 4) := by
  let x : RatField K 4 := var 0
  let y : RatField K 4 := var 1
  let z : RatField K 4 := var 2
  let w : RatField K 4 := var 3
  have hxy : x - y ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 0) - algebraMap _ _ (MvPolynomial.X 1) ≠ 0
    rw [← map_sub]; exact algebraMap_ne_zero_of_eval4 _ ![1, 0, 0, 0] (by simp)
  have hyz : y - z ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 1) - algebraMap _ _ (MvPolynomial.X 2) ≠ 0
    rw [← map_sub]; exact algebraMap_ne_zero_of_eval4 _ ![0, 1, 0, 0] (by simp)
  have hzx : z - x ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 2) - algebraMap _ _ (MvPolynomial.X 0) ≠ 0
    rw [← map_sub]; exact algebraMap_ne_zero_of_eval4 _ ![0, 0, 1, 0] (by simp)
  let t : RatField K 4 := (x - y) / (y - z)
  let t1 : RatField K 4 := (y - z) / (z - x)
  let t2 : RatField K 4 := (z - x) / (x - y)
  have ht_ne : t ≠ 0 := div_ne_zero hxy hyz
  have ht_add1_eq : t + 1 = -(z - x) / (y - z) := by dsimp only [t]; field_simp [hyz]; ring
  have ht_add1_ne : t + 1 ≠ 0 := by rw [ht_add1_eq]; exact div_ne_zero (neg_ne_zero.mpr hzx) hyz
  have ht1_eq : t1 = -1 / (t + 1) := by rw [ht_add1_eq]; dsimp only [t1]; field_simp [hyz, hzx]
  have ht2_eq : t2 = -(t + 1) / t := by rw [ht_add1_eq]; dsimp only [t, t2]; field_simp [hxy, hyz]
  have hquad_ne : t ^ 2 + t + 1 ≠ 0 := by
    have hnum : (x - y) ^ 2 + (x - y) * (y - z) + (y - z) ^ 2 ≠ 0 := by
      let P : MvPolynomial (Fin 4) K :=
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 +
        (MvPolynomial.X 0 - MvPolynomial.X 1) * (MvPolynomial.X 1 - MvPolynomial.X 2) +
        (MvPolynomial.X 1 - MvPolynomial.X 2) ^ 2
      have hP : algebraMap (MvPolynomial (Fin 4) K) (RatField K 4) P ≠ 0 :=
        algebraMap_ne_zero_of_eval4 P ![1, 0, 0, 0] (by simp [P])
      simpa [P, x, y, z, var] using hP
    have h : t ^ 2 + t + 1 = ((x - y) ^ 2 + (x - y) * (y - z) + (y - z) ^ 2) / (y - z) ^ 2 := by
      dsimp only [t]; field_simp [hyz]
    rw [h]; exact div_ne_zero hnum (pow_ne_zero 2 hyz)
  let u0 : RatField K 4 := t + t1 + t2
  let u1 : RatField K 4 := x * t + y * t1 + z * t2
  let u2 : RatField K 4 :=
    (x - y) ^ 2 / (y - z) + (y - z) ^ 2 / (z - x) + (z - x) ^ 2 / (x - y)
  have hu0_ne : u0 ≠ 0 := by
    have hnum : (x - y) ^ 2 * (z - x) + (y - z) ^ 2 * (x - y) + (z - x) ^ 2 * (y - z) ≠ 0 := by
      let P : MvPolynomial (Fin 4) K :=
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 * (MvPolynomial.X 2 - MvPolynomial.X 0) +
        (MvPolynomial.X 1 - MvPolynomial.X 2) ^ 2 * (MvPolynomial.X 0 - MvPolynomial.X 1) +
        (MvPolynomial.X 2 - MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1 - MvPolynomial.X 2)
      have hP : algebraMap (MvPolynomial (Fin 4) K) (RatField K 4) P ≠ 0 :=
        algebraMap_ne_zero_of_eval4 P ![1, 0, 0, 0] (by simp [P])
      simpa [P, x, y, z, var] using hP
    have h : u0 =
        ((x - y) ^ 2 * (z - x) + (y - z) ^ 2 * (x - y) + (z - x) ^ 2 * (y - z)) /
          ((y - z) * (z - x) * (x - y)) := by
      dsimp only [u0, t, t1, t2]; field_simp [hxy, hyz, hzx]
    rw [h]; exact div_ne_zero hnum (mul_ne_zero (mul_ne_zero hyz hzx) hxy)
  let u : Fin 4 → RatField K 4 := ![u0, u1, u2, w]
  let E := IntermediateField.adjoin K (Set.range u)
  have hu0 : u0 ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have hu1 : u1 ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have hu2 : u2 ∈ E := IntermediateField.subset_adjoin K _ ⟨2, rfl⟩
  have hu3 : w ∈ E := IntermediateField.subset_adjoin K _ ⟨3, rfl⟩
  have hfix : ∀ i : Fin 4, ∀ σ ∈ Subgroup.zpowers cycle3_4,
      permAction K 4 σ (u i) = u i := by
    have hc0 : cycle3_4 0 = 1 := by decide
    have hc1 : cycle3_4 1 = 2 := by decide
    have hc2 : cycle3_4 2 = 0 := by decide
    have hc3 : cycle3_4 3 = 3 := by decide
    have hφx : permAction K 4 cycle3_4 x = y := by simp [x, y, hc0]
    have hφy : permAction K 4 cycle3_4 y = z := by simp [y, z, hc1]
    have hφz : permAction K 4 cycle3_4 z = x := by simp [z, x, hc2]
    have hφw : permAction K 4 cycle3_4 w = w := by simp [w, hc3]
    intro i
    apply permAction_zpowers_fix
    match i with
    | 0 =>
      change permAction K 4 cycle3_4 u0 = u0
      simp only [u0, t, t1, t2, map_add, map_div₀, map_sub, hφx, hφy, hφz]; ring
    | 1 =>
      change permAction K 4 cycle3_4 u1 = u1
      simp only [u1, t, t1, t2, map_add, map_mul, map_div₀, map_sub, hφx, hφy, hφz]; ring
    | 2 =>
      change permAction K 4 cycle3_4 u2 = u2
      simp only [u2, map_add, map_div₀, map_pow, map_sub, hφx, hφy, hφz]; ring
    | 3 => exact hφw
  let a : E := -⟨u0, hu0⟩
  let b : E := -(⟨u0, hu0⟩ + 3)
  let c : E := -1
  let p : Polynomial E := X ^ 3 + C a * X ^ 2 + C b * X + C c
  have ⟨hmon, hdeg⟩ := monic_cubic a b c
  have hroot : Polynomial.aeval t p = 0 := by
    have hval : t ^ 3 - u0 * t ^ 2 - (u0 + 3) * t - 1 = 0 := by
      have hu0_eq : u0 = t + (-1 / (t + 1)) + (-(t + 1) / t) := by
        dsimp only [u0]; rw [ht1_eq, ht2_eq]
      rw [hu0_eq]; field_simp [ht_ne, ht_add1_ne]; ring
    simp only [p, a, b, c, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat,
      Polynomial.aeval_X, Polynomial.aeval_C]
    change t ^ 3 + (-u0) * t ^ 2 + (-(u0 + 3)) * t + (-1) = 0
    linear_combination hval
  have htop : E⟮t⟯ = ⊤ := by
    have ht_mem : t ∈ E⟮t⟯ := IntermediateField.mem_adjoin_simple_self E t
    have hu0_mem : u0 ∈ E⟮t⟯ := (E⟮t⟯).algebraMap_mem ⟨u0, hu0⟩
    have hu1_mem : u1 ∈ E⟮t⟯ := (E⟮t⟯).algebraMap_mem ⟨u1, hu1⟩
    have hu2_mem : u2 ∈ E⟮t⟯ := (E⟮t⟯).algebraMap_mem ⟨u2, hu2⟩
    have hyz_eq : y - z = u2 * t * (t + 1) / (t ^ 2 + t + 1) ^ 2 := by
      have hu2_eq : u2 = (y - z) * (t ^ 2 + t + 1) ^ 2 / (t * (t + 1)) := by
        have hxz : x - z ≠ 0 := fun h => hzx (by linear_combination -h)
        dsimp only [u2, t]; field_simp [hxy, hyz, hzx, hxz]; ring
      rw [hu2_eq]
      have hden : (t ^ 2 + t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hquad_ne
      have hden2 : t * (t + 1) ≠ 0 := mul_ne_zero ht_ne ht_add1_ne
      rw [mul_assoc, div_mul_cancel₀ _ hden2, mul_div_cancel_right₀ _ hden]
    have hyz_mem : y - z ∈ E⟮t⟯ := by
      rw [hyz_eq]
      exact (E⟮t⟯).div_mem
        ((E⟮t⟯).mul_mem ((E⟮t⟯).mul_mem hu2_mem ht_mem) ((E⟮t⟯).add_mem ht_mem (E⟮t⟯).one_mem))
        ((E⟮t⟯).pow_mem ((E⟮t⟯).add_mem ((E⟮t⟯).add_mem ((E⟮t⟯).pow_mem ht_mem 2) ht_mem)
          (E⟮t⟯).one_mem) 2)
    have hy_eq : y = (u1 - (y - z) * (t ^ 2 + (t + 1) / t)) / u0 := by
      have hu1_eq : u1 = y * u0 + (y - z) * (t ^ 2 + (t + 1) / t) := by
        have hx_eq : x = y + t * (y - z) := by dsimp only [t]; field_simp [hyz]; ring
        have hz_eq : z = y - (y - z) := by ring
        dsimp only [u1, u0]; rw [ht1_eq, ht2_eq]
        conv_lhs => rw [hx_eq, hz_eq]
        field_simp [ht_ne, ht_add1_ne]; ring
      rw [hu1_eq]; field_simp [hu0_ne]; ring
    have hy_mem : y ∈ E⟮t⟯ := by
      rw [hy_eq]
      exact (E⟮t⟯).div_mem
        ((E⟮t⟯).sub_mem hu1_mem
          ((E⟮t⟯).mul_mem hyz_mem
            ((E⟮t⟯).add_mem ((E⟮t⟯).pow_mem ht_mem 2)
              ((E⟮t⟯).div_mem ((E⟮t⟯).add_mem ht_mem (E⟮t⟯).one_mem) ht_mem))))
        hu0_mem
    have hx_mem : x ∈ E⟮t⟯ := by
      have hx_eq : x = y + t * (y - z) := by dsimp only [t]; field_simp [hyz]; ring
      rw [hx_eq]; exact (E⟮t⟯).add_mem hy_mem ((E⟮t⟯).mul_mem ht_mem hyz_mem)
    have hz_mem : z ∈ E⟮t⟯ := by
      have hz_eq : z = y - (y - z) := by ring
      rw [hz_eq]; exact (E⟮t⟯).sub_mem hy_mem hyz_mem
    apply eq_top_of_var_mem _ (fun c => (E⟮t⟯).algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩)
    intro i
    match i with
    | 0 => exact hx_mem
    | 1 => exact hy_mem
    | 2 => exact hz_mem
    | 3 => exact (E⟮t⟯).algebraMap_mem ⟨w, hu3⟩
  obtain ⟨hfd, hfin⟩ := finite_and_finrank_le_of_adjoin_eq_top t p hmon hroot htop
  have hcard : Nat.card (Subgroup.zpowers cycle3_4) = 3 := by
    rw [Nat.card_zpowers]
    have hpow : cycle3_4 ^ 3 = 1 := by decide
    have hne1 : cycle3_4 ≠ 1 := by decide
    have hdvd : orderOf cycle3_4 ∣ 3 := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf cycle3_4 := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hne_one : orderOf cycle3_4 ≠ 1 := fun h1 => hne1 (orderOf_eq_one_iff.mp h1)
    have hle3 : orderOf cycle3_4 ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hne2 : orderOf cycle3_4 ≠ 2 := fun h2 => absurd (h2 ▸ hdvd) (by decide)
    omega
  exact rational_of_generators _ u hfix hfd (by rw [hcard]; exact le_trans hfin hdeg)

/-- Class 5: non-normal Klein four-group `subV4' = ⟨(0 1), (2 3)⟩` in `S_4`. -/
private lemma rational_subV4'_four (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      (subV4'.map (permAction K 4)) ≃ₐ[K] RatField K 4) := by
  let x0 : RatField K 4 := var 0
  let x1 : RatField K 4 := var 1
  let x2 : RatField K 4 := var 2
  let x3 : RatField K 4 := var 3
  let u : Fin 4 → RatField K 4 := ![x0 + x1, x0 * x1, x2 + x3, x2 * x3]
  let E := IntermediateField.adjoin K (Set.range u)
  have hu0 : x0 + x1 ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have hu1 : x0 * x1 ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have hu2 : x2 + x3 ∈ E := IntermediateField.subset_adjoin K _ ⟨2, rfl⟩
  have hu3 : x2 * x3 ∈ E := IntermediateField.subset_adjoin K _ ⟨3, rfl⟩
  have hfix : ∀ i : Fin 4, ∀ σ ∈ subV4', permAction K 4 σ (u i) = u i := by
    have hmem : ∀ σ : Equiv.Perm (Fin 4), σ ∈ subV4' →
        (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3) ∨
        (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 3 ∧ σ 3 = 2) ∨
        (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3) ∨
        (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 3 ∧ σ 3 = 2) := by
      intro σ hσ
      change (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) at hσ
      obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor σ
      rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hσ (by decide) | decide
    intro i σ hσ
    rcases hmem σ hσ with
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
    · match i with
      | 0 => change permAction K 4 σ (x0 + x1) = x0 + x1; simp [x0, x1, h0, h1]; try ring
      | 1 => change permAction K 4 σ (x0 * x1) = x0 * x1; simp [x0, x1, h0, h1]; try ring
      | 2 => change permAction K 4 σ (x2 + x3) = x2 + x3; simp [x2, x3, h2, h3]; try ring
      | 3 => change permAction K 4 σ (x2 * x3) = x2 * x3; simp [x2, x3, h2, h3]; try ring
  let p₁ : Polynomial E := X ^ 2 + C (-⟨x0 + x1, hu0⟩) * X + C ⟨x0 * x1, hu1⟩
  have ⟨hmon₁, hdeg₁⟩ := monic_quad (-⟨x0 + x1, hu0⟩ : E) ⟨x0 * x1, hu1⟩
  have hroot₁ : Polynomial.aeval x0 p₁ = 0 := by simp [p₁, map_add, map_mul, map_pow]; ring
  obtain ⟨hfd₁, hfin₁⟩ := finite_and_finrank_adjoin_simple_le x0 p₁ hmon₁ hroot₁
  let E₁ := E⟮x0⟯
  have hu2E₁ : x2 + x3 ∈ E₁ := E₁.algebraMap_mem ⟨x2 + x3, hu2⟩
  have hu3E₁ : x2 * x3 ∈ E₁ := E₁.algebraMap_mem ⟨x2 * x3, hu3⟩
  let p₂ : Polynomial E₁ := X ^ 2 + C (-⟨x2 + x3, hu2E₁⟩) * X + C ⟨x2 * x3, hu3E₁⟩
  have ⟨hmon₂, hdeg₂⟩ := monic_quad (-⟨x2 + x3, hu2E₁⟩ : E₁) ⟨x2 * x3, hu3E₁⟩
  have hroot₂ : Polynomial.aeval x2 p₂ = 0 := by simp [p₂, map_add, map_mul, map_pow]; ring
  have htop₂ : E₁⟮x2⟯ = ⊤ := by
    have hx0_mem : x0 ∈ E₁⟮x2⟯ :=
      (E₁⟮x2⟯).algebraMap_mem ⟨x0, IntermediateField.mem_adjoin_simple_self E x0⟩
    have hx2_mem : x2 ∈ E₁⟮x2⟯ := IntermediateField.mem_adjoin_simple_self E₁ x2
    apply eq_top_of_var_mem _ (fun c =>
      (E₁⟮x2⟯).algebraMap_mem ⟨algebraMap K _ c, E₁.algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩⟩)
    intro i
    match i with
    | 0 => exact hx0_mem
    | 1 =>
      have hx1 : x1 = (x0 + x1) - x0 := by ring
      rw [show var (1 : Fin 4) = x1 from rfl, hx1]
      exact (E₁⟮x2⟯).sub_mem ((E₁⟮x2⟯).algebraMap_mem ⟨x0 + x1, E₁.algebraMap_mem ⟨x0 + x1, hu0⟩⟩) hx0_mem
    | 2 => exact hx2_mem
    | 3 =>
      have hx3 : x3 = (x2 + x3) - x2 := by ring
      rw [show var (3 : Fin 4) = x3 from rfl, hx3]
      exact (E₁⟮x2⟯).sub_mem ((E₁⟮x2⟯).algebraMap_mem ⟨x2 + x3, hu2E₁⟩) hx2_mem
  obtain ⟨hfd₂, hfin₂⟩ := finite_and_finrank_le_of_adjoin_eq_top x2 p₂ hmon₂ hroot₂ htop₂
  have : FiniteDimensional E E₁ := hfd₁
  have : FiniteDimensional E₁ (RatField K 4) := hfd₂
  have hfd : FiniteDimensional E (RatField K 4) := Module.Finite.trans E₁ (RatField K 4)
  have hfin : Module.finrank E (RatField K 4) ≤ 4 := by
    rw [← Module.finrank_mul_finrank E E₁ (RatField K 4)]
    exact Nat.mul_le_mul (le_trans hfin₁ hdeg₁) (le_trans hfin₂ hdeg₂)
  exact rational_of_generators subV4' u hfix hfd (hfin.trans_eq card_subV4'.symm)

private lemma card_zpowers_cycle4 : Nat.card (Subgroup.zpowers cycle4) = 4 := by
  rw [Nat.card_zpowers]
  have hpow : cycle4 ^ 4 = 1 := by decide
  have hne2 : cycle4 ^ 2 ≠ 1 := by decide
  have hdvd : orderOf cycle4 ∣ 4 := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf cycle4 := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle4 : orderOf cycle4 ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : orderOf cycle4 ≠ 1 := fun h1 => hne2 (by rw [orderOf_eq_one_iff.mp h1]; simp)
  have hne2' : orderOf cycle4 ≠ 2 := fun h2 => hne2 (by rw [← h2]; exact pow_orderOf_eq_one _)
  have hne3 : orderOf cycle4 ≠ 3 := fun h3 => absurd (h3 ▸ hdvd) (by decide)
  omega

/-- Class 6 (char 2): cyclic 4-cycle `⟨(0 1 2 3)⟩` in `S_4`. -/
private lemma rational_cycle4_char2 (K : Type) [Field K] (h2 : (2 : K) = 0) :
    Nonempty (IntermediateField.fixedField
      ((Subgroup.zpowers cycle4).map (permAction K 4)) ≃ₐ[K] RatField K 4) := by
  have hc0 : cycle4 0 = 1 := by decide
  have hc1 : cycle4 1 = 2 := by decide
  have hc2 : cycle4 2 = 3 := by decide
  have hc3 : cycle4 3 = 0 := by decide
  let x0 : RatField K 4 := var 0
  let x1 : RatField K 4 := var 1
  let x2 : RatField K 4 := var 2
  let x3 : RatField K 4 := var 3
  have hφ0 : permAction K 4 cycle4 x0 = x1 := by simp only [x0, x1, permAction_var, hc0]
  have hφ1 : permAction K 4 cycle4 x1 = x2 := by simp only [x1, x2, permAction_var, hc1]
  have hφ2 : permAction K 4 cycle4 x2 = x3 := by simp only [x2, x3, permAction_var, hc2]
  have hφ3 : permAction K 4 cycle4 x3 = x0 := by simp only [x3, x0, permAction_var, hc3]
  have h2R : (2 : RatField K 4) = 0 := by
    rw [← map_ofNat (algebraMap K (RatField K 4)) 2, h2, map_zero]
  have hadd_self : ∀ z : RatField K 4, z + z = 0 := fun z => by
    have : z + z = 2 * z := by ring
    rw [this, h2R, zero_mul]
  let a : RatField K 4 := x0 + x2
  let b : RatField K 4 := x1 + x3
  have ha_ne : a ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 0) + algebraMap _ _ (MvPolynomial.X 2) ≠ 0
    rw [← map_add]; exact algebraMap_ne_zero_of_eval4 _ ![1, 0, 0, 0] (by simp)
  have hb_ne : b ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 1) + algebraMap _ _ (MvPolynomial.X 3) ≠ 0
    rw [← map_add]; exact algebraMap_ne_zero_of_eval4 _ ![0, 1, 0, 0] (by simp)
  let α : RatField K 4 := a + b
  have hα_ne : α ≠ 0 := by
    let P : MvPolynomial (Fin 4) K :=
      MvPolynomial.X 0 + MvPolynomial.X 2 + (MvPolynomial.X 1 + MvPolynomial.X 3)
    have hP : algebraMap (MvPolynomial (Fin 4) K) (RatField K 4) P ≠ 0 :=
      algebraMap_ne_zero_of_eval4 P ![1, 0, 0, 0] (by simp [P])
    simpa [P, α, a, b, x0, x1, x2, x3, var] using hP
  let u0 : RatField K 4 := x0 / a
  let v0 : RatField K 4 := x1 / b
  let w : RatField K 4 := u0 + v0
  let q : RatField K 4 := u0 * (u0 + 1)
  let β : RatField K 4 := a * b
  let lam : RatField K 4 := w + a / α
  let del : RatField K 4 := q + (a / α) * (w ^ 2 + w)
  let gens : Fin 4 → RatField K 4 := ![α, β, lam, del]
  let E := IntermediateField.adjoin K (Set.range gens)
  have hαE : α ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have hβE : β ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have hlamE : lam ∈ E := IntermediateField.subset_adjoin K _ ⟨2, rfl⟩
  have hdelE : del ∈ E := IntermediateField.subset_adjoin K _ ⟨3, rfl⟩
  have hφa : permAction K 4 cycle4 a = b := by simp only [a, b, map_add, hφ0, hφ2]
  have hφb : permAction K 4 cycle4 b = a := by simp only [a, b, map_add, hφ1, hφ3]; ring
  have hφα : permAction K 4 cycle4 α = α := by simp only [α, map_add, hφa, hφb]; ring
  have hφu0 : permAction K 4 cycle4 u0 = v0 := by simp only [u0, v0, map_div₀, hφ0, hφa]
  have hφv0 : permAction K 4 cycle4 v0 = u0 + 1 := by
    simp only [v0, map_div₀, hφ1, hφb]
    have hx2_eq : x2 = x0 + a := by dsimp only [a]; linear_combination -hadd_self x0
    rw [hx2_eq, add_div, div_self ha_ne]
  have hφw : permAction K 4 cycle4 w = w + 1 := by
    simp only [w, map_add, hφu0, hφv0]; ring
  have hφaα : permAction K 4 cycle4 (a / α) = a / α + 1 := by
    simp only [map_div₀, hφa, hφα]
    have hb_eq : b = a + α := by dsimp only [α]; linear_combination -hadd_self a
    rw [hb_eq, add_div, div_self hα_ne]
  have hφq : permAction K 4 cycle4 q = q + (w ^ 2 + w) := by
    simp only [q, map_mul, map_add, map_one, hφu0]
    have hv_eq : v0 = u0 + w := by dsimp only [w]; linear_combination -hadd_self u0
    rw [hv_eq]
    linear_combination (u0 * w) * h2R
  have hfix : ∀ i : Fin 4, ∀ σ ∈ Subgroup.zpowers cycle4,
      permAction K 4 σ (gens i) = gens i := by
    intro i
    apply permAction_zpowers_fix
    match i with
    | 0 => exact hφα
    | 1 => change permAction K 4 cycle4 β = β; simp only [β, map_mul, hφa, hφb]; ring
    | 2 =>
      change permAction K 4 cycle4 lam = lam
      simp only [lam, map_add, hφw, hφaα]
      linear_combination hadd_self (1 : RatField K 4)
    | 3 =>
      change permAction K 4 cycle4 del = del
      simp only [del, map_add, map_mul, map_pow, hφq, hφaα, hφw]
      linear_combination (w ^ 2 + w + (a / α + 1) * (w + 1)) * h2R
  let p₁ : Polynomial E := X ^ 2 + C ⟨α, hαE⟩ * X + C ⟨β, hβE⟩
  have ⟨hmon₁, hdeg₁⟩ := monic_quad (⟨α, hαE⟩ : E) ⟨β, hβE⟩
  have hroot₁ : Polynomial.aeval a p₁ = 0 := by
    simp only [p₁, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change a ^ 2 + α * a + β = 0
    dsimp only [α, β]
    linear_combination (a ^ 2 + a * b) * h2R
  obtain ⟨hfd₁, hfin₁⟩ := finite_and_finrank_adjoin_simple_le a p₁ hmon₁ hroot₁
  let E₁ := E⟮a⟯
  have haE₁ : a ∈ E₁ := IntermediateField.mem_adjoin_simple_self E a
  have hαE₁ : α ∈ E₁ := E₁.algebraMap_mem ⟨α, hαE⟩
  have hbE₁ : b ∈ E₁ := by
    have hb_eq : b = α + a := by dsimp only [α]; linear_combination -hadd_self a
    rw [hb_eq]; exact E₁.add_mem hαE₁ haE₁
  have hwE₁ : w ∈ E₁ := by
    have hw_eq : w = lam + a / α := by dsimp only [lam]; linear_combination -hadd_self (a / α)
    rw [hw_eq]
    exact E₁.add_mem (E₁.algebraMap_mem ⟨lam, hlamE⟩) (E₁.div_mem haE₁ hαE₁)
  have hqE₁ : q ∈ E₁ := by
    have hq_eq : q = del + (a / α) * (w ^ 2 + w) := by
      dsimp only [del]; linear_combination -hadd_self ((a / α) * (w ^ 2 + w))
    rw [hq_eq]
    exact E₁.add_mem (E₁.algebraMap_mem ⟨del, hdelE⟩)
      (E₁.mul_mem (E₁.div_mem haE₁ hαE₁) (E₁.add_mem (E₁.pow_mem hwE₁ 2) hwE₁))
  let p₂ : Polynomial E₁ := X ^ 2 + C (1 : E₁) * X + C ⟨q, hqE₁⟩
  have ⟨hmon₂, hdeg₂⟩ := monic_quad (1 : E₁) ⟨q, hqE₁⟩
  have hroot₂ : Polynomial.aeval u0 p₂ = 0 := by
    simp only [p₂, map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C]
    change u0 ^ 2 + 1 * u0 + q = 0
    dsimp only [q]
    linear_combination (u0 ^ 2 + u0) * h2R
  have htop₂ : E₁⟮u0⟯ = ⊤ := by
    have hu0_mem : u0 ∈ E₁⟮u0⟯ := IntermediateField.mem_adjoin_simple_self E₁ u0
    have ha_mem : a ∈ E₁⟮u0⟯ := (E₁⟮u0⟯).algebraMap_mem ⟨a, haE₁⟩
    have hb_mem : b ∈ E₁⟮u0⟯ := (E₁⟮u0⟯).algebraMap_mem ⟨b, hbE₁⟩
    have hv0_mem : v0 ∈ E₁⟮u0⟯ := by
      have hv_eq : v0 = u0 + w := by dsimp only [w]; linear_combination -hadd_self u0
      rw [hv_eq]; exact (E₁⟮u0⟯).add_mem hu0_mem ((E₁⟮u0⟯).algebraMap_mem ⟨w, hwE₁⟩)
    have hx0_mem : x0 ∈ E₁⟮u0⟯ := by
      have hx0_eq : x0 = a * u0 := by dsimp only [u0]; field_simp [ha_ne]
      rw [hx0_eq]; exact (E₁⟮u0⟯).mul_mem ha_mem hu0_mem
    have hx1_mem : x1 ∈ E₁⟮u0⟯ := by
      have hx1_eq : x1 = b * v0 := by dsimp only [v0]; field_simp [hb_ne]
      rw [hx1_eq]; exact (E₁⟮u0⟯).mul_mem hb_mem hv0_mem
    have hx2_mem : x2 ∈ E₁⟮u0⟯ := by
      have hx2_eq : x2 = a + x0 := by dsimp only [a]; linear_combination -hadd_self x0
      rw [hx2_eq]; exact (E₁⟮u0⟯).add_mem ha_mem hx0_mem
    have hx3_mem : x3 ∈ E₁⟮u0⟯ := by
      have hx3_eq : x3 = b + x1 := by dsimp only [b]; linear_combination -hadd_self x1
      rw [hx3_eq]; exact (E₁⟮u0⟯).add_mem hb_mem hx1_mem
    apply eq_top_of_var_mem _ (fun c =>
      (E₁⟮u0⟯).algebraMap_mem ⟨algebraMap K _ c, E₁.algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩⟩)
    intro i
    match i with
    | 0 => exact hx0_mem
    | 1 => exact hx1_mem
    | 2 => exact hx2_mem
    | 3 => exact hx3_mem
  obtain ⟨hfd₂, hfin₂⟩ := finite_and_finrank_le_of_adjoin_eq_top u0 p₂ hmon₂ hroot₂ htop₂
  have : FiniteDimensional E E₁ := hfd₁
  have : FiniteDimensional E₁ (RatField K 4) := hfd₂
  have hfd : FiniteDimensional E (RatField K 4) := Module.Finite.trans E₁ (RatField K 4)
  have hfin : Module.finrank E (RatField K 4) ≤ 4 := by
    rw [← Module.finrank_mul_finrank E E₁ (RatField K 4)]
    exact Nat.mul_le_mul (le_trans hfin₁ hdeg₁) (le_trans hfin₂ hdeg₂)
  exact rational_of_generators _ gens hfix hfd (hfin.trans_eq card_zpowers_cycle4.symm)

private noncomputable def cycle4CharNe2Gens (K : Type) [Field K] : Fin 4 → RatField K 4 :=
  let x0 : RatField K 4 := var 0
  let x1 : RatField K 4 := var 1
  let x2 : RatField K 4 := var 2
  let x3 : RatField K 4 := var 3
  let s : RatField K 4 := x0 + x1 + x2 + x3
  let d : RatField K 4 := x0 - x1 + x2 - x3
  let a : RatField K 4 := x0 - x2
  let b : RatField K 4 := x1 - x3
  let t : RatField K 4 := a / b
  ![s, t - 1 / t, d * (t + 1 / t), a ^ 2 + b ^ 2]

private lemma cycle4CharNe2Gens_fix (K : Type) [Field K] :
    ∀ i : Fin 4, ∀ σ ∈ Subgroup.zpowers cycle4,
      permAction K 4 σ (cycle4CharNe2Gens K i) = cycle4CharNe2Gens K i := by
  have hc0 : cycle4 0 = 1 := by decide
  have hc1 : cycle4 1 = 2 := by decide
  have hc2 : cycle4 2 = 3 := by decide
  have hc3 : cycle4 3 = 0 := by decide
  let x0 : RatField K 4 := var 0
  let x1 : RatField K 4 := var 1
  let x2 : RatField K 4 := var 2
  let x3 : RatField K 4 := var 3
  have hφ0 : permAction K 4 cycle4 x0 = x1 := by simp only [x0, x1, permAction_var, hc0]
  have hφ1 : permAction K 4 cycle4 x1 = x2 := by simp only [x1, x2, permAction_var, hc1]
  have hφ2 : permAction K 4 cycle4 x2 = x3 := by simp only [x2, x3, permAction_var, hc2]
  have hφ3 : permAction K 4 cycle4 x3 = x0 := by simp only [x3, x0, permAction_var, hc3]
  let s : RatField K 4 := x0 + x1 + x2 + x3
  let d : RatField K 4 := x0 - x1 + x2 - x3
  let a : RatField K 4 := x0 - x2
  let b : RatField K 4 := x1 - x3
  have ha_ne : a ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 0) - algebraMap _ _ (MvPolynomial.X 2) ≠ 0
    rw [← map_sub]; exact algebraMap_ne_zero_of_eval4 _ ![1, 0, 0, 0] (by simp)
  have hb_ne : b ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 1) - algebraMap _ _ (MvPolynomial.X 3) ≠ 0
    rw [← map_sub]; exact algebraMap_ne_zero_of_eval4 _ ![0, 1, 0, 0] (by simp)
  let t : RatField K 4 := a / b
  have ht_ne : t ≠ 0 := div_ne_zero ha_ne hb_ne
  have hφs : permAction K 4 cycle4 s = s := by simp only [s, map_add, hφ0, hφ1, hφ2, hφ3]; ring
  have hφd : permAction K 4 cycle4 d = -d := by simp only [d, map_add, map_sub, hφ0, hφ1, hφ2, hφ3]; ring
  have hφa : permAction K 4 cycle4 a = b := by simp only [a, b, map_sub, hφ0, hφ2]
  have hφb : permAction K 4 cycle4 b = -a := by simp only [a, b, map_sub, hφ1, hφ3]; ring
  have hφt : permAction K 4 cycle4 t = -1 / t := by
    simp only [t, map_div₀, hφa, hφb]; field_simp [ha_ne, hb_ne]
  intro i
  apply permAction_zpowers_fix
  match i with
  | 0 => exact hφs
  | 1 =>
    change permAction K 4 cycle4 (t - 1 / t) = t - 1 / t
    simp only [map_sub, map_div₀, map_one, hφt]; field_simp [ht_ne]; ring
  | 2 =>
    change permAction K 4 cycle4 (d * (t + 1 / t)) = d * (t + 1 / t)
    simp only [map_mul, map_add, map_div₀, map_one, hφd, hφt]; field_simp [ht_ne]; ring
  | 3 =>
    change permAction K 4 cycle4 (a ^ 2 + b ^ 2) = a ^ 2 + b ^ 2
    simp only [map_add, map_pow, hφa, hφb]; ring

/-- Class 6 (char ≠ 2): cyclic 4-cycle `⟨(0 1 2 3)⟩` in `S_4`. -/
private lemma rational_cycle4_charNe2 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    Nonempty (IntermediateField.fixedField
      ((Subgroup.zpowers cycle4).map (permAction K 4)) ≃ₐ[K] RatField K 4) := by
  let x0 : RatField K 4 := var 0
  let x1 : RatField K 4 := var 1
  let x2 : RatField K 4 := var 2
  let x3 : RatField K 4 := var 3
  have h2R : (2 : RatField K 4) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (RatField K 4)) 2]
    exact (map_ne_zero_iff (algebraMap K (RatField K 4)) (FaithfulSMul.algebraMap_injective K _)).mpr h2
  have h4R : (4 : RatField K 4) ≠ 0 := by
    have : (4 : RatField K 4) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2R h2R
  let s : RatField K 4 := x0 + x1 + x2 + x3
  let d : RatField K 4 := x0 - x1 + x2 - x3
  let a : RatField K 4 := x0 - x2
  let b : RatField K 4 := x1 - x3
  have ha_ne : a ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 0) - algebraMap _ _ (MvPolynomial.X 2) ≠ 0
    rw [← map_sub]; exact algebraMap_ne_zero_of_eval4 _ ![1, 0, 0, 0] (by simp)
  have hb_ne : b ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 1) - algebraMap _ _ (MvPolynomial.X 3) ≠ 0
    rw [← map_sub]; exact algebraMap_ne_zero_of_eval4 _ ![0, 1, 0, 0] (by simp)
  have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := by
    let P : MvPolynomial (Fin 4) K :=
      (MvPolynomial.X 0 - MvPolynomial.X 2) ^ 2 + (MvPolynomial.X 1 - MvPolynomial.X 3) ^ 2
    have hP : algebraMap (MvPolynomial (Fin 4) K) (RatField K 4) P ≠ 0 :=
      algebraMap_ne_zero_of_eval4 P ![1, 0, 0, 0] (by simp [P])
    simpa [P, a, b, x0, x1, x2, x3, var] using hP
  let t : RatField K 4 := a / b
  have ht_ne : t ≠ 0 := div_ne_zero ha_ne hb_ne
  have ht2_ne : t ^ 2 + 1 ≠ 0 := by
    have h : t ^ 2 + 1 = (a ^ 2 + b ^ 2) / b ^ 2 := by dsimp only [t]; field_simp [hb_ne]
    rw [h]; exact div_ne_zero hab_ne (pow_ne_zero 2 hb_ne)
  have htinv_ne : t + 1 / t ≠ 0 := by
    have h : t + 1 / t = (t ^ 2 + 1) / t := by field_simp [ht_ne]
    rw [h]; exact div_ne_zero ht2_ne ht_ne
  let u0 : RatField K 4 := s
  let u1 : RatField K 4 := t - 1 / t
  let u2 : RatField K 4 := d * (t + 1 / t)
  let u3 : RatField K 4 := a ^ 2 + b ^ 2
  let E := IntermediateField.adjoin K (Set.range (cycle4CharNe2Gens K))
  have hu0 : u0 ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have hu1 : u1 ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have hu2 : u2 ∈ E := IntermediateField.subset_adjoin K _ ⟨2, rfl⟩
  have hu3 : u3 ∈ E := IntermediateField.subset_adjoin K _ ⟨3, rfl⟩
  let p₁ : Polynomial E := X ^ 2 + C (-⟨u1, hu1⟩) * X + C (-1)
  have ⟨hmon₁, hdeg₁⟩ := monic_quad (-⟨u1, hu1⟩ : E) (-1)
  have hroot₁ : Polynomial.aeval t p₁ = 0 := by
    simp only [p₁, map_add, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X, Polynomial.aeval_C]
    change t ^ 2 + (-u1) * t + (-1) = 0
    dsimp only [u1]; field_simp [ht_ne]; ring
  obtain ⟨hfd₁, hfin₁⟩ := finite_and_finrank_adjoin_simple_le t p₁ hmon₁ hroot₁
  have hle₁ : Module.finrank E E⟮t⟯ ≤ 2 := le_trans hfin₁ hdeg₁
  let E₁ := E⟮t⟯
  have htE₁ : t ∈ E₁ := IntermediateField.mem_adjoin_simple_self E t
  have hdE₁ : d ∈ E₁ := by
    have hd_eq : d = u2 / (t + 1 / t) := by dsimp only [u2]; field_simp [htinv_ne]
    rw [hd_eq]
    exact E₁.div_mem (E₁.algebraMap_mem ⟨u2, hu2⟩)
      (E₁.add_mem htE₁ (E₁.div_mem E₁.one_mem htE₁))
  have hb2E₁ : u3 / (t ^ 2 + 1) ∈ E₁ :=
    E₁.div_mem (E₁.algebraMap_mem ⟨u3, hu3⟩) (E₁.add_mem (E₁.pow_mem htE₁ 2) E₁.one_mem)
  let p₂ : Polynomial E₁ := X ^ 2 + C (0 : E₁) * X + C (-⟨u3 / (t ^ 2 + 1), hb2E₁⟩)
  have ⟨hmon₂, hdeg₂⟩ := monic_quad (0 : E₁) (-⟨u3 / (t ^ 2 + 1), hb2E₁⟩)
  have hroot₂ : Polynomial.aeval b p₂ = 0 := by
    simp only [p₂, map_add, map_mul, map_pow, map_neg, map_zero, Polynomial.aeval_X, Polynomial.aeval_C]
    change b ^ 2 + 0 * b + -(u3 / (t ^ 2 + 1)) = 0
    dsimp only [u3, t]; field_simp [hb_ne, hab_ne]; ring
  have htop₂ : E₁⟮b⟯ = ⊤ := by
    have hb_mem : b ∈ E₁⟮b⟯ := IntermediateField.mem_adjoin_simple_self E₁ b
    have ht_mem : t ∈ E₁⟮b⟯ := (E₁⟮b⟯).algebraMap_mem ⟨t, htE₁⟩
    have ha_mem : a ∈ E₁⟮b⟯ := by
      have ha_eq : a = t * b := by dsimp only [t]; field_simp [hb_ne]
      rw [ha_eq]; exact (E₁⟮b⟯).mul_mem ht_mem hb_mem
    have hs_mem : s ∈ E₁⟮b⟯ := (E₁⟮b⟯).algebraMap_mem ⟨s, E₁.algebraMap_mem ⟨u0, hu0⟩⟩
    have hd_mem : d ∈ E₁⟮b⟯ := (E₁⟮b⟯).algebraMap_mem ⟨d, hdE₁⟩
    have h2_mem : (2 : RatField K 4) ∈ E₁⟮b⟯ := by
      rw [← map_ofNat (algebraMap K (RatField K 4)) 2]
      exact (E₁⟮b⟯).algebraMap_mem ⟨algebraMap K _ 2, E₁.algebraMap_mem ⟨algebraMap K _ 2, E.algebraMap_mem 2⟩⟩
    have h4_mem : (4 : RatField K 4) ∈ E₁⟮b⟯ := by
      rw [← map_ofNat (algebraMap K (RatField K 4)) 4]
      exact (E₁⟮b⟯).algebraMap_mem ⟨algebraMap K _ 4, E₁.algebraMap_mem ⟨algebraMap K _ 4, E.algebraMap_mem 4⟩⟩
    apply eq_top_of_var_mem _ (fun c =>
      (E₁⟮b⟯).algebraMap_mem ⟨algebraMap K _ c, E₁.algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩⟩)
    intro i
    match i with
    | 0 =>
      have h : x0 = (s + d + 2 * a) / 4 := by rw [eq_div_iff h4R]; dsimp only [s, d, a]; ring
      rw [show var (0 : Fin 4) = x0 from rfl, h]
      exact (E₁⟮b⟯).div_mem ((E₁⟮b⟯).add_mem ((E₁⟮b⟯).add_mem hs_mem hd_mem) ((E₁⟮b⟯).mul_mem h2_mem ha_mem)) h4_mem
    | 1 =>
      have h : x1 = (s - d + 2 * b) / 4 := by rw [eq_div_iff h4R]; dsimp only [s, d, b]; ring
      rw [show var (1 : Fin 4) = x1 from rfl, h]
      exact (E₁⟮b⟯).div_mem ((E₁⟮b⟯).add_mem ((E₁⟮b⟯).sub_mem hs_mem hd_mem) ((E₁⟮b⟯).mul_mem h2_mem hb_mem)) h4_mem
    | 2 =>
      have h : x2 = (s + d - 2 * a) / 4 := by rw [eq_div_iff h4R]; dsimp only [s, d, a]; ring
      rw [show var (2 : Fin 4) = x2 from rfl, h]
      exact (E₁⟮b⟯).div_mem ((E₁⟮b⟯).sub_mem ((E₁⟮b⟯).add_mem hs_mem hd_mem) ((E₁⟮b⟯).mul_mem h2_mem ha_mem)) h4_mem
    | 3 =>
      have h : x3 = (s - d - 2 * b) / 4 := by rw [eq_div_iff h4R]; dsimp only [s, d, b]; ring
      rw [show var (3 : Fin 4) = x3 from rfl, h]
      exact (E₁⟮b⟯).div_mem ((E₁⟮b⟯).sub_mem ((E₁⟮b⟯).sub_mem hs_mem hd_mem) ((E₁⟮b⟯).mul_mem h2_mem hb_mem)) h4_mem
  obtain ⟨hfd₂, hfin₂⟩ := finite_and_finrank_le_of_adjoin_eq_top b p₂ hmon₂ hroot₂ htop₂
  have hle₂ : Module.finrank E₁ (RatField K 4) ≤ 2 := le_trans hfin₂ hdeg₂
  have : FiniteDimensional E E₁ := hfd₁
  have : FiniteDimensional E₁ (RatField K 4) := hfd₂
  have hfd : FiniteDimensional E (RatField K 4) := Module.Finite.trans E₁ (RatField K 4)
  have hfin : Module.finrank E (RatField K 4) ≤ 4 := by
    rw [← Module.finrank_mul_finrank E E₁ (RatField K 4)]
    exact Nat.mul_le_mul hle₁ hle₂
  exact rational_of_generators _ (cycle4CharNe2Gens K) (cycle4CharNe2Gens_fix K) hfd
    (hfin.trans_eq card_zpowers_cycle4.symm)

/-- Class 6: cyclic 4-cycle `⟨(0 1 2 3)⟩` in `S_4` (both `char K ≠ 2` and `char K = 2`). -/
private lemma rational_cycle4_four (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      ((Subgroup.zpowers cycle4).map (permAction K 4)) ≃ₐ[K] RatField K 4) := by
  by_cases h2 : (2 : K) = 0
  · exact rational_cycle4_char2 K h2
  · exact rational_cycle4_charNe2 K h2

/-- Class 8: point stabilizer `subS3 = {σ ∈ S_4 | σ 3 = 3}` in `S_4`. -/
private lemma rational_subS3_four (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      (subS3.map (permAction K 4)) ≃ₐ[K] RatField K 4) := by
  let x : RatField K 4 := var 0
  let y : RatField K 4 := var 1
  let z : RatField K 4 := var 2
  let w : RatField K 4 := var 3
  let e1 : RatField K 4 := x + y + z
  let e2 : RatField K 4 := x * y + y * z + z * x
  let e3 : RatField K 4 := x * y * z
  let u : Fin 4 → RatField K 4 := ![e1, e2, e3, w]
  let E := IntermediateField.adjoin K (Set.range u)
  have he1 : e1 ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have he2 : e2 ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have he3 : e3 ∈ E := IntermediateField.subset_adjoin K _ ⟨2, rfl⟩
  have hw : w ∈ E := IntermediateField.subset_adjoin K _ ⟨3, rfl⟩
  have hfix : ∀ i : Fin 4, ∀ σ ∈ subS3, permAction K 4 σ (u i) = u i := by
    have hmem : ∀ σ : Equiv.Perm (Fin 4), σ 3 = 3 →
        (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
        (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
        (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
      intro σ hσ
      rcases subS3_cases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    intro i σ hσ
    have h3 : σ 3 = 3 := hσ
    rcases hmem σ h3 with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    · match i with
      | 0 => change permAction K 4 σ e1 = e1; simp only [e1, x, y, z, map_add, permAction_var, h0, h1, h2]; try ring
      | 1 => change permAction K 4 σ e2 = e2; simp only [e2, x, y, z, map_add, map_mul, permAction_var, h0, h1, h2]; try ring
      | 2 => change permAction K 4 σ e3 = e3; simp only [e3, x, y, z, map_mul, permAction_var, h0, h1, h2]; try ring
      | 3 => change permAction K 4 σ w = w; simp [w, h3]
  let a₁ : E := -⟨e1, he1⟩
  let b₁ : E := ⟨e2, he2⟩
  let c₁ : E := -⟨e3, he3⟩
  let p₁ : Polynomial E := X ^ 3 + C a₁ * X ^ 2 + C b₁ * X + C c₁
  have ⟨hmon₁, hdeg₁⟩ := monic_cubic a₁ b₁ c₁
  have hroot₁ : Polynomial.aeval x p₁ = 0 := by
    simp [p₁, a₁, b₁, c₁, e1, e2, e3, map_add, map_mul, map_pow]; ring
  obtain ⟨hfd₁, hfin₁⟩ := finite_and_finrank_adjoin_simple_le x p₁ hmon₁ hroot₁
  let E₁ := E⟮x⟯
  have hxE₁ : x ∈ E₁ := IntermediateField.mem_adjoin_simple_self E x
  have he1E₁ : e1 ∈ E₁ := E₁.algebraMap_mem ⟨e1, he1⟩
  have he2E₁ : e2 ∈ E₁ := E₁.algebraMap_mem ⟨e2, he2⟩
  let s : E₁ := ⟨e1, he1E₁⟩ - ⟨x, hxE₁⟩
  let b₂ : E₁ := -s
  let c₂ : E₁ := ⟨e2, he2E₁⟩ - ⟨x, hxE₁⟩ * s
  let p₂ : Polynomial E₁ := X ^ 2 + C b₂ * X + C c₂
  have ⟨hmon₂, hdeg₂⟩ := monic_quad b₂ c₂
  have hroot₂ : Polynomial.aeval y p₂ = 0 := by
    simp [p₂, b₂, c₂, s, e1, e2, map_add, map_mul, map_pow]; ring
  have htop₂ : E₁⟮y⟯ = ⊤ := by
    apply eq_top_of_var_mem _ (fun c =>
      (E₁⟮y⟯).algebraMap_mem ⟨algebraMap K _ c, E₁.algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩⟩)
    intro i
    match i with
    | 0 => exact (E₁⟮y⟯).algebraMap_mem ⟨x, hxE₁⟩
    | 1 => exact IntermediateField.mem_adjoin_simple_self E₁ y
    | 2 =>
      have hz : z = e1 - x - y := by dsimp only [e1]; ring
      rw [show var (2 : Fin 4) = z from rfl, hz]
      exact (E₁⟮y⟯).sub_mem
        ((E₁⟮y⟯).sub_mem ((E₁⟮y⟯).algebraMap_mem ⟨e1, he1E₁⟩) ((E₁⟮y⟯).algebraMap_mem ⟨x, hxE₁⟩))
        (IntermediateField.mem_adjoin_simple_self E₁ y)
    | 3 => exact (E₁⟮y⟯).algebraMap_mem ⟨w, E₁.algebraMap_mem ⟨w, hw⟩⟩
  obtain ⟨hfd₂, hfin₂⟩ := finite_and_finrank_le_of_adjoin_eq_top y p₂ hmon₂ hroot₂ htop₂
  have : FiniteDimensional E E₁ := hfd₁
  have : FiniteDimensional E₁ (RatField K 4) := hfd₂
  have hfd : FiniteDimensional E (RatField K 4) := Module.Finite.trans E₁ (RatField K 4)
  have hfin : Module.finrank E (RatField K 4) ≤ 6 := by
    rw [← Module.finrank_mul_finrank E E₁ (RatField K 4)]
    exact Nat.mul_le_mul (le_trans hfin₁ hdeg₁) (le_trans hfin₂ hdeg₂)
  exact rational_of_generators subS3 u hfix hfd (hfin.trans_eq card_subS3.symm)

/-- Class 7 (char 2, equivariant): resolvent pairing basis `t0, t1, t2, s` for `subV4`. -/
private lemma rational_subV4_char2 (K : Type) [Field K] (h2 : (2 : K) = 0) :
    ∃ (u : Fin 4 → RatField K 4)
      (φ : IntermediateField.fixedField (subV4.map (permAction K 4)) ≃ₐ[K] RatField K 4),
      (∀ i, (φ.symm (var i) : RatField K 4) = u i) ∧
      (∀ i, ∀ σ ∈ subV4, permAction K 4 σ (u i) = u i) ∧
      (∀ i, permAction K 4 swap01 (u i) = u (swap12 i)) ∧
      (∀ i, permAction K 4 swap12 (u i) = u (swap01 i)) := by
  let x0 : RatField K 4 := var 0
  let x1 : RatField K 4 := var 1
  let x2 : RatField K 4 := var 2
  let x3 : RatField K 4 := var 3
  have hd10 : dswap01 0 = 1 := by decide
  have hd11 : dswap01 1 = 0 := by decide
  have hd12 : dswap01 2 = 3 := by decide
  have hd13 : dswap01 3 = 2 := by decide
  have hd20 : dswap02 0 = 2 := by decide
  have hd21 : dswap02 1 = 3 := by decide
  have hd22 : dswap02 2 = 0 := by decide
  have hd23 : dswap02 3 = 1 := by decide
  have hd30 : dswap03 0 = 3 := by decide
  have hd31 : dswap03 1 = 2 := by decide
  have hd32 : dswap03 2 = 1 := by decide
  have hd33 : dswap03 3 = 0 := by decide
  have hs01_0 : swap01 0 = 1 := by decide
  have hs01_1 : swap01 1 = 0 := by decide
  have hs01_2 : swap01 2 = 2 := by decide
  have hs01_3 : swap01 3 = 3 := by decide
  have hs12_0 : swap12 0 = 0 := by decide
  have hs12_1 : swap12 1 = 2 := by decide
  have hs12_2 : swap12 2 = 1 := by decide
  have hs12_3 : swap12 3 = 3 := by decide
  have h2R : (2 : RatField K 4) = 0 := by
    rw [← map_ofNat (algebraMap K (RatField K 4)) 2, h2, map_zero]
  let t0 : RatField K 4 := x0 * x1 + x2 * x3
  let t1 : RatField K 4 := x0 * x2 + x1 * x3
  let t2 : RatField K 4 := x0 * x3 + x1 * x2
  let s : RatField K 4 := x0 + x1 + x2 + x3
  let u : Fin 4 → RatField K 4 := ![t0, t1, t2, s]
  have hfix : ∀ i : Fin 4, ∀ σ ∈ subV4, permAction K 4 σ (u i) = u i := by
    intro i σ hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · simp
    · match i with
      | 0 => change permAction K 4 dswap01 t0 = t0; simp only [t0, x0, x1, x2, x3, map_add, map_mul, permAction_var, hd10, hd11, hd12, hd13]; ring
      | 1 => change permAction K 4 dswap01 t1 = t1; simp only [t1, x0, x1, x2, x3, map_add, map_mul, permAction_var, hd10, hd11, hd12, hd13]; ring
      | 2 => change permAction K 4 dswap01 t2 = t2; simp only [t2, x0, x1, x2, x3, map_add, map_mul, permAction_var, hd10, hd11, hd12, hd13]; ring
      | 3 => change permAction K 4 dswap01 s = s; simp only [s, x0, x1, x2, x3, map_add, permAction_var, hd10, hd11, hd12, hd13]; ring
    · match i with
      | 0 => change permAction K 4 dswap02 t0 = t0; simp only [t0, x0, x1, x2, x3, map_add, map_mul, permAction_var, hd20, hd21, hd22, hd23]; ring
      | 1 => change permAction K 4 dswap02 t1 = t1; simp only [t1, x0, x1, x2, x3, map_add, map_mul, permAction_var, hd20, hd21, hd22, hd23]; ring
      | 2 => change permAction K 4 dswap02 t2 = t2; simp only [t2, x0, x1, x2, x3, map_add, map_mul, permAction_var, hd20, hd21, hd22, hd23]; ring
      | 3 => change permAction K 4 dswap02 s = s; simp only [s, x0, x1, x2, x3, map_add, permAction_var, hd20, hd21, hd22, hd23]; ring
    · match i with
      | 0 => change permAction K 4 dswap03 t0 = t0; simp only [t0, x0, x1, x2, x3, map_add, map_mul, permAction_var, hd30, hd31, hd32, hd33]; ring
      | 1 => change permAction K 4 dswap03 t1 = t1; simp only [t1, x0, x1, x2, x3, map_add, map_mul, permAction_var, hd30, hd31, hd32, hd33]; ring
      | 2 => change permAction K 4 dswap03 t2 = t2; simp only [t2, x0, x1, x2, x3, map_add, map_mul, permAction_var, hd30, hd31, hd32, hd33]; ring
      | 3 => change permAction K 4 dswap03 s = s; simp only [s, x0, x1, x2, x3, map_add, permAction_var, hd30, hd31, hd32, hd33]; ring
  have hs01_act : ∀ i, permAction K 4 swap01 (u i) = u (swap12 i) := by
    intro i
    match i with
    | 0 => rw [hs12_0]; change permAction K 4 swap01 t0 = t0; simp only [t0, x0, x1, x2, x3, map_add, map_mul, permAction_var, hs01_0, hs01_1, hs01_2, hs01_3]; ring
    | 1 => rw [hs12_1]; change permAction K 4 swap01 t1 = t2; simp only [t1, t2, x0, x1, x2, x3, map_add, map_mul, permAction_var, hs01_0, hs01_1, hs01_2, hs01_3]; ring
    | 2 => rw [hs12_2]; change permAction K 4 swap01 t2 = t1; simp only [t1, t2, x0, x1, x2, x3, map_add, map_mul, permAction_var, hs01_0, hs01_1, hs01_2, hs01_3]; ring
    | 3 => rw [hs12_3]; change permAction K 4 swap01 s = s; simp only [s, x0, x1, x2, x3, map_add, permAction_var, hs01_0, hs01_1, hs01_2, hs01_3]; ring
  have hs12_act : ∀ i, permAction K 4 swap12 (u i) = u (swap01 i) := by
    intro i
    match i with
    | 0 => rw [hs01_0]; change permAction K 4 swap12 t0 = t1; simp only [t0, t1, x0, x1, x2, x3, map_add, map_mul, permAction_var, hs12_0, hs12_1, hs12_2, hs12_3]
    | 1 => rw [hs01_1]; change permAction K 4 swap12 t1 = t0; simp only [t0, t1, x0, x1, x2, x3, map_add, map_mul, permAction_var, hs12_0, hs12_1, hs12_2, hs12_3]
    | 2 => rw [hs01_2]; change permAction K 4 swap12 t2 = t2; simp only [t2, x0, x1, x2, x3, map_add, map_mul, permAction_var, hs12_0, hs12_1, hs12_2, hs12_3]; ring
    | 3 => rw [hs01_3]; change permAction K 4 swap12 s = s; simp only [s, x0, x1, x2, x3, map_add, permAction_var, hs12_0, hs12_1, hs12_2, hs12_3]; ring
  let E := IntermediateField.adjoin K (Set.range u)
  have ht0E : t0 ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have ht1E : t1 ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have ht2E : t2 ∈ E := IntermediateField.subset_adjoin K _ ⟨2, rfl⟩
  have hsE : s ∈ E := IntermediateField.subset_adjoin K _ ⟨3, rfl⟩
  have hs_ne : s ≠ 0 := by
    let P : MvPolynomial (Fin 4) K :=
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3
    have hP : algebraMap (MvPolynomial (Fin 4) K) (RatField K 4) P ≠ 0 :=
      algebraMap_ne_zero_of_eval4 P ![1, 0, 0, 0] (by simp [P])
    simpa [P, s, x0, x1, x2, x3, var] using hP
  let e2 : RatField K 4 := x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3
  let e3 : RatField K 4 := x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3
  let e4 : RatField K 4 := x0 * x1 * x2 * x3
  have he2E : e2 ∈ E := by
    have h : e2 = t0 + t1 + t2 := by dsimp only [e2, t0, t1, t2]; ring
    rw [h]; exact E.add_mem (E.add_mem ht0E ht1E) ht2E
  have he3E : e3 ∈ E := by
    have h : e3 = (t0 * t1 + t1 * t2 + t2 * t0) / s := by
      have hmul : t0 * t1 + t1 * t2 + t2 * t0 = s * e3 := by
        dsimp only [t0, t1, t2, s, e3]
        linear_combination -(2 * x0 * x1 * x2 * x3) * h2R
      rw [hmul, mul_div_cancel_left₀ _ hs_ne]
    rw [h]
    exact E.div_mem (E.add_mem (E.add_mem (E.mul_mem ht0E ht1E) (E.mul_mem ht1E ht2E))
      (E.mul_mem ht2E ht0E)) hsE
  have he4E : e4 ∈ E := by
    have h : e4 = (t0 * t1 * t2 + e3 ^ 2) / s ^ 2 := by
      have hmul : t0 * t1 * t2 + e3 ^ 2 = s ^ 2 * e4 := by
        dsimp only [t0, t1, t2, s, e3, e4]
        linear_combination (x0 ^ 2 * x1 ^ 2 * x2 ^ 2 + x0 ^ 2 * x1 ^ 2 * x3 ^ 2 +
          x0 ^ 2 * x2 ^ 2 * x3 ^ 2 + x1 ^ 2 * x2 ^ 2 * x3 ^ 2 +
          x0 ^ 2 * x1 ^ 2 * x2 * x3 + x0 ^ 2 * x1 * x2 ^ 2 * x3 +
          x0 ^ 2 * x1 * x2 * x3 ^ 2 + x0 * x1 ^ 2 * x2 ^ 2 * x3 +
          x0 * x1 ^ 2 * x2 * x3 ^ 2 + x0 * x1 * x2 ^ 2 * x3 ^ 2 -
          (x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3) *
            (x0 * x1 * x2 * x3)) * h2R
      rw [hmul, mul_div_cancel_left₀ _ (pow_ne_zero 2 hs_ne)]
    rw [h]
    exact E.div_mem (E.add_mem (E.mul_mem (E.mul_mem ht0E ht1E) ht2E) (E.pow_mem he3E 2))
      (E.pow_mem hsE 2)
  let p : Polynomial E :=
    X ^ 4 + C (-⟨s, hsE⟩) * X ^ 3 + C ⟨e2, he2E⟩ * X ^ 2 + C (-⟨e3, he3E⟩) * X + C ⟨e4, he4E⟩
  have ⟨hmon, hdeg⟩ := monic_quartic (-⟨s, hsE⟩ : E) ⟨e2, he2E⟩ (-⟨e3, he3E⟩) ⟨e4, he4E⟩
  have hroot : Polynomial.aeval x0 p = 0 := by
    simp only [p, map_add, map_mul, map_pow, map_neg, Polynomial.aeval_X, Polynomial.aeval_C]
    change x0 ^ 4 + (-s) * x0 ^ 3 + e2 * x0 ^ 2 + (-e3) * x0 + e4 = 0
    dsimp only [s, e2, e3, e4]; ring
  have htop : E⟮x0⟯ = ⊤ := by
    have hx0_mem : x0 ∈ E⟮x0⟯ := IntermediateField.mem_adjoin_simple_self E x0
    have hs_mem : s ∈ E⟮x0⟯ := (E⟮x0⟯).algebraMap_mem ⟨s, hsE⟩
    have he3_mem : e3 ∈ E⟮x0⟯ := (E⟮x0⟯).algebraMap_mem ⟨e3, he3E⟩
    have ht0_mem : t0 ∈ E⟮x0⟯ := (E⟮x0⟯).algebraMap_mem ⟨t0, ht0E⟩
    have ht1_mem : t1 ∈ E⟮x0⟯ := (E⟮x0⟯).algebraMap_mem ⟨t1, ht1E⟩
    have ht2_mem : t2 ∈ E⟮x0⟯ := (E⟮x0⟯).algebraMap_mem ⟨t2, ht2E⟩
    have hd0_ne : t0 + s * x0 ≠ 0 := by
      let P : MvPolynomial (Fin 4) K :=
        (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3) +
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3) * MvPolynomial.X 0
      have hP : algebraMap (MvPolynomial (Fin 4) K) (RatField K 4) P ≠ 0 :=
        algebraMap_ne_zero_of_eval4 P ![1, 0, 0, 0] (by simp [P])
      simpa [P, t0, s, x0, x1, x2, x3, var] using hP
    have hd1_ne : t1 + s * x0 ≠ 0 := by
      let P : MvPolynomial (Fin 4) K :=
        (MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3) +
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3) * MvPolynomial.X 0
      have hP : algebraMap (MvPolynomial (Fin 4) K) (RatField K 4) P ≠ 0 :=
        algebraMap_ne_zero_of_eval4 P ![1, 0, 0, 0] (by simp [P])
      simpa [P, t1, s, x0, x1, x2, x3, var] using hP
    have hd2_ne : t2 + s * x0 ≠ 0 := by
      let P : MvPolynomial (Fin 4) K :=
        (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2) +
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3) * MvPolynomial.X 0
      have hP : algebraMap (MvPolynomial (Fin 4) K) (RatField K 4) P ≠ 0 :=
        algebraMap_ne_zero_of_eval4 P ![1, 0, 0, 0] (by simp [P])
      simpa [P, t2, s, x0, x1, x2, x3, var] using hP
    apply eq_top_of_var_mem _ (fun c => (E⟮x0⟯).algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩)
    intro i
    match i with
    | 0 => exact hx0_mem
    | 1 =>
      have h : x1 = (e3 + t0 * x0) / (t0 + s * x0) := by
        rw [eq_div_iff hd0_ne]
        dsimp only [t0, s, e3]
        linear_combination (x0 * x1 ^ 2 - x0 * x2 * x3) * h2R
      rw [show var (1 : Fin 4) = x1 from rfl, h]
      exact (E⟮x0⟯).div_mem ((E⟮x0⟯).add_mem he3_mem ((E⟮x0⟯).mul_mem ht0_mem hx0_mem))
        ((E⟮x0⟯).add_mem ht0_mem ((E⟮x0⟯).mul_mem hs_mem hx0_mem))
    | 2 =>
      have h : x2 = (e3 + t1 * x0) / (t1 + s * x0) := by
        rw [eq_div_iff hd1_ne]
        dsimp only [t1, s, e3]
        linear_combination (x0 * x2 ^ 2 - x0 * x1 * x3) * h2R
      rw [show var (2 : Fin 4) = x2 from rfl, h]
      exact (E⟮x0⟯).div_mem ((E⟮x0⟯).add_mem he3_mem ((E⟮x0⟯).mul_mem ht1_mem hx0_mem))
        ((E⟮x0⟯).add_mem ht1_mem ((E⟮x0⟯).mul_mem hs_mem hx0_mem))
    | 3 =>
      have h : x3 = (e3 + t2 * x0) / (t2 + s * x0) := by
        rw [eq_div_iff hd2_ne]
        dsimp only [t2, s, e3]
        linear_combination (x0 * x3 ^ 2 - x0 * x1 * x2) * h2R
      rw [show var (3 : Fin 4) = x3 from rfl, h]
      exact (E⟮x0⟯).div_mem ((E⟮x0⟯).add_mem he3_mem ((E⟮x0⟯).mul_mem ht2_mem hx0_mem))
        ((E⟮x0⟯).add_mem ht2_mem ((E⟮x0⟯).mul_mem hs_mem hx0_mem))
  obtain ⟨hfd, hfin⟩ := finite_and_finrank_le_of_adjoin_eq_top x0 p hmon hroot htop
  obtain ⟨φ, hφ⟩ := rational_of_generators_equiv subV4 u hfix hfd
    ((le_trans hfin hdeg).trans_eq card_subV4.symm)
  exact ⟨u, φ, hφ, hfix, hs01_act, hs12_act⟩

private noncomputable def subV4CharNe2Gens (K : Type) [Field K] : Fin 4 → RatField K 4 :=
  let x0 : RatField K 4 := var 0
  let x1 : RatField K 4 := var 1
  let x2 : RatField K 4 := var 2
  let x3 : RatField K 4 := var 3
  let s : RatField K 4 := x0 + x1 + x2 + x3
  let v0 : RatField K 4 := x0 + x1 - x2 - x3
  let v1 : RatField K 4 := x0 - x1 + x2 - x3
  let v2 : RatField K 4 := x0 - x1 - x2 + x3
  ![v1 * v2 / v0, v2 * v0 / v1, v0 * v1 / v2, s]

private lemma subV4CharNe2Gens_actions (K : Type) [Field K] :
    (∀ i, ∀ σ ∈ subV4, permAction K 4 σ (subV4CharNe2Gens K i) = subV4CharNe2Gens K i) ∧
    (∀ i, permAction K 4 swap01 (subV4CharNe2Gens K i) = subV4CharNe2Gens K (swap12 i)) ∧
    (∀ i, permAction K 4 swap12 (subV4CharNe2Gens K i) = subV4CharNe2Gens K (swap01 i)) := by
  let x0 : RatField K 4 := var 0
  let x1 : RatField K 4 := var 1
  let x2 : RatField K 4 := var 2
  let x3 : RatField K 4 := var 3
  let s : RatField K 4 := x0 + x1 + x2 + x3
  let v0 : RatField K 4 := x0 + x1 - x2 - x3
  let v1 : RatField K 4 := x0 - x1 + x2 - x3
  let v2 : RatField K 4 := x0 - x1 - x2 + x3
  let w0 : RatField K 4 := v1 * v2 / v0
  let w1 : RatField K 4 := v2 * v0 / v1
  let w2 : RatField K 4 := v0 * v1 / v2
  have hd10 : dswap01 0 = 1 := by decide
  have hd11 : dswap01 1 = 0 := by decide
  have hd12 : dswap01 2 = 3 := by decide
  have hd13 : dswap01 3 = 2 := by decide
  have hd20 : dswap02 0 = 2 := by decide
  have hd21 : dswap02 1 = 3 := by decide
  have hd22 : dswap02 2 = 0 := by decide
  have hd23 : dswap02 3 = 1 := by decide
  have hd30 : dswap03 0 = 3 := by decide
  have hd31 : dswap03 1 = 2 := by decide
  have hd32 : dswap03 2 = 1 := by decide
  have hd33 : dswap03 3 = 0 := by decide
  have hs01_0 : swap01 0 = 1 := by decide
  have hs01_1 : swap01 1 = 0 := by decide
  have hs01_2 : swap01 2 = 2 := by decide
  have hs01_3 : swap01 3 = 3 := by decide
  have hs12_0 : swap12 0 = 0 := by decide
  have hs12_1 : swap12 1 = 2 := by decide
  have hs12_2 : swap12 2 = 1 := by decide
  have hs12_3 : swap12 3 = 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro i σ hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · simp
    · have a0 : permAction K 4 dswap01 v0 = v0 := by simp only [v0, x0, x1, x2, x3, map_add, map_sub, permAction_var, hd10, hd11, hd12, hd13]; ring
      have a1 : permAction K 4 dswap01 v1 = -v1 := by simp only [v1, x0, x1, x2, x3, map_add, map_sub, permAction_var, hd10, hd11, hd12, hd13]; ring
      have a2 : permAction K 4 dswap01 v2 = -v2 := by simp only [v2, x0, x1, x2, x3, map_add, map_sub, permAction_var, hd10, hd11, hd12, hd13]; ring
      match i with
      | 0 => change permAction K 4 dswap01 w0 = w0; simp only [w0, map_div₀, map_mul, a0, a1, a2, neg_mul, mul_neg, neg_neg]
      | 1 => change permAction K 4 dswap01 w1 = w1; simp only [w1, map_div₀, map_mul, a0, a1, a2, neg_mul, neg_div_neg_eq]
      | 2 => change permAction K 4 dswap01 w2 = w2; simp only [w2, map_div₀, map_mul, a0, a1, a2, mul_neg, neg_div_neg_eq]
      | 3 => change permAction K 4 dswap01 s = s; simp only [s, x0, x1, x2, x3, map_add, permAction_var, hd10, hd11, hd12, hd13]; ring
    · have a0 : permAction K 4 dswap02 v0 = -v0 := by simp only [v0, x0, x1, x2, x3, map_add, map_sub, permAction_var, hd20, hd21, hd22, hd23]; ring
      have a1 : permAction K 4 dswap02 v1 = v1 := by simp only [v1, x0, x1, x2, x3, map_add, map_sub, permAction_var, hd20, hd21, hd22, hd23]; ring
      have a2 : permAction K 4 dswap02 v2 = -v2 := by simp only [v2, x0, x1, x2, x3, map_add, map_sub, permAction_var, hd20, hd21, hd22, hd23]; ring
      match i with
      | 0 => change permAction K 4 dswap02 w0 = w0; simp only [w0, map_div₀, map_mul, a0, a1, a2, mul_neg, neg_div_neg_eq]
      | 1 => change permAction K 4 dswap02 w1 = w1; simp only [w1, map_div₀, map_mul, a0, a1, a2, neg_mul, mul_neg, neg_neg]
      | 2 => change permAction K 4 dswap02 w2 = w2; simp only [w2, map_div₀, map_mul, a0, a1, a2, neg_mul, neg_div_neg_eq]
      | 3 => change permAction K 4 dswap02 s = s; simp only [s, x0, x1, x2, x3, map_add, permAction_var, hd20, hd21, hd22, hd23]; ring
    · have a0 : permAction K 4 dswap03 v0 = -v0 := by simp only [v0, x0, x1, x2, x3, map_add, map_sub, permAction_var, hd30, hd31, hd32, hd33]; ring
      have a1 : permAction K 4 dswap03 v1 = -v1 := by simp only [v1, x0, x1, x2, x3, map_add, map_sub, permAction_var, hd30, hd31, hd32, hd33]; ring
      have a2 : permAction K 4 dswap03 v2 = v2 := by simp only [v2, x0, x1, x2, x3, map_add, map_sub, permAction_var, hd30, hd31, hd32, hd33]; ring
      match i with
      | 0 => change permAction K 4 dswap03 w0 = w0; simp only [w0, map_div₀, map_mul, a0, a1, a2, neg_mul, neg_div_neg_eq]
      | 1 => change permAction K 4 dswap03 w1 = w1; simp only [w1, map_div₀, map_mul, a0, a1, a2, mul_neg, neg_div_neg_eq]
      | 2 => change permAction K 4 dswap03 w2 = w2; simp only [w2, map_div₀, map_mul, a0, a1, a2, neg_mul, mul_neg, neg_neg]
      | 3 => change permAction K 4 dswap03 s = s; simp only [s, x0, x1, x2, x3, map_add, permAction_var, hd30, hd31, hd32, hd33]; ring
  · have a0 : permAction K 4 swap01 v0 = v0 := by simp only [v0, x0, x1, x2, x3, map_add, map_sub, permAction_var, hs01_0, hs01_1, hs01_2, hs01_3]; ring
    have a1 : permAction K 4 swap01 v1 = -v2 := by simp only [v1, v2, x0, x1, x2, x3, map_add, map_sub, permAction_var, hs01_0, hs01_1, hs01_2, hs01_3]; ring
    have a2 : permAction K 4 swap01 v2 = -v1 := by simp only [v1, v2, x0, x1, x2, x3, map_add, map_sub, permAction_var, hs01_0, hs01_1, hs01_2, hs01_3]; ring
    intro i
    match i with
    | 0 => rw [hs12_0]; change permAction K 4 swap01 w0 = w0; simp only [w0, map_div₀, map_mul, a0, a1, a2]; rw [neg_mul_neg, mul_comm]
    | 1 => rw [hs12_1]; change permAction K 4 swap01 w1 = w2; simp only [w1, w2, map_div₀, map_mul, a0, a1, a2]; rw [neg_mul, neg_div_neg_eq, mul_comm]
    | 2 => rw [hs12_2]; change permAction K 4 swap01 w2 = w1; simp only [w1, w2, map_div₀, map_mul, a0, a1, a2]; rw [mul_neg, neg_div_neg_eq, mul_comm]
    | 3 => rw [hs12_3]; change permAction K 4 swap01 s = s; simp only [s, x0, x1, x2, x3, map_add, permAction_var, hs01_0, hs01_1, hs01_2, hs01_3]; ring
  · have a0 : permAction K 4 swap12 v0 = v1 := by simp only [v0, v1, x0, x1, x2, x3, map_add, map_sub, permAction_var, hs12_0, hs12_1, hs12_2, hs12_3]; ring
    have a1 : permAction K 4 swap12 v1 = v0 := by simp only [v0, v1, x0, x1, x2, x3, map_add, map_sub, permAction_var, hs12_0, hs12_1, hs12_2, hs12_3]; ring
    have a2 : permAction K 4 swap12 v2 = v2 := by simp only [v2, x0, x1, x2, x3, map_add, map_sub, permAction_var, hs12_0, hs12_1, hs12_2, hs12_3]; ring
    intro i
    match i with
    | 0 => rw [hs01_0]; change permAction K 4 swap12 w0 = w1; simp only [w0, w1, map_div₀, map_mul, a0, a1, a2]; rw [mul_comm v0 v2]
    | 1 => rw [hs01_1]; change permAction K 4 swap12 w1 = w0; simp only [w0, w1, map_div₀, map_mul, a0, a1, a2]; rw [mul_comm v2 v1]
    | 2 => rw [hs01_2]; change permAction K 4 swap12 w2 = w2; simp only [w2, map_div₀, map_mul, a0, a1, a2]; rw [mul_comm v1 v0]
    | 3 => rw [hs01_3]; change permAction K 4 swap12 s = s; simp only [s, x0, x1, x2, x3, map_add, permAction_var, hs12_0, hs12_1, hs12_2, hs12_3]; ring

/-- Class 7 (char ≠ 2, equivariant): character-ratio basis `w0, w1, w2, s` for `subV4`. -/
private lemma rational_subV4_charNe2 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    ∃ (u : Fin 4 → RatField K 4)
      (φ : IntermediateField.fixedField (subV4.map (permAction K 4)) ≃ₐ[K] RatField K 4),
      (∀ i, (φ.symm (var i) : RatField K 4) = u i) ∧
      (∀ i, ∀ σ ∈ subV4, permAction K 4 σ (u i) = u i) ∧
      (∀ i, permAction K 4 swap01 (u i) = u (swap12 i)) ∧
      (∀ i, permAction K 4 swap12 (u i) = u (swap01 i)) := by
  let x0 : RatField K 4 := var 0
  let x1 : RatField K 4 := var 1
  let x2 : RatField K 4 := var 2
  let x3 : RatField K 4 := var 3
  have h2R : (2 : RatField K 4) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (RatField K 4)) 2]
    exact (map_ne_zero_iff (algebraMap K (RatField K 4)) (FaithfulSMul.algebraMap_injective K _)).mpr h2
  have h4R : (4 : RatField K 4) ≠ 0 := by
    have : (4 : RatField K 4) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2R h2R
  let s : RatField K 4 := x0 + x1 + x2 + x3
  let v0 : RatField K 4 := x0 + x1 - x2 - x3
  let v1 : RatField K 4 := x0 - x1 + x2 - x3
  let v2 : RatField K 4 := x0 - x1 - x2 + x3
  have hv0_ne : v0 ≠ 0 := by
    let P : MvPolynomial (Fin 4) K :=
      MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2 - MvPolynomial.X 3
    have hP : algebraMap (MvPolynomial (Fin 4) K) (RatField K 4) P ≠ 0 :=
      algebraMap_ne_zero_of_eval4 P ![1, 0, 0, 0] (by simp [P])
    simpa [P, v0, x0, x1, x2, x3, var] using hP
  have hv1_ne : v1 ≠ 0 := by
    let P : MvPolynomial (Fin 4) K :=
      MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.X 2 - MvPolynomial.X 3
    have hP : algebraMap (MvPolynomial (Fin 4) K) (RatField K 4) P ≠ 0 :=
      algebraMap_ne_zero_of_eval4 P ![1, 0, 0, 0] (by simp [P])
    simpa [P, v1, x0, x1, x2, x3, var] using hP
  have hv2_ne : v2 ≠ 0 := by
    let P : MvPolynomial (Fin 4) K :=
      MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2 + MvPolynomial.X 3
    have hP : algebraMap (MvPolynomial (Fin 4) K) (RatField K 4) P ≠ 0 :=
      algebraMap_ne_zero_of_eval4 P ![1, 0, 0, 0] (by simp [P])
    simpa [P, v2, x0, x1, x2, x3, var] using hP
  let w0 : RatField K 4 := v1 * v2 / v0
  let w1 : RatField K 4 := v2 * v0 / v1
  let w2 : RatField K 4 := v0 * v1 / v2
  let E := IntermediateField.adjoin K (Set.range (subV4CharNe2Gens K))
  have hw0E : w0 ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have hw1E : w1 ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have hw2E : w2 ∈ E := IntermediateField.subset_adjoin K _ ⟨2, rfl⟩
  have hsE : s ∈ E := IntermediateField.subset_adjoin K _ ⟨3, rfl⟩
  let p₁ : Polynomial E := X ^ 2 + C (0 : E) * X + C (-(⟨w1, hw1E⟩ * ⟨w2, hw2E⟩))
  have ⟨hmon₁, hdeg₁⟩ := monic_quad (0 : E) (-(⟨w1, hw1E⟩ * ⟨w2, hw2E⟩))
  have hroot₁ : Polynomial.aeval v0 p₁ = 0 := by
    simp only [p₁, map_add, map_mul, map_pow, map_neg, map_zero, Polynomial.aeval_X, Polynomial.aeval_C]
    change v0 ^ 2 + 0 * v0 + -(w1 * w2) = 0
    dsimp only [w1, w2]; field_simp [hv1_ne, hv2_ne]; ring
  obtain ⟨hfd₁, hfin₁⟩ := finite_and_finrank_adjoin_simple_le v0 p₁ hmon₁ hroot₁
  have hle₁ : Module.finrank E E⟮v0⟯ ≤ 2 := le_trans hfin₁ hdeg₁
  let E₁ := E⟮v0⟯
  have hw2w0E₁ : w2 * w0 ∈ E₁ := E₁.algebraMap_mem ⟨w2 * w0, E.mul_mem hw2E hw0E⟩
  let p₂ : Polynomial E₁ := X ^ 2 + C (0 : E₁) * X + C (-⟨w2 * w0, hw2w0E₁⟩)
  have ⟨hmon₂, hdeg₂⟩ := monic_quad (0 : E₁) (-⟨w2 * w0, hw2w0E₁⟩)
  have hroot₂ : Polynomial.aeval v1 p₂ = 0 := by
    simp only [p₂, map_add, map_mul, map_pow, map_neg, map_zero, Polynomial.aeval_X, Polynomial.aeval_C]
    change v1 ^ 2 + 0 * v1 + -(w2 * w0) = 0
    dsimp only [w2, w0]; field_simp [hv2_ne, hv0_ne]; ring
  have htop₂ : E₁⟮v1⟯ = ⊤ := by
    have hv0_mem : v0 ∈ E₁⟮v1⟯ :=
      (E₁⟮v1⟯).algebraMap_mem ⟨v0, IntermediateField.mem_adjoin_simple_self E v0⟩
    have hv1_mem : v1 ∈ E₁⟮v1⟯ := IntermediateField.mem_adjoin_simple_self E₁ v1
    have hw0_mem : w0 ∈ E₁⟮v1⟯ := (E₁⟮v1⟯).algebraMap_mem ⟨w0, E₁.algebraMap_mem ⟨w0, hw0E⟩⟩
    have hv2_mem : v2 ∈ E₁⟮v1⟯ := by
      have hv2_eq : v2 = w0 * v0 / v1 := by dsimp only [w0]; field_simp [hv0_ne, hv1_ne]
      rw [hv2_eq]; exact (E₁⟮v1⟯).div_mem ((E₁⟮v1⟯).mul_mem hw0_mem hv0_mem) hv1_mem
    have hs_mem : s ∈ E₁⟮v1⟯ := (E₁⟮v1⟯).algebraMap_mem ⟨s, E₁.algebraMap_mem ⟨s, hsE⟩⟩
    have h4_mem : (4 : RatField K 4) ∈ E₁⟮v1⟯ := by
      rw [← map_ofNat (algebraMap K (RatField K 4)) 4]
      exact (E₁⟮v1⟯).algebraMap_mem ⟨algebraMap K _ 4, E₁.algebraMap_mem ⟨algebraMap K _ 4, E.algebraMap_mem 4⟩⟩
    apply eq_top_of_var_mem _ (fun c =>
      (E₁⟮v1⟯).algebraMap_mem ⟨algebraMap K _ c, E₁.algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩⟩)
    intro i
    match i with
    | 0 =>
      have h : x0 = (s + v0 + v1 + v2) / 4 := by rw [eq_div_iff h4R]; dsimp only [s, v0, v1, v2]; ring
      rw [show var (0 : Fin 4) = x0 from rfl, h]
      exact (E₁⟮v1⟯).div_mem ((E₁⟮v1⟯).add_mem ((E₁⟮v1⟯).add_mem ((E₁⟮v1⟯).add_mem hs_mem hv0_mem) hv1_mem) hv2_mem) h4_mem
    | 1 =>
      have h : x1 = (s + v0 - v1 - v2) / 4 := by rw [eq_div_iff h4R]; dsimp only [s, v0, v1, v2]; ring
      rw [show var (1 : Fin 4) = x1 from rfl, h]
      exact (E₁⟮v1⟯).div_mem ((E₁⟮v1⟯).sub_mem ((E₁⟮v1⟯).sub_mem ((E₁⟮v1⟯).add_mem hs_mem hv0_mem) hv1_mem) hv2_mem) h4_mem
    | 2 =>
      have h : x2 = (s - v0 + v1 - v2) / 4 := by rw [eq_div_iff h4R]; dsimp only [s, v0, v1, v2]; ring
      rw [show var (2 : Fin 4) = x2 from rfl, h]
      exact (E₁⟮v1⟯).div_mem ((E₁⟮v1⟯).sub_mem ((E₁⟮v1⟯).add_mem ((E₁⟮v1⟯).sub_mem hs_mem hv0_mem) hv1_mem) hv2_mem) h4_mem
    | 3 =>
      have h : x3 = (s - v0 - v1 + v2) / 4 := by rw [eq_div_iff h4R]; dsimp only [s, v0, v1, v2]; ring
      rw [show var (3 : Fin 4) = x3 from rfl, h]
      exact (E₁⟮v1⟯).div_mem ((E₁⟮v1⟯).add_mem ((E₁⟮v1⟯).sub_mem ((E₁⟮v1⟯).sub_mem hs_mem hv0_mem) hv1_mem) hv2_mem) h4_mem
  obtain ⟨hfd₂, hfin₂⟩ := finite_and_finrank_le_of_adjoin_eq_top v1 p₂ hmon₂ hroot₂ htop₂
  have hle₂ : Module.finrank E₁ (RatField K 4) ≤ 2 := le_trans hfin₂ hdeg₂
  have : FiniteDimensional E E₁ := hfd₁
  have : FiniteDimensional E₁ (RatField K 4) := hfd₂
  have hfd : FiniteDimensional E (RatField K 4) := Module.Finite.trans E₁ (RatField K 4)
  have hfin : Module.finrank E (RatField K 4) ≤ 4 := by
    rw [← Module.finrank_mul_finrank E E₁ (RatField K 4)]
    exact Nat.mul_le_mul hle₁ hle₂
  obtain ⟨hfix, hs01_act, hs12_act⟩ := subV4CharNe2Gens_actions K
  obtain ⟨φ, hφ⟩ := rational_of_generators_equiv subV4 (subV4CharNe2Gens K) hfix hfd
    (hfin.trans_eq card_subV4.symm)
  exact ⟨subV4CharNe2Gens K, φ, hφ, hfix, hs01_act, hs12_act⟩

/-- Class 7 (equivariant): the normal Klein four-group `subV4` has a pure-transcendence basis
`u : Fin 4 → RatField K 4` on which `swap01` acts as `swap12` and `swap12` acts as `swap01`
(in EVERY characteristic, including characteristic `2`). -/
private lemma rational_subV4_equivariant (K : Type) [Field K] :
    ∃ (u : Fin 4 → RatField K 4)
      (φ : IntermediateField.fixedField (subV4.map (permAction K 4)) ≃ₐ[K] RatField K 4),
      (∀ i, (φ.symm (var i) : RatField K 4) = u i) ∧
      (∀ i, ∀ σ ∈ subV4, permAction K 4 σ (u i) = u i) ∧
      (∀ i, permAction K 4 swap01 (u i) = u (swap12 i)) ∧
      (∀ i, permAction K 4 swap12 (u i) = u (swap01 i)) := by
  by_cases h2 : (2 : K) = 0
  · exact rational_subV4_char2 K h2
  · exact rational_subV4_charNe2 K h2

/-- Helper: action of a product of two permutations on `u`. -/
private lemma permAction_mul_u {K : Type} [Field K] {u : Fin 4 → RatField K 4}
    {g₁ g₂ q₁ q₂ : Equiv.Perm (Fin 4)}
    (h₁ : ∀ i, permAction K 4 g₁ (u i) = u (q₁ i))
    (h₂ : ∀ i, permAction K 4 g₂ (u i) = u (q₂ i)) :
    ∀ i, permAction K 4 (g₁ * g₂) (u i) = u ((q₁ * q₂) i) := by
  intro i
  rw [map_mul, AlgEquiv.mul_apply, h₂ i, h₁ (q₂ i)]
  rfl

/-- Class 7: normal Klein four-group `subV4`. -/
private lemma rational_subV4_four (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      (subV4.map (permAction K 4)) ≃ₐ[K] RatField K 4) := by
  obtain ⟨_, φ, _, _, _, _⟩ := rational_subV4_equivariant K
  exact ⟨φ⟩

/-- Class 9: dihedral subgroup `subD4` (order 8), via `S_4 / V_4` reduction to `⟨swap12⟩`. -/
private lemma rational_subD4_four (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      (subD4.map (permAction K 4)) ≃ₐ[K] RatField K 4) := by
  obtain ⟨u, φ, hφ, hV4, hs01, _⟩ := rational_subV4_equivariant K
  have hNG : subV4 ≤ subD4 := by
    intro σ hσ; change σ * dswap01 = dswap01 * σ; rcases hσ with rfl | rfl | rfl | rfl <;> decide
  have hcoset : ∀ g : Equiv.Perm (Fin 4), g * dswap01 = dswap01 * g →
      (g = 1 ∨ g = dswap01 ∨ g = dswap02 ∨ g = dswap03) ∨
      (g * swap01 = 1 ∨ g * swap01 = dswap01 ∨ g * swap01 = dswap02 ∨ g * swap01 = dswap03) := by
    intro g hg
    obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor g
    rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hg (by decide) | decide
  have hGQ : ∀ g ∈ subD4, ∃ q ∈ Subgroup.zpowers swap12,
      ∀ i, permAction K 4 g (u i) = u (q i) := by
    intro g hg
    rcases hcoset g hg with hmem | hmem
    · exact ⟨1, Subgroup.one_mem _, fun i => by simpa using hV4 i g hmem⟩
    · refine ⟨swap12, Subgroup.mem_zpowers swap12, ?_⟩
      have hge : g = (g * swap01) * swap01 := by
        have hsq : swap01 * swap01 = 1 := by decide
        rw [mul_assoc, hsq, mul_one]
      have hact := permAction_mul_u (u := u) (g₁ := g * swap01) (g₂ := swap01) (q₁ := 1)
        (q₂ := swap12) (fun i => by simpa using hV4 i (g * swap01) hmem) hs01
      simpa [← hge] using hact
  have hQG : ∀ q ∈ Subgroup.zpowers swap12, ∃ g ∈ subD4,
      ∀ i, permAction K 4 g (u i) = u (q i) := by
    intro q hq
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hq
    have hpow : swap12 ^ (2 : ℤ) = 1 := by decide
    have hmod : swap12 ^ k = 1 ∨ swap12 ^ k = swap12 := by
      have hk := Int.emod_add_mul_ediv k 2
      have h1 : swap12 ^ k = swap12 ^ (k % 2) := by
        conv_lhs => rw [← hk]
        rw [zpow_add, zpow_mul, hpow, one_zpow, mul_one]
      rw [h1]
      have h0 : 0 ≤ k % 2 := Int.emod_nonneg k (by decide)
      have h2 : k % 2 < 2 := Int.emod_lt_of_pos k (by decide)
      interval_cases (k % 2)
      · left; rfl
      · right; simp
    rcases hmod with h1 | h1
    · rw [h1]; exact ⟨1, subD4.one_mem, fun i => by simp⟩
    · rw [h1]; exact ⟨swap01, by change swap01 * dswap01 = dswap01 * swap01; decide, hs01⟩
  obtain ⟨eqv1⟩ := fixedField_quotient_equiv subV4 subD4 (Subgroup.zpowers swap12) hNG u φ hφ hGQ hQG
  let τ : Equiv.Perm (Fin 4) := swap02
  have hconj : Subgroup.zpowers swap12 = (Subgroup.zpowers swap01).map (MulAut.conj τ).toMonoidHom := by
    have hτ : τ * swap01 * τ⁻¹ = swap12 := by decide
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      refine ⟨swap01 ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩, ?_⟩
      rw [← hτ, conj_zpow]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      rw [← conj_zpow, hτ]
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
  obtain ⟨eqv2⟩ := fixedField_congr_conj (K := K) (Subgroup.zpowers swap01) (Subgroup.zpowers swap12) τ hconj
  obtain ⟨eqv3⟩ := rational_swap01_four K
  exact ⟨eqv1.trans (eqv2.symm.trans eqv3)⟩

/-- Class 10: alternating group `subA4` (order 12), via `S_4 / V_4` reduction to `⟨cycle3_4⟩`. -/
private lemma rational_subA4_four (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      (subA4.map (permAction K 4)) ≃ₐ[K] RatField K 4) := by
  obtain ⟨u, φ, hφ, hV4, hs01, hs12⟩ := rational_subV4_equivariant K
  have hNG : subV4 ≤ subA4 := by
    intro σ hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · exact subA4.one_mem
    · exact sign_dswap01
    · exact sign_dswap02
    · exact sign_dswap03
  have hc3_act : ∀ i, permAction K 4 cycle3_4 (u i) = u (cycle3_4⁻¹ i) := by
    have h1 : swap01 * swap12 = cycle3_4 := by decide
    have h2 : swap12 * swap01 = cycle3_4⁻¹ := by decide
    have hact := permAction_mul_u hs01 hs12
    rwa [h1, h2] at hact
  have hc3inv_act : ∀ i, permAction K 4 cycle3_4⁻¹ (u i) = u (cycle3_4 i) := by
    have h1 : cycle3_4 * cycle3_4 = cycle3_4⁻¹ := by decide
    have h2 : cycle3_4⁻¹ * cycle3_4⁻¹ = cycle3_4 := by decide
    have hact := permAction_mul_u hc3_act hc3_act
    rwa [h1, h2] at hact
  have hGQ : ∀ g ∈ subA4, ∃ q ∈ Subgroup.zpowers cycle3_4,
      ∀ i, permAction K 4 g (u i) = u (q i) := by
    intro g hg
    obtain ⟨v, hv, s, hs, rfl⟩ := (mem_subA4_iff g).mp hg
    rcases hs with rfl | rfl | rfl
    · exact ⟨1, Subgroup.one_mem _, fun i => by simpa using hV4 i v hv⟩
    · refine ⟨cycle3_4⁻¹, inv_mem (Subgroup.mem_zpowers cycle3_4), ?_⟩
      have hact := permAction_mul_u (u := u) (g₁ := v) (g₂ := cycle3_4)
        (q₁ := 1) (q₂ := cycle3_4⁻¹) (fun i => by simpa using hV4 i v hv) hc3_act
      simpa using hact
    · refine ⟨cycle3_4, Subgroup.mem_zpowers cycle3_4, ?_⟩
      have hact := permAction_mul_u (u := u) (g₁ := v) (g₂ := cycle3_4⁻¹)
        (q₁ := 1) (q₂ := cycle3_4) (fun i => by simpa using hV4 i v hv) hc3inv_act
      simpa using hact
  have hQG : ∀ q ∈ Subgroup.zpowers cycle3_4, ∃ g ∈ subA4,
      ∀ i, permAction K 4 g (u i) = u (q i) := by
    intro q hq
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hq
    have hpow : cycle3_4 ^ (3 : ℤ) = 1 := by decide
    have hmod : cycle3_4 ^ k = 1 ∨ cycle3_4 ^ k = cycle3_4 ∨ cycle3_4 ^ k = cycle3_4⁻¹ := by
      have hk := Int.emod_add_mul_ediv k 3
      have h1 : cycle3_4 ^ k = cycle3_4 ^ (k % 3) := by
        conv_lhs => rw [← hk]
        rw [zpow_add, zpow_mul, hpow, one_zpow, mul_one]
      rw [h1]
      have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
      have h3 : k % 3 < 3 := Int.emod_lt_of_pos k (by decide)
      interval_cases (k % 3)
      · left; rfl
      · right; left; simp
      · right; right; decide
    rcases hmod with h1 | h1 | h1
    · rw [h1]; exact ⟨1, subA4.one_mem, fun i => by simp⟩
    · rw [h1]; exact ⟨cycle3_4⁻¹, sign_cycle3_4_inv, hc3inv_act⟩
    · rw [h1]; exact ⟨cycle3_4, sign_cycle3_4, hc3_act⟩
  obtain ⟨eqv1⟩ := fixedField_quotient_equiv subV4 subA4 (Subgroup.zpowers cycle3_4) hNG u φ hφ hGQ hQG
  obtain ⟨eqv2⟩ := rational_cycle3_four K
  exact ⟨eqv1.trans eqv2⟩

/-- Class 11: full symmetric group `⊤ = S_4`, via `S_4 / V_4` reduction to `subS3`. -/
private lemma rational_top_four (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      ((⊤ : Subgroup (Equiv.Perm (Fin 4))).map (permAction K 4)) ≃ₐ[K] RatField K 4) := by
  obtain ⟨u, φ, hφ, hV4, hs01, hs12⟩ := rational_subV4_equivariant K
  have hNG : subV4 ≤ ⊤ := le_top
  have hc3_act : ∀ i, permAction K 4 cycle3_4 (u i) = u (cycle3_4⁻¹ i) := by
    have h1 : swap01 * swap12 = cycle3_4 := by decide
    have h2 : swap12 * swap01 = cycle3_4⁻¹ := by decide
    have hact := permAction_mul_u hs01 hs12
    rwa [h1, h2] at hact
  have hc3inv_act : ∀ i, permAction K 4 cycle3_4⁻¹ (u i) = u (cycle3_4 i) := by
    have h1 : cycle3_4 * cycle3_4 = cycle3_4⁻¹ := by decide
    have h2 : cycle3_4⁻¹ * cycle3_4⁻¹ = cycle3_4 := by decide
    have hact := permAction_mul_u hc3_act hc3_act
    rwa [h1, h2] at hact
  have hs02_act : ∀ i, permAction K 4 swap02 (u i) = u (swap02 i) := by
    have h1 : cycle3_4 * swap01 = swap02 := by decide
    have h2 : cycle3_4⁻¹ * swap12 = swap02 := by decide
    have hact := permAction_mul_u hc3_act hs01
    rwa [h1, h2] at hact
  have hGQ : ∀ g ∈ (⊤ : Subgroup (Equiv.Perm (Fin 4))), ∃ q ∈ subS3,
      ∀ i, permAction K 4 g (u i) = u (q i) := by
    intro g _
    obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor g
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, subS3.one_mem, fun i => by simpa using hV4 i v hv⟩
    · refine ⟨swap12, by change swap12 3 = 3; decide, ?_⟩
      simpa using permAction_mul_u (u := u) (g₁ := v) (g₂ := swap01) (q₁ := 1) (q₂ := swap12)
        (fun i => by simpa using hV4 i v hv) hs01
    · refine ⟨swap01, by change swap01 3 = 3; decide, ?_⟩
      simpa using permAction_mul_u (u := u) (g₁ := v) (g₂ := swap12) (q₁ := 1) (q₂ := swap01)
        (fun i => by simpa using hV4 i v hv) hs12
    · refine ⟨swap02, by change swap02 3 = 3; decide, ?_⟩
      simpa using permAction_mul_u (u := u) (g₁ := v) (g₂ := swap02) (q₁ := 1) (q₂ := swap02)
        (fun i => by simpa using hV4 i v hv) hs02_act
    · refine ⟨cycle3_4⁻¹, by change cycle3_4⁻¹ 3 = 3; decide, ?_⟩
      simpa using permAction_mul_u (u := u) (g₁ := v) (g₂ := cycle3_4) (q₁ := 1) (q₂ := cycle3_4⁻¹)
        (fun i => by simpa using hV4 i v hv) hc3_act
    · refine ⟨cycle3_4, by change cycle3_4 3 = 3; decide, ?_⟩
      simpa using permAction_mul_u (u := u) (g₁ := v) (g₂ := cycle3_4⁻¹) (q₁ := 1) (q₂ := cycle3_4)
        (fun i => by simpa using hV4 i v hv) hc3inv_act
  have hQG : ∀ q ∈ subS3, ∃ g ∈ (⊤ : Subgroup (Equiv.Perm (Fin 4))),
      ∀ i, permAction K 4 g (u i) = u (q i) := by
    intro q hq
    rcases subS3_cases q hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, trivial, fun i => by simp⟩
    · exact ⟨swap12, trivial, hs12⟩
    · exact ⟨swap01, trivial, hs01⟩
    · exact ⟨swap02, trivial, hs02_act⟩
    · exact ⟨cycle3_4⁻¹, trivial, hc3inv_act⟩
    · exact ⟨cycle3_4, trivial, hc3_act⟩
  obtain ⟨eqv1⟩ := fixedField_quotient_equiv subV4 ⊤ subS3 hNG u φ hφ hGQ hQG
  obtain ⟨eqv2⟩ := rational_subS3_four K
  exact ⟨eqv1.trans eqv2⟩

/-! ### Subgroup Classification for `Equiv.Perm (Fin 4)` up to Conjugacy -/

private lemma perm4_subV4_normal (τ g : Equiv.Perm (Fin 4))
    (hg : g = 1 ∨ g = dswap01 ∨ g = dswap02 ∨ g = dswap03) :
    τ * g * τ⁻¹ = 1 ∨ τ * g * τ⁻¹ = dswap01 ∨ τ * g * τ⁻¹ = dswap02 ∨ τ * g * τ⁻¹ = dswap03 := by
  obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor τ
  rcases hg with rfl | rfl | rfl | rfl
  · left; simp
  all_goals
    rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

private lemma perm4_order2_conj (g : Equiv.Perm (Fin 4)) (hne : g ≠ 1) (h2 : g * g = 1) :
    (∃ τ : Equiv.Perm (Fin 4), τ * g * τ⁻¹ = swap01) ∨
    (∃ τ : Equiv.Perm (Fin 4), τ * g * τ⁻¹ = dswap01) := by
  obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor g
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide : (1 : Equiv.Perm (Fin 4)) * 1 = 1) hne
    | exact absurd h2 (by decide)
    | exact Or.inl ⟨1, by decide⟩
    | exact Or.inl ⟨swap02, by decide⟩
    | exact Or.inl ⟨swap12, by decide⟩
    | exact Or.inl ⟨dswap02, by decide⟩
    | exact Or.inl ⟨swap03, by decide⟩
    | exact Or.inl ⟨swap13, by decide⟩
    | exact Or.inr ⟨1, by decide⟩
    | exact Or.inr ⟨swap12, by decide⟩
    | exact Or.inr ⟨swap02, by decide⟩

private lemma perm4_order3_conj (g : Equiv.Perm (Fin 4)) (hne : g ≠ 1) (h3 : g * g * g = 1) :
    ∃ τ : Equiv.Perm (Fin 4), τ * g * τ⁻¹ = cycle3_4 := by
  obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor g
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide : (1 : Equiv.Perm (Fin 4)) * 1 = 1) hne
    | exact absurd h3 (by decide)
    | exact ⟨1, by decide⟩
    | exact ⟨swap01, by decide⟩
    | exact ⟨dswap03, by decide⟩
    | exact ⟨swap13, by decide⟩
    | exact ⟨dswap01, by decide⟩
    | exact ⟨swap03, by decide⟩
    | exact ⟨dswap02, by decide⟩
    | exact ⟨swap23, by decide⟩

private lemma perm4_order4_conj (g : Equiv.Perm (Fin 4)) (h2 : g * g ≠ 1) (h4 : g ^ 4 = 1) :
    ∃ τ : Equiv.Perm (Fin 4), τ * g * τ⁻¹ = cycle4 := by
  obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor g
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide) h2
    | exact absurd h4 (by decide)
    | exact ⟨swap23, by decide⟩
    | exact ⟨swap02, by decide⟩
    | exact ⟨swap03, by decide⟩
    | exact ⟨swap01, by decide⟩
    | exact ⟨swap12, by decide⟩
    | exact ⟨1, by decide⟩

private lemma perm4_comm_swap01_mem_subV4' (h : Equiv.Perm (Fin 4))
    (hcomm : h * swap01 = swap01 * h) :
    (h 0 = 0 ∧ h 1 = 1) ∨ (h 0 = 1 ∧ h 1 = 0) := by
  obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor h
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd hcomm (by decide) | decide

private lemma perm4_klein_conj (g₁ g₂ : Equiv.Perm (Fin 4))
    (h1ne : g₁ ≠ 1) (h2ne : g₂ ≠ 1) (_hne : g₁ ≠ g₂)
    (h1sq : g₁ * g₁ = 1) (h2sq : g₂ * g₂ = 1) (hcomm : g₁ * g₂ = g₂ * g₁) :
    ((g₁ = 1 ∨ g₁ = dswap01 ∨ g₁ = dswap02 ∨ g₁ = dswap03) ∧
      (g₂ = 1 ∨ g₂ = dswap01 ∨ g₂ = dswap02 ∨ g₂ = dswap03)) ∨
    ∃ τ : Equiv.Perm (Fin 4),
      (((τ * g₁ * τ⁻¹) 0 = 0 ∧ (τ * g₁ * τ⁻¹) 1 = 1) ∨
        ((τ * g₁ * τ⁻¹) 0 = 1 ∧ (τ * g₁ * τ⁻¹) 1 = 0)) ∧
      (((τ * g₂ * τ⁻¹) 0 = 0 ∧ (τ * g₂ * τ⁻¹) 1 = 1) ∨
        ((τ * g₂ * τ⁻¹) 0 = 1 ∧ (τ * g₂ * τ⁻¹) 1 = 0)) := by
  have not_V4_conj_swap : ∀ g : Equiv.Perm (Fin 4), g ≠ 1 → g * g = 1 →
      ¬ (g = 1 ∨ g = dswap01 ∨ g = dswap02 ∨ g = dswap03) →
      ∃ τ : Equiv.Perm (Fin 4), τ * g * τ⁻¹ = swap01 := by
    intro g hgn hgs hnot
    rcases perm4_order2_conj g hgn hgs with h1 | ⟨τ, hτ⟩
    · exact h1
    · exfalso
      have hV := perm4_subV4_normal τ⁻¹ dswap01 (Or.inr (Or.inl rfl))
      have heq : τ⁻¹ * dswap01 * (τ⁻¹)⁻¹ = g := by rw [← hτ, inv_inv]; group
      rw [heq] at hV
      exact hnot hV
  by_cases h1V : g₁ = 1 ∨ g₁ = dswap01 ∨ g₁ = dswap02 ∨ g₁ = dswap03
  · by_cases h2V : g₂ = 1 ∨ g₂ = dswap01 ∨ g₂ = dswap02 ∨ g₂ = dswap03
    · exact Or.inl ⟨h1V, h2V⟩
    · right
      obtain ⟨τ, hτ⟩ := not_V4_conj_swap g₂ h2ne h2sq h2V
      refine ⟨τ, ?_, by rw [hτ]; decide⟩
      have hcm : (τ * g₁ * τ⁻¹) * swap01 = swap01 * (τ * g₁ * τ⁻¹) := by
        rw [← hτ]
        calc
          (τ * g₁ * τ⁻¹) * (τ * g₂ * τ⁻¹) = τ * (g₁ * g₂) * τ⁻¹ := by group
          _ = τ * (g₂ * g₁) * τ⁻¹ := by rw [hcomm]
          _ = (τ * g₂ * τ⁻¹) * (τ * g₁ * τ⁻¹) := by group
      exact perm4_comm_swap01_mem_subV4' (τ * g₁ * τ⁻¹) hcm
  · right
    obtain ⟨τ, hτ⟩ := not_V4_conj_swap g₁ h1ne h1sq h1V
    refine ⟨τ, by rw [hτ]; decide, ?_⟩
    have hcm : (τ * g₂ * τ⁻¹) * swap01 = swap01 * (τ * g₂ * τ⁻¹) := by
      rw [← hτ]
      calc
        (τ * g₂ * τ⁻¹) * (τ * g₁ * τ⁻¹) = τ * (g₂ * g₁) * τ⁻¹ := by group
        _ = τ * (g₁ * g₂) * τ⁻¹ := by rw [hcomm]
        _ = (τ * g₁ * τ⁻¹) * (τ * g₂ * τ⁻¹) := by group
    exact perm4_comm_swap01_mem_subV4' (τ * g₂ * τ⁻¹) hcm

private lemma perm4_order6_is_order3 (g : Equiv.Perm (Fin 4)) (h2 : g * g ≠ 1) (h6 : g ^ 6 = 1) :
    g * g * g = 1 := by
  obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor g
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd (by decide) h2 | exact absurd h6 (by decide) | decide

private def perm4ToCode (σ : Equiv.Perm (Fin 4)) : ℕ :=
  (σ 0).val * 64 + (σ 1).val * 16 + (σ 2).val * 4 + (σ 3).val

private lemma perm4ToCode_injective : Function.Injective perm4ToCode := by
  intro a b h
  have h0 : (a 0).val < 4 := (a 0).isLt
  have h1 : (a 1).val < 4 := (a 1).isLt
  have h2 : (a 2).val < 4 := (a 2).isLt
  have h3 : (a 3).val < 4 := (a 3).isLt
  have k0 : (b 0).val < 4 := (b 0).isLt
  have k1 : (b 1).val < 4 := (b 1).isLt
  have k2 : (b 2).val < 4 := (b 2).isLt
  have k3 : (b 3).val < 4 := (b 3).isLt
  dsimp only [perm4ToCode] at h
  ext i
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> omega

private lemma perm4_cycle3_words_gt6 (x : Equiv.Perm (Fin 4)) (hx : x 3 ≠ 3) :
    6 < ({1, cycle3_4, cycle3_4 * cycle3_4, x, cycle3_4 * x, cycle3_4 * cycle3_4 * x,
      x * cycle3_4, x * cycle3_4 * cycle3_4} : Finset (Equiv.Perm (Fin 4))).card := by
  let S : Finset (Equiv.Perm (Fin 4)) :=
    {1, cycle3_4, cycle3_4 * cycle3_4, x, cycle3_4 * x, cycle3_4 * cycle3_4 * x,
      x * cycle3_4, x * cycle3_4 * cycle3_4}
  let L : List ℕ :=
    [perm4ToCode 1, perm4ToCode cycle3_4, perm4ToCode (cycle3_4 * cycle3_4), perm4ToCode x,
      perm4ToCode (cycle3_4 * x), perm4ToCode (cycle3_4 * cycle3_4 * x),
      perm4ToCode (x * cycle3_4)]
  have hnod : L.Nodup := by
    dsimp only [L]
    obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor x
    rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (by decide) hx | decide
  have hsub : L.toFinset ⊆ S.image perm4ToCode := by
    intro c hc
    rw [List.mem_toFinset] at hc
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_image_of_mem perm4ToCode (by simp [S])
  have hcard_eq : (S.image perm4ToCode).card = S.card :=
    Finset.card_image_of_injective S perm4ToCode_injective
  have hle : 7 ≤ S.card := by
    rw [← hcard_eq]
    calc 7 = L.length := rfl
      _ = L.toFinset.card := (List.toFinset_card_of_nodup hnod).symm
      _ ≤ (S.image perm4ToCode).card := Finset.card_le_card hsub
  change 6 < S.card
  omega

private lemma perm4_pow4_or_pow3 (g : Equiv.Perm (Fin 4)) : g ^ 4 = 1 ∨ g ^ 3 = 1 := by
  obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor g
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma perm4_pow8_is_pow4 (g : Equiv.Perm (Fin 4)) (h8 : g ^ 8 = 1) : g ^ 4 = 1 := by
  rcases perm4_pow4_or_pow3 g with h4 | h3
  · exact h4
  · have h2 : g ^ 2 = 1 := by
      have h : (g ^ 3) ^ 2 * g ^ 2 = g ^ 8 := by rw [← pow_mul, ← pow_add]
      rw [h3, one_pow, one_mul, h8] at h
      exact h
    have h1 : g = 1 := by
      have h : g ^ 2 * g = g ^ 3 := by rw [← pow_succ]
      rw [h2, one_mul, h3] at h
      exact h
    rw [h1, one_pow]

private lemma perm4_pow4_sign_mem_subV4 (g : Equiv.Perm (Fin 4)) (h4 : g ^ 4 = 1)
    (hs : Equiv.Perm.sign g = 1) :
    g = 1 ∨ g = dswap01 ∨ g = dswap02 ∨ g = dswap03 := by
  obtain ⟨v, hv, s, hsA, rfl⟩ := (mem_subA4_iff g).mp hs
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hsA with rfl | rfl | rfl <;>
    first | exact absurd h4 (by decide) | decide

private lemma perm4_odd_conj_subD4 (h : Equiv.Perm (Fin 4)) (h4 : h ^ 4 = 1)
    (hnot : ¬ (h = 1 ∨ h = dswap01 ∨ h = dswap02 ∨ h = dswap03)) :
    ∃ τ : Equiv.Perm (Fin 4), (τ * h * τ⁻¹) * dswap01 = dswap01 * (τ * h * τ⁻¹) := by
  obtain ⟨v, hv, s, hs, rfl⟩ := perm4_factor h
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (by decide) hnot
    | exact absurd h4 (by decide)
    | exact ⟨1, by decide⟩
    | exact ⟨swap02, by decide⟩
    | exact ⟨swap12, by decide⟩

private lemma perm4_subA4_is_sq (g : Equiv.Perm (Fin 4)) (hs : Equiv.Perm.sign g = 1) :
    ∃ a : Equiv.Perm (Fin 4), g = a * a := by
  obtain ⟨v, hv, s, hsA, rfl⟩ := (mem_subA4_iff g).mp hs
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hsA with rfl | rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨cycle3_4⁻¹, by decide⟩
  · exact ⟨cycle3_4, by decide⟩
  · exact ⟨dswap02 * swap01, by decide⟩
  · exact ⟨dswap02 * cycle3_4⁻¹, by decide⟩
  · exact ⟨dswap03 * cycle3_4, by decide⟩
  · exact ⟨dswap01 * swap02, by decide⟩
  · exact ⟨dswap03 * cycle3_4⁻¹, by decide⟩
  · exact ⟨dswap01 * cycle3_4, by decide⟩
  · exact ⟨dswap01 * swap12, by decide⟩
  · exact ⟨dswap01 * cycle3_4⁻¹, by decide⟩
  · exact ⟨dswap02 * cycle3_4, by decide⟩

/-- Helper: conjugating `zpowers g` when `τ * g * τ⁻¹ = h`. -/
private lemma zpowers_eq_map_conj {α : Type*} [Group α] (g h τ : α) (hτ : τ * g * τ⁻¹ = h) :
    Subgroup.zpowers g = (Subgroup.zpowers h).map (MulAut.conj τ⁻¹).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine ⟨h ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩, ?_⟩
    rw [← hτ, inv_inv, conj_zpow]; group
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    rw [← hτ, inv_inv, conj_zpow]
    have : τ⁻¹ * (τ * g ^ k * τ⁻¹) * τ = g ^ k := by group
    rw [this]
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩

/-- Helper: if `G.map (conj τ) = H`, then `G = H.map (conj τ⁻¹)`. -/
private lemma eq_map_conj_inv_of_map_conj {α : Type*} [Group α]
    (G H : Subgroup α) (τ : α) (heq : G.map (MulAut.conj τ).toMonoidHom = H) :
    G = H.map (MulAut.conj τ⁻¹).toMonoidHom := by
  rw [← heq, Subgroup.map_map]
  ext x
  simp only [Subgroup.mem_map, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply, MulAut.conj_apply]
  constructor
  · intro hx; exact ⟨x, hx, by group⟩
  · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy

/-- Helper: if `g ∈ G` and every element of `G` satisfies `x * x = 1`, then any two distinct
non-identity elements `g₁, g₂ ∈ G` generate a 4-element subgroup `{1, g₁, g₂, g₁ * g₂} ≤ G`. -/
private lemma four_group_of_elem_sq_one {α : Type*} [Group α] [DecidableEq α]
    (G : Subgroup α) (hsq : ∀ g ∈ G, g * g = 1) (hgt2 : 2 < Nat.card G) :
    ∃ g₁ ∈ G, ∃ g₂ ∈ G, g₁ ≠ 1 ∧ g₂ ≠ 1 ∧ g₁ ≠ g₂ ∧ g₁ * g₂ = g₂ * g₁ ∧
      ∃ H : Subgroup α, H ≤ G ∧ Nat.card H = 4 ∧
        ∀ x, x ∈ H ↔ x = 1 ∨ x = g₁ ∨ x = g₂ ∨ x = g₁ * g₂ := by
  classical
  have hcomm : ∀ a ∈ G, ∀ b ∈ G, a * b = b * a := by
    intro a ha b hb
    have h1 : (a * b) * (a * b) = 1 := hsq _ (G.mul_mem ha hb)
    have h2 : a * a = 1 := hsq a ha
    have h3 : b * b = 1 := hsq b hb
    calc
      a * b = (a * b) * 1 := (mul_one _).symm
      _ = (a * b) * ((a * b) * (a * b)) := by rw [h1]
      _ = ((a * b) * (a * b)) * (a * b) := (mul_assoc _ _ _).symm
      _ = 1 * (a * b) := by rw [h1]
      _ = (b * b) * (a * b) * (a * a) := by rw [h2, h3, one_mul, mul_one]
      _ = b * ((b * a) * (b * a)) * a := by group
      _ = b * 1 * a := by rw [hsq _ (G.mul_mem hb ha)]
      _ = b * a := by simp
  have hne_bot : G ≠ ⊥ := by
    intro hb; rw [hb, Subgroup.card_bot] at hgt2; omega
  obtain ⟨g₁, hg₁G, hg₁ne⟩ : ∃ g ∈ G, g ≠ 1 := by
    by_contra hall; push Not at hall
    exact hne_bot ((Subgroup.eq_bot_iff_forall G).mpr hall)
  have hcard1 : Nat.card (Subgroup.zpowers g₁) = 2 := by
    rw [Nat.card_zpowers]
    have hd : orderOf g₁ ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [sq] using hsq g₁ hg₁G)
    have hp : 0 < orderOf g₁ := Nat.pos_of_dvd_of_pos hd (by decide)
    have hn : orderOf g₁ ≠ 1 := fun h1 => hg₁ne (orderOf_eq_one_iff.mp h1)
    have hl : orderOf g₁ ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have hlt1 : Subgroup.zpowers g₁ < G := lt_of_le_of_ne (Subgroup.zpowers_le.mpr hg₁G)
    (fun heq => by rw [heq] at hcard1; omega)
  obtain ⟨g₂, hg₂G, hg₂not⟩ : ∃ g₂ ∈ G, g₂ ∉ Subgroup.zpowers g₁ := by
    by_contra hall; push Not at hall
    exact hlt1.ne (le_antisymm hlt1.le hall)
  have hg₂ne : g₂ ≠ 1 := fun h => hg₂not (h ▸ Subgroup.one_mem _)
  have hne12 : g₁ ≠ g₂ := fun h => hg₂not (h ▸ Subgroup.mem_zpowers g₁)
  have hc12 : g₁ * g₂ = g₂ * g₁ := hcomm g₁ hg₁G g₂ hg₂G
  have hs1 : g₁ * g₁ = 1 := hsq g₁ hg₁G
  have hs2 : g₂ * g₂ = 1 := hsq g₂ hg₂G
  have hs12 : (g₁ * g₂) * (g₁ * g₂) = 1 := hsq _ (G.mul_mem hg₁G hg₂G)
  let H : Subgroup α :=
    { carrier := {x | x = 1 ∨ x = g₁ ∨ x = g₂ ∨ x = g₁ * g₂}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        change a * b = 1 ∨ a * b = g₁ ∨ a * b = g₂ ∨ a * b = g₁ * g₂
        rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> rw [ha, hb]
        · exact Or.inl (mul_one 1)
        · exact Or.inr (Or.inl (one_mul g₁))
        · exact Or.inr (Or.inr (Or.inl (one_mul g₂)))
        · exact Or.inr (Or.inr (Or.inr (one_mul _)))
        · exact Or.inr (Or.inl (mul_one g₁))
        · exact Or.inl hs1
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, hs1, one_mul])))
        · exact Or.inr (Or.inr (Or.inl (mul_one g₂)))
        · exact Or.inr (Or.inr (Or.inr hc12.symm))
        · exact Or.inl hs2
        · exact Or.inr (Or.inl (by rw [← mul_assoc, ← hc12, mul_assoc, hs2, mul_one]))
        · exact Or.inr (Or.inr (Or.inr (mul_one _)))
        · exact Or.inr (Or.inr (Or.inl (by rw [mul_assoc, hc12.symm, ← mul_assoc, hs1, one_mul])))
        · exact Or.inr (Or.inl (by rw [mul_assoc, hs2, mul_one]))
        · exact Or.inl hs12
      inv_mem' := by
        intro a ha
        have hinv : a⁻¹ = a := by
          have ha2 : a * a = 1 := by
            rcases ha with ha | ha | ha | ha <;> rw [ha]
            · exact mul_one 1
            · exact hs1
            · exact hs2
            · exact hs12
          calc
            a⁻¹ = a⁻¹ * (a * a) := by rw [ha2, mul_one]
            _ = a := by group
        rw [hinv]; exact ha }
  have hHG : H ≤ G := by
    intro x hx
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    · exact G.one_mem
    · exact hg₁G
    · exact hg₂G
    · exact G.mul_mem hg₁G hg₂G
  have h12_ne1 : g₁ * g₂ ≠ 1 := fun h => hne12 (by
    calc g₁ = g₁ * (g₂ * g₂) := by rw [hs2, mul_one]
      _ = (g₁ * g₂) * g₂ := (mul_assoc _ _ _).symm
      _ = g₂ := by rw [h, one_mul])
  have h12_neg1 : g₁ * g₂ ≠ g₁ := fun h => hg₂ne (mul_left_cancel (a := g₁) (by simpa using h))
  have h12_neg2 : g₁ * g₂ ≠ g₂ := fun h => hg₁ne (mul_right_cancel (b := g₂) (by simpa using h))
  let S : Finset α := {1, g₁, g₂, g₁ * g₂}
  have hScard : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12_neg2.symm]
    · simp [hne12, h12_neg1.symm]
    · simp [hg₁ne.symm, hg₂ne.symm, h12_ne1.symm]
  have hHcard : Nat.card H = 4 := by
    have heqv : H ≃ S :=
      { toFun := fun x => ⟨x.1, by
          rcases x.2 with h | h | h | h <;> simp [S, h]⟩
        invFun := fun y => ⟨y.1, by
          have hy := y.2; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy; exact hy⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe, hScard]
  exact ⟨g₁, hg₁G, g₂, hg₂G, hg₁ne, hg₂ne, hne12, hc12, H, hHG, hHcard, fun _ => Iff.rfl⟩

/-- Complete classification of subgroups of `Equiv.Perm (Fin 4)` into the 11 conjugacy classes. -/
private lemma subgroup_perm4_cases (G : Subgroup (Equiv.Perm (Fin 4))) :
    G = ⊥ ∨
    (∃ τ, G = (Subgroup.zpowers swap01).map (MulAut.conj τ).toMonoidHom) ∨
    (∃ τ, G = (Subgroup.zpowers dswap01).map (MulAut.conj τ).toMonoidHom) ∨
    (∃ τ, G = (Subgroup.zpowers cycle3_4).map (MulAut.conj τ).toMonoidHom) ∨
    (∃ τ, G = subV4'.map (MulAut.conj τ).toMonoidHom) ∨
    (∃ τ, G = (Subgroup.zpowers cycle4).map (MulAut.conj τ).toMonoidHom) ∨
    G = subV4 ∨
    (∃ τ, G = subS3.map (MulAut.conj τ).toMonoidHom) ∨
    (∃ τ, G = subD4.map (MulAut.conj τ).toMonoidHom) ∨
    G = subA4 ∨
    G = ⊤ := by
  classical
  have hcardS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have hdvd : Nat.card G ∣ 24 := hcardS4 ▸ Subgroup.card_subgroup_dvd_card G
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hle : Nat.card G ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  have hord_dvd : ∀ g ∈ G, orderOf g ∣ Nat.card G := fun g hg => by
    have h1 : orderOf g = orderOf (⟨g, hg⟩ : G) :=
      orderOf_injective G.subtype Subtype.coe_injective ⟨g, hg⟩
    rw [h1]
    exact orderOf_dvd_natCard (⟨g, hg⟩ : G)
  interval_cases h : Nat.card G
  · -- Order 1
    exact Or.inl (Subgroup.eq_bot_of_card_eq G h)
  · -- Order 2
    have hne_bot : G ≠ ⊥ := fun hb => by rw [hb, Subgroup.card_bot] at h; omega
    obtain ⟨g, hgG, hgne⟩ : ∃ g ∈ G, g ≠ 1 := by
      by_contra hall; push Not at hall
      exact hne_bot ((Subgroup.eq_bot_iff_forall G).mpr hall)
    have hord : orderOf g ∣ 2 := h ▸ hord_dvd g hgG
    have hpow2 : g * g = 1 := by
      have := orderOf_dvd_iff_pow_eq_one.mp hord; simpa [sq] using this
    have hcard_zg : Nat.card (Subgroup.zpowers g) = 2 := by
      rw [Nat.card_zpowers]
      have hp := Nat.pos_of_dvd_of_pos hord (by decide)
      have hn : orderOf g ≠ 1 := fun h1 => hgne (orderOf_eq_one_iff.mp h1)
      have hl := Nat.le_of_dvd (by decide) hord
      omega
    have hEqG : Subgroup.zpowers g = G :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgG) (by rw [h, hcard_zg])
    rcases perm4_order2_conj g hgne hpow2 with ⟨τ, hτ⟩ | ⟨τ, hτ⟩
    · exact Or.inr (Or.inl ⟨τ⁻¹, hEqG ▸ zpowers_eq_map_conj g swap01 τ hτ⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨τ⁻¹, hEqG ▸ zpowers_eq_map_conj g dswap01 τ hτ⟩))
  · -- Order 3
    have hne_bot : G ≠ ⊥ := fun hb => by rw [hb, Subgroup.card_bot] at h; omega
    obtain ⟨g, hgG, hgne⟩ : ∃ g ∈ G, g ≠ 1 := by
      by_contra hall; push Not at hall
      exact hne_bot ((Subgroup.eq_bot_iff_forall G).mpr hall)
    have hord : orderOf g ∣ 3 := h ▸ hord_dvd g hgG
    have hpow3 : g * g * g = 1 := by
      have := orderOf_dvd_iff_pow_eq_one.mp hord; simpa [pow_succ, pow_zero] using this
    have hcard_zg : Nat.card (Subgroup.zpowers g) = 3 := by
      rw [Nat.card_zpowers]
      have hp := Nat.pos_of_dvd_of_pos hord (by decide)
      have hn : orderOf g ≠ 1 := fun h1 => hgne (orderOf_eq_one_iff.mp h1)
      have hn2 : orderOf g ≠ 2 := fun h2 => absurd (h2 ▸ hord) (by decide)
      have hl := Nat.le_of_dvd (by decide) hord
      omega
    have hEqG : Subgroup.zpowers g = G :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgG) (by rw [h, hcard_zg])
    obtain ⟨τ, hτ⟩ := perm4_order3_conj g hgne hpow3
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨τ⁻¹, hEqG ▸ zpowers_eq_map_conj g cycle3_4 τ hτ⟩)))
  · -- Order 4
    by_cases hex : ∃ g ∈ G, g * g ≠ 1
    · obtain ⟨g, hgG, hg2⟩ := hex
      have hord : orderOf g ∣ 4 := hord_dvd g hgG
      have hpow4 : g ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
      have hcard_zg : Nat.card (Subgroup.zpowers g) = 4 := by
        rw [Nat.card_zpowers]
        have hp := Nat.pos_of_dvd_of_pos hord (by decide)
        have hn1 : orderOf g ≠ 1 := fun h1 => hg2 (by rw [orderOf_eq_one_iff.mp h1, mul_one])
        have hn2 : orderOf g ≠ 2 := fun h2 => hg2 (by
          have : g ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one g
          simpa [sq] using this)
        have hn3 : orderOf g ≠ 3 := fun h3 => absurd (h3 ▸ hord) (by decide)
        have hl := Nat.le_of_dvd (by decide) hord
        omega
      have hEqG : Subgroup.zpowers g = G :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgG) (by rw [h, hcard_zg])
      obtain ⟨τ, hτ⟩ := perm4_order4_conj g hg2 hpow4
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨τ⁻¹, hEqG ▸ zpowers_eq_map_conj g cycle4 τ hτ⟩)))))
    · push Not at hex
      obtain ⟨g₁, hg₁G, g₂, hg₂G, hg₁ne, hg₂ne, hne12, hc12, H, hHG, hHcard, hHmem⟩ :=
        four_group_of_elem_sq_one G hex (by omega)
      have hHG_eq : H = G := Subgroup.eq_of_le_of_card_ge hHG (by rw [h, hHcard])
      rcases perm4_klein_conj g₁ g₂ hg₁ne hg₂ne hne12 (hex g₁ hg₁G) (hex g₂ hg₂G) hc12 with
        ⟨h1V4, h2V4⟩ | ⟨τ, h1V4', h2V4'⟩
      · have hleV4 : G ≤ subV4 := by
          intro x hx
          rw [← hHG_eq, hHmem] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact subV4.one_mem
          · exact h1V4
          · exact h2V4
          · exact subV4.mul_mem h1V4 h2V4
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (Subgroup.eq_of_le_of_card_ge hleV4 (by rw [h, card_subV4]))))))))
      · let G' := G.map (MulAut.conj τ).toMonoidHom
        have hcardG' : Nat.card G' = 4 := by
          have heqv := Subgroup.equivMapOfInjective G (MulAut.conj τ).toMonoidHom (MulAut.conj τ).injective
          rw [← Nat.card_congr heqv.toEquiv, h]
        have hleV4' : G' ≤ subV4' := by
          rintro _ ⟨x, hx, rfl⟩
          change x ∈ G at hx
          rw [← hHG_eq, hHmem] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · simp [subV4']
          · exact h1V4'
          · exact h2V4'
          · have : (MulAut.conj τ) (g₁ * g₂) = (MulAut.conj τ) g₁ * (MulAut.conj τ) g₂ := map_mul _ _ _
            simpa [this] using subV4'.mul_mem h1V4' h2V4'
        have heqG' : G' = subV4' :=
          Subgroup.eq_of_le_of_card_ge hleV4' (by rw [hcardG', card_subV4'])
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨τ⁻¹, eq_map_conj_inv_of_map_conj G subV4' τ heqG'⟩))))
  · exact absurd hdvd (by decide)
  · -- Order 6
    have hex : ∃ g ∈ G, g * g ≠ 1 := by
      by_contra hno
      push Not at hno
      obtain ⟨_, _, _, _, _, _, _, _, H, hHG, hHcard, _⟩ :=
        four_group_of_elem_sq_one G hno (by omega)
      have hdvd4 : Nat.card H ∣ Nat.card G := by
        have heqv : H.subgroupOf G ≃ H :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hHG x.2⟩, x.2⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        rw [← Nat.card_congr heqv]
        exact Subgroup.card_subgroup_dvd_card (H.subgroupOf G)
      rw [hHcard, h] at hdvd4
      exact absurd hdvd4 (by decide)
    obtain ⟨g, hgG, hg2⟩ := hex
    have hpow6 : g ^ 6 = 1 := orderOf_dvd_iff_pow_eq_one.mp (h ▸ hord_dvd g hgG)
    have hpow3 : g * g * g = 1 := perm4_order6_is_order3 g hg2 hpow6
    have hgne : g ≠ 1 := fun h1 => hg2 (by rw [h1, mul_one])
    obtain ⟨τ, hτ⟩ := perm4_order3_conj g hgne hpow3
    let G' := G.map (MulAut.conj τ).toMonoidHom
    have hcardG' : Nat.card G' = 6 := by
      have heqv := Subgroup.equivMapOfInjective G (MulAut.conj τ).toMonoidHom (MulAut.conj τ).injective
      rw [← Nat.card_congr heqv.toEquiv, h]
    have hc3G' : cycle3_4 ∈ G' := ⟨g, hgG, hτ⟩
    have hleS3 : G' ≤ subS3 := by
      intro x hxG'
      change x 3 = 3
      by_contra hxne
      let W : Finset (Equiv.Perm (Fin 4)) :=
        {1, cycle3_4, cycle3_4 * cycle3_4, x, cycle3_4 * x, cycle3_4 * cycle3_4 * x,
          x * cycle3_4, x * cycle3_4 * cycle3_4}
      have hWgt : 6 < W.card := perm4_cycle3_words_gt6 x hxne
      have hWsub : W ⊆ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ ∈ G') := by
        intro w hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact G'.one_mem
        · exact hc3G'
        · exact G'.mul_mem hc3G' hc3G'
        · exact hxG'
        · exact G'.mul_mem hc3G' hxG'
        · exact G'.mul_mem (G'.mul_mem hc3G' hc3G') hxG'
        · exact G'.mul_mem hxG' hc3G'
        · exact G'.mul_mem (G'.mul_mem hxG' hc3G') hc3G'
      have hcard_filt : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ ∈ G')).card = 6 := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hcardG'
      have hle6 : W.card ≤ 6 := hcard_filt ▸ Finset.card_le_card hWsub
      omega
    have heqG' : G' = subS3 := Subgroup.eq_of_le_of_card_ge hleS3 (by rw [hcardG', card_subS3])
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨τ⁻¹, eq_map_conj_inv_of_map_conj G subS3 τ heqG'⟩)))))))
  · exact absurd hdvd (by decide)
  · -- Order 8
    have hpow4 : ∀ g ∈ G, g ^ 4 = 1 := fun g hg =>
      perm4_pow8_is_pow4 g (orderOf_dvd_iff_pow_eq_one.mp (h ▸ hord_dvd g hg))
    let Ksub := G ⊓ subA4
    have hK_le_V4 : Ksub ≤ subV4 := fun g ⟨hgG, hgA⟩ =>
      perm4_pow4_sign_mem_subV4 g (hpow4 g hgG) hgA
    have hK_card_le : Nat.card Ksub ≤ 4 := by
      have heqv : Ksub.subgroupOf subV4 ≃ Ksub :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hK_le_V4 x.2⟩, x.2⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      rw [← Nat.card_congr heqv]
      have hd := Subgroup.card_subgroup_dvd_card (Ksub.subgroupOf subV4)
      rw [card_subV4] at hd
      exact Nat.le_of_dvd (by decide) hd
    have hnot_subA4 : ¬ G ≤ subA4 := by
      intro hleA
      have hKe : Ksub = G := inf_eq_left.mpr hleA
      rw [hKe, h] at hK_card_le; omega
    obtain ⟨a, haG, haNotA⟩ : ∃ a ∈ G, a ∉ subA4 := by
      by_contra hall; push Not at hall; exact hnot_subA4 hall
    have ha_sign : Equiv.Perm.sign a = -1 := by
      have h1 : Equiv.Perm.sign a ≠ 1 := haNotA
      rcases Int.units_eq_one_or (Equiv.Perm.sign a) with hpos | hneg
      · exact absurd hpos h1
      · exact hneg
    have hK_card_ge : 4 ≤ Nat.card Ksub := by
      let Gfin : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter (fun σ => σ ∈ G)
      let Kfin : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter (fun σ => σ ∈ Ksub)
      have hGcard : Gfin.card = 8 := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact h
      have hKcard : Kfin.card = Nat.card Ksub := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      have hcov : Gfin ⊆ Kfin ∪ Kfin.image (fun y => a⁻¹ * y) := by
        intro x hx
        have hxG : x ∈ G := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_union]
        rcases Int.units_eq_one_or (Equiv.Perm.sign x) with hpos | hneg
        · left
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hxG, hpos⟩⟩
        · right
          rw [Finset.mem_image]
          refine ⟨a * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨G.mul_mem haG hxG, ?_⟩⟩, by group⟩
          change Equiv.Perm.sign (a * x) = 1
          rw [map_mul, ha_sign, hneg]; decide
      have hle_sum : Gfin.card ≤ Kfin.card + (Kfin.image (fun y => a⁻¹ * y)).card :=
        le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
      have himg : (Kfin.image (fun y => a⁻¹ * y)).card ≤ Kfin.card := Finset.card_image_le
      omega
    have hK_eq_V4 : Ksub = subV4 :=
      Subgroup.eq_of_le_of_card_ge hK_le_V4 (by rw [card_subV4]; exact hK_card_ge)
    have hV4_le_G : subV4 ≤ G := hK_eq_V4 ▸ inf_le_left
    have hV4_lt_G : subV4 < G := lt_of_le_of_ne hV4_le_G (fun heq => by
      rw [← heq, card_subV4] at h; omega)
    obtain ⟨h0, hh0G, hh0NotV4⟩ : ∃ h0 ∈ G, h0 ∉ subV4 := by
      by_contra hall; push Not at hall; exact hV4_lt_G.ne (le_antisymm hV4_le_G hall)
    obtain ⟨τ, hτD4⟩ := perm4_odd_conj_subD4 h0 (hpow4 h0 hh0G) hh0NotV4
    let G' := G.map (MulAut.conj τ).toMonoidHom
    have hcardG' : Nat.card G' = 8 := by
      have heqv := Subgroup.equivMapOfInjective G (MulAut.conj τ).toMonoidHom (MulAut.conj τ).injective
      rw [← Nat.card_congr heqv.toEquiv, h]
    have hV4_le_G' : subV4 ≤ G' := by
      intro v hv
      refine ⟨τ⁻¹ * v * τ, hV4_le_G ?_, by change τ * (τ⁻¹ * v * τ) * τ⁻¹ = v; group⟩
      change τ⁻¹ * v * τ = 1 ∨ τ⁻¹ * v * τ = dswap01 ∨ τ⁻¹ * v * τ = dswap02 ∨ τ⁻¹ * v * τ = dswap03
      have h1 := perm4_subV4_normal τ⁻¹ v hv
      simpa [inv_inv] using h1
    let h' : Equiv.Perm (Fin 4) := τ * h0 * τ⁻¹
    have hh'G' : h' ∈ G' := ⟨h0, hh0G, rfl⟩
    have hh'NotV4 : h' ∉ subV4 := by
      intro hm
      have h1 := perm4_subV4_normal τ⁻¹ h' hm
      have h2 : τ⁻¹ * h' * (τ⁻¹)⁻¹ = h0 := by dsimp only [h']; group
      rw [h2] at h1
      exact hh0NotV4 h1
    have hh'D4 : h' ∈ subD4 := hτD4
    let M : Subgroup (Equiv.Perm (Fin 4)) := subV4 ⊔ Subgroup.zpowers h'
    have hM_le_G' : M ≤ G' := sup_le hV4_le_G' (Subgroup.zpowers_le.mpr hh'G')
    have hV4_le_D4 : subV4 ≤ subD4 := fun σ hσ => by
      change σ * dswap01 = dswap01 * σ
      rcases hσ with rfl | rfl | rfl | rfl <;> decide
    have hM_le_D4 : M ≤ subD4 := sup_le hV4_le_D4 (Subgroup.zpowers_le.mpr hh'D4)
    have hM_gt_4 : 4 < Nat.card M := by
      have hV4_le_M : subV4 ≤ M := le_sup_left
      have hh'_le_M : Subgroup.zpowers h' ≤ M := le_sup_right
      have hV4_lt_M : subV4 < M := lt_of_le_of_ne hV4_le_M (fun heq =>
        hh'NotV4 (heq ▸ hh'_le_M (Subgroup.mem_zpowers h')))
      have hcard_le : Nat.card subV4 ≤ Nat.card M := by
        have heqv : subV4.subgroupOf M ≃ subV4 :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hV4_le_M x.2⟩, x.2⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        rw [← Nat.card_congr heqv]
        exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card (subV4.subgroupOf M))
      by_contra hle4
      have heq4 : Nat.card subV4 = Nat.card M := by rw [card_subV4] at hcard_le ⊢; omega
      exact hV4_lt_M.ne (Subgroup.eq_of_le_of_card_ge hV4_le_M (le_of_eq heq4.symm))
    have hM_dvd8 : Nat.card M ∣ 8 := by
      have heqv : M.subgroupOf G' ≃ M :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hM_le_G' x.2⟩, x.2⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      rw [← Nat.card_congr heqv, ← hcardG']
      exact Subgroup.card_subgroup_dvd_card (M.subgroupOf G')
    have hM_card : Nat.card M = 8 := by
      have hle8 := Nat.le_of_dvd (by decide) hM_dvd8
      interval_cases hmc : Nat.card M
      · exact absurd hM_dvd8 (by decide)
      · exact absurd hM_dvd8 (by decide)
      · exact absurd hM_dvd8 (by decide)
      · rfl
    have hM_eq_G' : M = G' := Subgroup.eq_of_le_of_card_ge hM_le_G' (by rw [hcardG', hM_card])
    have hM_eq_D4 : M = subD4 := Subgroup.eq_of_le_of_card_ge hM_le_D4 (by rw [card_subD4, hM_card])
    have heqG' : G' = subD4 := hM_eq_G'.symm.trans hM_eq_D4
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨τ⁻¹, eq_map_conj_inv_of_map_conj G subD4 τ heqG'⟩))))))))
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · -- Order 12
    have hsq_mem : ∀ x : Equiv.Perm (Fin 4), x * x ∈ G := by
      intro x
      by_cases hxG : x ∈ G
      · exact G.mul_mem hxG hxG
      · let Gfin : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter (fun σ => σ ∈ G)
        have hGcard : Gfin.card = 12 := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact h
        let xG : Finset (Equiv.Perm (Fin 4)) := Gfin.image (fun g => x * g)
        have hxGcard : xG.card = 12 := by
          rw [Finset.card_image_of_injective Gfin (mul_right_injective x), hGcard]
        have hdisj : Disjoint Gfin xG := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          have hyG : y ∈ G := (Finset.mem_filter.mp hy1).2
          rcases Finset.mem_image.mp hy2 with ⟨g, hg, rfl⟩
          have hgG : g ∈ G := (Finset.mem_filter.mp hg).2
          have hx_eq : x = (x * g) * g⁻¹ := by group
          exact hxG (hx_eq ▸ G.mul_mem hyG (G.inv_mem hgG))
        have hunion : Gfin ∪ xG = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_union_of_disjoint hdisj, hGcard, hxGcard, Fintype.card_perm, Fintype.card_fin]
          rfl
        have hmem_u : x * x ∈ Gfin ∪ xG := by rw [hunion]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hmem_u with h1 | h2
        · exact (Finset.mem_filter.mp h1).2
        · rcases Finset.mem_image.mp h2 with ⟨g, hg, hxeq⟩
          have hgG : g ∈ G := (Finset.mem_filter.mp hg).2
          have hxg : g = x := mul_left_cancel hxeq
          exact absurd (hxg ▸ hgG) hxG
    have hA4_le_G : subA4 ≤ G := by
      intro g hgA4
      obtain ⟨a, rfl⟩ := perm4_subA4_is_sq g hgA4
      exact hsq_mem a
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Subgroup.eq_of_le_of_card_ge hA4_le_G (by rw [h, card_subA4])).symm)))))))))
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · -- Order 24
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Subgroup.eq_top_of_card_eq G (by rw [h, hcardS4])))))))))))

end Helpers

/--
The Noether problem has a positive solution for groups permuting four indeterminates.
-/
theorem noether_problem.variants.four {K L ι : Type}
    [Field K] [Field L] [Fintype ι] [Algebra K L]
    [IsRationalExtension K L ι] (hι : Fintype.card ι = 4) :
    HasNoetherProperty K L ι := by
  refine hasNoetherProperty_of_perm hι fun G => ?_
  rcases subgroup_perm4_cases G with
    rfl | ⟨τ, rfl⟩ | ⟨τ, rfl⟩ | ⟨τ, rfl⟩ | ⟨τ, rfl⟩ | ⟨τ, rfl⟩ | rfl |
      ⟨τ, rfl⟩ | ⟨τ, rfl⟩ | rfl | rfl
  · exact rational_bot K 4
  · obtain ⟨eqv1⟩ := fixedField_congr_conj (K := K) (Subgroup.zpowers swap01) _ τ rfl
    obtain ⟨eqv2⟩ := rational_swap01_four K
    exact ⟨eqv1.symm.trans eqv2⟩
  · obtain ⟨eqv1⟩ := fixedField_congr_conj (K := K) (Subgroup.zpowers dswap01) _ τ rfl
    obtain ⟨eqv2⟩ := rational_dswap01_four K
    exact ⟨eqv1.symm.trans eqv2⟩
  · obtain ⟨eqv1⟩ := fixedField_congr_conj (K := K) (Subgroup.zpowers cycle3_4) _ τ rfl
    obtain ⟨eqv2⟩ := rational_cycle3_four K
    exact ⟨eqv1.symm.trans eqv2⟩
  · obtain ⟨eqv1⟩ := fixedField_congr_conj (K := K) subV4' _ τ rfl
    obtain ⟨eqv2⟩ := rational_subV4'_four K
    exact ⟨eqv1.symm.trans eqv2⟩
  · obtain ⟨eqv1⟩ := fixedField_congr_conj (K := K) (Subgroup.zpowers cycle4) _ τ rfl
    obtain ⟨eqv2⟩ := rational_cycle4_four K
    exact ⟨eqv1.symm.trans eqv2⟩
  · exact rational_subV4_four K
  · obtain ⟨eqv1⟩ := fixedField_congr_conj (K := K) subS3 _ τ rfl
    obtain ⟨eqv2⟩ := rational_subS3_four K
    exact ⟨eqv1.symm.trans eqv2⟩
  · obtain ⟨eqv1⟩ := fixedField_congr_conj (K := K) subD4 _ τ rfl
    obtain ⟨eqv2⟩ := rational_subD4_four K
    exact ⟨eqv1.symm.trans eqv2⟩
  · exact rational_subA4_four K
  · exact rational_top_four K

end NoetherProblem
