module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace NoetherProblem

class IsRationalExtension (K L ι : Type*)
    [Field K] [Field L] [Algebra K L] where
  pure_transcendental :
    Nonempty (L ≃ₐ[K] ((FractionRing (MvPolynomial ι K))))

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

/-- Artin's theorem for finite subgroups of field automorphisms (without assuming `FiniteDimensional K F`). -/
private lemma finrank_fixedField_eq_card_of_finite {K F : Type*} [Field K] [Field F]
    [Algebra K F] (H : Subgroup (F ≃ₐ[K] F)) [Finite H] :
    Module.finrank (IntermediateField.fixedField H) F = Nat.card H := by
  have := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card H F

/-- If `E ≤ M` as intermediate fields, `FiniteDimensional E F`, and
`Module.finrank E F ≤ Module.finrank M F` with `0 < Module.finrank M F`, then `E = M`. -/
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

/-- Master Criterion: if `u : Fin n → RatField K n` is fixed by `G` and `RatField K n` is
finite-dimensional over `K(u)` of degree `≤ |G|`, then `fixedField (G.map permAction) ≃ₐ[K] RatField K n`. -/
private lemma rational_of_generators {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → RatField K n)
    (hfix : ∀ i : Fin n, ∀ σ ∈ G, permAction K n σ (u i) = u i)
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range u)) (RatField K n))
    (hdeg : Module.finrank (IntermediateField.adjoin K (Set.range u)) (RatField K n) ≤ Nat.card G) :
    Nonempty (IntermediateField.fixedField (G.map (permAction K n)) ≃ₐ[K] RatField K n) := by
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
  exact ⟨(IntermediateField.equivOfEq hEq.symm).trans hind.aevalEquivField.symm⟩

/-- An intermediate field `L` over `E` in `RatField K n` containing `K` and all coordinate variables is `⊤`. -/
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

/-- Explicit values of any permutation of `Fin 2`. -/
private lemma perm2_pair (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  revert σ; decide

/-- Explicit values of any permutation of `Fin 3`. -/
private lemma perm3_triple (σ : Equiv.Perm (Fin 3)) :
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨
    (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
    (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
    (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
    (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨
    (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
  revert σ; decide

/-- Trivial subgroup `⊥` has rational fixed field `RatField K n`. -/
private lemma rational_bot (K : Type) [Field K] (n : ℕ) :
    Nonempty (IntermediateField.fixedField
      ((⊥ : Subgroup (Equiv.Perm (Fin n))).map (permAction K n)) ≃ₐ[K] RatField K n) := by
  rw [Subgroup.map_bot, IntermediateField.fixedField_bot]
  exact ⟨IntermediateField.topEquiv⟩

/-- Full symmetric group `S_2`. -/
private lemma rational_top_two (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      ((⊤ : Subgroup (Equiv.Perm (Fin 2))).map (permAction K 2)) ≃ₐ[K] RatField K 2) := by
  let x : RatField K 2 := var 0
  let y : RatField K 2 := var 1
  let u : Fin 2 → RatField K 2 := ![x + y, x * y]
  let E := IntermediateField.adjoin K (Set.range u)
  have hu0 : x + y ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have hu1 : x * y ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have hfix : ∀ i : Fin 2, ∀ σ ∈ (⊤ : Subgroup (Equiv.Perm (Fin 2))),
      permAction K 2 σ (u i) = u i := by
    intro i σ _
    rcases perm2_pair σ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · match i with
      | 0 => change permAction K 2 σ (x + y) = x + y; simp [x, y, h0, h1]
      | 1 => change permAction K 2 σ (x * y) = x * y; simp [x, y, h0, h1]
    · match i with
      | 0 => change permAction K 2 σ (x + y) = x + y; simp [x, y, h0, h1]; ring
      | 1 => change permAction K 2 σ (x * y) = x * y; simp [x, y, h0, h1]; ring
  let b : E := -⟨x + y, hu0⟩
  let c : E := ⟨x * y, hu1⟩
  let p : Polynomial E := X ^ 2 + C b * X + C c
  have ⟨hmon, hdeg⟩ := monic_quad b c
  have hroot : Polynomial.aeval x p = 0 := by
    simp [p, b, c, map_add, map_mul, map_pow]
    ring
  have htop : E⟮x⟯ = ⊤ := by
    apply eq_top_of_var_mem _ (fun c => (E⟮x⟯).algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩)
    intro i
    match i with
    | 0 => exact IntermediateField.mem_adjoin_simple_self E x
    | 1 =>
      have hy : y = algebraMap E (RatField K 2) ⟨x + y, hu0⟩ - x := by
        change y = (x + y) - x; ring
      rw [show var (1 : Fin 2) = y from rfl, hy]
      exact (E⟮x⟯).sub_mem ((E⟮x⟯).algebraMap_mem _) (IntermediateField.mem_adjoin_simple_self E x)
  obtain ⟨hfd, hfin⟩ := finite_and_finrank_le_of_adjoin_eq_top x p hmon hroot htop
  have hcard : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 2))) = 2 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  exact rational_of_generators ⊤ u hfix hfd (by rw [hcard]; exact le_trans hfin hdeg)

/-- Subgroup generated by `swap 0 1` in `S_3`. -/
private lemma rational_swap01_three (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      ((Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).map (permAction K 3)) ≃ₐ[K]
        RatField K 3) := by
  let x : RatField K 3 := var 0
  let y : RatField K 3 := var 1
  let z : RatField K 3 := var 2
  let u : Fin 3 → RatField K 3 := ![x + y, x * y, z]
  let E := IntermediateField.adjoin K (Set.range u)
  have hu0 : x + y ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have hu1 : x * y ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have hu2 : z ∈ E := IntermediateField.subset_adjoin K _ ⟨2, rfl⟩
  have hfix : ∀ i : Fin 3, ∀ σ ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1),
      permAction K 3 σ (u i) = u i := by
    intro i
    apply permAction_zpowers_fix
    match i with
    | 0 =>
      change permAction K 3 (Equiv.swap (0 : Fin 3) 1) (x + y) = x + y
      simp [x, y]; ring
    | 1 =>
      change permAction K 3 (Equiv.swap (0 : Fin 3) 1) (x * y) = x * y
      simp [x, y]; ring
    | 2 =>
      change permAction K 3 (Equiv.swap (0 : Fin 3) 1) z = z
      have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      simp [z, h2]
  let b : E := -⟨x + y, hu0⟩
  let c : E := ⟨x * y, hu1⟩
  let p : Polynomial E := X ^ 2 + C b * X + C c
  have ⟨hmon, hdeg⟩ := monic_quad b c
  have hroot : Polynomial.aeval x p = 0 := by
    simp [p, b, c, map_add, map_mul, map_pow]
    ring
  have htop : E⟮x⟯ = ⊤ := by
    apply eq_top_of_var_mem _ (fun c => (E⟮x⟯).algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩)
    intro i
    match i with
    | 0 => exact IntermediateField.mem_adjoin_simple_self E x
    | 1 =>
      have hy : y = algebraMap E (RatField K 3) ⟨x + y, hu0⟩ - x := by
        change y = (x + y) - x; ring
      rw [show var (1 : Fin 3) = y from rfl, hy]
      exact (E⟮x⟯).sub_mem ((E⟮x⟯).algebraMap_mem _) (IntermediateField.mem_adjoin_simple_self E x)
    | 2 => exact (E⟮x⟯).algebraMap_mem ⟨z, hu2⟩
  obtain ⟨hfd, hfin⟩ := finite_and_finrank_le_of_adjoin_eq_top x p hmon hroot htop
  have hcard : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
    rw [Nat.card_zpowers]
    have hpow : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 := by decide
    have hne1 : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
    have hdvd : orderOf (Equiv.swap (0 : Fin 3) 1) ∣ 2 := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf (Equiv.swap (0 : Fin 3) 1) := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hne_one : orderOf (Equiv.swap (0 : Fin 3) 1) ≠ 1 := fun h1 => hne1 (orderOf_eq_one_iff.mp h1)
    have hle2 : orderOf (Equiv.swap (0 : Fin 3) 1) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  exact rational_of_generators _ u hfix hfd (by rw [hcard]; exact le_trans hfin hdeg)

/-- Full symmetric group `S_3`. -/
private lemma rational_top_three (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      ((⊤ : Subgroup (Equiv.Perm (Fin 3))).map (permAction K 3)) ≃ₐ[K] RatField K 3) := by
  let x : RatField K 3 := var 0
  let y : RatField K 3 := var 1
  let z : RatField K 3 := var 2
  let e1 : RatField K 3 := x + y + z
  let e2 : RatField K 3 := x * y + y * z + z * x
  let e3 : RatField K 3 := x * y * z
  let u : Fin 3 → RatField K 3 := ![e1, e2, e3]
  let E := IntermediateField.adjoin K (Set.range u)
  have he1 : e1 ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have he2 : e2 ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have he3 : e3 ∈ E := IntermediateField.subset_adjoin K _ ⟨2, rfl⟩
  have hfix : ∀ i : Fin 3, ∀ σ ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))),
      permAction K 3 σ (u i) = u i := by
    intro i σ _
    rcases perm3_triple σ with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    · match i with
      | 0 =>
        change permAction K 3 σ e1 = e1
        simp only [e1, x, y, z, map_add, permAction_var, h0, h1, h2]; try ring
      | 1 =>
        change permAction K 3 σ e2 = e2
        simp only [e2, x, y, z, map_add, map_mul, permAction_var, h0, h1, h2]; try ring
      | 2 =>
        change permAction K 3 σ e3 = e3
        simp only [e3, x, y, z, map_mul, permAction_var, h0, h1, h2]; try ring
  -- Step 1: E₁ = E(x), degree ≤ 3
  let a₁ : E := -⟨e1, he1⟩
  let b₁ : E := ⟨e2, he2⟩
  let c₁ : E := -⟨e3, he3⟩
  let p₁ : Polynomial E := X ^ 3 + C a₁ * X ^ 2 + C b₁ * X + C c₁
  have ⟨hmon₁, hdeg₁⟩ := monic_cubic a₁ b₁ c₁
  have hroot₁ : Polynomial.aeval x p₁ = 0 := by
    simp [p₁, a₁, b₁, c₁, e1, e2, e3, map_add, map_mul, map_pow]
    ring
  obtain ⟨hfd₁, hfin₁⟩ := finite_and_finrank_adjoin_simple_le x p₁ hmon₁ hroot₁
  let E₁ := E⟮x⟯
  -- Step 2: E₁(y) = ⊤, degree ≤ 2 over E₁
  have hxE₁ : x ∈ E₁ := IntermediateField.mem_adjoin_simple_self E x
  have he1E₁ : e1 ∈ E₁ := E₁.algebraMap_mem ⟨e1, he1⟩
  have he2E₁ : e2 ∈ E₁ := E₁.algebraMap_mem ⟨e2, he2⟩
  let s : E₁ := ⟨e1, he1E₁⟩ - ⟨x, hxE₁⟩
  let b₂ : E₁ := -s
  let c₂ : E₁ := ⟨e2, he2E₁⟩ - ⟨x, hxE₁⟩ * s
  let p₂ : Polynomial E₁ := X ^ 2 + C b₂ * X + C c₂
  have ⟨hmon₂, hdeg₂⟩ := monic_quad b₂ c₂
  have hroot₂ : Polynomial.aeval y p₂ = 0 := by
    simp [p₂, b₂, c₂, s, e1, e2, map_add, map_mul, map_pow]
    ring
  have htop₂ : E₁⟮y⟯ = ⊤ := by
    apply eq_top_of_var_mem _ (fun c =>
      (E₁⟮y⟯).algebraMap_mem ⟨algebraMap K _ c, E₁.algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩⟩)
    intro i
    match i with
    | 0 => exact (E₁⟮y⟯).algebraMap_mem ⟨x, hxE₁⟩
    | 1 => exact IntermediateField.mem_adjoin_simple_self E₁ y
    | 2 =>
      have hz : z = algebraMap E₁ (RatField K 3) s - y := by
        change z = (e1 - x) - y; simp [e1]; ring
      rw [show var (2 : Fin 3) = z from rfl, hz]
      exact (E₁⟮y⟯).sub_mem ((E₁⟮y⟯).algebraMap_mem s)
        (IntermediateField.mem_adjoin_simple_self E₁ y)
  obtain ⟨hfd₂, hfin₂⟩ := finite_and_finrank_le_of_adjoin_eq_top y p₂ hmon₂ hroot₂ htop₂
  have : FiniteDimensional E E₁ := hfd₁
  have : FiniteDimensional E₁ (RatField K 3) := hfd₂
  have hfd : FiniteDimensional E (RatField K 3) := Module.Finite.trans E₁ (RatField K 3)
  have hfin : Module.finrank E (RatField K 3) ≤ 6 := by
    rw [← Module.finrank_mul_finrank E E₁ (RatField K 3)]
    exact Nat.mul_le_mul (le_trans hfin₁ hdeg₁) (le_trans hfin₂ hdeg₂)
  have hcard : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  exact rational_of_generators ⊤ u hfix hfd (hcard ▸ hfin)

/-- Helper: a polynomial in `MvPolynomial (Fin 3) K` that evaluates to a nonzero value at some
point `v : Fin 3 → K` maps to a nonzero element of `RatField K 3`. -/
private lemma algebraMap_ne_zero_of_eval {K : Type} [Field K]
    (P : MvPolynomial (Fin 3) K) (v : Fin 3 → K) (hv : MvPolynomial.eval v P ≠ 0) :
    algebraMap (MvPolynomial (Fin 3) K) (RatField K 3) P ≠ 0 := by
  intro h
  have hP : P = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatField K 3) (by simpa using h)
  rw [hP, map_zero] at hv
  exact hv rfl

/-- The canonical 3-cycle `0 ↦ 1 ↦ 2 ↦ 0` in `Equiv.Perm (Fin 3)`. -/
private def cycle3 : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

/-- Alternating group `A_3 = ⟨cycle3⟩` in `S_3` (100% characteristic-free!). -/
private lemma rational_cycle3_three (K : Type) [Field K] :
    Nonempty (IntermediateField.fixedField
      ((Subgroup.zpowers cycle3).map (permAction K 3)) ≃ₐ[K] RatField K 3) := by
  let x : RatField K 3 := var 0
  let y : RatField K 3 := var 1
  let z : RatField K 3 := var 2
  have hxy : x - y ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 0) - algebraMap _ _ (MvPolynomial.X 1) ≠ 0
    rw [← map_sub]
    exact algebraMap_ne_zero_of_eval _ ![1, 0, 0] (by simp)
  have hyz : y - z ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 1) - algebraMap _ _ (MvPolynomial.X 2) ≠ 0
    rw [← map_sub]
    exact algebraMap_ne_zero_of_eval _ ![0, 1, 0] (by simp)
  have hzx : z - x ≠ 0 := by
    change algebraMap _ _ (MvPolynomial.X 2) - algebraMap _ _ (MvPolynomial.X 0) ≠ 0
    rw [← map_sub]
    exact algebraMap_ne_zero_of_eval _ ![0, 0, 1] (by simp)
  let t : RatField K 3 := (x - y) / (y - z)
  let t1 : RatField K 3 := (y - z) / (z - x)
  let t2 : RatField K 3 := (z - x) / (x - y)
  have ht_ne : t ≠ 0 := div_ne_zero hxy hyz
  have ht_add1_eq : t + 1 = -(z - x) / (y - z) := by
    dsimp only [t]; field_simp [hyz]; ring
  have ht_add1_ne : t + 1 ≠ 0 := by
    rw [ht_add1_eq]
    exact div_ne_zero (neg_ne_zero.mpr hzx) hyz
  have ht1_eq : t1 = -1 / (t + 1) := by
    rw [ht_add1_eq]
    dsimp only [t1]; field_simp [hyz, hzx]
  have ht2_eq : t2 = -(t + 1) / t := by
    rw [ht_add1_eq]
    dsimp only [t, t2]; field_simp [hxy, hyz]
  have hquad_ne : t ^ 2 + t + 1 ≠ 0 := by
    have hnum : (x - y) ^ 2 + (x - y) * (y - z) + (y - z) ^ 2 ≠ 0 := by
      let P : MvPolynomial (Fin 3) K :=
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 +
        (MvPolynomial.X 0 - MvPolynomial.X 1) * (MvPolynomial.X 1 - MvPolynomial.X 2) +
        (MvPolynomial.X 1 - MvPolynomial.X 2) ^ 2
      have hP : algebraMap (MvPolynomial (Fin 3) K) (RatField K 3) P ≠ 0 :=
        algebraMap_ne_zero_of_eval P ![1, 0, 0] (by simp [P])
      simpa [P, x, y, z, var] using hP
    have h : t ^ 2 + t + 1 = ((x - y) ^ 2 + (x - y) * (y - z) + (y - z) ^ 2) / (y - z) ^ 2 := by
      dsimp only [t]; field_simp [hyz]
    rw [h]
    exact div_ne_zero hnum (pow_ne_zero 2 hyz)
  let u0 : RatField K 3 := t + t1 + t2
  let u1 : RatField K 3 := x * t + y * t1 + z * t2
  let u2 : RatField K 3 :=
    (x - y) ^ 2 / (y - z) + (y - z) ^ 2 / (z - x) + (z - x) ^ 2 / (x - y)
  have hu0_ne : u0 ≠ 0 := by
    have hnum : (x - y) ^ 2 * (z - x) + (y - z) ^ 2 * (x - y) + (z - x) ^ 2 * (y - z) ≠ 0 := by
      let P : MvPolynomial (Fin 3) K :=
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 * (MvPolynomial.X 2 - MvPolynomial.X 0) +
        (MvPolynomial.X 1 - MvPolynomial.X 2) ^ 2 * (MvPolynomial.X 0 - MvPolynomial.X 1) +
        (MvPolynomial.X 2 - MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1 - MvPolynomial.X 2)
      have hP : algebraMap (MvPolynomial (Fin 3) K) (RatField K 3) P ≠ 0 :=
        algebraMap_ne_zero_of_eval P ![1, 0, 0] (by simp [P])
      simpa [P, x, y, z, var] using hP
    have h : u0 =
        ((x - y) ^ 2 * (z - x) + (y - z) ^ 2 * (x - y) + (z - x) ^ 2 * (y - z)) /
          ((y - z) * (z - x) * (x - y)) := by
      dsimp only [u0, t, t1, t2]; field_simp [hxy, hyz, hzx]
    rw [h]
    exact div_ne_zero hnum (mul_ne_zero (mul_ne_zero hyz hzx) hxy)
  let u : Fin 3 → RatField K 3 := ![u0, u1, u2]
  let E := IntermediateField.adjoin K (Set.range u)
  have hu0 : u0 ∈ E := IntermediateField.subset_adjoin K _ ⟨0, rfl⟩
  have hu1 : u1 ∈ E := IntermediateField.subset_adjoin K _ ⟨1, rfl⟩
  have hu2 : u2 ∈ E := IntermediateField.subset_adjoin K _ ⟨2, rfl⟩
  have hfix : ∀ i : Fin 3, ∀ σ ∈ Subgroup.zpowers cycle3,
      permAction K 3 σ (u i) = u i := by
    have hc0 : cycle3 0 = 1 := by decide
    have hc1 : cycle3 1 = 2 := by decide
    have hc2 : cycle3 2 = 0 := by decide
    have hφx : permAction K 3 cycle3 x = y := by simp [x, y, hc0]
    have hφy : permAction K 3 cycle3 y = z := by simp [y, z, hc1]
    have hφz : permAction K 3 cycle3 z = x := by simp [z, x, hc2]
    intro i
    apply permAction_zpowers_fix
    match i with
    | 0 =>
      change permAction K 3 cycle3 u0 = u0
      simp only [u0, t, t1, t2, map_add, map_div₀, map_sub, hφx, hφy, hφz]
      ring
    | 1 =>
      change permAction K 3 cycle3 u1 = u1
      simp only [u1, t, t1, t2, map_add, map_mul, map_div₀, map_sub, hφx, hφy, hφz]
      ring
    | 2 =>
      change permAction K 3 cycle3 u2 = u2
      simp only [u2, map_add, map_div₀, map_pow, map_sub, hφx, hφy, hφz]
      ring
  -- Cubic equation for t over E: t^3 - u0 * t^2 - (u0 + 3) * t - 1 = 0
  let a : E := -⟨u0, hu0⟩
  let b : E := -(⟨u0, hu0⟩ + 3)
  let c : E := -1
  let p : Polynomial E := X ^ 3 + C a * X ^ 2 + C b * X + C c
  have ⟨hmon, hdeg⟩ := monic_cubic a b c
  have hroot : Polynomial.aeval t p = 0 := by
    have hval : t ^ 3 - u0 * t ^ 2 - (u0 + 3) * t - 1 = 0 := by
      have hu0_eq : u0 = t + (-1 / (t + 1)) + (-(t + 1) / t) := by
        dsimp only [u0]; rw [ht1_eq, ht2_eq]
      rw [hu0_eq]
      field_simp [ht_ne, ht_add1_ne]
      ring
    simp only [p, a, b, c, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat,
      Polynomial.aeval_X, Polynomial.aeval_C]
    change t ^ 3 + (-u0) * t ^ 2 + (-(u0 + 3)) * t + (-1) = 0
    linear_combination hval
  -- Show E⟮t⟯ = ⊤ by recovering y - z, y, x, z
  have htop : E⟮t⟯ = ⊤ := by
    have ht_mem : t ∈ E⟮t⟯ := IntermediateField.mem_adjoin_simple_self E t
    have hu0_mem : u0 ∈ E⟮t⟯ := (E⟮t⟯).algebraMap_mem ⟨u0, hu0⟩
    have hu1_mem : u1 ∈ E⟮t⟯ := (E⟮t⟯).algebraMap_mem ⟨u1, hu1⟩
    have hu2_mem : u2 ∈ E⟮t⟯ := (E⟮t⟯).algebraMap_mem ⟨u2, hu2⟩
    have hyz_eq : y - z = u2 * t * (t + 1) / (t ^ 2 + t + 1) ^ 2 := by
      have hu2_eq : u2 = (y - z) * (t ^ 2 + t + 1) ^ 2 / (t * (t + 1)) := by
        have hxz : x - z ≠ 0 := fun h => hzx (by linear_combination -h)
        dsimp only [u2, t]
        field_simp [hxy, hyz, hzx, hxz]
        ring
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
        dsimp only [u1, u0]
        rw [ht1_eq, ht2_eq]
        conv_lhs => rw [hx_eq, hz_eq]
        field_simp [ht_ne, ht_add1_ne]
        ring
      rw [hu1_eq]
      field_simp [hu0_ne]
      ring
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
      rw [hx_eq]
      exact (E⟮t⟯).add_mem hy_mem ((E⟮t⟯).mul_mem ht_mem hyz_mem)
    have hz_mem : z ∈ E⟮t⟯ := by
      have hz_eq : z = y - (y - z) := by ring
      rw [hz_eq]
      exact (E⟮t⟯).sub_mem hy_mem hyz_mem
    apply eq_top_of_var_mem _ (fun c => (E⟮t⟯).algebraMap_mem ⟨algebraMap K _ c, E.algebraMap_mem c⟩)
    intro i
    match i with
    | 0 => exact hx_mem
    | 1 => exact hy_mem
    | 2 => exact hz_mem
  obtain ⟨hfd, hfin⟩ := finite_and_finrank_le_of_adjoin_eq_top t p hmon hroot htop
  have hcard : Nat.card (Subgroup.zpowers cycle3) = 3 := by
    rw [Nat.card_zpowers]
    have hpow : cycle3 ^ 3 = 1 := by decide
    have hne1 : cycle3 ≠ 1 := by decide
    have hdvd : orderOf cycle3 ∣ 3 := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf cycle3 := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hne_one : orderOf cycle3 ≠ 1 := fun h1 => hne1 (orderOf_eq_one_iff.mp h1)
    have hle3 : orderOf cycle3 ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hne2 : orderOf cycle3 ≠ 2 := fun h2 => absurd (h2 ▸ hdvd) (by decide)
    omega
  exact rational_of_generators _ u hfix hfd (by rw [hcard]; exact le_trans hfin hdeg)

/-- Every element of order 2 in `Equiv.Perm (Fin 3)` is conjugate to `swap 0 1`. -/
private lemma perm3_order2_conj (g : Equiv.Perm (Fin 3)) (hne : g ≠ 1) (h2 : g * g = 1) :
    ∃ τ : Equiv.Perm (Fin 3), τ * g * τ⁻¹ = Equiv.swap 0 1 := by
  revert g hne h2
  decide

/-- Every element of order 3 in `Equiv.Perm (Fin 3)` is `cycle3` or `cycle3⁻¹`. -/
private lemma perm3_order3_eq (g : Equiv.Perm (Fin 3)) (hne : g ≠ 1) (h3 : g * g * g = 1) :
    g = cycle3 ∨ g = cycle3⁻¹ := by
  revert g hne h3
  decide

/-- Subgroup classification for `Equiv.Perm (Fin 2)`. -/
private lemma subgroup_perm2_cases (G : Subgroup (Equiv.Perm (Fin 2))) :
    G = ⊥ ∨ G = ⊤ := by
  have hdvd : Nat.card G ∣ 2 := by
    have h := Subgroup.card_subgroup_dvd_card G
    rwa [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 2)), Fintype.card_perm,
      Fintype.card_fin] at h
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hle : Nat.card G ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : Nat.card G
  · left
    exact Subgroup.eq_bot_of_card_eq G h
  · right
    exact Subgroup.eq_top_of_card_eq G (by
      rw [h, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl)

/-- Subgroup classification for `Equiv.Perm (Fin 3)` up to conjugacy. -/
private lemma subgroup_perm3_cases (G : Subgroup (Equiv.Perm (Fin 3))) :
    G = ⊥ ∨ G = ⊤ ∨ G = Subgroup.zpowers cycle3 ∨
      ∃ τ : Equiv.Perm (Fin 3), G = (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).map
        (MulAut.conj τ).toMonoidHom := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have hdvd : Nat.card G ∣ 6 := hcardS3 ▸ Subgroup.card_subgroup_dvd_card G
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hle : Nat.card G ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : Nat.card G
  · exact Or.inl (Subgroup.eq_bot_of_card_eq G h)
  · right; right; right
    have hne_bot : G ≠ ⊥ := by
      intro hb; rw [hb, Subgroup.card_bot] at h; omega
    obtain ⟨g, hgG, hgne⟩ : ∃ g ∈ G, g ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hne_bot (Subgroup.eq_bot_iff_forall G |>.mpr hall)
    have hg_ord_dvd : orderOf g ∣ 2 := by
      have h1 : orderOf g = orderOf (⟨g, hgG⟩ : G) :=
        orderOf_injective G.subtype Subtype.coe_injective ⟨g, hgG⟩
      have h2 : orderOf (⟨g, hgG⟩ : G) ∣ Nat.card G := orderOf_dvd_natCard (⟨g, hgG⟩ : G)
      rwa [← h1, h] at h2
    have hg_pow2 : g * g = 1 := by
      have h2 : g ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hg_ord_dvd
      simpa [sq] using h2
    obtain ⟨τ, hτ⟩ := perm3_order2_conj g hgne hg_pow2
    refine ⟨τ⁻¹, ?_⟩
    have hleG : Subgroup.zpowers g ≤ G := Subgroup.zpowers_le.mpr hgG
    have hcard_zg : Nat.card (Subgroup.zpowers g) = 2 := by
      rw [Nat.card_zpowers]
      have hposg : 0 < orderOf g := Nat.pos_of_dvd_of_pos hg_ord_dvd (by decide)
      have hne1g : orderOf g ≠ 1 := fun h1 => hgne (orderOf_eq_one_iff.mp h1)
      have hle2 : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) hg_ord_dvd
      omega
    have hEqG : Subgroup.zpowers g = G :=
      Subgroup.eq_of_le_of_card_ge hleG (by rw [h, hcard_zg])
    rw [← hEqG]
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      refine ⟨(Equiv.swap 0 1) ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩, ?_⟩
      rw [← hτ]
      have hconj_zpow : ∀ m : ℤ, τ⁻¹ * (τ * g * τ⁻¹) ^ m * (τ⁻¹)⁻¹ = g ^ m := by
        intro m
        rw [inv_inv, conj_zpow]
        group
      exact hconj_zpow k
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      rw [← hτ]
      have hconj_zpow : τ⁻¹ * (τ * g * τ⁻¹) ^ k * (τ⁻¹)⁻¹ = g ^ k := by
        rw [inv_inv, conj_zpow]
        group
      rw [hconj_zpow]
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
  · right; right; left
    have hne_bot : G ≠ ⊥ := by
      intro hb; rw [hb, Subgroup.card_bot] at h; omega
    obtain ⟨g, hgG, hgne⟩ : ∃ g ∈ G, g ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hne_bot (Subgroup.eq_bot_iff_forall G |>.mpr hall)
    have hg_ord_dvd : orderOf g ∣ 3 := by
      have h1 : orderOf g = orderOf (⟨g, hgG⟩ : G) :=
        orderOf_injective G.subtype Subtype.coe_injective ⟨g, hgG⟩
      have h2 : orderOf (⟨g, hgG⟩ : G) ∣ Nat.card G := orderOf_dvd_natCard (⟨g, hgG⟩ : G)
      rwa [← h1, h] at h2
    have hg_pow3 : g * g * g = 1 := by
      have h3 : g ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp hg_ord_dvd
      simpa [pow_succ, pow_zero] using h3
    have hc3_mem : cycle3 ∈ G := by
      rcases perm3_order3_eq g hgne hg_pow3 with rfl | rfl
      · exact hgG
      · simpa using G.inv_mem hgG
    have hleG : Subgroup.zpowers cycle3 ≤ G := Subgroup.zpowers_le.mpr hc3_mem
    have hcard_c3 : Nat.card (Subgroup.zpowers cycle3) = 3 := by
      rw [Nat.card_zpowers]
      have hpow : cycle3 ^ 3 = 1 := by decide
      have hne1 : cycle3 ≠ 1 := by decide
      have hd : orderOf cycle3 ∣ 3 := orderOf_dvd_of_pow_eq_one hpow
      have hpos3 : 0 < orderOf cycle3 := Nat.pos_of_dvd_of_pos hd (by decide)
      have hne_one : orderOf cycle3 ≠ 1 := fun h1 => hne1 (orderOf_eq_one_iff.mp h1)
      have hle3 : orderOf cycle3 ≤ 3 := Nat.le_of_dvd (by decide) hd
      have hne2 : orderOf cycle3 ≠ 2 := fun h2 => absurd (h2 ▸ hd) (by decide)
      omega
    exact (Subgroup.eq_of_le_of_card_ge hleG (by rw [h, hcard_c3])).symm
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact Or.inr (Or.inl (Subgroup.eq_top_of_card_eq G (by rw [h, hcardS3])))

end Helpers

theorem noether_problem.variants.two {K L ι : Type}
    [Field K] [Field L] [Fintype ι] [Algebra K L]
    [IsRationalExtension K L ι] (hι : Fintype.card ι = 2) :
    HasNoetherProperty K L ι := by
  refine hasNoetherProperty_of_perm hι fun G => ?_
  rcases subgroup_perm2_cases G with rfl | rfl
  · exact rational_bot K 2
  · exact rational_top_two K

theorem noether_problem.variants.three {K L ι : Type}
    [Field K] [Field L] [Fintype ι] [Algebra K L]
    [IsRationalExtension K L ι] (hι : Fintype.card ι = 3) :
    HasNoetherProperty K L ι := by
  refine hasNoetherProperty_of_perm hι fun G => ?_
  rcases subgroup_perm3_cases G with rfl | rfl | rfl | ⟨τ, rfl⟩
  · exact rational_bot K 3
  · exact rational_top_three K
  · exact rational_cycle3_three K
  · obtain ⟨eqv1⟩ := fixedField_congr_conj (K := K)
      (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) _ τ rfl
    obtain ⟨eqv2⟩ := rational_swap01_three K
    exact ⟨eqv1.symm.trans eqv2⟩

end NoetherProblem

