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

public import FormalConjecturesProofs.Artin.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.Different

/-!
# Target 1 Layer B (B1): Discriminant Bound and Conductor Bridge for Kummer Fields

For `a : ℤ` (`a ≠ 0`) and `k ≥ 1`, let `K_k = (X^k - C (a : ℚ)).SplittingField`.
Using Mathlib's different-ideal / conductor identity (`conductor_mul_differentIdeal`) on the
two-step tower `ℚ ⊆ ℚ(ζ_k) ⊆ K_k = ℚ(ζ_k, a^{1/k})`, we prove:

1. **Exact divisibility**: `(NumberField.discr K_k).natAbs ∣ (k^2 * |a|) ^ [K_k : ℚ]`.
2. **Unramifiedness outside `k * |a|`**: any prime `p` with `p ∤ k` and `p ∤ a` satisfies
   `¬((p : ℤ) ∣ NumberField.discr K_k)`.
3. **Analytic B1 bound**:
   `Real.log |(NumberField.discr K_k : ℝ)| ≤ 2 * (kummerDeg a k : ℝ) * log (2 * k * (|a| + 1))`.
4. **Conductor containment**: for every `x : 𝓞 K_k`, `(k^2 * a) * x ∈ Algebra.adjoin ℤ {ζ_O, α_O}`
   (used directly in `Artin.KummerSplitting` to prove H2 cleanly via Frobenius).
-/

@[expose] public section

set_option autoImplicit false

open NumberField Polynomial

namespace ArtinLayerA

/-- The Kummer splitting field `ℚ(ζ_k, a^{1/k}) = (X^k - a).SplittingField`. -/
abbrev KummerField (a : ℤ) (k : ℕ) : Type :=
  (X ^ k - C (a : ℚ)).SplittingField

instance kummerField_numberField (a : ℤ) (k : ℕ) : NumberField (KummerField a k) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (KummerField a k)).injective
  to_finiteDimensional := inferInstance

/-! ### Part 1: Monic-polynomial derivative in conductor and different ideal -/

/-- If `x : B` generates `L / K` and is a root of a polynomial `P : A[X]`, then
`P'(x)` belongs to both `conductor A x` and `differentIdeal A B`. -/
lemma aeval_derivative_mem_conductor_and_differentIdeal
    {A K L B : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra B L] [IsScalarTower A B L]
    [IsIntegralClosure B A L] [Module.Finite A B] [Module.IsTorsionFree A B]
    (x : B) (hx : Algebra.adjoin K {algebraMap B L x} = ⊤)
    {P : A[X]} (hPx : aeval x P = 0) :
    aeval x (Polynomial.derivative P) ∈ conductor A x ∧
    aeval x (Polynomial.derivative P) ∈ differentIdeal A B := by
  have hAx : IsIntegral A x := IsIntegralClosure.isIntegral A L x
  have hdvd : minpoly A x ∣ P := minpoly.isIntegrallyClosed_dvd hAx hPx
  rcases hdvd with ⟨Q, hQ⟩
  have hderiv : aeval x (Polynomial.derivative P) =
      aeval x (Polynomial.derivative (minpoly A x)) * aeval x Q := by
    rw [hQ, Polynomial.derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  have hmem_mul : aeval x (Polynomial.derivative (minpoly A x)) ∈
      (conductor A x) * differentIdeal A B := by
    rw [conductor_mul_differentIdeal A K L x hx]
    exact Ideal.mem_span_singleton_self _
  have hcond : aeval x (Polynomial.derivative (minpoly A x)) ∈ conductor A x :=
    Ideal.mul_le_left hmem_mul
  have hdiff : aeval x (Polynomial.derivative (minpoly A x)) ∈ differentIdeal A B :=
    Ideal.mul_le_right hmem_mul
  rw [hderiv]
  exact ⟨Ideal.mul_mem_right _ _ hcond, Ideal.mul_mem_right _ _ hdiff⟩

/-! ### Part 2: General Kummer-tower conductor and discriminant divisibility -/

private lemma adjoin_top_of_pair {L : Type*} [Field L] [Algebra ℚ L]
    {ζ α : L} (htop : IntermediateField.adjoin ℚ ({ζ, α} : Set L) = ⊤) :
    IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set L)) ({α} : Set L) = ⊤ := by
  let F := IntermediateField.adjoin ℚ ({ζ} : Set L)
  change IntermediateField.adjoin F ({α} : Set L) = ⊤
  rw [eq_top_iff]
  intro x _
  let E : IntermediateField ℚ L :=
    (IntermediateField.adjoin F ({α} : Set L)).restrictScalars ℚ
  have hle : IntermediateField.adjoin ℚ ({ζ, α} : Set L) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    intro r hr
    rcases hr with hr | hr
    · rw [hr]
      change ζ ∈ IntermediateField.adjoin F ({α} : Set L)
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F ({α} : Set L))
        ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
    · rw [Set.mem_singleton_iff] at hr
      rw [hr]
      change α ∈ IntermediateField.adjoin F ({α} : Set L)
      exact IntermediateField.mem_adjoin_simple_self F α
  have hx : x ∈ IntermediateField.adjoin ℚ ({ζ, α} : Set L) := by
    rw [htop]; trivial
  exact hle hx

private lemma algebra_adjoin_top_of_intermediateField_top {K L : Type*} [Field K] [Field L]
    [Algebra K L] {x : L} (hInt : IsIntegral K x)
    (htop : IntermediateField.adjoin K ({x} : Set L) = ⊤) :
    Algebra.adjoin K ({x} : Set L) = ⊤ := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hInt.isAlgebraic, htop]
  rfl

private lemma algebra_adjoin_self_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ζ : L} (hInt : IsIntegral K ζ) :
    Algebra.adjoin K ({⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩} :
      Set (IntermediateField.adjoin K ({ζ} : Set L))) = ⊤ := by
  let F := IntermediateField.adjoin K ({ζ} : Set L)
  let ζF : F := ⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩
  rw [eq_top_iff]
  intro x _
  have hmem_sub : x.1 ∈ Algebra.adjoin K ({ζ} : Set L) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hInt.isAlgebraic]
    exact x.2
  have hmap : (Algebra.adjoin K ({ζF} : Set F)).map F.val = Algebra.adjoin K ({ζ} : Set L) := by
    rw [AlgHom.map_adjoin]; simp [ζF]
  rw [← hmap] at hmem_sub
  rcases hmem_sub with ⟨y, hy, hyx⟩
  have hyx' : y = x := Subtype.ext hyx
  exact hyx' ▸ hy

/-- Any element `x` of a `ℚ`-algebra with `x^k = c` (`c : ℤ`, `k ≥ 1`) is integral over `ℤ`. -/
lemma isIntegral_of_pow_eq_int {L : Type*} [Field L] [Algebra ℚ L]
    {x : L} {k : ℕ} (hk : 1 ≤ k) {c : ℤ} (hx : x ^ k = (c : L)) :
    IsIntegral ℤ x :=
  ⟨X ^ k - C c, monic_X_pow_sub_C c (by omega), by
    rw [← Polynomial.aeval_def]; simp [hx]⟩

/-- **Master Kummer tower discriminant & conductor theorem**:
For any number field `L = ℚ(ζ, α)` with `ζ^k = 1`, `α^k = a` (`a ≠ 0`, `1 ≤ k`):
1. `(discr L).natAbs ∣ (k ^ 2 * a.natAbs) ^ Module.finrank ℚ L`, and
2. for every `x : 𝓞 L`, `((k ^ 2 * a : ℤ) : 𝓞 L) * x ∈ Algebra.adjoin ℤ {ζ_O, α_O}`. -/
theorem kummer_discr_dvd_and_conductor {L : Type*} [Field L] [NumberField L]
    {a : ℤ} {k : ℕ} (hk : 1 ≤ k)
    {ζ α : L} (hζ : ζ ^ k = 1) (hα : α ^ k = (a : L))
    (htop : IntermediateField.adjoin ℚ ({ζ, α} : Set L) = ⊤) :
    (NumberField.discr L).natAbs ∣ (k ^ 2 * a.natAbs) ^ Module.finrank ℚ L ∧
    ∀ x : 𝓞 L,
      ((k ^ 2 * a : ℤ) : 𝓞 L) * x ∈
        Algebra.adjoin ℤ
          ({⟨ζ, isIntegral_of_pow_eq_int (c := 1) hk (by simpa using hζ)⟩,
            ⟨α, isIntegral_of_pow_eq_int hk hα⟩} : Set (𝓞 L)) := by
  have hk0 : k ≠ 0 := by omega
  let F : IntermediateField ℚ L := IntermediateField.adjoin ℚ ({ζ} : Set L)
  have hζ_intL : IsIntegral ℤ ζ := isIntegral_of_pow_eq_int (c := 1) hk (by simpa using hζ)
  have hα_intL : IsIntegral ℤ α := isIntegral_of_pow_eq_int hk hα
  let ζ_O : 𝓞 L := ⟨ζ, hζ_intL⟩
  let α_O : 𝓞 L := ⟨α, hα_intL⟩
  let ζF : F := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζF_pow : ζF ^ k = 1 := Subtype.ext hζ
  have hζF_int : IsIntegral ℤ ζF := isIntegral_of_pow_eq_int (c := 1) hk (by simpa using hζF_pow)
  let ζF_O : 𝓞 F := ⟨ζF, hζF_int⟩
  -- Step 1: Apply `aeval_derivative_mem_conductor_and_differentIdeal` to `ℚ ⊆ F = ℚ(ζ)`.
  have hζ_intQ : IsIntegral ℚ ζ :=
    ⟨X ^ k - 1, monic_X_pow_sub_C 1 hk0, by simp [hζ]⟩
  have hF_top_alg : Algebra.adjoin ℚ ({algebraMap (𝓞 F) F ζF_O} : Set F) = ⊤ := by
    have hsub := algebra_adjoin_self_top hζ_intQ
    convert hsub <;> rfl
  have hPζ_eval : aeval ζF_O ((X : ℤ[X]) ^ k - 1) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]
    apply Subtype.ext
    change ζF ^ k - 1 = 0
    rw [hζF_pow, sub_self]
  have hstep1 := aeval_derivative_mem_conductor_and_differentIdeal
    (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F) ζF_O hF_top_alg hPζ_eval
  have hderiv1 : aeval ζF_O (Polynomial.derivative ((X : ℤ[X]) ^ k - 1)) =
      (k : 𝓞 F) * ζF_O ^ (k - 1) := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow]
  rw [hderiv1] at hstep1
  have hk_condF : (k : 𝓞 F) ∈ conductor ℤ ζF_O := by
    have hmul := Ideal.mul_mem_right ζF_O _ hstep1.1
    have hpow : (k : 𝓞 F) * ζF_O ^ (k - 1) * ζF_O = (k : 𝓞 F) := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
      have h1 : ζF_O ^ k = 1 := Subtype.ext hζF_pow
      rw [h1, mul_one]
    rwa [hpow] at hmul
  have hk_diffF : (k : 𝓞 F) ∈ differentIdeal ℤ (𝓞 F) := by
    have hmul := Ideal.mul_mem_right ζF_O _ hstep1.2
    have hpow : (k : 𝓞 F) * ζF_O ^ (k - 1) * ζF_O = (k : 𝓞 F) := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
      have h1 : ζF_O ^ k = 1 := Subtype.ext hζF_pow
      rw [h1, mul_one]
    rwa [hpow] at hmul
  have hdiscrF_dvd : (NumberField.discr F).natAbs ∣ k ^ Module.finrank ℚ F := by
    rw [← NumberField.absNorm_differentIdeal F (𝓞 F), ← NumberField.RingOfIntegers.rank F,
      ← Ideal.absNorm_span_natCast (S := 𝓞 F) k]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hk_diffF)
  -- Step 2: Apply `aeval_derivative_mem_conductor_and_differentIdeal` to `F ⊆ L = F(α)`.
  have hα_intF : IsIntegral F α :=
    ⟨X ^ k - C (a : F), monic_X_pow_sub_C (a : F) hk0, by
      rw [← Polynomial.aeval_def]; simp [hα]⟩
  have hL_top_alg : Algebra.adjoin F ({algebraMap (𝓞 L) L α_O} : Set L) = ⊤ :=
    algebra_adjoin_top_of_intermediateField_top hα_intF (adjoin_top_of_pair htop)
  have hPα_eval : aeval α_O ((X : (𝓞 F)[X]) ^ k - C (a : 𝓞 F)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_intCast]
    apply Subtype.ext
    change α ^ k - (a : L) = 0
    rw [hα, sub_self]
  have : Module.Finite (𝓞 F) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 F) (𝓞 L)
  have hstep2 := aeval_derivative_mem_conductor_and_differentIdeal
    (A := 𝓞 F) (K := F) (L := L) (B := 𝓞 L) α_O hL_top_alg hPα_eval
  have hderiv2 : aeval α_O (Polynomial.derivative ((X : (𝓞 F)[X]) ^ k - C (a : 𝓞 F))) =
      (k : 𝓞 L) * α_O ^ (k - 1) := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow]
  rw [hderiv2] at hstep2
  -- Step 2a: Relative different norm divisibility.
  have hdiffFL_dvd :
      Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) ∣ (k * a.natAbs) ^ Module.finrank ℚ L := by
    set x : 𝓞 L := (k : 𝓞 L) * α_O ^ (k - 1)
    have hdvd_x : Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) ∣ (Algebra.norm ℤ x).natAbs := by
      have h1 := Ideal.absNorm_dvd_norm_of_mem hstep2.2
      rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at h1
    have hx_pow : x ^ k = ((k ^ k * a ^ (k - 1) : ℤ) : 𝓞 L) := by
      apply Subtype.ext
      change ((k : L) * α ^ (k - 1)) ^ k = ((k ^ k * a ^ (k - 1) : ℤ) : L)
      rw [mul_pow, ← pow_mul, mul_comm (k - 1) k, pow_mul, hα]
      push_cast; ring
    have hnorm_pow : ((Algebra.norm ℤ x).natAbs) ^ k =
        (k ^ k * a.natAbs ^ (k - 1)) ^ Module.finrank ℚ L := by
      rw [← Int.natAbs_pow, ← map_pow, hx_pow]
      have hspan : Ideal.absNorm (Ideal.span {((k ^ k * a ^ (k - 1) : ℤ) : 𝓞 L)}) =
          (Algebra.norm ℤ ((k ^ k * a ^ (k - 1) : ℤ) : 𝓞 L)).natAbs :=
        Ideal.absNorm_span_singleton _
      rw [← hspan]
      have hspan_nat : Ideal.span {((k ^ k * a ^ (k - 1) : ℤ) : 𝓞 L)} =
          Ideal.span {(((k ^ k * a ^ (k - 1) : ℤ).natAbs : ℕ) : 𝓞 L)} := by
        rcases Int.natAbs_eq (k ^ k * a ^ (k - 1) : ℤ) with h | h
        · conv_lhs => rw [h]
          simp
        · have hneg :
              (k ^ k * a ^ (k - 1) : ℤ) = -(((k ^ k * a ^ (k - 1) : ℤ).natAbs : ℕ) : ℤ) := by
            omega
          conv_lhs => rw [hneg]
          simp [Ideal.span_singleton_neg]
      rw [hspan_nat, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank L,
        Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
    have hpow_dvd : (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) ^ k ∣
        ((k * a.natAbs) ^ Module.finrank ℚ L) ^ k := by
      refine dvd_trans (pow_dvd_pow_of_dvd hdvd_x k) ?_
      rw [hnorm_pow, ← pow_mul, mul_comm (Module.finrank ℚ L) k, pow_mul]
      refine pow_dvd_pow_of_dvd ?_ _
      rw [mul_pow]
      exact mul_dvd_mul_left (k ^ k) (pow_dvd_pow a.natAbs (Nat.sub_le k 1))
    exact (Nat.pow_dvd_pow_iff hk0).mp hpow_dvd
  -- Step 2b: Combine Step 1 and Step 2a via the discriminant tower law.
  have hdiscrL_dvd : (NumberField.discr L).natAbs ∣ (k ^ 2 * a.natAbs) ^ Module.finrank ℚ L := by
    have htower := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      F (𝓞 F) L (𝓞 L)
    rw [htower]
    have hF_pow : (NumberField.discr F).natAbs ^ Module.finrank F L ∣ k ^ Module.finrank ℚ L := by
      refine dvd_trans (pow_dvd_pow_of_dvd hdiscrF_dvd _) ?_
      rw [← pow_mul]
      have hfr : Module.finrank ℚ F * Module.finrank F L = Module.finrank ℚ L :=
        Module.finrank_mul_finrank ℚ F L
      rw [hfr]
    have hmul := mul_dvd_mul hdiffFL_dvd hF_pow
    rw [← mul_pow] at hmul
    convert hmul using 2
    ring
  -- Step 3: Conductor containment `(k^2 * a) * x ∈ Algebra.adjoin ℤ {ζ_O, α_O}`.
  have hcond_all : ∀ x : 𝓞 L,
      ((k ^ 2 * a : ℤ) : 𝓞 L) * x ∈ Algebra.adjoin ℤ ({ζ_O, α_O} : Set (𝓞 L)) := by
    intro x
    have hka_cond : ((k * a : ℤ) : 𝓞 L) ∈ conductor (𝓞 F) α_O := by
      have hmul := Ideal.mul_mem_right α_O _ hstep2.1
      have hpow : (k : 𝓞 L) * α_O ^ (k - 1) * α_O = ((k * a : ℤ) : 𝓞 L) := by
        apply Subtype.ext
        change (k : L) * α ^ (k - 1) * α = ((k * a : ℤ) : L)
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk, hα]
        push_cast; ring
      rwa [hpow] at hmul
    have hx_adjoinF : ((k * a : ℤ) : 𝓞 L) * x ∈ Algebra.adjoin (𝓞 F) ({α_O} : Set (𝓞 L)) :=
      (mem_conductor_iff.mp hka_cond) x
    have hka_eq : ((k ^ 2 * a : ℤ) : 𝓞 L) * x = (k : 𝓞 L) * (((k * a : ℤ) : 𝓞 L) * x) := by
      push_cast; ring
    rw [hka_eq]
    have hmap_ζ : algebraMap (𝓞 F) (𝓞 L) ζF_O = ζ_O := Subtype.ext rfl
    have hbase : ∀ y : 𝓞 F,
        (k : 𝓞 L) * algebraMap (𝓞 F) (𝓞 L) y ∈ Algebra.adjoin ℤ ({ζ_O, α_O} : Set (𝓞 L)) := by
      intro y
      have hy : (k : 𝓞 F) * y ∈ Algebra.adjoin ℤ ({ζF_O} : Set (𝓞 F)) :=
        (mem_conductor_iff.mp hk_condF) y
      have hle :
          (Algebra.adjoin ℤ ({ζF_O} : Set (𝓞 F))).map (IsScalarTower.toAlgHom ℤ (𝓞 F) (𝓞 L)) ≤
          Algebra.adjoin ℤ ({ζ_O, α_O} : Set (𝓞 L)) := by
        rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
        intro r hr
        rcases hr with ⟨s, hs, rfl⟩
        rw [Set.mem_singleton_iff] at hs
        rw [hs]
        change algebraMap (𝓞 F) (𝓞 L) ζF_O ∈ Algebra.adjoin ℤ ({ζ_O, α_O} : Set (𝓞 L))
        rw [hmap_ζ]
        exact Algebra.subset_adjoin (by simp)
      have hmem_map : (k : 𝓞 L) * algebraMap (𝓞 F) (𝓞 L) y ∈
          (Algebra.adjoin ℤ ({ζF_O} : Set (𝓞 F))).map (IsScalarTower.toAlgHom ℤ (𝓞 F) (𝓞 L)) := by
        refine ⟨(k : 𝓞 F) * y, hy, ?_⟩
        change algebraMap (𝓞 F) (𝓞 L) ((k : 𝓞 F) * y) = (k : 𝓞 L) * algebraMap (𝓞 F) (𝓞 L) y
        simp
      exact hle hmem_map
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_adjoinF
    rcases hx_adjoinF with ⟨P, hP⟩
    rw [← hP]
    change (k : 𝓞 L) * aeval α_O P ∈ Algebra.adjoin ℤ ({ζ_O, α_O} : Set (𝓞 L))
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, ← mul_assoc]
    exact mul_mem (hbase (P.coeff i)) (pow_mem (Algebra.subset_adjoin (by simp)) i)
  exact ⟨hdiscrL_dvd, hcond_all⟩

/-! ### Part 3: Specialization to `KummerField a k = (X^k - a).SplittingField` -/

/-- Canonical generators `ζ, α ∈ KummerField a k` with `IsPrimitiveRoot ζ k`, `α^k = a`,
and `ℚ(ζ, α) = ⊤`. -/
theorem exists_kummerField_generators {a : ℤ} (ha0 : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (ζ α : KummerField a k), IsPrimitiveRoot ζ k ∧ α ^ k = (a : KummerField a k) ∧
      IntermediateField.adjoin ℚ ({ζ, α} : Set (KummerField a k)) = ⊤ := by
  classical
  let L := KummerField a k
  have hk0 : k ≠ 0 := by omega
  have : NeZero k := ⟨hk0⟩
  have hP_ne : (X ^ k - C (a : ℚ)) ≠ 0 := X_pow_sub_C_ne_zero (by omega) (a : ℚ)
  have hsplits : ((X ^ k - C (a : ℚ)).map (algebraMap ℚ L)).Splits :=
    SplittingField.splits (X ^ k - C (a : ℚ))
  have hsep : (X ^ k - C (a : ℚ)).Separable :=
    separable_X_pow_sub_C (a : ℚ) (Nat.cast_ne_zero.mpr hk0) (Int.cast_ne_zero.mpr ha0)
  set R := ((X ^ k - C (a : ℚ)).map (algebraMap ℚ L)).roots
  have hcard : R.card = k := by
    rw [splits_iff_card_roots.mp hsplits, natDegree_map, natDegree_X_pow_sub_C]
  have hnodup : R.Nodup := nodup_roots hsep.map
  have hnonempty : R.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : R.card = 0 := by rw [← Multiset.toFinset_card_of_nodup hnodup, hemp]; simp
    omega
  obtain ⟨α, hα_mem⟩ := hnonempty
  have hroot_pow : ∀ β ∈ R.toFinset, β ^ k = (a : L) := by
    intro β hβ
    have hroot := (mem_roots (Polynomial.map_ne_zero hP_ne)).mp (Multiset.mem_toFinset.mp hβ)
    simpa [Polynomial.IsRoot, sub_eq_zero] using hroot
  have hα_pow : α ^ k = (a : L) := hroot_pow α hα_mem
  have hβ0 : ∀ β ∈ R.toFinset, β ≠ 0 := fun β hβ h0 => by
    have hp := hroot_pow β hβ
    rw [h0, zero_pow hk0] at hp
    exact ha0 (Int.cast_eq_zero.mp hp.symm)
  have hα0 : α ≠ 0 := hβ0 α hα_mem
  let f : R.toFinset → rootsOfUnity k L := fun β =>
    ⟨Units.mk0 (β.1 / α) (div_ne_zero (hβ0 β.1 β.2) hα0), by
      rw [mem_rootsOfUnity]
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, div_pow,
        hroot_pow β.1 β.2, hα_pow]
      exact div_self (Int.cast_ne_zero.mpr ha0)⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : x.1 / α = y.1 / α := by
      have := congr_arg (fun z : rootsOfUnity k L => (z.1 : L)) hxy
      simpa [f] using this
    exact Subtype.ext ((div_left_inj' hα0).mp h1)
  have hcard_roots : Nat.card (rootsOfUnity k L) = k := by
    refine le_antisymm (card_rootsOfUnity L k) ?_
    have hle := Nat.card_le_card_of_injective f hf_inj
    have hcard_R : Nat.card R.toFinset = k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcard]
    rwa [hcard_R] at hle
  obtain ⟨ζ, hζ⟩ := card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp hcard_roots
  refine ⟨ζ, α, hζ, hα_pow, ?_⟩
  rw [eq_top_iff]
  have hsubA : (Algebra.adjoin ℚ ((X ^ k - C (a : ℚ)).rootSet L) : Subalgebra ℚ L) ≤
      (IntermediateField.adjoin ℚ ({ζ, α} : Set L)).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    intro β hβ
    have hβ_mem : β ∈ R.toFinset := by
      rw [Polynomial.mem_rootSet_of_ne hP_ne] at hβ
      have hβ_pow : β ^ k = (a : L) := by simpa [sub_eq_zero] using hβ
      have hroot : Polynomial.IsRoot ((X ^ k - C (a : ℚ)).map (algebraMap ℚ L)) β := by
        simp [Polynomial.IsRoot, hβ_pow]
      exact Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero hP_ne)).mpr hroot)
    have hdiv_pow : (β / α) ^ k = 1 := by
      rw [div_pow, hroot_pow β hβ_mem, hα_pow, div_self (Int.cast_ne_zero.mpr ha0)]
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hdiv_pow
    have hβ_eq : β = ζ ^ j * α := by rw [hj, div_mul_cancel₀ _ hα0]
    rw [hβ_eq]
    exact mul_mem (pow_mem (IntermediateField.subset_adjoin ℚ _ (by simp)) j)
      (IntermediateField.subset_adjoin ℚ _ (by simp))
  intro x _
  have htop_alg : x ∈ (Algebra.adjoin ℚ ((X ^ k - C (a : ℚ)).rootSet L) : Subalgebra ℚ L) := by
    rw [SplittingField.adjoin_rootSet]; trivial
  exact hsubA htop_alg

/-- **Exact discriminant divisibility for `KummerField a k`**:
`|(discr K_k)| ∣ (k^2 * |a|) ^ [K_k : ℚ]`. -/
theorem natAbs_discr_kummerField_dvd {a : ℤ} (ha0 : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (NumberField.discr (KummerField a k)).natAbs ∣ (k ^ 2 * a.natAbs) ^ kummerDeg a k := by
  obtain ⟨ζ, α, hζ, hα, htop⟩ := exists_kummerField_generators ha0 hk
  exact (kummer_discr_dvd_and_conductor hk hζ.pow_eq_one hα htop).1

/-- **Unramified primes of `KummerField a k`**: no prime `p` with `p ∤ k` and `p ∤ a` divides
`NumberField.discr (KummerField a k)`. -/
theorem not_dvd_discr_kummerField {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a)) :
    ¬((p : ℤ) ∣ NumberField.discr (KummerField a k)) := by
  intro hdvd
  have hp_nat : p ∣ (NumberField.discr (KummerField a k)).natAbs := by
    rwa [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  have hdvd_pow : p ∣ (k ^ 2 * a.natAbs) ^ kummerDeg a k :=
    dvd_trans hp_nat (natAbs_discr_kummerField_dvd ha0 hk)
  have hdvd_base : p ∣ k ^ 2 * a.natAbs := hp.dvd_of_dvd_pow hdvd_pow
  rcases hp.dvd_mul.mp hdvd_base with h1 | h2
  · exact hpk (hp.dvd_of_dvd_pow h1)
  · exact hpa (Int.natCast_dvd.mpr h2)

/-- **ARTIN-B1-DISCR**: Explicit logarithmic discriminant bound for Kummer fields `K_k`:
`log |discr K_k| ≤ 2 * [K_k : ℚ] * log (2 * k * (|a| + 1))`. -/
theorem log_abs_discr_kummerField_le {a : ℤ} (ha0 : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    Real.log |(NumberField.discr (KummerField a k) : ℝ)| ≤
      2 * (kummerDeg a k : ℝ) * Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
  have hpos_d : 0 < (NumberField.discr (KummerField a k)).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
  have ha_pos : 1 ≤ a.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha0)
  have hbase_pos : 0 < (k ^ 2 * a.natAbs) ^ kummerDeg a k := by positivity
  have hle_nat : (NumberField.discr (KummerField a k)).natAbs ≤
      (k ^ 2 * a.natAbs) ^ kummerDeg a k :=
    Nat.le_of_dvd hbase_pos (natAbs_discr_kummerField_dvd ha0 hk)
  have habs_eq : |(NumberField.discr (KummerField a k) : ℝ)| =
      ((NumberField.discr (KummerField a k)).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hle_real : ((NumberField.discr (KummerField a k)).natAbs : ℝ) ≤
      (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ^ (2 * kummerDeg a k) := by
    have h1 : ((NumberField.discr (KummerField a k)).natAbs : ℝ) ≤
        ((k : ℝ) ^ 2 * (a.natAbs : ℝ)) ^ kummerDeg a k := by
      exact_mod_cast hle_nat
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have haR : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
    have hbase : (k : ℝ) ^ 2 * (a.natAbs : ℝ) ≤ (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ^ 2 := by
      nlinarith
    calc ((NumberField.discr (KummerField a k)).natAbs : ℝ)
        ≤ ((k : ℝ) ^ 2 * (a.natAbs : ℝ)) ^ kummerDeg a k := h1
      _ ≤ ((2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ^ 2) ^ kummerDeg a k :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ^ (2 * kummerDeg a k) := by rw [← pow_mul]
  rw [habs_eq]
  calc Real.log ((NumberField.discr (KummerField a k)).natAbs : ℝ)
      ≤ Real.log ((2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ^ (2 * kummerDeg a k)) :=
        Real.log_le_log (by exact_mod_cast hpos_d) hle_real
    _ = ((2 * kummerDeg a k : ℕ) : ℝ) * Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) :=
        Real.log_pow _ _
    _ = 2 * (kummerDeg a k : ℝ) * Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
        push_cast; ring

end ArtinLayerA
