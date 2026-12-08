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

public import FormalConjecturesProofs.Artin.CyclotomicQuadratic
public import FormalConjecturesProofs.Artin.SieveAssembly
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Target 1 Layer A (H1): Exact Kummer Field Degrees and Artin Density Evaluations

Computes the exact Kummer field degree `kummerDeg a k = [ℚ(ζ_k, a^{1/k}) : ℚ]` for every
squarefree `k ≥ 1` and every integer `a` (`¬IsSquare a`, `a ≠ -1`), establishes Hooley's uniform
lower bound `c * k * φ(k) ≤ kummerDeg a k`, proves positivity `0 < hooleyDensity a`, and evaluates
`hooleyDensity a` as the exact Euler products matching
`FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean` (`ArtinConstant`,
`powCorrectionFactor`, and `entanglementFactor`).
-/

@[expose] public section

set_option autoImplicit false

open Filter Polynomial Topology
open scoped BigOperators

namespace ArtinLayerA

/-! ### Exact constants matching `ArtinPrimitiveRootsConjecture` -/

/-- Squarefree part of `n : ℕ` (matches `FormalConjecturesForMathlib`). -/
def squarefreePart (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => p ^ (e % 2)

/-- Artin's constant `∏_{p prime} (1 - 1 / (p * (p - 1)))`. -/
noncomputable def ArtinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))

/-- Odd-power correction factor `∏_{p ∣ m} p * (p - 2) / (p^2 - p - 1)`. -/
noncomputable def powCorrectionFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) ^ 2 - (p : ℝ) - 1)

/-- Entanglement correction factor when `b₀ ≡ 1 (mod 4)`. -/
noncomputable def entanglementFactor (b m : ℕ) : ℝ :=
  1 - (∏ p ∈ ((squarefreePart b).gcd m).primeFactors, 1 / (2 - (p : ℝ))) *
    (∏ p ∈ (squarefreePart b).primeFactors \ m.primeFactors, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2))

/-! ### Part 1: Abstract-field helpers (diamond-free over `ℚ`) -/

private lemma finrank_adjoin_simple_le_of_root {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} {P : K[X]} (hPm : P.Monic) (hx : aeval x P = 0) :
    Module.finrank K (IntermediateField.adjoin K ({x} : Set L)) ≤ P.natDegree := by
  have hint : IsIntegral K x := ⟨P, hPm, hx⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K x hx) hPm.ne_zero

private lemma finrank_adjoin_simple_eq_of_irred {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} {P : K[X]} (hP : Irreducible P) (hPm : P.Monic) (hx : aeval x P = 0) :
    Module.finrank K (IntermediateField.adjoin K ({x} : Set L)) = P.natDegree := by
  have hint : IsIntegral K x := ⟨P, hPm, hx⟩
  rw [IntermediateField.adjoin.finrank hint,
    (minpoly.eq_of_irreducible_of_monic hP hx hPm).symm]

private lemma finrank_le_dvd_of_adjoin_mem {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E : IntermediateField K L} [FiniteDimensional K E] {x : L} (hxE : x ∈ E) :
    Module.finrank K (IntermediateField.adjoin K ({x} : Set L)) ∣ Module.finrank K E := by
  let xE : E := ⟨x, hxE⟩
  let E' : IntermediateField K E := IntermediateField.adjoin K ({xE} : Set E)
  have hle : IntermediateField.adjoin K ({x} : Set L) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (by simpa using hxE)
  let e : IntermediateField.adjoin K ({x} : Set L) ≃ₐ[K] E' :=
    { toFun := fun z => ⟨⟨z.1, hle z.2⟩, by
        have h1 : E'.map E.val = IntermediateField.adjoin K ({x} : Set L) := by
          rw [IntermediateField.adjoin_map]
          simp [xE]
        have hz : z.1 ∈ E'.map E.val := h1.symm ▸ z.2
        rcases hz with ⟨w, hw, hweq⟩
        have hweq' : w = ⟨z.1, hle z.2⟩ := Subtype.ext hweq
        exact hweq' ▸ hw⟩
      invFun := fun z => ⟨z.1.1, by
        have h1 : E'.map E.val = IntermediateField.adjoin K ({x} : Set L) := by
          rw [IntermediateField.adjoin_map]
          simp [xE]
        rw [← h1]
        exact ⟨z.1, z.2, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hfr : Module.finrank K (IntermediateField.adjoin K ({x} : Set L)) = Module.finrank K E' :=
    e.toLinearEquiv.finrank_eq
  rw [hfr]
  exact ⟨Module.finrank E' E, (Module.finrank_mul_finrank K E' E).symm⟩

private lemma finrank_eq_one_or_two_of_sq_mem {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} {c : K} [Decidable (∃ r : K, r ^ 2 = c)]
    (hsq : x ^ 2 = algebraMap K L c)
    (htop : IntermediateField.adjoin K ({x} : Set L) = ⊤) :
    Module.finrank K L = if (∃ r : K, r ^ 2 = c) then 1 else 2 := by
  have hfr_top :
      Module.finrank K (IntermediateField.adjoin K ({x} : Set L)) = Module.finrank K L := by
    rw [htop]
    exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  rw [← hfr_top]
  split_ifs with hr
  · rcases hr with ⟨r, rfl⟩
    have hpm : x = algebraMap K L r ∨ x = -algebraMap K L r := by
      have hfac : (x - algebraMap K L r) * (x + algebraMap K L r) = 0 := by
        have : x ^ 2 = (algebraMap K L r) ^ 2 := by rw [hsq, map_pow]
        linear_combination this
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    have hmem : x ∈ (⊥ : IntermediateField K L) := by
      rcases hpm with rfl | rfl
      · exact IntermediateField.algebraMap_mem _ r
      · exact neg_mem (IntermediateField.algebraMap_mem _ r)
    have hbot : IntermediateField.adjoin K ({x} : Set L) = ⊥ :=
      le_antisymm (IntermediateField.adjoin_le_iff.mpr (by simpa using hmem)) bot_le
    rw [hbot]
    exact IntermediateField.finrank_bot
  · push Not at hr
    have hirr : Irreducible (X ^ 2 - C c) := X_pow_sub_C_irreducible_of_prime Nat.prime_two hr
    have hmonic : (X ^ 2 - C c).Monic := monic_X_pow_sub_C c (by norm_num)
    have hev : aeval x (X ^ 2 - C c) = 0 := by simp [hsq]
    rw [finrank_adjoin_simple_eq_of_irred hirr hmonic hev, natDegree_X_pow_sub_C]

private lemma exists_sq_eq_of_odd_finrank {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (hodd : Odd (Module.finrank K L)) {c : K}
    (hy : ∃ y : L, y ^ 2 = algebraMap K L c) :
    ∃ r : K, r ^ 2 = c := by
  by_contra hno
  push Not at hno
  rcases hy with ⟨y, hy⟩
  have hirr : Irreducible (X ^ 2 - C c) := X_pow_sub_C_irreducible_of_prime Nat.prime_two hno
  have hmonic : (X ^ 2 - C c).Monic := monic_X_pow_sub_C c (by norm_num)
  have h2 : Module.finrank K (IntermediateField.adjoin K ({y} : Set L)) = 2 := by
    rw [finrank_adjoin_simple_eq_of_irred hirr hmonic (by simp [hy]), natDegree_X_pow_sub_C]
  have hdvd : 2 ∣ Module.finrank K L := by
    rw [← h2]
    exact ⟨Module.finrank (IntermediateField.adjoin K ({y} : Set L)) L,
      (Module.finrank_mul_finrank K _ L).symm⟩
  rcases hodd with ⟨t, ht⟩
  rcases hdvd with ⟨s, hs⟩
  omega

/-! ### Part 2: Structure of `L = (X^k - a).SplittingField` -/

/-- `kummerDeg a k` is always positive. -/
theorem kummerDeg_pos (a : ℤ) (k : ℕ) : 0 < kummerDeg a k :=
  Module.finrank_pos

private lemma exists_primRoot_and_root_in_splittingField {a : ℤ} (ha0 : a ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    let L := (X ^ k - C (a : ℚ)).SplittingField
    ∃ (ζ α : L), IsPrimitiveRoot ζ k ∧ α ^ k = (a : L) ∧
      IntermediateField.adjoin ℚ ({ζ, α} : Set L) = ⊤ := by
  classical
  intro L
  have hk0 : k ≠ 0 := by omega
  have : NeZero k := ⟨hk0⟩
  have hP_ne : (X ^ k - C (a : ℚ)) ≠ 0 := X_pow_sub_C_ne_zero (by omega) (a : ℚ)
  have hsplits : ((X ^ k - C (a : ℚ)).map (algebraMap ℚ L)).Splits :=
    SplittingField.splits (X ^ k - C (a : ℚ))
  have hsep : (X ^ k - C (a : ℚ)).Separable :=
    separable_X_pow_sub_C (a : ℚ) (Nat.cast_ne_zero.mpr hk0) (Int.cast_ne_zero.mpr ha0)
  have hmap_sep : ((X ^ k - C (a : ℚ)).map (algebraMap ℚ L)).Separable := hsep.map
  set R := ((X ^ k - C (a : ℚ)).map (algebraMap ℚ L)).roots
  have hcard : R.card = k := by
    rw [splits_iff_card_roots.mp hsplits, natDegree_map, natDegree_X_pow_sub_C]
  have hnodup : R.Nodup := nodup_roots hmap_sep
  have hnonempty : R.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : R.card = 0 := by rw [← Multiset.toFinset_card_of_nodup hnodup, hemp]; simp
    omega
  obtain ⟨α, hα_mem⟩ := hnonempty
  have hα_pow : α ^ k = (a : L) := by
    have hroot := (mem_roots (Polynomial.map_ne_zero hP_ne)).mp (Multiset.mem_toFinset.mp hα_mem)
    simpa [Polynomial.IsRoot, sub_eq_zero] using hroot
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hk0] at hα_pow
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
    exact ha0 (Int.cast_eq_zero.mp hα_pow.symm)
  have hroot_pow : ∀ β ∈ R.toFinset, β ^ k = (a : L) := by
    intro β hβ
    have hroot := (mem_roots (Polynomial.map_ne_zero hP_ne)).mp (Multiset.mem_toFinset.mp hβ)
    simpa [Polynomial.IsRoot, sub_eq_zero] using hroot
  have hβ0 : ∀ β ∈ R.toFinset, β ≠ 0 := fun β hβ h0 => by
    have hp := hroot_pow β hβ
    rw [h0, zero_pow hk0] at hp
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
    exact ha0 (Int.cast_eq_zero.mp hp.symm)
  let f : R.toFinset → rootsOfUnity k L := fun β =>
    ⟨Units.mk0 (β.1 / α) (div_ne_zero (hβ0 β.1 β.2) hα0), by
      rw [mem_rootsOfUnity]
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, div_pow,
        hroot_pow β.1 β.2, hα_pow]
      have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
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
      have hβ_pow : β ^ k = (a : L) := by
        simpa [sub_eq_zero] using hβ
      have hroot : Polynomial.IsRoot ((X ^ k - C (a : ℚ)).map (algebraMap ℚ L)) β := by
        simp [Polynomial.IsRoot, hβ_pow]
      exact Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero hP_ne)).mpr hroot)
    have hdiv_pow : (β / α) ^ k = 1 := by
      have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
      rw [div_pow, hroot_pow β hβ_mem, hα_pow, div_self (Int.cast_ne_zero.mpr ha0)]
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hdiv_pow
    have hβ_eq : β = ζ ^ j * α := by
      rw [hj, div_mul_cancel₀ _ hα0]
    rw [hβ_eq]
    have hζ_mem : ζ ∈ IntermediateField.adjoin ℚ ({ζ, α} : Set L) :=
      IntermediateField.subset_adjoin ℚ _ (by simp)
    have hα_mem' : α ∈ IntermediateField.adjoin ℚ ({ζ, α} : Set L) :=
      IntermediateField.subset_adjoin ℚ _ (by simp)
    exact mul_mem (pow_mem hζ_mem j) hα_mem'
  intro x _
  have htop_alg : x ∈ (Algebra.adjoin ℚ ((X ^ k - C (a : ℚ)).rootSet L) : Subalgebra ℚ L) := by
    rw [SplittingField.adjoin_rootSet]
    trivial
  exact hsubA htop_alg

private lemma mem_adjoin_of_map_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ζ : L} (hint : IsIntegral K ζ) (x : IntermediateField.adjoin K ({ζ} : Set L)) :
    x ∈ Algebra.adjoin K ({⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩} :
      Set (IntermediateField.adjoin K ({ζ} : Set L))) := by
  let F := IntermediateField.adjoin K ({ζ} : Set L)
  let ζF : F := ⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩
  have hmem_sub : x.1 ∈ Algebra.adjoin K ({ζ} : Set L) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact x.2
  have hmap : (Algebra.adjoin K ({ζF} : Set F)).map F.val = Algebra.adjoin K ({ζ} : Set L) := by
    rw [AlgHom.map_adjoin]; simp [ζF]
  rw [← hmap] at hmem_sub
  rcases hmem_sub with ⟨y, hy, hyx⟩
  have hyx' : y = x := Subtype.ext hyx
  exact hyx' ▸ hy

private lemma isCyclotomic_adjoin_primRoot {L : Type*} [Field L] [Algebra ℚ L]
    {ζ : L} {k : ℕ} (hk : 1 ≤ k) (hζ : IsPrimitiveRoot ζ k) :
    IsCyclotomicExtension {k} ℚ (IntermediateField.adjoin ℚ ({ζ} : Set L)) := by
  let F := IntermediateField.adjoin ℚ ({ζ} : Set L)
  have hζF_mem : ζ ∈ F := IntermediateField.mem_adjoin_simple_self ℚ ζ
  let ζF : F := ⟨ζ, hζF_mem⟩
  have hζF : IsPrimitiveRoot ζF k := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨Subtype.ext hζ.pow_eq_one, fun l hl => hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have : NeZero k := ⟨by omega⟩
  rw [IsCyclotomicExtension.iff_singleton]
  refine ⟨⟨ζF, hζF⟩, fun x => ?_⟩
  have hint : IsIntegral ℚ ζ :=
    ⟨X ^ k - 1, monic_X_pow_sub_C 1 (by omega), by simp [hζ.pow_eq_one]⟩
  have hle : (Algebra.adjoin ℚ ({ζF} : Set F)) ≤ Algebra.adjoin ℚ {r : F | r ^ k = 1} :=
    Algebra.adjoin_mono (by
      intro r hr; rw [Set.mem_singleton_iff] at hr; subst hr; exact hζF.pow_eq_one)
  have hx_in : x ∈ Algebra.adjoin ℚ ({ζF} : Set F) := by
    have hsub := mem_adjoin_of_map_adjoin hint x
    convert hsub <;> exact Subsingleton.elim _ _
  exact hle hx_in

private lemma finrank_adjoin_primRoot {L : Type*} [Field L] [Algebra ℚ L]
    {ζ : L} {k : ℕ} (hk : 1 ≤ k) (hζ : IsPrimitiveRoot ζ k) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set L)) = k.totient := by
  have : NeZero k := ⟨by omega⟩
  have : IsCyclotomicExtension {k} ℚ (IntermediateField.adjoin ℚ ({ζ} : Set L)) :=
    isCyclotomic_adjoin_primRoot hk hζ
  convert IsCyclotomicExtension.finrank (IntermediateField.adjoin ℚ ({ζ} : Set L))
    (cyclotomic.irreducible_rat (Nat.lt_of_lt_of_le zero_lt_one hk))
  exact Subsingleton.elim _ _

/-! ### Part 3: Exact Kummer degree formula `kummerDeg_eq_of_pow_form` -/

private lemma adjoin_eq_top_over_base {L : Type*} [Field L] [Algebra ℚ L]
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

private lemma finrank_kummer_step {F L : Type*} [Field F] [Field L] [Algebra ℚ F] [Algebra F L]
    [Algebra ℚ L] [IsScalarTower ℚ F L] [FiniteDimensional F L]
    {k m : ℕ} (hk_sq : Squarefree k) (hm_odd : Odd m)
    [IsCyclotomicExtension {k} ℚ F]
    {b b₀ c : ℤ} (hb_nsq : ¬IsSquare b)
    (hb_nodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ r : ℤ, r ^ p ≠ b)
    (hb_sq : b = b₀ * c ^ 2) (hb₀_sq : Squarefree b₀)
    {β : L} (hβ_pow : β ^ (k / Nat.gcd k m) = (b : L))
    (hβ_top : IntermediateField.adjoin F ({β} : Set L) = ⊤) :
    Module.finrank F L =
      if 2 ∣ k ∧ b₀ ≡ 1 [ZMOD 4] ∧ b₀.natAbs ∣ k then
        (k / Nat.gcd k m) / 2
      else
        k / Nat.gcd k m := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hb0 : b ≠ 0 := fun h => hb_nsq ⟨0, by simp [h]⟩
  have hb₀0 : b₀ ≠ 0 := fun h => hb0 (by simp [hb_sq, h])
  have hc0 : c ≠ 0 := fun h => hb0 (by simp [hb_sq, h])
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk_sq.ne_zero
  set g := Nat.gcd k m
  set k' := k / g
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k m
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right k m
  have hg_odd : Odd g := by
    obtain ⟨t, ht⟩ := hg_dvd_m
    rw [ht] at hm_odd
    exact (Nat.odd_mul.mp hm_odd).1
  have hk'_sq : Squarefree k' := hk_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hg_dvd_k)
  have h2_iff : 2 ∣ k' ↔ 2 ∣ k := by
    have hgk' : g * k' = k := Nat.mul_div_cancel' hg_dvd_k
    constructor
    · intro h; rw [← hgk']; exact dvd_mul_of_dvd_right h g
    · intro h
      rw [← hgk'] at h
      exact (Nat.coprime_two_left.mpr hg_odd).dvd_of_dvd_mul_left h
  set k_odd := if 2 ∣ k' then k' / 2 else k'
  set γ : L := if 2 ∣ k' then β ^ 2 else β
  have hk_odd_dvd : k_odd ∣ k' := by
    dsimp only [k_odd]
    split_ifs with h2
    · exact Nat.div_dvd_of_dvd h2
    · exact dvd_rfl
  have hk_odd_sq : Squarefree k_odd := hk'_sq.squarefree_of_dvd hk_odd_dvd
  have hk_odd_odd : Odd k_odd := by
    dsimp only [k_odd]
    split_ifs with h2
    · rw [Nat.odd_iff]
      by_contra h
      have h2' : 2 ∣ k' / 2 := by omega
      have h4 : 2 * 2 ∣ k' := by rw [← Nat.mul_div_cancel' h2]; exact mul_dvd_mul_left 2 h2'
      exact (by decide : ¬IsUnit (2 : ℕ)) (hk'_sq 2 h4)
    · rw [Nat.odd_iff]; omega
  have hγ_pow : γ ^ k_odd = (b : L) := by
    dsimp only [γ, k_odd]
    split_ifs with h2
    · rw [← pow_mul, Nat.mul_div_cancel' h2, hβ_pow]
    · exact hβ_pow
  set E := IntermediateField.adjoin F ({γ} : Set L)
  have hE_fin : Module.finrank F E = k_odd := by
    have hle : Module.finrank F E ≤ k_odd := by
      have hPm : (X ^ k_odd - C (b : F)).Monic := monic_X_pow_sub_C (b : F) hk_odd_sq.ne_zero
      have hrt : aeval γ (X ^ k_odd - C (b : F)) = 0 := by simp [hγ_pow]
      exact (finrank_adjoin_simple_le_of_root hPm hrt).trans (by rw [natDegree_X_pow_sub_C])
    have hdvd_p : ∀ p ∈ k_odd.primeFactors, p ∣ Module.finrank F E := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpk : p ∣ k_odd := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        rcases hk_odd_odd with ⟨t, ht⟩
        rcases hpk with ⟨r, hr⟩
        omega
      set γp : L := γ ^ (k_odd / p)
      have hγp_mem : γp ∈ E := pow_mem (IntermediateField.mem_adjoin_simple_self F γ) _
      have hγp_pow : γp ^ p = (b : L) := by
        simp only [γp, ← pow_mul, Nat.div_mul_cancel hpk, hγ_pow]
      have hnot_F : ∀ y : F, y ^ p ≠ (b : F) :=
        not_pow_in_cyclotomic_of_odd_prime hk_pos hpp hp2 (hb_nodd p hpp hp2)
      have hirr : Irreducible (X ^ p - C (b : F)) :=
        X_pow_sub_C_irreducible_of_prime hpp hnot_F
      have hmon : (X ^ p - C (b : F)).Monic := monic_X_pow_sub_C (b : F) hpp.ne_zero
      have hfr_p : Module.finrank F (IntermediateField.adjoin F ({γp} : Set L)) = p := by
        rw [finrank_adjoin_simple_eq_of_irred hirr hmon (by simp [hγp_pow]), natDegree_X_pow_sub_C]
      rw [← hfr_p]
      exact finrank_le_dvd_of_adjoin_mem hγp_mem
    have hdvd_all : k_odd ∣ Module.finrank F E := by
      rw [← Nat.prod_primeFactors_of_squarefree hk_odd_sq]
      exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hdvd_p
    exact le_antisymm hle (Nat.le_of_dvd Module.finrank_pos hdvd_all)
  by_cases h2k : 2 ∣ k
  · have h2k' : 2 ∣ k' := h2_iff.mpr h2k
    have hk_odd_eq : k_odd = k' / 2 := by simp [k_odd, h2k']
    have hγ_eq : γ = β ^ 2 := by simp [γ, h2k']
    have hEL_top : IntermediateField.adjoin E ({β} : Set L) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hle : IntermediateField.adjoin F ({β} : Set L) ≤
          (IntermediateField.adjoin E ({β} : Set L)).restrictScalars F := by
        rw [IntermediateField.adjoin_le_iff]
        intro r hr
        rw [Set.mem_singleton_iff] at hr
        rw [hr]
        change β ∈ IntermediateField.adjoin E ({β} : Set L)
        exact IntermediateField.mem_adjoin_simple_self E β
      have hx : x ∈ IntermediateField.adjoin F ({β} : Set L) := by
        rw [hβ_top]; trivial
      exact hle hx
    let γE : E := ⟨γ, IntermediateField.mem_adjoin_simple_self F γ⟩
    have hβ_sq : β ^ 2 = algebraMap E L γE := hγ_eq.symm
    have hEL_fr : Module.finrank E L = if (∃ r : E, r ^ 2 = γE) then 1 else 2 :=
      finrank_eq_one_or_two_of_sq_mem hβ_sq hEL_top
    have hiff_sq : (∃ r : E, r ^ 2 = γE) ↔ b₀ ≡ 1 [ZMOD 4] ∧ b₀.natAbs ∣ k := by
      rw [← exists_sq_eq_in_cyclotomic_iff hk_sq (F := F) hb₀_sq hb₀0]
      constructor
      · rintro ⟨r, hr⟩
        have hr_pow : (r ^ k_odd) ^ 2 = (b : E) := by
          apply Subtype.ext
          change (r.1 ^ k_odd) ^ 2 = (b : L)
          have h1 : r.1 ^ 2 = γ := congrArg Subtype.val hr
          rw [← pow_mul, mul_comm, pow_mul, h1, hγ_pow]
        have hsq_E : ((r ^ k_odd) / (c : E)) ^ 2 = (b₀ : E) := by
          have hcE : (c : E) ≠ 0 := by
            intro h0
            have hL0 : (c : L) = 0 := by
              simpa using congrArg Subtype.val h0
            exact hc0 (Int.cast_eq_zero.mp hL0)
          rw [div_pow, hr_pow]
          have hbc : (b : E) = (b₀ : E) * (c : E) ^ 2 := by exact_mod_cast hb_sq
          rw [hbc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hcE)]
        have hodd_E : Odd (Module.finrank F E) := hE_fin.symm ▸ hk_odd_odd
        exact exists_sq_eq_of_odd_finrank hodd_E ⟨(r ^ k_odd) / (c : E), by simpa using hsq_E⟩
      · rintro ⟨y, hy⟩
        have hyc : ((y : F) * (c : F)) ^ 2 = (b : F) := by
          rw [mul_pow, hy]
          exact_mod_cast hb_sq.symm
        rcases hk_odd_odd with ⟨t, ht⟩
        have hγ0 : γ ≠ 0 := by
          intro h0
          rw [h0, zero_pow hk_odd_sq.ne_zero] at hγ_pow
          exact hb0 (Int.cast_eq_zero.mp hγ_pow.symm)
        have hγE0 : γE ≠ 0 := fun h => hγ0 (congrArg Subtype.val h)
        let ycE : E := algebraMap F E (y * (c : F))
        refine ⟨ycE / γE ^ t, ?_⟩
        rw [div_pow, ← pow_mul]
        have hnum : ycE ^ 2 = (b : E) := by
          apply Subtype.ext
          change (algebraMap F L (y * (c : F))) ^ 2 = (b : L)
          rw [← map_pow, hyc]
          simp
        have hden : γE ^ (2 * t) * γE = (b : E) := by
          apply Subtype.ext
          change γ ^ (2 * t) * γ = (b : L)
          rw [← pow_succ, ← ht, hγ_pow]
        rw [hnum, ← hden, mul_comm t 2, mul_div_cancel_left₀ _ (pow_ne_zero (2 * t) hγE0)]
    have htower : Module.finrank F L = Module.finrank F E * Module.finrank E L :=
      (Module.finrank_mul_finrank F E L).symm
    rw [htower, hE_fin, hEL_fr, hk_odd_eq]
    simp only [h2k, true_and]
    by_cases hcond : b₀ ≡ 1 [ZMOD 4] ∧ b₀.natAbs ∣ k
    · have hex : ∃ r : E, r ^ 2 = γE := hiff_sq.mpr hcond
      simp [hcond, hex]
    · have hnex : ¬∃ r : E, r ^ 2 = γE := fun h => hcond (hiff_sq.mp h)
      simp only [hcond, hnex, ↓reduceIte]
      exact Nat.div_mul_cancel h2k'
  · have h2k' : ¬(2 ∣ k') := fun h => h2k (h2_iff.mp h)
    have hE_eq_top : E = ⊤ := by
      have : γ = β := by simp [γ, h2k']
      rw [← hβ_top]
      simp [E, this]
    have hfr_eq : Module.finrank F L = Module.finrank F E := by
      rw [hE_eq_top]
      exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq.symm
    rw [hfr_eq, hE_fin]
    simp [k_odd, h2k, h2k']

/-- **Exact Kummer degree formula** for every `a = b^m` (`m` odd, `b` not a `p`-th power for any
prime `p`, `b = b₀ * c^2`, `b₀` squarefree) and every squarefree `k ≥ 1`. -/
theorem kummerDeg_eq_of_pow_form {a b b₀ c : ℤ} {m k : ℕ}
    (ha : a = b ^ m) (hm_odd : Odd m)
    (hb_nsq : ¬IsSquare b) (hb_nodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ r : ℤ, r ^ p ≠ b)
    (hb_sq : b = b₀ * c ^ 2) (hb₀_sq : Squarefree b₀)
    (hk : Squarefree k) :
    kummerDeg a k =
      if 2 ∣ k ∧ b₀ ≡ 1 [ZMOD 4] ∧ b₀.natAbs ∣ k then
        k.totient * (k / Nat.gcd k m) / 2
      else
        k.totient * (k / Nat.gcd k m) := by
  have hb0 : b ≠ 0 := fun h => hb_nsq ⟨0, by simp [h]⟩
  have ha0 : a ≠ 0 := by rw [ha]; exact pow_ne_zero m hb0
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk.ne_zero
  set L := (X ^ k - C (a : ℚ)).SplittingField
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  obtain ⟨ζ, α, hζ, hα_pow, htop⟩ := exists_primRoot_and_root_in_splittingField ha0 hk_pos
  set F := IntermediateField.adjoin ℚ ({ζ} : Set L)
  have : IsCyclotomicExtension {k} ℚ F := isCyclotomic_adjoin_primRoot hk_pos hζ
  have hF_fr : Module.finrank ℚ F = k.totient := finrank_adjoin_primRoot hk_pos hζ
  have hFα_top : IntermediateField.adjoin F ({α} : Set L) = ⊤ := adjoin_eq_top_over_base htop
  set g := Nat.gcd k m
  set k' := k / g
  set m' := m / g
  have hgk' : g * k' = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)
  have hgm' : g * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hk_pos
  have hcop : k'.Coprime m' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hk.ne_zero] at hα_pow
    exact ha0 (Int.cast_eq_zero.mp hα_pow.symm)
  have hbL0 : (b : L) ≠ 0 := Int.cast_ne_zero.mpr hb0
  have haL : (a : L) = (b : L) ^ m := by exact_mod_cast ha
  have hω_pow : (α ^ k' / (b : L) ^ m') ^ g = 1 := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k' g, hgk', mul_comm m' g, hgm', hα_pow, haL,
      div_self (pow_ne_zero m hbL0)]
  have hω_kpow : (α ^ k' / (b : L) ^ m') ^ k = 1 := by
    have hpow_k : ∀ z : L, z ^ k = (z ^ g) ^ k' := fun z => by rw [← pow_mul, hgk']
    rw [hpow_k, hω_pow, one_pow]
  have : NeZero k := ⟨hk.ne_zero⟩
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hω_kpow
  have hk'_dvd_j : k' ∣ j := by
    have h1 : ζ ^ (j * g) = 1 := by rw [pow_mul, hj, hω_pow]
    have h2 : k ∣ j * g := hζ.dvd_of_pow_eq_one _ h1
    rw [← hgk', mul_comm g k'] at h2
    exact (mul_dvd_mul_iff_right hg_pos.ne').mp h2
  obtain ⟨r, hr⟩ := hk'_dvd_j
  set α₀ : L := α * (ζ ^ r)⁻¹
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero hk.ne_zero
  have hα₀_pow : α₀ ^ k' = (b : L) ^ m' := by
    simp only [α₀, mul_pow, inv_pow, ← pow_mul]
    rw [mul_comm r k', ← hr, hj, inv_div, mul_div_cancel₀ _ (pow_ne_zero k' hα0)]
  have hα₀_ne0 : α₀ ≠ 0 := mul_ne_zero hα0 (inv_ne_zero (pow_ne_zero r hζ_ne0))
  have hFα₀_top : IntermediateField.adjoin F ({α₀} : Set L) = ⊤ := by
    rw [eq_top_iff, ← hFα_top, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have hζF : ζ ^ r ∈ F := pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) r
    have hα_eq : α = α₀ * (algebraMap F L ⟨ζ ^ r, hζF⟩) := by
      simp [α₀, inv_mul_cancel_right₀ (pow_ne_zero r hζ_ne0)]
    rw [hα_eq]
    exact mul_mem (IntermediateField.mem_adjoin_simple_self F α₀)
      (IntermediateField.algebraMap_mem _ _)
  let u : ℤ := Nat.gcdB k' m'
  let v : ℤ := Nat.gcdA k' m'
  have hbez : v * (k' : ℤ) + u * (m' : ℤ) = 1 := by
    have h1 : (Nat.gcd k' m' : ℤ) = (k' : ℤ) * v + (m' : ℤ) * u := Nat.gcd_eq_gcd_ab k' m'
    rw [hcop.gcd_eq_one, Nat.cast_one] at h1
    linarith
  set β : L := α₀ ^ u * (b : L) ^ v
  have hβ_pow : β ^ k' = (b : L) := by
    have h1 : β ^ (k' : ℤ) = (b : L) := by
      calc (α₀ ^ u * (b : L) ^ v) ^ (k' : ℤ)
          = (α₀ ^ (k' : ℤ)) ^ u * (b : L) ^ (v * (k' : ℤ)) := by
              rw [mul_zpow, ← zpow_mul α₀, mul_comm u (k' : ℤ), zpow_mul α₀, ← zpow_mul (b : L)]
        _ = ((b : L) ^ (m' : ℤ)) ^ u * (b : L) ^ (v * (k' : ℤ)) := by
              rw [zpow_natCast, hα₀_pow, zpow_natCast]
        _ = (b : L) ^ (v * (k' : ℤ) + u * (m' : ℤ)) := by
              rw [← zpow_mul, mul_comm (m' : ℤ) u, ← zpow_add₀ hbL0, add_comm]
        _ = (b : L) := by rw [hbez, zpow_one]
    simpa [zpow_natCast] using h1
  have hβ_m' : β ^ m' = α₀ := by
    have h1 : β ^ (m' : ℤ) = α₀ := by
      calc (α₀ ^ u * (b : L) ^ v) ^ (m' : ℤ)
          = α₀ ^ (u * (m' : ℤ)) * ((b : L) ^ (m' : ℤ)) ^ v := by
              rw [mul_zpow, ← zpow_mul α₀, ← zpow_mul (b : L), mul_comm v (m' : ℤ),
                zpow_mul (b : L)]
        _ = α₀ ^ (u * (m' : ℤ)) * (α₀ ^ (k' : ℤ)) ^ v := by
              rw [zpow_natCast, ← hα₀_pow, zpow_natCast]
        _ = α₀ ^ (v * (k' : ℤ) + u * (m' : ℤ)) := by
              rw [← zpow_mul, mul_comm (k' : ℤ) v, ← zpow_add₀ hα₀_ne0, add_comm]
        _ = α₀ := by rw [hbez, zpow_one]
    simpa [zpow_natCast] using h1
  have hFβ_top : IntermediateField.adjoin F ({β} : Set L) = ⊤ := by
    rw [eq_top_iff, ← hFα₀_top, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, ← hβ_m']
    exact pow_mem (IntermediateField.mem_adjoin_simple_self F β) m'
  have hFL := finrank_kummer_step (F := F) (L := L) hk hm_odd hb_nsq hb_nodd hb_sq hb₀_sq
    hβ_pow hFβ_top
  change Module.finrank ℚ L = _
  rw [← Module.finrank_mul_finrank ℚ F L, hF_fr, hFL]
  split_ifs with hcond
  · have h2k' : 2 ∣ k' := by
      have hg_odd : Odd g := by
        obtain ⟨t, ht⟩ := Nat.gcd_dvd_right k m
        rw [ht] at hm_odd; exact (Nat.odd_mul.mp hm_odd).1
      have h2 := hcond.1
      rw [← hgk'] at h2
      exact (Nat.coprime_two_left.mpr hg_odd).dvd_of_dvd_mul_left h2
    exact (Nat.mul_div_assoc k.totient h2k').symm
  · rfl

/-! ### Part 4: Canonical decomposition of any `a : ℤ` (`¬IsSquare a`, `a ≠ -1`) -/

private lemma squarefreePart_mul_sq (n : ℕ) (hn : n ≠ 0) :
    Squarefree (squarefreePart n) ∧
      ∃ t : ℕ, n = squarefreePart n * t ^ 2 := by
  let t : ℕ := n.factorization.prod fun p e => p ^ (e / 2)
  have hfac_eq : n = squarefreePart n * t ^ 2 := by
    have h1 := (Nat.prod_factorization_pow_eq_self hn).symm
    conv_lhs => rw [h1]
    unfold squarefreePart
    dsimp only [t, Finsupp.prod]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, ← pow_add, Nat.mod_add_div' (n.factorization p) 2]
  have hsq : Squarefree (squarefreePart n) := by
    unfold squarefreePart
    dsimp only [Finsupp.prod]
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        Squarefree (∏ p ∈ S, p ^ (n.factorization p % 2)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert p S hpS ih =>
        intro hS
        rw [Finset.prod_insert hpS]
        have hpp : p.Prime := hS p (Finset.mem_insert_self p S)
        have hSsq := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
        have hcop : (p ^ (n.factorization p % 2)).Coprime
            (∏ q ∈ S, q ^ (n.factorization q % 2)) := by
          refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun q hq => ?_)
          refine Nat.Coprime.pow_right _ ?_
          have hqp : q.Prime := hS q (Finset.mem_insert_of_mem hq)
          exact hpp.coprime_iff_not_dvd.mpr fun h =>
            hpS ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp h ▸ hq)
        have hpsq : Squarefree (p ^ (n.factorization p % 2)) := by
          have hlt : n.factorization p % 2 < 2 := Nat.mod_lt _ (by norm_num)
          interval_cases (n.factorization p % 2)
          · simp
          · simpa using hpp.squarefree
        exact Nat.squarefree_mul_iff.mpr ⟨hcop, hpsq, hSsq⟩
    exact haux n.factorization.support fun p hp =>
      Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hp)
  exact ⟨hsq, t, hfac_eq⟩

private lemma exists_canonical_pow_form {a : ℤ} (ha : ¬IsSquare a) (ha' : a ≠ -1) :
    ∃ (b b₀ c : ℤ) (m : ℕ),
      a = b ^ m ∧ Odd m ∧ 1 ≤ m ∧
      ¬IsSquare b ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ r : ℤ, r ^ p ≠ b) ∧
      b = b₀ * c ^ 2 ∧ Squarefree b₀ ∧ b₀ ≠ 0 ∧ b₀ ≠ 1 := by
  classical
  have ha0 : a ≠ 0 := fun h => ha ⟨0, by simp [h]⟩
  have ha1 : a ≠ 1 := fun h => ha ⟨1, by simp [h]⟩
  have ha_abs : 2 ≤ a.natAbs := by omega
  set S := (Finset.Icc 1 a.natAbs).filter fun m => Odd m ∧ ∃ b : ℤ, a = b ^ m
  have h1S : 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, odd_one, a, (pow_one a).symm⟩
  set m := S.max' ⟨1, h1S⟩
  have hmS : m ∈ S := Finset.max'_mem S ⟨1, h1S⟩
  rcases Finset.mem_filter.mp hmS with ⟨hmI, hm_odd, b, ha_eq⟩
  have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
  have hb_nsq : ¬IsSquare b := by
    rintro ⟨r, rfl⟩
    exact ha ⟨r ^ m, by rw [ha_eq, mul_pow]⟩
  have hb_nodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ r : ℤ, r ^ p ≠ b := by
    intro p hp hp2 r hr
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hpm_odd : Odd (p * m) := hp_odd.mul hm_odd
    have ha_pm : a = r ^ (p * m) := by rw [ha_eq, ← hr, ← pow_mul]
    have hr_abs : 2 ≤ r.natAbs := by
      by_contra hlt; push Not at hlt
      have hcases : r = 0 ∨ r = 1 ∨ r = -1 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [zero_pow (mul_ne_zero hp.ne_zero (by omega))] at ha_pm; exact ha0 ha_pm
      · rw [one_pow] at ha_pm; exact ha1 ha_pm
      · rw [hpm_odd.neg_one_pow] at ha_pm; exact ha' ha_pm
    have hpm_le : p * m ≤ a.natAbs := by
      have h1 : p * m < 2 ^ (p * m) := Nat.lt_two_pow_self
      have h2 : 2 ^ (p * m) ≤ r.natAbs ^ (p * m) := Nat.pow_le_pow_left hr_abs (p * m)
      have h3 : r.natAbs ^ (p * m) = a.natAbs := by rw [ha_pm, Int.natAbs_pow]
      omega
    have hpm_S : p * m ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hp.two_le], hpm_le⟩, hpm_odd, r, ha_pm⟩
    have hle_m : p * m ≤ m := Finset.le_max' S (p * m) hpm_S
    have := hp.two_le
    nlinarith
  have hb0 : b ≠ 0 := fun h => hb_nsq ⟨0, by simp [h]⟩
  obtain ⟨hs_sq, t, hbt⟩ := squarefreePart_mul_sq b.natAbs (Int.natAbs_ne_zero.mpr hb0)
  let b₀ : ℤ := if 0 ≤ b then (squarefreePart b.natAbs : ℤ) else -(squarefreePart b.natAbs : ℤ)
  let c : ℤ := (t : ℤ)
  have hb_eq : b = b₀ * c ^ 2 := by
    dsimp only [b₀, c]
    have hbtZ : (b.natAbs : ℤ) = (squarefreePart b.natAbs : ℤ) * (t : ℤ) ^ 2 := by
      exact_mod_cast hbt
    split_ifs with hbn
    · have h1 : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hbn
      linarith
    · have h1 : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos (by omega)
      linarith
  have hb₀_sq : Squarefree b₀ := by
    rw [← Int.squarefree_natAbs]
    dsimp only [b₀]
    split_ifs <;> simpa using hs_sq
  have hb₀0 : b₀ ≠ 0 := fun h => hb0 (by simp [hb_eq, h])
  have hb₀1 : b₀ ≠ 1 := fun h => hb_nsq ⟨c, by rw [hb_eq, h, one_mul, sq]⟩
  exact ⟨b, b₀, c, m, ha_eq, hm_odd, hm_pos, hb_nsq, hb_nodd, hb_eq, hb₀_sq, hb₀0, hb₀1⟩

/-- **Hooley H1 degree lower bound**: for every `a : ℤ` with `¬IsSquare a` and `a ≠ -1`, there
exists `c > 0` such that `c * k * φ(k) ≤ kummerDeg a k` for all squarefree `k`. -/
theorem kummerDeg_ge_of_not_isSquare_ne_neg_one {a : ℤ} (ha : ¬IsSquare a) (ha' : a ≠ -1) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, Squarefree k →
      c * (k : ℝ) * (Nat.totient k : ℝ) ≤ (kummerDeg a k : ℝ) := by
  obtain ⟨b, b₀, d, m, ha_eq, hm_odd, hm_pos, hb_nsq, hb_nodd, hb_sq, hb₀_sq, -, -⟩ :=
    exists_canonical_pow_form ha ha'
  refine ⟨1 / (2 * (m : ℝ)), by positivity, fun k hk => ?_⟩
  have hdeg := kummerDeg_eq_of_pow_form ha_eq hm_odd hb_nsq hb_nodd hb_sq hb₀_sq hk
  have hg_le : Nat.gcd k m ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k m)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hkg : (k : ℝ) / (m : ℝ) ≤ ((k / Nat.gcd k m : ℕ) : ℝ) := by
    have hmul : (k / Nat.gcd k m) * Nat.gcd k m = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k m)
    have h1 : (k : ℝ) = ((k / Nat.gcd k m : ℕ) : ℝ) * (Nat.gcd k m : ℝ) := by
      exact_mod_cast hmul.symm
    have hg_leR : (Nat.gcd k m : ℝ) ≤ (m : ℝ) := by exact_mod_cast hg_le
    rw [div_le_iff₀ hmR, h1]
    exact mul_le_mul_of_nonneg_left hg_leR (Nat.cast_nonneg _)
  rw [hdeg]
  split_ifs with hcond
  · have h2k' : 2 ∣ k / Nat.gcd k m := by
      have hg_odd : Odd (Nat.gcd k m) := by
        obtain ⟨t, ht⟩ := Nat.gcd_dvd_right k m
        rw [ht] at hm_odd; exact (Nat.odd_mul.mp hm_odd).1
      have h2 := hcond.1
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)] at h2
      exact (Nat.coprime_two_left.mpr hg_odd).dvd_of_dvd_mul_left h2
    have h2div : 2 ∣ k.totient * (k / Nat.gcd k m) := dvd_mul_of_dvd_right h2k' _
    have hcast : ((k.totient * (k / Nat.gcd k m) / 2 : ℕ) : ℝ) =
        (k.totient : ℝ) * ((k / Nat.gcd k m : ℕ) : ℝ) / 2 := by
      have hmul2 : (k.totient * (k / Nat.gcd k m) / 2) * 2 = k.totient * (k / Nat.gcd k m) :=
        Nat.div_mul_cancel h2div
      have hR : ((k.totient * (k / Nat.gcd k m) / 2 : ℕ) : ℝ) * 2 =
          (k.totient : ℝ) * ((k / Nat.gcd k m : ℕ) : ℝ) := by exact_mod_cast hmul2
      linarith
    rw [hcast]
    have h1 := mul_le_mul_of_nonneg_left hkg (show 0 ≤ (k.totient : ℝ) / 2 by positivity)
    linarith [show 1 / (2 * (m : ℝ)) * (k : ℝ) * (k.totient : ℝ) =
        (k.totient : ℝ) / 2 * ((k : ℝ) / (m : ℝ)) by ring,
      show (k.totient : ℝ) / 2 * ((k / Nat.gcd k m : ℕ) : ℝ) =
        (k.totient : ℝ) * ((k / Nat.gcd k m : ℕ) : ℝ) / 2 by ring]
  · rw [Nat.cast_mul]
    have h1 := mul_le_mul_of_nonneg_left hkg (show 0 ≤ (k.totient : ℝ) by positivity)
    have h2 : (1 / (2 * (m : ℝ))) * (k : ℝ) * (k.totient : ℝ) ≤
        (k.totient : ℝ) * ((k : ℝ) / (m : ℝ)) := by
      have : (k.totient : ℝ) * ((k : ℝ) / (m : ℝ)) -
          1 / (2 * (m : ℝ)) * (k : ℝ) * (k.totient : ℝ) =
          1 / (2 * (m : ℝ)) * (k : ℝ) * (k.totient : ℝ) := by ring
      have hnn : 0 ≤ 1 / (2 * (m : ℝ)) * (k : ℝ) * (k.totient : ℝ) := by positivity
      linarith
    linarith

/-! ### Part 5: Euler-product identity and exact Artin density evaluations -/

private lemma nat_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi))

private lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs hga

private lemma real_prod_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using real_prod_le_prod (g := fun _ => (1 : ℝ)) hf0 hf1

private lemma prod_one_add_eq_sum_divisors {f : ℕ → ℝ} (h1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, Squarefree (m * n) → f (m * n) = f m * f n)
    (S : Finset Nat.Primes) :
    (∏ p ∈ S, (1 + f (p : ℕ))) = ∑ k ∈ (∏ p ∈ S, (p : ℕ)).divisors, f k := by
  classical
  have hsq : ∀ T : Finset Nat.Primes, Squarefree (∏ p ∈ T, (p : ℕ)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hpT ih =>
      rw [Finset.prod_insert hpT]
      have hcop : (p : ℕ).Coprime (∏ q ∈ T, (q : ℕ)) := by
        refine p.2.coprime_iff_not_dvd.mpr fun hdvd => ?_
        obtain ⟨q, hqT, hpq⟩ :=
          (p.2.prime.dvd_finsetProd_iff (fun r : Nat.Primes => (r : ℕ))).mp hdvd
        exact hpT ((Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp hpq)) ▸ hqT)
      exact Nat.squarefree_mul_iff.mpr ⟨hcop, p.2.squarefree, ih⟩
  induction S using Finset.induction_on with
  | empty => simp [h1]
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, ih]
    set P := ∏ q ∈ S, (q : ℕ)
    have hP_sq : Squarefree P := hsq S
    have hpP_sq : Squarefree ((p : ℕ) * P) := by
      have := hsq (insert p S); rwa [Finset.prod_insert hpS] at this
    have hcop : (p : ℕ).Coprime P := (Nat.squarefree_mul_iff.mp hpP_sq).1
    have hdiv_eq : ((p : ℕ) * P).divisors = P.divisors ∪ P.divisors.image ((p : ℕ) * ·) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hd, _⟩
        by_cases hpd : (p : ℕ) ∣ d
        · right
          obtain ⟨r, rfl⟩ := hpd
          exact ⟨r, ⟨(mul_dvd_mul_iff_left p.2.ne_zero).mp hd, hP_sq.ne_zero⟩, rfl⟩
        · left
          have hcop_pd : (p : ℕ).Coprime d := p.2.coprime_iff_not_dvd.mpr hpd
          exact ⟨hcop_pd.symm.dvd_of_dvd_mul_left hd, hP_sq.ne_zero⟩
      · rintro (⟨hd, _⟩ | ⟨r, ⟨hr, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hd (p : ℕ), hpP_sq.ne_zero⟩
        · exact ⟨mul_dvd_mul_left (p : ℕ) hr, hpP_sq.ne_zero⟩
    have hdisj : Disjoint P.divisors (P.divisors.image ((p : ℕ) * ·)) := by
      rw [Finset.disjoint_left]
      intro d hdP hdim
      rcases Finset.mem_image.mp hdim with ⟨r, -, rfl⟩
      have hp_dvd_P : (p : ℕ) ∣ P :=
        dvd_trans (dvd_mul_right (p : ℕ) r) (Nat.dvd_of_mem_divisors hdP)
      exact (p.2.coprime_iff_not_dvd.mp hcop) hp_dvd_P
    rw [hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ p.2.ne_zero h), add_mul, one_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrP : r ∣ P := Nat.dvd_of_mem_divisors hr
    have hsq_pr : Squarefree ((p : ℕ) * r) :=
      hpP_sq.squarefree_of_dvd (mul_dvd_mul_left (p : ℕ) hrP)
    exact (hmul (p : ℕ) r hsq_pr).symm

private def mkPrime (p : ℕ) (hp : p.Prime) : Nat.Primes := ⟨p, hp⟩

private lemma hasProd_one_add_of_multiplicative {f : ℕ → ℝ} (h1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, Squarefree (m * n) → f (m * n) = f m * f n)
    (hsum : Summable (fun k : ℕ => if Squarefree k then |f k| else 0)) :
    HasProd (fun p : Nat.Primes => 1 + f (p : ℕ))
      (∑' k : ℕ, if Squarefree k then f k else 0) := by
  classical
  let g : ℕ → ℝ := fun k => if Squarefree k then f k else 0
  have hg_norm : Summable (fun k : ℕ => ‖g k‖) := by
    refine hsum.congr fun k => ?_
    by_cases hk : Squarefree k <;> simp [g, hk]
  have hg_sum : Summable g := hg_norm.of_norm
  change Tendsto (fun S : Finset Nat.Primes => ∏ p ∈ S, (1 + f (p : ℕ))) atTop
    (𝓝 (∑' k : ℕ, if Squarefree k then f k else 0))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hg_norm.hasSum.tendsto_sum_nat) (ε / 2) (by linarith)
  let S₀ : Finset Nat.Primes :=
    ((Finset.range N).filter Nat.Prime).attach.image fun p =>
      mkPrime p.1 (Finset.mem_filter.mp p.2).2
  refine ⟨S₀, fun S hS => ?_⟩
  rw [Real.dist_eq, prod_one_add_eq_sum_divisors h1 hmul S]
  set P := ∏ p ∈ S, (p : ℕ)
  have hP_sq : Squarefree P := by
    have haux : ∀ T : Finset Nat.Primes, Squarefree (∏ p ∈ T, (p : ℕ)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p T hpT ih =>
        rw [Finset.prod_insert hpT]
        have hcop : (p : ℕ).Coprime (∏ q ∈ T, (q : ℕ)) := by
          refine p.2.coprime_iff_not_dvd.mpr fun hdvd => ?_
          obtain ⟨q, hqT, hpq⟩ :=
            (p.2.prime.dvd_finsetProd_iff (fun r : Nat.Primes => (r : ℕ))).mp hdvd
          exact hpT ((Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp hpq)) ▸ hqT)
        exact Nat.squarefree_mul_iff.mpr ⟨hcop, p.2.squarefree, ih⟩
    exact haux S
  have hsum_eq : (∑ k ∈ P.divisors, f k) = ∑ k ∈ P.divisors ∪ Finset.range N, g k := by
    have h1' : (∑ k ∈ P.divisors, f k) = ∑ k ∈ P.divisors, g k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hksq : Squarefree k := hP_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hk)
      simp [g, hksq]
    rw [h1']
    refine Finset.sum_subset Finset.subset_union_left fun k hk hnot => ?_
    have hkN : k < N := Finset.mem_range.mp ((Finset.mem_union.mp hk).resolve_left hnot)
    by_cases hksq : Squarefree k
    · exfalso
      apply hnot
      rw [Nat.mem_divisors]
      refine ⟨?_, hP_sq.ne_zero⟩
      rw [← Nat.prod_primeFactors_of_squarefree hksq]
      refine Finset.prod_primes_dvd P (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime)
        fun q hq => ?_
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqk : q ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hksq.ne_zero)
        (Nat.dvd_of_mem_primeFactors hq)
      have hqS₀ : mkPrime q hqp ∈ S₀ :=
        Finset.mem_image.mpr
          ⟨⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp⟩⟩,
            Finset.mem_attach _ _, rfl⟩
      exact Finset.dvd_prod_of_mem (fun r : Nat.Primes => (r : ℕ)) (hS hqS₀)
    · simp [g, hksq]
  rw [hsum_eq]
  set U := P.divisors ∪ Finset.range N
  have hsub : Finset.range N ⊆ U := Finset.subset_union_right
  have hdiff_s : |∑ k ∈ U, g k - ∑ k ∈ Finset.range N, g k| ≤
      (∑' k, ‖g k‖) - ∑ k ∈ Finset.range N, ‖g k‖ := by
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    have h1' : |∑ k ∈ U \ Finset.range N, g k| ≤ ∑ k ∈ U \ Finset.range N, ‖g k‖ :=
      Finset.abs_sum_le_sum_abs _ _
    have h2' : ∑ k ∈ U \ Finset.range N, ‖g k‖ + ∑ k ∈ Finset.range N, ‖g k‖ ≤ ∑' k, ‖g k‖ := by
      rw [Finset.sum_sdiff hsub]
      exact hg_norm.sum_le_tsum U (fun _ _ => norm_nonneg _)
    linarith
  have htsum_N : |∑ k ∈ Finset.range N, g k - ∑' k, g k| ≤
      (∑' k, ‖g k‖) - ∑ k ∈ Finset.range N, ‖g k‖ := by
    have h1' := hg_sum.sum_add_tsum_nat_add N
    have h2' := hg_norm.sum_add_tsum_nat_add N
    have h3' : |∑' k, g (k + N)| ≤ ∑' k, ‖g (k + N)‖ := by
      simpa [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (hg_norm.comp_injective (add_left_injective N))
    have heq : ∑ k ∈ Finset.range N, g k - ∑' k, g k = -(∑' k, g (k + N)) := by linarith
    rw [heq, abs_neg]
    linarith
  have hnorm_lt : (∑' k, ‖g k‖) - ∑ k ∈ Finset.range N, ‖g k‖ < ε / 2 := by
    have hN' : |(∑ k ∈ Finset.range N, ‖g k‖) - ∑' k, ‖g k‖| < ε / 2 := by
      simpa [Real.dist_eq] using hN N le_rfl
    have hge : ∑ k ∈ Finset.range N, ‖g k‖ ≤ ∑' k, ‖g k‖ :=
      hg_norm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
    rw [abs_of_nonpos (by linarith)] at hN'
    linarith
  have htri : |∑ k ∈ U, g k - ∑' k, g k| ≤
      |∑ k ∈ U, g k - ∑ k ∈ Finset.range N, g k| + |∑ k ∈ Finset.range N, g k - ∑' k, g k| := by
    have heq : ∑ k ∈ U, g k - ∑' k, g k =
        (∑ k ∈ U, g k - ∑ k ∈ Finset.range N, g k) + (∑ k ∈ Finset.range N, g k - ∑' k, g k) := by
      ring
    rw [heq]
    exact abs_add_le _ _
  linarith

private noncomputable def fBase (m k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) / ((k.totient : ℝ) * ((k / Nat.gcd k m : ℕ) : ℝ))

private lemma fBase_one (m : ℕ) : fBase m 1 = 1 := by
  simp [fBase]

private lemma fBase_mul {m a b : ℕ} (hsq : Squarefree (a * b)) :
    fBase m (a * b) = fBase m a * fBase m b := by
  have hcop : a.Coprime b := (Nat.squarefree_mul_iff.mp hsq).1
  have hmu : (ArithmeticFunction.moebius (a * b) : ℝ) =
      (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) := by
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have htot : ((a * b).totient : ℝ) = (a.totient : ℝ) * (b.totient : ℝ) := by
    exact_mod_cast Nat.totient_mul hcop
  have hgcd : Nat.gcd (a * b) m = Nat.gcd a m * Nat.gcd b m := by
    rw [Nat.gcd_comm, Nat.gcd_comm a, Nat.gcd_comm b]
    exact hcop.gcd_mul m
  have hdiv : (a * b) / Nat.gcd (a * b) m = (a / Nat.gcd a m) * (b / Nat.gcd b m) := by
    have ha0 : Nat.gcd a m ≠ 0 := by
      have ha_ne : a ≠ 0 := (Nat.squarefree_mul_iff.mp hsq).2.1.ne_zero
      exact (Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero ha_ne)).ne'
    have hb0 : Nat.gcd b m ≠ 0 := by
      have hb_ne : b ≠ 0 := (Nat.squarefree_mul_iff.mp hsq).2.2.ne_zero
      exact (Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hb_ne)).ne'
    have hmul_eq : ((a / Nat.gcd a m) * (b / Nat.gcd b m)) * (Nat.gcd a m * Nat.gcd b m) =
        a * b := by
      calc ((a / Nat.gcd a m) * (b / Nat.gcd b m)) * (Nat.gcd a m * Nat.gcd b m)
          = ((a / Nat.gcd a m) * Nat.gcd a m) * ((b / Nat.gcd b m) * Nat.gcd b m) := by ring
        _ = a * b := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a m),
            Nat.div_mul_cancel (Nat.gcd_dvd_left b m)]
    rw [hgcd]
    exact Nat.div_eq_of_eq_mul_left (Nat.mul_pos (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0))
      hmul_eq.symm
  unfold fBase
  rw [hmu, htot, hdiv, Nat.cast_mul]
  ring

private lemma fBase_prime {m p : ℕ} (hp : p.Prime) :
    fBase m p = if p ∣ m then -(1 / ((p : ℝ) - 1)) else -(1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have htot : (p.totient : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hmu : (ArithmeticFunction.moebius p : ℝ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime hp]; simp
  unfold fBase
  rw [htot, hmu]
  split_ifs with hpm
  · have hgcd : Nat.gcd p m = p := Nat.gcd_eq_left hpm
    rw [hgcd, Nat.div_self hp.pos, Nat.cast_one]
    ring
  · have hgcd : Nat.gcd p m = 1 := hp.coprime_iff_not_dvd.mpr hpm
    rw [hgcd, Nat.div_one]
    ring

private lemma summable_abs_fBase {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun k : ℕ => if Squarefree k then |fBase m k| else 0) := by
  have hbase : Summable (fun k : ℕ => ((m : ℝ) * Real.sqrt 2) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_) hbase
  by_cases hk : Squarefree k
  · simp only [hk, ↓reduceIte, fBase, abs_div]
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk.ne_zero
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have htot_pos : (0 : ℝ) < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk1
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hkg : (k : ℝ) / (m : ℝ) ≤ ((k / Nat.gcd k m : ℕ) : ℝ) := by
      have hmul : (k / Nat.gcd k m) * Nat.gcd k m = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k m)
      have h1 : (k : ℝ) = ((k / Nat.gcd k m : ℕ) : ℝ) * (Nat.gcd k m : ℝ) := by
        exact_mod_cast hmul.symm
      have hg_le : (Nat.gcd k m : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k m)
      rw [div_le_iff₀ hmR, h1]
      exact mul_le_mul_of_nonneg_left hg_le (Nat.cast_nonneg _)
    have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
    have hsq2 : (k : ℝ) ≤ 2 * (k.totient : ℝ) ^ 2 := by
      have hnat : k ≤ 2 * k.totient ^ 2 := by
        have htot_p : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
            (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := fun S => by
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert p S hpS ih =>
            intro hS
            rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
            have hpp : p.Prime := hS p (Finset.mem_insert_self p S)
            have hcop : p.Coprime (∏ q ∈ S, q) := by
              refine hpp.coprime_iff_not_dvd.mpr fun hdvd => ?_
              obtain ⟨q, hqS, hpq⟩ := (hpp.prime.dvd_finsetProd_iff id).mp hdvd
              exact hpS ((Nat.prime_dvd_prime_iff_eq hpp
                (hS q (Finset.mem_insert_of_mem hqS))).mp hpq ▸ hqS)
            rw [Nat.totient_mul hcop, Nat.totient_prime hpp,
              ih fun q hq => hS q (Finset.mem_insert_of_mem hq)]
        have haux2 : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
            (∏ p ∈ S, p) ≤ 2 * ∏ p ∈ S, (p - 1) ^ 2 := fun S => by
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert p S hpS ih =>
            intro hS
            have hpp : p.Prime := hS p (Finset.mem_insert_self p S)
            have hih := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
            rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
            by_cases hp2 : p = 2
            · subst hp2
              have hle_S : ∏ q ∈ S, q ≤ ∏ q ∈ S, (q - 1) ^ 2 := by
                refine nat_prod_le_prod fun q hq => ?_
                have hqp := hS q (Finset.mem_insert_of_mem hq)
                have hne : q ≠ 2 := fun h => hpS (h ▸ hq)
                have hq3 : 3 ≤ q := by have := hqp.two_le; omega
                rcases Nat.exists_eq_add_of_le hq3 with ⟨t, rfl⟩
                simp only [show 3 + t - 1 = 2 + t by omega]; nlinarith
              simp only [show 2 - 1 = 1 from rfl, one_pow, one_mul]
              exact Nat.mul_le_mul_left 2 hle_S
            · have hp3 : 3 ≤ p := by have := hpp.two_le; omega
              have hp_sq : p ≤ (p - 1) ^ 2 := by
                rcases Nat.exists_eq_add_of_le hp3 with ⟨t, rfl⟩
                simp only [show 3 + t - 1 = 2 + t by omega]; nlinarith
              calc p * ∏ q ∈ S, q ≤ (p - 1) ^ 2 * (2 * ∏ q ∈ S, (q - 1) ^ 2) :=
                    Nat.mul_le_mul hp_sq hih
                _ = 2 * ((p - 1) ^ 2 * ∏ q ∈ S, (q - 1) ^ 2) := by ring
        have hpf := Nat.prod_primeFactors_of_squarefree hk
        rw [← hpf, htot_p k.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp),
          ← Finset.prod_pow]
        exact haux2 k.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      exact_mod_cast hnat
    have hsqrt_k : Real.sqrt (k : ℝ) / Real.sqrt 2 ≤ (k.totient : ℝ) := by
      rw [← Real.sqrt_div hkR.le, Real.sqrt_le_iff]
      exact ⟨htot_pos.le, by linarith⟩
    have h32 : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hkR, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hden_pos : 0 < (k.totient : ℝ) * ((k / Nat.gcd k m : ℕ) : ℝ) :=
      mul_pos htot_pos (lt_of_lt_of_le (by positivity) hkg)
    have hden_ge : (1 / ((m : ℝ) * Real.sqrt 2)) * (k : ℝ) ^ (3 / 2 : ℝ) ≤
        (k.totient : ℝ) * ((k / Nat.gcd k m : ℕ) : ℝ) := by
      rw [h32]
      calc (1 / ((m : ℝ) * Real.sqrt 2)) * ((k : ℝ) * Real.sqrt (k : ℝ))
          = (Real.sqrt (k : ℝ) / Real.sqrt 2) * ((k : ℝ) / (m : ℝ)) := by ring
        _ ≤ (k.totient : ℝ) * ((k / Nat.gcd k m : ℕ) : ℝ) :=
            mul_le_mul hsqrt_k hkg (by positivity) htot_pos.le
    rw [abs_of_pos hden_pos]
    calc |(ArithmeticFunction.moebius k : ℝ)| / ((k.totient : ℝ) * ((k / Nat.gcd k m : ℕ) : ℝ))
        ≤ 1 / ((k.totient : ℝ) * ((k / Nat.gcd k m : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hmu hden_pos.le
      _ ≤ 1 / ((1 / ((m : ℝ) * Real.sqrt 2)) * (k : ℝ) ^ (3 / 2 : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hden_ge
      _ = (m : ℝ) * Real.sqrt 2 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by field_simp
  · simp only [hk, ↓reduceIte]; positivity

private lemma hasProd_artinConstant :
    HasProd (fun p : Nat.Primes => 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) ArtinConstant := by
  have hhp := hasProd_one_add_of_multiplicative (fBase_one 1) (fun _ _ h => fBase_mul h)
    (summable_abs_fBase (by norm_num))
  have hf_eq : (fun p : Nat.Primes => 1 + fBase 1 (p : ℕ)) =
      (fun p : Nat.Primes => 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    ext p
    rw [fBase_prime p.2]
    have hnot : ¬((p : ℕ) ∣ 1) := fun h => p.2.ne_one (Nat.dvd_one.mp h)
    simp only [hnot, ↓reduceIte]; ring
  rw [hf_eq] at hhp
  rwa [← hhp.tprod_eq] at hhp

/-- Artin's constant is strictly positive. -/
theorem artinConstant_pos : 0 < ArtinConstant := by
  have hhp := hasProd_artinConstant
  have hlog_sum : Summable (fun p : Nat.Primes => 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    have hnat :
        Summable (fun n : ℕ => if 2 ≤ n then (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) else 0) := by
      have hbase : Summable (fun n : ℕ => (4 : ℝ) * ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 4
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
      · split_ifs with hn
        · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          positivity
        · exact le_rfl
      · split_ifs with hn
        · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have h2 : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
          calc (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
              ≤ 2 / ((n : ℝ) ^ 2 / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
            _ = 4 * ((n : ℝ) ^ 2)⁻¹ := by field_simp; ring
        · positivity
    have hcomp := hnat.comp_injective
      (Subtype.val_injective : Function.Injective (fun p : Nat.Primes => (p : ℕ)))
    refine hcomp.congr fun p => ?_
    simp [p.2.two_le]
  set Csum := ∑' p : Nat.Primes, (2 / ((p : ℝ) * ((p : ℝ) - 1)))
  have hge_exp : Real.exp (-Csum) ≤ ArtinConstant := by
    refine ge_of_tendsto hhp (Eventually.of_forall fun S => ?_)
    have hterm : ∀ p ∈ S,
        Real.exp (-(2 / ((p : ℝ) * ((p : ℝ) - 1)))) ≤ 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      intro p _
      set t := 1 / ((p : ℝ) * ((p : ℝ) - 1))
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
      have hden_ge : (2 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      have ht_le : t ≤ 1 / 2 := by
        dsimp only [t]
        exact one_div_le_one_div_of_le (by norm_num) hden_ge
      have h1mt : (1 / 2 : ℝ) ≤ 1 - t := by linarith
      have hexp_ge : 1 / (1 - t) ≤ Real.exp (2 * t) := by
        have h1 : 1 / (1 - t) ≤ 1 + 2 * t := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        exact h1.trans (by linarith [Real.add_one_le_exp (2 * t)])
      have h2t : -(2 / ((p : ℝ) * ((p : ℝ) - 1))) = -(2 * t) := by dsimp only [t]; ring
      rw [h2t, Real.exp_neg]
      have hinv := inv_anti₀ (by positivity : 0 < 1 / (1 - t)) hexp_ge
      simpa using hinv
    have hsum_le : ∑ p ∈ S, (2 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ Csum :=
      hlog_sum.sum_le_tsum S fun p _ => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
    calc Real.exp (-Csum)
        ≤ Real.exp (-(∑ p ∈ S, (2 / ((p : ℝ) * ((p : ℝ) - 1))))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = ∏ p ∈ S, Real.exp (-(2 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          real_prod_le_prod (fun _ _ => (Real.exp_pos _).le) hterm
  exact lt_of_lt_of_le (Real.exp_pos _) hge_exp

private lemma powCorrectionFactor_pos {m : ℕ} (hm_odd : Odd m) : 0 < powCorrectionFactor m := by
  unfold powCorrectionFactor
  refine Finset.prod_pos fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpm := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl; rcases hm_odd with ⟨t, ht⟩; rcases hpm with ⟨r, hr⟩; omega
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpp.two_le; omega)
  have hnum : 0 < (p : ℝ) * ((p : ℝ) - 2) := by nlinarith
  have hden : 0 < (p : ℝ) ^ 2 - (p : ℝ) - 1 := by nlinarith
  exact div_pos hnum hden

private lemma tsum_fBase_eq {m : ℕ} (hm_odd : Odd m) (hm_pos : 1 ≤ m) :
    (∑' k : ℕ, if Squarefree k then fBase m k else 0) =
      ArtinConstant * powCorrectionFactor m := by
  classical
  have hhp1 := hasProd_artinConstant
  have hhpm := hasProd_one_add_of_multiplicative (fBase_one m) (fun _ _ h => fBase_mul h)
    (summable_abs_fBase hm_pos)
  let M : Finset Nat.Primes :=
    m.primeFactors.attach.image fun p => mkPrime p.1 (Nat.prime_of_mem_primeFactors p.2)
  have hmul_lim : Tendsto (fun S : Finset Nat.Primes =>
      (∏ p ∈ S, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))) * powCorrectionFactor m)
      atTop (𝓝 (ArtinConstant * powCorrectionFactor m)) :=
    hhp1.mul_const (powCorrectionFactor m)
  have hcongr : ∀ᶠ S : Finset Nat.Primes in atTop,
      (∏ p ∈ S, (1 + fBase m (p : ℕ))) =
        (∏ p ∈ S, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))) * powCorrectionFactor m := by
    filter_upwards [eventually_ge_atTop M] with S hMS
    have hsplit_m := (Finset.prod_sdiff hMS (f := fun p : Nat.Primes => 1 + fBase m (p : ℕ))).symm
    have hsplit_1 := (Finset.prod_sdiff hMS
      (f := fun p : Nat.Primes => 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))).symm
    rw [hsplit_m, hsplit_1]
    have houtside : (∏ p ∈ S \ M, (1 + fBase m (p : ℕ))) =
        ∏ p ∈ S \ M, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_notM : p ∉ M := (Finset.mem_sdiff.mp hp).2
      have hp_notm : ¬((p : ℕ) ∣ m) := by
        intro hpm
        apply hp_notM
        exact Finset.mem_image.mpr
          ⟨⟨(p : ℕ), Nat.mem_primeFactors.mpr ⟨p.2, hpm, by omega⟩⟩, Finset.mem_attach _ _, rfl⟩
      rw [fBase_prime p.2]
      simp only [hp_notm, ↓reduceIte]
      ring
    have hinside : (∏ p ∈ M, (1 + fBase m (p : ℕ))) =
        (∏ p ∈ M, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))) * powCorrectionFactor m := by
      have hpow_M : powCorrectionFactor m =
          ∏ p ∈ M, (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) ^ 2 - (p : ℝ) - 1) := by
        unfold powCorrectionFactor
        refine Finset.prod_bij (fun p hp => mkPrime p (Nat.prime_of_mem_primeFactors hp))
          (fun p hp => Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun p hp => by
            rcases Finset.mem_image.mp hp with ⟨⟨q, hq⟩, -, hqp⟩
            exact ⟨q, hq, hqp⟩)
          (fun _ _ => rfl)
      rw [hpow_M, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      rcases Finset.mem_image.mp hp with ⟨⟨q, hq⟩, -, hqp⟩
      have hpq : (p : ℕ) = q := (congrArg Subtype.val hqp).symm
      have hpm : (p : ℕ) ∣ m := hpq ▸ Nat.dvd_of_mem_primeFactors hq
      have hp2 : (p : ℕ) ≠ 2 := by
        intro h2; rw [h2] at hpm; rcases hm_odd with ⟨t, ht⟩; rcases hpm with ⟨r, hr⟩; omega
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show 3 ≤ (p : ℕ) by have := p.2.two_le; omega)
      have h1 : (p : ℝ) ≠ 0 := by linarith
      have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h3 : (p : ℝ) ^ 2 - (p : ℝ) - 1 ≠ 0 := by nlinarith
      rw [fBase_prime p.2]
      simp only [hpm, ↓reduceIte]
      have hlhs : (1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) =
          ((p : ℝ) ^ 2 - (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp
      rw [hlhs, div_mul_div_comm, mul_comm ((p : ℝ) * ((p : ℝ) - 1)), mul_div_mul_left _ _ h3,
        mul_div_mul_left _ _ h1]
      field_simp; ring
    rw [houtside, hinside]
    ring
  exact tendsto_nhds_unique (hhpm.congr' hcongr) hmul_lim

private lemma hooleyDensity_of_pow_form {a b b₀ c : ℤ} {m : ℕ}
    (ha : a = b ^ m) (hm_odd : Odd m) (hm_pos : 1 ≤ m)
    (hb_nsq : ¬IsSquare b) (hb_nodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ r : ℤ, r ^ p ≠ b)
    (hb_sq : b = b₀ * c ^ 2) (hb₀_sq : Squarefree b₀) :
    hooleyDensity a =
      if b₀ ≡ 1 [ZMOD 4] then
        ArtinConstant * powCorrectionFactor m *
          (1 - (∏ p ∈ (b₀.natAbs.gcd m).primeFactors, 1 / (2 - (p : ℝ))) *
            (∏ p ∈ b₀.natAbs.primeFactors \ m.primeFactors, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)))
      else
        ArtinConstant * powCorrectionFactor m := by
  classical
  have hdeg : ∀ k : ℕ, Squarefree k →
      kummerDeg a k =
        if 2 ∣ k ∧ b₀ ≡ 1 [ZMOD 4] ∧ b₀.natAbs ∣ k then
          k.totient * (k / Nat.gcd k m) / 2
        else
          k.totient * (k / Nat.gcd k m) :=
    fun k hk => kummerDeg_eq_of_pow_form ha hm_odd hb_nsq hb_nodd hb_sq hb₀_sq hk
  by_cases hmod : b₀ ≡ 1 [ZMOD 4]
  · simp only [hmod, ↓reduceIte]
    set D := 2 * b₀.natAbs
    have hb0 : b ≠ 0 := fun h => hb_nsq ⟨0, by simp [h]⟩
    have hb₀0 : b₀ ≠ 0 := fun h => hb0 (by simp [hb_sq, h])
    have hb₀_odd : Odd b₀.natAbs := by
      rw [Int.ModEq] at hmod; rw [Nat.odd_iff]; omega
    have hcop2 : (2 : ℕ).Coprime b₀.natAbs := Nat.coprime_two_left.mpr hb₀_odd
    have hD_sq : Squarefree D :=
      Nat.squarefree_mul_iff.mpr ⟨hcop2, Nat.prime_two.squarefree, Int.squarefree_natAbs.mpr hb₀_sq⟩
    have hterm_split : ∀ k : ℕ,
        (if Squarefree k then (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ) else 0) =
          (if Squarefree k then fBase m k else 0) +
          (if Squarefree k ∧ D ∣ k then fBase m k else 0) := by
      intro k
      by_cases hk : Squarefree k
      · have hDk : D ∣ k ↔ 2 ∣ k ∧ b₀.natAbs ∣ k :=
          ⟨fun h => ⟨dvd_trans (dvd_mul_right 2 _) h, dvd_trans (dvd_mul_left _ 2) h⟩,
            fun h => hcop2.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
        simp only [hk, true_and, ↓reduceIte, hdeg k hk, hmod]
        by_cases hcond : 2 ∣ k ∧ b₀.natAbs ∣ k
        · have hDk' : D ∣ k := hDk.mpr hcond
          have h2k' : 2 ∣ k / Nat.gcd k m := by
            have hg_odd : Odd (Nat.gcd k m) := by
              obtain ⟨t, ht⟩ := Nat.gcd_dvd_right k m
              rw [ht] at hm_odd; exact (Nat.odd_mul.mp hm_odd).1
            have h2 := hcond.1
            rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)] at h2
            exact (Nat.coprime_two_left.mpr hg_odd).dvd_of_dvd_mul_left h2
          have h2div : 2 ∣ k.totient * (k / Nat.gcd k m) := dvd_mul_of_dvd_right h2k' _
          have hcast : ((k.totient * (k / Nat.gcd k m) / 2 : ℕ) : ℝ) =
              (k.totient : ℝ) * ((k / Nat.gcd k m : ℕ) : ℝ) / 2 := by
            have h1 : (k.totient * (k / Nat.gcd k m) / 2) * 2 = k.totient * (k / Nat.gcd k m) :=
              Nat.div_mul_cancel h2div
            have hR : ((k.totient * (k / Nat.gcd k m) / 2 : ℕ) : ℝ) * 2 =
                (k.totient : ℝ) * ((k / Nat.gcd k m : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
          simp only [hcond.1, hcond.2, hDk', and_self, ↓reduceIte, hcast, fBase]
          ring
        · have hDk' : ¬(D ∣ k) := fun h => hcond (hDk.mp h)
          simp only [hcond, hDk', ↓reduceIte, add_zero, Nat.cast_mul, fBase]
      · simp [hk]
    have hsum1 : Summable (fun k : ℕ => if Squarefree k then fBase m k else 0) :=
      (summable_abs_fBase hm_pos).congr (fun k => by split_ifs <;> simp) |>.of_norm
    have hsum2 : Summable (fun k : ℕ => if Squarefree k ∧ D ∣ k then fBase m k else 0) := by
      refine Summable.of_norm_bounded (summable_abs_fBase hm_pos) fun k => ?_
      by_cases hk : Squarefree k
      · by_cases hDk : D ∣ k <;> simp [hk, hDk]
      · simp [hk]
    have hhooley_add : hooleyDensity a =
        (∑' k : ℕ, if Squarefree k then fBase m k else 0) +
        (∑' k : ℕ, if Squarefree k ∧ D ∣ k then fBase m k else 0) := by
      unfold hooleyDensity
      simp_rw [hterm_split]
      exact hsum1.tsum_add hsum2
    -- Factor out `D` from the second sum.
    let g : ℕ → ℝ := fun r => if r.Coprime D then fBase m r else 0
    have hsum_g_abs : Summable (fun r : ℕ => if Squarefree r then |g r| else 0) := by
      refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun r => ?_)
        (summable_abs_fBase hm_pos)
      by_cases hr : Squarefree r
      · simp only [hr, ↓reduceIte]
        dsimp only [g]
        split_ifs
        · exact le_rfl
        · simp [abs_nonneg]
      · simp only [hr, ↓reduceIte, le_rfl]
    have hsecond_eq : (∑' k : ℕ, if Squarefree k ∧ D ∣ k then fBase m k else 0) =
        fBase m D * (∑' r : ℕ, if Squarefree r then g r else 0) := by
      rw [← tsum_mul_left]
      have hinj : Function.Injective (fun r : ℕ => D * r) :=
        fun _ _ h => mul_left_cancel₀ hD_sq.ne_zero h
      have hsupp : Function.support (fun k : ℕ => if Squarefree k ∧ D ∣ k then fBase m k else 0) ⊆
          Set.range (fun r : ℕ => D * r) := by
        intro k hk
        rw [Function.mem_support] at hk
        have hDk : D ∣ k := by
          by_contra h; simp [h] at hk
        rcases hDk with ⟨r, rfl⟩
        exact ⟨r, rfl⟩
      rw [← hinj.tsum_eq hsupp]
      refine tsum_congr fun r => ?_
      by_cases hr : Squarefree r
      · by_cases hcop : r.Coprime D
        · have hDr : Squarefree (D * r) :=
            Nat.squarefree_mul_iff.mpr ⟨hcop.symm, hD_sq, hr⟩
          simp only [hDr, dvd_mul_right, and_self, ↓reduceIte, hr]
          dsimp only [g]
          simp only [eq_true hcop, ↓reduceIte]
          exact fBase_mul hDr
        · have hDr : ¬Squarefree (D * r) := fun h => hcop (Nat.squarefree_mul_iff.mp h).1.symm
          simp [hDr, hr, g, hcop]
      · have hDr : ¬Squarefree (D * r) := fun h => hr (h.squarefree_of_dvd (dvd_mul_left r D))
        simp [hDr, hr]
    -- Compute `∑' r, if Squarefree r then g r else 0` by comparing Euler products.
    have hg1 : g 1 = 1 := by simp [g, fBase_one]
    have hg_mul : ∀ r₁ r₂ : ℕ, Squarefree (r₁ * r₂) → g (r₁ * r₂) = g r₁ * g r₂ := by
      intro r₁ r₂ hsq
      dsimp only [g]
      by_cases h1 : r₁.Coprime D <;> by_cases h2 : r₂.Coprime D
      · have h12 : (r₁ * r₂).Coprime D := h1.mul_left h2
        simp only [eq_true h1, eq_true h2, eq_true h12, ↓reduceIte]
        exact fBase_mul hsq
      · have h12 : ¬(r₁ * r₂).Coprime D := fun h => h2 h.symm.coprime_mul_left_right.symm
        simp only [h2, h12, ↓reduceIte, mul_zero]
      · have h12 : ¬(r₁ * r₂).Coprime D := fun h => h1 h.symm.coprime_mul_right_right.symm
        simp only [h1, h12, ↓reduceIte, zero_mul]
      · have h12 : ¬(r₁ * r₂).Coprime D := fun h => h1 h.symm.coprime_mul_right_right.symm
        simp only [h1, h12, ↓reduceIte, zero_mul]
    have hhpm := hasProd_one_add_of_multiplicative (fBase_one m) (fun _ _ h => fBase_mul h)
      (summable_abs_fBase hm_pos)
    have hhpg := hasProd_one_add_of_multiplicative hg1 hg_mul hsum_g_abs
    let SD : Finset Nat.Primes :=
      D.primeFactors.attach.image fun p => mkPrime p.1 (Nat.prime_of_mem_primeFactors p.2)
    have hprod_rel :
        (∑' k : ℕ, if Squarefree k then fBase m k else 0) =
          (∏ p ∈ D.primeFactors, (1 + fBase m p)) *
            (∑' r : ℕ, if Squarefree r then g r else 0) := by
      have hcongr : ∀ᶠ S : Finset Nat.Primes in atTop,
          (∏ p ∈ S, (1 + fBase m (p : ℕ))) =
            (∏ p ∈ D.primeFactors, (1 + fBase m p)) * (∏ p ∈ S, (1 + g (p : ℕ))) := by
        filter_upwards [eventually_ge_atTop SD] with S hSD
        have h1 := (Finset.prod_sdiff hSD (f := fun p : Nat.Primes => 1 + fBase m (p : ℕ))).symm
        have h2 := (Finset.prod_sdiff hSD (f := fun p : Nat.Primes => 1 + g (p : ℕ))).symm
        rw [h1, h2]
        have hout : (∏ p ∈ S \ SD, (1 + fBase m (p : ℕ))) = ∏ p ∈ S \ SD, (1 + g (p : ℕ)) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp_notSD : p ∉ SD := (Finset.mem_sdiff.mp hp).2
          have hcop_p : (p : ℕ).Coprime D := by
            refine p.2.coprime_iff_not_dvd.mpr fun hpD => hp_notSD ?_
            exact Finset.mem_image.mpr
              ⟨⟨(p : ℕ), Nat.mem_primeFactors.mpr ⟨p.2, hpD, hD_sq.ne_zero⟩⟩,
                Finset.mem_attach _ _, rfl⟩
          simp [g, hcop_p]
        have hin_g : (∏ p ∈ SD, (1 + g (p : ℕ))) = 1 := by
          refine Finset.prod_eq_one fun p hp => ?_
          rcases Finset.mem_image.mp hp with ⟨⟨q, hq⟩, -, hqp⟩
          have hpq : (p : ℕ) = q := (congrArg Subtype.val hqp).symm
          have hnot : ¬(p : ℕ).Coprime D := by
            rw [p.2.coprime_iff_not_dvd, not_not]
            exact hpq ▸ Nat.dvd_of_mem_primeFactors hq
          simp [g, hnot]
        have hin_m : (∏ p ∈ SD, (1 + fBase m (p : ℕ))) =
            ∏ p ∈ D.primeFactors, (1 + fBase m p) := by
          symm
          refine Finset.prod_bij (fun p hp => mkPrime p (Nat.prime_of_mem_primeFactors hp))
            (fun p hp => Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun p hp => by
              rcases Finset.mem_image.mp hp with ⟨⟨q, hq⟩, -, hqp⟩
              exact ⟨q, hq, hqp⟩)
            (fun _ _ => rfl)
        rw [hout, hin_g, hin_m, mul_one, mul_comm]
      exact tendsto_nhds_unique (hhpm.congr' hcongr) (hhpg.const_mul _)
    have hprod_D_ne : (∏ p ∈ D.primeFactors, (1 + fBase m p)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      rw [fBase_prime hpp]
      split_ifs with hpm
      · have hp2 : p ≠ 2 := by
          rintro rfl; rcases hm_odd with ⟨t, ht⟩; rcases hpm with ⟨r, hr⟩; omega
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpp.two_le; omega)
        have h1 : (0 : ℝ) < 1 - 1 / ((p : ℝ) - 1) := by
          rw [sub_pos, div_lt_one (by linarith)]; linarith
        linarith
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have h1 : (0 : ℝ) < 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [sub_pos, div_lt_one (by nlinarith)]; nlinarith
        linarith
    have hfBase_D : fBase m D = ∏ p ∈ D.primeFactors, fBase m p := by
      have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
          fBase m (∏ p ∈ S, p) = ∏ p ∈ S, fBase m p := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp [fBase_one]
        | @insert p S hpS ih =>
          intro hS
          rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
          have hpp := hS p (Finset.mem_insert_self p S)
          have hcop : p.Coprime (∏ q ∈ S, q) := by
            refine hpp.coprime_iff_not_dvd.mpr fun hdvd => ?_
            obtain ⟨q, hqS, hpq⟩ := (hpp.prime.dvd_finsetProd_iff id).mp hdvd
            exact hpS ((Nat.prime_dvd_prime_iff_eq hpp
              (hS q (Finset.mem_insert_of_mem hqS))).mp hpq ▸ hqS)
          have hS_sq : Squarefree (∏ q ∈ S, q) := by
            have h1 : ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime) → Squarefree (∏ r ∈ T, r) := by
              intro T
              induction T using Finset.induction_on with
              | empty => intro _; simp
              | @insert r T hrT iht =>
                intro hT
                rw [Finset.prod_insert hrT]
                have hrp := hT r (Finset.mem_insert_self r T)
                have hcr : r.Coprime (∏ t ∈ T, t) := by
                  refine hrp.coprime_iff_not_dvd.mpr fun hdvd => ?_
                  obtain ⟨t, htT, hrt⟩ := (hrp.prime.dvd_finsetProd_iff id).mp hdvd
                  exact hrT ((Nat.prime_dvd_prime_iff_eq hrp
                    (hT t (Finset.mem_insert_of_mem htT))).mp hrt ▸ htT)
                exact Nat.squarefree_mul_iff.mpr
                  ⟨hcr, hrp.squarefree, iht fun t ht => hT t (Finset.mem_insert_of_mem ht)⟩
            exact h1 S fun q hq => hS q (Finset.mem_insert_of_mem hq)
          rw [fBase_mul (Nat.squarefree_mul_iff.mpr ⟨hcop, hpp.squarefree, hS_sq⟩),
            ih fun q hq => hS q (Finset.mem_insert_of_mem hq)]
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hD_sq]
      exact haux D.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
    have hratio : fBase m D / (∏ p ∈ D.primeFactors, (1 + fBase m p)) =
        -(∏ p ∈ (b₀.natAbs.gcd m).primeFactors, 1 / (2 - (p : ℝ))) *
          (∏ p ∈ b₀.natAbs.primeFactors \ m.primeFactors, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)) := by
      rw [hfBase_D, ← Finset.prod_div_distrib]
      have hD_pf : D.primeFactors = insert 2 b₀.natAbs.primeFactors := by
        ext p
        rw [Nat.mem_primeFactors, Finset.mem_insert, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hpp, hpD, _⟩
          rcases hpp.dvd_mul.mp hpD with h2 | hb'
          · left; exact (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2
          · right; exact ⟨hpp, hb', Int.natAbs_ne_zero.mpr hb₀0⟩
        · rintro (rfl | ⟨hpp, hpb, _⟩)
          · exact ⟨Nat.prime_two, dvd_mul_right 2 _, hD_sq.ne_zero⟩
          · exact ⟨hpp, dvd_mul_of_dvd_right hpb 2, hD_sq.ne_zero⟩
      have h2_not_b₀ : 2 ∉ b₀.natAbs.primeFactors := by
        intro h2
        exact (Nat.prime_two.coprime_iff_not_dvd.mp hcop2) (Nat.dvd_of_mem_primeFactors h2)
      rw [hD_pf, Finset.prod_insert h2_not_b₀]
      have h2_val : fBase m 2 / (1 + fBase m 2) = -1 := by
        have hnot2m : ¬(2 ∣ m) := by rcases hm_odd with ⟨t, ht⟩; omega
        rw [fBase_prime Nat.prime_two]
        simp only [hnot2m, ↓reduceIte]
        norm_num
      rw [h2_val]
      have hpart : b₀.natAbs.primeFactors =
          (b₀.natAbs.gcd m).primeFactors ∪ (b₀.natAbs.primeFactors \ m.primeFactors) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_sdiff, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hpp, hpb, hbne⟩
          by_cases hpm : p ∣ m
          · left; exact ⟨hpp, Nat.dvd_gcd hpb hpm, (Nat.gcd_pos_of_pos_right _ (by omega)).ne'⟩
          · right; exact ⟨⟨hpp, hpb, hbne⟩, fun h => hpm h.2.1⟩
        · rintro (⟨hpp, hpg, _⟩ | ⟨h1, _⟩)
          · exact ⟨hpp, dvd_trans hpg (Nat.gcd_dvd_left _ _), Int.natAbs_ne_zero.mpr hb₀0⟩
          · exact h1
      have hdisj : Disjoint (b₀.natAbs.gcd m).primeFactors
          (b₀.natAbs.primeFactors \ m.primeFactors) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hpm : p ∣ m := dvd_trans (Nat.dvd_of_mem_primeFactors hp1) (Nat.gcd_dvd_right _ _)
        have hpp := Nat.prime_of_mem_primeFactors hp1
        exact (Finset.mem_sdiff.mp hp2).2 (Nat.mem_primeFactors.mpr ⟨hpp, hpm, by omega⟩)
      conv_lhs => rw [hpart, Finset.prod_union hdisj]
      have hfac1 : (∏ p ∈ (b₀.natAbs.gcd m).primeFactors, fBase m p / (1 + fBase m p)) =
          ∏ p ∈ (b₀.natAbs.gcd m).primeFactors, (1 / (2 - (p : ℝ))) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpm : p ∣ m := dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_right _ _)
        have hp2 : p ≠ 2 := by
          rintro rfl; rcases hm_odd with ⟨t, ht⟩; rcases hpm with ⟨r, hr⟩; omega
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpp.two_le; omega)
        have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h2 : 2 - (p : ℝ) ≠ 0 := by linarith
        have h2' : (p : ℝ) - 2 ≠ 0 := by linarith
        rw [fBase_prime hpp]
        simp only [hpm, ↓reduceIte]
        have hden : (1 : ℝ) + -(1 / ((p : ℝ) - 1)) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
          field_simp; ring
        rw [hden, neg_div, div_div_div_cancel_right₀ h1, ← neg_div, div_eq_div_iff h2' h2]
        ring
      have hfac2 : (∏ p ∈ b₀.natAbs.primeFactors \ m.primeFactors, fBase m p / (1 + fBase m p)) =
          ∏ p ∈ b₀.natAbs.primeFactors \ m.primeFactors, (1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
        have hnotm : ¬(p ∣ m) := fun hpm =>
          (Finset.mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr ⟨hpp, hpm, by omega⟩)
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have h1 : (p : ℝ) ≠ 0 := by linarith
        have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h3 : 1 + (p : ℝ) - (p : ℝ) ^ 2 ≠ 0 := by nlinarith
        have h3' : (p : ℝ) ^ 2 - (p : ℝ) - 1 ≠ 0 := by nlinarith
        rw [fBase_prime hpp]
        simp only [hnotm, ↓reduceIte]
        have hden : (1 : ℝ) + -(1 / ((p : ℝ) * ((p : ℝ) - 1))) =
            ((p : ℝ) ^ 2 - (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp; ring
        rw [hden, neg_div, div_div_div_cancel_right₀ (mul_ne_zero h1 h2), ← neg_div,
          div_eq_div_iff h3' h3]
        ring
      rw [hfac1, hfac2]
      ring
    have hsecond_final : (∑' k : ℕ, if Squarefree k ∧ D ∣ k then fBase m k else 0) =
        (∑' k : ℕ, if Squarefree k then fBase m k else 0) *
          (fBase m D / (∏ p ∈ D.primeFactors, (1 + fBase m p))) := by
      rw [hsecond_eq, hprod_rel]
      field_simp
    rw [hhooley_add, hsecond_final, hratio, tsum_fBase_eq hm_odd hm_pos]
    ring
  · simp only [hmod, ↓reduceIte]
    have hterm_eq : ∀ k : ℕ,
        (if Squarefree k then (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ) else 0) =
          if Squarefree k then fBase m k else 0 := by
      intro k
      by_cases hk : Squarefree k
      · simp only [hk, ↓reduceIte, hdeg k hk, hmod, and_false, false_and, Nat.cast_mul, fBase]
      · simp [hk]
    unfold hooleyDensity
    simp_rw [hterm_eq]
    exact tsum_fBase_eq hm_odd hm_pos

/-- **Positivity of Hooley's density** (`parts.i`): for every `a : ℤ` that is not a square and
not `-1`, `0 < hooleyDensity a`. -/
theorem hooleyDensity_pos {a : ℤ} (ha : ¬IsSquare a) (ha' : a ≠ -1) :
    0 < hooleyDensity a := by
  obtain ⟨b, b₀, c, m, ha_eq, hm_odd, hm_pos, hb_nsq, hb_nodd, hb_sq, hb₀_sq, hb₀0, hb₀1⟩ :=
    exists_canonical_pow_form ha ha'
  rw [hooleyDensity_of_pow_form ha_eq hm_odd hm_pos hb_nsq hb_nodd hb_sq hb₀_sq]
  have hbase_pos : 0 < ArtinConstant * powCorrectionFactor m :=
    mul_pos artinConstant_pos (powCorrectionFactor_pos hm_odd)
  split_ifs with hmod
  · refine mul_pos hbase_pos ?_
    set P1 := ∏ p ∈ (b₀.natAbs.gcd m).primeFactors, (1 / (2 - (p : ℝ)))
    set P2 := ∏ p ∈ b₀.natAbs.primeFactors \ m.primeFactors, (1 / (1 + (p : ℝ) - (p : ℝ) ^ 2))
    have hb₀_abs_ne1 : b₀.natAbs ≠ 1 := by
      intro h1
      have hcases : b₀ = 1 ∨ b₀ = -1 := by omega
      rcases hcases with rfl | rfl
      · exact hb₀1 rfl
      · rw [Int.ModEq] at hmod; omega
    have hb₀_odd : Odd b₀.natAbs := by
      rw [Int.ModEq] at hmod; rw [Nat.odd_iff]; omega
    by_cases honly3 : b₀.natAbs.primeFactors = {3} ∧ 3 ∣ m
    · have hgcd_pf : (b₀.natAbs.gcd m).primeFactors = {3} := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_singleton]
        constructor
        · rintro ⟨hpp, hpg, _⟩
          have hp_b : p ∈ b₀.natAbs.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpg (Nat.gcd_dvd_left _ _),
              Int.natAbs_ne_zero.mpr hb₀0⟩
          rwa [honly3.1, Finset.mem_singleton] at hp_b
        · rintro rfl
          have h3b : 3 ∣ b₀.natAbs := Nat.dvd_of_mem_primeFactors (by rw [honly3.1]; simp)
          exact ⟨Nat.prime_three, Nat.dvd_gcd h3b honly3.2,
            (Nat.gcd_pos_of_pos_right _ (by omega)).ne'⟩
      have hsdiff_emp : b₀.natAbs.primeFactors \ m.primeFactors = ∅ := by
        rw [honly3.1, Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, honly3.2, by omega⟩
      have hP1 : P1 = -1 := by
        dsimp only [P1]; rw [hgcd_pf]; norm_num
      have hP2 : P2 = 1 := by
        dsimp only [P2]; rw [hsdiff_emp]; simp
      rw [hP1, hP2]; norm_num
    · have hP1_le1 : |P1| ≤ 1 := by
        dsimp only [P1]
        rw [Finset.abs_prod]
        refine real_prod_le_one (fun _ _ => abs_nonneg _) fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpm := dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_right _ _)
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          have hp2 : p ≠ 2 := by
            rintro rfl; rcases hm_odd with ⟨t, ht⟩; rcases hpm with ⟨r, hr⟩; omega
          exact_mod_cast (show 3 ≤ p by have := hpp.two_le; omega)
        rw [abs_div, abs_one, abs_of_neg (by linarith : 2 - (p : ℝ) < 0)]
        rw [div_le_one (by linarith)]; linarith
      have hP2_le1 : |P2| ≤ 1 := by
        dsimp only [P2]
        rw [Finset.abs_prod]
        refine real_prod_le_one (fun _ _ => abs_nonneg _) fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        rw [abs_div, abs_one, abs_of_neg (by nlinarith : 1 + (p : ℝ) - (p : ℝ) ^ 2 < 0)]
        rw [div_le_one (by nlinarith)]; nlinarith
      have hlt : |P1 * P2| < 1 := by
        rw [abs_mul]
        by_cases hne2 : (b₀.natAbs.primeFactors \ m.primeFactors).Nonempty
        · obtain ⟨q, hq⟩ := hne2
          have hP2_lt : |P2| ≤ 1 / 2 := by
            dsimp only [P2]
            rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ hq]
            have hq_le : |1 / (1 + (q : ℝ) - (q : ℝ) ^ 2)| ≤ 1 / 2 := by
              have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
              have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
              have hneg : 1 + (q : ℝ) - (q : ℝ) ^ 2 < 0 := by nlinarith
              rw [abs_div, abs_one, abs_of_neg hneg]
              have : (2 : ℝ) ≤ -(1 + (q : ℝ) - (q : ℝ) ^ 2) := by
                have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
                  have hqne2 : q ≠ 2 := by
                    rintro rfl
                    have h2b := Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
                    rcases hb₀_odd with ⟨t, ht⟩; rcases h2b with ⟨r, hr⟩; omega
                  exact_mod_cast (show 3 ≤ q by have := hqp.two_le; omega)
                nlinarith
              exact one_div_le_one_div_of_le (by norm_num) this
            have herase_le : ∏ p ∈ (b₀.natAbs.primeFactors \ m.primeFactors).erase q,
                |1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)| ≤ 1 := by
              refine real_prod_le_one (fun _ _ => abs_nonneg _) fun p hp => ?_
              have hpp := Nat.prime_of_mem_primeFactors
                (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).1
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
              rw [abs_div, abs_one, abs_of_neg (by nlinarith : 1 + (p : ℝ) - (p : ℝ) ^ 2 < 0)]
              rw [div_le_one (by nlinarith)]; nlinarith
            nlinarith [abs_nonneg (1 / (1 + (q : ℝ) - (q : ℝ) ^ 2)),
              Finset.prod_nonneg (s := (b₀.natAbs.primeFactors \ m.primeFactors).erase q)
                (f := fun p : ℕ => |1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)|) (fun _ _ => abs_nonneg _)]
          nlinarith [abs_nonneg P1, abs_nonneg P2]
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne2
          have hpf_ne : b₀.natAbs.primeFactors.Nonempty := by
            obtain ⟨q, hqp, hqb⟩ := Nat.exists_prime_and_dvd hb₀_abs_ne1
            exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqb, Int.natAbs_ne_zero.mpr hb₀0⟩⟩
          obtain ⟨q, hq, hq_ne3⟩ : ∃ q ∈ b₀.natAbs.primeFactors, q ≠ 3 := by
            by_contra hall; push Not at hall
            have hsub3 : b₀.natAbs.primeFactors = {3} := by
              ext p
              simp only [Finset.mem_singleton]
              exact ⟨hall p, fun hp => by
                subst hp; obtain ⟨r, hr⟩ := hpf_ne; rw [hall r hr] at hr; exact hr⟩
            have h3m : 3 ∣ m := Nat.dvd_of_mem_primeFactors (hne2 (by rw [hsub3]; simp))
            exact honly3 ⟨hsub3, h3m⟩
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hqb := Nat.dvd_of_mem_primeFactors hq
          have hqm := Nat.dvd_of_mem_primeFactors (hne2 hq)
          have hq_gcd : q ∈ (b₀.natAbs.gcd m).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hqp, Nat.dvd_gcd hqb hqm,
              (Nat.gcd_pos_of_pos_right _ (by omega)).ne'⟩
          have hq5 : (5 : ℝ) ≤ (q : ℝ) := by
            have hq2 : q ≠ 2 := by
              rintro rfl; rcases hm_odd with ⟨t, ht⟩; rcases hqm with ⟨r, hr⟩; omega
            have := hqp.two_le
            have hq4 : q ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hqp)
            exact_mod_cast (show 5 ≤ q by omega)
          have hP1_lt : |P1| ≤ 1 / 3 := by
            dsimp only [P1]
            rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ hq_gcd]
            have hq_le : |1 / (2 - (q : ℝ))| ≤ 1 / 3 := by
              rw [abs_div, abs_one, abs_of_neg (by linarith : 2 - (q : ℝ) < 0)]
              exact one_div_le_one_div_of_le (by norm_num) (by linarith)
            have herase_le : ∏ p ∈ (b₀.natAbs.gcd m).primeFactors.erase q,
                |1 / (2 - (p : ℝ))| ≤ 1 := by
              refine real_prod_le_one (fun _ _ => abs_nonneg _) fun p hp => ?_
              have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
              have hpm := dvd_trans (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
                (Nat.gcd_dvd_right _ _)
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
                have hp2 : p ≠ 2 := by
                  rintro rfl; rcases hm_odd with ⟨t, ht⟩; rcases hpm with ⟨r, hr⟩; omega
                exact_mod_cast (show 3 ≤ p by have := hpp.two_le; omega)
              rw [abs_div, abs_one, abs_of_neg (by linarith : 2 - (p : ℝ) < 0),
                div_le_one (by linarith)]; linarith
            nlinarith [abs_nonneg (1 / (2 - (q : ℝ))),
              Finset.prod_nonneg (s := (b₀.natAbs.gcd m).primeFactors.erase q)
                (f := fun p : ℕ => |1 / (2 - (p : ℝ))|) (fun _ _ => abs_nonneg _)]
          nlinarith [abs_nonneg P1, abs_nonneg P2]
      linarith [(abs_lt.mp hlt).2]
  · exact hbase_pos

/-! ### Part 6: Exact density match theorems for all 3 `ArtinPrimitiveRootsConjecture` formulas -/

/-- Exact density evaluation for `conditional_artin_primitive_roots.parts.ii`. -/
theorem hooleyDensity_eq_artinConstant {a a₀ b : ℤ} (ha : a = a₀ * b ^ 2)
    (ha' : ∀ n : ℤ, ∀ m : ℕ, m ≠ 1 → a ≠ n ^ m) (ha₀ : Squarefree a₀)
    (ha₀' : ¬a₀ ≡ 1 [ZMOD 4]) :
    hooleyDensity a = ArtinConstant := by
  have hb_nsq : ¬IsSquare a := by
    rintro ⟨r, rfl⟩
    exact ha' r 2 (by norm_num) (sq r).symm
  have hb_nodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ r : ℤ, r ^ p ≠ a := fun p hp _ r hr =>
    ha' r p hp.ne_one hr.symm
  have h := hooleyDensity_of_pow_form (a := a) (b := a) (b₀ := a₀) (c := b) (m := 1)
    (pow_one a).symm odd_one le_rfl hb_nsq hb_nodd ha ha₀
  simpa [ha₀', powCorrectionFactor] using h

private lemma nat_not_isSquare_of_not_pow {b : ℕ} (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) :
    ¬IsSquare (b : ℤ) := by
  rintro ⟨r, hr⟩
  have hnat : b = r.natAbs ^ 2 := by
    have h1 := congr_arg Int.natAbs hr
    simpa [Int.natAbs_mul, sq] using h1
  exact hb 2 r.natAbs (by norm_num) hnat

private lemma nat_not_odd_pow_of_not_pow {b : ℕ} (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ r : ℤ, r ^ p ≠ (b : ℤ) := by
  intro p hp _ r hr
  have hnat : b = r.natAbs ^ p := by
    have h1 := congr_arg Int.natAbs hr
    simpa [Int.natAbs_pow] using h1.symm
  exact hb p r.natAbs hp.one_lt hnat

/-- Exact density evaluation for
`conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one`. -/
theorem hooleyDensity_eq_pow_not_modeq_one {a m b : ℕ} (ha : a = b ^ m)
    (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m) (hm₂ : Odd m)
    (hb' : ¬squarefreePart b ≡ 1 [MOD 4]) :
    hooleyDensity (a : ℤ) = ArtinConstant * powCorrectionFactor m := by
  have hb0 : b ≠ 0 := fun h => hb 2 0 (by norm_num) (by simp [h])
  obtain ⟨hsq, t, hbt⟩ := squarefreePart_mul_sq b hb0
  have haZ : (a : ℤ) = (b : ℤ) ^ m := by exact_mod_cast ha
  have hbZ : (b : ℤ) = (squarefreePart b : ℤ) * (t : ℤ) ^ 2 := by exact_mod_cast hbt
  have hsqZ : Squarefree (squarefreePart b : ℤ) := Int.squarefree_natAbs.mp (by simpa using hsq)
  have hnotZ : ¬((squarefreePart b : ℤ) ≡ 1 [ZMOD 4]) := by
    intro h
    exact hb' (Int.natCast_modEq_iff.mp h)
  have h := hooleyDensity_of_pow_form haZ hm₂ (by omega)
    (nat_not_isSquare_of_not_pow hb) (nat_not_odd_pow_of_not_pow hb) hbZ hsqZ
  simpa [hnotZ] using h

/-- Exact density evaluation for
`conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one`. -/
theorem hooleyDensity_eq_pow_modeq_one {a m b : ℕ} (ha : a = b ^ m)
    (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m) (hm₂ : Odd m)
    (hb' : squarefreePart b ≡ 1 [MOD 4]) :
    hooleyDensity (a : ℤ) = ArtinConstant * powCorrectionFactor m * entanglementFactor b m := by
  have hb0 : b ≠ 0 := fun h => hb 2 0 (by norm_num) (by simp [h])
  obtain ⟨hsq, t, hbt⟩ := squarefreePart_mul_sq b hb0
  have haZ : (a : ℤ) = (b : ℤ) ^ m := by exact_mod_cast ha
  have hbZ : (b : ℤ) = (squarefreePart b : ℤ) * (t : ℤ) ^ 2 := by exact_mod_cast hbt
  have hsqZ : Squarefree (squarefreePart b : ℤ) := Int.squarefree_natAbs.mp (by simpa using hsq)
  have hmodZ : (squarefreePart b : ℤ) ≡ 1 [ZMOD 4] := Int.natCast_modEq_iff.mpr hb'
  have h := hooleyDensity_of_pow_form haZ hm₂ (by omega)
    (nat_not_isSquare_of_not_pow hb) (nat_not_odd_pow_of_not_pow hb) hbZ hsqZ
  simpa [hmodZ, entanglementFactor] using h

end ArtinLayerA
