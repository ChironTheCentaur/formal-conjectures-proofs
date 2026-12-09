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

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Dedekind Zeta Euler Products, 3-4-1 Nonvanishing, Convexity, and Logarithmic Derivative

Analytic infrastructure shared by Layer B of the ERH-conditional Hooley Artin proof:
1. Verbatim `ERH.IsDedekindZeta` and `ERH.ExtendedRiemannHypothesis` (matching
   `FormalConjectures/Millennium/RiemannHypothesis.lean`).
2. Ideal Euler product `exp_tsum_dedekindZeta` and de la Vallée-Poussin 3-4-1 nonvanishing
   `isDedekindZeta_ne_zero_of_one_le_re` for any `[NumberField K]`.
3. Elementary vertical-line bounds on `Re s ≥ 3/2` (`‖ζ_K(s)‖ ≤ exp (4 * n)`) and `Re s = 2`
   (`exp (-n) ≤ ‖ζ_K(2 + it)‖`), proved purely from `Ideal.sum_ramification_inertia_eq_finrank`.
4. Clean analytic continuation interfaces `HasCompletedDedekindZeta` and `HasConvexDedekindZeta`,
   together with `hasConvexDedekindZeta_of_completed` (exact `σ = -1/2` Gamma shift
   `1 - s = conj s + 2` + `PhragmenLindelof.vertical_strip`, no Stirling asymptotics required).
5. The Dedekind von Mangoldt function `dedekindVonMangoldt K`, Chebyshev function `psiDedekind K`,
   and the exact Dirichlet-convolution identity `logDeriv_dedekindZeta_eq_neg_LSeries`.
-/

@[expose] public section

set_option autoImplicit false

open Complex Filter Ideal IsDedekindDomain NumberField UniqueFactorizationMonoid
open scoped BigOperators Topology LSeries.notation

namespace ERH

/-- `Z` is a Dedekind zeta function of the number field `K`: it is holomorphic away from `s = 1`
and agrees with the Dedekind zeta series of `K` on `Re s > 1`, where that series converges.
Copied verbatim from `FormalConjectures/Millennium/RiemannHypothesis.lean`. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- The **Extended Riemann Hypothesis** for a number field `K`: every zero of (the analytic
continuation of) the Dedekind zeta function `ζ_K` in the critical strip `0 < Re s < 1` has
real part `1 / 2`.
Copied verbatim from `FormalConjectures/Millennium/RiemannHypothesis.lean`. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

end ERH

namespace ArtinLayerB

noncomputable section

/-! ### Part 1: Ideal Dirichlet series and ideal Euler product -/

section IdealEuler

variable (K : Type*) [Field K] [NumberField K]

lemma one_lt_absNorm_of_heightOne (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [ne_eq, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

/-- Ideal-count sequence `a_K(n) = #{I : Ideal (𝓞 K) | absNorm I = n}` as a `ℂ`-valued sequence. -/
def idealCount (n : ℕ) : ℂ :=
  (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)

lemma dedekindZeta_eq_LSeries_idealCount (s : ℂ) :
    NumberField.dedekindZeta K s = LSeries (idealCount K) s := rfl

lemma lSeriesSummable_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (idealCount K) s := by
  have hlim : Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n,
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr 2
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have h1 := hlim.isBigO_one ℝ
    have hmul := h1.mul (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
    refine hmul.congr' ?_ (Filter.Eventually.of_forall fun n => by simp)
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp [div_mul_cancel₀ _ hnr]
  have hS := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun _ => Nat.cast_nonneg _)
    zero_le_one hs
  exact hS

lemma abscissaOfAbsConv_idealCount_le_one :
    LSeries.abscissaOfAbsConv (idealCount K) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun s hs => ?_
  have hs' : (1 : ℝ) < s := by exact_mod_cast hs
  exact lSeriesSummable_dedekindZeta K (by simpa using hs')

/-- Absolute convergence of `∑_{I ≠ ⊥} N(I)^{-σ}` for any number field `K` and `σ > 1`. -/
theorem summable_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun I : Ideal (𝓞 K) =>
      if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-σ)) := by
  classical
  have hS := lSeriesSummable_dedekindZeta K (s := (σ : ℂ)) (by simpa using hσ)
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term (idealCount K) (σ : ℂ) n‖) := hS.norm
  have hnat : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℝ)
      else (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)) := by
    refine hnorm.congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, idealCount,
        norm_mul, norm_inv, Complex.norm_natCast,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hfib : ∀ n : ℕ,
      Summable (fun I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =>
        if I.1 = ⊥ then (0 : ℝ) else (Ideal.absNorm I.1 : ℝ) ^ (-σ)) := fun n => by
    have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    exact Summable.of_finite
  have htsum_fib : ∀ n : ℕ,
      (∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        if I.1 = ⊥ then (0 : ℝ) else (Ideal.absNorm I.1 : ℝ) ^ (-σ)) =
      if n = 0 then (0 : ℝ)
      else (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ) := by
    intro n
    have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    let _ : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Fintype.ofFinite _
    rw [tsum_fintype]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun I _ => ?_
      have hbot : I.1 = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.2
      simp [hbot]
    · simp only [hn, ↓reduceIte]
      have hconst : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
          (if I.1 = ⊥ then (0 : ℝ) else (Ideal.absNorm I.1 : ℝ) ^ (-σ)) = (n : ℝ) ^ (-σ) := by
        intro I
        have hne : I.1 ≠ ⊥ := by
          intro hbot
          exact hn (I.2.symm.trans (by simp [hbot]))
        simp [hne, I.2]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hsig : Summable (fun p : Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =>
      if p.2.1 = ⊥ then (0 : ℝ) else (Ideal.absNorm p.2.1 : ℝ) ^ (-σ)) := by
    refine (summable_sigma_of_nonneg (fun p => by split_ifs <;> positivity)).mpr ⟨hfib, ?_⟩
    exact hnat.congr fun n => (htsum_fib n).symm
  let e : (Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) ≃ Ideal (𝓞 K) :=
    Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)
  exact (e.summable_iff (f := fun I : Ideal (𝓞 K) =>
    if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-σ))).mp hsig

/-- Ideal Dirichlet series representation of `NumberField.dedekindZeta K s` on `Re s > 1`. -/
theorem hasSum_dedekindZeta_ideals {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) =>
      if I = ⊥ then (0 : ℂ) else (Ideal.absNorm I : ℂ) ^ (-s))
      (NumberField.dedekindZeta K s) := by
  classical
  have hS := lSeriesSummable_dedekindZeta K hs
  have hsum_norm : Summable (fun I : Ideal (𝓞 K) =>
      ‖if I = ⊥ then (0 : ℂ) else (Ideal.absNorm I : ℂ) ^ (-s)‖) := by
    refine (summable_absNorm_rpow K hs).congr fun I => ?_
    by_cases hI : I = ⊥
    · simp [hI]
    · have hpos : 0 < Ideal.absNorm I :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
      simp only [hI, ↓reduceIte, Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
  have hsumC : Summable (fun I : Ideal (𝓞 K) =>
      if I = ⊥ then (0 : ℂ) else (Ideal.absNorm I : ℂ) ^ (-s)) := hsum_norm.of_norm
  let g : Ideal (𝓞 K) → ℂ := fun I => if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)
  let e : (Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) ≃ Ideal (𝓞 K) :=
    Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)
  have hsig : Summable (fun p : Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =>
      g p.2.1) :=
    (e.summable_iff (f := g)).mpr hsumC
  have hfib_sum : ∀ n : ℕ,
      HasSum (fun I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} => g I.1)
        (LSeries.term (idealCount K) s n) := by
    intro n
    have hfin := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n
    let _ : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := hfin.fintype
    have hsum_eq : (∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, g I.1) =
        LSeries.term (idealCount K) s n := by
      by_cases hn : n = 0
      · subst hn
        rw [LSeries.term_zero]
        refine Finset.sum_eq_zero fun I _ => ?_
        have hbot : I.1 = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.2
        simp [g, hbot]
      · rw [LSeries.term_of_ne_zero hn, idealCount, div_eq_mul_inv, ← Complex.cpow_neg]
        have hconst : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
            g I.1 = (n : ℂ) ^ (-s) := by
          intro I
          have hne : I.1 ≠ ⊥ := fun hbot => hn (I.2.symm.trans (by simp [hbot]))
          simp [g, hne, I.2]
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.card_eq_fintype_card]
    rw [← hsum_eq]
    exact hasSum_fintype _
  have hL : HasSum (LSeries.term (idealCount K) s) (NumberField.dedekindZeta K s) :=
    hS.hasSum
  have hsig_eq : NumberField.dedekindZeta K s =
      ∑' p : Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, g p.2.1 :=
    hL.unique (hsig.hasSum.sigma hfib_sum)
  rw [hsig_eq]
  exact (e.hasSum_iff (f := g)).mp hsig.hasSum

theorem dedekindZeta_eq_tsum_ideals {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s =
      ∑' I : Ideal (𝓞 K), if I = ⊥ then (0 : ℂ) else (Ideal.absNorm I : ℂ) ^ (-s) :=
  (hasSum_dedekindZeta_ideals K hs).tsum_eq.symm

/-- Completely multiplicative ideal map `I ↦ N(I)^{-s}` (sending `⊥ ↦ 0`). -/
def absNormCpow (s : ℂ) : Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)
  map_zero' := by simp
  map_one' := by simp [Ideal.one_eq_top]
  map_mul' I J := by
    by_cases hI : I = ⊥
    · simp [hI]
    · by_cases hJ : J = ⊥
      · simp [hJ]
      · have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
        simp only [hI, hJ, hIJ, ↓reduceIte, map_mul, Nat.cast_mul]
        exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) _

lemma summable_norm_absNormCpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) => ‖absNormCpow K s I‖) := by
  refine (summable_absNorm_rpow K hs).congr fun I => ?_
  by_cases hI : I = ⊥
  · simp [absNormCpow, hI]
  · have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
    change (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-s.re)) =
      ‖if I = ⊥ then (0 : ℂ) else (Ideal.absNorm I : ℂ) ^ (-s)‖
    simp only [hI, ↓reduceIte, Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]

/-- Nonzero ideals whose prime ideal factors all belong to a finite set `S`. -/
private def factoredIdeals (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (Ideal (𝓞 K)) :=
  {I | I ≠ ⊥ ∧ ∀ P ∈ normalizedFactors I, ∃ v ∈ S, v.asIdeal = P}

private lemma norm_lt_one_of_summable_ideal {f : Ideal (𝓞 K) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 K) => ‖f I‖)) (v : HeightOneSpectrum (𝓞 K)) :
    ‖f v.asIdeal‖ < 1 := by
  have hinj : Function.Injective (fun n : ℕ => v.asIdeal ^ n) := by
    intro m n hmn
    by_contra hne
    have hcnt := congr_arg (fun I => Multiset.count v.asIdeal (normalizedFactors I)) hmn
    have hprime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    have hnorm : normalize v.asIdeal = v.asIdeal := by simp
    have hc : ∀ k : ℕ, Multiset.count v.asIdeal (normalizedFactors (v.asIdeal ^ k)) = k := by
      intro k
      induction k with
      | zero => rw [pow_zero, normalizedFactors_one]; simp
      | succ k ih =>
        rw [pow_succ, normalizedFactors_mul (pow_ne_zero k v.ne_bot) v.ne_bot,
          Multiset.count_add, ih, normalizedFactors_irreducible hprime.irreducible,
          hnorm, Multiset.count_singleton_self]
    rw [hc m, hc n] at hcnt
    exact hne hcnt
  have hpow : Summable (fun n : ℕ => ‖f v.asIdeal‖ ^ n) := by
    refine (hsum.comp_injective hinj).congr fun n => ?_
    simp [map_pow]
  exact summable_geometric_iff_norm_lt_one.mp
    (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hpow)

private lemma hasSum_factoredIdeals {f : Ideal (𝓞 K) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 K) => ‖f I‖)) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Summable (fun I : factoredIdeals K S => ‖f I.1‖) ∧
      HasSum (fun I : factoredIdeals K S => f I.1) (∏ v ∈ S, (1 - f v.asIdeal)⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : factoredIdeals K (∅ : Finset (HeightOneSpectrum (𝓞 K))) = {⊤} := by
      ext I
      simp only [factoredIdeals, Finset.notMem_empty, false_and, exists_false, imp_false,
        Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hI0, hno⟩
        have hempty : normalizedFactors I = 0 := Multiset.eq_zero_iff_forall_notMem.mpr hno
        have hunit : IsUnit I := (normalizedFactors_eq_zero_iff hI0).mp hempty
        exact Ideal.isUnit_iff.mp hunit
      · rintro rfl
        refine ⟨top_ne_bot, fun P hP => ?_⟩
        have : normalizedFactors (⊤ : Ideal (𝓞 K)) = 0 := by
          rw [← Ideal.one_eq_top, normalizedFactors_one]
        rw [this] at hP
        exact Multiset.notMem_zero P hP
    refine ⟨hsum.subtype _, ?_⟩
    rw [Finset.prod_empty]
    have htop : (⊤ : Ideal (𝓞 K)) ∈ factoredIdeals K ∅ := by rw [heq]; rfl
    let _ : Unique (factoredIdeals K ∅) :=
      ⟨⟨⟨⊤, htop⟩⟩, fun x => Subtype.ext (by
        have hx : x.1 ∈ ({⊤} : Set (Ideal (𝓞 K))) := heq ▸ x.2
        exact Set.mem_singleton_iff.mp hx)⟩
    have hval : f (default : factoredIdeals K ∅).1 = 1 := by
      have hd : (default : factoredIdeals K ∅).1 = ⊤ := rfl
      rw [hd, ← Ideal.one_eq_top, f.map_one]
    rw [← hval]
    exact hasSum_unique _
  | @insert v S hv ih =>
    have hlt : ‖f v.asIdeal‖ < 1 := norm_lt_one_of_summable_ideal K hsum v
    have hgeom : HasSum (fun n : ℕ => (f v.asIdeal) ^ n) (1 - f v.asIdeal)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hlt
    have hgeom_norm : Summable (fun n : ℕ => ‖(f v.asIdeal) ^ n‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hlt
    have hmul : HasSum (fun p : ℕ × factoredIdeals K S => f v.asIdeal ^ p.1 * f p.2.1)
        ((1 - f v.asIdeal)⁻¹ * ∏ w ∈ S, (1 - f w.asIdeal)⁻¹) :=
      HasSum.mul hgeom ih.2 (by
        have hprod := Summable.mul_of_nonneg hgeom_norm ih.1
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        exact (hprod.congr fun p => (norm_mul _ _).symm).of_norm)
    rw [Finset.prod_insert hv]
    have hprime_v : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    let φ : ℕ × factoredIdeals K S → factoredIdeals K (insert v S) := fun p =>
      ⟨v.asIdeal ^ p.1 * p.2.1, by
        refine ⟨mul_ne_zero (pow_ne_zero p.1 v.ne_bot) p.2.2.1, fun P hP => ?_⟩
        rw [normalizedFactors_mul (pow_ne_zero p.1 v.ne_bot) p.2.2.1, Multiset.mem_add] at hP
        rcases hP with hPv | hPS
        · have hPeq : P = v.asIdeal := by
            have h1 := hPv
            rw [normalizedFactors_pow, normalizedFactors_irreducible hprime_v.irreducible] at h1
            have h2 : p.1 ≠ 0 ∧ P = v.asIdeal := by simpa using h1
            exact h2.2
          exact ⟨v, Finset.mem_insert_self v S, hPeq.symm⟩
        · rcases p.2.2.2 P hPS with ⟨w, hwS, rfl⟩
          exact ⟨w, Finset.mem_insert_of_mem hwS, rfl⟩⟩
    have hφ_bij : Function.Bijective φ := by
      constructor
      · rintro ⟨n₁, ⟨I₁, hI₁⟩⟩ ⟨n₂, ⟨I₂, hI₂⟩⟩ hEq
        have hIeq : v.asIdeal ^ n₁ * I₁ = v.asIdeal ^ n₂ * I₂ := congr_arg Subtype.val hEq
        have hnotv : ∀ I : factoredIdeals K S,
            Multiset.count v.asIdeal (normalizedFactors I.1) = 0 := by
          intro I
          rw [Multiset.count_eq_zero]
          intro hmem
          rcases I.2.2 v.asIdeal hmem with ⟨w, hwS, hwv⟩
          have : w = v := HeightOneSpectrum.ext hwv
          exact hv (this ▸ hwS)
        have hcnt := congr_arg (fun I => Multiset.count v.asIdeal (normalizedFactors I)) hIeq
        have hcv : ∀ k (I : factoredIdeals K S),
            Multiset.count v.asIdeal (normalizedFactors (v.asIdeal ^ k * I.1)) = k := by
          intro k I
          rw [normalizedFactors_mul (pow_ne_zero k v.ne_bot) I.2.1, Multiset.count_add,
            hnotv I, add_zero, normalizedFactors_pow,
            normalizedFactors_irreducible hprime_v.irreducible]
          simp
        rw [hcv n₁ ⟨I₁, hI₁⟩, hcv n₂ ⟨I₂, hI₂⟩] at hcnt
        subst hcnt
        have hI12 : I₁ = I₂ := mul_left_cancel₀ (pow_ne_zero n₁ v.ne_bot) hIeq
        subst hI12
        rfl
      · rintro ⟨J, hJ0, hJfac⟩
        set n := Multiset.count v.asIdeal (normalizedFactors J)
        set rest := (normalizedFactors J).filter (· ≠ v.asIdeal)
        set I := rest.prod
        have hpart : normalizedFactors J = Multiset.replicate n v.asIdeal + rest := by
          ext P
          by_cases hPv : P = v.asIdeal
          · subst hPv
            simp [n, rest]
          · simp [rest, Multiset.count_replicate, hPv, eq_comm]
        have hJprod : J = v.asIdeal ^ n * I := by
          have ha : Associated (normalizedFactors J).prod J := prod_normalizedFactors hJ0
          have heqJ : (normalizedFactors J).prod = J := by
            rcases ha with ⟨u, hu⟩
            have hu1 : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
            calc (normalizedFactors J).prod =
                  (normalizedFactors J).prod * (u : Ideal (𝓞 K)) := by
                  rw [hu1, ← Ideal.one_eq_top, mul_one]
              _ = J := hu
          rw [← heqJ, hpart, Multiset.prod_add, Multiset.prod_replicate]
        have hI0 : I ≠ ⊥ := by
          intro hbot
          rw [hbot, Ideal.mul_bot] at hJprod
          exact hJ0 hJprod
        have hnf_prod : ∀ t : Multiset (Ideal (𝓞 K)),
            (∀ P ∈ t, Prime P) → (∀ P ∈ t, normalize P = P) →
            normalizedFactors t.prod = t := by
          intro t
          induction t using Multiset.induction_on with
          | empty => intro _ _; rw [Multiset.prod_zero, normalizedFactors_one]
          | @cons P s ihs =>
            intro hsub hnorm
            have hP : Prime P := hsub P (Multiset.mem_cons_self P s)
            have hs_ne : s.prod ≠ 0 := by
              intro h0
              have hmem := Multiset.prod_eq_zero_iff.mp h0
              exact (hsub 0 (Multiset.mem_cons_of_mem hmem)).ne_zero rfl
            rw [Multiset.prod_cons, normalizedFactors_mul hP.ne_zero hs_ne,
              normalizedFactors_irreducible hP.irreducible,
              hnorm P (Multiset.mem_cons_self P s),
              ihs (fun Q hQ => hsub Q (Multiset.mem_cons_of_mem hQ))
                (fun Q hQ => hnorm Q (Multiset.mem_cons_of_mem hQ))]
            simp
        have hrest_nf : normalizedFactors I = rest :=
          hnf_prod rest
            (fun P hP => prime_of_normalized_factor P (Multiset.mem_of_mem_filter hP))
            (fun _ _ => by simp)
        have hIS : I ∈ factoredIdeals K S := by
          refine ⟨hI0, fun P hP => ?_⟩
          rw [hrest_nf] at hP
          have hPmem : P ∈ normalizedFactors J := Multiset.mem_of_mem_filter hP
          have hPne : P ≠ v.asIdeal := (Multiset.mem_filter.mp hP).2
          rcases hJfac P hPmem with ⟨w, hw, rfl⟩
          rcases Finset.mem_insert.mp hw with rfl | hwS
          · exact absurd rfl hPne
          · exact ⟨w, hwS, rfl⟩
        exact ⟨(n, ⟨I, hIS⟩), Subtype.ext hJprod.symm⟩
    refine ⟨hsum.subtype _, ?_⟩
    have hcomp : HasSum ((fun I : factoredIdeals K (insert v S) => f I.1) ∘ φ)
        ((1 - f v.asIdeal)⁻¹ * ∏ w ∈ S, (1 - f w.asIdeal)⁻¹) := by
      refine hmul.congr_fun fun p => ?_
      simp [φ, map_mul, map_pow]
    exact (Equiv.ofBijective φ hφ_bij).hasSum_iff.mp hcomp

/-- General Dedekind-domain ideal Euler product. -/
theorem hasProd_ideal_eulerProduct {f : Ideal (𝓞 K) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 K) => ‖f I‖)) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) => (1 - f v.asIdeal)⁻¹)
      (∑' I : Ideal (𝓞 K), f I) := by
  classical
  change Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) =>
    ∏ v ∈ S, (1 - f v.asIdeal)⁻¹) atTop (𝓝 (∑' I : Ideal (𝓞 K), f I))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnorm_hasSum : Tendsto (fun T : Finset (Ideal (𝓞 K)) => ∑ I ∈ T, ‖f I‖)
      atTop (𝓝 (∑' I : Ideal (𝓞 K), ‖f I‖)) := hsum.hasSum
  rw [Metric.tendsto_atTop] at hnorm_hasSum
  obtain ⟨T, hT⟩ := hnorm_hasSum ε hε
  let S₀ : Finset (HeightOneSpectrum (𝓞 K)) :=
    T.biUnion fun I =>
      if hI : I = ⊥ then ∅
      else (normalizedFactors I).toFinset.attach.image fun P =>
        ⟨P.1, Ideal.isPrime_of_prime
          (prime_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2)),
          (prime_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2)).ne_zero⟩
  refine ⟨S₀, fun S hS => ?_⟩
  have hprod_eq : (∏ v ∈ S, (1 - f v.asIdeal)⁻¹) = ∑' I : factoredIdeals K S, f I.1 :=
    (hasSum_factoredIdeals K hsum S).2.tsum_eq.symm
  rw [hprod_eq, dist_eq_norm, norm_sub_rev]
  set A : Set (Ideal (𝓞 K)) := factoredIdeals K S
  have hsub : (∑' I : Ideal (𝓞 K), f I) - (∑' I : A, f I.1) =
      ∑' I : (Aᶜ : Set (Ideal (𝓞 K))), f I.1 := by
    rw [← hsum.of_norm.tsum_subtype_add_tsum_subtype_compl A, add_sub_cancel_left]
  rw [hsub]
  have hle1 : ‖∑' I : (Aᶜ : Set (Ideal (𝓞 K))), f I.1‖ ≤
      ∑' I : (Aᶜ : Set (Ideal (𝓞 K))), ‖f I.1‖ :=
    norm_tsum_le_tsum_norm (hsum.subtype _)
  have hdisj : ∀ I : Ideal (𝓞 K), I ∈ Aᶜ → I ≠ ⊥ → I ∉ T := by
    intro I hIc hI0 hIT
    apply hIc
    refine ⟨hI0, fun P hP => ?_⟩
    have hpr := prime_of_normalized_factor P hP
    refine ⟨⟨P, Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩, hS ?_, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨I, hIT, ?_⟩
    simp only [hI0, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨P, Multiset.mem_toFinset.mpr hP, rfl⟩
  have hle2 : (∑' I : (Aᶜ : Set (Ideal (𝓞 K))), ‖f I.1‖) ≤
      (∑' I : Ideal (𝓞 K), ‖f I‖) - ∑ I ∈ T, ‖f I‖ := by
    have hT_eq : (∑' I : Ideal (𝓞 K), ‖f I‖) - ∑ I ∈ T, ‖f I‖ =
        ∑' I : ((T : Set (Ideal (𝓞 K)))ᶜ : Set (Ideal (𝓞 K))), ‖f I.1‖ := by
      have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl (T : Set (Ideal (𝓞 K)))
      have hTfin : (∑' I : (T : Set (Ideal (𝓞 K))), ‖f I.1‖) = ∑ I ∈ T, ‖f I‖ := by
        rw [tsum_subtype (T : Set (Ideal (𝓞 K))) (fun I => ‖f I‖),
          tsum_eq_sum (s := T) (fun I hI => Set.indicator_of_notMem hI _)]
        exact Finset.sum_congr rfl fun I hI => Set.indicator_of_mem hI _
      linarith
    have hind1 : (∑' I : (Aᶜ : Set (Ideal (𝓞 K))), ‖f I.1‖) =
        ∑' I : Ideal (𝓞 K), if I ∈ Aᶜ then ‖f I‖ else 0 := by
      rw [tsum_subtype Aᶜ (fun I => ‖f I‖)]
      congr 1; ext I; simp [Set.indicator]
    have hind2 : (∑' I : ((T : Set (Ideal (𝓞 K)))ᶜ : Set (Ideal (𝓞 K))), ‖f I.1‖) =
        ∑' I : Ideal (𝓞 K), if I ∉ T then ‖f I‖ else 0 := by
      rw [tsum_subtype (T : Set (Ideal (𝓞 K)))ᶜ (fun I => ‖f I‖)]
      congr 1; ext I; simp [Set.indicator]
    rw [hT_eq, hind1, hind2]
    refine Summable.tsum_le_tsum (fun I => ?_)
      (hsum.of_nonneg_of_le (fun I => by split_ifs <;> positivity)
        (fun I => by split_ifs <;> simp [norm_nonneg]))
      (hsum.of_nonneg_of_le (fun I => by split_ifs <;> positivity)
        (fun I => by split_ifs <;> simp [norm_nonneg]))
    by_cases hIc : I ∈ Aᶜ
    · by_cases hI0 : I = ⊥
      · subst hI0
        have hf0 : f ⊥ = 0 := f.map_zero
        simp [hf0]
      · have hnotT := hdisj I hIc hI0
        simp [hIc, hnotT]
    · simp only [hIc, ↓reduceIte]
      split_ifs <;> positivity
  have hTlt : (∑' I : Ideal (𝓞 K), ‖f I‖) - ∑ I ∈ T, ‖f I‖ < ε := by
    have hdist := hT T le_rfl
    rw [Real.dist_eq, abs_of_nonpos] at hdist
    · linarith
    · have := hsum.sum_le_tsum T (fun _ _ => norm_nonneg _)
      linarith
  linarith

theorem exp_tsum_ideal_eulerProduct {f : Ideal (𝓞 K) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 K) => ‖f I‖)) :
    Complex.exp (∑' v : HeightOneSpectrum (𝓞 K), -Complex.log (1 - f v.asIdeal)) =
      ∑' I : Ideal (𝓞 K), f I := by
  have hsum_v : Summable (fun v : HeightOneSpectrum (𝓞 K) => f v.asIdeal) :=
    hsum.of_norm.comp_injective fun _ _ h => HeightOneSpectrum.ext h
  have hlog : Summable (fun v : HeightOneSpectrum (𝓞 K) => -Complex.log (1 - f v.asIdeal)) :=
    hsum_v.clog_one_sub.neg
  have hexp : HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
      Complex.exp (-Complex.log (1 - f v.asIdeal)))
      (Complex.exp (∑' v : HeightOneSpectrum (𝓞 K), -Complex.log (1 - f v.asIdeal))) :=
    hlog.hasSum.cexp
  have hcongr : (fun v : HeightOneSpectrum (𝓞 K) =>
      Complex.exp (-Complex.log (1 - f v.asIdeal))) =
      fun v : HeightOneSpectrum (𝓞 K) => (1 - f v.asIdeal)⁻¹ := by
    ext v
    have hne : 1 - f v.asIdeal ≠ 0 := by
      intro h
      have h1 : f v.asIdeal = 1 := sub_eq_zero.mp h |>.symm
      have hlt := norm_lt_one_of_summable_ideal K hsum v
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    rw [Complex.exp_neg, Complex.exp_log hne]
  rw [hcongr] at hexp
  exact hexp.unique (hasProd_ideal_eulerProduct K hsum)

theorem exp_tsum_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' v : HeightOneSpectrum (𝓞 K),
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
      NumberField.dedekindZeta K s := by
  rw [dedekindZeta_eq_tsum_ideals K hs]
  change _ = ∑' I : Ideal (𝓞 K), absNormCpow K s I
  rw [← exp_tsum_ideal_eulerProduct K (summable_norm_absNormCpow K hs)]
  congr 1
  refine tsum_congr fun v => ?_
  simp [absNormCpow, v.ne_bot]

theorem dedekindZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s ≠ 0 := by
  rw [← exp_tsum_dedekindZeta K hs]
  exact Complex.exp_ne_zero _

/-! ### Part 2: 3-4-1 boundary nonvanishing on `Re s ≥ 1, s ≠ 1` and ERH upgrade -/

private lemma re_log_comb_nonneg_aux {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-Complex.log (1 - (a : ℂ))).re +
        4 * (-Complex.log (1 - (a : ℂ) * z)).re +
        (-Complex.log (1 - (a : ℂ) * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha₀]; exact ha₁
  have hac₁ : ‖(a : ℂ) * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖(a : ℂ) * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  have h0 := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hac₀)).mul_left 3
  have h1 := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hac₁)).mul_left 4
  have h2 := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hac₂)
  rw [← ((h0.add h1).add h2).tsum_eq]
  refine tsum_nonneg fun n => ?_
  simp only [← Complex.ofReal_pow, Complex.div_natCast_re, Complex.ofReal_re, mul_pow,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    have hnorm : ‖z ^ n‖ ^ 2 = 1 := by rw [norm_pow, hz, one_pow, one_pow]
    have hsq : ((z ^ n).re) ^ 2 + ((z ^ n).im) ^ 2 = 1 := by
      have := Complex.sq_norm (z ^ n)
      rw [Complex.normSq_apply] at this
      linarith
    have hre2 : ((z ^ 2) ^ n).re = 2 * ((z ^ n).re) ^ 2 - 1 := by
      rw [← pow_mul, mul_comm 2 n, pow_mul, sq, Complex.mul_re]
      linarith
    rw [hre2]
    have hpos : 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 := by positivity
    linarith

theorem norm_dedekindZeta_product_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖NumberField.dedekindZeta K (1 + x) ^ 3 *
      NumberField.dedekindZeta K (1 + x + I * y) ^ 4 *
      NumberField.dedekindZeta K (1 + x + 2 * I * y)‖ := by
  have h0 : 1 < (1 + (x : ℂ)).re := by simp [hx]
  have h1 : 1 < (1 + (x : ℂ) + I * y).re := by simp [hx]
  have h2 : 1 < (1 + (x : ℂ) + 2 * I * y).re := by simp [hx]
  rw [← exp_tsum_dedekindZeta K h0, ← exp_tsum_dedekindZeta K h1,
    ← exp_tsum_dedekindZeta K h2, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add, ← Complex.exp_add, Complex.norm_exp]
  refine Real.one_le_exp ?_
  have hs : ∀ s : ℂ, 1 < s.re →
      Summable (fun v : HeightOneSpectrum (𝓞 K) =>
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) := by
    intro s hs
    have hsv : Summable (fun v : HeightOneSpectrum (𝓞 K) => absNormCpow K s v.asIdeal) :=
      (summable_norm_absNormCpow K hs).of_norm.comp_injective fun _ _ h => HeightOneSpectrum.ext h
    refine hsv.clog_one_sub.neg.congr fun v => ?_
    simp [absNormCpow, v.ne_bot]
  have hs0 := (Complex.hasSum_re (hs _ h0).hasSum).mul_left 3
  have hs1 := (Complex.hasSum_re (hs _ h1).hasSum).mul_left 4
  have hs2 := Complex.hasSum_re (hs _ h2).hasSum
  have hsum_all := ((hs0.add hs1).add hs2).tsum_eq
  have hre : (3 * ∑' v : HeightOneSpectrum (𝓞 K),
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ)))) +
      4 * ∑' v : HeightOneSpectrum (𝓞 K),
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ) + I * y))) +
      ∑' v : HeightOneSpectrum (𝓞 K),
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ) + 2 * I * y)))).re =
      ∑' v : HeightOneSpectrum (𝓞 K),
        (3 * (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ))))).re +
        4 * (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ) + I * y)))).re +
        (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ) + 2 * I * y)))).re) := by
    rw [hsum_all]
    simp [Complex.add_re, Complex.mul_re]
  push_cast
  rw [hre]
  refine tsum_nonneg fun v => ?_
  set q : ℕ := Ideal.absNorm v.asIdeal
  have hq1 : 1 < q := one_lt_absNorm_of_heightOne K v
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqc0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set a : ℝ := (q : ℝ) ^ (-(1 + x))
  set z : ℂ := (q : ℂ) ^ (-(I * y))
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq1) (by linarith)
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp [Real.rpow_zero]
  have h0eq : (q : ℂ) ^ (-(1 + (x : ℂ))) = (a : ℂ) := by
    have := Complex.ofReal_cpow hqpos.le (-(1 + x))
    simpa [a] using this.symm
  have h1eq : (q : ℂ) ^ (-(1 + (x : ℂ) + I * y)) = (a : ℂ) * z := by
    rw [neg_add, Complex.cpow_add _ _ hqc0, h0eq]
  have h2eq : (q : ℂ) ^ (-(1 + (x : ℂ) + 2 * I * y)) = (a : ℂ) * z ^ 2 := by
    rw [neg_add, Complex.cpow_add _ _ hqc0, h0eq,
      show -(2 * I * (y : ℂ)) = (-(I * y)) + (-(I * y)) by ring,
      Complex.cpow_add _ _ hqc0, sq]
  rw [h0eq, h1eq, h2eq]
  exact re_log_comb_nonneg_aux ha0 ha1 hz

/-- De la Vallée-Poussin 3-4-1 boundary nonvanishing for any holomorphic continuation `Z` of
`NumberField.dedekindZeta K` on `{1}ᶜ`. -/
theorem isDedekindZeta_ne_zero_of_one_le_re {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z)
    {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) : Z s ≠ 0 := by
  rcases hZ with ⟨hdiff, heq⟩
  rcases lt_or_eq_of_le hs with hgt | hre
  · rw [heq s hgt]
    exact dedekindZeta_ne_zero_of_one_lt_re K hgt
  · have hs_eq : s = 1 + I * s.im := by
      conv_lhs => rw [← Complex.re_add_im s, ← hre, Complex.ofReal_one, mul_comm]
    set y : ℝ := s.im
    have hy : y ≠ 0 := by
      intro hy0
      apply hs1
      rw [hs_eq, hy0, Complex.ofReal_zero, mul_zero, add_zero]
    intro hzero
    have hZ0 : Z (1 + I * y) = 0 := hs_eq ▸ hzero
    have hO_pole : (fun x : ℝ => Z (1 + (x : ℂ))) =O[𝓝[>] (0 : ℝ)] fun x : ℝ => (1 : ℂ) / x := by
      have htend_shift : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] (0 : ℝ)) (𝓝[>] (1 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun x : ℝ => 1 + x) ?_ ?_
        · have hc : ContinuousAt (fun x : ℝ => 1 + x) (0 : ℝ) := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          simp only [Set.mem_Ioi] at hx ⊢
          linarith
      have htend := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp htend_shift
      have htendZ : Tendsto (fun x : ℝ => (x : ℂ) * Z (1 + (x : ℂ))) (𝓝[>] (0 : ℝ))
          (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
        refine htend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [Set.mem_Ioi] at hx
        simp only [Function.comp_apply, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left]
        rw [heq (1 + (x : ℂ)) (by simp [hx])]
      have hO1 := htendZ.isBigO_one ℂ
      refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mp hO1
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    have hmem1 : (1 + I * y : ℂ) ∈ ({1} : Set ℂ)ᶜ := by simp [hy]
    have hdiff1 : DifferentiableAt ℂ Z (1 + I * y) :=
      hdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hmem1)
    have hO_zero : (fun x : ℝ => Z (1 + (x : ℂ) + I * y)) =O[𝓝[>] (0 : ℝ)]
        fun x : ℝ => (x : ℂ) := by
      have hd1 := hdiff1.hasDerivAt
      rw [← zero_add (1 + I * y)] at hd1
      have h1 := (hd1.comp_add_const 0 (1 + I * y)).differentiableAt.isBigO_sub
      have h2 := (Complex.isBigO_comp_ofReal_nhds h1).mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      refine h2.congr' (Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => by simp)
      simp only [zero_add, hZ0, sub_zero]
      ring_nf
    have hmem2 : (1 + 2 * I * y : ℂ) ∈ ({1} : Set ℂ)ᶜ := by simp [hy]
    have hdiff2 : DifferentiableAt ℂ Z (1 + 2 * I * y) :=
      hdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hmem2)
    have hO_bdd : (fun x : ℝ => Z (1 + (x : ℂ) + 2 * I * y)) =O[𝓝[>] (0 : ℝ)]
        fun _ : ℝ => (1 : ℂ) := by
      have hcont : ContinuousAt (fun x : ℝ => (1 : ℂ) + (x : ℂ) + 2 * I * y) 0 := by fun_prop
      have hZcont : ContinuousAt Z (1 + (0 : ℂ) + 2 * I * y) := by
        simpa using hdiff2.continuousAt
      have hc : ContinuousAt (fun x : ℝ => Z (1 + (x : ℂ) + 2 * I * y)) 0 :=
        ContinuousAt.comp (g := Z) (f := fun x : ℝ => (1 : ℂ) + (x : ℂ) + 2 * I * y) hZcont hcont
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
    have hO_lb : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] (0 : ℝ)]
        fun x : ℝ => Z (1 + (x : ℂ)) ^ 3 * Z (1 + (x : ℂ) + I * y) ^ 4 *
          Z (1 + (x : ℂ) + 2 * I * y) := by
      refine Asymptotics.IsBigO.of_bound' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_Ioi] at hx
      rw [heq (1 + (x : ℂ)) (by simp [hx]),
        heq (1 + (x : ℂ) + I * y) (by simp [hx]),
        heq (1 + (x : ℂ) + 2 * I * y) (by simp [hx])]
      simpa using norm_dedekindZeta_product_ge_one K hx y
    have hO_ub := ((hO_pole.pow 3).mul (hO_zero.pow 4)).mul hO_bdd
    have hO_x : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] fun x : ℝ => x := by
      have h1 := (hO_lb.trans hO_ub).norm_right
      refine h1.congr' (Filter.Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_Ioi] at hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
      have hsimp : ((1 : ℂ) / x) ^ 3 * (x : ℂ) ^ 4 * 1 = (x : ℂ) := by field_simp
      rw [hsimp, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx)]
    have ho_x : (fun x : ℝ => x) =o[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Ioo_mem_nhdsGT hc] with x hx
      simp only [Real.norm_of_nonneg hx.1.le, norm_one, mul_one]
      exact hx.2.le
    have hne_bot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact (Asymptotics.isLittleO_irrefl (l := 𝓝[>] (0 : ℝ))
      (Filter.Eventually.of_forall fun _ => (one_ne_zero : (1 : ℝ) ≠ 0)).frequently)
      (hO_x.trans_isLittleO ho_x)

/-- Under `ERH.ExtendedRiemannHypothesis K`, any `Z` with `ERH.IsDedekindZeta K Z` is nonvanishing
on the entire half-plane `{s | 1 / 2 < s.re ∧ s ≠ 1}`. -/
theorem isDedekindZeta_ne_zero_of_ERH {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z)
    (hERH : ERH.ExtendedRiemannHypothesis K) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    Z s ≠ 0 := by
  by_cases hlt : s.re < 1
  · intro h0
    have heq := hERH Z hZ s (by linarith) hlt h0
    linarith
  · exact isDedekindZeta_ne_zero_of_one_le_re K hZ (not_lt.mp hlt) hs1

/-! ### Part 3: Rational-prime fibers and explicit vertical bounds on `Re s ≥ 3/2` and `Re s = 2` -/

omit [NumberField K] in
lemma exists_primeUnder_gen (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)} := by
  have : v.asIdeal.IsPrime := v.isPrime
  have hP_ne : Ideal.under ℤ v.asIdeal ≠ ⊥ := Ideal.under_ne_bot ℤ v.ne_bot
  have hP_prime : (Ideal.under ℤ v.asIdeal).IsPrime := inferInstance
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.under ℤ v.asIdeal)
  have hg_span : Ideal.under ℤ v.asIdeal = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero] at hg_span
    exact hP_ne hg_span
  have hg_prime : Prime g := (Ideal.span_singleton_prime hg0).mp (hg_span ▸ hP_prime)
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.mp hg_prime, ?_⟩
  rw [hg_span, Ideal.span_singleton_eq_span_singleton]
  exact Int.associated_natAbs g

/-- The unique rational prime `p : Nat.Primes` lying under `v : HeightOneSpectrum (𝓞 K)`. -/
def primeUnder (v : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
  ⟨Classical.choose (exists_primeUnder_gen K v),
    (Classical.choose_spec (exists_primeUnder_gen K v)).1⟩

omit [NumberField K] in
lemma under_eq_span_primeUnder (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.under ℤ v.asIdeal = Ideal.span {((primeUnder K v : ℕ) : ℤ)} := by
  unfold primeUnder
  exact (Classical.choose_spec (exists_primeUnder_gen K v)).2

lemma primeUnder_dvd_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    (primeUnder K v : ℕ) ∣ Ideal.absNorm v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : v.asIdeal.IsPrime := v.isPrime
  have hu := under_eq_span_primeUnder K v
  have : v.asIdeal.LiesOver (Ideal.span {((primeUnder K v : ℕ) : ℤ)}) := ⟨hu.symm⟩
  have hpow := Ideal.natAbs_pow_inertiaDeg ((primeUnder K v : ℕ) : ℤ) v.asIdeal
  have hf : 0 < v.asIdeal.inertiaDeg ℤ := v.asIdeal.inertiaDeg_pos ℤ
  rw [← hpow]
  simpa using dvd_pow_self (primeUnder K v : ℕ) (Nat.ne_of_gt hf)

lemma primeUnder_le_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    (primeUnder K v : ℕ) ≤ Ideal.absNorm v.asIdeal :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))
    (primeUnder_dvd_absNorm K v)

lemma finite_primeUnder_fiber (p : Nat.Primes) :
    Set.Finite {v : HeightOneSpectrum (𝓞 K) | primeUnder K v = p} := by
  have hfin : ((Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K)).Finite :=
    Algebra.QuasiFinite.finite_primesOver _
  refine (hfin.preimage (f := fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
    (fun _ _ _ _ h => HeightOneSpectrum.ext h)).subset fun v hv => ?_
  have hu : Ideal.under ℤ v.asIdeal = Ideal.span {((p : ℕ) : ℤ)} := by
    rw [under_eq_span_primeUnder K v, hv]
  exact ⟨v.isPrime, ⟨hu.symm⟩⟩

lemma card_primeUnder_fiber_le_finrank (p : Nat.Primes) :
    Nat.card {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} ≤ Module.finrank ℚ K := by
  classical
  let pI : Ideal ℤ := Ideal.span {((p : ℕ) : ℤ)}
  have hp_prime : Prime ((p : ℕ) : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using p.prop)
  have : pI.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_prime.irreducible
  have : pI.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hfin_v := finite_primeUnder_fiber K p
  let _ : Fintype {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} := hfin_v.fintype
  have hfin : (pI.primesOver (𝓞 K)).Finite := Algebra.QuasiFinite.finite_primesOver _
  let _ : Fintype (pI.primesOver (𝓞 K)) := hfin.fintype
  have hcard_le : Fintype.card {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} ≤
      Fintype.card (pI.primesOver (𝓞 K)) := by
    refine Fintype.card_le_of_injective
      (fun v => ⟨v.1.asIdeal, ⟨v.1.isPrime, ⟨by
        have hv : primeUnder K v.1 = p := v.2
        have hu := under_eq_span_primeUnder K v.1
        rw [hv] at hu
        exact hu.symm⟩⟩⟩)
      (fun a b h => Subtype.ext (HeightOneSpectrum.ext (congr_arg Subtype.val h)))
  have hsum : (∑ q : pI.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) =
      Module.finrank ℤ (𝓞 K) :=
    Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K) (p := pI)
  have hle_sum : Fintype.card (pI.primesOver (𝓞 K)) ≤
      ∑ q : pI.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun q _ => ?_
    have : q.1.IsPrime := q.2.1
    have : q.1.LiesOver pI := q.2.2
    exact Right.one_le_mul (q.1.ramificationIdx_pos ℤ) (q.1.inertiaDeg_pos ℤ)
  rw [Nat.card_eq_fintype_card, ← NumberField.RingOfIntegers.rank K]
  omega

private lemma tsum_nat_rpow_neg_three_halves_le :
    (∑' m : ℕ, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 2 := by
  have hsumm : Summable (fun m : ℕ => if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h1 : Summable (fun m : ℕ => (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact h1.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by split_ifs <;> [positivity; exact le_rfl])
  refine hsumm.tsum_le_of_sum_le fun s => ?_
  set N := s.sup id + 2
  have hsub : s ⊆ Finset.range N := fun m hm =>
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hm) (by omega))
  calc (∑ m ∈ s, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-(3 / 2 : ℝ)))
      ≤ ∑ m ∈ Finset.range N, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> positivity)
    _ = ∑ m ∈ Finset.Ico 2 N, (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hsub' : Finset.Ico 2 N ⊆ Finset.range N := fun m hm =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
        rw [← Finset.sum_subset hsub']
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hm2 : ¬m < 2 := not_lt.mpr (Finset.mem_Ico.mp hm).1
          simp [hm2]
        · intro m hm hnot
          have hm_lt : m < 2 := by
            simp only [Finset.mem_Ico, Finset.mem_range] at hm hnot; omega
          simp [hm_lt]
    _ ≤ ∑ m ∈ Finset.Ico 2 N, 2 * ((Real.sqrt (m - 1 : ℕ))⁻¹ - (Real.sqrt m)⁻¹) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        have hmpos : (0 : ℝ) < m := by positivity
        have hm1pos : (0 : ℝ) < (m - 1 : ℕ) := by
          have : 0 < m - 1 := by omega
          exact_mod_cast this
        have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
        have hsq1_pos : 0 < Real.sqrt (m - 1 : ℕ) := Real.sqrt_pos.mpr hm1pos
        have hsq1_le : Real.sqrt (m - 1 : ℕ) ≤ Real.sqrt m :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
        have hdiff : (Real.sqrt (m - 1 : ℕ))⁻¹ - (Real.sqrt m)⁻¹ =
            1 / (Real.sqrt (m - 1 : ℕ) * Real.sqrt m * (Real.sqrt m + Real.sqrt (m - 1 : ℕ))) := by
          have hsub_sq : (Real.sqrt m - Real.sqrt (m - 1 : ℕ)) *
              (Real.sqrt m + Real.sqrt (m - 1 : ℕ)) = 1 := by
            have : (Real.sqrt m) ^ 2 - (Real.sqrt (m - 1 : ℕ)) ^ 2 = 1 := by
              rw [Real.sq_sqrt hmpos.le, Real.sq_sqrt hm1pos.le]
              have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
              linarith
            linarith
          have hsum_pos : 0 < Real.sqrt m + Real.sqrt (m - 1 : ℕ) := by positivity
          field_simp
          linarith
        rw [hdiff]
        have hpow_eq : (m : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((m : ℝ) * Real.sqrt m) := by
          rw [Real.rpow_neg hmpos.le, one_div,
            show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add hmpos, Real.rpow_one, Real.sqrt_eq_rpow]
        rw [hpow_eq]
        have hden : Real.sqrt (m - 1 : ℕ) * Real.sqrt m * (Real.sqrt m + Real.sqrt (m - 1 : ℕ)) ≤
            2 * ((m : ℝ) * Real.sqrt m) := by
          have h1 : Real.sqrt (m - 1 : ℕ) * Real.sqrt m ≤ (m : ℝ) := by
            calc Real.sqrt (m - 1 : ℕ) * Real.sqrt m
                ≤ Real.sqrt m * Real.sqrt m := by gcongr
              _ = m := Real.mul_self_sqrt hmpos.le
          have h2 : Real.sqrt m + Real.sqrt (m - 1 : ℕ) ≤ 2 * Real.sqrt m := by linarith
          nlinarith
        have hpos_l : 0 < Real.sqrt (m - 1 : ℕ) * Real.sqrt m *
            (Real.sqrt m + Real.sqrt (m - 1 : ℕ)) := by positivity
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hpos_l]
        linarith
    _ ≤ 2 := by
        rw [← Finset.mul_sum]
        have htel : (∑ m ∈ Finset.Ico 2 N,
            ((Real.sqrt (m - 1 : ℕ))⁻¹ - (Real.sqrt m)⁻¹)) =
            (Real.sqrt (1 : ℕ))⁻¹ - (Real.sqrt (N - 1 : ℕ))⁻¹ := by
          have hN2 : 2 ≤ N := by omega
          have hshift : ∀ k : ℕ, 2 ≤ k →
              (∑ m ∈ Finset.Ico 2 k, ((Real.sqrt (m - 1 : ℕ))⁻¹ - (Real.sqrt m)⁻¹)) =
              (Real.sqrt (1 : ℕ))⁻¹ - (Real.sqrt (k - 1 : ℕ))⁻¹ := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => simp
            | succ k hk ih =>
              rw [Finset.sum_Ico_succ_top hk, ih]
              have hk1 : k + 1 - 1 = k := by omega
              rw [hk1]
              have hkm : k - 1 + 1 = k := by omega
              ring
          exact hshift N hN2
        rw [htel]
        simp only [Nat.cast_one, Real.sqrt_one, inv_one]
        have hnonneg : 0 ≤ (Real.sqrt (N - 1 : ℕ))⁻¹ := by positivity
        linarith

private lemma tsum_nat_rpow_neg_two_le :
    (∑' m : ℕ, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-2 : ℝ)) ≤ 1 := by
  have hsumm : Summable (fun m : ℕ => if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-2 : ℝ)) := by
    have h1 : Summable (fun m : ℕ => (m : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact h1.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by split_ifs <;> [positivity; exact le_rfl])
  refine hsumm.tsum_le_of_sum_le fun s => ?_
  set N := s.sup id + 2
  have hsub : s ⊆ Finset.range N := fun m hm =>
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hm) (by omega))
  calc (∑ m ∈ s, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-2 : ℝ))
      ≤ ∑ m ∈ Finset.range N, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> positivity)
    _ = ∑ m ∈ Finset.Ico 2 N, (m : ℝ) ^ (-2 : ℝ) := by
        have hsub' : Finset.Ico 2 N ⊆ Finset.range N := fun m hm =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
        rw [← Finset.sum_subset hsub']
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hm2 : ¬m < 2 := not_lt.mpr (Finset.mem_Ico.mp hm).1
          simp [hm2]
        · intro m hm hnot
          have hm_lt : m < 2 := by
            simp only [Finset.mem_Ico, Finset.mem_range] at hm hnot; omega
          simp [hm_lt]
    _ ≤ ∑ m ∈ Finset.Ico 2 N, (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        have hmpos : (0 : ℝ) < m := by positivity
        have hm1pos : (0 : ℝ) < (m - 1 : ℕ) := by
          have : 0 < m - 1 := by omega
          exact_mod_cast this
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [Real.rpow_neg hmpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hdiff : ((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹ = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
          field_simp; linarith
        rw [hdiff, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ 1 := by
        have htel : ∀ k : ℕ, 2 ≤ k →
            (∑ m ∈ Finset.Ico 2 k, (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹)) =
            1 - ((k - 1 : ℕ) : ℝ)⁻¹ := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Ico_succ_top hk, ih]
            rw [Nat.add_sub_cancel]; ring
        rw [htel N (by omega)]
        have : 0 ≤ ((N - 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith

private lemma tsum_heightOne_rpow_le_finrank_mul {σ : ℝ} (hσ : 1 < σ) :
    (∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ)) ≤
      (Module.finrank ℚ K : ℝ) *
        (∑' m : ℕ, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-σ)) := by
  classical
  have hsum_v : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ)) := by
    refine ((summable_absNorm_rpow K hσ).comp_injective
      (fun _ _ h => HeightOneSpectrum.ext h)).congr fun v => ?_
    simp [v.ne_bot]
  have hsum_m : Summable (fun m : ℕ => if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-σ)) := by
    have h1 : Summable (fun m : ℕ => (m : ℝ) ^ (-σ)) := Real.summable_nat_rpow.mpr (by linarith)
    exact h1.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by split_ifs <;> [positivity; exact le_rfl])
  have hsum_p : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) := by
    have hcomp : Summable ((fun m : ℕ => if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-σ)) ∘
        (fun p : Nat.Primes => (p : ℕ))) :=
      hsum_m.comp_injective (fun _ _ h => Subtype.ext h)
    refine hcomp.congr fun p => ?_
    have hp2 : ¬(p : ℕ) < 2 := not_lt.mpr p.prop.two_le
    simp only [Function.comp_apply, hp2, ↓reduceIte]
  let e := Equiv.sigmaFiberEquiv (primeUnder K)
  have hsig : Summable (fun q : Σ p : Nat.Primes,
      {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} =>
      (Ideal.absNorm q.2.1.asIdeal : ℝ) ^ (-σ)) :=
    (e.summable_iff (f := fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ))).mpr hsum_v
  rw [← e.tsum_eq]
  change (∑' q : Σ p : Nat.Primes, {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p},
      (Ideal.absNorm q.2.1.asIdeal : ℝ) ^ (-σ)) ≤ _
  rw [hsig.tsum_sigma' (fun p => by
    have : Finite {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} :=
      (finite_primeUnder_fiber K p).to_subtype
    exact Summable.of_finite)]
  have hfib_le : ∀ p : Nat.Primes,
      (∑' v : {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p},
        (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ≤
      (Module.finrank ℚ K : ℝ) * ((p : ℕ) : ℝ) ^ (-σ) := by
    intro p
    let _ : Fintype {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} :=
      (finite_primeUnder_fiber K p).fintype
    rw [tsum_fintype]
    calc (∑ v : {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p},
            (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ))
        ≤ ∑ _v : {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p}, ((p : ℕ) : ℝ) ^ (-σ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hle : (p : ℕ) ≤ Ideal.absNorm v.1.asIdeal := by
            have hvp : (p : ℕ) = (primeUnder K v.1 : ℕ) := congr_arg Subtype.val v.2.symm
            rw [hvp]
            exact primeUnder_le_absNorm K v.1
          exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr p.prop.pos)
            (Nat.cast_le.mpr hle) (by linarith)
      _ = (Nat.card {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} : ℝ) *
            ((p : ℕ) : ℝ) ^ (-σ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ (Module.finrank ℚ K : ℝ) * ((p : ℕ) : ℝ) ^ (-σ) := by
          gcongr
          exact_mod_cast card_primeUnder_fiber_le_finrank K p
  calc (∑' p : Nat.Primes, ∑' v : {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p},
          (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ))
      ≤ ∑' p : Nat.Primes, (Module.finrank ℚ K : ℝ) * ((p : ℕ) : ℝ) ^ (-σ) :=
        Summable.tsum_le_tsum hfib_le
          ((summable_sigma_of_nonneg (fun _ => by positivity)).mp hsig).2
          (hsum_p.mul_left _)
    _ = (Module.finrank ℚ K : ℝ) * ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) := tsum_mul_left
    _ ≤ (Module.finrank ℚ K : ℝ) *
          ∑' m : ℕ, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-σ) := by
        gcongr
        refine hsum_p.tsum_le_of_sum_le fun s => ?_
        have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ)) (s : Set Nat.Primes) :=
          fun _ _ _ _ h => Subtype.ext h
        have himg : (∑ p ∈ s, ((p : ℕ) : ℝ) ^ (-σ)) =
            ∑ m ∈ s.image (fun p : Nat.Primes => (p : ℕ)),
              if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-σ) := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hp2 : ¬(p : ℕ) < 2 := not_lt.mpr p.prop.two_le
          simp only [hp2, ↓reduceIte]
        rw [himg]
        exact hsum_m.sum_le_tsum _ (fun _ _ => by split_ifs <;> positivity)

/-- Uniform upper bound `‖ζ_K(s)‖ ≤ exp (4 * [K : ℚ])` on the half-plane `Re s ≥ 3 / 2`. -/
theorem norm_dedekindZeta_le_exp_four_finrank {s : ℂ} (hs : (3 / 2 : ℝ) ≤ s.re) :
    ‖NumberField.dedekindZeta K s‖ ≤ Real.exp (4 * (Module.finrank ℚ K : ℝ)) := by
  have hs1 : 1 < s.re := by linarith
  have hsum_v : Summable (fun v : HeightOneSpectrum (𝓞 K) => absNormCpow K s v.asIdeal) :=
    (summable_norm_absNormCpow K hs1).of_norm.comp_injective fun _ _ h => HeightOneSpectrum.ext h
  have hlog : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) := by
    refine hsum_v.clog_one_sub.neg.congr fun v => ?_
    simp [absNormCpow, v.ne_bot]
  have hsum_rpow : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(3 / 2 : ℝ))) := by
    refine ((summable_absNorm_rpow K (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
      (fun _ _ h => HeightOneSpectrum.ext h)).congr fun v => ?_
    simp [v.ne_bot]
  rw [← exp_tsum_dedekindZeta K hs1, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  rw [← (Complex.hasSum_re hlog.hasSum).tsum_eq]
  have hterm : ∀ v : HeightOneSpectrum (𝓞 K),
      (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).re ≤
        2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro v
    set q : ℕ := Ideal.absNorm v.asIdeal
    have hq2 : 2 ≤ q := one_lt_absNorm_of_heightOne K v
    have hqpos : (0 : ℝ) < q := by positivity
    set z : ℂ := (q : ℂ) ^ (-s)
    have hzn : ‖z‖ ≤ (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) (by linarith)
    have hq32 : (q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
      have h2le : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (q : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq2) (by positivity)
      have h2gt : (2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_neg hqpos.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (h2gt.trans h2le)
    have hz_half : ‖z‖ ≤ 1 / 2 := hzn.trans hq32
    have h1mz_pos : 0 < 1 - ‖z‖ := by linarith
    have h1mz_le : 1 - ‖z‖ ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      simpa using this
    have h1mz_ne : ‖1 - z‖ > 0 := lt_of_lt_of_le h1mz_pos h1mz_le
    rw [Complex.neg_re, Complex.log_re]
    calc -Real.log ‖1 - z‖
        ≤ -Real.log (1 - ‖z‖) := neg_le_neg (Real.log_le_log h1mz_pos h1mz_le)
      _ = Real.log ((1 - ‖z‖)⁻¹) := (Real.log_inv _).symm
      _ ≤ (1 - ‖z‖)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mz_pos)
      _ = ‖z‖ / (1 - ‖z‖) := by field_simp; ring
      _ ≤ 2 * ‖z‖ := by
          rw [div_le_iff₀ h1mz_pos]
          nlinarith [norm_nonneg z]
      _ ≤ 2 * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
  calc (∑' v : HeightOneSpectrum (𝓞 K),
          (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).re)
      ≤ ∑' v : HeightOneSpectrum (𝓞 K), 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Summable.tsum_le_tsum hterm (Complex.hasSum_re hlog.hasSum).summable (hsum_rpow.mul_left 2)
    _ = 2 * ∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) :=
        tsum_mul_left
    _ ≤ 2 * ((Module.finrank ℚ K : ℝ) *
          (∑' m : ℕ, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-(3 / 2 : ℝ)))) := by
        gcongr
        exact tsum_heightOne_rpow_le_finrank_mul K (by norm_num)
    _ ≤ 2 * ((Module.finrank ℚ K : ℝ) * 2) := by
        gcongr
        exact tsum_nat_rpow_neg_three_halves_le
    _ = 4 * (Module.finrank ℚ K : ℝ) := by ring

/-- Uniform lower bound `exp (-[K : ℚ]) ≤ ‖ζ_K(2 + it)‖` on the vertical line `Re s = 2`. -/
theorem norm_dedekindZeta_ge_exp_neg_finrank (t : ℝ) :
    Real.exp (-(Module.finrank ℚ K : ℝ)) ≤ ‖NumberField.dedekindZeta K (2 + t * I)‖ := by
  set s : ℂ := 2 + t * I
  have hs1 : 1 < s.re := by simp [s]
  have hsum_v : Summable (fun v : HeightOneSpectrum (𝓞 K) => absNormCpow K s v.asIdeal) :=
    (summable_norm_absNormCpow K hs1).of_norm.comp_injective fun _ _ h => HeightOneSpectrum.ext h
  have hlog : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) := by
    refine hsum_v.clog_one_sub.neg.congr fun v => ?_
    simp [absNormCpow, v.ne_bot]
  have hsum_sq : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ)) := by
    refine ((summable_absNorm_rpow K (by norm_num : (1 : ℝ) < 2)).comp_injective
      (fun _ _ h => HeightOneSpectrum.ext h)).congr fun v => ?_
    simp [v.ne_bot]
  rw [← exp_tsum_dedekindZeta K hs1, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  rw [← (Complex.hasSum_re hlog.hasSum).tsum_eq]
  have hterm : ∀ v : HeightOneSpectrum (𝓞 K),
      -((Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ)) ≤
        (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).re := by
    intro v
    set q : ℕ := Ideal.absNorm v.asIdeal
    have hq2 : 2 ≤ q := one_lt_absNorm_of_heightOne K v
    set z : ℂ := (q : ℂ) ^ (-s)
    have hzn : ‖z‖ = (q : ℝ) ^ (-2 : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      simp [s]
    have h1mz_pos : 0 < ‖1 - z‖ := by
      have hlt : ‖z‖ < 1 := by
        rw [hzn]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < q)) (by norm_num)
      have := norm_sub_norm_le (1 : ℂ) z
      simp only [norm_one] at this
      linarith
    have h1mz_le : ‖1 - z‖ ≤ 1 + ‖z‖ := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
        _ = 1 + ‖z‖ := by simp
    rw [Complex.neg_re, Complex.log_re, ← hzn]
    have hlog_le : Real.log ‖1 - z‖ ≤ ‖z‖ := by
      calc Real.log ‖1 - z‖ ≤ Real.log (1 + ‖z‖) := Real.log_le_log h1mz_pos h1mz_le
        _ ≤ (1 + ‖z‖) - 1 := Real.log_le_sub_one_of_pos (by linarith [norm_nonneg z])
        _ = ‖z‖ := by ring
    linarith
  have hle_sum : (∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) := by
    calc (∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ))
        ≤ (Module.finrank ℚ K : ℝ) *
            (∑' m : ℕ, if m < 2 then (0 : ℝ) else (m : ℝ) ^ (-2 : ℝ)) :=
          tsum_heightOne_rpow_le_finrank_mul K (by norm_num)
      _ ≤ (Module.finrank ℚ K : ℝ) * 1 := by
          gcongr
          exact tsum_nat_rpow_neg_two_le
      _ = (Module.finrank ℚ K : ℝ) := mul_one _
  calc -(Module.finrank ℚ K : ℝ)
      ≤ -(∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ)) := by linarith
    _ = ∑' v : HeightOneSpectrum (𝓞 K), -((Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ)) :=
        tsum_neg.symm
    _ ≤ ∑' v : HeightOneSpectrum (𝓞 K),
          (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).re :=
        Summable.tsum_le_tsum hterm hsum_sq.neg (Complex.hasSum_re hlog.hasSum).summable

/-! ### Part 4: Completed Dedekind zeta interface and Phragmén-Lindelöf convexity bound -/

/-- Archimedean scale constant `A_K = √|d_K| / (2^{r₂} · π^{n/2})` for a number field `K`. -/
def archimedeanScale : ℝ :=
  Real.sqrt |(NumberField.discr K : ℝ)| /
    ((2 : ℝ) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      (Real.sqrt Real.pi) ^ Module.finrank ℚ K)

lemma archimedeanScale_pos : 0 < archimedeanScale K := by
  have hd : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  unfold archimedeanScale
  positivity

lemma archimedeanScale_sq_le_abs_discr :
    (archimedeanScale K) ^ 2 ≤ |(NumberField.discr K : ℝ)| := by
  unfold archimedeanScale
  rw [div_pow, Real.sq_sqrt (abs_nonneg _), mul_pow, ← pow_mul, ← pow_mul]
  have hden : (1 : ℝ) ≤
      ((2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces K * 2) *
        (Real.sqrt Real.pi) ^ (Module.finrank ℚ K * 2)) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces K * 2) :=
      one_le_pow₀ (by norm_num)
    have hpi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have h2 : (1 : ℝ) ≤ (Real.sqrt Real.pi) ^ (Module.finrank ℚ K * 2) := one_le_pow₀ hpi
    nlinarith
  exact div_le_self (abs_nonneg _) hden

/-- Archimedean Gamma factor `A_K^s · Γ(s / 2)^{r₁} · Γ(s)^{r₂}`. -/
def gammaFactor (s : ℂ) : ℂ :=
  ((archimedeanScale K : ℂ) ^ s) *
    (Complex.Gamma (s / 2)) ^ NumberField.InfinitePlace.nrRealPlaces K *
    (Complex.Gamma s) ^ NumberField.InfinitePlace.nrComplexPlaces K

/-- Output interface of `ARTIN-B3`: completed Dedekind zeta `ξ` with functional equation
`ξ (1 - s) = ξ s` and Phragmén-Lindelöf strip growth condition on `-1/2 < Re s < 3/2`. -/
structure HasCompletedDedekindZeta (Z ξ : ℂ → ℂ) : Prop where
  isZeta : ERH.IsDedekindZeta K Z
  diff_xi : Differentiable ℂ ξ
  xi_eq : ∀ s : ℂ, (∀ m : ℕ, s ≠ -(m : ℂ)) → s ≠ 1 → ξ s = s * (s - 1) * gammaFactor K s * Z s
  func_eq : ∀ s : ℂ, ξ (1 - s) = ξ s
  strip_growth :
    ∃ c < Real.pi / 2, ∃ B : ℝ,
      (fun s : ℂ => (s - 1) * Z s) =O[
        comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ))]
      fun s : ℂ => Real.exp (B * Real.exp (c * |s.im|))

/-- Clean convexity bound on the vertical strip `1/2 ≤ Re s ≤ 7/2`, with explicit constant `C`. -/
structure HasConvexDedekindZeta (Z : ℂ → ℂ) (C : ℝ) : Prop where
  isZeta : ERH.IsDedekindZeta K Z
  C_pos : 0 < C
  bound : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 7 / 2 → s ≠ 1 →
    ‖(s - 1) * Z s‖ ≤ Real.exp (C * (Real.log |(NumberField.discr K : ℝ)| +
      (Module.finrank ℚ K : ℝ) * Real.log (|s.im| + 2)))

/-- Exact `σ = -1/2` Gamma shift + `PhragmenLindelof.vertical_strip` yields `HasConvexDedekindZeta`
with universal constant `C = 14` (independent of `K`), without needing Stirling's formula. -/
theorem hasConvexDedekindZeta_of_completed {Z ξ : ℂ → ℂ}
    (hcomp : HasCompletedDedekindZeta K Z ξ) :
    HasConvexDedekindZeta K Z 18 := by
  set n : ℕ := Module.finrank ℚ K
  have hn_pos : 1 ≤ n := Module.finrank_pos (R := ℚ) (M := K)
  set D : ℝ := |(NumberField.discr K : ℝ)|
  have hD_ge1 : (1 : ℝ) ≤ D := by
    have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
    dsimp only [D]
    exact_mod_cast h1
  -- Step 1: Bound on `Re s = 3/2`.
  have hbound_right : ∀ s : ℂ, s.re = 3 / 2 →
      ‖(s - 1) * Z s / (s + 2) ^ (n + 1)‖ ≤
        D * Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1) := by
    intro s hs
    have hZeq : Z s = NumberField.dedekindZeta K s := hcomp.isZeta.2 s (by linarith)
    have hZn : ‖Z s‖ ≤ Real.exp (4 * (n : ℝ)) := by
      rw [hZeq]; exact norm_dedekindZeta_le_exp_four_finrank K (by linarith)
    have hs1 : ‖s - 1‖ ≤ |s.im| + 2 := by
      have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      have hre : |(s - 1).re| = 1 / 2 := by
        simp only [Complex.sub_re, Complex.one_re, hs]; norm_num
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
      linarith
    have hs2 : (|s.im| + 2) / 3 ≤ ‖s + 2‖ := by
      have hre2 : (s + 2).re = 7 / 2 := by simp [hs]; norm_num
      have hsq : ‖s + 2‖ ^ 2 = (7 / 2 : ℝ) ^ 2 + s.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre2]; simp; ring
      have hge : ((|s.im| + 2) / 3) ^ 2 ≤ ‖s + 2‖ ^ 2 := by
        rw [hsq]
        have hsq_abs : |s.im| ^ 2 = s.im ^ 2 := sq_abs s.im
        nlinarith [abs_nonneg s.im]
      nlinarith [norm_nonneg (s + 2), abs_nonneg s.im]
    have hs2_ge1 : (1 : ℝ) ≤ ‖s + 2‖ := by
      have := Complex.abs_re_le_norm (s + 2)
      have hre2 : (s + 2).re = 7 / 2 := by simp [hs]; norm_num
      rw [hre2] at this
      norm_num at this
      linarith
    have hnum_div : ‖s - 1‖ / ‖s + 2‖ ^ (n + 1) ≤ (3 : ℝ) ^ (n + 1) := by
      have hpow : (|s.im| + 2) / 3 ≤ ‖s + 2‖ ^ (n + 1) :=
        hs2.trans (le_self_pow₀ hs2_ge1 (Nat.succ_ne_zero n))
      have hpos : 0 < ‖s + 2‖ ^ (n + 1) := by positivity
      rw [div_le_iff₀ hpos]
      have h3le : (3 : ℝ) ≤ (3 : ℝ) ^ (n + 1) :=
        le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_ne_zero n)
      nlinarith [abs_nonneg s.im]
    rw [norm_div, norm_mul, norm_pow,
      show ‖s - 1‖ * ‖Z s‖ / ‖s + 2‖ ^ (n + 1) = ‖Z s‖ * (‖s - 1‖ / ‖s + 2‖ ^ (n + 1)) by ring]
    calc ‖Z s‖ * (‖s - 1‖ / ‖s + 2‖ ^ (n + 1))
        ≤ Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1) := by gcongr
      _ ≤ D * Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) hD_ge1
  -- Step 2: Bound on `Re s = -1/2` via exact Gamma shift `1 - s = conj s + 2`.
  have hbound_left : ∀ s : ℂ, s.re = -1 / 2 →
      ‖(s - 1) * Z s / (s + 2) ^ (n + 1)‖ ≤
        D * Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1) := by
    intro s hs
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; norm_num at hs
    have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; norm_num at hs
    have h1ms_re : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
    have h1ms_np : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := fun m h => by
      have hre := congr_arg Complex.re h
      simp only [h1ms_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hs_np : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h => by
      have hre := congr_arg Complex.re h
      simp only [hs, Complex.neg_re, Complex.natCast_re] at hre
      have hm : (2 * m : ℕ) = 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 1)
      omega
    have h1ms1 : 1 - s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1ms_re; norm_num at h1ms_re
    have hfe := hcomp.func_eq s
    rw [hcomp.xi_eq (1 - s) h1ms_np h1ms1, hcomp.xi_eq s hs_np hs1] at hfe
    have hpoly : (1 - s) * (1 - s - 1) = s * (s - 1) := by ring
    rw [hpoly] at hfe
    have hmul_ne : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    have hgf_eq : gammaFactor K s * Z s = gammaFactor K (1 - s) * Z (1 - s) := by
      have h1 : s * (s - 1) * (gammaFactor K s * Z s) =
          s * (s - 1) * (gammaFactor K (1 - s) * Z (1 - s)) := by
        calc s * (s - 1) * (gammaFactor K s * Z s)
            = s * (s - 1) * gammaFactor K s * Z s := by ring
          _ = s * (s - 1) * gammaFactor K (1 - s) * Z (1 - s) := hfe.symm
          _ = s * (s - 1) * (gammaFactor K (1 - s) * Z (1 - s)) := by ring
      exact mul_left_cancel₀ hmul_ne h1
    -- Exact Gamma shifts at `Re s = -1/2`: `1 - s = conj s + 2`, `(1 - s)/2 = conj s / 2 + 1`.
    have h1ms_conj : 1 - s = starRingEnd ℂ s + 2 := by
      apply Complex.ext
      · simp [hs]; norm_num
      · simp
    have hconj_ne0 : starRingEnd ℂ s ≠ 0 := by
      intro h; apply hs0; exact (map_eq_zero (starRingEnd ℂ)).mp h
    have hconj1_ne0 : starRingEnd ℂ s + 1 ≠ 0 := by
      intro h
      have := congr_arg Complex.re h
      simp [hs] at this
      norm_num at this
    have hconj2_ne0 : starRingEnd ℂ s / 2 ≠ 0 := div_ne_zero hconj_ne0 two_ne_zero
    have hG1 : Complex.Gamma (1 - s) =
        (starRingEnd ℂ s + 1) * starRingEnd ℂ s * Complex.Gamma (starRingEnd ℂ s) := by
      rw [h1ms_conj, show starRingEnd ℂ s + 2 = (starRingEnd ℂ s + 1) + 1 by ring,
        Complex.Gamma_add_one _ hconj1_ne0, Complex.Gamma_add_one _ hconj_ne0]
      ring
    have hG2 : Complex.Gamma ((1 - s) / 2) =
        (starRingEnd ℂ s / 2) * Complex.Gamma (starRingEnd ℂ s / 2) := by
      rw [h1ms_conj, show (starRingEnd ℂ s + 2) / 2 = starRingEnd ℂ s / 2 + 1 by ring,
        Complex.Gamma_add_one _ hconj2_ne0]
    have hG_ne0 : Complex.Gamma s ≠ 0 := by
      refine Complex.Gamma_ne_zero fun m hm => ?_
      have hre := congr_arg Complex.re hm
      simp only [hs, Complex.neg_re, Complex.natCast_re] at hre
      have h2m : (-1 : ℝ) = -2 * (m : ℝ) := by linarith
      have hnat : (2 * m : ℕ) = 1 := by exact_mod_cast (by linarith : (2 * (m : ℝ)) = 1)
      omega
    have hGhalf_ne0 : Complex.Gamma (s / 2) ≠ 0 := by
      refine Complex.Gamma_ne_zero fun m hm => ?_
      have hre := congr_arg Complex.re hm
      simp only [Complex.div_ofNat_re, hs, Complex.neg_re, Complex.natCast_re] at hre
      have hnat : (4 * m : ℕ) = 1 := by exact_mod_cast (by linarith : (4 * (m : ℝ)) = 1)
      omega
    have hnorm_G1 : ‖Complex.Gamma (1 - s)‖ =
        ‖starRingEnd ℂ s + 1‖ * ‖starRingEnd ℂ s‖ * ‖Complex.Gamma s‖ := by
      rw [hG1, norm_mul, norm_mul, Complex.Gamma_conj, Complex.norm_conj]
      simp only [Complex.norm_conj]
    have hnorm_G2 : ‖Complex.Gamma ((1 - s) / 2)‖ =
        ‖starRingEnd ℂ s / 2‖ * ‖Complex.Gamma (s / 2)‖ := by
      have hdiv_conj : starRingEnd ℂ s / 2 = starRingEnd ℂ (s / 2) := by
        rw [map_div₀, map_ofNat]
      rw [hG2, norm_mul, hdiv_conj, Complex.Gamma_conj, Complex.norm_conj,
        Complex.norm_conj]
    have hnorm_A : ‖(archimedeanScale K : ℂ) ^ (1 - s)‖ /
        ‖(archimedeanScale K : ℂ) ^ s‖ = (archimedeanScale K) ^ 2 := by
      have hApos := archimedeanScale_pos K
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hApos, Complex.norm_cpow_eq_rpow_re_of_pos hApos,
        h1ms_re, hs, ← Real.rpow_sub hApos]
      norm_num
    have hZ_norm : ‖Z s‖ = (archimedeanScale K) ^ 2 *
        ‖starRingEnd ℂ s / 2‖ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (‖starRingEnd ℂ s + 1‖ * ‖starRingEnd ℂ s‖) ^
          NumberField.InfinitePlace.nrComplexPlaces K *
        ‖Z (1 - s)‖ := by
      have hnorm_eq := congr_arg norm hgf_eq
      simp only [gammaFactor, norm_mul, norm_pow, hnorm_G1, hnorm_G2, mul_pow] at hnorm_eq
      have hApos := archimedeanScale_pos K
      have hAn_ne : ‖(archimedeanScale K : ℂ) ^ s‖ ≠ 0 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hApos]
        exact (Real.rpow_pos_of_pos hApos _).ne'
      have hG1_ne : ‖Complex.Gamma s‖ ^ NumberField.InfinitePlace.nrComplexPlaces K ≠ 0 :=
        pow_ne_zero _ (norm_ne_zero_iff.mpr hG_ne0)
      have hG2_ne : ‖Complex.Gamma (s / 2)‖ ^ NumberField.InfinitePlace.nrRealPlaces K ≠ 0 :=
        pow_ne_zero _ (norm_ne_zero_iff.mpr hGhalf_ne0)
      have h1 : ‖(archimedeanScale K : ℂ) ^ (1 - s)‖ =
          (archimedeanScale K) ^ 2 * ‖(archimedeanScale K : ℂ) ^ s‖ := by
        rw [← hnorm_A, div_mul_cancel₀ _ hAn_ne]
      rw [h1] at hnorm_eq
      have hfac_ne : ‖(archimedeanScale K : ℂ) ^ s‖ *
          ‖Complex.Gamma (s / 2)‖ ^ NumberField.InfinitePlace.nrRealPlaces K *
          ‖Complex.Gamma s‖ ^ NumberField.InfinitePlace.nrComplexPlaces K ≠ 0 :=
        mul_ne_zero (mul_ne_zero hAn_ne hG2_ne) hG1_ne
      apply mul_left_cancel₀ hfac_ne
      linear_combination hnorm_eq
    have hZ1ms : ‖Z (1 - s)‖ ≤ Real.exp (4 * (n : ℝ)) := by
      rw [hcomp.isZeta.2 (1 - s) (by linarith)]
      exact norm_dedekindZeta_le_exp_four_finrank K (by linarith)
    have hs2_lb : (|s.im| + 2) / 3 ≤ ‖s + 2‖ := by
      have hre2 : (s + 2).re = 3 / 2 := by simp [hs]; norm_num
      have hsq : ‖s + 2‖ ^ 2 = (3 / 2 : ℝ) ^ 2 + s.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre2]; simp; ring
      have hge : ((|s.im| + 2) / 3) ^ 2 ≤ ‖s + 2‖ ^ 2 := by
        rw [hsq]
        have hsq_abs : |s.im| ^ 2 = s.im ^ 2 := sq_abs s.im
        nlinarith [abs_nonneg s.im]
      nlinarith [norm_nonneg (s + 2), abs_nonneg s.im]
    have hnorm_s : ‖starRingEnd ℂ s‖ ≤ |s.im| + 2 := by
      rw [Complex.norm_conj]
      have h1 := Complex.norm_le_abs_re_add_abs_im s
      rw [hs] at h1
      norm_num at h1
      linarith
    have hnorm_s1 : ‖starRingEnd ℂ s + 1‖ ≤ |s.im| + 2 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (starRingEnd ℂ s + 1)
      have hre : (starRingEnd ℂ s + 1).re = 1 / 2 := by simp [hs]; norm_num
      have him : (starRingEnd ℂ s + 1).im = -s.im := by simp
      rw [hre, him, abs_neg] at h1
      norm_num at h1
      linarith
    have hnorm_shalf : ‖starRingEnd ℂ s / 2‖ ≤ |s.im| + 2 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_nonneg (starRingEnd ℂ s)]
    have hnorm_sm1 : ‖s - 1‖ ≤ |s.im| + 2 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (s - 1)
      have hre : (s - 1).re = -3 / 2 := by simp [hs]; norm_num
      have him : (s - 1).im = s.im := by simp
      rw [hre, him] at h1
      norm_num at h1
      linarith
    have hr12 : NumberField.InfinitePlace.nrRealPlaces K +
        2 * NumberField.InfinitePlace.nrComplexPlaces K = n :=
      NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    have hgamma_le :
        ‖starRingEnd ℂ s / 2‖ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (‖starRingEnd ℂ s + 1‖ * ‖starRingEnd ℂ s‖) ^
          NumberField.InfinitePlace.nrComplexPlaces K ≤ (|s.im| + 2) ^ n := by
      have h1 : ‖starRingEnd ℂ s / 2‖ ^ NumberField.InfinitePlace.nrRealPlaces K ≤
          (|s.im| + 2) ^ NumberField.InfinitePlace.nrRealPlaces K :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_shalf _
      have h2 : (‖starRingEnd ℂ s + 1‖ * ‖starRingEnd ℂ s‖) ^
          NumberField.InfinitePlace.nrComplexPlaces K ≤
          (|s.im| + 2) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) := by
        rw [pow_mul, sq]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul hnorm_s1 hnorm_s (norm_nonneg _) (by positivity)) _
      calc _ ≤ (|s.im| + 2) ^ NumberField.InfinitePlace.nrRealPlaces K *
              (|s.im| + 2) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (|s.im| + 2) ^ (NumberField.InfinitePlace.nrRealPlaces K +
              2 * NumberField.InfinitePlace.nrComplexPlaces K) := (pow_add _ _ _).symm
        _ = (|s.im| + 2) ^ n := by rw [hr12]
    have hnum_le : ‖(s - 1) * Z s‖ ≤ D * Real.exp (4 * (n : ℝ)) * (|s.im| + 2) ^ (n + 1) := by
      rw [norm_mul, hZ_norm]
      have hA2 := archimedeanScale_sq_le_abs_discr K
      calc ‖s - 1‖ * ((archimedeanScale K) ^ 2 *
            ‖starRingEnd ℂ s / 2‖ ^ NumberField.InfinitePlace.nrRealPlaces K *
            (‖starRingEnd ℂ s + 1‖ * ‖starRingEnd ℂ s‖) ^
              NumberField.InfinitePlace.nrComplexPlaces K * ‖Z (1 - s)‖)
          = (archimedeanScale K) ^ 2 * ‖Z (1 - s)‖ *
            (‖s - 1‖ * (‖starRingEnd ℂ s / 2‖ ^ NumberField.InfinitePlace.nrRealPlaces K *
            (‖starRingEnd ℂ s + 1‖ * ‖starRingEnd ℂ s‖) ^
              NumberField.InfinitePlace.nrComplexPlaces K)) := by ring
        _ ≤ D * Real.exp (4 * (n : ℝ)) * ((|s.im| + 2) * (|s.im| + 2) ^ n) := by
            gcongr
        _ = D * Real.exp (4 * (n : ℝ)) * (|s.im| + 2) ^ (n + 1) := by
            rw [pow_succ']
    have hden_ge : ((|s.im| + 2) / 3) ^ (n + 1) ≤ ‖s + 2‖ ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hs2_lb (n + 1)
    have hden_pos : 0 < ‖s + 2‖ ^ (n + 1) := by
      have : 0 < (|s.im| + 2) / 3 := by positivity
      exact lt_of_lt_of_le (pow_pos this _) hden_ge
    rw [norm_div, norm_pow, div_le_iff₀ hden_pos]
    calc ‖(s - 1) * Z s‖
        ≤ D * Real.exp (4 * (n : ℝ)) * (|s.im| + 2) ^ (n + 1) := hnum_le
      _ = D * Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1) * ((|s.im| + 2) / 3) ^ (n + 1) := by
          rw [div_pow]; field_simp
      _ ≤ D * Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1) * ‖s + 2‖ ^ (n + 1) := by
          gcongr
  -- Step 3: Apply `PhragmenLindelof.vertical_strip` to `F s = (s - 1) * Z s / (s + 2)^(n + 1)`
  -- (using removable singularity at `s = 1` via `hcomp.xi_eq`).
  let g : ℂ → ℂ := fun s =>
    if s = 1 then (NumberField.dedekindZeta_residue K : ℂ) else (s - 1) * Z s
  have hg_diff : DifferentiableOn ℂ g (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) (2 : ℝ)) := by
    have hmem1 : (1 : ℂ) ∈ Complex.re ⁻¹' Set.Ioo (-1 : ℝ) (2 : ℝ) := by
      simp only [Set.mem_preimage, Complex.one_re, Set.mem_Ioo]; norm_num
    have hopen : IsOpen (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) (2 : ℝ)) :=
      isOpen_Ioo.preimage Complex.continuous_re
    -- Express `g` near `s = 1` via `ξ s / (s * gammaFactor K s)` which is holomorphic at `1`.
    have hdiff_compl :
        DifferentiableOn ℂ g ((Complex.re ⁻¹' Set.Ioo (-1 : ℝ) (2 : ℝ)) \ {1}) := by
      intro s hs
      have hs1 : s ≠ 1 := hs.2
      have hZat : DifferentiableAt ℂ Z s :=
        hcomp.isZeta.1.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)
      have hmul_at : DifferentiableAt ℂ (fun w => (w - 1) * Z w) s :=
        ((differentiableAt_id.sub (differentiableAt_const 1)).mul hZat)
      have hev : g =ᶠ[𝓝 s] fun w => (w - 1) * Z w := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
        have hw1 : w ≠ 1 := hw
        simp [g, hw1]
      exact (hmul_at.congr_of_eventuallyEq hev).differentiableWithinAt
    have hdiff_at1 : DifferentiableAt ℂ g 1 := by
      let q : ℂ → ℂ := fun s => ξ s / (s * gammaFactor K s)
      have hgf1_ne : gammaFactor K 1 ≠ 0 := by
        unfold gammaFactor
        have hApos := archimedeanScale_pos K
        have h1 : (archimedeanScale K : ℂ) ^ (1 : ℂ) ≠ 0 := by
          simp [hApos.ne']
        have h2 : Complex.Gamma ((1 : ℂ) / 2) ≠ 0 := by
          refine Complex.Gamma_ne_zero fun m hm => ?_
          have hre := congr_arg Complex.re hm
          simp only [Complex.div_ofNat_re, Complex.one_re, Complex.neg_re,
            Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have h3 : Complex.Gamma (1 : ℂ) ≠ 0 := by simp [Complex.Gamma_one]
        exact mul_ne_zero (mul_ne_zero h1 (pow_ne_zero _ h2)) (pow_ne_zero _ h3)
      have hgf_diff1 : DifferentiableAt ℂ (gammaFactor K) 1 := by
        unfold gammaFactor
        have hApos := archimedeanScale_pos K
        have hd1 : DifferentiableAt ℂ (fun s : ℂ => (archimedeanScale K : ℂ) ^ s) 1 :=
          differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hApos.ne'))
        have hd2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) 1 := by
          refine DifferentiableAt.comp (1 : ℂ) (Complex.differentiableAt_Gamma _ ?_)
            (differentiableAt_id.div_const 2)
          intro m hm
          have hre := congr_arg Complex.re hm
          simp only [Complex.div_ofNat_re, Complex.one_re, Complex.neg_re,
            Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have hd3 : DifferentiableAt ℂ Complex.Gamma 1 := by
          refine Complex.differentiableAt_Gamma 1 fun m hm => ?_
          have hre := congr_arg Complex.re hm
          simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        exact (hd1.mul (hd2.pow _)).mul (hd3.pow _)
      have hq_diff : DifferentiableAt ℂ q 1 :=
        (hcomp.diff_xi 1).div (differentiableAt_id.mul hgf_diff1) (by simp [hgf1_ne])
      have hq_eq_g_ne : ∀ᶠ s in 𝓝[≠] (1 : ℂ), g s = q s := by
        have hnhds : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
        have hgf_ne_ev : ∀ᶠ s in 𝓝 (1 : ℂ), gammaFactor K s ≠ 0 :=
          hgf_diff1.continuousAt.eventually_ne hgf1_ne
        filter_upwards [nhdsWithin_le_nhds hnhds, nhdsWithin_le_nhds hgf_ne_ev,
          self_mem_nhdsWithin] with s hs_pos hgf_ne hs1
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs_pos hs1
        have hs_np : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h => by
          have hre := congr_arg Complex.re h
          simp only [Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have hs0 : s ≠ 0 := by simpa using hs_np 0
        have hxi := hcomp.xi_eq s hs_np hs1
        simp only [g, hs1, ↓reduceIte, q, hxi]
        have hden : s * gammaFactor K s ≠ 0 := mul_ne_zero hs0 hgf_ne
        field_simp
      have hq1 : q 1 = (NumberField.dedekindZeta_residue K : ℂ) := by
        have h1 : Tendsto (fun x : ℝ => q (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (q 1)) := by
          have hc := hq_diff.continuousAt.tendsto
          have hofR : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          exact hc.comp hofR
        have h2 : Tendsto (fun x : ℝ => q (x : ℂ)) (𝓝[>] (1 : ℝ))
            (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
          have h3 := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
          have hmap : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
            filter_upwards [self_mem_nhdsWithin] with x hx
            simp only [Set.mem_Ioi] at hx
            intro h
            have h1 : (x : ℂ) = 1 := Set.mem_singleton_iff.mp h
            have hre := congr_arg Complex.re h1
            simp at hre
            linarith
          refine h3.congr' ?_
          filter_upwards [self_mem_nhdsWithin, hmap.eventually hq_eq_g_ne] with x hx hgx
          simp only [Set.mem_Ioi] at hx
          have hx1 : (x : ℂ) ≠ 1 := by
            intro h; have := congr_arg Complex.re h; simp at this; linarith
          rw [← hgx]
          simp only [g, hx1, ↓reduceIte]
          rw [hcomp.isZeta.2 (x : ℂ) (by simpa using hx)]
        have : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        exact tendsto_nhds_unique h1 h2
      have hge : g =ᶠ[𝓝 (1 : ℂ)] q := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        rw [eventually_nhdsWithin_iff] at hq_eq_g_ne
        refine ⟨{s | s ≠ 1 → g s = q s}, hq_eq_g_ne, fun s hs => ?_⟩
        by_cases h1 : s = 1
        · subst h1; simp [g, hq1]
        · exact hs h1
      exact hq_diff.congr_of_eventuallyEq hge
    intro s hs
    by_cases h1 : s = 1
    · subst h1; exact hdiff_at1.differentiableWithinAt
    · exact (hdiff_compl.differentiableAt
        ((hopen.sdiff isClosed_singleton).mem_nhds ⟨hs, h1⟩)).differentiableWithinAt
  let F : ℂ → ℂ := fun s => g s / (s + 2) ^ (n + 1)
  have hF_diff : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ)) := by
    have hF_open : DifferentiableOn ℂ F (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) (2 : ℝ)) := by
      refine hg_diff.div (fun s _ => ((differentiableAt_id.add (differentiableAt_const 2)).pow
        (n + 1)).differentiableWithinAt) fun s hs => ?_
      refine pow_ne_zero _ fun h => ?_
      have hre := congr_arg Complex.re h
      simp only [Set.mem_preimage, Set.mem_Ioo] at hs
      simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
      linarith
    have hsub : closure (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ)) ⊆
        Complex.re ⁻¹' Set.Ioo (-1 : ℝ) (2 : ℝ) := by
      have hcl : closure (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ)) ⊆
          Complex.re ⁻¹' Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) :=
        (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
          (Set.preimage_mono Set.Ioo_subset_Icc_self)
      exact hcl.trans (Set.preimage_mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    exact ⟨hF_open.mono (Set.preimage_mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩),
      hF_open.continuousOn.mono hsub⟩
  have hF_growth : ∃ c < Real.pi / ((3 / 2 : ℝ) - (-1 / 2 : ℝ)), ∃ B : ℝ,
      F =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
        𝓟 (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ))]
      fun z : ℂ => Real.exp (B * Real.exp (c * |z.im|)) := by
    rcases hcomp.strip_growth with ⟨c, hc, B, hO⟩
    refine ⟨c, by linarith, B, ?_⟩
    have hbound_inv : (fun s : ℂ => ((s + 2) ^ (n + 1))⁻¹) =O[
        comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ))] fun _ => (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      refine Filter.mem_inf_of_right ?_
      intro s hs
      simp only [Set.mem_preimage, Set.mem_Ioo] at hs
      have hs2 : (1 : ℝ) ≤ ‖s + 2‖ := by
        have hre : (3 / 2 : ℝ) < (s + 2).re := by simp; linarith [hs.1]
        have := Complex.abs_re_le_norm (s + 2)
        have : (3 / 2 : ℝ) ≤ |(s + 2).re| := le_trans hre.le (le_abs_self _)
        linarith
      have hpow : (1 : ℝ) ≤ ‖s + 2‖ ^ (n + 1) := one_le_pow₀ hs2
      simp only [norm_inv, norm_pow, norm_one, mul_one]
      exact inv_le_one_of_one_le₀ hpow
    have hcongr : F =ᶠ[comap (_root_.abs ∘ Complex.im) atTop ⊓
        𝓟 (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) (3 / 2 : ℝ))]
        fun s => ((s - 1) * Z s) * ((s + 2) ^ (n + 1))⁻¹ := by
      have him1 : {s : ℂ | 1 < |s.im|} ∈ comap (_root_.abs ∘ Complex.im) atTop :=
        ⟨Set.Ioi 1, Filter.Ioi_mem_atTop 1, fun _ h => h⟩
      refine Filter.mem_inf_of_left (Filter.mem_of_superset him1 fun s hs => ?_)
      have hs1 : s ≠ 1 := by
        intro h; subst h; simp only [Set.mem_ofPred_eq, Complex.one_im, abs_zero] at hs
        linarith
      change F s = ((s - 1) * Z s) * ((s + 2) ^ (n + 1))⁻¹
      simp only [F, g, hs1, ↓reduceIte, div_eq_mul_inv]
    have hmul := hO.mul hbound_inv
    simpa [mul_one] using hmul.congr' hcongr.symm (Filter.Eventually.of_forall fun _ => rfl)
  set M : ℝ := D * Real.exp (4 * (n : ℝ)) * (3 : ℝ) ^ (n + 1)
  have hF_le : ∀ s : ℂ, (-1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 → ‖F s‖ ≤ M := by
    intro s hsa hsb
    refine PhragmenLindelof.vertical_strip hF_diff hF_growth ?_ ?_ hsa hsb
    · intro z hz
      have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz; norm_num at hz
      simpa [F, g, hz1] using hbound_left z hz
    · intro z hz
      have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz; norm_num at hz
      simpa [F, g, hz1] using hbound_right z hz
  -- Step 4: Conclude the exponential convexity bound on `1/2 ≤ Re s ≤ 7/2`.
  refine ⟨hcomp.isZeta, by norm_num, fun s hs_lo hs_hi hs1 => ?_⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (|s.im| + 2) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im]))
  have hD_log : Real.exp (Real.log D) = D := Real.exp_log (by linarith)
  by_cases hmid : s.re ≤ 3 / 2
  · have hFs := hF_le s (by linarith) hmid
    simp only [F, g, hs1, ↓reduceIte, norm_div, norm_pow] at hFs
    have hs2_ub : ‖s + 2‖ ≤ 2 * (|s.im| + 2) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (s + 2)
      have hre : |(s + 2).re| ≤ 7 / 2 := by
        simp only [Complex.add_re, Complex.re_ofNat]
        rw [abs_of_nonneg (by linarith)]
        linarith
      simp only [Complex.add_im, Complex.im_ofNat, add_zero] at h1
      linarith [abs_nonneg s.im]
    have hden_pos : 0 < ‖s + 2‖ ^ (n + 1) := by
      have : (2 : ℝ) < (s + 2).re := by simp; linarith
      have : 0 < ‖s + 2‖ := lt_of_lt_of_le (by linarith)
        ((le_abs_self _).trans (Complex.abs_re_le_norm (s + 2)))
      positivity
    rw [div_le_iff₀ hden_pos] at hFs
    have hprod_le : ‖(s - 1) * Z s‖ ≤ M * (2 * (|s.im| + 2)) ^ (n + 1) :=
      hFs.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hs2_ub _) (by positivity))
    -- Bound `M * (2 * (|t| + 2))^(n+1) ≤ exp(18 * (log D + n * log(|t|+2)))`.
    have h6_le : (6 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2.71828 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith
    have h2_le_t : (2 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
    have hM_simp : M * (2 * (|s.im| + 2)) ^ (n + 1) =
        D * Real.exp (4 * (n : ℝ)) * (6 : ℝ) ^ (n + 1) * (|s.im| + 2) ^ (n + 1) := by
      rw [show (6 : ℝ) = 3 * 2 by norm_num]
      simp only [M, mul_pow]
      ring
    rw [hM_simp] at hprod_le
    have h6pow : (6 : ℝ) ^ (n + 1) ≤ Real.exp (2 * ((n : ℝ) + 1)) := by
      calc (6 : ℝ) ^ (n + 1) ≤ (Real.exp 2) ^ (n + 1) := pow_le_pow_left₀ (by norm_num) h6_le _
        _ = Real.exp ((n + 1 : ℕ) * 2) := (Real.exp_nat_mul 2 (n + 1)).symm
        _ = Real.exp (2 * ((n : ℝ) + 1)) := by push_cast; ring_nf
    have hexp_t : (|s.im| + 2) ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Real.log (|s.im| + 2)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
      push_cast; ring_nf
    have hlogD_nonneg : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    calc ‖(s - 1) * Z s‖
        ≤ D * Real.exp (4 * (n : ℝ)) * Real.exp (2 * ((n : ℝ) + 1)) *
            Real.exp (((n : ℝ) + 1) * Real.log (|s.im| + 2)) := by
          rw [← hexp_t]
          exact hprod_le.trans (by gcongr)
      _ = Real.exp (Real.log D + 4 * (n : ℝ) + 2 * ((n : ℝ) + 1) +
            ((n : ℝ) + 1) * Real.log (|s.im| + 2)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, hD_log]
      _ ≤ Real.exp (18 * (Real.log D + (n : ℝ) * Real.log (|s.im| + 2))) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith
  · push Not at hmid
    have hZeq : Z s = NumberField.dedekindZeta K s := hcomp.isZeta.2 s (by linarith)
    have hZn : ‖Z s‖ ≤ Real.exp (4 * (n : ℝ)) := by
      rw [hZeq]; exact norm_dedekindZeta_le_exp_four_finrank K hmid.le
    have hsm1 : ‖s - 1‖ ≤ 2 * (|s.im| + 2) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (s - 1)
      have hre : |(s - 1).re| ≤ 5 / 2 := by
        simp only [Complex.sub_re, Complex.one_re]
        rw [abs_of_nonneg (by linarith)]
        linarith
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
      linarith [abs_nonneg s.im]
    have h2_le_exp : 2 * (|s.im| + 2) ≤ Real.exp (2 * Real.log (|s.im| + 2)) := by
      have h1 : 2 * (|s.im| + 2) ≤ (|s.im| + 2) ^ 2 := by nlinarith [abs_nonneg s.im]
      calc 2 * (|s.im| + 2) ≤ (|s.im| + 2) ^ 2 := h1
        _ = Real.exp (2 * Real.log (|s.im| + 2)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith [abs_nonneg s.im])]
            push_cast; ring_nf
    have hlogD_nonneg : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    calc ‖(s - 1) * Z s‖ = ‖s - 1‖ * ‖Z s‖ := norm_mul _ _
      _ ≤ Real.exp (2 * Real.log (|s.im| + 2)) * Real.exp (4 * (n : ℝ)) :=
          mul_le_mul (hsm1.trans h2_le_exp) hZn (norm_nonneg _) (by positivity)
      _ = Real.exp (2 * Real.log (|s.im| + 2) + 4 * (n : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (18 * (Real.log D + (n : ℝ) * Real.log (|s.im| + 2))) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith

/-! ### Part 5: Dedekind von Mangoldt function, Chebyshev `psiDedekind`, and `-ζ_K'/ζ_K` -/

/-- The Dedekind von Mangoldt function of a number field `K`:
`Λ_K(n) = ∑_{P, m ≥ 1, N(P)^m = n} log (N(P))`. -/
def dedekindVonMangoldt (n : ℕ) : ℝ :=
  open scoped Classical in
  ∑' v : HeightOneSpectrum (𝓞 K),
    if ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n then
      Real.log (Ideal.absNorm v.asIdeal)
    else 0

/-- The Dedekind Chebyshev prime-ideal counting function `ψ_K(x) = ∑_{1 ≤ n < x} Λ_K(n)`. -/
def psiDedekind (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range ⌈x⌉₊, dedekindVonMangoldt K n

lemma dedekindVonMangoldt_nonneg (n : ℕ) : 0 ≤ dedekindVonMangoldt K n := by
  refine tsum_nonneg fun v => ?_
  split_ifs
  · exact Real.log_nonneg (by exact_mod_cast (one_lt_absNorm_of_heightOne K v).le)
  · exact le_rfl

lemma dedekindVonMangoldt_zero : dedekindVonMangoldt K 0 = 0 := by
  unfold dedekindVonMangoldt
  have hne : ∀ v : HeightOneSpectrum (𝓞 K),
      ¬∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = 0 := by
    rintro v ⟨m, _, hm⟩
    have h1 := one_lt_absNorm_of_heightOne K v
    exact (pow_ne_zero m (by omega)) hm
  rw [tsum_congr (fun v => ite_eq_right (fun h => absurd h (hne v))), tsum_zero]

lemma dedekindVonMangoldt_one : dedekindVonMangoldt K 1 = 0 := by
  unfold dedekindVonMangoldt
  have hne : ∀ v : HeightOneSpectrum (𝓞 K),
      ¬∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = 1 := by
    rintro v ⟨m, hm1, hm⟩
    have h1 := one_lt_absNorm_of_heightOne K v
    have hgt : 1 < (Ideal.absNorm v.asIdeal) ^ m := one_lt_pow₀ h1 (by omega)
    omega
  rw [tsum_congr (fun v => ite_eq_right (fun h => absurd h (hne v))), tsum_zero]

lemma finite_heightOne_pow_eq (n : ℕ) :
    Set.Finite {v : HeightOneSpectrum (𝓞 K) |
      ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n} := by
  by_cases hn0 : n = 0
  · subst hn0
    refine Set.finite_empty.subset fun v ⟨m, _, hm⟩ => ?_
    have := one_lt_absNorm_of_heightOne K v
    exact (pow_ne_zero m (by omega)) hm
  · have hfin : (⋃ k ∈ Finset.Icc 1 n, {I : Ideal (𝓞 K) | Ideal.absNorm I = k}).Finite :=
      (Finset.finite_toSet _).biUnion fun k _ => Ideal.finite_setOfPred_absNorm_eq k
    refine (hfin.preimage (f := fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
      (fun _ _ _ _ h => HeightOneSpectrum.ext h)).subset fun v ⟨m, hm1, hm⟩ => ?_
    have h1 := one_lt_absNorm_of_heightOne K v
    have hle : Ideal.absNorm v.asIdeal ≤ n := by
      calc Ideal.absNorm v.asIdeal = (Ideal.absNorm v.asIdeal) ^ 1 := (pow_one _).symm
        _ ≤ (Ideal.absNorm v.asIdeal) ^ m := Nat.pow_le_pow_right (by omega) hm1
        _ = n := hm
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, hle⟩) rfl

/-- Elementary upper bound `Λ_K(n) ≤ [K : ℚ] * log n` for every `n ≥ 1`. -/
theorem dedekindVonMangoldt_le {n : ℕ} (hn : 1 ≤ n) :
    dedekindVonMangoldt K n ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
  classical
  by_cases hn1 : n = 1
  · subst hn1; simp [dedekindVonMangoldt_one]
  -- If `Λ_K(n) > 0`, every contributing `v` has `primeUnder K v ∣ n`, and in fact `n` is a power
  -- of a single rational prime `p`, so all contributing `v` lie in the fiber over `p` (`≤ [K:ℚ]`).
  by_cases hex : ∃ v : HeightOneSpectrum (𝓞 K),
      ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n
  · rcases hex with ⟨v₀, m₀, hm₀, heq₀⟩
    set p : Nat.Primes := primeUnder K v₀
    have hp_eq : ∀ v : HeightOneSpectrum (𝓞 K),
        (∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n) → primeUnder K v = p := by
      intro v ⟨m, hm, heq⟩
      -- `absNorm v.asIdeal` is a power of `primeUnder K v`!
      have hpow_v : ∀ w : HeightOneSpectrum (𝓞 K),
          ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm w.asIdeal = (primeUnder K w : ℕ) ^ f := by
        intro w
        have : w.asIdeal.IsMaximal := w.isMaximal
        have : w.asIdeal.IsPrime := w.isPrime
        have : w.asIdeal.LiesOver (Ideal.span {((primeUnder K w : ℕ) : ℤ)}) :=
          ⟨(under_eq_span_primeUnder K w).symm⟩
        refine ⟨w.asIdeal.inertiaDeg ℤ, w.asIdeal.inertiaDeg_pos ℤ, ?_⟩
        simpa using (Ideal.natAbs_pow_inertiaDeg ((primeUnder K w : ℕ) : ℤ) w.asIdeal).symm
      obtain ⟨f₀, hf₀, hv₀⟩ := hpow_v v₀
      obtain ⟨f, hf, hv⟩ := hpow_v v
      have h1 : (p : ℕ) ^ (f₀ * m₀) = n := by rw [pow_mul, ← hv₀, heq₀]
      have h2 : (primeUnder K v : ℕ) ^ (f * m) = n := by rw [pow_mul, ← hv, heq]
      have hdvd : (primeUnder K v : ℕ) ∣ (p : ℕ) ^ (f₀ * m₀) := by
        rw [h1, ← h2]; exact dvd_pow_self _ (Nat.mul_ne_zero (by omega) (by omega))
      have hdvd' : (primeUnder K v : ℕ) ∣ (p : ℕ) :=
        (primeUnder K v).prop.dvd_of_dvd_pow hdvd
      exact Subtype.ext
        (((Nat.dvd_prime p.prop).mp hdvd').resolve_left (primeUnder K v).prop.ne_one)
    have hfin := finite_primeUnder_fiber K p
    let S : Finset (HeightOneSpectrum (𝓞 K)) := hfin.toFinset
    unfold dedekindVonMangoldt
    rw [tsum_eq_sum (s := S) (fun v hv => by
      have hnot : ¬∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n := by
        intro h
        exact hv (hfin.mem_toFinset.mpr (hp_eq v h))
      simp [hnot])]
    calc (∑ v ∈ S, if ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n then
            Real.log (Ideal.absNorm v.asIdeal) else 0)
        ≤ ∑ _v ∈ S, Real.log n := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · rcases h with ⟨m, hm, heq⟩
            have h1 := one_lt_absNorm_of_heightOne K v
            have hle : Ideal.absNorm v.asIdeal ≤ n := by
              calc Ideal.absNorm v.asIdeal = (Ideal.absNorm v.asIdeal) ^ 1 := (pow_one _).symm
                _ ≤ (Ideal.absNorm v.asIdeal) ^ m := Nat.pow_le_pow_right (by omega) hm
                _ = n := heq
            exact Real.log_le_log (by positivity) (by exact_mod_cast hle)
          · exact Real.log_nonneg (Nat.one_le_cast.mpr hn)
      _ = (S.card : ℝ) * Real.log n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (Nat.one_le_cast.mpr hn))
          have hcard : S.card =
              Nat.card {v : HeightOneSpectrum (𝓞 K) // primeUnder K v = p} := by
            let _ : Fintype {v : HeightOneSpectrum (𝓞 K) | primeUnder K v = p} := hfin.fintype
            have h1 : S.card =
                Fintype.card {v : HeightOneSpectrum (𝓞 K) | primeUnder K v = p} :=
              Set.Finite.card_toFinset hfin
            rw [h1, ← Nat.card_eq_fintype_card]
            rfl
          rw [hcard]
          exact_mod_cast card_primeUnder_fiber_le_finrank K p
  · have hzero : dedekindVonMangoldt K n = 0 := by
      unfold dedekindVonMangoldt
      have hnot : ∀ v : HeightOneSpectrum (𝓞 K),
          ¬∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = n := fun v h => hex ⟨v, h⟩
      rw [tsum_congr (fun v => ite_eq_right (fun h => absurd h (hnot v))), tsum_zero]
    rw [hzero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))

/-- Dirichlet convolution identity `(Λ_K ⍟ a_K) n = a_K(n) * log n`. -/
theorem convolution_dedekindVonMangoldt_idealCount (n : ℕ) :
    ((fun m => (dedekindVonMangoldt K m : ℂ)) ⍟ idealCount K) n =
      LSeries.logMul (idealCount K) n := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; simp [LSeries.convolution_map_zero, LSeries.logMul]
  -- Both sides are real casts; prove the identity in `ℝ` via ideal prime factorization.
  have hreal :
      (∑ d ∈ n.divisorsAntidiagonal,
        dedekindVonMangoldt K d.1 *
          (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d.2} : ℝ)) =
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * Real.log n := by
    -- Express the RHS as `∑_{absNorm I = n} log (absNorm I)`.
    let _ : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq n).fintype
    have hrhs : (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * Real.log n =
        ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, Real.log (Ideal.absNorm I.1) := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun I _ => by rw [I.2]
    rw [hrhs]
    -- Expand `log (absNorm I)` as a sum over `(v, m)` with `1 ≤ m ≤ count v.asIdeal (nf I)`.
    have hI_expand : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
        Real.log (Ideal.absNorm I) =
        ∑ P ∈ (normalizedFactors I).toFinset,
          ∑ _m ∈ Finset.Icc 1 (Multiset.count P (normalizedFactors I)),
            Real.log (Ideal.absNorm P) := by
      intro I hI0
      have hprod : (normalizedFactors I).prod = I := by
        rcases prod_normalizedFactors hI0 with ⟨u, hu⟩
        have hu1 : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
        calc (normalizedFactors I).prod =
              (normalizedFactors I).prod * (u : Ideal (𝓞 K)) := by
              rw [hu1, ← Ideal.one_eq_top, mul_one]
          _ = I := hu
      have hnorm_prod : Ideal.absNorm I =
          ((normalizedFactors I).map Ideal.absNorm).prod := by
        conv_lhs => rw [← hprod]
        rw [map_multiset_prod]
      rw [hnorm_prod, Nat.cast_multiset_prod, Real.log_multiset_prod]
      · rw [Multiset.map_map, Multiset.map_map, Finset.sum_multiset_map_count]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul]
        rfl
      · intro x hx
        rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases Multiset.mem_map.mp ha with ⟨P, hP, rfl⟩
        have hpr := prime_of_normalized_factor P hP
        exact Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hpr.ne_zero)
    -- Now match both sides by counting triples `(v, m, J)` with `N(v)^m * N(J) = n` (`m ≥ 1`).
    -- Let `T` be the finite set of pairs `(v, m)` with `1 ≤ m` and `N(v)^m ∣ n`.
    let finD : ∀ d ∈ n.divisorsAntidiagonal,
        Set.Finite {v : HeightOneSpectrum (𝓞 K) |
          ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = d.1} :=
      fun d _ => finite_heightOne_pow_eq K d.1
    -- For `(v, m)` with `m ≥ 1` and `N(v)^m ∣ n`, ideals `I` with `v^m ∣ I` biject with `J`.
    -- `v^m ∣ I` biject with ideals `J` of norm `n / N(v)^m` via `J ↦ v^m * J`.
    have hlhs :
        (∑ d ∈ n.divisorsAntidiagonal,
          dedekindVonMangoldt K d.1 *
            (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d.2} : ℝ)) =
        ∑ d ∈ n.divisorsAntidiagonal,
          ∑ v ∈ (finite_heightOne_pow_eq K d.1).toFinset,
            (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = d.2} : ℝ) *
              Real.log (Ideal.absNorm v.asIdeal) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hfin := finite_heightOne_pow_eq K d.1
      have htsum : dedekindVonMangoldt K d.1 =
          ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
        unfold dedekindVonMangoldt
        rw [tsum_eq_sum (s := hfin.toFinset)]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hmem : ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = d.1 :=
            hfin.mem_toFinset.mp hv
          simp only [hmem, ↓reduceIte]
        · intro v hv
          have hnot : ¬∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = d.1 :=
            fun h => hv (hfin.mem_toFinset.mpr h)
          simp only [hnot, ↓reduceIte]
      rw [htsum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => mul_comm _ _
    rw [hlhs]
    -- Build the finite index set of all `(P, m, J)` with `N(P)^m * N(J) = n`.
    -- Actually, we can swap sums directly over the finite set `S_all` of height-one primes `v`
    -- dividing `n` (i.e. `∃ d ∈ n.divisors, ∃ m ≥ 1, N(v)^m = d`).
    let S_all : Finset (HeightOneSpectrum (𝓞 K)) :=
      n.divisorsAntidiagonal.biUnion fun d => (finite_heightOne_pow_eq K d.1).toFinset
    -- Re-index both sides as `∑ v ∈ S_all, ∑ m ∈ Finset.Icc 1 n, ...`!
    have hside_lhs :
        (∑ d ∈ n.divisorsAntidiagonal,
          ∑ v ∈ (finite_heightOne_pow_eq K d.1).toFinset,
            (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = d.2} : ℝ) *
              Real.log (Ideal.absNorm v.asIdeal)) =
        ∑ v ∈ S_all, ∑ m ∈ Finset.Icc 1 n,
          ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
            if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
      -- For fixed `(v, m)`, `#{I : N(I) = n | v^m ∣ I}` matches `#{J : N(J) = n / N(v)^m}`.
      have hcard_dvd : ∀ (v : HeightOneSpectrum (𝓞 K)) (m : ℕ), 1 ≤ m →
          (∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
            if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0) =
          if (Ideal.absNorm v.asIdeal) ^ m ∣ n then
            (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = n / (Ideal.absNorm v.asIdeal) ^ m} :
              ℝ) * Real.log (Ideal.absNorm v.asIdeal)
          else 0 := by
        intro v m _hm
        by_cases hdvd : (Ideal.absNorm v.asIdeal) ^ m ∣ n
        · simp only [hdvd, ↓reduceIte]
          let _ : Fintype {J : Ideal (𝓞 K) //
              Ideal.absNorm J = n / (Ideal.absNorm v.asIdeal) ^ m} :=
            (Ideal.finite_setOfPred_absNorm_eq _).fintype
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
          congr 1
          norm_cast
          symm
          refine Finset.card_bij
            (fun (J : {J : Ideal (𝓞 K) //
                Ideal.absNorm J = n / (Ideal.absNorm v.asIdeal) ^ m}) _ =>
              (⟨v.asIdeal ^ m * J.1, by
                rw [map_mul, map_pow, J.2, Nat.mul_div_cancel' hdvd]⟩ :
                {I : Ideal (𝓞 K) // Ideal.absNorm I = n}))
            ?_ ?_ ?_
          · intro J _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨J.1, rfl⟩
          · intro J₁ _ J₂ _ hEq
            have hmul : v.asIdeal ^ m * J₁.1 = v.asIdeal ^ m * J₂.1 :=
              congr_arg Subtype.val hEq
            exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero m v.ne_bot) hmul)
          · intro I hI
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
            rcases hI with ⟨J, hJ⟩
            have hJnorm : Ideal.absNorm J = n / (Ideal.absNorm v.asIdeal) ^ m := by
              have hprod : (Ideal.absNorm v.asIdeal) ^ m * Ideal.absNorm J = n := by
                rw [← map_pow, ← map_mul, ← hJ, I.2]
              have hpos : 0 < (Ideal.absNorm v.asIdeal) ^ m :=
                pow_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)) m
              exact Nat.eq_div_of_mul_eq_right hpos.ne' hprod
            exact ⟨⟨J, hJnorm⟩, Finset.mem_univ _, Subtype.ext hJ.symm⟩
        · simp only [hdvd, ↓reduceIte]
          refine Finset.sum_eq_zero fun I _ => ?_
          have hnot : ¬(v.asIdeal ^ m ∣ I.1) := by
            rintro ⟨J, hJ⟩
            apply hdvd
            refine ⟨Ideal.absNorm J, ?_⟩
            rw [← I.2, hJ, map_mul, map_pow]
          simp [hnot]
      have hinner : ∀ v ∈ S_all,
          (∑ m ∈ Finset.Icc 1 n,
            ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
              if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0) =
          ∑ d ∈ n.divisorsAntidiagonal,
            if v ∈ (finite_heightOne_pow_eq K d.1).toFinset then
              (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = d.2} : ℝ) *
                Real.log (Ideal.absNorm v.asIdeal)
            else 0 := by
        intro v _hv
        have h1 : (∑ m ∈ Finset.Icc 1 n,
            ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
              if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0) =
            ∑ m ∈ (Finset.Icc 1 n).filter (fun m => (Ideal.absNorm v.asIdeal) ^ m ∣ n),
              (Nat.card {J : Ideal (𝓞 K) //
                Ideal.absNorm J = n / (Ideal.absNorm v.asIdeal) ^ m} : ℝ) *
                Real.log (Ideal.absNorm v.asIdeal) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m hm => hcard_dvd v m (Finset.mem_Icc.mp hm).1
        rw [h1, ← Finset.sum_filter]
        refine Finset.sum_nbij
          (fun m => ((Ideal.absNorm v.asIdeal) ^ m, n / (Ideal.absNorm v.asIdeal) ^ m))
          ?_ ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal,
            Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨⟨Nat.mul_div_cancel' hm.2, hn0⟩, ⟨m, hm.1.1, rfl⟩⟩
        · intro m₁ _ m₂ _ hEq
          have hpow : (Ideal.absNorm v.asIdeal) ^ m₁ = (Ideal.absNorm v.asIdeal) ^ m₂ :=
            congr_arg Prod.fst hEq
          exact Nat.pow_right_injective (one_lt_absNorm_of_heightOne K v) hpow
        · intro d hd
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisorsAntidiagonal,
            Set.Finite.mem_toFinset] at hd
          rcases hd with ⟨⟨hd_mul, _⟩, ⟨m, hm1, hm_eq⟩⟩
          have hv1 := one_lt_absNorm_of_heightOne K v
          have hmn : m ≤ n := by
            have h2m : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
            have h2v : 2 ^ m ≤ (Ideal.absNorm v.asIdeal) ^ m := Nat.pow_le_pow_left hv1 m
            have hdle : d.1 ≤ n := by
              have hd2 : 0 < d.2 :=
              Nat.pos_of_ne_zero (fun h0 => hn0 (by rw [← hd_mul, h0, mul_zero]))
              calc d.1 = d.1 * 1 := (mul_one _).symm
                _ ≤ d.1 * d.2 := Nat.mul_le_mul_left d.1 hd2
                _ = n := hd_mul
            omega
          have hdvd : (Ideal.absNorm v.asIdeal) ^ m ∣ n := ⟨d.2, by rw [hm_eq, hd_mul]⟩
          refine ⟨m, ?_, ?_⟩
          · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc]
            exact ⟨⟨hm1, hmn⟩, hdvd⟩
          · ext
            · exact hm_eq
            · dsimp only
              have hpos : 0 < d.1 := by rw [← hm_eq]; exact pow_pos (by omega) m
              rw [hm_eq]
              exact (Nat.eq_div_of_mul_eq_right hpos.ne' hd_mul).symm
        · intro m _
          rfl
      calc (∑ d ∈ n.divisorsAntidiagonal,
              ∑ v ∈ (finite_heightOne_pow_eq K d.1).toFinset,
                (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = d.2} : ℝ) *
                  Real.log (Ideal.absNorm v.asIdeal))
          = ∑ d ∈ n.divisorsAntidiagonal,
              ∑ v ∈ S_all,
                if v ∈ (finite_heightOne_pow_eq K d.1).toFinset then
                  (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = d.2} : ℝ) *
                    Real.log (Ideal.absNorm v.asIdeal)
                else 0 := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext v
            simp only [Finset.mem_filter, S_all, Finset.mem_biUnion]
            exact ⟨fun h => ⟨⟨d, hd, h⟩, h⟩, fun h => h.2⟩
        _ = ∑ v ∈ S_all, ∑ d ∈ n.divisorsAntidiagonal,
              if v ∈ (finite_heightOne_pow_eq K d.1).toFinset then
                (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = d.2} : ℝ) *
                  Real.log (Ideal.absNorm v.asIdeal)
              else 0 := Finset.sum_comm
        _ = ∑ v ∈ S_all, ∑ m ∈ Finset.Icc 1 n,
              ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
                if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
            refine Finset.sum_congr rfl fun v hv => (hinner v hv).symm
    rw [hside_lhs]
    -- Now swap sums to match the RHS `∑ I, log (absNorm I)`.
    have hswap :
        (∑ v ∈ S_all, ∑ m ∈ Finset.Icc 1 n,
          ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
            if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0) =
        ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
          ∑ v ∈ S_all, ∑ m ∈ Finset.Icc 1 n,
            if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
      calc _ = ∑ v ∈ S_all, ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
                ∑ m ∈ Finset.Icc 1 n,
                  if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hI0 : I.1 ≠ ⊥ := fun hbot => hn0 (I.2.symm.trans (by simp [hbot]))
    rw [hI_expand I.1 hI0]
    -- Equivalence between `v^m ∣ I` and `m ≤ count v.asIdeal (normalizedFactors I)`.
    have hdvd_iff_count : ∀ (v : HeightOneSpectrum (𝓞 K)) (m : ℕ),
        v.asIdeal ^ m ∣ I.1 ↔ m ≤ Multiset.count v.asIdeal (normalizedFactors I.1) := by
      intro v m
      have hpr : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
      have hnorm : normalize v.asIdeal = v.asIdeal := by simp
      constructor
      · rintro ⟨J, hJ⟩
        have hJ0 : J ≠ ⊥ := fun h0 => hI0 (by rw [hJ, h0, Ideal.mul_bot])
        rw [hJ, normalizedFactors_mul (pow_ne_zero m v.ne_bot) hJ0, Multiset.count_add,
          normalizedFactors_pow, normalizedFactors_irreducible hpr.irreducible, hnorm]
        simp
      · intro hle
        have hrep : Multiset.replicate m v.asIdeal ≤ normalizedFactors I.1 :=
          Multiset.le_iff_count.mpr fun P => by
            by_cases hPv : P = v.asIdeal
            · subst hPv; simpa using hle
            · simp [Multiset.count_replicate, hPv, eq_comm]
        obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hrep
        refine ⟨rest.prod, ?_⟩
        have hprod : (normalizedFactors I.1).prod = I.1 := by
          rcases prod_normalizedFactors hI0 with ⟨u, hu⟩
          have hu1 : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
          calc (normalizedFactors I.1).prod =
                (normalizedFactors I.1).prod * (u : Ideal (𝓞 K)) := by
                rw [hu1, ← Ideal.one_eq_top, mul_one]
            _ = I.1 := hu
        rw [← hprod, hrest, Multiset.prod_add, Multiset.prod_replicate]
    have hcount_le_n : ∀ v : HeightOneSpectrum (𝓞 K),
        Multiset.count v.asIdeal (normalizedFactors I.1) ≤ n := by
      intro v
      set c := Multiset.count v.asIdeal (normalizedFactors I.1)
      have hdvd : v.asIdeal ^ c ∣ I.1 := (hdvd_iff_count v c).mpr le_rfl
      rcases hdvd with ⟨J, hJ⟩
      have hJ0 : J ≠ ⊥ := fun h0 => hI0 (by rw [hJ, h0, Ideal.mul_bot])
      have hJpos : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ0)
      have hprod : (Ideal.absNorm v.asIdeal) ^ c * Ideal.absNorm J = n := by
        rw [← map_pow, ← map_mul, ← hJ, I.2]
      have h2c : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
      have hv1 := one_lt_absNorm_of_heightOne K v
      have h2v : 2 ^ c ≤ (Ideal.absNorm v.asIdeal) ^ c := Nat.pow_le_pow_left hv1 c
      have hcn : (Ideal.absNorm v.asIdeal) ^ c ≤ n := by
        calc (Ideal.absNorm v.asIdeal) ^ c = (Ideal.absNorm v.asIdeal) ^ c * 1 := (mul_one _).symm
          _ ≤ (Ideal.absNorm v.asIdeal) ^ c * Ideal.absNorm J := Nat.mul_le_mul_left _ hJpos
          _ = n := hprod
      omega
    -- Simplify inner sum over `m ∈ Icc 1 n` to `Icc 1 (count v.asIdeal (nf I))`.
    have hinner_m : ∀ v : HeightOneSpectrum (𝓞 K),
        (∑ m ∈ Finset.Icc 1 n,
          if v.asIdeal ^ m ∣ I.1 then Real.log (Ideal.absNorm v.asIdeal) else 0) =
        ∑ _m ∈ Finset.Icc 1 (Multiset.count v.asIdeal (normalizedFactors I.1)),
          Real.log (Ideal.absNorm v.asIdeal) := by
      intro v
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, hdvd_iff_count]
      have hc := hcount_le_n v
      omega
    simp_rw [hinner_m]
    -- Match `v ∈ S_all` with `P ∈ (normalizedFactors I).toFinset`.
    have hfilt : (∑ v ∈ S_all,
        ∑ _m ∈ Finset.Icc 1 (Multiset.count v.asIdeal (normalizedFactors I.1)),
          Real.log (Ideal.absNorm v.asIdeal)) =
        ∑ v ∈ S_all.filter (fun v => v.asIdeal ∈ (normalizedFactors I.1).toFinset),
          ∑ _m ∈ Finset.Icc 1 (Multiset.count v.asIdeal (normalizedFactors I.1)),
            Real.log (Ideal.absNorm v.asIdeal) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hmem : v.asIdeal ∈ (normalizedFactors I.1).toFinset
      · simp only [hmem, ↓reduceIte]
      · simp only [hmem, ↓reduceIte]
        have hnot : v.asIdeal ∉ normalizedFactors I.1 :=
          fun h => hmem (Multiset.mem_toFinset.mpr h)
        have hc0 : Multiset.count v.asIdeal (normalizedFactors I.1) = 0 :=
          Multiset.count_eq_zero.mpr hnot
        simp [hc0]
    rw [hfilt]
    refine Finset.sum_nbij (fun v => v.asIdeal) ?_ ?_ ?_ ?_
    · intro v hv
      exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ hEq
      exact HeightOneSpectrum.ext hEq
    · intro P hP
      simp only [Finset.mem_coe, Multiset.mem_toFinset] at hP
      have hpr := prime_of_normalized_factor P hP
      let v : HeightOneSpectrum (𝓞 K) := ⟨P, Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩
      have hdvdI : v.asIdeal ^ 1 ∣ I.1 := (hdvd_iff_count v 1).mpr
        (Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr hP))
      rcases hdvdI with ⟨J, hJ⟩
      have hnorm : Ideal.absNorm v.asIdeal * Ideal.absNorm J = n := by
        simpa [pow_one, map_mul, I.2] using (congr_arg Ideal.absNorm hJ).symm
      have hvS : v ∈ S_all := by
        refine Finset.mem_biUnion.mpr ⟨(Ideal.absNorm v.asIdeal, Ideal.absNorm J),
          Nat.mem_divisorsAntidiagonal.mpr ⟨hnorm, hn0⟩, ?_⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨1, le_rfl, pow_one _⟩
      refine ⟨v, ?_, rfl⟩
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Multiset.mem_toFinset]
      exact ⟨hvS, hP⟩
    · intro v _
      rfl
  -- Convert `hreal` to `ℂ`.
  have h1 : ((fun m => (dedekindVonMangoldt K m : ℂ)) ⍟ idealCount K) n =
      ∑ d ∈ n.divisorsAntidiagonal,
        (dedekindVonMangoldt K d.1 : ℂ) * idealCount K d.2 := by
    simp [LSeries.convolution_def]
  rw [h1, LSeries.logMul]
  simp only [idealCount, ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n),
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  exact congr_arg Complex.ofReal (hreal.trans (mul_comm _ _))

/-- Absolute convergence of `LSeries (fun n => (dedekindVonMangoldt K n : ℂ)) s` for `Re s > 1`. -/
theorem lSeriesSummable_dedekindVonMangoldt {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (dedekindVonMangoldt K n : ℂ)) s := by
  have hlog_summ : LSeriesSummable (LSeries.logMul (fun _ => (1 : ℂ))) s := by
    have habs : LSeries.abscissaOfAbsConv (fun _ => (1 : ℂ)) ≤ 1 := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun z hz => ?_
      have hz1 : (1 : ℝ) < z := by exact_mod_cast hz
      rw [LSeriesSummable]
      have hreal : Summable (fun n : ℕ => (n : ℝ) ^ (-z)) :=
        Real.summable_nat_rpow.mpr (by linarith)
      refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-z)) hreal fun n => ?_
      by_cases hn : n = 0
      · simp [hn, Real.zero_rpow (by linarith : (-z) ≠ 0)]
      · simp [LSeries.term_of_ne_zero hn,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          Real.rpow_neg (Nat.cast_nonneg n)]
    have h1lt : (1 : EReal) < (s.re : EReal) := by exact_mod_cast hs
    exact LSeriesSummable_logMul_of_lt_re (lt_of_le_of_lt habs h1lt)
  have hdom : Summable (fun n : ℕ =>
      (Module.finrank ℚ K : ℝ) * ‖LSeries.term (LSeries.logMul (fun _ => (1 : ℂ))) s n‖) :=
    hlog_summ.norm.mul_left _
  refine Summable.of_norm_bounded hdom fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hnorm_log : ‖Complex.log (n : ℂ)‖ = Real.log n := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n),
        Complex.norm_real, Real.norm_of_nonneg hlog_nonneg]
    simp only [LSeries.term_of_ne_zero hn, LSeries.logMul, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (dedekindVonMangoldt_nonneg K n), hnorm_log]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (dedekindVonMangoldt_le K hn1) (norm_nonneg _)

/-- Exact logarithmic derivative identity on `Re s > 1`:
`logDeriv (NumberField.dedekindZeta K) s = -LSeries (dedekindVonMangoldt K ·) s`. -/
theorem logDeriv_dedekindZeta_eq_neg_LSeries {s : ℂ} (hs : 1 < s.re) :
    logDeriv (NumberField.dedekindZeta K) s =
      -LSeries (fun n => (dedekindVonMangoldt K n : ℂ)) s := by
  have hconv : LSeries ((fun n => (dedekindVonMangoldt K n : ℂ)) ⍟ idealCount K) s =
      LSeries (fun n => (dedekindVonMangoldt K n : ℂ)) s * NumberField.dedekindZeta K s :=
    LSeries_convolution' (lSeriesSummable_dedekindVonMangoldt K hs)
      (lSeriesSummable_dedekindZeta K hs)
  have hlog : LSeries ((fun n => (dedekindVonMangoldt K n : ℂ)) ⍟ idealCount K) s =
      LSeries (LSeries.logMul (idealCount K)) s :=
    LSeries_congr (s := s) fun {n} _ => convolution_dedekindVonMangoldt_idealCount K n
  have h1lt : (1 : EReal) < (s.re : EReal) := by exact_mod_cast hs
  have hderiv : deriv (NumberField.dedekindZeta K) s =
      -LSeries (LSeries.logMul (idealCount K)) s :=
    LSeries_deriv (lt_of_le_of_lt (abscissaOfAbsConv_idealCount_le_one K) h1lt)
  have hne : NumberField.dedekindZeta K s ≠ 0 := dedekindZeta_ne_zero_of_one_lt_re K hs
  rw [logDeriv_apply, hderiv, ← hlog, hconv, neg_div, mul_div_cancel_right₀ _ hne]

end IdealEuler

end

end ArtinLayerB

