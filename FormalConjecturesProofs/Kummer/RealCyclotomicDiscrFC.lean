module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# The discriminant of `ℚ(ζ_p)⁺` (FC-P42, Kummer rung K2)

For an odd prime `p` and `K = ℚ(ζ_p)` (any `K` with `IsCyclotomicExtension {p} ℚ K`), the maximal
real subfield `K⁺ = NumberField.maximalRealSubfield K` has discriminant

  `discr K⁺ = p ^ ((p - 3) / 2)`  (`KummerFC.discr_maximalRealSubfield`).

## Route (own, Mathlib-only)

* Tower formula (Mathlib `natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow`), with
  `[K : K⁺] = 2`: `|d_K| = N(𝔇_{K/K⁺}) · |d_{K⁺}|²`, and `|d_K| = p ^ (p - 2)` (Mathlib
  `IsCyclotomicExtension.Rat.discr_prime`).
* In any CM field, if `x ∈ 𝓞 K` is a unit with `x̄ = x⁻¹ ∈ 𝓞 K` and `K⁺[x] = K`, then the minimal
  polynomial of `x` over `𝓞 K⁺` is `X² - (x + x̄) X + 1`, so `x - x̄ ∈ 𝔇_{K/K⁺}`
  (`KummerFC.sub_mem_differentIdeal`, via Mathlib `aeval_derivative_mem_differentIdeal`).
* For `x = ζ`: `ζ - ζ⁻¹ = ζ⁻¹ (ζ² - 1)` and `ζ²` is again a primitive `p`-th root, so
  `N(ζ - ζ⁻¹) = p`. Hence `N(𝔇_{K/K⁺}) ∣ p`.
* Parity: `p ^ (p - 2) = N(𝔇) · |d_{K⁺}|²` with `p - 2` odd forces `N(𝔇) = p` and
  `|d_{K⁺}| = p ^ ((p - 3) / 2)` (`KummerFC.eq_pow_of_pow_eq_mul_sq`). This avoids computing
  `𝓞 K = 𝓞 K⁺[ζ]` or the different exactly.
* Sign: `K⁺` is totally real, so `discr K⁺ > 0` (Mathlib `NumberField.sign_discr`).
-/

set_option autoImplicit false

@[expose] public section

open scoped NumberField
open NumberField Polynomial

namespace KummerFC

section CM
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
local notation3 "K⁺" => maximalRealSubfield K

theorem complexConj_of_pow_eq_one {ζ : K} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    IsCMField.complexConj K ζ = ζ⁻¹ := by
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply φ.injective
  have h1 : ‖φ ζ‖ = 1 := by
    have : ‖φ ζ‖ ^ n = 1 := by rw [← norm_pow, ← map_pow, h, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp this
  rw [IsCMField.complexEmbedding_complexConj, map_inv₀, Complex.inv_def, Complex.normSq_eq_norm_sq,
    h1]
  simp

theorem natAbs_discr_eq_absNorm_mul_sq :
    (discr K).natAbs = Ideal.absNorm (differentIdeal (𝓞 K⁺) (𝓞 K)) * (discr K⁺).natAbs ^ 2 := by
  have := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow (K := K⁺) (𝒪 := 𝓞 K⁺) K (𝓞 K)
  rwa [Algebra.IsQuadraticExtension.finrank_eq_two] at this

/-- If `x ∈ 𝓞 K` generates `K` over `K⁺` and `x⁻¹ = conj x` is integral with `x * y = 1`, then
`x - y` lies in the relative different. -/
theorem sub_mem_differentIdeal {x y : 𝓞 K} (hxy : x * y = 1)
    (hconj : IsCMField.complexConj K (x : K) = (y : K))
    (hgen : Algebra.adjoin K⁺ {(x : K)} = ⊤) :
    x - y ∈ differentIdeal (𝓞 K⁺) (𝓞 K) := by
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 K⁺, algebraMap (𝓞 K⁺) K t = ((x + y : 𝓞 K) : K) := by
    rw [← IsCMField.RingOfIntegers.complexConj_eq_self_iff]
    have hy : IsCMField.complexConj K (y : K) = x := by
      rw [← hconj, IsCMField.complexConj_apply_apply]
    push_cast
    rw [map_add, hconj, hy, add_comm]
  have ht' : algebraMap (𝓞 K⁺) (𝓞 K) t = x + y := by
    apply RingOfIntegers.coe_injective
    rw [← IsScalarTower.algebraMap_apply, ht]
  set g : (𝓞 K⁺)[X] := X ^ 2 - C t * X + 1 with hg
  have hgm : g.Monic := by rw [hg]; monicity!
  have hgd : g.natDegree = 2 := by rw [hg]; compute_degree!
  have hroot : aeval x g = 0 := by
    simp only [hg, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one, ht']
    linear_combination -hxy
  have hint : IsIntegral (𝓞 K⁺) x := IsIntegralClosure.isIntegral (𝓞 K⁺) K x
  have hmin : minpoly (𝓞 K⁺) x = g := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hgm
      (minpoly.isIntegrallyClosed_dvd hint hroot) ?_).symm
    have hintK : IsIntegral K⁺ (algebraMap (𝓞 K) K x) := Algebra.IsIntegral.isIntegral _
    have htop : IntermediateField.adjoin K⁺ {algebraMap (𝓞 K) K x} = ⊤ := by
      apply IntermediateField.toSubalgebra_injective
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hintK.isAlgebraic]
      exact hgen
    rw [hgd, ← (minpoly.monic hint).natDegree_map (algebraMap (𝓞 K⁺) K⁺),
      ← minpoly.isIntegrallyClosed_eq_field_fractions K⁺ K hint,
      ← IntermediateField.adjoin.finrank hintK, htop, IntermediateField.finrank_top',
      Algebra.IsQuadraticExtension.finrank_eq_two]
  have := aeval_derivative_mem_differentIdeal (𝓞 K⁺) K⁺ K x hgen
  rw [hmin] at this
  convert this using 1
  simp only [hg, derivative_mul, derivative_X_pow, derivative_C,
    derivative_X, derivative_one, map_add, map_sub, map_mul, aeval_X, aeval_C, ht', map_natCast,
    map_zero, map_one, map_pow]
  linear_combination

end CM

theorem eq_pow_of_pow_eq_mul_sq {p D d : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hD : D ∣ p)
    (h : p ^ (p - 2) = D * d ^ 2) : d = p ^ ((p - 3) / 2) := by
  have hd : d ∣ p ^ (p - 2) := ⟨D * d, by rw [h]; ring⟩
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
  obtain ⟨m, rfl⟩ := hp.eq_two_or_odd'.resolve_left hodd
  have hinj := Nat.pow_right_injective hp.two_le
  have h2 := hp.two_le
  rcases hp.eq_one_or_self_of_dvd D hD with rfl | rfl
  · rw [one_mul, ← pow_mul] at h
    have := hinj h
    omega
  · rw [← pow_mul, ← pow_succ'] at h
    have := hinj h
    rw [show (2 * m + 1 - 3) / 2 = k by omega]

section Cyclotomic

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K]
  [IsCyclotomicExtension {p} ℚ K]

local notation3 "K⁺" => maximalRealSubfield K

theorem natAbs_discr_maximalRealSubfield (hodd : p ≠ 2) :
    haveI : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
    (discr K⁺).natAbs = p ^ ((p - 3) / 2) := by
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have h3 : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hodd)
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K ⟨p, Set.mem_singleton p, h3⟩
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  set ζ := IsCyclotomicExtension.zeta p ℚ K
  set z : 𝓞 K := hζ.toInteger with hz
  set y : 𝓞 K := z ^ (p - 1) with hy
  have hzy : z * y = 1 := by
    rw [hy, ← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    exact hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hconj : IsCMField.complexConj K (z : K) = (y : K) := by
    change IsCMField.complexConj K ζ = (y : K)
    rw [complexConj_of_pow_eq_one hp.out.ne_zero hζ.pow_eq_one]
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    have h := congrArg (fun w : 𝓞 K ↦ (w : K)) hzy
    push_cast at h
    exact h
  have hgen : Algebra.adjoin K⁺ {(z : K)} = ⊤ := by
    change Algebra.adjoin K⁺ {ζ} = ⊤
    have h1 : Algebra.adjoin ℚ {ζ} ≤ (Algebra.adjoin K⁺ {ζ}).restrictScalars ℚ :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.self_mem_adjoin_singleton K⁺ ζ))
    rw [eq_top_iff]
    intro w _
    exact h1 (by rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]; trivial)
  have hmem := sub_mem_differentIdeal hzy hconj hgen
  have hdvd : Ideal.absNorm (differentIdeal (𝓞 K⁺) (𝓞 K)) ∣ p := by
    have hle : Ideal.span {z - y} ≤ differentIdeal (𝓞 K⁺) (𝓞 K) :=
      (Ideal.span_singleton_le_iff_mem _).mpr hmem
    have h1 := Ideal.absNorm_dvd_absNorm_of_le hle
    have hzy2 : z - y = y * (z ^ 2 - 1) := by linear_combination (-z) * hzy
    have hyu : IsUnit y := ⟨⟨y, z, by rw [mul_comm]; exact hzy, hzy⟩, rfl⟩
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp.out).2 (Ne.symm hodd)
    have hζ2 : IsPrimitiveRoot (ζ ^ 2) p := hζ.pow_of_coprime 2 hcop
    have hz2 : hζ2.toInteger = z ^ 2 := rfl
    rwa [hzy2, Ideal.span_singleton_mul_left_unit hyu, Ideal.absNorm_span_singleton, ← hz2,
      hζ2.norm_toInteger_sub_one_of_prime_ne_two' hodd, Int.natAbs_natCast] at h1
  have hK : (discr K).natAbs = p ^ (p - 2) := by
    rw [IsCyclotomicExtension.Rat.discr_prime p K]
    simp [Int.natAbs_mul, Int.natAbs_pow]
  have key := natAbs_discr_eq_absNorm_mul_sq (K := K)
  rw [hK] at key
  exact eq_pow_of_pow_eq_mul_sq hp.out hodd hdvd key

theorem discr_maximalRealSubfield (hodd : p ≠ 2) :
    haveI : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
    discr K⁺ = (p : ℤ) ^ ((p - 3) / 2) := by
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have hsign := NumberField.sign_discr (K := K⁺)
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, Int.sign_eq_one_iff_pos] at hsign
  rw [← Int.natAbs_of_nonneg hsign.le, natAbs_discr_maximalRealSubfield hodd]
  push_cast; rfl

end Cyclotomic
end KummerFC
