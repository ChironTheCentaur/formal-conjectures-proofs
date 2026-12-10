module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# The unit index of `ℚ(ζ_p)` is one (FC-P42, Kummer rung K1)

For an odd prime `p` and `K = ℚ(ζ_p)`, every unit of `𝓞 K` is a root of unity times a real unit:
the index `Q = [𝓞_K^× : μ_K 𝓞_{K⁺}^×]` (Mathlib's `IsCMField.indexRealUnits`) equals `1`.
Consequently `R_K / R_{K⁺} = 2 ^ ((p - 3) / 2)`.

Route (Kummer; written here from scratch): every `x ∈ 𝓞 K` satisfies `x ≡ x̄ (mod ζ - 1)`, since
both sides are images of `ζ ↦ 1` on the power basis. For a unit `u`, `t = u / ū` is a root of unity
with `t ≡ 1 (mod ζ - 1)`. If `t ^ p = -1`, then `-t` is a `p`-th root of unity, so `-t ≡ 1` too,
and `ζ - 1 ∣ 2`, which fails for `p` odd. Hence `t ^ p = 1`, `t` is a square in `μ_{2p}`, so
`u ↦ u / ū` has image the squares, of index `2`, and `Q = 1` by `indexRealUnits_mul_eq`.
-/

set_option autoImplicit false

@[expose] public section

open NumberField NumberField.IsCMField NumberField.Units Ideal

namespace KummerFC

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [hK : IsCyclotomicExtension {p} ℚ K] [IsCMField K]

omit hK in
/-- Complex conjugation sends a primitive `p`-th root of unity `ζ` to `ζ⁻¹`. -/
theorem complexConj_zeta {ζ : K} (hζ : IsPrimitiveRoot ζ p) : complexConj K ζ = ζ⁻¹ := by
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply φ.injective
  rw [complexEmbedding_complexConj, map_inv₀]
  have h1 : ‖φ ζ‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := p) _ hp.out.ne_zero
    rw [← map_pow, hζ.pow_eq_one, map_one]
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1]; simp

/-- Complex conjugation on `𝓞 K`. -/
noncomputable abbrev conjInt : 𝓞 K ≃+* 𝓞 K :=
  RingOfIntegers.mapRingEquiv (complexConj K).toRingEquiv

/-- Every `x ∈ 𝓞 K` is congruent to its conjugate modulo `ζ - 1`. -/
theorem sub_conj_mem {ζ : K} (hζ : IsPrimitiveRoot ζ p) (x : 𝓞 K) :
    hζ.toInteger - 1 ∣ x - conjInt x := by
  set I := span {hζ.toInteger - 1}
  have hz : Ideal.Quotient.mk I hζ.toInteger = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  have hc : conjInt hζ.toInteger = hζ.toInteger ^ (p - 1) := by
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.mapRingEquiv_apply, AlgEquiv.coe_toRingEquiv]
    rw [show ((hζ.toInteger : 𝓞 K) : K) = ζ from rfl, complexConj_zeta hζ,
      RingOfIntegers.coe_eq_algebraMap, map_pow, ← RingOfIntegers.coe_eq_algebraMap,
      show ((hζ.toInteger : 𝓞 K) : K) = ζ from rfl, eq_comm,
      ← mul_eq_one_iff_eq_inv₀ (hζ.ne_zero hp.out.ne_zero), ← pow_succ,
      Nat.sub_add_cancel hp.out.one_le, hζ.pow_eq_one]
  let f : 𝓞 K →ₐ[ℤ] 𝓞 K ⧸ I := Ideal.Quotient.mkₐ ℤ I
  let g : 𝓞 K →ₐ[ℤ] 𝓞 K ⧸ I := f.comp (conjInt (K := K)).toRingHom.toIntAlgHom
  have hfg : f = g := by
    apply hζ.integralPowerBasis.algHom_ext
    rw [hζ.integralPowerBasis_gen]
    simp only [f, g, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, RingHom.toIntAlgHom_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hc, map_pow, hz, one_pow]
  have := congrArg (fun h ↦ h x) hfg
  simp only [f, g, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, RingHom.toIntAlgHom_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at this
  rw [← mem_span_singleton]
  exact Ideal.Quotient.eq.mp this

/-- For every unit `u`, `u / ū` is a `p`-th root of unity (not merely a `2p`-th one). -/
theorem unitsMulComplexConjInv_pow (hp2 : p ≠ 2) (u : (𝓞 K)ˣ) :
    (unitsMulComplexConjInv K u) ^ p = 1 := by
  have hζ := hK.zeta_spec
  set t := unitsMulComplexConjInv K u with ht
  have hcard : torsionOrder K = 2 * p := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p)]
    simp [Nat.not_even_iff_odd.mpr (hp.out.odd_of_ne_two hp2)]
  have h2p : (t ^ p) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hcard, torsionOrder]; exact pow_card_eq_one'
  set v := unitsComplexConj K u with hv
  have hcu : ((v : (𝓞 K)ˣ) : 𝓞 K) = conjInt (u : 𝓞 K) := rfl
  have htv : ((t : (𝓞 K)ˣ) : 𝓞 K) = u * ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
    rw [ht, unitsMulComplexConjInv_apply, Units.val_mul]
  have hdvd1 : hζ.toInteger - 1 ∣ ((t : (𝓞 K)ˣ) : 𝓞 K) - 1 := by
    have : ((t : (𝓞 K)ˣ) : 𝓞 K) - 1 = ((u : 𝓞 K) - v) * ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
      rw [htv, sub_mul, Units.mul_inv]
    rw [this, hcu]
    exact dvd_mul_of_dvd_left (sub_conj_mem hζ _) _
  set T : 𝓞 K := ((t : (𝓞 K)ˣ) : 𝓞 K) with hT
  have hT2 : T ^ p * T ^ p = 1 := by
    have := congrArg (fun x : torsion K ↦ ((x : (𝓞 K)ˣ) : 𝓞 K)) h2p
    simpa [pow_two] using this
  rcases mul_self_eq_one_iff.mp hT2 with h | h
  · apply Subtype.ext; apply Units.ext; simpa using h
  · exfalso
    have hodd : Odd p := hp.out.odd_of_ne_two hp2
    have hneg : (-T) ^ p = 1 := by rw [hodd.neg_pow, h, neg_neg]
    have hK' : ((-T : 𝓞 K) : K) ^ p = 1 := by
      exact_mod_cast congrArg (fun x : 𝓞 K ↦ (x : K)) hneg
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hK'
    have hi' : -T = hζ.toInteger ^ i := by
      apply RingOfIntegers.ext; rw [← hi]; push_cast; rfl
    have hdvd2 : hζ.toInteger - 1 ∣ -T - 1 := by
      rw [hi']; simpa using sub_dvd_pow_sub_pow hζ.toInteger 1 i
    have h2 : hζ.toInteger - 1 ∣ 2 := by
      have := dvd_neg.mpr (dvd_add hdvd1 hdvd2)
      convert this using 1; ring
    exact IsCyclotomicExtension.Rat.two_notMem_span_zeta_sub_one' (p := p) hζ
      (lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)) (mem_span_singleton.mpr h2)

/-- The image of `u ↦ u / ū` is exactly the squares of `μ_{2p}`. -/
theorem range_unitsMulComplexConjInv (hp2 : p ≠ 2) :
    (unitsMulComplexConjInv K).range = (powMonoidHom 2 : torsion K →* torsion K).range := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    set t := unitsMulComplexConjInv K u
    have hodd : Odd p := hp.out.odd_of_ne_two hp2
    obtain ⟨m, hm⟩ := hodd
    refine ⟨t ^ (m + 1), ?_⟩
    simp only [powMonoidHom_apply, ← pow_mul]
    rw [show (m + 1) * 2 = p + 1 by omega, pow_succ, unitsMulComplexConjInv_pow hp2, one_mul]
  · rw [← map_unitsMulComplexConjInv_torsion]
    exact Subgroup.map_le_range _ _

/-- **Rung K1.** The unit index `Q` of `ℚ(ζ_p)`, `p` an odd prime, is `1`. -/
theorem indexRealUnits_eq_one (hp2 : p ≠ 2) : indexRealUnits K = 1 := by
  have h := indexRealUnits_mul_eq K
  have h2 : (unitsMulComplexConjInv K).range.index = 2 := by
    rw [range_unitsMulComplexConjInv hp2, IsCyclic.index_powMonoidHom_range,
      Nat.gcd_eq_right_iff_dvd]
    exact Even.two_dvd <| even_torsionOrder K
  rw [h2] at h
  omega

/-- `R_K / R_{K⁺} = 2 ^ rank K` for `K = ℚ(ζ_p)`. -/
theorem regulator_div_regulator_eq (hp2 : p ≠ 2) :
    regulator K / regulator (maximalRealSubfield K) = 2 ^ rank K := by
  rw [regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv, indexRealUnits_eq_one hp2]
  simp

omit [IsCMField K] in
/-- The unit rank of `ℚ(ζ_p)` is `(p - 3) / 2`. -/
theorem rank_eq (hp2 : p ≠ 2) : rank K = (p - 3) / 2 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h3 : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
  rw [rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero K h3,
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two p K,
    Nat.totient_prime hp.out]
  omega

/-- `R_K / R_{K⁺} = 2 ^ ((p - 3) / 2)` for `K = ℚ(ζ_p)`, `p` an odd prime. -/
theorem regulator_div_regulator_eq' (hp2 : p ≠ 2) :
    regulator K / regulator (maximalRealSubfield K) = 2 ^ ((p - 3) / 2) := by
  rw [regulator_div_regulator_eq hp2, rank_eq hp2]

omit [IsCMField K] in
/-- Rung K1 with the CM structure supplied by Mathlib (`IsCyclotomicExtension.Rat.isCMField`). -/
theorem indexRealUnits_eq_one_of_cyclotomic (hp2 : p ≠ 2) :
    haveI := IsCyclotomicExtension.Rat.isCMField K (S := {p})
      ⟨p, rfl, lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)⟩
    indexRealUnits K = 1 := by
  have := IsCyclotomicExtension.Rat.isCMField K (S := {p})
    ⟨p, rfl, lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)⟩
  exact indexRealUnits_eq_one hp2

end KummerFC
