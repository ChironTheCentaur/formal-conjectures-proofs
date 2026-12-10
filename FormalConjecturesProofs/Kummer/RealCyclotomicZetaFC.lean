module

public import FormalConjecturesProofs.Kummer.CyclotomicZetaFC

/-!
# K5: the Dedekind zeta function of `ℚ(ζ_p)⁺` as a product of even Dirichlet L-functions

(Work in progress.)
-/

set_option autoImplicit false

@[expose] public section

open scoped NumberField ArithmeticFunction.zeta
open ArithmeticFunction PowerSeries Ideal NumberField Finset CyclotomicZetaFC

noncomputable section

namespace RealCyclotomicZetaFC

/-! ## Character side -/

section characters

variable {p : ℕ} [hp : Fact p.Prime]

open Classical in
/-- For a subgroup `D` of Dirichlet characters mod `p` and a unit `u`, if `t` is characterised by
`(∀ χ ∈ D, χ (u ^ n) = 1) ↔ t ∣ n`, then `∏_{χ ∈ D} (1 - χ(u) X) = (1 - X^t)^{|D|/t}`. -/
theorem prod_subgroup_one_sub_char_mul_X (D : Subgroup (DirichletCharacter ℂ p))
    (u : (ZMod p)ˣ) {t : ℕ} (ht0 : 0 < t)
    (ht : ∀ n : ℕ, (∀ χ ∈ D, χ ((u ^ n : (ZMod p)ˣ) : ZMod p) = 1) ↔ t ∣ n) :
    ∏ χ : D, (1 - C ((χ : DirichletCharacter ℂ p) u) * X : ℂ⟦X⟧) =
      (1 - X ^ t) ^ (Nat.card D / t) := by
  classical
  -- the evaluation homomorphism `D → ℂˣ`
  let ψ : D →* ℂˣ :=
    { toFun := fun χ => MulChar.equivToUnitHom (χ : DirichletCharacter ℂ p) u
      map_one' := by ext; simp [MulChar.coe_equivToUnitHom]
      map_mul' := fun χ η => by
        ext
        simp [MulChar.coeToFun_mul] }
  have hψ : ∀ χ : D, ((ψ χ : ℂˣ) : ℂ) = (χ : DirichletCharacter ℂ p) u := fun χ => by
    simp [ψ, MulChar.coe_equivToUnitHom]
  have hpow : ∀ (χ : D) (n : ℕ), ((ψ χ ^ n : ℂˣ) : ℂ) = (χ : DirichletCharacter ℂ p)
      ((u ^ n : (ZMod p)ˣ) : ZMod p) := fun χ n => by
    rw [Units.val_pow_eq_pow_val, hψ, Units.val_pow_eq_pow_val, map_pow]
  -- every value is a `t`-th root of unity
  have hroot : ∀ χ : D, ψ χ ^ t = 1 := fun χ => by
    ext; rw [hpow, Units.val_one]; exact (ht t).mpr dvd_rfl χ χ.2
  set R := ψ.range with hR
  set m := Nat.card R with hm
  have hm0 : 0 < m := Nat.card_pos
  -- `t ∣ m`: every value is an `m`-th root of unity
  have htm : t ∣ m := by
    refine (ht m).mp fun χ hχ => ?_
    have h1 : (⟨ψ ⟨χ, hχ⟩, ⟨⟨χ, hχ⟩, rfl⟩⟩ : R) ^ m = 1 := pow_card_eq_one'
    have h2 : ψ ⟨χ, hχ⟩ ^ m = 1 := by
      simpa using congrArg Subtype.val h1
    have := congrArg Units.val h2
    rwa [hpow, Units.val_one] at this
  -- the values as a finset of `ℂ`
  let φ : D →* ℂ := (Units.coeHom ℂ).comp ψ
  have hφ : ∀ χ : D, φ χ = (χ : DirichletCharacter ℂ p) u := fun χ => hψ χ
  set S := (univ : Finset D).image φ with hS_def
  have hsub : S ⊆ Polynomial.nthRootsFinset t (1 : ℂ) := by
    intro z hz
    obtain ⟨χ, -, rfl⟩ := mem_image.mp hz
    rw [Polynomial.mem_nthRootsFinset ht0]
    change ((ψ χ : ℂˣ) : ℂ) ^ t = 1
    rw [← Units.val_pow_eq_pow_val, hroot, Units.val_one]
  have hSm : #S = m := by
    rw [hm, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr ?_
    refine Equiv.ofBijective (fun z => ⟨Units.mk0 z.1 ?_, ?_⟩) ⟨?_, ?_⟩
    · obtain ⟨χ, -, h⟩ := mem_image.mp z.2
      rw [← h]; exact (ψ χ).ne_zero
    · obtain ⟨χ, -, h⟩ := mem_image.mp z.2
      exact ⟨χ, Units.ext (by simpa [φ] using h)⟩
    · intro z w h
      have := congrArg (fun x : R => ((x : ℂˣ) : ℂ)) h
      exact Subtype.ext (by simpa using this)
    · rintro ⟨w, χ, rfl⟩
      exact ⟨⟨φ χ, mem_image_of_mem _ (mem_univ _)⟩, Subtype.ext (Units.ext rfl)⟩
  have hSt : #S ≤ t := by
    calc #S ≤ #(Polynomial.nthRootsFinset t (1 : ℂ)) := card_le_card hsub
      _ = t := (Complex.isPrimitiveRoot_exp t ht0.ne').card_nthRootsFinset
  have hmt : m = t := le_antisymm (hSm ▸ hSt) (Nat.le_of_dvd hm0 htm)
  have hS : S = Polynomial.nthRootsFinset t (1 : ℂ) :=
    eq_of_subset_of_card_le hsub (by
      rw [hSm, hmt, (Complex.isPrimitiveRoot_exp t ht0.ne').card_nthRootsFinset])
  -- fibres all have the same size `|D| / t`
  set k := #{χ ∈ (univ : Finset D) | φ χ = 1} with hk
  have hfib : ∀ z ∈ S, #{χ ∈ (univ : Finset D) | φ χ = z} = k := by
    intro z hz
    obtain ⟨χ, -, rfl⟩ := mem_image.mp hz
    exact MonoidHom.card_fiber_eq_of_mem_range φ ⟨χ, rfl⟩ ⟨1, map_one φ⟩
  have hcard : Nat.card D = t * k := by
    have h := card_eq_sum_card_image φ (univ : Finset D)
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, card_univ, hSm, hmt] at h
    rw [Nat.card_eq_fintype_card, h]
  have hk' : Nat.card D / t = k := by rw [hcard, Nat.mul_div_cancel_left _ ht0]
  calc ∏ χ : D, (1 - C ((χ : DirichletCharacter ℂ p) u) * X : ℂ⟦X⟧)
      = ∏ χ : D, (fun z : ℂ => (1 - C z * X : ℂ⟦X⟧)) (φ χ) := by simp_rw [hφ]
    _ = ∏ z ∈ S, (1 - C z * X : ℂ⟦X⟧) ^ #{χ ∈ (univ : Finset D) | φ χ = z} := by
        convert prod_comp (s := univ) (fun z : ℂ => (1 - C z * X : ℂ⟦X⟧)) (⇑φ)
    _ = ∏ z ∈ S, (1 - C z * X : ℂ⟦X⟧) ^ k := prod_congr rfl fun z hz => by rw [hfib z hz]
    _ = (1 - X ^ t) ^ (Nat.card D / t) := by
        rw [prod_pow, hS, prod_one_sub_root_mul_X ht0, hk']

/-- `{±1} ≤ (ZMod p)ˣ`. -/
abbrev pmOne (p : ℕ) : Subgroup (ZMod p)ˣ := Subgroup.zpowers (-1)

theorem mem_pmOne {x : (ZMod p)ˣ} : x ∈ pmOne p ↔ x = 1 ∨ x = -1 := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with hk | hk
    · left; exact hk.neg_one_zpow
    · right; exact hk.neg_one_zpow
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

/-- The even Dirichlet characters mod `p`, as the subgroup dual to `{±1}`. -/
def evenChars (p : ℕ) [Fact p.Prime] : Subgroup (DirichletCharacter ℂ p) :=
  (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ (pmOne p)).ofDual

theorem mem_evenChars {χ : DirichletCharacter ℂ p} : χ ∈ evenChars p ↔ χ.Even := by
  rw [evenChars, MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff, DirichletCharacter.Even]
  constructor
  · intro h
    simpa using h (-1) (Subgroup.mem_zpowers _)
  · intro h m hm
    rcases mem_pmOne.mp hm with rfl | rfl
    · simp
    · simpa using h

theorem card_evenChars : Nat.card (evenChars p) = Nat.card ((ZMod p)ˣ ⧸ pmOne p) :=
  MulChar.card_subgroupOrderIsoSubgroupMulChar

/-- The order of `u` in `(ZMod p)ˣ / {±1}`: the least `t > 0` with `u ^ t = ±1`. -/
def realOrder (u : (ZMod p)ˣ) : ℕ := orderOf (QuotientGroup.mk u : (ZMod p)ˣ ⧸ pmOne p)

theorem realOrder_pos (u : (ZMod p)ˣ) : 0 < realOrder u := orderOf_pos _

theorem realOrder_dvd_iff (u : (ZMod p)ˣ) (n : ℕ) :
    realOrder u ∣ n ↔ u ^ n = 1 ∨ u ^ n = -1 := by
  rw [realOrder, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    mem_pmOne]

open Classical in
/-- **Character side of K5.** `∏_{χ even} (1 - χ(u) X) = (1 - X^t)^{|(ZMod p)ˣ/±1| / t}` with
`t = realOrder u`. -/
theorem prod_even_one_sub_char_mul_X (u : (ZMod p)ˣ) :
    ∏ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter (fun χ => χ.Even),
        (1 - C (χ u) * X : ℂ⟦X⟧) =
      (1 - X ^ realOrder u) ^ (Nat.card ((ZMod p)ˣ ⧸ pmOne p) / realOrder u) := by
  rw [Finset.prod_subtype _ (p := fun χ => χ ∈ evenChars p) (fun χ => by
      rw [mem_filter, mem_evenChars]; simp),
    prod_subgroup_one_sub_char_mul_X (evenChars p) u (realOrder_pos u), card_evenChars]
  intro n
  rw [realOrder_dvd_iff, ← mem_pmOne]
  have := MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff (R := ℂ)
    (X := (evenChars p)) (m := u ^ n)
  rw [evenChars, OrderDual.toDual_ofDual, OrderIso.symm_apply_apply] at this
  exact this.symm

end characters

end RealCyclotomicZetaFC

namespace RealCyclotomicZetaFC

/-! ## Ideal side: residue fields of a number field -/

section residue

variable {L : Type*} [Field L] [NumberField L]

/-- Fermat in a residue field: `x ^ N(𝔭) ≡ x (mod 𝔭)`. -/
theorem pow_absNorm_sub_mem (𝔭 : Ideal (𝓞 L)) [𝔭.IsMaximal] (h𝔭 : 𝔭 ≠ ⊥) (x : 𝓞 L) :
    x ^ absNorm 𝔭 - x ∈ 𝔭 := by
  have := finiteQuotientOfFreeOfNeBot 𝔭 h𝔭
  let _ := Ideal.Quotient.field 𝔭
  let _ := Fintype.ofFinite (𝓞 L ⧸ 𝔭)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]

/-- If every `x` satisfies `x ^ T ≡ x (mod 𝔭)` with `T > 1`, then `N(𝔭) ≤ T`. -/
theorem absNorm_le_of_forall_pow_sub_mem (𝔭 : Ideal (𝓞 L)) [𝔭.IsMaximal] (h𝔭 : 𝔭 ≠ ⊥) {T : ℕ}
    (hT : 1 < T) (h : ∀ x : 𝓞 L, x ^ T - x ∈ 𝔭) : absNorm 𝔭 ≤ T := by
  classical
  have := finiteQuotientOfFreeOfNeBot 𝔭 h𝔭
  let _ := Ideal.Quotient.field 𝔭
  let _ := Fintype.ofFinite (𝓞 L ⧸ 𝔭)
  set F := 𝓞 L ⧸ 𝔭
  have hdeg : (Polynomial.X ^ T - Polynomial.X : Polynomial F).natDegree = T := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hT]
  have hne : (Polynomial.X ^ T - Polynomial.X : Polynomial F) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hroots : (univ : Finset F).val ⊆ (Polynomial.X ^ T - Polynomial.X : Polynomial F).roots := by
    intro y _
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact h x
  have := Polynomial.card_le_degree_of_subset_roots hroots
  rw [hdeg, card_univ] at this
  rw [absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  exact this

end residue

end RealCyclotomicZetaFC

namespace RealCyclotomicZetaFC

/-! ## Ideal side: primes of `ℚ(ζ_p)⁺` -/

section real

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
  [IsCyclotomicExtension {p} ℚ K] [IsCMField K]

local notation3 "K⁺" => maximalRealSubfield K

theorem complexConj_of_pow_eq_one {w : K} {n : ℕ} (hn : n ≠ 0) (h : w ^ n = 1) :
    IsCMField.complexConj K w = w⁻¹ := by
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply φ.injective
  have h1 : ‖φ w‖ = 1 := by
    have : ‖φ w‖ ^ n = 1 := by rw [← norm_pow, ← map_pow, h, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp this
  rw [IsCMField.complexEmbedding_complexConj, map_inv₀, Complex.inv_def, Complex.normSq_eq_norm_sq,
    h1]
  simp

/-- On `𝓞 K`, complex conjugation sends `ζ` to `ζ ^ (p - 1)`. -/
theorem ringOfIntegersComplexConj_zeta :
    IsCMField.ringOfIntegersComplexConj K (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger =
      (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger ^ (p - 1) := by
  set hw := IsCyclotomicExtension.zeta_spec p ℚ K
  rw [RingOfIntegers.ext_iff, IsCMField.coe_ringOfIntegersComplexConj]
  push_cast
  change IsCMField.complexConj K (IsCyclotomicExtension.zeta p ℚ K) =
    (IsCyclotomicExtension.zeta p ℚ K) ^ (p - 1)
  rw [complexConj_of_pow_eq_one K hp.out.ne_zero hw.pow_eq_one]
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le, hw.pow_eq_one]

theorem ringOfIntegersComplexConj_zeta_pow :
    IsCMField.ringOfIntegersComplexConj K
        ((IsCyclotomicExtension.zeta_spec p ℚ K).toInteger ^ (p - 1)) =
      (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger := by
  rw [← ringOfIntegersComplexConj_zeta K p]
  apply RingOfIntegers.ext
  rw [IsCMField.coe_ringOfIntegersComplexConj, IsCMField.coe_ringOfIntegersComplexConj,
    IsCMField.complexConj_apply_apply]

/-- `ζ + ζ⁻¹` comes from `𝓞 K⁺`. -/
theorem exists_trace_zeta : ∃ s : 𝓞 K⁺, algebraMap (𝓞 K⁺) (𝓞 K) s =
    (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger +
      (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger ^ (p - 1) := by
  set z := (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
  have h : IsCMField.ringOfIntegersComplexConj K (z + z ^ (p - 1)) = z + z ^ (p - 1) := by
    rw [map_add, ringOfIntegersComplexConj_zeta_pow K p, ringOfIntegersComplexConj_zeta K p,
      add_comm]
  obtain ⟨s, hs⟩ := (IsCMField.ringOfIntegersComplexConj_eq_self_iff K _).mp h
  exact ⟨s, hs⟩

/-- **Inertia degree in `K⁺` of a prime `q ≠ p`**: every prime of `𝓞 K⁺` over `q` has residue
degree the order of `q` in `(ZMod p)ˣ / {±1}`. -/
theorem inertiaDeg_eq_realOrder {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) (𝔭 : Ideal (𝓞 K⁺))
    [𝔭.IsPrime] [𝔭.LiesOver (span {(q : ℤ)})] :
    𝔭.inertiaDeg ℤ = realOrder (ZMod.unitOfCoprime q ((Nat.coprime_primes hq hp.out).mpr hqp)) := by
  classical
  have hcop : q.Coprime p := (Nat.coprime_primes hq hp.out).mpr hqp
  set u := ZMod.unitOfCoprime q hcop with hu_def
  have hu : (u : ZMod p) = q := ZMod.coe_unitOfCoprime q hcop
  have := span_isMaximal hq
  have h𝔭0 : 𝔭 ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot (span_ne_bot hq) 𝔭
  have : 𝔭.IsMaximal := Ideal.IsPrime.isMaximal ‹_› h𝔭0
  obtain ⟨P, hPm, hPo⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) 𝔭
  have hmemP : ∀ x : 𝓞 K⁺, algebraMap (𝓞 K⁺) (𝓞 K) x ∈ P ↔ x ∈ 𝔭 := by
    intro x
    rw [Ideal.over_def P 𝔭]
    rfl
  have hq𝔭 : ((q : ℤ) : 𝓞 K⁺) ∈ 𝔭 := by
    have h1 : (q : ℤ) ∈ 𝔭.under ℤ := by
      rw [← Ideal.over_def 𝔭 (span {(q : ℤ)})]; exact mem_span_singleton_self _
    simpa using h1
  have hqP : (q : 𝓞 K) ∈ P := by
    have := (hmemP _).mpr hq𝔭
    simpa using this
  let _ := Ideal.Quotient.field P
  set κ := 𝓞 K ⧸ P
  have hqκ : (q : κ) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hqP
  have : Fact q.Prime := ⟨hq⟩
  have : CharP κ q := (CharP.charP_iff_prime_eq_zero hq).mpr hqκ
  set hw := IsCyclotomicExtension.zeta_spec p ℚ K
  set z := hw.toInteger with hz_def
  have hz : z ^ p = 1 := hw.toInteger_isPrimitiveRoot.pow_eq_one
  set a : κ := Ideal.Quotient.mk P z with ha_def
  have hap : a ^ p = 1 := by rw [ha_def, ← map_pow, hz, map_one]
  have ha1 : a ≠ 1 := by
    intro h
    have hs := hw.toInteger_isPrimitiveRoot.geom_sum_eq_zero hp.out.one_lt
    have := congrArg (Ideal.Quotient.mk P) hs
    rw [map_sum, _root_.map_zero] at this
    have h2 : ∑ i ∈ range p, a ^ i = 0 := by rw [ha_def]; simpa only [map_pow] using this
    rw [h] at h2
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h2
    have hdvd := (CharP.cast_eq_zero_iff κ q p).mp h2
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp hdvd)
  have hord : orderOf a = p := orderOf_eq_prime hap ha1
  have hfin : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.out.pos, hap⟩
  have hpowmod : ∀ n m : ℕ, a ^ n = a ^ m ↔ n ≡ m [MOD p] := fun n m => by
    rw [hfin.pow_eq_pow_iff_modEq, hord]
  have hu1 : ∀ n : ℕ, u ^ n = 1 ↔ q ^ n ≡ 1 [MOD p] := fun n => by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, hu, Units.val_one, ← Nat.cast_pow,
      ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  have hu2 : ∀ n : ℕ, u ^ n = -1 ↔ q ^ n ≡ p - 1 [MOD p] := fun n => by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, hu, Units.val_neg, Units.val_one, ← Nat.cast_pow,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_sub hp.out.one_le, ZMod.natCast_self, zero_sub,
      Nat.cast_one]
  set f := 𝔭.inertiaDeg ℤ with hf_def
  have hN : q ^ f = absNorm 𝔭 := pow_inertiaDeg q 𝔭
  set t := realOrder u with ht_def
  -- (a) `t ∣ f`
  have htf : t ∣ f := by
    obtain ⟨s, hs⟩ := exists_trace_zeta K p
    set S : κ := Ideal.Quotient.mk P (algebraMap (𝓞 K⁺) (𝓞 K) s) with hS_def
    have hS : S = a + a ^ (p - 1) := by rw [hS_def, hs, map_add, map_pow]
    have hSN : S ^ (q ^ f) = S := by
      have h1 := (hmemP _).mpr (pow_absNorm_sub_mem 𝔭 h𝔭0 s)
      rw [← Ideal.Quotient.eq_zero_iff_mem] at h1
      simp only [map_sub, map_pow, sub_eq_zero, ← hN] at h1
      exact h1
    have hap' : a ^ (p - 1) * a = 1 := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, hap]
    have heq0 : a ^ 2 - S * a + 1 = 0 := by rw [hS]; linear_combination -hap'
    set b := a ^ q ^ f with hb
    have hF : b ^ 2 - S * b + 1 = 0 := by
      have := congrArg (iterateFrobenius κ q f) heq0
      rwa [map_add, map_sub, map_mul, map_pow, map_one, _root_.map_zero, iterateFrobenius_def,
        iterateFrobenius_def, hSN] at this
    have hprod : (b - a) * (b - a ^ (p - 1)) = 0 := by
      rw [hS] at hF; linear_combination hF + hap'
    rcases mul_eq_zero.mp hprod with h | h
    · rw [sub_eq_zero, ← pow_one a, hb, pow_one, ← pow_one a] at h
      have h' : a ^ (q ^ f) = a ^ 1 := by simpa using h
      exact (realOrder_dvd_iff u f).mpr (Or.inl ((hu1 f).mpr ((hpowmod _ _).mp h')))
    · rw [sub_eq_zero] at h
      exact (realOrder_dvd_iff u f).mpr (Or.inr ((hu2 f).mpr ((hpowmod _ _).mp h)))
  -- (b) `f ≤ t`
  have hft : f ≤ t := by
    have ht0 : 0 < t := realOrder_pos u
    have hfrob : ∀ σ : 𝓞 K →+* 𝓞 K, Ideal.Quotient.mk P (σ z) = a ^ (q ^ t) →
        ∀ x, Ideal.Quotient.mk P (σ x) = (Ideal.Quotient.mk P x) ^ (q ^ t) := by
      intro σ hσ x
      have hext : ((Ideal.Quotient.mk P).comp σ).toIntAlgHom =
          ((iterateFrobenius κ q t).comp (Ideal.Quotient.mk P)).toIntAlgHom := by
        refine AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hw)
          fun y hy => ?_
        rw [Set.mem_singleton_iff] at hy
        subst hy
        simpa [iterateFrobenius_def] using hσ
      exact congrArg (fun φ : 𝓞 K →ₐ[ℤ] κ => φ x) hext
    have hfix : ∀ x : 𝓞 K⁺, x ^ (q ^ t) - x ∈ 𝔭 := by
      intro x
      rw [← hmemP, ← Ideal.Quotient.eq_zero_iff_mem]
      simp only [map_sub, map_pow, sub_eq_zero]
      rcases (realOrder_dvd_iff u t).mp dvd_rfl with h1 | h1
      · have := hfrob (RingHom.id _) (by
          rw [RingHom.id_apply, ← ha_def]
          have := (hpowmod (q ^ t) 1).mpr ((hu1 t).mp h1)
          rw [pow_one] at this; exact this.symm) (algebraMap (𝓞 K⁺) (𝓞 K) x)
        rw [RingHom.id_apply] at this
        exact this.symm
      · let c := IsCMField.ringOfIntegersComplexConj K
        have := hfrob (c : 𝓞 K →+* 𝓞 K) (by
          change Ideal.Quotient.mk P (c z) = _
          rw [ringOfIntegersComplexConj_zeta K p, map_pow, ← ha_def]
          exact ((hpowmod (q ^ t) (p - 1)).mpr ((hu2 t).mp h1)).symm)
          (algebraMap (𝓞 K⁺) (𝓞 K) x)
        change Ideal.Quotient.mk P (c (algebraMap (𝓞 K⁺) (𝓞 K) x)) = _ at this
        rw [AlgEquiv.commutes] at this
        exact this.symm
    have hle := absNorm_le_of_forall_pow_sub_mem 𝔭 h𝔭0 (Nat.one_lt_pow ht0.ne' hq.one_lt) hfix
    rw [← hN] at hle
    exact (Nat.pow_le_pow_iff_right hq.one_lt).mp hle
  have hf0 : 0 < f := inertiaDeg_pos _ _
  exact le_antisymm hft (Nat.le_of_dvd hf0 htf)

/-- The prime `p` has a unique prime `𝔭₀` above it in `K⁺`: every prime of `𝓞 K⁺` over `p` is
the contraction of `(ζ - 1)`. -/
theorem eq_under_of_liesOver_self (𝔭 : Ideal (𝓞 K⁺)) [𝔭.IsPrime] [𝔭.LiesOver (span {(p : ℤ)})] :
    𝔭 = (span {(IsCyclotomicExtension.zeta_spec p ℚ K).toInteger - 1}).under (𝓞 K⁺) := by
  have := span_isMaximal hp.out
  have h𝔭0 : 𝔭 ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot (span_ne_bot hp.out) 𝔭
  have : 𝔭.IsMaximal := Ideal.IsPrime.isMaximal ‹_› h𝔭0
  obtain ⟨P, hPm, hPo⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) 𝔭
  have : P.LiesOver (span {(p : ℤ)}) := Ideal.LiesOver.trans P 𝔭 _
  rw [Ideal.over_def P 𝔭, IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' p K
    (IsCyclotomicExtension.zeta_spec p ℚ K) P]

/-- Every prime of `𝓞 K⁺` over `p` has residue degree `1`. -/
theorem inertiaDeg_of_liesOver_self (𝔭 : Ideal (𝓞 K⁺)) [𝔭.IsPrime]
    [𝔭.LiesOver (span {(p : ℤ)})] : 𝔭.inertiaDeg ℤ = 1 := by
  have := span_isMaximal hp.out
  have h𝔭0 : 𝔭 ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot (span_ne_bot hp.out) 𝔭
  have : 𝔭.IsMaximal := Ideal.IsPrime.isMaximal ‹_› h𝔭0
  obtain ⟨P, hPm, hPo⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) 𝔭
  have : P.LiesOver (span {(p : ℤ)}) := Ideal.LiesOver.trans P 𝔭 _
  have hP0 : P ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot (span_ne_bot hp.out) P
  have hNP : absNorm P = p := by
    rw [← pow_inertiaDeg p P, IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime p K P, pow_one]
  have hfix : ∀ x : 𝓞 K⁺, x ^ p - x ∈ 𝔭 := by
    intro x
    have h := pow_absNorm_sub_mem P hP0 (algebraMap (𝓞 K⁺) (𝓞 K) x)
    rw [hNP, ← map_pow, ← map_sub] at h
    rw [Ideal.over_def P 𝔭]
    exact h
  have hle := absNorm_le_of_forall_pow_sub_mem 𝔭 h𝔭0 hp.out.one_lt hfix
  rw [← pow_inertiaDeg p 𝔭] at hle
  have h1 : 𝔭.inertiaDeg ℤ ≤ 1 :=
    (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (by rwa [pow_one])
  have h0 : 0 < 𝔭.inertiaDeg ℤ := inertiaDeg_pos _ _
  omega

/-- The local factor of `ζ_{K⁺}` at `p`. -/
theorem prod_primesOver_self_real :
    ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K⁺),
      (1 - X ^ P.inertiaDeg ℤ : ℂ⟦X⟧) = 1 - X := by
  classical
  have := span_isMaximal hp.out
  set T := IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K⁺)
  have hmem : ∀ P, P ∈ T ↔ P.IsPrime ∧ P.LiesOver (span {(p : ℤ)}) := fun P =>
    IsDedekindDomain.mem_primesOverFinset_iff (span_ne_bot hp.out) (𝓞 K⁺)
  obtain ⟨𝔭, h𝔭m, h𝔭o⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K⁺)
    (span {(p : ℤ)})
  have hT : T = {𝔭} := by
    ext P
    rw [hmem, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rw [eq_under_of_liesOver_self K p P, eq_under_of_liesOver_self K p 𝔭]
    · rintro rfl; exact ⟨h𝔭m.isPrime, h𝔭o⟩
  rw [hT, Finset.prod_singleton, inertiaDeg_of_liesOver_self K p 𝔭, pow_one]

/-- `[K⁺ : ℚ] = |(ZMod p)ˣ / {±1}|`. -/
theorem finrank_real_eq_card (hp2 : p ≠ 2) :
    Module.finrank ℚ K⁺ = Nat.card ((ZMod p)ˣ ⧸ pmOne p) := by
  have h1 := Module.finrank_mul_finrank ℚ K⁺ K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two K⁺ K, IsCyclotomicExtension.Rat.finrank p K,
    Nat.totient_prime hp.out] at h1
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (pmOne p)
  have h3 : Nat.card (pmOne p) = 2 := by
    rw [Nat.card_zpowers, ← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one,
      ZMod.ringChar_zmod_n, if_neg hp2]
  rw [h3, Nat.card_eq_fintype_card, ZMod.card_units] at h2
  omega

/-- Primes `q ≠ p` are unramified in `K⁺`. -/
theorem ramificationIdx_eq_one_of_ne {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) (𝔭 : Ideal (𝓞 K⁺))
    [𝔭.IsPrime] [𝔭.LiesOver (span {(q : ℤ)})] : 𝔭.ramificationIdx ℤ = 1 := by
  have := span_isMaximal hq
  have h𝔭0 : 𝔭 ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot (span_ne_bot hq) 𝔭
  have : 𝔭.IsMaximal := Ideal.IsPrime.isMaximal ‹_› h𝔭0
  have hq' : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hnd : ¬ (q : ℤ) ∣ discr K⁺ := by
    intro h
    have h2 := h.trans (NumberField.discr_dvd_discr K⁺ K)
    rw [IsCyclotomicExtension.Rat.discr_prime p K] at h2
    have h3 : (q : ℤ) ∣ (p : ℤ) ^ (p - 2) := by
      rcases hq'.dvd_or_dvd h2 with h4 | h4
      · exact absurd (dvd_neg.mp (hq'.dvd_of_dvd_pow h4)) hq'.not_dvd_one
      · exact h4
    have h5 : q ∣ p := by exact_mod_cast hq'.dvd_of_dvd_pow h3
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp h5)
  have := (NumberField.not_dvd_discr_iff_forall_liesOver K⁺ (𝓞 K⁺) hq').mp hnd 𝔭 ‹_› ‹_›
  exact Ideal.ramificationIdx_eq_one 𝔭 ℤ

/-- The local factor of `ζ_{K⁺}` at a prime `q ≠ p`:
`∏_{𝔭 | q} (1 - X^{f(𝔭)}) = (1 - X^t)^{[K⁺:ℚ]/t}` with `t` the order of `q` mod `±1`. -/
theorem prod_primesOver_real_of_ne (hp2 : p ≠ 2) {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) :
    ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K⁺),
      (1 - X ^ P.inertiaDeg ℤ : ℂ⟦X⟧) =
    (1 - X ^ realOrder (ZMod.unitOfCoprime q ((Nat.coprime_primes hq hp.out).mpr hqp))) ^
      (Nat.card ((ZMod p)ˣ ⧸ pmOne p) /
        realOrder (ZMod.unitOfCoprime q ((Nat.coprime_primes hq hp.out).mpr hqp))) := by
  classical
  have := span_isMaximal hq
  set u := ZMod.unitOfCoprime q ((Nat.coprime_primes hq hp.out).mpr hqp)
  set T := IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K⁺)
  have hmem : ∀ P, P ∈ T ↔ P.IsPrime ∧ P.LiesOver (span {(q : ℤ)}) := fun P =>
    IsDedekindDomain.mem_primesOverFinset_iff (span_ne_bot hq) (𝓞 K⁺)
  have hf : ∀ P ∈ T, P.inertiaDeg ℤ = realOrder u := by
    intro P hP
    obtain ⟨h1, h2⟩ := (hmem P).mp hP
    exact inertiaDeg_eq_realOrder K p hq hqp P
  rw [prod_congr rfl (fun P hP => by rw [hf P hP]), prod_const]
  congr 1
  -- count the primes with the fundamental identity
  have hfin : ((span {(q : ℤ)}).primesOver (𝓞 K⁺)).Finite := by
    rw [← IsDedekindDomain.coe_primesOverFinset (span_ne_bot hq)]; exact Finset.finite_toSet _
  letI := hfin.fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (span {(q : ℤ)}) (𝓞 K⁺)
  have hterm : ∀ P : (span {(q : ℤ)}).primesOver (𝓞 K⁺),
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ = realOrder u := by
    intro P
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver (span {(q : ℤ)}) := P.2.2
    rw [ramificationIdx_eq_one_of_ne K p hq hqp P.1, one_mul,
      inertiaDeg_eq_realOrder K p hq hqp P.1]
  rw [Finset.sum_congr rfl (fun P _ => hterm P), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, RingOfIntegers.rank, finrank_real_eq_card K p hp2] at hsum
  have hcard : Fintype.card ((span {(q : ℤ)}).primesOver (𝓞 K⁺)) = #T := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq,
      ← IsDedekindDomain.coe_primesOverFinset (span_ne_bot hq), Set.ncard_coe_finset]
  rw [← hsum, hcard, Nat.mul_div_cancel _ (realOrder_pos u)]

end real

end RealCyclotomicZetaFC
