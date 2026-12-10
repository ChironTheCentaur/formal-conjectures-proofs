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
