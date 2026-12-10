module

public import Mathlib

/-!
# K4: the Dedekind zeta function of `ℚ(ζ_p)` as a product of Dirichlet L-functions

Rung K4 of the Kummer's-criterion split for FC-P42 (`RegularPrimes.KummerCriterionMp`).

For a prime `p` and `K = ℚ(ζ_p)` (`IsCyclotomicExtension {p} ℚ K`), for `Re s > 1`:

* `CyclotomicZetaFC.dedekindZeta_eq_riemannZeta_mul_prod_LFunction`:
  `ζ_K(s) = ζ(s) · ∏_{χ ≠ 1} L(s, χ)`, the product over the nontrivial Dirichlet characters mod `p`
  (all primitive, since `p` is prime);
* `CyclotomicZetaFC.dedekindZeta_eq_prod_LFunction`:
  `ζ_K(s) = (1 - p^{-s})⁻¹ · ∏_χ L(s, χ)`, the product over *all* characters mod `p`.

Note: the plain product `∏_χ L(s, χ)` over all characters mod `p` is *not* `ζ_K(s)`: every
character mod `p`, the trivial one included, vanishes at `p`, so that product has no Euler factor
at `p`, while `ζ_K` has the factor `(1 - p^{-s})⁻¹` from the unique (totally ramified) prime over `p`.

## Route (clean-room, Mathlib only)

Everything is compared coefficientwise, as arithmetic functions.

1. `idealCount K n = #{I ⊆ 𝓞 K : N I = n}` is multiplicative (`idealCount_isMultiplicative`): for
   coprime `m, n`, `(I, J) ↦ I * J` is a bijection onto ideals of norm `m n`, with inverse
   `I ↦ (I ⊔ (m), I ⊔ (n))`.
2. For a prime `q`, the *local series* `Σ_k f(q^k) X^k ∈ ℂ⟦X⟧` is a ring homomorphism for Dirichlet
   convolution on the `q`-part (`localSeries_mul`).
3. The local series of `idealCount K` at `q` is the inverse of `∏_{P | q} (1 - X^{f_P})`
   (`localSeries_idealCount_mul_prod`), for any number field: by induction on the set of allowed
   primes, splitting ideals by divisibility by one prime `P`.
4. For `q ≠ p`, all `f_P = f = ord_p(q)` and there are `g = (p-1)/f` of them; on the character
   side, `∏_χ (1 - χ(q) X) = (1 - X^f)^g` (`prod_one_sub_char_mul_X`), from the fibres of
   `χ ↦ χ(q)`. At `q = p` both sides have local series `(1 - X)⁻¹`.
5. Two multiplicative arithmetic functions with equal local series at every prime are equal; the
   L-series of a convolution is the product of the L-series (Mathlib `LSeries_mul'`).
-/

set_option autoImplicit false

@[expose] public section

open scoped NumberField ArithmeticFunction.zeta
open ArithmeticFunction PowerSeries Ideal NumberField Finset

noncomputable section

namespace CyclotomicZetaFC

/-! ## Local series of an arithmetic function at a prime -/

/-- The local series `Σ_k f(q^k) X^k` of an arithmetic function at `q`. -/
def localSeries (q : ℕ) (f : ArithmeticFunction ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun k ↦ f (q ^ k)

@[simp] theorem coeff_localSeries (q : ℕ) (f : ArithmeticFunction ℂ) (k : ℕ) :
    coeff k (localSeries q f) = f (q ^ k) := by
  simp [localSeries]

theorem localSeries_mul {q : ℕ} (hq : q.Prime) (f g : ArithmeticFunction ℂ) :
    localSeries q (f * g) = localSeries q f * localSeries q g := by
  ext k
  rw [coeff_localSeries, mul_apply, coeff_mul, Nat.sum_divisorsAntidiagonal (fun x y => f x * g y),
    Nat.divisors_prime_pow hq, Finset.sum_map, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk, coeff_localSeries]
  rw [Nat.pow_div (by simpa [Nat.lt_succ_iff] using hi) hq.pos]

theorem localSeries_one {q : ℕ} (hq : q.Prime) : localSeries q 1 = 1 := by
  ext k
  rcases k with _ | k
  · simp
  · simp [one_apply, hq.ne_one]

theorem localSeries_prod {q : ℕ} (hq : q.Prime) {ι : Type*} (s : Finset ι)
    (f : ι → ArithmeticFunction ℂ) :
    localSeries q (∏ i ∈ s, f i) = ∏ i ∈ s, localSeries q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localSeries_one hq]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, localSeries_mul hq, ih]

/-- Two multiplicative arithmetic functions with the same local series at every prime agree. -/
theorem eq_of_localSeries_eq {f g : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (h : ∀ q : ℕ, q.Prime → localSeries q f = localSeries q g) :
    f = g := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers f hf g hg]
  intro q k hq
  simpa using congrArg (coeff k) (h q hq)

/-! ## Dirichlet characters as arithmetic functions -/

/-- A Dirichlet character as an arithmetic function. -/
def charFun {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  toArithmeticFunction fun n ↦ χ n

theorem charFun_apply {N : ℕ} (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : n ≠ 0) :
    charFun χ n = χ n := by
  simp [charFun, toArithmeticFunction, hn]

theorem charFun_isMultiplicative {N : ℕ} (χ : DirichletCharacter ℂ N) :
    (charFun χ).IsMultiplicative := by
  refine ⟨by simp [charFun_apply], fun {m n} _ => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [charFun_apply χ (mul_ne_zero hm hn), charFun_apply χ hm, charFun_apply χ hn,
    Nat.cast_mul, map_mul]

theorem geom_mul (a : ℂ) : (PowerSeries.mk fun k => a ^ k) * (1 - C a * X) = 1 := by
  have := congrArg (rescale a) (mk_one_mul_one_sub_eq_one ℂ)
  simpa [rescale_mk, rescale_X] using this

theorem localSeries_charFun {N : ℕ} {q : ℕ} (hq : q.Prime) (χ : DirichletCharacter ℂ N) :
    localSeries q (charFun χ) = PowerSeries.mk fun k => χ q ^ k := by
  ext k
  simp [charFun_apply χ (pow_ne_zero k hq.ne_zero)]

/-- The local series of a completely multiplicative function is geometric. -/
theorem localSeries_charFun_mul {N : ℕ} {q : ℕ} (hq : q.Prime) (χ : DirichletCharacter ℂ N) :
    localSeries q (charFun χ) * (1 - C (χ q) * X) = 1 := by
  rw [localSeries_charFun hq, geom_mul]

theorem localSeries_zeta_mul {q : ℕ} (hq : q.Prime) :
    localSeries q (ζ : ArithmeticFunction ℂ) * (1 - X) = 1 := by
  have : localSeries q (ζ : ArithmeticFunction ℂ) = PowerSeries.mk fun k => (1 : ℂ) ^ k := by
    ext k; simp [natCoe_apply, zeta_apply, hq.ne_zero]
  rw [this]; simpa using geom_mul 1

theorem charFun_LSeries {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) :
    LSeries (⇑(charFun χ)) s = LSeries (fun n => χ n) s :=
  LSeries_congr (fun hn => charFun_apply χ hn) s

theorem charFun_LSeriesSummable {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (⇑(charFun χ)) s :=
  (LSeriesSummable_congr s (fun hn => charFun_apply χ hn)).mpr
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs)

open ArithmeticFunction in
theorem LSeries_prod_charFun {N : ℕ} [NeZero N] {s : ℂ} (hs : 1 < s.re) (T : Finset (DirichletCharacter ℂ N)) :
    LSeriesSummable (⇑(∏ χ ∈ T, charFun χ)) s ∧
      LSeries (⇑(∏ χ ∈ T, charFun χ)) s = ∏ χ ∈ T, χ.LFunction s := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h1 : (⇑(1 : ArithmeticFunction ℂ)) = LSeries.delta := one_eq_delta
    rw [prod_empty, prod_empty, h1, LSeries_delta, Pi.one_apply]
    refine ⟨(hasSum_single 1 fun n hn => ?_).summable, rfl⟩
    simp [LSeries.term_delta, hn]
  | insert χ T hχ ih =>
    rw [prod_insert hχ, prod_insert hχ, LSeries_mul' (charFun_LSeriesSummable χ hs) ih.1, ih.2,
      charFun_LSeries, DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact ⟨LSeriesSummable_mul (charFun_LSeriesSummable χ hs) ih.1, rfl⟩

/-! ## Characters mod `p` evaluated at a unit -/

theorem prod_one_sub_root_mul_X {f : ℕ} (hf : 0 < f) :
    ∏ z ∈ Polynomial.nthRootsFinset f (1 : ℂ), (1 - C z * X : ℂ⟦X⟧) = 1 - X ^ f := by
  have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  have hpoly : ∏ z ∈ Polynomial.nthRootsFinset f (1 : ℂ),
      (1 - Polynomial.C z * Polynomial.X) = 1 - Polynomial.X ^ f := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    rcases eq_or_ne x 0 with rfl | hx
    · simp [zero_pow hf.ne']
    have h := congrArg (Polynomial.eval x⁻¹) (Polynomial.X_pow_sub_one_eq_prod hf hζ)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] at h
    calc ∏ z ∈ Polynomial.nthRootsFinset f (1 : ℂ), (1 - z * x)
        = ∏ z ∈ Polynomial.nthRootsFinset f (1 : ℂ), (x * (x⁻¹ - z)) := by
          refine prod_congr rfl fun z _ => ?_
          field_simp
      _ = x ^ f * (x⁻¹ ^ f - 1) := by
          rw [prod_mul_distrib, prod_const, hζ.card_nthRootsFinset, h]
      _ = 1 - x ^ f := by
          rw [inv_pow, mul_sub, mul_inv_cancel₀ (pow_ne_zero f hx), mul_one]
  have := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hpoly
  simpa [map_prod] using this


/-- `∏_χ (1 - χ(u) X) = (1 - X^f)^{(p-1)/f}` where `f` is the order of `u` mod `p`. -/
theorem prod_one_sub_char_mul_X (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    ∏ χ : DirichletCharacter ℂ p, (1 - C (χ u) * X : ℂ⟦X⟧) =
      (1 - X ^ orderOf u) ^ ((p - 1) / orderOf u) := by
  classical
  set f := orderOf u with hf_def
  have hf : 0 < f := orderOf_pos u
  let φ : DirichletCharacter ℂ p →* ℂ :=
    { toFun := fun χ => χ u
      map_one' := by simp
      map_mul' := fun χ ψ => by simp [MulChar.coeToFun_mul] }
  have hφ : ∀ χ : DirichletCharacter ℂ p, φ χ = χ u := fun _ => rfl
  -- kernel fibre
  let H : Subgroup (ZMod p)ˣ := Subgroup.zpowers u
  have hker : #{χ : DirichletCharacter ℂ p | φ χ = 1} = (p - 1) / f := by
    have h1 := MulChar.card_subgroupOrderIsoSubgroupMulChar (M := ZMod p) (R := ℂ) (H := H)
    have h2 : Nat.card ((ZMod p)ˣ ⧸ H) = (p - 1) / f := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ZMod.card_units] at this
      rw [this, Nat.mul_div_cancel _ hf]
    rw [← h2, ← h1, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun χ => ?_)
    rw [MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff]
    simp only [hφ]
    rw [Finset.mem_filter_univ]
    constructor
    · intro h m hm
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
      have : MulChar.equivToUnitHom χ u = 1 := Units.ext (by simpa using h)
      have h3 : MulChar.equivToUnitHom χ (u ^ k) = 1 := by rw [map_zpow, this, one_zpow]
      rw [← MulChar.coe_equivToUnitHom, h3, Units.val_one]
    · intro h
      exact h u (Subgroup.mem_zpowers u)
  have hcard : Fintype.card (DirichletCharacter ℂ p) = p - 1 := by
    rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
      Nat.card_eq_fintype_card, ZMod.card_units]
  set S := (univ : Finset (DirichletCharacter ℂ p)).image φ with hS_def
  have hfib : ∀ z ∈ S, #{χ ∈ univ | φ χ = z} = (p - 1) / f := by
    intro z hz
    obtain ⟨χ, -, rfl⟩ := mem_image.mp hz
    rw [← hker]
    exact MonoidHom.card_fiber_eq_of_mem_range φ ⟨χ, rfl⟩ ⟨1, map_one φ⟩
  have hsub : S ⊆ Polynomial.nthRootsFinset f (1 : ℂ) := by
    intro z hz
    obtain ⟨χ, -, rfl⟩ := mem_image.mp hz
    rw [Polynomial.mem_nthRootsFinset hf, hφ, ← MulChar.coe_equivToUnitHom,
      ← Units.val_pow_eq_pow_val, ← map_pow, hf_def, pow_orderOf_eq_one, map_one, Units.val_one]
  have hdvd : f ∣ p - 1 := by rw [← ZMod.card_units p]; exact orderOf_dvd_card
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hScard : #S = f := by
    have h := card_eq_sum_card_image φ (univ : Finset (DirichletCharacter ℂ p))
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, card_univ, hcard] at h
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : 0 < g := by
      rcases Nat.eq_zero_or_pos g with h0 | h0
      · rw [h0, mul_zero] at hg; omega
      · exact h0
    rw [hg, Nat.mul_div_cancel_left _ hf] at h
    exact (Nat.eq_of_mul_eq_mul_right hg0 h).symm
  have hS : S = Polynomial.nthRootsFinset f (1 : ℂ) :=
    eq_of_subset_of_card_le hsub (by
      rw [hScard, (Complex.isPrimitiveRoot_exp f hf.ne').card_nthRootsFinset])
  calc ∏ χ : DirichletCharacter ℂ p, (1 - C (χ u) * X : ℂ⟦X⟧)
      = ∏ χ : DirichletCharacter ℂ p, (fun z : ℂ => (1 - C z * X : ℂ⟦X⟧)) (φ χ) := rfl
    _ = ∏ z ∈ S, (1 - C z * X : ℂ⟦X⟧) ^ #{χ ∈ univ | φ χ = z} := by
        convert prod_comp (s := univ) (fun z : ℂ => (1 - C z * X : ℂ⟦X⟧)) (⇑φ)
    _ = ∏ z ∈ S, (1 - C z * X : ℂ⟦X⟧) ^ ((p - 1) / f) :=
        prod_congr rfl fun z hz => by rw [hfib z hz]
    _ = (1 - X ^ f) ^ ((p - 1) / f) := by
        rw [prod_pow, hS, prod_one_sub_root_mul_X hf]

/-! ## The ideal-count arithmetic function of a number field -/

variable (K : Type*) [Field K] [NumberField K]

/-- `n ↦ #{I : N I = n}`, the coefficients of the Dedekind zeta function. -/
def idealCount : ArithmeticFunction ℂ :=
  toArithmeticFunction fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)

theorem idealCount_apply {n : ℕ} (hn : n ≠ 0) :
    idealCount K n = Nat.card {I : Ideal (𝓞 K) // absNorm I = n} := by
  simp [idealCount, toArithmeticFunction, hn]

theorem LSeries_idealCount (s : ℂ) : LSeries (⇑(idealCount K)) s = dedekindZeta K s := by
  rw [dedekindZeta]
  exact LSeries_congr (fun hn => idealCount_apply K hn) s

section coprime

variable {K}

theorem sup_span_eq_top {J : Ideal (𝓞 K)} {m n : ℕ} (hmn : m.Coprime n) (hn : (n : 𝓞 K) ∈ J) :
    J ⊔ span {(m : 𝓞 K)} = ⊤ := by
  have h : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hmn
  obtain ⟨a, b, hab⟩ := h
  rw [eq_top_iff_one]
  have : ((a : 𝓞 K) * (m : 𝓞 K)) + ((b : 𝓞 K) * (n : 𝓞 K)) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) hab
  rw [← this, add_comm]
  exact add_mem (mem_sup_left (J.mul_mem_left _ hn))
    (mem_sup_right (mem_span_singleton.mpr (dvd_mul_left _ _)))

theorem mul_sup_span_eq {I J : Ideal (𝓞 K)} {m n : ℕ} (hmn : m.Coprime n)
    (hI : absNorm I = m) (hJ : absNorm J = n) : I * J ⊔ span {(m : 𝓞 K)} = I := by
  have hmI : span {(m : 𝓞 K)} ≤ I := by
    rw [span_le, Set.singleton_subset_iff, ← hI]; exact absNorm_mem I
  refine le_antisymm (sup_le mul_le_left hmI) ?_
  have hnJ : (n : 𝓞 K) ∈ J := by rw [← hJ]; exact absNorm_mem J
  calc I = I * (J ⊔ span {(m : 𝓞 K)}) := by rw [sup_span_eq_top hmn hnJ, mul_top]
    _ = I * J ⊔ I * span {(m : 𝓞 K)} := mul_sup _ _ _
    _ ≤ I * J ⊔ span {(m : 𝓞 K)} := sup_le_sup_left mul_le_right _

theorem sup_mul_sup_eq {L : Ideal (𝓞 K)} {m n : ℕ} (hmn : m.Coprime n) (hL : absNorm L = m * n) :
    (L ⊔ span {(m : 𝓞 K)}) * (L ⊔ span {(n : 𝓞 K)}) = L := by
  have hmnL : ((m * n : ℕ) : 𝓞 K) ∈ L := by rw [← hL]; exact absNorm_mem L
  refine le_antisymm ?_ ?_
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le mul_le_right mul_le_left) (sup_le mul_le_right ?_)
    rw [span_singleton_mul_span_singleton, span_le, Set.singleton_subset_iff]
    exact_mod_cast hmnL
  · have htop : span {(m : 𝓞 K)} ⊔ span {(n : 𝓞 K)} = ⊤ := by
      rw [sup_comm]; exact sup_span_eq_top hmn (mem_span_singleton_self _)
    calc L = L * (span {(m : 𝓞 K)} ⊔ span {(n : 𝓞 K)}) := by rw [htop, mul_top]
      _ = L * span {(m : 𝓞 K)} ⊔ L * span {(n : 𝓞 K)} := Ideal.mul_sup _ _ _
      _ ≤ (L ⊔ span {(m : 𝓞 K)}) * (L ⊔ span {(n : 𝓞 K)}) := by
        refine sup_le ?_ ?_
        · rw [mul_comm L]; exact mul_mono le_sup_right le_sup_left
        · exact mul_mono le_sup_left le_sup_right

theorem absNorm_sup_span {L : Ideal (𝓞 K)} {m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0)
    (hn : n ≠ 0) (hL : absNorm L = m * n) :
    absNorm (L ⊔ span {(m : 𝓞 K)}) = m ∧ absNorm (L ⊔ span {(n : 𝓞 K)}) = n := by
  have hprod := congrArg absNorm (sup_mul_sup_eq hmn hL)
  rw [map_mul, hL] at hprod
  set x := absNorm (L ⊔ span {(m : 𝓞 K)})
  set y := absNorm (L ⊔ span {(n : 𝓞 K)})
  have hx : x ∣ m ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]; exact absNorm_dvd_absNorm_of_le le_sup_right
  have hy : y ∣ n ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]; exact absNorm_dvd_absNorm_of_le le_sup_right
  have hxm : x ∣ m := by
    have hc : x.Coprime n := Nat.Coprime.coprime_dvd_left hx (Nat.Coprime.pow_left _ hmn)
    exact hc.dvd_of_dvd_mul_right ⟨y, hprod.symm⟩
  have hyn : y ∣ n := by
    have hc : y.Coprime m := Nat.Coprime.coprime_dvd_left hy (Nat.Coprime.pow_left _ hmn.symm)
    exact hc.dvd_of_dvd_mul_left ⟨x, by rw [← hprod, mul_comm]⟩
  obtain ⟨a, ha⟩ := hxm
  obtain ⟨b, hb⟩ := hyn
  have hab : a * b = 1 := by
    have : x * y * (a * b) = x * y * 1 := by
      rw [mul_one]
      calc x * y * (a * b) = (x * a) * (y * b) := by ring
        _ = x * y := by rw [← ha, ← hb, hprod]
    have hxy : x * y ≠ 0 := by rw [hprod]; exact mul_ne_zero hm hn
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hxy) this
  rw [mul_eq_one] at hab
  exact ⟨by rw [ha, hab.1, mul_one], by rw [hb, hab.2, mul_one]⟩

theorem card_absNorm_mul {m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    Nat.card {L : Ideal (𝓞 K) // absNorm L = m * n} =
      Nat.card {I : Ideal (𝓞 K) // absNorm I = m} * Nat.card {J : Ideal (𝓞 K) // absNorm J = n} := by
  rw [← Nat.card_prod]
  symm
  refine Nat.card_eq_of_bijective
    (fun IJ => ⟨IJ.1.1 * IJ.2.1, by rw [map_mul, IJ.1.2, IJ.2.2]⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ ⟨⟨I', hI'⟩, ⟨J', hJ'⟩⟩ h
    simp only [Subtype.mk.injEq] at h
    have h1 : I = I' := by
      rw [← mul_sup_span_eq hmn hI hJ, ← mul_sup_span_eq hmn hI' hJ', h]
    have h2 : J = J' := by
      rw [← mul_sup_span_eq hmn.symm hJ hI, ← mul_sup_span_eq hmn.symm hJ' hI', mul_comm J,
        mul_comm J', h]
    subst h1; subst h2; rfl
  · rintro ⟨L, hL⟩
    obtain ⟨h1, h2⟩ := absNorm_sup_span (K := K) hmn hm hn hL
    exact ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, Subtype.ext (sup_mul_sup_eq hmn hL)⟩

end coprime

theorem card_absNorm_one : Nat.card {I : Ideal (𝓞 K) // absNorm I = 1} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⊤, absNorm_top⟩, fun I => Subtype.ext ?_⟩
  exact absNorm_eq_one_iff.mp I.2

theorem idealCount_isMultiplicative : (idealCount K).IsMultiplicative := by
  refine ⟨by rw [idealCount_apply K one_ne_zero, card_absNorm_one, Nat.cast_one],
    fun {m n} hmn => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [idealCount_apply K (mul_ne_zero hm hn), idealCount_apply K hm, idealCount_apply K hn,
    card_absNorm_mul hmn hm hn, Nat.cast_mul]

section localIdeal

variable {K}

/-- Ideals of norm `q^k` all of whose prime divisors lie in `S`. -/
def suppSet (q : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) : Set (Ideal (𝓞 K)) :=
  {I | absNorm I = q ^ k ∧ ∀ Q : Ideal (𝓞 K), Q.IsPrime → I ≤ Q → Q ∈ S}

theorem suppSet_finite (q : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) : (suppSet q S k).Finite :=
  (finite_setOfPred_absNorm_eq (q ^ k)).subset fun _ h => h.1

theorem suppSet_empty {q : ℕ} (hq : 1 < q) (k : ℕ) :
    (suppSet q (∅ : Finset (Ideal (𝓞 K))) k).ncard = if k = 0 then 1 else 0 := by
  have h : suppSet q (∅ : Finset (Ideal (𝓞 K))) k = if k = 0 then {⊤} else ∅ := by
    ext I
    simp only [suppSet, Finset.notMem_empty, imp_false, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hI, hQ⟩
      have hI' : I = ⊤ := by
        by_contra hne
        obtain ⟨M, hM, hIM⟩ := exists_le_maximal I hne
        exact hQ M hM.isPrime hIM
      subst hI'
      rw [absNorm_top] at hI
      have hk : k = 0 := by
        by_contra hk
        exact (Nat.one_lt_pow hk hq).ne' hI.symm
      simp [hk]
    · split_ifs with hk
      · rintro rfl
        exact ⟨by simp [hk], fun Q hQ hle => hQ.ne_top (top_le_iff.mp hle)⟩
      · simp
  rw [h]
  split_ifs <;> simp

theorem suppSet_insert {q : ℕ} (hq : 1 < q) {S : Finset (Ideal (𝓞 K))} {P : Ideal (𝓞 K)}
    (hP : P.IsMaximal) (hPS : P ∉ S) {e : ℕ} (he : absNorm P = q ^ e) (k : ℕ) :
    (suppSet q (insert P S) k).ncard =
      (suppSet q S k).ncard + if e ≤ k then (suppSet q (insert P S) (k - e)).ncard else 0 := by
  classical
  have hP0 : P ≠ ⊥ := by
    intro h; rw [h, absNorm_bot] at he; exact (pow_pos (by omega) e).ne' he.symm
  -- every element of the image lies under `P`
  have hdisj : Disjoint (suppSet q S k)
      ((P * ·) '' {J | absNorm J * q ^ e = q ^ k ∧
        ∀ Q : Ideal (𝓞 K), Q.IsPrime → J ≤ Q → Q ∈ insert P S}) := by
    rw [Set.disjoint_left]
    rintro I ⟨_, hIS⟩ ⟨J, _, rfl⟩
    exact hPS (hIS P hP.isPrime mul_le_left)
  have hset : suppSet q (insert P S) k = suppSet q S k ∪
      (P * ·) '' {J | absNorm J * q ^ e = q ^ k ∧
        ∀ Q : Ideal (𝓞 K), Q.IsPrime → J ≤ Q → Q ∈ insert P S} := by
    ext I
    constructor
    · rintro ⟨hI, hIS⟩
      by_cases hIP : I ≤ P
      · right
        obtain ⟨J, rfl⟩ := Ideal.dvd_iff_le.mpr hIP
        refine ⟨J, ⟨?_, fun Q hQ hJQ => hIS Q hQ (le_trans mul_le_right hJQ)⟩, rfl⟩
        rw [← hI, map_mul, he, mul_comm]
      · left
        refine ⟨hI, fun Q hQ hIQ => ?_⟩
        rcases Finset.mem_insert.mp (hIS Q hQ hIQ) with h | h
        · exact absurd (h ▸ hIQ) hIP
        · exact h
    · rintro (⟨hI, hIS⟩ | ⟨J, ⟨hJ, hJS⟩, rfl⟩)
      · exact ⟨hI, fun Q hQ hIQ => Finset.mem_insert_of_mem (hIS Q hQ hIQ)⟩
      · refine ⟨by rw [map_mul, he, mul_comm, hJ], fun Q hQ hPJQ => ?_⟩
        rcases hQ.mul_le.mp hPJQ with h | h
        · rw [hP.eq_of_le hQ.ne_top h]; exact Finset.mem_insert_self _ _
        · exact hJS Q hQ h
  have hnorm : ∀ J : Ideal (𝓞 K), absNorm J * q ^ e = q ^ k → e ≤ k ∧ absNorm J = q ^ (k - e) := by
    intro J hJ
    have hek : e ≤ k := (Nat.pow_dvd_pow_iff_le_right hq).mp ⟨absNorm J, by rw [← hJ, mul_comm]⟩
    refine ⟨hek, Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < q) e) ?_⟩
    rw [hJ, ← pow_add, Nat.sub_add_cancel hek]
  have hU : {J : Ideal (𝓞 K) | absNorm J * q ^ e = q ^ k ∧
      ∀ Q : Ideal (𝓞 K), Q.IsPrime → J ≤ Q → Q ∈ insert P S} =
      if e ≤ k then suppSet q (insert P S) (k - e) else ∅ := by
    ext J
    split_ifs with hek
    · constructor
      · rintro ⟨hJ, hJS⟩; exact ⟨(hnorm J hJ).2, hJS⟩
      · rintro ⟨hJ, hJS⟩
        refine ⟨?_, hJS⟩
        rw [hJ, ← pow_add, Nat.sub_add_cancel hek]
    · simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hJ, -⟩
      exact hek (hnorm J hJ).1
  have hinj : Function.Injective (P * · : Ideal (𝓞 K) → Ideal (𝓞 K)) :=
    fun _ _ h => mul_left_cancel₀ hP0 h
  rw [hset, Set.ncard_union_eq hdisj (suppSet_finite q S k)
    ((suppSet_finite q (insert P S) (k - e)).subset ?_ |>.image _ |>.subset le_rfl),
    Set.ncard_image_of_injective _ hinj]
  · rw [hU]; split_ifs <;> simp
  · rw [hU]; split_ifs
    · exact le_rfl
    · exact Set.empty_subset _

theorem suppSeries_mul_prod {q : ℕ} (hq : 1 < q) (S : Finset (Ideal (𝓞 K)))
    (e : Ideal (𝓞 K) → ℕ) (hS : ∀ P ∈ S, P.IsMaximal ∧ absNorm P = q ^ e P) :
    PowerSeries.mk (fun k => ((suppSet q S k).ncard : ℂ)) * ∏ P ∈ S, (1 - X ^ e P) = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, mul_one]
    ext k
    simp [suppSet_empty hq, coeff_one]
  | insert P S hPS ih =>
    obtain ⟨hPm, hPe⟩ := hS P (Finset.mem_insert_self P S)
    have ih' := ih fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    have hstep : PowerSeries.mk (fun k => ((suppSet q (insert P S) k).ncard : ℂ)) * (1 - X ^ e P) =
        PowerSeries.mk (fun k => ((suppSet q S k).ncard : ℂ)) := by
      ext k
      rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk, coeff_mk,
        suppSet_insert hq hPm hPS hPe k]
      split_ifs <;> push_cast <;> ring
    rw [Finset.prod_insert hPS, ← mul_assoc, hstep, ih']

theorem span_isMaximal {q : ℕ} (hq : q.Prime) : (span {(q : ℤ)}).IsMaximal :=
  (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hq) |>.isMaximal (by simpa using hq.ne_zero)

theorem span_ne_bot {q : ℕ} (hq : q.Prime) : span {(q : ℤ)} ≠ ⊥ := by
  simpa using hq.ne_zero

theorem mem_primesOverFinset_of_le {q : ℕ} (hq : q.Prime) {I Q : Ideal (𝓞 K)} {k : ℕ}
    (hI : absNorm I = q ^ k) (hQ : Q.IsPrime) (hIQ : I ≤ Q) :
    Q ∈ IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K) := by
  have := span_isMaximal hq
  rw [IsDedekindDomain.mem_primesOverFinset_iff (span_ne_bot hq)]
  refine ⟨hQ, ⟨?_⟩⟩
  have hqQ : (q : 𝓞 K) ∈ Q := by
    have h := hIQ (absNorm_mem I)
    rw [hI, Nat.cast_pow] at h
    exact hQ.mem_of_pow_mem k h
  have hle : span {(q : ℤ)} ≤ Q.under ℤ := by
    rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    simpa using hqQ
  exact (span_isMaximal hq).eq_of_le (Ideal.IsPrime.under ℤ Q).ne_top hle

end localIdeal

/-- The local series of `idealCount K` at a prime `q` inverts `∏_{P | q} (1 - X^{f(P|q)})`. -/
theorem localSeries_idealCount_mul_prod {q : ℕ} (hq : q.Prime) :
    localSeries q (idealCount K) *
      ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K),
        (1 - X ^ P.inertiaDeg ℤ) = 1 := by
  have := span_isMaximal hq
  have hS : ∀ P ∈ IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K),
      P.IsMaximal ∧ absNorm P = q ^ P.inertiaDeg ℤ := by
    intro P hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff (span_ne_bot hq)] at hP
    have := hP.1
    have := hP.2
    exact ⟨hP.1.isMaximal (ne_bot_of_mem_primesOver (span_ne_bot hq) hP),
      (pow_inertiaDeg q P).symm⟩
  have hloc : localSeries q (idealCount K) = PowerSeries.mk (fun k => ((suppSet q
      (IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K)) k).ncard : ℂ)) := by
    ext k
    rw [localSeries, coeff_mk, coeff_mk, idealCount_apply K (pow_ne_zero k hq.ne_zero)]
    have hset : suppSet q (IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K)) k =
        {I : Ideal (𝓞 K) | absNorm I = q ^ k} := by
      ext I
      exact ⟨fun h => h.1, fun h => ⟨h, fun Q hQ hIQ => mem_primesOverFinset_of_le hq h hQ hIQ⟩⟩
    rw [hset, ← Nat.card_coe_set_eq]
    rfl
  rw [hloc]
  exact suppSeries_mul_prod hq.one_lt _ _ hS

/-! ## The cyclotomic field `ℚ(ζ_p)` -/

variable (p : ℕ) [hp : Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

theorem prod_primesOver_of_ne {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) :
    ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K), (1 - X ^ P.inertiaDeg ℤ : ℂ⟦X⟧) =
      (1 - X ^ orderOf (q : ZMod p)) ^ ((p - 1) / orderOf (q : ZMod p)) := by
  have : Fact q.Prime := ⟨hq⟩
  have := span_isMaximal hq
  have hnd : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp h)
  have hf : ∀ P ∈ IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K),
      P.inertiaDeg ℤ = orderOf (q : ZMod p) := by
    intro P hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff (span_ne_bot hq)] at hP
    have := hP.1
    have := hP.2
    exact IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd q K P hnd
  rw [prod_congr rfl (fun P hP => by rw [hf P hP]), prod_const]
  congr 1
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have h_main := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (span {(q : ℤ)}) (𝓞 K)
    Gal(K/ℚ)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd q K hnd,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd q K hnd, one_mul,
    IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, IsCyclotomicExtension.Rat.finrank p K,
    Nat.totient_prime hp.out, ← IsDedekindDomain.coe_primesOverFinset (span_ne_bot hq),
    Set.ncard_coe_finset] at h_main
  have hpos : 0 < orderOf (q : ZMod p) := by
    have hcop : q.Coprime p := (Nat.coprime_primes hq hp.out).mpr hqp
    rw [← ZMod.coe_unitOfCoprime q hcop, orderOf_units]
    exact orderOf_pos _
  exact (Nat.div_eq_of_eq_mul_left hpos h_main.symm).symm

theorem prod_primesOver_self :
    ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K), (1 - X ^ P.inertiaDeg ℤ : ℂ⟦X⟧) =
      1 - X := by
  have := span_isMaximal hp.out
  have hf : ∀ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
      P.inertiaDeg ℤ = 1 := by
    intro P hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff (span_ne_bot hp.out)] at hP
    have := hP.1
    have := hP.2
    exact IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime p K P
  rw [prod_congr rfl (fun P hP => by rw [hf P hP]), prod_const, pow_one]
  have h := IsCyclotomicExtension.Rat.ncard_primesOver_of_prime p K
  rw [← IsDedekindDomain.coe_primesOverFinset (span_ne_bot hp.out), Set.ncard_coe_finset] at h
  rw [h, pow_one]

/-- The local identity at every prime `q`, in arithmetic-function form:
`idealCount K = ζ * ∏_{χ ≠ 1} χ`. -/
theorem idealCount_eq_zeta_mul_prod :
    idealCount K = (ζ : ArithmeticFunction ℂ) *
      ∏ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ p)), charFun χ := by
  classical
  have hR : ((ζ : ArithmeticFunction ℂ) *
      ∏ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ p)), charFun χ).IsMultiplicative :=
    isMultiplicative_zeta.natCast.mul
      (isMultiplicative_finsetProd _ _ fun χ _ => charFun_isMultiplicative χ)
  refine eq_of_localSeries_eq (idealCount_isMultiplicative K) hR fun q hq => ?_
  have cancel : ∀ {a b w : ℂ⟦X⟧}, a * w = 1 → b * w = 1 → a = b := by
    intro a b w ha hb
    calc a = a * (b * w) := by rw [hb, mul_one]
      _ = b * (a * w) := by ring
      _ = b := by rw [ha, mul_one]
  have hI := localSeries_idealCount_mul_prod K hq
  rw [localSeries_mul hq, localSeries_prod hq]
  by_cases hqp : q = p
  · subst hqp
    rw [prod_primesOver_self K q] at hI
    refine cancel hI ?_
    have hχ : ∀ χ : DirichletCharacter ℂ q, localSeries q (charFun χ) = 1 := by
      intro χ
      have h := localSeries_charFun_mul hq χ
      rwa [ZMod.natCast_self, MulChar.map_zero, _root_.map_zero, zero_mul, sub_zero, mul_one] at h
    rw [prod_congr rfl (fun χ _ => hχ χ), prod_const_one, mul_one]
    exact localSeries_zeta_mul hq
  · have hcop : q.Coprime p := (Nat.coprime_primes hq hp.out).mpr hqp
    set u := ZMod.unitOfCoprime q hcop
    have hu : (u : ZMod p) = q := ZMod.coe_unitOfCoprime q hcop
    rw [prod_primesOver_of_ne K p hq hqp, ← hu, orderOf_units, ← prod_one_sub_char_mul_X p u] at hI
    refine cancel hI ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ p)),
      MulChar.one_apply_coe, map_one, one_mul]
    rw [show ∀ A B C' : ℂ⟦X⟧, A * B * ((1 - X) * C') = (A * (1 - X)) * (B * C') from
      fun A B C' => by ring, ← prod_mul_distrib, localSeries_zeta_mul hq, one_mul]
    refine prod_eq_one fun χ _ => ?_
    rw [hu]
    exact localSeries_charFun_mul hq χ

/-- **K4.** For `K = ℚ(ζ_p)` and `Re s > 1`, `ζ_K(s) = ζ(s) · ∏_{χ ≠ 1} L(s, χ)`. -/
theorem dedekindZeta_eq_riemannZeta_mul_prod_LFunction {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s *
      ∏ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ p)), χ.LFunction s := by
  have hP := LSeries_prod_charFun hs (Finset.univ.erase (1 : DirichletCharacter ℂ p))
  have hzeta : (⇑(ζ : ArithmeticFunction ℂ)) = fun n => ((ζ n : ℕ) : ℂ) :=
    funext fun _ => natCoe_apply
  have hz : LSeriesSummable (⇑(ζ : ArithmeticFunction ℂ)) s := by
    rw [hzeta]; exact LSeriesSummable_zeta_iff.mpr hs
  calc dedekindZeta K s = LSeries (⇑(idealCount K)) s := (LSeries_idealCount K s).symm
    _ = LSeries (⇑((ζ : ArithmeticFunction ℂ) *
          ∏ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ p)), charFun χ)) s := by
        rw [idealCount_eq_zeta_mul_prod K p]
    _ = LSeries (⇑(ζ : ArithmeticFunction ℂ)) s * LSeries (⇑(∏ χ ∈ (Finset.univ.erase
          (1 : DirichletCharacter ℂ p)), charFun χ)) s := LSeries_mul' hz hP.1
    _ = _ := by rw [hP.2, hzeta, LSeries_zeta_eq_riemannZeta hs]

/-- **K4**, all characters: `ζ_K(s) = (1 - p^{-s})⁻¹ · ∏_χ L(s, χ)` for `Re s > 1`. -/
theorem dedekindZeta_eq_prod_LFunction {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = (1 - (p : ℂ) ^ (-s))⁻¹ *
      ∏ χ : DirichletCharacter ℂ p, χ.LFunction s := by
  classical
  rw [dedekindZeta_eq_riemannZeta_mul_prod_LFunction K p hs,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ p)),
    ← mul_assoc]
  congr 1
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hne : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
    intro h
    have h1 : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [Complex.norm_natCast_cpow_of_pos hp.out.pos, Complex.neg_re] at h1
    have : (p : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.out.one_lt) (by linarith)
    linarith
  have hL := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := p) hs1
  rw [Nat.Prime.primeFactors hp.out, Finset.prod_singleton] at hL
  rw [show DirichletCharacter.LFunction (1 : DirichletCharacter ℂ p) s = _ from hL, ← mul_assoc,
    inv_mul_cancel₀ hne, one_mul]

end CyclotomicZetaFC
