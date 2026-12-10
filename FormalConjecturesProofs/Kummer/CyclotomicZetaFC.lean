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
open ArithmeticFunction PowerSeries Ideal NumberField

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
  sorry

theorem localSeries_prod {q : ℕ} (hq : q.Prime) {ι : Type*} (s : Finset ι)
    (f : ι → ArithmeticFunction ℂ) :
    localSeries q (∏ i ∈ s, f i) = ∏ i ∈ s, localSeries q (f i) := by
  sorry

/-- Two multiplicative arithmetic functions with the same local series at every prime agree. -/
theorem eq_of_localSeries_eq {f g : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (h : ∀ q : ℕ, q.Prime → localSeries q f = localSeries q g) :
    f = g := by
  sorry

/-! ## Dirichlet characters as arithmetic functions -/

/-- A Dirichlet character as an arithmetic function. -/
def charFun {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  toArithmeticFunction fun n ↦ χ n

theorem charFun_isMultiplicative {N : ℕ} (χ : DirichletCharacter ℂ N) :
    (charFun χ).IsMultiplicative := by
  sorry

/-- The local series of a completely multiplicative function is geometric. -/
theorem localSeries_charFun_mul {N : ℕ} {q : ℕ} (hq : q.Prime) (χ : DirichletCharacter ℂ N) :
    localSeries q (charFun χ) * (1 - C (χ q) * X) = 1 := by
  sorry

/-! ## Characters mod `p` evaluated at a unit -/

/-- `∏_χ (1 - χ(u) X) = (1 - X^f)^{(p-1)/f}` where `f` is the order of `u` mod `p`. -/
theorem prod_one_sub_char_mul_X (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    ∏ χ : DirichletCharacter ℂ p, (1 - C (χ u) * X : ℂ⟦X⟧) =
      (1 - X ^ orderOf u) ^ ((p - 1) / orderOf u) := by
  sorry

/-! ## The ideal-count arithmetic function of a number field -/

variable (K : Type*) [Field K] [NumberField K]

/-- `n ↦ #{I : N I = n}`, the coefficients of the Dedekind zeta function. -/
def idealCount : ArithmeticFunction ℂ :=
  toArithmeticFunction fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)

theorem LSeries_idealCount (s : ℂ) : LSeries (⇑(idealCount K)) s = dedekindZeta K s := by
  sorry

theorem idealCount_isMultiplicative : (idealCount K).IsMultiplicative := by
  sorry

/-- The local series of `idealCount K` at a prime `q` inverts `∏_{P | q} (1 - X^{f(P|q)})`. -/
theorem localSeries_idealCount_mul_prod {q : ℕ} (hq : q.Prime) :
    localSeries q (idealCount K) *
      ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K),
        (1 - X ^ P.inertiaDeg ℤ) = 1 := by
  sorry

/-! ## The cyclotomic field `ℚ(ζ_p)` -/

variable (p : ℕ) [hp : Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

/-- The local identity at every prime `q`, in arithmetic-function form:
`idealCount K = ζ * ∏_{χ ≠ 1} χ`. -/
theorem idealCount_eq_zeta_mul_prod :
    idealCount K = (ζ : ArithmeticFunction ℂ) *
      ∏ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ p)), charFun χ := by
  sorry

/-- **K4.** For `K = ℚ(ζ_p)` and `Re s > 1`, `ζ_K(s) = ζ(s) · ∏_{χ ≠ 1} L(s, χ)`. -/
theorem dedekindZeta_eq_riemannZeta_mul_prod_LFunction {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s *
      ∏ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ p)), χ.LFunction s := by
  sorry

/-- **K4**, all characters: `ζ_K(s) = (1 - p^{-s})⁻¹ · ∏_χ L(s, χ)` for `Re s > 1`. -/
theorem dedekindZeta_eq_prod_LFunction {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = (1 - (p : ℂ) ^ (-s))⁻¹ *
      ∏ χ : DirichletCharacter ℂ p, χ.LFunction s := by
  sorry

end CyclotomicZetaFC
