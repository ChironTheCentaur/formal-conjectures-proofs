module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Pfister's lower bound `n + 2 ≤ p(ℝ(X₁, …, Xₙ))`, reduced to Cassels–Ellison–Pfister

Formal Conjectures target: `PfisterPythagorasNumber.pfister_problem.variants.lower_bound`
(`FormalConjectures/Paper/PfisterPythagorasNumber.lean` @ `5df6107b116f`).

The upstream definitions `IsSumSqOfLength`, `pythagorasBounds` and `MvRatFunc` are copied
verbatim below (from `FormalConjecturesForMathlib`, Apache-2.0).

## What is proved

`pfister_problem.variants.lower_bound_of_cep` proves the upstream statement under exactly one
hypothesis, `CasselsEllisonPfister`: the Motzkin polynomial
`M = 1 + X₀⁴X₁² + X₀²X₁⁴ - 3X₀²X₁²` is not a sum of three squares in `ℝ(X₀, X₁)`.
This is the main theorem of [CEP1971]. Everything else is proved here, unconditionally:

* `motzkin_sos`: `(X₀² + X₁²)² · M` is a sum of four squares of polynomials, so `M` is a sum
  of squares in `ℝ(X₀, X₁)`;
* `cassels_lemma` (Cassels' lemma) and `X_sq_add` (if `X² + d` is a sum of `k + 1` squares in
  `K[X]`, then `d` is a sum of `k` squares in `K`);
* `peel`: if `X₀² + F(X₁, …)` is a sum of `k + 1` squares in `ℝ(X₀, …, Xₘ)`, then `F` is a sum
  of `k` squares in `ℝ(X₁, …, Xₘ)`;
* `motzkinTower k = X₀² + … + X_{k-1}² + M(X_k, X_{k+1})` is a sum of squares, and, under
  `CasselsEllisonPfister`, not a sum of `k + 3` squares in `ℝ(X₀, …, X_{k+1})`
  ([Pfister1995, p. 97]).

The Cassels-lemma block (`aniso_poly`, `reflect`, `cassels_lemma`, `householder`, `X_sq_add`,
`clear_denom`, `aniso_mvPoly`, `aniso_ratFunc`) is adapted from the Apache-2.0 file
`anatoliiohorodnyk/lean-fc-proofs@a25a41b3` `Proofs/T_PfisterPythagorasNumber_pfister_problem_variants_cassels.lean`,
where it proves the upstream `cassels` variant. `peel` generalises its `pf_cassels_step` from
`1 + ∑ Xᵢ²` to `X₀² + F`.

## References

* [CEP1971] J. W. S. Cassels, W. J. Ellison, A. Pfister, *On sums of squares and on elliptic
  curves over function fields*, J. Number Theory 3 (1971), 125–149.
* [Pfister1995] A. Pfister, *Quadratic forms with applications to algebraic geometry and
  topology*, LMS Lecture Note Ser. 217, Cambridge University Press, 1995.
-/

@[expose] public section

set_option autoImplicit false

/-! ### Upstream definitions (verbatim) -/

/-- The field of multivariate rational functions in variables indexed by `σ` over a commutative
ring `K`, defined as the fraction field of the multivariate polynomial ring `MvPolynomial σ K`. -/
abbrev MvRatFunc (σ K : Type*) [CommRing K] := FractionRing (MvPolynomial σ K)

section PythagorasDefs

variable {R : Type*}

section AddCommMonoid

variable [AddCommMonoid R] [Mul R]

/-- `IsSumSqOfLength n a` means that `a` is a sum of `n` squares. -/
def IsSumSqOfLength (n : ℕ) (a : R) : Prop :=
  ∃ f : Fin n → R, a = ∑ i, f i * f i

variable (R) in
/-- The set of `p` such that every sum of squares in `R` is a sum of `p` squares. Its least
element, when it exists, is the Pythagoras number of `R`. -/
def pythagorasBounds : Set ℕ :=
  {p | ∀ a : R, IsSumSq a → IsSumSqOfLength p a}

theorem IsSumSqOfLength.isSumSq {n : ℕ} {a : R} (h : IsSumSqOfLength n a) : IsSumSq a := by
  obtain ⟨f, rfl⟩ := h
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    exact IsSumSq.sq_add (f 0) (ih fun i ↦ f i.succ)

end AddCommMonoid

section NonUnitalNonAssocSemiring

variable [NonUnitalNonAssocSemiring R]

/-- Padding with zeros: a sum of `p` squares is a sum of `q` squares for every `q ≥ p`. -/
theorem IsSumSqOfLength.of_le {p q : ℕ} (hpq : p ≤ q) {a : R} (h : IsSumSqOfLength p a) :
    IsSumSqOfLength q a := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
  exact ⟨Fin.append f 0, by simp [Fin.sum_univ_add]⟩

end NonUnitalNonAssocSemiring

end PythagorasDefs

namespace PfisterPythagorasNumber

namespace LowerFC

open Polynomial

/-! ### Cassels' lemma (adapted, see module doc) -/

/-- Anisotropy of the sum of `n` squares lifts from `K` to `K[X]`. -/
lemma aniso_poly {K : Type*} [Field K] {n : ℕ}
    (hK : ∀ c : Fin n → K, ∑ j, c j ^ 2 = 0 → c = 0) (c : Fin n → K[X])
    (hc : ∑ j, c j ^ 2 = 0) : c = 0 := by
  classical
  by_contra hne
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hne
  set D := Finset.univ.sup (fun j => (c j).natDegree) with hD
  have hle : ∀ j, (c j).natDegree ≤ D := fun j => Finset.le_sup (f := fun j => (c j).natDegree)
    (Finset.mem_univ j)
  have hcoeff : ∀ j, (c j ^ 2).coeff (2 * D) = (c j).coeff D ^ 2 := by
    intro j
    rw [sq, sq, two_mul]
    exact coeff_mul_add_eq_of_natDegree_le (hle j) (hle j)
  have h0 : ∑ j, (c j).coeff D ^ 2 = 0 := by
    have := congrArg (fun p => p.coeff (2 * D)) hc
    simp only [finsetSum_coeff, coeff_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl (fun j _ => (hcoeff j).symm)
  have hz := hK (fun j => (c j).coeff D) h0
  obtain ⟨j1, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j0, Finset.mem_univ _⟩
    (fun j => (c j).natDegree)
  have hlead : (c j1).coeff D = 0 := congrFun hz j1
  rw [hD, hj1, coeff_natDegree, leadingCoeff_eq_zero] at hlead
  have hD0 : D = 0 := by rw [hD, hj1, hlead, natDegree_zero]
  have : c j0 = 0 := by
    have h1 : (c j0).natDegree = 0 := Nat.le_zero.mp (hD0 ▸ hle j0)
    have h2 : (c j0).coeff 0 = 0 := by rw [← hD0]; exact congrFun hz j0
    rw [eq_C_of_natDegree_eq_zero h1, h2, C_0]
  exact hj0 this

/-- The reflection step of Cassels' lemma: algebraic identities. -/
lemma reflect {R : Type*} [CommRing R] {n : ℕ} (f q P T : R) (a b : Fin n → R)
    (h : q ^ 2 * f = ∑ j, a j ^ 2) (hP : P = f - ∑ j, b j ^ 2)
    (hT : T = 2 * (f * q - ∑ j, a j * b j)) :
    (P * q - T) ^ 2 * f = ∑ j, (P * a j - T * b j) ^ 2 ∧
      q * (P * q - T) = -∑ j, (a j - q * b j) ^ 2 := by
  have e1 : ∑ j, (P * a j - T * b j) ^ 2 =
      P ^ 2 * ∑ j, a j ^ 2 - 2 * P * T * ∑ j, a j * b j + T ^ 2 * ∑ j, b j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have e2 : ∑ j, (a j - q * b j) ^ 2 =
      ∑ j, a j ^ 2 - 2 * q * ∑ j, a j * b j + q ^ 2 * ∑ j, b j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  constructor
  · rw [e1, ← h, hP, hT]; ring
  · rw [e2, ← h, hP, hT]; ring

/-- **Cassels' lemma**: if `q² f` is a sum of `n` squares in `K[X]` with `q ≠ 0`, and the sum
of `n` squares is anisotropic over `K`, then `f` is a sum of `n` squares in `K[X]`. -/
theorem cassels_lemma {K : Type*} [Field K] {n : ℕ}
    (hK : ∀ c : Fin n → K, ∑ j, c j ^ 2 = 0 → c = 0) (f : K[X]) :
    ∀ (d : ℕ) (q : K[X]) (a : Fin n → K[X]), q.natDegree = d → q ≠ 0 →
      q ^ 2 * f = ∑ j, a j ^ 2 → ∃ p : Fin n → K[X], f = ∑ j, p j ^ 2 := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro q a hd hq h
    obtain ⟨b, hb⟩ : ∃ b : Fin n → K[X], b = fun j => a j / q := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : Fin n → K[X], c = fun j => a j % q := ⟨_, rfl⟩
    have hac : ∀ j, a j - q * b j = c j := by
      intro j
      have := EuclideanDomain.div_add_mod (a j) q
      rw [hb, hc]; linear_combination -this
    obtain ⟨P, hPdef⟩ : ∃ P : K[X], P = f - ∑ j, b j ^ 2 := ⟨_, rfl⟩
    obtain ⟨T, hTdef⟩ : ∃ T : K[X], T = 2 * (f * q - ∑ j, a j * b j) := ⟨_, rfl⟩
    obtain ⟨h1, h2⟩ := reflect f q P T a b h hPdef hTdef
    by_cases hP : P = 0
    · exact ⟨b, sub_eq_zero.mp (hPdef ▸ hP)⟩
    by_cases hc0 : c = 0
    · exfalso
      apply hP
      have hab : ∀ j, a j = q * b j := fun j => by
        have := hac j; rw [hc0] at this; exact sub_eq_zero.mp this
      have hsq : ∑ j, a j ^ 2 = q ^ 2 * ∑ j, b j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by rw [hab j]; ring)
      have : q ^ 2 * P = 0 := by
        rw [hPdef, mul_sub, h, hsq, sub_self]
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hq)
    obtain ⟨q', hq'def⟩ : ∃ q' : K[X], q' = P * q - T := ⟨_, rfl⟩
    rw [← hq'def] at h1 h2
    have hsum : ∑ j, c j ^ 2 ≠ 0 := fun h0 => hc0 (aniso_poly hK c h0)
    have hqq' : q * q' = -∑ j, c j ^ 2 := by
      rw [h2]
      exact congrArg Neg.neg (Finset.sum_congr rfl (fun j _ => by rw [hac j]))
    have hq' : q' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hqq'
      exact hsum (neg_eq_zero.mp hqq'.symm)
    have hcj : ∀ j, c j = a j % q := fun j => congrFun hc j
    have hdpos : 0 < q.natDegree := by
      by_contra hd0
      push Not at hd0
      have hunit : IsUnit q := by
        rw [Polynomial.isUnit_iff]
        exact ⟨q.coeff 0, isUnit_iff_ne_zero.mpr (by
          intro h0; apply hq
          rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd0), h0, C_0]),
          (eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd0)).symm⟩
      apply hc0; funext j
      rw [hcj j]
      exact (EuclideanDomain.mod_eq_zero.mpr (hunit.dvd))
    have hcdeg : ∀ j, (c j).natDegree < q.natDegree ∨ c j = 0 := by
      intro j
      by_cases hcj0 : c j = 0
      · exact Or.inr hcj0
      · left
        refine natDegree_lt_natDegree hcj0 ?_
        rw [hcj j]; exact EuclideanDomain.mod_lt (a j) hq
    have hsumdeg : (∑ j, c j ^ 2).natDegree < 2 * q.natDegree := by
      have hle : (∑ j, c j ^ 2).natDegree ≤ 2 * (q.natDegree - 1) := by
        apply natDegree_sum_le_of_forall_le
        intro j _
        rcases hcdeg j with hj | hj
        · calc (c j ^ 2).natDegree ≤ 2 * (c j).natDegree := natDegree_pow_le
            _ ≤ 2 * (q.natDegree - 1) := by omega
        · rw [hj]; simp
      omega
    have hdeg' : q'.natDegree < d := by
      have := congrArg natDegree hqq'
      rw [natDegree_mul hq hq', natDegree_neg] at this
      omega
    exact ih q'.natDegree hdeg' q' (fun j => P * a j - T * b j) rfl hq' h1

/-- Householder step: from a unit vector `α` and `β ⟂ α`, a vector of one coordinate less with
the same norm as `β`. -/
lemma householder {K : Type*} [Field K] {n : ℕ}
    (hK : ∀ c : Fin (n + 1) → K, ∑ j, c j ^ 2 = 0 → c = 0) (α β : Fin (n + 1) → K) (d : K)
    (h1 : ∑ j, α j ^ 2 = 1) (h2 : ∑ j, α j * β j = 0) (h3 : ∑ j, β j ^ 2 = d) :
    ∃ g : Fin n → K, d = ∑ i, g i ^ 2 := by
  rw [Fin.sum_univ_succ] at h1 h2 h3
  by_cases hα : α 0 = 1
  · have hz : ∑ i : Fin n, α i.succ ^ 2 = 0 := by rw [hα] at h1; linear_combination h1
    have hz' := hK (Fin.cons 0 (fun i => α i.succ)) (by
      rw [Fin.sum_univ_succ]; simpa using hz)
    have hα0 : ∀ i : Fin n, α i.succ = 0 := fun i => by
      have := congrFun hz' i.succ; simpa using this
    have hβ0 : β 0 = 0 := by
      simp only [hα0, zero_mul, Finset.sum_const_zero, add_zero, hα, one_mul] at h2
      exact h2
    refine ⟨fun i => β i.succ, ?_⟩
    rw [← h3, hβ0]; ring
  · have hne : 1 - α 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
    refine ⟨fun i => β i.succ + β 0 / (1 - α 0) * α i.succ, ?_⟩
    have e : ∑ i : Fin n, (β i.succ + β 0 / (1 - α 0) * α i.succ) ^ 2 =
        ∑ i : Fin n, β i.succ ^ 2 + 2 * (β 0 / (1 - α 0)) * ∑ i : Fin n, α i.succ * β i.succ +
          (β 0 / (1 - α 0)) ^ 2 * ∑ i : Fin n, α i.succ ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have s1 : ∑ i : Fin n, α i.succ ^ 2 = 1 - α 0 ^ 2 := by linear_combination h1
    have s2 : ∑ i : Fin n, α i.succ * β i.succ = -(α 0 * β 0) := by linear_combination h2
    have s3 : ∑ i : Fin n, β i.succ ^ 2 = d - β 0 ^ 2 := by linear_combination h3
    rw [e, s1, s2, s3]
    field_simp
    ring

/-- If `X² + d` is a sum of `n + 1` squares in `K[X]`, then `d` is a sum of `n` squares in `K`
(assuming the sum of `n + 1` squares is anisotropic and `2 ≠ 0`). -/
theorem X_sq_add {K : Type*} [Field K] {n : ℕ} (h2 : (2 : K) ≠ 0)
    (hK : ∀ c : Fin (n + 1) → K, ∑ j, c j ^ 2 = 0 → c = 0) (d : K) (p : Fin (n + 1) → K[X])
    (hp : X ^ 2 + C d = ∑ j, p j ^ 2) : ∃ g : Fin n → K, d = ∑ i, g i ^ 2 := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = Finset.univ.sup (fun j => (p j).natDegree) := ⟨_, rfl⟩
  have hle : ∀ j, (p j).natDegree ≤ D := fun j => hD ▸
    Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ j)
  have hD1 : D ≤ 1 := by
    by_contra hD2
    push Not at hD2
    have hcoeff : ∀ j, (p j ^ 2).coeff (2 * D) = (p j).coeff D ^ 2 := by
      intro j
      rw [sq, sq, two_mul]
      exact coeff_mul_add_eq_of_natDegree_le (hle j) (hle j)
    have h0 : ∑ j, (p j).coeff D ^ 2 = 0 := by
      have := congrArg (fun p => p.coeff (2 * D)) hp
      simp only [finsetSum_coeff, coeff_add, coeff_X_pow, coeff_C] at this
      simp only [show 2 * D ≠ 2 by omega, show 2 * D ≠ 0 by omega, ite_false, add_zero] at this
      rw [this]
      exact Finset.sum_congr rfl (fun j _ => (hcoeff j).symm)
    have hz := hK (fun j => (p j).coeff D) h0
    obtain ⟨j1, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨0, Finset.mem_univ _⟩
      (fun j => (p j).natDegree)
    have hlead : (p j1).coeff D = 0 := congrFun hz j1
    rw [hD, hj1, coeff_natDegree, leadingCoeff_eq_zero] at hlead
    have : D = 0 := by rw [hD, hj1, hlead, natDegree_zero]
    omega
  have hform : ∀ j, p j = C ((p j).coeff 1) * X + C ((p j).coeff 0) := fun j =>
    eq_X_add_C_of_natDegree_le_one ((hle j).trans hD1)
  obtain ⟨α, hα⟩ : ∃ α : Fin (n + 1) → K, α = fun j => (p j).coeff 1 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin (n + 1) → K, β = fun j => (p j).coeff 0 := ⟨_, rfl⟩
  have hexp : ∑ j, p j ^ 2 = C (∑ j, α j ^ 2) * X ^ 2 + C (2 * ∑ j, α j * β j) * X +
      C (∑ j, β j ^ 2) := by
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hform j, hα, hβ]
    simp only [map_pow, map_ofNat]
    ring
  rw [hexp] at hp
  have c2 := congrArg (fun q => q.coeff 2) hp
  have c1 := congrArg (fun q => q.coeff 1) hp
  have c0 := congrArg (fun q => q.coeff 0) hp
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at c2 c1 c0
  norm_num at c2 c1 c0
  exact householder hK α β d c2.symm (c1.resolve_left h2) c0.symm

/-- Clearing denominators in a representation as a sum of squares over a fraction field. -/
lemma clear_denom {A : Type*} [CommRing A] [IsDomain A] {m : ℕ} (u : A)
    (g : Fin m → FractionRing A) (h : algebraMap A (FractionRing A) u = ∑ j, g j ^ 2) :
    ∃ Q : A, Q ≠ 0 ∧ ∃ a : Fin m → A, Q ^ 2 * u = ∑ j, a j ^ 2 ∧
      ∀ j, algebraMap A (FractionRing A) (a j) = algebraMap A (FractionRing A) Q * g j := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) Finset.univ g
  have hb' : ∀ j, ∃ a : A, algebraMap A (FractionRing A) a =
      algebraMap A (FractionRing A) (b : A) * g j := fun j => by
    obtain ⟨a, ha⟩ := hb j (Finset.mem_univ j)
    exact ⟨a, by rw [ha, Algebra.smul_def]⟩
  choose a ha using hb'
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, a, ?_, ha⟩
  apply IsFractionRing.injective A (FractionRing A)
  rw [map_mul, map_pow, h, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [map_pow, ha j]; ring)

/-- Sums of squares of real polynomials are anisotropic. -/
lemma aniso_mvPoly {σ : Type*} {m : ℕ} (a : Fin m → MvPolynomial σ ℝ)
    (h : ∑ j, a j ^ 2 = 0) : a = 0 := by
  funext j
  apply MvPolynomial.funext
  intro x
  have := congrArg (MvPolynomial.eval x) h
  simp only [map_sum, map_pow, map_zero] at this
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp this j
    (Finset.mem_univ j)
  simpa using h0

/-- Sums of squares of real rational functions are anisotropic. -/
lemma aniso_ratFunc {σ : Type*} {m : ℕ} (g : Fin m → FractionRing (MvPolynomial σ ℝ))
    (h : ∑ j, g j ^ 2 = 0) : g = 0 := by
  obtain ⟨Q, hQ, a, ha, hag⟩ := clear_denom (0 : MvPolynomial σ ℝ) g (by rw [map_zero, h])
  rw [mul_zero] at ha
  have ha0 := aniso_mvPoly a ha.symm
  funext j
  have := hag j
  rw [ha0, Pi.zero_apply, map_zero] at this
  have hQ' : algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ)) Q ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact (mul_eq_zero.mp this.symm).resolve_left hQ'

/-! ### Peeling off one variable -/

/-- If `X₀² + F(X₁, …, Xₘ)` is a sum of `k + 1` squares in `ℝ(X₀, …, Xₘ)`, then `F` is a sum of
`k` squares in `ℝ(X₁, …, Xₘ)`. -/
theorem peel (m k : ℕ) (F : MvPolynomial (Fin m) ℝ)
    (g : Fin (k + 1) → MvRatFunc (Fin (m + 1)) ℝ)
    (h : algebraMap (MvPolynomial (Fin (m + 1)) ℝ) (MvRatFunc (Fin (m + 1)) ℝ)
      (MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.rename Fin.succ F) = ∑ j, g j ^ 2) :
    ∃ g' : Fin k → MvRatFunc (Fin m) ℝ,
      algebraMap (MvPolynomial (Fin m) ℝ) (MvRatFunc (Fin m) ℝ) F = ∑ j, g' j ^ 2 := by
  obtain ⟨Q, hQ, a, ha, -⟩ := clear_denom _ g h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MvPolynomial (Fin (m + 1)) ℝ →+* (MvRatFunc (Fin m) ℝ)[X], ψ =
      (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin m) ℝ) (MvRatFunc (Fin m) ℝ))).comp
        (MvPolynomial.finSuccEquiv ℝ m : MvPolynomial (Fin (m + 1)) ℝ →+* _) := ⟨_, rfl⟩
  have hinj : Function.Injective ψ := by
    rw [hψ]
    exact (Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp
      (MvPolynomial.finSuccEquiv ℝ m).injective
  have hX0 : ψ (MvPolynomial.X 0) = X := by
    rw [hψ]; simp [MvPolynomial.finSuccEquiv_X_zero]
  have hren : ψ.comp (MvPolynomial.rename Fin.succ :
      MvPolynomial (Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin (m + 1)) ℝ).toRingHom =
      (C : MvRatFunc (Fin m) ℝ →+* (MvRatFunc (Fin m) ℝ)[X]).comp
        (algebraMap (MvPolynomial (Fin m) ℝ) (MvRatFunc (Fin m) ℝ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [hψ]
      simp [MvPolynomial.finSuccEquiv_apply, MvPolynomial.algebraMap_eq]
    · intro i
      rw [hψ]
      simp [MvPolynomial.finSuccEquiv_X_succ]
  have hF : ψ (MvPolynomial.rename Fin.succ F) =
      C (algebraMap (MvPolynomial (Fin m) ℝ) (MvRatFunc (Fin m) ℝ) F) :=
    RingHom.congr_fun hren F
  have hf : ψ (MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.rename Fin.succ F) =
      X ^ 2 + C (algebraMap (MvPolynomial (Fin m) ℝ) (MvRatFunc (Fin m) ℝ) F) := by
    rw [map_add, map_mul, hX0, hF, sq]
  have hK : ∀ c : Fin (k + 1) → MvRatFunc (Fin m) ℝ, ∑ j, c j ^ 2 = 0 → c = 0 :=
    fun c hc => aniso_ratFunc c hc
  have h' := congrArg ψ ha
  rw [map_mul, map_pow, map_sum, hf] at h'
  simp only [map_pow] at h'
  obtain ⟨p, hp⟩ := cassels_lemma hK _ _ (ψ Q) (fun j => ψ (a j)) rfl
    (by rwa [Ne, map_eq_zero_iff _ hinj]) h'
  have h2 : (2 : MvRatFunc (Fin m) ℝ) ≠ 0 := by
    have h2' : algebraMap (MvPolynomial (Fin m) ℝ) (MvRatFunc (Fin m) ℝ) 2 ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      intro h0
      have := congrArg (MvPolynomial.eval (fun _ => (0 : ℝ))) h0
      rw [map_ofNat, map_zero] at this
      norm_num at this
    rwa [map_ofNat] at h2'
  exact X_sq_add h2 hK _ p hp

/-! ### The Motzkin tower -/

/-- The Motzkin polynomial `1 + X₀⁴X₁² + X₀²X₁⁴ - 3X₀²X₁²`. -/
noncomputable def motzkin : MvPolynomial (Fin 2) ℝ :=
  1 + MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4
    - 3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2

/-- `motzkinTower k = X₀² + ⋯ + X_{k-1}² + M(X_k, X_{k+1})` in `k + 2` variables. -/
noncomputable def motzkinTower : (k : ℕ) → MvPolynomial (Fin (k + 2)) ℝ
  | 0 => motzkin
  | k + 1 => MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.rename Fin.succ (motzkinTower k)

/-- `q` times a square of a nonzero polynomial is a sum of squares of polynomials. -/
def PolySOSUpToSq {m : ℕ} (G : MvPolynomial (Fin m) ℝ) : Prop :=
  ∃ D : MvPolynomial (Fin m) ℝ, D ≠ 0 ∧ ∃ r : ℕ, ∃ a : Fin r → MvPolynomial (Fin m) ℝ,
    D ^ 2 * G = ∑ j, a j ^ 2

/-- `(X₀² + X₁²)² · M = (X₀ t)² + (X₁ t)² + t² + (X₀² - X₁²)²` with
`t = X₀ X₁ (X₀² + X₁² - 2)`. -/
theorem motzkin_sos : PolySOSUpToSq motzkin := by
  refine ⟨MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, ?_, 4,
    ![MvPolynomial.X 0 * (MvPolynomial.X 0 * MvPolynomial.X 1 *
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 2)),
      MvPolynomial.X 1 * (MvPolynomial.X 0 * MvPolynomial.X 1 *
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 2)),
      MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 2),
      MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2], ?_⟩
  · intro h0
    have := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp at this
  · rw [Fin.sum_univ_four, motzkin]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

theorem motzkinTower_sos : ∀ k, PolySOSUpToSq (motzkinTower k)
  | 0 => motzkin_sos
  | k + 1 => by
    obtain ⟨D, hD, r, a, h⟩ := motzkinTower_sos k
    refine ⟨MvPolynomial.rename Fin.succ D, ?_, r + 1,
      Fin.cons (MvPolynomial.rename Fin.succ D * MvPolynomial.X 0)
        (fun j => MvPolynomial.rename Fin.succ (a j)), ?_⟩
    · intro h0
      exact hD (MvPolynomial.rename_injective _ (Fin.succ_injective _) (by rw [h0, map_zero]))
    · rw [Fin.sum_univ_succ, motzkinTower]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have := congrArg (MvPolynomial.rename (R := ℝ) Fin.succ) h
      simp only [map_mul, map_pow, map_sum] at this
      rw [← this]
      ring

/-- A polynomial that is a sum of squares up to a nonzero square factor is a sum of squares in
the field of rational functions. -/
theorem isSumSq_of_polySOSUpToSq {m : ℕ} {G : MvPolynomial (Fin m) ℝ}
    (hG : PolySOSUpToSq G) :
    IsSumSq (algebraMap (MvPolynomial (Fin m) ℝ) (MvRatFunc (Fin m) ℝ) G) := by
  obtain ⟨D, hD, r, a, h⟩ := hG
  set φ := algebraMap (MvPolynomial (Fin m) ℝ) (MvRatFunc (Fin m) ℝ)
  have hφD : φ D ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  have key : φ G = ∑ j, (φ (a j) / φ D) * (φ (a j) / φ D) := by
    have h' := congrArg φ h
    rw [map_mul, map_pow, map_sum] at h'
    simp only [map_pow] at h'
    rw [show ∑ j, (φ (a j) / φ D) * (φ (a j) / φ D) = (∑ j, φ (a j) ^ 2) / φ D ^ 2 by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => by rw [div_mul_div_comm, sq, sq])]
    rw [eq_div_iff (pow_ne_zero 2 hφD), ← h']
    ring
  exact IsSumSqOfLength.isSumSq ⟨_, key⟩

end LowerFC

open LowerFC

/-- **Cassels–Ellison–Pfister** [CEP1971]: the Motzkin polynomial
`1 + X₀⁴X₁² + X₀²X₁⁴ - 3X₀²X₁²` is not a sum of three squares in `ℝ(X₀, X₁)`.
Named hypothesis, not proved here. -/
def CasselsEllisonPfister : Prop :=
  ¬IsSumSqOfLength 3 (algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ) motzkin)

/-- Under `CasselsEllisonPfister`, `X₀² + ⋯ + X_{k-1}² + M(X_k, X_{k+1})` is not a sum of
`k + 3` squares in `ℝ(X₀, …, X_{k+1})` [Pfister1995, p. 97]. -/
theorem motzkinTower_not_sumSq (hCEP : CasselsEllisonPfister) : ∀ k : ℕ,
    ¬IsSumSqOfLength (k + 3)
      (algebraMap (MvPolynomial (Fin (k + 2)) ℝ) (MvRatFunc (Fin (k + 2)) ℝ) (motzkinTower k))
  | 0 => hCEP
  | k + 1 => by
    rintro ⟨f, hf⟩
    obtain ⟨g', hg'⟩ := peel (k + 2) (k + 3) (motzkinTower k) f
      (by rw [← motzkinTower, hf]; exact Finset.sum_congr rfl (fun j _ => (sq _).symm))
    exact motzkinTower_not_sumSq hCEP k
      ⟨g', by rw [hg']; exact Finset.sum_congr rfl (fun j _ => sq _)⟩

/--
The upstream `pfister_problem.variants.lower_bound`, `n + 2 ≤ p(ℝ(X₁, …, Xₙ))` for `n ≥ 2`, from
the single named hypothesis `CasselsEllisonPfister`.
-/
theorem pfister_problem.variants.lower_bound_of_cep (hCEP : CasselsEllisonPfister)
    (n : ℕ) (hn : 2 ≤ n) {p : ℕ}
    (hp : p ∈ pythagorasBounds (MvRatFunc (Fin n) ℝ)) : n + 2 ≤ p := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  by_contra h
  exact motzkinTower_not_sumSq hCEP k
    ((hp _ (isSumSq_of_polySOSUpToSq (motzkinTower_sos k))).of_le (by omega))

/-- `p(ℝ(X₁, X₂)) = 4` follows from `CasselsEllisonPfister` and an upper bound `4 ∈ bounds`. -/
theorem pfister_problem.variants.two_of_cep (hCEP : CasselsEllisonPfister)
    (hup : 4 ∈ pythagorasBounds (MvRatFunc (Fin 2) ℝ)) :
    IsLeast (pythagorasBounds (MvRatFunc (Fin 2) ℝ)) 4 :=
  ⟨hup, fun _ hp ↦ pfister_problem.variants.lower_bound_of_cep hCEP 2 le_rfl hp⟩

end PfisterPythagorasNumber
