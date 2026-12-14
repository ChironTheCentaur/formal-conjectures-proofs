/-
Copyright 2025-2026 The Formal Conjectures Authors.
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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Challenge: Macaulay, Dean, Mahler Z-Numbers, Rowland, Tijdeman, Zakharov, OQP 14, Harmonic Primes

Statement-only module reproducing verbatim 9 theorems and their supporting definitions from
`google-deepmind/formal-conjectures` @ `81d5b5b`:
- `Erdos974.erdos_974.variants.two_tuples` (Tijdeman 1966)
- `RowlandSequence.rowland_diff_eq_one_or_prime` (Rowland 2008)
- `SuffixPrefixAvoidance.suffix_prefix_avoidance_bound` (Zakharov 2026)
- `EisenbudGreenHarris.eisenbud_green_harris.variants.macaulay` (Macaulay 1927)
- `SeymourSecondNeighborhoodConjecture.seymour_second_neighborhood_conjecture.variants.tournament`
  (Fisher 1996; Havet–Thomassé 2000)
- `OpenQuantumProblem14.tough_error_models.variants.upper_bound` (OQP 14)
- `Bugeaud09.problem_10_9.variants.measure_zero` (Mahler 1968)
- `Bugeaud09.problem_10_9.variants.dimH_lt_one` (Flatto–Lagarias–Pollington 1995)
- `EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset`
  (Eswarathasan–Levine 1991)
-/

@[expose] public section

namespace Erdos974

/-- The Turán–Tijdeman configuration of `n` complex numbers: `n`-th roots of unity if `n` is odd,
or two regular `(n/2)`-gons on the unit circle if `n` is even. -/
def IsTuranConfiguration {n : ℕ} (z : Fin n → ℂ) : Prop :=
  (Odd n → Set.range z = {ζ : ℂ | ζ ^ n = 1}) ∧
    (Even n → ∃ c : ℂ, ‖c‖ = 1 ∧ c ≠ 1 ∧
      Set.range z = {ζ : ℂ | ζ ^ (n / 2) = 1} ∪ {ζ : ℂ | ζ ^ (n / 2) = c})

/-- Tijdeman (1966): two distinct `(n - 1)`-tuples of consecutive zero power sums force a
Turán configuration. -/
theorem erdos_974.variants.two_tuples {n : ℕ} [NeZero n] (z : Fin n → ℂ) (hz : z 0 = 1)
    {a b : ℕ} (hab : a ≠ b) (ha : ∀ j < n - 1, ∑ i, z i ^ (a + j) = 0)
    (hb : ∀ j < n - 1, ∑ i, z i ^ (b + j) = 0) :
    IsTuranConfiguration z := by
  sorry

end Erdos974

namespace RowlandSequence

/-- Rowland's sequence (`OEIS A106108`): `a(0) = 0`, `a(1) = 7`, and
`a(n) = a(n - 1) + gcd(n, a(n - 1))` for `n ≥ 2`. -/
def rowlandSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | n + 2 =>
    let prev := rowlandSeq (n + 1)
    prev + Nat.gcd (n + 2) prev

/-- Step increment `d(n) = a(n) - a(n - 1)` of `rowlandSeq`. -/
def rowlandDiff (n : ℕ) : ℕ :=
  rowlandSeq n - rowlandSeq (n - 1)

/-- Rowland's theorem (2008): for every `n ≥ 2`, `rowlandDiff n` is either `1` or prime. -/
theorem rowland_diff_eq_one_or_prime {n : ℕ} (hn : 2 ≤ n) :
    rowlandDiff n = 1 ∨ (rowlandDiff n).Prime := by
  sorry

end RowlandSequence

namespace SuffixPrefixAvoidance

open Finset Real

variable {n q : ℕ}

/-- The suffix of a word `w : Fin n → Fin q` of length `k + 1` (the last `k + 1` characters). -/
def wordSuffix (w : Fin n → Fin q) (k : Fin n) : Fin (k + 1) → Fin q :=
  fun i => w ⟨n - k - 1 + i,
    Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.isLt _)
      ((congrArg (· + (k.val + 1)) (Nat.sub_sub n k.val 1)).trans (Nat.sub_add_cancel k.isLt))⟩

/-- The prefix of a word `w : Fin n → Fin q` of length `k + 1` (the first `k + 1` characters). -/
def wordPrefix (w : Fin n → Fin q) (k : Fin n) : Fin (k + 1) → Fin q :=
  fun i => w ⟨i, Nat.lt_of_lt_of_le i.isLt k.isLt⟩

/-- Two sets of words `A, B` over `Fin q` of length `n` are suffix-prefix avoiding if no
nonempty suffix of any word in `A` equals any prefix of any word in `B` of the same length. -/
def IsSuffixPrefixAvoiding (A B : Finset (Fin n → Fin q)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ k : Fin n, wordSuffix a k ≠ wordPrefix b k

/-- Zakharov (2026): if `A, B ⊆ [q]^n` are suffix-prefix avoiding, then
`|A| * |B| ≤ q^(2n) / (e * n)`. -/
theorem suffix_prefix_avoidance_bound
    (A B : Finset (Fin n → Fin q))
    (hq : 0 < q) (hn : 0 < n)
    (h : IsSuffixPrefixAvoiding A B) :
    (A.card : ℝ) * B.card ≤ (q : ℝ) ^ (2 * n) / (exp 1 * n) := by
  sorry

end SuffixPrefixAvoidance

namespace MvPolynomial

variable {n : ℕ} {k : Type*} [Field k]

/-- The Hilbert function of a homogeneous ideal `I` of $k[x_1, \dots, x_n]$. -/
noncomputable def hilbertFunction (I : Ideal (MvPolynomial (Fin n) k)) (d : ℕ) : ℕ :=
  Module.finrank k ↥(Submodule.restrictScalars k I ⊓ homogeneousSubmodule (Fin n) k d)

/-- An ideal of a polynomial ring is a *monomial ideal* if it is generated by monomials. -/
def IsMonomialIdeal (I : Ideal (MvPolynomial (Fin n) k)) : Prop :=
  ∃ s : Set (Fin n →₀ ℕ), I = Ideal.span ((fun u => monomial u (1 : k)) '' s)

/-- A *lex ideal* is a monomial ideal closed upward under `toLex` in each degree. -/
def IsLexIdeal (L : Ideal (MvPolynomial (Fin n) k)) : Prop :=
  IsMonomialIdeal L ∧ ∀ u v : Fin n →₀ ℕ, u.degree = v.degree → toLex v < toLex u →
    monomial v (1 : k) ∈ L → monomial u (1 : k) ∈ L

end MvPolynomial

namespace EisenbudGreenHarris

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Macaulay (1927): every homogeneous ideal shares its Hilbert function with a lex ideal. -/
theorem eisenbud_green_harris.variants.macaulay {n : ℕ} {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k)) :
    ∃ L : Ideal (MvPolynomial (Fin n) k), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction L e := by
  sorry

end EisenbudGreenHarris

namespace Digraph

variable {V : Type*}

/-- A tournament is a digraph in which every pair of distinct vertices has a unique arc. -/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

namespace SeymourSecondNeighborhoodConjecture

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The first out-neighbourhood `N⁺(v)` of `v`. -/
def outNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => D.Adj v w

/-- The second out-neighbourhood `N⁺⁺(v)` of `v`. -/
def secondOutNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u, D.Adj v u ∧ D.Adj u w

/-- Dean's conjecture for tournaments (Fisher 1996; Havet–Thomassé 2000). -/
theorem seymour_second_neighborhood_conjecture.variants.tournament
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : D.IsTournament) :
    ∃ v, (outNeighbors D v).card ≤ (secondOutNeighbors D v).card := by
  sorry

end SeymourSecondNeighborhoodConjecture

namespace OpenQuantumProblem14

/-- The $n$-dimensional Hilbert space $\mathbb{C}^n$. -/
abbrev Hilb (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Operators on $\mathbb{C}^n$. -/
abbrev Op (n : ℕ) := Hilb n →L[ℂ] Hilb n

/-- The code `C` corrects the error model `E` (Knill–Laflamme condition). -/
noncomputable def CorrectsErrors {n : ℕ} (C : Submodule ℂ (Hilb n))
    (E : Submodule ℂ (Op n)) : Prop :=
  ∀ A ∈ E, ∀ B ∈ E, ∃ s : ℂ,
    C.starProjection * (star A * B) * C.starProjection = s • C.starProjection

/-- Open Quantum Problem 14 upper bound: $c(e, n) \le \lceil n/e \rceil$ for $1 \le e \le n^2$. -/
theorem tough_error_models.variants.upper_bound (e n : ℕ) (he : 1 ≤ e) (hen : e ≤ n ^ 2) :
    ∃ E : Submodule ℂ (Op n), Module.finrank ℂ E = e ∧
      ∀ C : Submodule ℂ (Hilb n), CorrectsErrors C E →
        Module.finrank ℂ C ≤ ⌈(n : ℝ) / e⌉₊ := by
  sorry

end OpenQuantumProblem14

/-- A Z-number is a positive real `ξ` with `{ξ (3/2)^n} < 1/2` for all `n ≥ 1`. -/
def IsZNumber (ξ : ℝ) : Prop :=
  0 < ξ ∧ ∀ n : ℕ, 1 ≤ n → Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2

namespace Bugeaud09

/-- Mahler (1968): the set of Z-numbers has Lebesgue measure zero. -/
theorem problem_10_9.variants.measure_zero :
    MeasureTheory.volume {ξ : ℝ | IsZNumber ξ} = 0 := by
  sorry

/-- Flatto–Lagarias–Pollington (1995): the set of Z-numbers has Hausdorff dimension `< 1`. -/
theorem problem_10_9.variants.dimH_lt_one :
    dimH {ξ : ℝ | IsZNumber ξ} < 1 := by
  sorry

end Bugeaud09

namespace EswarathasanLevineConjecture

/-- Indices $n \ge 1$ whose $n$-th harmonic sum $H_n$ has reduced numerator divisible by $p$. -/
def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

/-- Eswarathasan–Levine (1991): for every prime $p \ge 5$,
$\{p - 1, p^2 - p, p^2 - 1\} \subseteq J_p$. -/
theorem eswarathasan_levine_three_elements_subset {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ) ⊆ harmonicNumDivisibleSet p := by
  sorry

end EswarathasanLevineConjecture
