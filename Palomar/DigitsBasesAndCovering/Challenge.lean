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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Divisors

/-!
# Challenge: Covering Systems, Base-10 Digit Problems, Four Squares, and Sets Avoiding Affine Copies
(Erdős #120, #185, #1189; Smith Numbers; Minimal Primes; OEIS A241898)

Statement-only module reproducing verbatim eight `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `c6192bc255fb052e82491bcd884b5a4018d0002a`.
All definitions use only standard Mathlib primitives.
-/

@[expose] public section

/-- A natural number is composite if it is greater than `1` and not prime. -/
abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace Erdos1189

/-- A finite set of moduli `M` forms a covering system of `ℤ`. -/
def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

/-- `M` is an irreducible covering set. -/
def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N

/-- Sun (2007): for every odd prime `p`, the divisors `> 1` of `2^(p-1) p` form an irreducible covering set. -/
theorem erdos_1189.variants.sun (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    IsIrreducibleCoveringSet ((2 ^ (p - 1) * p).divisors.filter (1 < ·)) := by
  sorry

/-- Infinitely many `n` have their divisors `> 1` forming an irreducible covering set. -/
theorem erdos_1189.parts.iv :
    {n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))}.Infinite := by
  sorry

end Erdos1189

namespace SmithNumber

/-- Sum of base-`b` digits of `n`. -/
def digitSum (b n : ℕ) : ℕ :=
  (Nat.digits b n).sum

/-- Sum of base-`b` digit sums of the prime factors of `n` (with multiplicity). -/
def primeFactorsDigitSum (b n : ℕ) : ℕ :=
  (n.primeFactorsList.map (digitSum b)).sum

/-- `n` is a base-`b` Smith number. -/
def IsSmithNumber (b n : ℕ) : Prop :=
  2 ≤ b ∧ n.Composite ∧ digitSum b n = primeFactorsDigitSum b n

/-- McDaniel (1987): there are infinitely many base-10 Smith numbers. -/
theorem mcdaniel_infinitely_many_smith_numbers :
    {n : ℕ | IsSmithNumber 10 n}.Infinite := by
  sorry

end SmithNumber

namespace MinimalPrime

/-- `p` is a minimal prime in base `b`. -/
def IsMinimalPrimeInBase (b p : ℕ) : Prop :=
  2 ≤ b ∧ p.Prime ∧ ¬∃ q : ℕ, q.Prime ∧ q ≠ p ∧ (Nat.digits b q).Sublist (Nat.digits b p)

/-- Shallit (2000): exact classification of all 26 base-10 minimal primes. -/
theorem base_ten_minimal_primes_eq :
    {p : ℕ | IsMinimalPrimeInBase 10 p} =
      {2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001, 9049, 9649,
        9949, 60649, 666649, 946669, 60000049, 66000049, 66600049} := by
  sorry

/-- There are exactly 26 base-10 minimal primes. -/
theorem base_ten_minimal_primes_card :
    {p : ℕ | IsMinimalPrimeInBase 10 p}.ncard = 26 := by
  sorry

end MinimalPrime

namespace OeisA241898

/-- Every natural number is a sum of four squares none of which equals `7^2`. -/
theorem conjecture_2 :
    ∀ n : ℕ, ∃ a b c d : ℕ,
      a ≠ 7 ∧ b ≠ 7 ∧ c ≠ 7 ∧ d ≠ 7 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  sorry

end OeisA241898

namespace Erdos185

open Filter Asymptotics

/-- Maximal size of a line-free subset of `{0, 1, 2}^n`. -/
noncomputable def f3 (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset (Fin n → Fin 3),
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      ¬ Collinear ℝ ({fun i => ((x i : ℕ) : ℝ), fun i => ((y i : ℕ) : ℝ),
        fun i => ((z i : ℕ) : ℝ)} : Set (Fin n → ℝ))) ∧ A.card = m}

/-- Moser's lower bound `3^n / √n = O(f3 n)`. -/
theorem erdos_185.variants.moser :
    (fun n : ℕ => (3 : ℝ) ^ n / √n) =O[atTop] fun n : ℕ => (f3 n : ℝ) := by
  sorry

end Erdos185

namespace Erdos120

open Set MeasureTheory

/-- `Erdos120For A` asserts the existence of a positive-measure set containing no affine copy of `A`. -/
def Erdos120For (A : Set ℝ) : Prop := ∃ E : Set ℝ,
  MeasurableSet E ∧ 0 < volume E ∧ ∀ a b : ℝ, a ≠ 0 → ¬ .image (fun x => a * x + b) A ⊆ E

/-- Steinhaus (1920): every positive-measure measurable subset of `ℝ` contains an affine copy of every finite set. -/
theorem erdos_120.variants.finite_set {A : Set ℝ} (h : A.Finite) : ¬ Erdos120For A := by
  sorry

end Erdos120

end
