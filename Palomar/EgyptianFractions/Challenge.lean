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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Challenge: Unit Fractions, Egyptian Fractions, and Irrationality Sequences (Erdős Problems #264, #285, #292, #297, #305)

Statement-only module reproducing verbatim eight `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`:

1. **Erdős Problem #264** (`Erdos264.erdos_264.variants.ko_tao_neg`, `Erdos264.erdos_264.parts.i`):
   Kovač and Tao's (2024) criterion showing that a strictly increasing positive integer sequence `a`
   with convergent reciprocal sum and `liminf a_n^2 ∑_{k > n} 1 / a_k^2 > 0` is not an
   irrationality sequence, and in particular `2^n` is not an irrationality sequence.
2. **Erdős Problem #285** (`Erdos285.erdos_285.variants.lb`):
   The lower bound `f(k) ≥ (1 + o(1)) (e / (e - 1)) (k + 1)` on the least largest denominator
   of a `(k + 1)`-term Egyptian fraction representation of `1`.
3. **Erdős Problem #292** (`Erdos292.erdos_292.variants.mul`, `Erdos292.erdos_292.variants.prime_pow`,
   `Erdos292.erdos_292.variants.two_mul`):
   Structural properties of the set `A` of maximum denominators of Egyptian fraction representations
   of `1`: Straus's multiplicative closure (`m, n ∈ A → m * n ∈ A`), exclusion of prime powers
   (`n ∈ A → ¬ IsPrimePow n`), and van Doorn's doubling closure (`n ∈ A → 1 < n → 2 * n ∈ A`).
4. **Erdős Problem #297** (`Erdos297.erdos_297.variants.steinerberger`):
   Steinerberger's (2024) exponential upper bound: for all sufficiently large `N`, at most
   `2^(0.93 * N)` subsets `A ⊆ {1, ..., N}` satisfy `∑_{n ∈ A} 1 / n ≤ 1`.
5. **Erdős Problem #305** (`Erdos305.erdos_305.variants.prime_lower_bound`):
   The Bleicher–Erdős (1976) prime-denominator lower bound `D(p) ≥ c * p * log p` for the
   maximum minimal largest denominator over all Egyptian fraction representations of `a / p`
   with `1 ≤ a < p`.

All definitions use only standard Mathlib primitives. The `sorry` bodies below mark the target
statements checked by Comparator against `Palomar.EgyptianFractions.Solution`.
-/

@[expose] public section

namespace Erdos264

open Filter
open scoped ENNReal Asymptotics

/--
A sequence `a` of natural numbers is an irrationality sequence if for every bounded sequence of
nonzero integers `b` with `a n + b n ≠ 0` for all `n`, the series `∑' n, 1 / (a n + b n)` is
irrational.
-/
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop := ∀ b : ℕ → ℤ,
  BddAbove (Set.range b) → BddBelow (Set.range b) →
  0 ∉ Set.range (fun n ↦ (a n : ℤ) + b n) → 0 ∉ Set.range b →
  Irrational (∑' n, (1 : ℝ) / ((a n : ℤ) + b n))

/--
Kovač and Tao (2024) proved that `2^n` is not an irrationality sequence.
-/
theorem erdos_264.parts.i : ¬IsIrrationalitySequence (2 ^ ·) := by
  sorry

/--
Kovač and Tao (2024) proved more generally that any strictly increasing sequence of positive
integers `a` with convergent reciprocal sum `∑ 1 / a_n` and `liminf a_n^2 ∑_{k > n} 1 / a_k^2 > 0`
is not an irrationality sequence.
-/
theorem erdos_264.variants.ko_tao_neg {a : ℕ → ℕ} (h₁ : StrictMono a) (h₂ : 0 ∉ Set.range a)
    (h₃ : Summable ((1 : ℝ) / a ·))
    (h₄ : ∃ C > 0, ∀ᶠ n in atTop, C ≤ a n ^ 2 * ∑' k : Set.Ioi n, (1 : ℝ) / a k ^ 2) :
    ¬IsIrrationalitySequence a := by
  sorry

end Erdos264

namespace Erdos285

open Filter
open scoped Topology Real

/--
Lower bound on the minimal largest denominator `f(k)` of a `(k + 1)`-term Egyptian fraction
representation `1 = ∑_{i=0}^k 1 / n_i` with `0 < n_0 < ⋯ < n_k`:
`f(k) ≥ (1 + o(1)) (e / (e - 1)) (k + 1)`.
-/
theorem erdos_285.variants.lb (f : ℕ → ℕ)
    (S : Set ℕ)
    (hS : S = {k | ∃ (n : Fin k.succ → ℕ), StrictMono n ∧ 0 ∉ Set.range n ∧
      1 = ∑ i, (1 : ℝ) / n i })
    (h : ∀ k ∈ S,
      IsLeast
        { n (Fin.last k) | (n : Fin k.succ → ℕ) (_ : StrictMono n) (_ : 0 ∉ Set.range n)
          (_ : 1 = ∑ i, (1 : ℝ) / n i) }
        (f k)) :
    ∃ (o : ℕ → ℝ) (_ : o =o[atTop] (1 : ℕ → ℝ)),
      ∀ k ∈ S, (1 + o k) * rexp 1 / (rexp 1 - 1) * (k + 1) ≤ f k := by
  sorry

end Erdos285

namespace Erdos292

/--
The set `A` of natural numbers `n` that occur as the largest denominator in an Egyptian fraction
representation `∑_{m ∈ S} 1 / m = 1` with `S ⊆ {1, ..., n}` and `n ∈ S`.
-/
def A : Set ℕ :=
  {n | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ n ∈ S ∧ ∑ m ∈ S, (1 : ℚ) / m = 1}

/-- Straus observed that `A` is closed under multiplication. -/
theorem erdos_292.variants.mul : ∀ m ∈ A, ∀ n ∈ A, m * n ∈ A := by
  sorry

/-- `A` contains no prime power. -/
theorem erdos_292.variants.prime_pow : ∀ n ∈ A, ¬ IsPrimePow n := by
  sorry

/-- van Doorn observed that if `n ∈ A` with `1 < n`, then `2 * n ∈ A`. -/
theorem erdos_292.variants.two_mul : ∀ n ∈ A, 1 < n → 2 * n ∈ A := by
  sorry

end Erdos292

namespace Erdos297

open Filter
open scoped Topology

/--
Steinerberger (2024) proved that for all sufficiently large `N`, the number of subsets
`A ⊆ {1, ..., N}` with `∑_{n ∈ A} 1 / n ≤ 1` is at most `2^(0.93 * N)`.
-/
theorem erdos_297.variants.steinerberger : ∀ᶠ N : ℕ in atTop,
    ({A ∈ (Finset.Icc 1 N).powerset | ∑ n ∈ A, (1 / (n : ℕ) : ℚ) ≤ 1}.card : ℝ) ≤
      2 ^ (0.93 * N : ℝ) := by
  sorry

end Erdos297

namespace Erdos305

open Filter Real

/--
`D a b` is the minimal upper bound `B` such that `a / b` can be written as a sum of distinct
positive unit fractions with denominators at most `B`.
-/
noncomputable def D (a b : ℕ) : ℕ :=
  sInf {B | ∃ E : Finset ℕ, 0 ∉ E ∧ (∀ n ∈ E, n ≤ B) ∧
    ∑ n ∈ E, (1 : ℚ) / n = a / b}

/-- `Dmax b = max_{1 ≤ a < b} D a b`. -/
noncomputable def Dmax (b : ℕ) : ℕ := (Finset.Ico 1 b).sup fun a ↦ D a b

/--
Bleicher and Erdős (1976) proved that for sufficiently large primes `p`, `Dmax p ≥ c * p * log p`
for an absolute constant `c > 0`.
-/
theorem erdos_305.variants.prime_lower_bound : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ p : ℕ in atTop, p.Prime → c * p * log p ≤ Dmax p := by
  sorry

end Erdos305
