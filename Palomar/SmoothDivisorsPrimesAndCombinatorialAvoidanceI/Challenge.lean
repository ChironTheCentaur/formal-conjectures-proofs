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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Challenge: Smooth Divisors, Turán Power Sums, Rowland Primes, and Suffix-Prefix Avoidance

Statement-only module reproducing verbatim 6 theorems and their supporting definitions from
`google-deepmind/formal-conjectures` @ `81d5b5b`:
- `Erdos1099.erdos_1099.variants.{factorial, lcm, ratio_sum}` (Tenenbaum 1987)
- `Erdos974.erdos_974.variants.two_tuples` (Tijdeman 1966)
- `RowlandSequence.rowland_diff_eq_one_or_prime` (Rowland 2008)
- `SuffixPrefixAvoidance.suffix_prefix_avoidance_bound` (Zakharov 2026)
-/

@[expose] public section

namespace Erdos1099

open Filter

/-- For `α > 1` and divisors `1 = d₁ < ... < d_{τ(n)} = n`,
`h α n = ∑ i, (d_{i+1} / d_i - 1) ^ α`. -/
noncomputable def h (α : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1),
    ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i - 1) ^ α

/-- Tenenbaum (1987, Théorème 1): `h α (n!)` is bounded in `n` for every `α > 1`. -/
theorem erdos_1099.variants.factorial : ∀ α : ℝ, 1 < α →
    ∃ C : ℝ, ∀ n : ℕ, h α n.factorial ≤ C := by
  sorry

/-- Tenenbaum (1987, Théorème 1): `h α (lcm(1..n))` is bounded in `n` for every `α > 1`. -/
theorem erdos_1099.variants.lcm : ∀ α : ℝ, 1 < α →
    ∃ C : ℝ, ∀ n : ℕ, h α ((Finset.Icc 1 n).lcm id) ≤ C := by
  sorry

/-- Erdős Problem 1099 ratio-sum variant: `liminf (∑ d_{i+1}/d_i - τ(n) - log n) < ∞`. -/
theorem erdos_1099.variants.ratio_sum : ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
    ∑ i : Fin (n.divisors.card - 1), ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i) -
      n.divisors.card - Real.log n ≤ C := by
  sorry

end Erdos1099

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
