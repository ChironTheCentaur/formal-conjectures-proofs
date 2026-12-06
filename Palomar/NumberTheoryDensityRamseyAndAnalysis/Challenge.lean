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

public import Mathlib

/-!
# Challenge: Power-of-Two Avoidance, Ordinal Ramsey, Factorial Divisors, Entire Functions, Hypergraphs, and Powerful Sums

Statement-only module reproducing verbatim fifteen `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos1136.erdos_1136.variants.multiples_of_three`, `mueller`, `upper_bound`
- `Erdos590.erdos_590.variants.two`, `ge_three_false`
- `Erdos420.erdos_420.variants.log_frequently_lt_two`, `rankin_frequently_lt_two`
- `Erdos1119.erdos_1119.variants.erdos_wetzel`, `erdos_wetzel_ch`
- `Erdos1022.erdos_1022.variants.lt_two`
- `Erdos939.erdos_939.variants.infinite_of_six_le`, `finite`, `seven`, `eight`, `triples`

All definitions use only standard Mathlib primitives.
-/

@[expose] public section

namespace Set

open Filter
open scoped Topology

/-- Partial density of `S` relative to `A` below `b`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- Lower density of `S` relative to `A`. -/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

/-- Natural density `α` of `S` relative to `A`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

noncomputable section
open scoped Classical

namespace Finset

/-- Property B (2-colorability) of a finite hypergraph. -/
def HasPropertyB {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∃ f : α → Fin 2, ∀ A ∈ F, ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y

/-- Subhypergraph induced on vertex set `S`. -/
def hypergraphInduce {V : Type*} (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  H.filter (· ⊆ S)

end Finset

end

namespace Nat

/-- A natural number $n$ is $k$-full ($k$-powerful) if $p^k \mid n$ for every prime $p \mid n$. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

end Nat

/-- A Finset of numbers is coprime if its `gcd` is 1. -/
@[reducible] def Finset.Coprime (S : Finset ℕ) : Prop := S.gcd id = 1

section OrdinalRamsey

open Cardinal Ordinal

universe u

/-- Ordinal–cardinal Ramsey partition relation $\alpha \to (\beta, c)^2$. -/
def OrdinalCardinalRamsey (α β : Ordinal.{u}) (c : Cardinal.{u}) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
    ∃ s, blue.IsClique s ∧ #s = c

end OrdinalRamsey

namespace Erdos1136

/-- No two elements of `A` sum to a power of two. -/
def AvoidsPowersOfTwo (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ k : ℕ, a + b ≠ 2 ^ k

/-- Müller's set of integers congruent to $3 \cdot 2^i \pmod{2^{i+2}}$. -/
def muellerSet : Set ℕ := {n | ∃ i : ℕ, n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}

/-- Multiples of $3$ avoid powers of two and have density $1/3$. -/
theorem erdos_1136.variants.multiples_of_three :
    AvoidsPowersOfTwo {n : ℕ | 3 ∣ n} ∧ Set.HasDensity {n : ℕ | 3 ∣ n} (1 / 3) := by
  sorry

/-- Müller [Mu11]: `muellerSet` avoids powers of two and has density $1/2$. -/
theorem erdos_1136.variants.mueller :
    AvoidsPowersOfTwo muellerSet ∧ muellerSet.HasDensity (1 / 2) := by
  sorry

/-- Müller [Mu11]: any set avoiding powers of two has lower density at most $1/2$. -/
theorem erdos_1136.variants.upper_bound (A : Set ℕ) (hA : AvoidsPowersOfTwo A) :
    A.lowerDensity ≤ 1 / 2 := by
  sorry

end Erdos1136

namespace Erdos590

open Cardinal Ordinal

universe u

/-- Specker [Sp57]: $\omega^2 \to (\omega^2, 3)^2$. -/
theorem erdos_590.variants.two : OrdinalCardinalRamsey (ω ^ 2) (ω ^ 2) 3 := by
  sorry

/-- Specker [Sp57]: $\omega^n \nrightarrow (\omega^n, 3)^2$ for $n \ge 3$. -/
theorem erdos_590.variants.ge_three_false {n : ℕ} (h : 3 ≤ n) :
    ¬ OrdinalCardinalRamsey (ω ^ n) (ω ^ n) 3 := by
  sorry

end Erdos590

namespace Erdos420

open Filter
open scoped ArithmeticFunction.sigma

/-- Ratio $\tau((n + \lfloor f(n) \rfloor)!) / \tau(n!)$. -/
noncomputable def F (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (σ 0 (n + ⌊f n⌋₊).factorial : ℝ) / (σ 0 n.factorial : ℝ)

/-- EGIP [EGIP96, Corollary 2]: for every $c > 0$, $F(c \log n, n) < 2$ infinitely often. -/
theorem erdos_420.variants.log_frequently_lt_two :
    ∀ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop, F (fun m ↦ c * Real.log m) n < 2 := by
  sorry

/-- EGIP [EGIP96, Corollary 2]: iterated-logarithm Rankin bound $F(f, n) < 2$ infinitely often. -/
theorem erdos_420.variants.rankin_frequently_lt_two :
    ∃ᶠ n : ℕ in atTop, F (fun m ↦ Real.log m * Real.log (Real.log m) *
      Real.log (Real.log (Real.log (Real.log m))) /
        (9 * Real.log (Real.log (Real.log m)) ^ 3)) n < 2 := by
  sorry

end Erdos420

namespace Erdos1119

open Cardinal Order
open scoped Cardinal

/-- Erdős [Er64g]: if $\mathfrak{c} > \aleph_1$, a pointwise-countable family of entire functions is countable. -/
theorem erdos_1119.variants.erdos_wetzel (h : ℵ_ 1 < 𝔠) (F : Set (ℂ → ℂ))
    (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) :
    F.Countable := by
  sorry

/-- Erdős [Er64g]: under CH ($\mathfrak{c} = \aleph_1$), an uncountable pointwise-countable family of entire functions exists. -/
theorem erdos_1119.variants.erdos_wetzel_ch (h : 𝔠 = ℵ_ 1) :
    ∃ F : Set (ℂ → ℂ), (∀ f ∈ F, Differentiable ℂ f) ∧
      (∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) ∧
      ¬ F.Countable := by
  sorry

end Erdos1119

namespace Erdos1022

/-- Sparsity threshold for Property B of $t$-bounded hypergraphs. -/
def SparseImpliesPropertyB (t : ℕ) (c : ℝ) : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ A ∈ F, t ≤ A.card) →
    (∀ X : Finset ℕ, X.Nonempty → ((F.hypergraphInduce X).card : ℝ) < c * (X.card : ℝ)) →
    F.HasPropertyB

/-- Wood [Wo13b]: $c_t < 2$ for every $t$. -/
theorem erdos_1022.variants.lt_two :
    ∀ (t : ℕ) (c : ℝ), SparseImpliesPropertyB t c → c < 2 := by
  sorry

end Erdos1022

namespace Erdos939

open Nat

/-- Sets of $r - 2$ coprime positive $r$-powerful numbers whose sum is $r$-powerful. -/
def Erdos939Sums (r : ℕ) :=
    {S : Finset ℕ | S.card = r - 2 ∧ S.Coprime ∧ r.Full (∑ s ∈ S, s) ∧
      ∀ s ∈ S, 0 < s ∧ r.Full s}

/-- There are not at most finitely many solutions for every $r \ge 4$. -/
theorem erdos_939.variants.finite : ¬ ∀ r ≥ 4, (Erdos939Sums r).Finite := by
  sorry

/-- For every $r \ge 6$, `Erdos939Sums r` is infinite. -/
theorem erdos_939.variants.infinite_of_six_le : ∀ r ≥ 6, (Erdos939Sums r).Infinite := by
  sorry

/-- Nitaj [Ni95]: infinitely many coprime $3$-powerful triples with $a + b = c$. -/
theorem erdos_939.variants.triples :
    {(a,b,c) | ({a, b, c} : Finset ℕ).Coprime ∧
      0 < a ∧ 0 < b ∧
      (3).Full a ∧ (3).Full b ∧ (3).Full c ∧
      a + b = c}.Infinite := by
  sorry

/-- Existence of a solution when $r = 7$. -/
theorem erdos_939.variants.seven : (Erdos939Sums 7).Nonempty := by
  sorry

/-- Existence of a solution when $r = 8$. -/
theorem erdos_939.variants.eight : (Erdos939Sums 8).Nonempty := by
  sorry

end Erdos939
