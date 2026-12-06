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
# Challenge: The 1-2-3 Conjecture, Tenenbaum Divisor Ratios, Consecutive-Sum-Free Sets, Sums of Two Cubes, Additive Complements, and Prime Multiples

Statement-only module reproducing verbatim seventeen `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `OneTwoThreeConjecture.one_two_three_conjecture`
- `Erdos1099.erdos_1099.variants.{factorial, lcm, ratio_sum}`
- `Erdos867.erdos_867.variants.{coppersmith_phillips_lower_bound, freud}`
- `Erdos829.variants.{mahler, mordell}`
- `Erdos785.erdos_785` and `Erdos785.erdos_785.variants.{narkiewicz, ruzsa_lower_bound, chen_fang, sarkozy_szemeredi, ruzsa_upper_bound}`
- `Erdos860.erdos_860.variants.{erdos_pomerance_upper, ruzsa, erdos_selfridge_lower}`

All definitions use only standard Mathlib primitives.
-/

@[expose] public section

section IndicatorAndConv

namespace Set

variable {α R : Type*} [One R] [Zero R] (A : Set α)

/-- A polymorphic indicator function `𝟙_A` which is `1` on `A` and `0` outside. -/
noncomputable def indicatorOne : α → R := indicator A (fun _ ↦ 1)

end Set

namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

/-- The sum convolution `(f ∗ g) n = ∑_{a+b=n} f(a)g(b)`. -/
def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

/-- The number of sum representations `1_A ∗ 1_A(n)`. -/
noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ := sumConv (Set.indicatorOne A) (Set.indicatorOne A)

end AdditiveCombinatorics

end IndicatorAndConv

section AdditiveComplementDef

open Filter
open scoped Pointwise

/-- `A` and `B` are *additive complements* if `A + B` contains all large integers. -/
def IsAdditiveComplement (A B : Set ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, n ∈ A + B

end AdditiveComplementDef

namespace OneTwoThreeConjecture

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weighted degree of `v` under the edge weighting `w`. -/
def weightedDegree (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, w e

/-- An edge weighting `w` is vertex-colouring if adjacent vertices get different weighted degrees. -/
def IsVertexColouringWeighting (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) : Prop :=
  ∀ u v, G.Adj u v → weightedDegree G w u ≠ weightedDegree G w v

/-- `G` has no isolated edge. -/
def NoIsolatedEdge (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v, G.Adj u v → 2 ≤ G.degree u ∨ 2 ≤ G.degree v

/-- **The 1-2-3 conjecture** (Karoński–Łuczak–Thomason 2004; proved by Keusch 2024). -/
theorem one_two_three_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      NoIsolatedEdge G →
      ∃ w : Sym2 V → ℕ, (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ 3) ∧
        IsVertexColouringWeighting G w := by
  sorry

end OneTwoThreeConjecture

namespace Erdos1099

open Filter

/-- Sum of `((d_{i+1} / d_i) - 1)^α` over consecutive divisors of `n`. -/
noncomputable def h (α : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1),
    ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i - 1) ^ α

/-- Tenenbaum [Te87, Théorème 1]: `h_α(n!)` is bounded for every `α > 1`. -/
theorem erdos_1099.variants.factorial : ∀ α : ℝ, 1 < α →
    ∃ C : ℝ, ∀ n : ℕ, h α n.factorial ≤ C := by
  sorry

/-- Tenenbaum [Te87, Théorème 1]: `h_α(lcm(1, ..., n))` is bounded for every `α > 1`. -/
theorem erdos_1099.variants.lcm : ∀ α : ℝ, 1 < α →
    ∃ C : ℝ, ∀ n : ℕ, h α ((Finset.Icc 1 n).lcm id) ≤ C := by
  sorry

/-- Erdős–Tenenbaum consecutive divisor ratio sum bound. -/
theorem erdos_1099.variants.ratio_sum : ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
    ∑ i : Fin (n.divisors.card - 1), ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i) -
      n.divisors.card - Real.log n ≤ C := by
  sorry

end Erdos1099

namespace Erdos867

open Filter

/-- A finite set `A` is consecutive-sum-free if no sum of `≥ 2` consecutive elements of `A` lies in `A`. -/
def ConsecutiveSumFree (A : Finset ℕ) : Prop :=
  ∀ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ A).card → (∑ a ∈ Finset.Icc m n ∩ A, a) ∉ A

/-- Freud [Fr93]: density `≥ 19/36`. -/
theorem erdos_867.variants.freud :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
      (((19 / 36 : ℝ) - ε) * (N : ℝ) ≤ (A.card : ℝ)) := by
  sorry

/-- Coppersmith–Phillips [CoPh96]: `(13/24) N - O(1)` lower bound. -/
theorem erdos_867.variants.coppersmith_phillips_lower_bound :
    ∃ C : ℝ, ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
      ((13 / 24 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ)) := by
  sorry

end Erdos867

namespace Erdos829

open AdditiveCombinatorics Asymptotics Filter

/-- The set of perfect cubes in `ℕ`. -/
def cubes : Set ℕ := {n | ∃ k, k ^ 3 = n}

namespace variants

/-- Mordell: `limsup (1_cubes ∗ 1_cubes)(n) = ∞`. -/
theorem mordell : limsup (fun n : ℕ => (sumRep cubes n : ℕ∞)) atTop = (⊤ : ℕ∞) := by
  sorry

/-- Mahler [Ma35b]: `(1_cubes ∗ 1_cubes)(n) ≫ (log n)^(1/4)` infinitely often. -/
theorem mahler : ∃ C > (0 : ℝ),
    ∃ᶠ (n : ℕ) in atTop, C * (Real.log n) ^ ((1 : ℝ) / 4) ≤ (sumRep cubes n : ℝ) := by
  sorry

end variants

end Erdos829

namespace Erdos785

open Filter Pointwise
open scoped Topology

/-- The counting function `A(x) = |A ∩ [1, x]|`. -/
noncomputable def counting (A : Set ℕ) (x : ℕ) : ℕ :=
  (A ∩ Set.Icc 1 x).ncard

/-- The largest element of `A` in `[1, x]`. -/
noncomputable def aStar (A : Set ℕ) (x : ℕ) : ℕ :=
  sSup (A ∩ Set.Icc 1 x)

/-- Exact additive complements: `A + B` covers all large integers and `A(x)B(x) ~ x`. -/
def IsExactAdditiveComplement (A B : Set ℕ) : Prop :=
  IsAdditiveComplement A B ∧
    Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) / (x : ℝ)) atTop (𝓝 1)

/-- Sárközy–Szemerédi [SaSz94]: `A(x)B(x) - x → ∞`. -/
theorem erdos_785 :
    ∀ A B : Set ℕ, A.Infinite → B.Infinite → 0 ∉ A → 0 ∉ B → IsExactAdditiveComplement A B →
      Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) - (x : ℝ)) atTop atTop := by
  sorry

/-- Sárközy–Szemerédi [SaSz94]: `A(x)B(x) - x ≥ c min(A(x), B(x))`. -/
theorem erdos_785.variants.sarkozy_szemeredi (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B) :
    ∃ c > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
      c * (min (counting A x) (counting B x) : ℝ) ≤
        (counting A x * counting B x : ℝ) - (x : ℝ) := by
  sorry

/-- Chen–Fang [ChFa15, Theorem 0.2]: `A(x)B(x) - x ≥ min(A(x), B(x))^M` for any `M > 1`. -/
theorem erdos_785.variants.chen_fang (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B) (M : ℝ) (hM : 1 < M) :
    ∀ᶠ x : ℕ in atTop,
      (min (counting A x) (counting B x) : ℝ) ^ M ≤
        (counting A x * counting B x : ℝ) - (x : ℝ) := by
  sorry

/-- Narkiewicz [Na59]: `A(2x)/A(x) → 1` and `B(2x)/B(x) → 2` (up to swapping `A, B`). -/
theorem erdos_785.variants.narkiewicz (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B) :
    (Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun x : ℕ => (counting B (2 * x) : ℝ) / (counting B x : ℝ)) atTop (𝓝 2)) ∨
    (Tendsto (fun x : ℕ => (counting B (2 * x) : ℝ) / (counting B x : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ))
        atTop (𝓝 2)) := by
  sorry

/-- Ruzsa [Ru17, Theorem 1.1]: exact additive complements with `A(x)B(x) - x < w(x)` infinitely often. -/
theorem erdos_785.variants.ruzsa_upper_bound (w : ℕ → ℝ) (hw : Tendsto w atTop atTop) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧ IsExactAdditiveComplement A B ∧
      ∃ᶠ x : ℕ in atTop, (counting A x * counting B x : ℝ) - (x : ℝ) < w x := by
  sorry

/-- Ruzsa [Ru17, Theorem 1.2]: `A(x)B(x) - x > (1 - ε) a*(x) / A(x)`. -/
theorem erdos_785.variants.ruzsa_lower_bound (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B)
    (hsmall : Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ)) atTop (𝓝 1)) :
    ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
      (1 - ε) * (aStar A x : ℝ) / (counting A x : ℝ)
        < (counting A x * counting B x : ℝ) - (x : ℝ) := by
  sorry

end Erdos785

namespace Erdos860

open Filter Asymptotics

/-- Distinct integers in `(m, m + L)` divisible by the first `π(n)` primes. -/
def HasPrimeMultiples (n m L : ℕ) : Prop :=
  ∃ a : Fin (Nat.primeCounting n) → ℕ,
    Function.Injective a ∧ ∀ i, m < a i ∧ a i < m + L ∧ Nat.nth Nat.Prime i.val ∣ a i

/-- Least `L` working for every `m ≥ 1`. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {L : ℕ | ∀ m, 1 ≤ m → HasPrimeMultiples n m L}

/-- Erdős–Pomerance [ErPo80]: `h(n) = O(n^(3/2) / √(log n))`. -/
theorem erdos_860.variants.erdos_pomerance_upper :
    (fun n : ℕ ↦ (h n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log n) := by
  sorry

/-- Erdős–Selfridge [ErPo80]: `h(n) ≥ (3 - ε) n` infinitely often. -/
theorem erdos_860.variants.erdos_selfridge_lower :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, (3 - ε) * n ≤ (h n : ℝ) := by
  sorry

/-- Ruzsa [Er92c]: `h(n) / n → ∞`. -/
theorem erdos_860.variants.ruzsa :
    Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop atTop := by
  sorry

end Erdos860
