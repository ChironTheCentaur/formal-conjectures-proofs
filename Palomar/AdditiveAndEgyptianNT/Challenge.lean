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
# Challenge: Additive Number Theory and Egyptian Fractions
(Erdős Problems #126, #168, #294, #295, #345)

Statement-only module reproducing verbatim five `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `5df6107b116f0228108cccd7ef0a8158c8aa7234`.
-/

@[expose] public section

open Filter
open scoped Topology Real

notation f " ≫ " g => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)
notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

namespace Erdos126

def IsMaximalAddFactorsCard (f : ℕ → ℕ) : Prop := ∀ n,
    IsGreatest
      { m | ∀ (A : Finset ℕ), A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n)

/-- Erdős and Turán (1934): `log n ≪ f(n) ≪ n / log n` for the largest guaranteed number `f(n)`
of distinct prime factors of `∏_{a ≠ b ∈ A} (a + b)` over `n`-element `A ⊆ ℕ`. -/
theorem erdos_126.variants.IsBigO
    (f : ℕ → ℕ)
    (hf : IsMaximalAddFactorsCard f) :
    ((fun (n : ℕ) => Real.log n) =O[atTop] fun (n : ℕ) => (f n : ℝ)) ∧
      (fun (n : ℕ) => (f n : ℝ)) =O[atTop] fun (n : ℕ) => n / Real.log n := by
  sorry

end Erdos126

namespace Erdos168

/-- A finite set of natural numbers is non-ternary if it contains no `{n, 2n, 3n}`. -/
def NonTernary (S : Finset ℕ) : Prop := ∀ n : ℕ, n ∉ S ∨ 2*n ∉ S ∨ 3*n ∉ S

/-- `IntervalNonTernarySets N` is the finset of non-ternary subsets of `{1, ..., N}`. -/
def IntervalNonTernarySets (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter
    fun S => ∀ n ∈ Finset.Icc 1 (N / 3 : ℕ), n ∉ S ∨ 2*n ∉ S ∨ 3*n ∉ S

/-- `F N` is the maximum cardinality of a non-ternary subset of `{1, ..., N}`. -/
abbrev F (N : ℕ) : ℕ := (IntervalNonTernarySets N).sup Finset.card

/-- Graham, Spencer, and Witsenhausen (1977): the density limit `lim_{N → ∞} F(N) / N` exists. -/
theorem erdos_168.variants.limit_exists :
    ∃ x, Filter.Tendsto (fun N => (F N / N : ℝ)) Filter.atTop (𝓝 x) := by
  sorry

end Erdos168

namespace Erdos294

/-- `HasUnitFractionSolution m N` says that `1 = ∑_{n ∈ s} 1/n` for a finite set `s ⊆ [m, N]`
with least element `m`. -/
def HasUnitFractionSolution (m N : ℕ) : Prop :=
  ∃ s : Finset ℕ, m ∈ s ∧ (∀ n ∈ s, m ≤ n ∧ n ≤ N) ∧ ∑ n ∈ s, (1 : ℚ) / n = 1

/-- `t(N)` is the least positive integer `m` with no unit-fraction representation of `1`
using distinct denominators in `[m, N]` starting at `m`. -/
noncomputable def t (N : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ HasUnitFractionSolution m N}

/-- Erdős and Graham (1980): `t(N) ≪ N / log N`. -/
theorem erdos_294.variants.erdos_graham_upper :
    (fun N : ℕ => (t N : ℝ)) ≪ (fun N : ℕ => (N : ℝ) / Real.log N) := by
  sorry

end Erdos294

namespace Erdos295

/-- `k(N)` is the smallest `k` such that there exist integers `N ≤ n_1 < ... < n_k` with
`∑ 1 / n_i = 1`. -/
noncomputable abbrev k (N : ℕ) : ℕ :=
  sInf {k | ∃ n : Fin k → ℕ, (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1}

/-- Erdős and Straus: there exist constants `C > 0` and `O > 0` such that eventually
`-C < k(N) - (e - 1) N ≤ O · N / log N`. -/
theorem erdos_295.variants.erdos_straus :
    ∃ᵉ (C > 0) (O > 0), ∀ᶠ (N : ℕ) in Filter.atTop,
      (k N - (rexp 1 - 1)*N) ∈ Set.Ioc (-C) (O * N / (N : ℝ).log):= by
  sorry

end Erdos295

section AddCompleteDefs

variable {M : Type*} [AddCommMonoid M]

/-- The set of subset sums of a set `A ⊆ M`. -/
def subsetSums (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

variable [Preorder M]

/-- A set `A ⊆ M` is complete if every sufficiently large element of `M` is a subset sum of `A`. -/
def IsAddComplete (A : Set M) : Prop :=
  ∀ᶠ k in Filter.atTop, k ∈ subsetSums A

end AddCompleteDefs

namespace Erdos345

/-- The set of `k`-th powers of positive integers. -/
def kthPowers (k : ℕ) : Set ℕ :=
  {x | ∃ n : ℕ, 0 < n ∧ n ^ k = x}

/-- Sprague (1948) / Kim (2017): for every positive integer `k`, the positive `k`-th powers are
additively complete (every sufficiently large natural number is a sum of distinct positive `k`-th
powers). -/
theorem kthPowers_isAddComplete : ∀ k : ℕ, 0 < k → IsAddComplete (kthPowers k) := by
  sorry

end Erdos345
